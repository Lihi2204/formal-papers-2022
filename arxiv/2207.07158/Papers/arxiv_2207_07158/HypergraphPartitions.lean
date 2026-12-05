module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2207_07158.Analytics
public import Papers.arxiv_2207_07158.HypergraphCycles
public import Papers.arxiv_2207_07158.HypergraphSingleComp

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Component Partition Bounds and Lemma 4.2 (`h_{k, α}(ℓ, n)`)

This module completes Section 5.2 (`files/05-hypergraphs.tex:120–198`) and proves Lemma 4.2 and
the concluding Remark of Section 4 (`files/04-lb-proof.tex:48–50, 102–104`) of Saxena, Singer,
Sudan, and Velusamy, *"Streaming complexity of CSPs with randomly ordered constraints"*
(`arXiv:2207.07158`), under standard Lean axioms:

- **Lemma 5.5**: singleton-partition counterexample
  `not_tPart_rTotalType_unvalidated` when validity is omitted, and sharp valid-partition theorem
  `valid_tPart_rTotalType_prob_le`.
- **Lemma 5.6**: `valid_rTotalType_prob_le`.
- **Lemma 4.2 & Section 4 Remark**: `combParam_le_explicit`,
  `combParam_le` (`c_h = 128 e k`), and `combParam_le_arbitrary_const` (arbitrary `c_h > 0`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open scoped BigOperators ENNReal NNReal

section MultiComponentBounds

private def canonSingletons {n : ℕ} : ∀ (c : ℕ) (S : Finset (Fin n)), S.card = c →
    List (Finset (Fin n))
  | 0, _, _ => []
  | c + 1, S, hc =>
    have hne : S.Nonempty := Finset.card_pos.mp (hc ▸ Nat.succ_pos c)
    let a := S.min' hne
    {a} :: canonSingletons c (S.erase a)
      (by rw [Finset.card_erase_of_mem (Finset.min'_mem S hne), hc]; rfl)

private lemma canonSingletons_length {n : ℕ} :
    ∀ (c : ℕ) (S : Finset (Fin n)) (hc : S.card = c), (canonSingletons c S hc).length = c
  | 0, _, _ => rfl
  | c + 1, S, hc => by simp [canonSingletons, canonSingletons_length c]

private lemma canonSingletons_isCanonical {n : ℕ} :
    ∀ (c : ℕ) (S : Finset (Fin n)) (hc : S.card = c),
      IsCanonicalPartition S (canonSingletons c S hc)
  | 0, _, hc => Finset.card_eq_zero.mp hc
  | c + 1, S, hc => by
    have hne : S.Nonempty := Finset.card_pos.mp (hc ▸ Nat.succ_pos c)
    refine ⟨hne, Finset.singleton_subset_iff.mpr (Finset.min'_mem S hne),
      Finset.mem_singleton_self _, ?_⟩
    simpa only [Finset.sdiff_singleton_eq_erase] using canonSingletons_isCanonical c
      (S.erase (S.min' hne)) _

private lemma canonSingletons_prod_one {n : ℕ} :
    ∀ (c : ℕ) (S : Finset (Fin n)) (hc : S.card = c),
      ((canonSingletons c S hc).map fun P ↦ ((P.card - 1 : ℕ) : ℝ) ^ (P.card - 1)).prod = 1
  | 0, _, _ => rfl
  | c + 1, S, hc => by simp [canonSingletons, canonSingletons_prod_one c]

private lemma walk_unsnoc {V : Type*} {G : SimpleGraph V} {u : V} :
    ∀ {a : V} (w : G.Walk u a),
      (a = u ∧ w.length = 0) ∨
        ∃ (prev : V) (wp : G.Walk u prev), G.Adj prev a ∧ wp.length + 1 = w.length
  | _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, .cons h .nil => Or.inr ⟨_, .nil, h, rfl⟩
  | _, .cons h (.cons h' w') => by
    rcases walk_unsnoc (.cons h' w') with ⟨_, hlen⟩ | ⟨prev, wp, hadj, hlen⟩
    · simp at hlen
    · exact Or.inr ⟨prev, .cons h wp, hadj, by simpa using congrArg Nat.succ hlen⟩

private lemma prod_zipWith_nonneg {α β : Type*} (f : α → β → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    ∀ (L : List α) (R : List β), 0 ≤ (List.zipWith f L R).prod
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: L, b :: R => by
    simp only [List.zipWith_cons_cons, List.prod_cons]
    exact mul_nonneg (hf a b) (prod_zipWith_nonneg f hf L R)

private lemma cross_edge_singleton_prob {n h : ℕ} (hn : n = 2 * h) (hh : 1 ≤ h)
    (hkn : 2 ≤ n) :
    let U : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.val < h
    ∃ (hU : U.card = h),
      ((2 * h * h : ℕ) : ℝ) / ((n * (n - 1) : ℕ) : ℝ) ≤
        (((randomHypergraphPMF 2 n 1 hkn).toOuterMeasure
          {M | ccPart M U = canonSingletons h U hU ∧ HasRTotalType M U 1}).toReal) := by
  classical
  intro U
  simp_rw [pmf_toOuterMeasure_eq_sum_filter]
  have hU : U.card = h :=
    (Fintype.card_coe U).symm.trans <| (Fintype.card_congr
      { toFun := fun (u : ↥U) ↦ (⟨u.1.val, (Finset.mem_filter.mp u.2).2⟩ : Fin h)
        invFun := fun i ↦ ⟨⟨i.val, by have := i.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl }).trans (Fintype.card_fin h)
  refine ⟨hU, ?_⟩
  let parts := canonSingletons h U hU
  let cross : Finset (KHypergraph 2 n 1) := Finset.univ.filter fun M ↦
    (M 0 0 ∈ U ∧ M 0 1 ∉ U) ∨ (M 0 0 ∉ U ∧ M 0 1 ∈ U)
  have hcross_sub : cross ⊆ Finset.univ.filter
      (fun M : KHypergraph 2 n 1 ↦ ccPart M U = parts ∧ HasRTotalType M U 1) := fun M hM ↦ by
    have hcr := (Finset.mem_filter.mp hM).2
    have hsingle : ∀ u ∈ U, ∀ v ∈ U, v ∈ leftComp M u → v = u := fun u hu v hv hvu ↦ by
      by_contra hne
      obtain ⟨j, hj, hvj⟩ := exists_rightComp_of_mem_leftComp_ne M hvu hne
      fin_cases j
      have huj : u ∈ edgeSet (M 0) := by
        obtain ⟨w⟩ := (mem_rightComp_iff M u 0).mp hj
        cases w with
        | @cons _ b _ hadj _ =>
          cases b with
          | inl _ => simp at hadj
          | inr j' =>
            fin_cases j'
            exact (mem_edgeSet_iff (M 0) u).mpr ((incidenceGraph_adj_inl_inr M u 0).mp hadj)
      obtain ⟨ru, hru⟩ := (mem_edgeSet_iff _ _).mp huj
      obtain ⟨rv, hrv⟩ := (mem_edgeSet_iff _ _).mp hvj
      have hruv : ru ≠ rv := fun hEq ↦ hne (hrv ▸ hEq ▸ hru)
      fin_cases ru <;> fin_cases rv
      · exact hruv rfl
      · rcases hcr with ⟨_, h1⟩ | ⟨h0, _⟩
        · exact h1 (hrv ▸ hv)
        · exact h0 (hru ▸ hu)
      · rcases hcr with ⟨_, h1⟩ | ⟨h0, _⟩
        · exact h1 (hru ▸ hu)
        · exact h0 (hrv ▸ hv)
      · exact hruv rfl
    have hcc_eq : ∀ (c : ℕ) (S : Finset (Fin n)) (hc : S.card = c), S ⊆ U →
        ccPart M S = canonSingletons c S hc := by
      intro c; induction c with
      | zero => intro S hc _; simp [Finset.card_eq_zero.mp hc, ccPart_empty, canonSingletons]
      | succ c ih =>
        intro S hc hSU
        have hSne : S.Nonempty := Finset.card_pos.mp (hc ▸ Nat.succ_pos c)
        let a := S.min' hSne
        have haS : a ∈ S := Finset.min'_mem S hSne
        have hinter : S ∩ leftComp M a = {a} := by
          ext v; simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun ⟨hvS, hva⟩ ↦ hsingle a (hSU haS) v (hSU hvS) hva,
            fun hEq ↦ hEq.symm ▸ ⟨haS, mem_leftComp_self M a⟩⟩
        rw [ccPart_of_nonempty M hSne, show S.min' hSne = a from rfl, hinter,
          Finset.sdiff_singleton_eq_erase, canonSingletons,
          ih (S.erase a) _ ((Finset.erase_subset a S).trans hSU)]
    have hrt : HasRTotalType M U 1 := by
      rw [hasRTotalType_iff, sum_partRType_ccPart_eq_card_rightTouch]
      have hR : rightTouch M U = {0} := by
        ext j; fin_cases j
        change (0 : Fin 1) ∈ rightTouch M U ↔ (0 : Fin 1) ∈ ({0} : Finset (Fin 1))
        simp only [Finset.mem_singleton, iff_true, mem_rightTouch_iff]
        rcases hcr with ⟨h0, _⟩ | ⟨_, h1⟩
        · exact ⟨M 0 0, h0, SimpleGraph.Adj.reachable ((incidenceGraph_adj_inl_inr M _ 0).mpr
            ⟨0, rfl⟩)⟩
        · exact ⟨M 0 1, h1, SimpleGraph.Adj.reachable ((incidenceGraph_adj_inl_inr M _ 0).mpr
            ⟨1, rfl⟩)⟩
      simp [hR]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ M, hcc_eq h U hU (Finset.Subset.refl U), hrt⟩
  have hUc : (Finset.univ \ U).card = h := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, hU]
    omega
  have hcross_card : cross.card = 2 * h * h := by
    let c1 := Finset.univ.filter fun M : KHypergraph 2 n 1 ↦ M 0 0 ∈ U ∧ M 0 1 ∉ U
    let c2 := Finset.univ.filter fun M : KHypergraph 2 n 1 ↦ M 0 0 ∉ U ∧ M 0 1 ∈ U
    have hun : cross = c1 ∪ c2 := by ext M; simp [cross, c1, c2]
    have hdj : Disjoint c1 c2 := Finset.disjoint_left.mpr fun M h1 h2 ↦
      (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hc1 : c1.card = h * h :=
      (Fintype.card_coe c1).symm.trans <| (Fintype.card_congr
        { toFun := fun (s : ↥c1) ↦
            have hs := (Finset.mem_filter.mp s.2).2
            ((⟨s.1 0 0, hs.1⟩ : ↥U),
             (⟨s.1 0 1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hs.2⟩⟩ : ↥(Finset.univ \ U)))
          invFun := fun ⟨a, b⟩ ↦
            ⟨fun _ ↦ ⟨fun r ↦ if r = 0 then a.1 else b.1, fun r₁ r₂ hEq ↦ by
                have hab : a.1 ≠ b.1 := fun he ↦ (Finset.mem_sdiff.mp b.2).2 (he ▸ a.2)
                fin_cases r₁ <;> fin_cases r₂ <;> simp_all⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, (Finset.mem_sdiff.mp b.2).2⟩⟩
          left_inv := fun s ↦ Subtype.ext <| funext fun j ↦ Function.Embedding.ext fun r ↦ by
            fin_cases j; fin_cases r <;> rfl
          right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }).trans
        (by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hU, hUc])
    have hc2 : c2.card = h * h := by
      rw [← hc1]
      let swapM (M : KHypergraph 2 n 1) : KHypergraph 2 n 1 := fun _ ↦
        ⟨fun r ↦ if r = 0 then M 0 1 else M 0 0, fun r₁ r₂ hEq ↦ by
          have h01 : M 0 0 ≠ M 0 1 := fun he ↦ by have := (M 0).injective he; omega
          fin_cases r₁ <;> fin_cases r₂ <;> simp_all [Ne.symm h01]⟩
      have hinvol : ∀ M, swapM (swapM M) = M := fun M ↦
        funext fun j ↦ Function.Embedding.ext fun r ↦ by fin_cases j; fin_cases r <;> rfl
      refine Finset.card_bij (fun M _ ↦ swapM M)
        (fun M hM ↦ by
          have hs := (Finset.mem_filter.mp hM).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2, hs.1⟩)
        (fun M₁ _ M₂ _ hEq ↦ by rw [← hinvol M₁, ← hinvol M₂, hEq])
        (fun M hM ↦ ⟨swapM M, by
            have hs := (Finset.mem_filter.mp hM).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2, hs.1⟩, hinvol M⟩)
    rw [hun, Finset.card_union_of_disjoint hdj, hc1, hc2]; ring
  have htot_card : Fintype.card (KHypergraph 2 n 1) = n * (n - 1) := by
    change Fintype.card (Fin 1 → (Fin 2 ↪ Fin n)) = n * (n - 1)
    simp [Fintype.card_embedding_eq, Nat.descFactorial, mul_comm]
  have hh_pos : 1 ≤ h := hh
  let _ := hh_pos
  calc ((2 * h * h : ℕ) : ℝ) / ((n * (n - 1) : ℕ) : ℝ)
      = ∑ M ∈ cross, ((randomHypergraphPMF 2 n 1 hkn) M).toReal := by
        simp [randomHypergraphPMF_apply_toReal, hcross_card, htot_card, div_eq_mul_inv]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hcross_sub fun _ _ _ ↦ ENNReal.toReal_nonneg

/-- **Lemma 5.5 — Counterexample without the validity hypothesis** (`\label{lem:comb:t-part}`,
`files/05-hypergraphs.tex:120–124`; see `README.md` `## Formalization Notes`): with `k = 2`,
`n = 2000 ≥ 4`, `α = 1 / 2000 ≤ 1 / (2 e ^ 3 k ^ 2)` (`m = ⌊α n⌋₊ = 1`), `r = 1`, `U = {0, ...,
999}` (`ℓ = 1000`), and the singleton canonical partition `parts = [{0}, ..., {999}]` (`t = 1000`),
`Pr[cc(B_M, U) = parts ∧ R-total-type = 1] = 1000 / 1999 > 1 / 2`, strictly exceeding the stated
right-hand side `(32 e k ^ 2 α) ^ (r / 2) (2 k / n) ^ (ℓ - t) ∏ (ℓ_i - 1) ^ (ℓ_i - 1) < 1 / 2`. -/
theorem not_tPart_rTotalType_unvalidated :
    ∃ (k n : ℕ) (hkn : k ≤ n) (α : ℝ) (r : ℕ) (U : Finset (Fin n)) (parts : List (Finset (Fin n))),
      2 ≤ k ∧ 4 ≤ n ∧ α ∈ Set.Ioc (0 : ℝ) (1 / (2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2)) ∧
      IsCanonicalPartition U parts ∧
      (32 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r : ℝ) / 2) *
        (2 * (k : ℝ) / (n : ℝ)) ^ (U.card - parts.length) *
        ((parts.map fun P ↦ ((P.card - 1 : ℕ) : ℝ) ^ (P.card - 1)).prod) <
      (((randomHypergraphPMF k n ⌊α * (n : ℝ)⌋₊ hkn).toOuterMeasure
        {M | ccPart M U = parts ∧ HasRTotalType M U r}).toReal) := by
  classical
  simp_rw [pmf_toOuterMeasure_eq_sum_filter]
  have hn_val : ∀ (n : ℕ), n = 2000 →
      ∃ (hkn : 2 ≤ n) (α : ℝ) (U : Finset (Fin n)) (parts : List (Finset (Fin n))),
        4 ≤ n ∧ α ∈ Set.Ioc (0 : ℝ) (1 / (2 * (Real.exp 1) ^ 3 * (2 : ℝ) ^ 2)) ∧
        IsCanonicalPartition U parts ∧
        (32 * Real.exp 1 * (2 : ℝ) ^ 2 * α) ^ (((1 : ℕ) : ℝ) / 2) *
          (2 * (2 : ℝ) / (n : ℝ)) ^ (U.card - parts.length) *
          ((parts.map fun P ↦ ((P.card - 1 : ℕ) : ℝ) ^ (P.card - 1)).prod) <
        (∑ M ∈ Finset.univ.filter (fun M : KHypergraph 2 n ⌊α * (n : ℝ)⌋₊ ↦
            ccPart M U = parts ∧ HasRTotalType M U 1),
          ((randomHypergraphPMF 2 n ⌊α * (n : ℝ)⌋₊ hkn) M).toReal) := fun n hn ↦ by
    have hkn : 2 ≤ n := by omega
    let α : ℝ := 1 / 2000
    have hm_eq : ⌊α * (n : ℝ)⌋₊ = 1 := by
      have : α * (n : ℝ) = 1 := by subst hn; dsimp [α]; norm_num
      rw [this, Nat.floor_one]
    obtain ⟨hU, hprob⟩ := cross_edge_singleton_prob (n := n) (h := 1000) (by omega) (by omega) hkn
    let U : Finset (Fin n) := Finset.univ.filter fun u : Fin n ↦ u.val < 1000
    let parts := canonSingletons 1000 U hU
    have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hα_mem : α ∈ Set.Ioc (0 : ℝ) (1 / (2 * (Real.exp 1) ^ 3 * (2 : ℝ) ^ 2)) := by
      refine ⟨by dsimp [α]; norm_num, ?_⟩
      have hpow : (Real.exp 1) ^ 3 < 27 :=
        (pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
      dsimp [α]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    refine ⟨hkn, α, U, parts, by omega, hα_mem, canonSingletons_isCanonical 1000 U hU, ?_⟩
    have hrhs_lt : (32 * Real.exp 1 * (2 : ℝ) ^ 2 * α) ^ (((1 : ℕ) : ℝ) / 2) *
        (2 * (2 : ℝ) / (n : ℝ)) ^ (U.card - parts.length) *
        ((parts.map fun P ↦ ((P.card - 1 : ℕ) : ℝ) ^ (P.card - 1)).prod) < 1 / 2 := by
      rw [hU, canonSingletons_length, Nat.sub_self, pow_zero, mul_one,
        canonSingletons_prod_one, mul_one, Nat.cast_one, ← Real.sqrt_eq_rpow,
        show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by dsimp [α]; positivity) (by dsimp [α]; linarith)
    have hlhs_gt : (1 / 2 : ℝ) <
        ∑ M ∈ Finset.univ.filter (fun M : KHypergraph 2 n ⌊α * (n : ℝ)⌋₊ ↦
            ccPart M U = parts ∧ HasRTotalType M U 1),
          ((randomHypergraphPMF 2 n ⌊α * (n : ℝ)⌋₊ hkn) M).toReal := by
      revert hm_eq; generalize ⌊α * (n : ℝ)⌋₊ = m; rintro rfl
      have hnum : (1 / 2 : ℝ) < ((2 * 1000 * 1000 : ℕ) : ℝ) / ((n * (n - 1) : ℕ) : ℝ) := by
        rw [hn]; norm_num
      rw [pmf_toOuterMeasure_eq_sum_filter] at hprob
      exact hnum.trans_le hprob
    exact hrhs_lt.trans hlhs_gt
  obtain ⟨hkn, α, U, parts, hn4, hα, hc, hlt⟩ := hn_val 2000 rfl
  exact ⟨2, 2000, hkn, α, 1, U, parts, le_rfl, hn4, hα, hc, hlt⟩

private lemma tPart_fixed_rType_prob_le {k n : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) (1 / (2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2))) :
    ∀ (t : ℕ) {n' m : ℕ} (hkn' : k ≤ n'), n' ≤ n → (m : ℝ) ≤ α * (n : ℝ) →
      (n : ℝ) / 2 + 1 ≤ (n' : ℝ) - (k : ℝ) * (m : ℝ) →
      (k : ℝ) ≤ (n' : ℝ) - (k : ℝ) * (m : ℝ) →
      ∀ (U : Finset (Fin n')) (parts' : List (Finset (Fin n'))) (rs : List ℕ),
        parts'.length = t → rs.length = t → (∀ r ∈ rs, 1 ≤ r) →
        IsCanonicalPartition U parts' →
        (((randomHypergraphPMF k n' m hkn').toOuterMeasure
          {M | ccPart M U = parts' ∧ HasRType M parts' rs}).toReal) ≤
        ((List.zipWith (fun (P : Finset (Fin n')) (r₁ : ℕ) ↦
            (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r₁ : ℝ) / 2) *
              (2 * (k : ℝ) * ((P.card - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (P.card - 1))
          parts' rs).prod) := by
  classical
  simp_rw [pmf_toOuterMeasure_eq_sum_filter]
  intro t
  induction t with
  | zero =>
    intro n' m hkn' _ _ _ _ U parts' rs hp0 hr0 _ _
    have hp_nil : parts' = [] := List.eq_nil_of_length_eq_zero hp0
    have hr_nil : rs = [] := List.eq_nil_of_length_eq_zero hr0
    subst hp_nil; subst hr_nil
    simp only [List.zipWith_nil_left, List.prod_nil]
    let D := randomHypergraphPMF k n' m hkn'
    calc ∑ M ∈ Finset.univ.filter _, (D M).toReal
        ≤ ∑ M, (D M).toReal := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
      _ = 1 := by
          have h := congrArg ENNReal.toReal D.tsum_coe
          rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ D.apply_ne_top _, ENNReal.toReal_one] at h
  | succ t ih =>
    intro n' m hkn' hn'_hi hm_α hrem hk_rem U parts' rs hplen hrlen hr_pos hcanon
    cases parts' with
    | nil => simp at hplen
    | cons P rest =>
      cases rs with
      | nil => simp at hrlen
      | cons r₁ rrest =>
        have hplen' : rest.length = t := Nat.succ.inj hplen
        have hrlen' : rrest.length = t := Nat.succ.inj hrlen
        have hr₁_pos : 1 ≤ r₁ := hr_pos r₁ List.mem_cons_self
        have hrrest_pos : ∀ r ∈ rrest, 1 ≤ r := fun r hr ↦ hr_pos r (List.mem_cons_of_mem _ hr)
        obtain ⟨hU, hPU, huP, hcanon_rest⟩ := hcanon
        let u := U.min' hU
        have hn'_lo : (n : ℝ) / 2 + 1 ≤ (n' : ℝ) := by
          linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m)]
        have hbase_pos : 0 < 2 * Real.exp 1 * (k : ℝ) ^ 2 * α :=
          mul_pos (mul_pos (mul_pos zero_lt_two (Real.exp_pos 1))
            (sq_pos_of_pos (Nat.cast_pos.mpr hk))) hα.1
        have hfac_nn : ∀ (Q : Finset (Fin n')) (ri : ℕ),
            0 ≤ (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((ri : ℝ) / 2) *
              (2 * (k : ℝ) * ((Q.card - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (Q.card - 1) :=
          fun Q ri ↦ mul_nonneg (Real.rpow_nonneg hbase_pos.le _) (by positivity)
        let : Nonempty (KHyperedge k n') := ⟨Fin.castLEEmb hkn'⟩
        let f₁ : ℝ := (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r₁ : ℝ) / 2) *
          (2 * (k : ℝ) * ((P.card - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (P.card - 1)
        let fRest : ℝ := (List.zipWith (fun (Q : Finset (Fin n')) (ri : ℕ) ↦
          (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((ri : ℝ) / 2) *
            (2 * (k : ℝ) * ((Q.card - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (Q.card - 1)) rest rrest).prod
        simp only [List.zipWith_cons_cons, List.prod_cons]
        change _ ≤ f₁ * fRest
        by_cases hrm : m < r₁
        · have hempty : Finset.univ.filter (fun M : KHypergraph k n' m ↦
              ccPart M U = P :: rest ∧ HasRType M (P :: rest) (r₁ :: rrest)) = ∅ := by
            ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, not_and]
            intro _ hrt
            rw [hasRType_iff] at hrt
            have hr1_eq : partRType M P = r₁ := (List.cons.inj hrt).1
            have hle_m : partRType M P ≤ m := by
              rw [partRType_eq_card]; exact (Finset.card_le_univ _).trans_eq (by simp)
            omega
          rw [hempty, Finset.sum_empty]
          exact mul_nonneg (hfac_nn P r₁) (prod_zipWith_nonneg _ hfac_nn rest rrest)
        have hr₁_le_m : r₁ ≤ m := not_lt.mp hrm
        -- Group good `M` by `(V₁ = leftComp M u, E₁ = rightComp M u, M|_{E₁})`!
        let step1Set := Finset.univ.filter fun M : KHypergraph k n' m ↦
          U ∩ leftComp M u = P ∧ compRType M u = r₁
        let fullSet := Finset.univ.filter fun M : KHypergraph k n' m ↦
          ccPart M U = P :: rest ∧ HasRType M (P :: rest) (r₁ :: rrest)
        have hfull_sub : fullSet ⊆ step1Set := fun M hM ↦ by
          obtain ⟨hcc, hrt⟩ := (Finset.mem_filter.mp hM).2
          rw [ccPart_of_nonempty M hU] at hcc
          rw [hasRType_iff] at hrt
          have hPeq : U ∩ leftComp M u = P := (List.cons.inj hcc).1
          have hr1_eq : partRType M P = r₁ := (List.cons.inj hrt).1
          rw [← hPeq, partRType_eq_compRType M
            (Finset.mem_inter.mpr ⟨Finset.min'_mem U hU, mem_leftComp_self M u⟩)
            Finset.inter_subset_right] at hr1_eq
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ M, hPeq, hr1_eq⟩
        -- Equivalence relation on `step1Set`: same `(leftComp M u, rightComp M u, M|_{rightComp})`.
        let sameComp (M₁ M₂ : KHypergraph k n' m) : Prop :=
          leftComp M₁ u = leftComp M₂ u ∧ rightComp M₁ u = rightComp M₂ u ∧
          ∀ j ∈ rightComp M₁ u, M₁ j = M₂ j
        -- For every `M₀ ∈ step1Set`, the fraction of `M` in `M₀`'s fiber lying in `fullSet`
        -- equals the probability of `ccPart M' U' = rest' ∧ HasRType M' rest' rrest` on `V₁ᶜ`!
        have hfiber_bound : ∀ M₀ ∈ step1Set,
            ((fullSet.filter (sameComp M₀)).card : ℝ) ≤
              fRest * ((step1Set.filter (sameComp M₀)).card : ℝ) := fun M₀ hM₀ ↦ by
          obtain ⟨hUP₀, hr₀⟩ := (Finset.mem_filter.mp hM₀).2
          let V₁ := leftComp M₀ u
          let E₁ := rightComp M₀ u
          let Vc := Finset.univ \ V₁
          let Ec := Finset.univ \ E₁
          let n'' := Vc.card
          let m'' := Ec.card
          have hV₁_le : V₁.card ≤ k * r₁ := hr₀ ▸ card_leftComp_le_mul_compRType M₀ (hr₀ ▸ hr₁_pos)
          have hn''_eq : n'' = n' - V₁.card := by
            simp [n'', Vc, Finset.card_sdiff_of_subset (Finset.subset_univ V₁)]
          have hm''_eq : m'' = m - r₁ := by
            have hE₁_card : E₁.card = r₁ := (compRType_eq_card M₀ u).symm.trans hr₀
            simp [m'', Ec, Finset.card_sdiff_of_subset (Finset.subset_univ E₁), hE₁_card]
          have hrem'' : (n : ℝ) / 2 + 1 ≤ (n'' : ℝ) - (k : ℝ) * (m'' : ℝ) := by
            have hV₁_le_n' : V₁.card ≤ n' := (Finset.card_le_card (Finset.subset_univ V₁)).trans_eq
              (by simp)
            have hV₁_r : (V₁.card : ℝ) ≤ (k : ℝ) * (r₁ : ℝ) := by exact_mod_cast hV₁_le
            rw [hn''_eq, hm''_eq, Nat.cast_sub hV₁_le_n', Nat.cast_sub hr₁_le_m]
            linarith
          have hk_rem'' : (k : ℝ) ≤ (n'' : ℝ) - (k : ℝ) * (m'' : ℝ) := by
            have hV₁_le_n' : V₁.card ≤ n' := (Finset.card_le_card (Finset.subset_univ V₁)).trans_eq
              (by simp)
            have hV₁_r : (V₁.card : ℝ) ≤ (k : ℝ) * (r₁ : ℝ) := by exact_mod_cast hV₁_le
            rw [hn''_eq, hm''_eq, Nat.cast_sub hV₁_le_n', Nat.cast_sub hr₁_le_m]
            linarith
          have hkn'' : k ≤ n'' := by
            have : (k : ℝ) ≤ n'' := by
              linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) m'')]
            exact_mod_cast this
          have hn''_hi : n'' ≤ n := (by omega : n'' ≤ n').trans hn'_hi
          have hm''_α : (m'' : ℝ) ≤ α * (n : ℝ) :=
            (show (m'' : ℝ) ≤ m by exact_mod_cast (by omega : m'' ≤ m)).trans hm_α
          -- Order-isomorphisms `eV : Fin n'' ≃o Vc` and `eE : Fin m'' ≃o Ec`!
          let eV : Fin n'' ≃o ↥Vc := Vc.orderIsoOfFin rfl
          let eE : Fin m'' ≃o ↥Ec := Ec.orderIsoOfFin rfl
          -- Combine `M₀|_{E₁}` with any `M' : KHypergraph k n'' m''` on `(Vc, Ec)`.
          let graft (M' : KHypergraph k n'' m'') : KHypergraph k n' m := fun j ↦
            if hj : j ∈ E₁ then M₀ j
            else
              let j' : Fin m'' := eE.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
              (M' j').trans ⟨fun v ↦ (eV v).1, fun a b h ↦ eV.injective (Subtype.ext h)⟩
          have hgraft_inj : Function.Injective graft := fun M₁ M₂ h ↦ funext fun j' ↦
            Function.Embedding.ext fun idx ↦ by
              let j := (eE j').1
              have hj : j ∉ E₁ := (Finset.mem_sdiff.mp (eE j').2).2
              have heq := congrArg (fun M ↦ M j idx) h
              simp only [graft, hj, ↓reduceDIte, Function.Embedding.trans_apply] at heq
              have hsymm : eE.symm ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩ = j' :=
                eE.symm_apply_apply j'
              rw [hsymm] at heq
              exact eV.injective (Subtype.ext heq)
          -- Show `sameComp M₀ (graft M')` for every `M'`, and every `M` with `sameComp M₀ M` equals
          -- `graft M'` for a unique `M'`!
          have hreach_same : ∀ M : KHypergraph k n' m,
              (∀ j ∈ E₁, M j = M₀ j) → (∀ j ∉ E₁, Disjoint (edgeSet (M j)) V₁) →
              sameComp M₀ M := fun M hE₁ hEc ↦ by
            have hfwd : ∀ (L : ℕ) {a} (wk : (incidenceGraph M₀).Walk (Sum.inl u) a),
                wk.length ≤ L → (incidenceGraph M).Reachable (Sum.inl u) a := by
              intro L; induction L with
              | zero => intro a wk hL; cases wk with | nil => exact .refl _ | cons _ _ => simp at hL
              | succ L ihL =>
                intro a wk hL
                rcases walk_unsnoc wk with ⟨rfl, _⟩ | ⟨prev, wp, hadj, hlen⟩
                · exact .refl _
                · have hr_prev := ihL wp (by omega)
                  have hadj_M : (incidenceGraph M).Adj prev a := by
                    cases prev with
                    | inl v =>
                      cases a with
                      | inl _ => simp at hadj
                      | inr j =>
                        have hrv : (incidenceGraph M₀).Reachable (Sum.inl u) (Sum.inl v) := ⟨wp⟩
                        have hjE : j ∈ E₁ := (mem_rightComp_iff M₀ u j).mpr
                          (hrv.trans (SimpleGraph.Adj.reachable hadj))
                        rw [incidenceGraph_adj_inl_inr, hE₁ j hjE]
                        exact (incidenceGraph_adj_inl_inr M₀ v j).mp hadj
                    | inr j =>
                      cases a with
                      | inr _ => simp at hadj
                      | inl v =>
                        have hjE : j ∈ E₁ := (mem_rightComp_iff M₀ u j).mpr ⟨wp⟩
                        rw [incidenceGraph_adj_inr_inl, hE₁ j hjE]
                        exact (incidenceGraph_adj_inr_inl M₀ j v).mp hadj
                  exact hr_prev.trans (SimpleGraph.Adj.reachable hadj_M)
            have hbwd : ∀ (L : ℕ) {a} (wk : (incidenceGraph M).Walk (Sum.inl u) a),
                wk.length ≤ L → (incidenceGraph M₀).Reachable (Sum.inl u) a := by
              intro L; induction L with
              | zero => intro a wk hL; cases wk with | nil => exact .refl _ | cons _ _ => simp at hL
              | succ L ihL =>
                intro a wk hL
                rcases walk_unsnoc wk with ⟨rfl, _⟩ | ⟨prev, wp, hadj, hlen⟩
                · exact .refl _
                · have hr_prev := ihL wp (by omega)
                  have hadj_0 : (incidenceGraph M₀).Adj prev a := by
                    cases prev with
                    | inl v =>
                      cases a with
                      | inl _ => simp at hadj
                      | inr j =>
                        have hvV : v ∈ V₁ := (mem_leftComp_iff M₀ u v).mpr hr_prev
                        have hjE : j ∈ E₁ := by_contra fun hjnot ↦
                          Finset.disjoint_left.mp (hEc j hjnot)
                            ((mem_edgeSet_iff _ _).mpr
                              ((incidenceGraph_adj_inl_inr M v j).mp hadj)) hvV
                        rw [incidenceGraph_adj_inl_inr, ← hE₁ j hjE]
                        exact (incidenceGraph_adj_inl_inr M v j).mp hadj
                    | inr j =>
                      cases a with
                      | inr _ => simp at hadj
                      | inl v =>
                        have hjE : j ∈ E₁ := (mem_rightComp_iff M₀ u j).mpr hr_prev
                        rw [incidenceGraph_adj_inr_inl, ← hE₁ j hjE]
                        exact (incidenceGraph_adj_inr_inl M j v).mp hadj
                  exact hr_prev.trans (SimpleGraph.Adj.reachable hadj_0)
            have hv_eq : leftComp M₀ u = leftComp M u := by
              ext v; simp only [mem_leftComp_iff]
              exact ⟨fun ⟨w⟩ ↦ hfwd _ w le_rfl, fun ⟨w⟩ ↦ hbwd _ w le_rfl⟩
            have hj_eq : rightComp M₀ u = rightComp M u := by
              ext j; simp only [mem_rightComp_iff]
              exact ⟨fun ⟨w⟩ ↦ hfwd _ w le_rfl, fun ⟨w⟩ ↦ hbwd _ w le_rfl⟩
            exact ⟨hv_eq, hj_eq, fun j hj ↦ (hE₁ j hj).symm⟩
          have hfiber_eq : step1Set.filter (sameComp M₀) = Finset.univ.image graft := by
            ext M; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
            refine ⟨fun ⟨_, hV, hE, hagree⟩ ↦ ?_, fun ⟨M', hEq⟩ ↦ ?_⟩
            · have hdisj_j : ∀ j ∉ E₁, ∀ idx : Fin k, M j idx ∈ Vc := fun j hj idx ↦ by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hvV ↦ hj ?_⟩
                change j ∈ rightComp M₀ u
                rw [hE, mem_rightComp_iff]
                have hrv : (incidenceGraph M).Reachable (Sum.inl u) (Sum.inl (M j idx)) :=
                  (mem_leftComp_iff M u _).mp (hV ▸ hvV)
                exact hrv.trans (SimpleGraph.Adj.reachable
                  ((incidenceGraph_adj_inl_inr M _ j).mpr ⟨idx, rfl⟩))
              let M' : KHypergraph k n'' m'' := fun j' ↦
                ⟨fun idx ↦ eV.symm ⟨M (eE j').1 idx,
                    hdisj_j (eE j').1 (Finset.mem_sdiff.mp (eE j').2).2 idx⟩,
                 fun a b h ↦ (M (eE j').1).injective
                    (congrArg Subtype.val (eV.symm.injective h))⟩
              refine ⟨M', funext fun j ↦ Function.Embedding.ext fun idx ↦ ?_⟩
              by_cases hj : j ∈ E₁
              · simp [graft, hj, hagree j hj]
              · simp only [graft, hj, ↓reduceDIte, Function.Embedding.trans_apply, M']
                change (eV (eV.symm ⟨M (eE (eE.symm _)).1 idx, _⟩)).1 = M j idx
                simp
            · subst hEq
              have hsc : sameComp M₀ (graft M') := hreach_same (graft M')
                (fun j hj ↦ by simp [graft, hj])
                (fun j hj ↦ Finset.disjoint_left.mpr fun v hve hvV ↦ by
                  obtain ⟨idx, rfl⟩ := (mem_edgeSet_iff _ _).mp hve
                  simp only [graft, hj, ↓reduceDIte, Function.Embedding.trans_apply] at hvV
                  exact (Finset.mem_sdiff.mp (eV _).2).2 hvV)
              exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsc.1 ▸ hUP₀,
                by simp [compRType_eq_card, ← hsc.2.1, ← hr₀]⟩, hsc⟩
          -- Map `U \ P ⊆ Vc` and `rest` along `eV.symm` to `Fin n''`!
          let pullSet (S : Finset (Fin n')) : Finset (Fin n'') :=
            Finset.univ.filter fun v' ↦ (eV v').1 ∈ S
          have hpull_card : ∀ S ⊆ Vc, (pullSet S).card = S.card := fun S hS ↦ by
            rw [← Fintype.card_coe, ← Fintype.card_coe]
            exact Fintype.card_congr
              { toFun := fun (s : ↥(pullSet S)) ↦
                  (⟨(eV s.1).1, (Finset.mem_filter.mp s.2).2⟩ : ↥S)
                invFun := fun (v : ↥S) ↦ ⟨eV.symm ⟨v.1, hS v.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [v.2]⟩⟩
                left_inv := fun s ↦ Subtype.ext (eV.symm_apply_apply s.1)
                right_inv := fun v ↦ Subtype.ext <| by
                  change (eV (eV.symm ⟨v.1, hS v.2⟩)).1 = v.1; simp }
          have hUP_Vc : U \ P ⊆ Vc := fun v hv ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,
            fun hvV ↦ (Finset.mem_sdiff.mp hv).2 (hUP₀ ▸ Finset.mem_inter.mpr
              ⟨(Finset.mem_sdiff.mp hv).1, hvV⟩)⟩
          have hpull_sdiff : ∀ S T : Finset (Fin n'), pullSet (S \ T) = pullSet S \ pullSet T :=
            fun S T ↦ by ext v'; simp [pullSet]
          have hpull_min : ∀ (S : Finset (Fin n')) (hSV : S ⊆ Vc) (hSne : S.Nonempty),
              ∃ hPne : (pullSet S).Nonempty, (eV ((pullSet S).min' hPne)).1 = S.min' hSne :=
            fun S hSV hSne ↦ by
              let vmin := S.min' hSne
              let pmin := eV.symm ⟨vmin, hSV (Finset.min'_mem S hSne)⟩
              have hpmin : pmin ∈ pullSet S := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by simp [pmin, vmin, Finset.min'_mem S hSne]⟩
              refine ⟨⟨pmin, hpmin⟩, ?_⟩
              have heq : (pullSet S).min' ⟨pmin, hpmin⟩ = pmin := le_antisymm
                (Finset.min'_le _ _ hpmin)
                (Finset.le_min' _ _ _ fun v' hv' ↦ by
                  have hle : (⟨vmin, hSV (Finset.min'_mem S hSne)⟩ : ↥Vc) ≤ eV v' :=
                    Finset.min'_le S _ (Finset.mem_filter.mp hv').2
                  simpa [pmin] using eV.symm.monotone hle)
              simp [heq, pmin, vmin]
          have hpull_canon : ∀ (S : Finset (Fin n')) (L : List (Finset (Fin n'))),
              S ⊆ Vc → IsCanonicalPartition S L →
              IsCanonicalPartition (pullSet S) (L.map pullSet) ∧ (∀ Q ∈ L, Q ⊆ Vc) := by
            intro S L; induction L generalizing S with
            | nil =>
              intro _ h
              have hS0 : S = ∅ := h
              simp [hS0, pullSet]
            | cons Q tl ihtl =>
              intro hSV ⟨hSne, hQS, hmin, htl⟩
              obtain ⟨hPne, hmin_eq⟩ := hpull_min S hSV hSne
              have hsdV : S \ Q ⊆ Vc := Finset.sdiff_subset.trans hSV
              obtain ⟨hc_tl, hall_tl⟩ := ihtl (S \ Q) hsdV htl
              refine ⟨⟨hPne, fun v' hv' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  hQS (Finset.mem_filter.mp hv').2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmin_eq.symm ▸ hmin⟩,
                hpull_sdiff S Q ▸ hc_tl⟩, fun R hR ↦ ?_⟩
              rcases List.mem_cons.mp hR with rfl | hmem
              · exact hQS.trans hSV
              · exact hall_tl R hmem
          obtain ⟨hcanon', hrest_Vc⟩ := hpull_canon (U \ P) rest hUP_Vc hcanon_rest
          -- Graph isomorphism between `incidenceGraph M'` and the `(Vc, Ec)` components of
          -- `incidenceGraph (graft M')`!
          have hgraft_reach : ∀ (M' : KHypergraph k n'' m'') (v' : Fin n'')
            (b' : Fin n'' ⊕ Fin m''),
              (incidenceGraph (graft M')).Reachable (Sum.inl (eV v').1)
                (Sum.map (fun w ↦ (eV w).1) (fun j ↦ (eE j).1) b') ↔
              (incidenceGraph M').Reachable (Sum.inl v') b' := fun M' v' b' ↦ by
            let emb : Fin n'' ⊕ Fin m'' → Fin n' ⊕ Fin m :=
              Sum.map (fun w ↦ (eV w).1) (fun j ↦ (eE j).1)
            have hadj : ∀ x y, (incidenceGraph (graft M')).Adj (emb x) (emb y) ↔
                (incidenceGraph M').Adj x y := fun x y ↦ by
              cases x with
              | inl w =>
                cases y with
                | inl _ => simp [emb]
                | inr j' =>
                  have hj : (eE j').1 ∉ E₁ := (Finset.mem_sdiff.mp (eE j').2).2
                  simp only [emb, Sum.map_inl, Sum.map_inr, incidenceGraph_adj_inl_inr, graft, hj,
                    ↓reduceDIte, Function.Embedding.trans_apply]
                  have hs : eE.symm ⟨(eE j').1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩ =
                    j' :=
                    eE.symm_apply_apply j'
                  rw [hs]
                  exact ⟨fun ⟨idx, h⟩ ↦ ⟨idx, eV.injective (Subtype.ext h)⟩,
                    fun ⟨idx, h⟩ ↦ ⟨idx, congrArg Subtype.val (congrArg eV h)⟩⟩
              | inr j' =>
                cases y with
                | inr _ => simp [emb]
                | inl w =>
                  have hj : (eE j').1 ∉ E₁ := (Finset.mem_sdiff.mp (eE j').2).2
                  simp only [emb, Sum.map_inl, Sum.map_inr, incidenceGraph_adj_inr_inl, graft, hj,
                    ↓reduceDIte, Function.Embedding.trans_apply]
                  have hs : eE.symm ⟨(eE j').1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩⟩ =
                    j' :=
                    eE.symm_apply_apply j'
                  rw [hs]
                  exact ⟨fun ⟨idx, h⟩ ↦ ⟨idx, eV.injective (Subtype.ext h)⟩,
                    fun ⟨idx, h⟩ ↦ ⟨idx, congrArg Subtype.val (congrArg eV h)⟩⟩
            have hsc : sameComp M₀ (graft M') := hreach_same (graft M')
              (fun j hj ↦ by simp [graft, hj])
              (fun j hj ↦ Finset.disjoint_left.mpr fun v hve hvV ↦ by
                obtain ⟨idx, rfl⟩ := (mem_edgeSet_iff _ _).mp hve
                simp only [graft, hj, ↓reduceDIte, Function.Embedding.trans_apply] at hvV
                exact (Finset.mem_sdiff.mp (eV _).2).2 hvV)
            have hstays : ∀ a, (incidenceGraph (graft M')).Reachable (emb (Sum.inl v')) a →
                ∃ c, emb c = a := fun a hr ↦ by
              cases a with
              | inl w =>
                have hw : w ∈ Vc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, fun hwV ↦ by
                  have hgw : w ∈ leftComp (graft M') u := hsc.1 ▸ hwV
                  have hrv : (eV v').1 ∈ leftComp M₀ u := hsc.1.symm ▸
                    (mem_leftComp_iff _ u _).mpr (((mem_leftComp_iff _ u w).mp hgw).trans hr.symm)
                  exact (Finset.mem_sdiff.mp (eV v').2).2 hrv⟩
                exact ⟨Sum.inl (eV.symm ⟨w, hw⟩), by simp [emb]⟩
              | inr j =>
                have hj : j ∈ Ec := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjE ↦ by
                  have hgj : j ∈ rightComp (graft M') u := hsc.2.1 ▸ hjE
                  have hrv : (eV v').1 ∈ leftComp M₀ u := hsc.1.symm ▸
                    (mem_leftComp_iff _ u _).mpr (((mem_rightComp_iff _ u j).mp hgj).trans hr.symm)
                  exact (Finset.mem_sdiff.mp (eV v').2).2 hrv⟩
                exact ⟨Sum.inr (eE.symm ⟨j, hj⟩), by simp [emb]⟩
            refine ⟨fun ⟨wk⟩ ↦ ?_, fun ⟨wk⟩ ↦ ⟨wk.map ⟨emb, fun h ↦ (hadj _ _).mpr h⟩⟩⟩
            have hpull_wk : ∀ (L : ℕ) {a : Fin n' ⊕ Fin m}
                (q : (incidenceGraph (graft M')).Walk (emb (Sum.inl v')) a)
                (c : Fin n'' ⊕ Fin m''), emb c = a →
                q.length ≤ L → (incidenceGraph M').Reachable (Sum.inl v') c := by
              intro L; induction L with
              | zero =>
                intro a q c hca hL
                rcases walk_unsnoc q with ⟨rfl, _⟩ | ⟨_, _, _, hlen⟩
                · cases c with
                  | inl w =>
                    have : w = v' := eV.injective (Subtype.ext (Sum.inl.inj hca))
                    subst this; exact .refl _
                  | inr _ => cases hca
                · omega
              | succ L ihL =>
                intro a q c hca hL
                rcases walk_unsnoc q with ⟨rfl, _⟩ | ⟨prev, qp, hpa, hlen⟩
                · cases c with
                  | inl w =>
                    have : w = v' := eV.injective (Subtype.ext (Sum.inl.inj hca))
                    subst this; exact .refl _
                  | inr _ => cases hca
                · obtain ⟨c_prev, hc_prev⟩ := hstays prev ⟨qp⟩
                  have hr_p := ihL qp c_prev hc_prev (by omega)
                  rw [← hc_prev, ← hca] at hpa
                  exact hr_p.trans (SimpleGraph.Adj.reachable ((hadj _ _).mp hpa))
            exact hpull_wk wk.length wk b' rfl le_rfl
          have hpull_ccPart : ∀ (M' : KHypergraph k n'' m'') (S : Finset (Fin n')), S ⊆ Vc →
              (ccPart (graft M') S).map pullSet = ccPart M' (pullSet S) := fun M' S ↦ by
            induction hc : S.card using Nat.strong_induction_on generalizing S with
            | ind c ihc =>
              intro hSV
              by_cases hSne : S.Nonempty
              · obtain ⟨hPne, hmin_eq⟩ := hpull_min S hSV hSne
                have hinter : pullSet (S ∩ leftComp (graft M') (S.min' hSne)) =
                    pullSet S ∩ leftComp M' ((pullSet S).min' hPne) := by
                  ext w'; simp only [pullSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
                    true_and, mem_leftComp_iff, ← hmin_eq]
                  exact and_congr_right fun _ ↦ hgraft_reach M' _ (Sum.inl w')
                let Q := S ∩ leftComp (graft M') (S.min' hSne)
                have hlt : (S \ Q).card < c := hc ▸ Finset.card_lt_card
                  (Finset.sdiff_ssubset Finset.inter_subset_left
                    ⟨_, Finset.mem_inter.mpr ⟨Finset.min'_mem S hSne, mem_leftComp_self _ _⟩⟩)
                rw [ccPart_of_nonempty (graft M') hSne, List.map_cons,
                  ccPart_of_nonempty M' hPne, ihc _ hlt (S \ Q) rfl (Finset.sdiff_subset.trans hSV),
                  hpull_sdiff, hinter]
              · have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
                have hp0 : pullSet S = ∅ := by ext v'; simp [pullSet, h0]
                rw [hp0, h0, ccPart_empty, ccPart_empty, List.map_nil]
          have hpull_rType : ∀ (M' : KHypergraph k n'' m'') (Q : Finset (Fin n')), Q ⊆ Vc →
              partRType (graft M') Q = partRType M' (pullSet Q) := fun M' Q hQV ↦ by
            have hsc : sameComp M₀ (graft M') := hreach_same (graft M')
              (fun j hj ↦ by simp [graft, hj])
              (fun j hj ↦ Finset.disjoint_left.mpr fun v hve hvV ↦ by
                obtain ⟨idx, rfl⟩ := (mem_edgeSet_iff _ _).mp hve
                simp only [graft, hj, ↓reduceDIte, Function.Embedding.trans_apply] at hvV
                exact (Finset.mem_sdiff.mp (eV _).2).2 hvV)
            have hj_in_Ec : ∀ j ∈ rightTouch (graft M') Q, j ∈ Ec := fun j hj ↦ by
              obtain ⟨v, hvQ, hvj⟩ := (mem_rightTouch_iff _ Q j).mp hj
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjE ↦ ?_⟩
              have hgj : j ∈ rightComp (graft M') u := hsc.2.1 ▸ hjE
              have hvV : v ∈ leftComp M₀ u := hsc.1.symm ▸ (mem_leftComp_iff _ u v).mpr
                (((mem_rightComp_iff _ u j).mp hgj).trans hvj.symm)
              exact (Finset.mem_sdiff.mp (hQV hvQ)).2 hvV
            rw [partRType_eq_card, partRType_eq_card, ← Fintype.card_coe, ← Fintype.card_coe]
            refine Fintype.card_congr
              { toFun := fun s ↦
                  ⟨eE.symm ⟨s.1, hj_in_Ec s.1 s.2⟩, by
                    rw [mem_rightTouch_iff]
                    obtain ⟨v, hvQ, hvj⟩ := (mem_rightTouch_iff _ Q s.1).mp s.2
                    refine ⟨eV.symm ⟨v, hQV hvQ⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hvQ]⟩, ?_⟩
                    exact (hgraft_reach M' (eV.symm ⟨v, hQV hvQ⟩)
                      (Sum.inr (eE.symm ⟨s.1, hj_in_Ec s.1 s.2⟩))).mp (by simpa using hvj)⟩
                invFun := fun s' ↦
                  ⟨(eE s'.1).1, by
                    rw [mem_rightTouch_iff]
                    obtain ⟨v', hv', hvj'⟩ := (mem_rightTouch_iff _ _ s'.1).mp s'.2
                    exact ⟨(eV v').1, (Finset.mem_filter.mp hv').2,
                      (hgraft_reach M' v' (Sum.inr s'.1)).mpr hvj'⟩⟩
                left_inv := fun s ↦ Subtype.ext (by simp)
                right_inv := fun s' ↦ Subtype.ext (by simp) }
          have hfull_sub_img : fullSet.filter (sameComp M₀) ⊆
              (Finset.univ.filter fun M' : KHypergraph k n'' m'' ↦
                ccPart M' (pullSet (U \ P)) = rest.map pullSet ∧
                HasRType M' (rest.map pullSet) rrest).image graft := fun M hM ↦ by
            have hstep : M ∈ step1Set.filter (sameComp M₀) := Finset.mem_filter.mpr
              ⟨hfull_sub (Finset.mem_filter.mp hM).1, (Finset.mem_filter.mp hM).2⟩
            rw [hfiber_eq, Finset.mem_image] at hstep
            obtain ⟨M', _, rfl⟩ := hstep
            obtain ⟨hcc, hrt⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hM).1).2
            rw [ccPart_of_nonempty (graft M') hU] at hcc
            rw [hasRType_iff] at hrt
            obtain ⟨hPeq, hrest_eq⟩ := List.cons.inj hcc
            have hrt_rest : rest.map (partRType (graft M')) = rrest := (List.cons.inj hrt).2
            refine Finset.mem_image.mpr ⟨M', Finset.mem_filter.mpr ⟨Finset.mem_univ M', ?_, ?_⟩,
              rfl⟩
            · rw [← hpull_ccPart M' (U \ P) hUP_Vc, ← hPeq, hrest_eq]
            · simp only [hasRType_iff, List.map_map]
              rw [← hrt_rest]
              exact List.map_congr_left fun Q hQ ↦ (hpull_rType M' Q (hrest_Vc Q hQ)).symm
          have hih := ih hkn'' hn''_hi hm''_α hrem'' hk_rem'' (pullSet (U \ P))
            (rest.map pullSet) rrest (by simp [hplen']) hrlen' hrrest_pos hcanon'
          have hprod_eq : (List.zipWith (fun (Q : Finset (Fin n'')) (ri : ℕ) ↦
              (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((ri : ℝ) / 2) *
                (2 * (k : ℝ) * ((Q.card - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (Q.card - 1))
              (rest.map pullSet) rrest).prod = fRest := by
            dsimp only [fRest]
            congr 1
            have : ∀ (L : List (Finset (Fin n'))) (R : List ℕ), (∀ Q ∈ L, Q ⊆ Vc) →
                List.zipWith (fun (Q : Finset (Fin n'')) (ri : ℕ) ↦
                  (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((ri : ℝ) / 2) *
                    (2 * (k : ℝ) * ((Q.card - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (Q.card - 1))
                  (L.map pullSet) R =
                List.zipWith (fun (Q : Finset (Fin n')) (ri : ℕ) ↦
                  (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((ri : ℝ) / 2) *
                    (2 * (k : ℝ) * ((Q.card - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (Q.card - 1)) L R := by
              intro L; induction L with
              | nil => simp
              | cons Q tl ihtl =>
                intro R hall; cases R with
                | nil => simp
                | cons ri rtl =>
                  simp only [List.map_cons, List.zipWith_cons_cons,
                    hpull_card Q (hall Q List.mem_cons_self),
                    ihtl rtl (fun X hX ↦ hall X (List.mem_cons_of_mem _ hX))]
            exact this rest rrest hrest_Vc
          rw [hprod_eq] at hih
          let : Nonempty (KHyperedge k n'') := ⟨Fin.castLEEmb hkn''⟩
          have htot'' : (0 : ℝ) < Fintype.card (KHypergraph k n'' m'') :=
            Nat.cast_pos.mpr Fintype.card_pos
          simp only [randomHypergraphPMF_apply_toReal, Finset.sum_const, nsmul_eq_mul,
            ← div_eq_mul_inv,
            div_le_iff₀ htot''] at hih
          have hcard_fiber : (step1Set.filter (sameComp M₀)).card =
              Fintype.card (KHypergraph k n'' m'') := by
            rw [hfiber_eq, Finset.card_image_of_injective _ hgraft_inj, Finset.card_univ]
          calc ((fullSet.filter (sameComp M₀)).card : ℝ)
              ≤ ((Finset.univ.filter fun M' : KHypergraph k n'' m'' ↦
                  ccPart M' (pullSet (U \ P)) = rest.map pullSet ∧
                  HasRType M' (rest.map pullSet) rrest).card : ℝ) := by
                exact_mod_cast (Finset.card_le_card hfull_sub_img).trans Finset.card_image_le
            _ ≤ fRest * ((step1Set.filter (sameComp M₀)).card : ℝ) := by
                rwa [hcard_fiber]
        -- Double-sum over `M₀ ∈ step1Set` using the equivalence relation `sameComp`!
        have hsc_symm : ∀ {a b}, sameComp a b → sameComp b a := fun ⟨h1, h2, h3⟩ ↦
          ⟨h1.symm, h2.symm, fun j hj ↦ (h3 j (h2.symm ▸ hj)).symm⟩
        have hsc_trans : ∀ {a b c}, sameComp a b → sameComp b c → sameComp a c :=
          fun ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩ ↦
            ⟨h1.trans g1, h2.trans g2, fun j hj ↦ (h3 j hj).trans (g3 j (h2 ▸ hj))⟩
        have hsc_refl : ∀ a, sameComp a a := fun _ ↦ ⟨rfl, rfl, fun _ _ ↦ rfl⟩
        have hcard_full_le : (fullSet.card : ℝ) ≤ fRest * (step1Set.card : ℝ) := by
          have hsame_fiber : ∀ M ∈ step1Set,
              step1Set.filter (sameComp M) = step1Set.filter (fun M₀ ↦ sameComp M₀ M) :=
                fun M _ ↦ by
            ext M₀; simp only [Finset.mem_filter]
            exact and_congr_right fun _ ↦ ⟨hsc_symm, hsc_symm⟩
          have hpos_fib : ∀ M ∈ step1Set, 0 < ((step1Set.filter (sameComp M)).card : ℝ) :=
            fun M hM ↦ Nat.cast_pos.mpr
              (Finset.card_pos.mpr ⟨M, Finset.mem_filter.mpr ⟨hM, hsc_refl M⟩⟩)
          have hlhs : (fullSet.card : ℝ) =
              ∑ M₀ ∈ step1Set, ((fullSet.filter (sameComp M₀)).card : ℝ) /
                ((step1Set.filter (sameComp M₀)).card : ℝ) := by
            have h1 : ∀ M ∈ fullSet,
                ∑ M₀ ∈ step1Set,
                  (if sameComp M₀ M then ((step1Set.filter (sameComp M₀)).card : ℝ)⁻¹ else 0) = 1 :=
              fun M hM ↦ by
                have hcongr : ∀ M₀ ∈ step1Set,
                    (if sameComp M₀ M then ((step1Set.filter (sameComp M₀)).card : ℝ)⁻¹ else 0) =
                    (if sameComp M M₀ then ((step1Set.filter (sameComp M)).card : ℝ)⁻¹ else 0) :=
                  fun M₀ _ ↦ by
                    by_cases h : sameComp M₀ M
                    · have heq : step1Set.filter (sameComp M₀) = step1Set.filter (sameComp M) := by
                        ext X; simp only [Finset.mem_filter]
                        exact and_congr_right fun _ ↦ ⟨fun hx ↦ hsc_trans (hsc_symm h) hx,
                          fun hx ↦ hsc_trans h hx⟩
                      rw [ite_eq_left h, ite_eq_left (hsc_symm h), heq]
                    · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hsc_symm h'))]
                rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter, Finset.sum_const,
                  nsmul_eq_mul, mul_inv_cancel₀ (hpos_fib M (hfull_sub hM)).ne']
            calc (fullSet.card : ℝ) = ∑ _M ∈ fullSet, (1 : ℝ) := by simp
              _ = ∑ M ∈ fullSet, ∑ M₀ ∈ step1Set,
                    if sameComp M₀ M then ((step1Set.filter (sameComp M₀)).card : ℝ)⁻¹ else 0 :=
                  Finset.sum_congr rfl fun M hM ↦ (h1 M hM).symm
              _ = ∑ M₀ ∈ step1Set, ((fullSet.filter (sameComp M₀)).card : ℝ) /
                    ((step1Set.filter (sameComp M₀)).card : ℝ) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun M₀ _ ↦ ?_
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
          have hrhs : (step1Set.card : ℝ) =
              ∑ M₀ ∈ step1Set, ((step1Set.filter (sameComp M₀)).card : ℝ) /
                ((step1Set.filter (sameComp M₀)).card : ℝ) := by
            rw [Finset.sum_congr rfl fun M₀ hM₀ ↦ div_self (hpos_fib M₀ hM₀).ne']; simp
          rw [hlhs, hrhs, Finset.mul_sum]
          exact Finset.sum_le_sum fun M₀ hM₀ ↦ by
            rw [← mul_div_assoc, div_le_div_iff_of_pos_right (hpos_fib M₀ hM₀)]
            exact hfiber_bound M₀ hM₀
        -- Finally bound `step1Set` by Lemma 5.4 on `P`!
        have hstep1_sub : step1Set ⊆ Finset.univ.filter (fun M : KHypergraph k n' m ↦
            (ccPart M P).length = 1 ∧ HasRTotalType M P r₁) := fun M hM ↦ by
          obtain ⟨hUP, hr1⟩ := (Finset.mem_filter.mp hM).2
          have hPne : P.Nonempty := ⟨u, huP⟩
          have hPsub : P ⊆ leftComp M u := hUP ▸ Finset.inter_subset_right
          have hpmin_comp : leftComp M (P.min' hPne) = leftComp M u :=
            leftComp_eq_of_mem M (hPsub (Finset.min'_mem P hPne))
          have hinter : P ∩ leftComp M (P.min' hPne) = P :=
            Finset.inter_eq_left.mpr (hpmin_comp.symm ▸ hPsub)
          have hccP : ccPart M P = [P] := by
            rw [ccPart_of_nonempty M hPne, hinter, Finset.sdiff_self, ccPart_empty]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ M, by simp [hccP], ?_⟩
          rw [hasRTotalType_iff, hccP, List.map_singleton, List.sum_singleton,
            partRType_eq_compRType M huP hPsub, hr1]
        have hstep1_prob : (∑ M ∈ step1Set, ((randomHypergraphPMF k n' m hkn') M).toReal) ≤ f₁ :=
          (Finset.sum_le_sum_of_subset_of_nonneg hstep1_sub fun _ _ _ ↦
            ENNReal.toReal_nonneg).trans <| by
              simpa only [pmf_toOuterMeasure_eq_sum_filter] using
                single_comp_rType_prob_le hk hkn' hn'_lo hn'_hi hα hm_α r₁ P
        have htot_pos : (0 : ℝ) < Fintype.card (KHypergraph k n' m) :=
          Nat.cast_pos.mpr Fintype.card_pos
        simp only [randomHypergraphPMF_apply_toReal, Finset.sum_const, nsmul_eq_mul,
          ← div_eq_mul_inv] at hstep1_prob ⊢
        calc (fullSet.card : ℝ) / (Fintype.card (KHypergraph k n' m) : ℝ)
            ≤ fRest * ((step1Set.card : ℝ) / (Fintype.card (KHypergraph k n' m) : ℝ)) := by
              rw [← mul_div_assoc]
              exact div_le_div_of_nonneg_right hcard_full_le htot_pos.le
          _ ≤ fRest * f₁ := mul_le_mul_of_nonneg_left hstep1_prob
              (prod_zipWith_nonneg _ hfac_nn rest rrest)
          _ = f₁ * fRest := mul_comm _ _

/-- Number of lists `rs : List ℕ` of fixed length `t` with `rs.sum = s` is `(s + t - 1).choose s ≤
(s + t).choose t ≤ 2 ^ (s + t)`. -/
lemma card_nat_lists_eq_choose : ∀ (t s : ℕ),
    Fintype.card {f : Fin t → Fin (s + 1) // ∑ i : Fin t, (f i).val = s} ≤
      Nat.choose (s + t) t := by
  intro t
  induction t with
  | zero =>
    intro s; rcases s with _ | s
    · simp
    · have hempty : IsEmpty {f : Fin 0 → Fin (s + 2) // ∑ i : Fin 0, (f i).val = s + 1} :=
        ⟨fun ⟨_, h⟩ ↦ by simp at h⟩
      simp
  | succ t ih =>
    intro s
    -- Classify `f : Fin (t + 1) → Fin (s + 1)` by `(f 0).val = a ∈ {0, ..., s}`!
    let fiber (a : Fin (s + 1)) :=
      {g : Fin t → Fin (s - a.val + 1) // ∑ i : Fin t, (g i).val = s - a.val}
    have hcard : Fintype.card {f : Fin (t + 1) → Fin (s + 1) // ∑ i, (f i).val = s} =
        ∑ a : Fin (s + 1), Fintype.card (fiber a) := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun ⟨f, hf⟩ ↦
            ⟨f 0, ⟨fun i ↦ ⟨(f i.succ).val, by
                rw [Fin.sum_univ_succ] at hf
                have hle : (f i.succ).val ≤ ∑ j : Fin t, (f j.succ).val :=
                  Finset.single_le_sum (f := fun j : Fin t ↦ (f j.succ).val)
                    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
                omega⟩,
              by rw [Fin.sum_univ_succ] at hf; dsimp; omega⟩⟩
          invFun := fun ⟨a, ⟨g, hg⟩⟩ ↦
            ⟨Fin.cons a (fun i ↦ ⟨(g i).val, by have := (g i).isLt; omega⟩), by
              rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
              have := a.isLt; omega⟩
          left_inv := fun ⟨f, _⟩ ↦ Subtype.ext <| funext fun i ↦
            Fin.cases rfl (fun _ ↦ Fin.ext rfl) i
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦
            Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun _ ↦ Fin.ext rfl))) }
    have hhockey : ∀ S : ℕ, ∑ j ∈ Finset.range (S + 1), Nat.choose (j + t) t ≤
        Nat.choose (S + t + 1) (t + 1) := by
      intro S; induction S with
      | zero => simp
      | succ S ihS =>
        rw [Finset.sum_range_succ, show S + 1 + t + 1 = (S + t + 1) + 1 by omega,
          show S + 1 + t = S + t + 1 by omega, Nat.choose_succ_succ (S + t + 1) t]
        linarith [ihS]
    rw [hcard]
    calc ∑ a : Fin (s + 1), Fintype.card (fiber a)
        ≤ ∑ a : Fin (s + 1), Nat.choose (s - a.val + t) t :=
          Finset.sum_le_sum fun a _ ↦ ih (s - a.val)
      _ = ∑ j ∈ Finset.range (s + 1), Nat.choose (j + t) t := by
          refine Finset.sum_bij (fun (a : Fin (s + 1)) _ ↦ s - a.val)
            (fun a _ ↦ Finset.mem_range.mpr (by omega))
            (fun a₁ _ a₂ _ h ↦ Fin.ext (by have := a₁.isLt; have := a₂.isLt; omega))
            (fun j hj ↦ ⟨⟨s - j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _,
              by have := Finset.mem_range.mp hj; dsimp; omega⟩)
            (fun _ _ ↦ rfl)
      _ ≤ Nat.choose (s + (t + 1)) (t + 1) := by
          rw [show s + (t + 1) = s + t + 1 by omega]; exact hhockey s

/-- **Lemma 5.5 (Valid canonical partition `R`-total-type bound)** (`\label{lem:comb:t-part}`,
`files/05-hypergraphs.tex:120–124`; see `README.md` `## Formalization Notes` and
`not_tPart_rTotalType_unvalidated`): for `1 ≤ k ≤ n`, `n ≥ 4`, `0 < α ≤ 1 / (2 e ^ 3 k ^ 2)`,
`r : ℕ`, `U ⊆ Fin n` of size `ℓ = U.card`, and any **valid** canonical partition `parts` of `U`
(`|U_i| ≥ 2` for every `U_i ∈ parts`, with `t = parts.length`),
`Pr_{M ~ 𝒢_{k, α}(n)}[ccPart M U = parts ∧ HasRTotalType M U r] ≤
(32 e k ^ 2 α) ^ (r / 2) * (2 k / n) ^ (ℓ - t) * ∏_i (ℓ_i - 1) ^ (ℓ_i - 1)`. -/
theorem valid_tPart_rTotalType_prob_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn4 : 4 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / (2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2)))
    (r : ℕ) (U : Finset (Fin n)) (parts : List (Finset (Fin n)))
    (hcanon : IsCanonicalPartition U parts) (hvalid : IsValidPartition parts) :
    (((randomHypergraphPMF k n ⌊α * (n : ℝ)⌋₊ hkn).toOuterMeasure
      {M | ccPart M U = parts ∧ HasRTotalType M U r}).toReal) ≤
      (32 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r : ℝ) / 2) *
        (2 * (k : ℝ) / (n : ℝ)) ^ (U.card - parts.length) *
        ((parts.map fun P ↦ ((P.card - 1 : ℕ) : ℝ) ^ (P.card - 1)).prod) := by
  classical
  rw [pmf_toOuterMeasure_eq_sum_filter]
  have hα_pos : 0 < α := hα.1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hbase2_pos : 0 < 2 * Real.exp 1 * (k : ℝ) ^ 2 * α := by positivity
  have hbase32_pos : 0 < 32 * Real.exp 1 * (k : ℝ) ^ 2 * α := by positivity
  set m : ℕ := ⌊α * (n : ℝ)⌋₊
  let D := randomHypergraphPMF k n m hkn
  let t := parts.length
  have hm_α : (m : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
  have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he3_ge8 : (8 : ℝ) ≤ (Real.exp 1) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he2.le 3
  -- Handle `m = 0` separately (includes the case `k > n / 2` where `α * n < 1`).
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · cases parts with
    | nil =>
      have hU0 : U = ∅ := hcanon
      subst hU0
      simp only [List.length_nil, Finset.card_empty, Nat.sub_self, pow_zero, mul_one,
        List.map_nil, List.prod_nil]
      rcases Nat.eq_zero_or_pos r with rfl | hr_pos
      · simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
        calc ∑ M ∈ Finset.univ.filter _, (D M).toReal
            ≤ ∑ M, (D M).toReal := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
          _ = 1 := by
              have h := congrArg ENNReal.toReal D.tsum_coe
              rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ D.apply_ne_top _,
                ENNReal.toReal_one] at h
      · have hempty : Finset.univ.filter (fun M : KHypergraph k n m ↦
            ccPart M ∅ = [] ∧ HasRTotalType M ∅ r) = ∅ := by
          ext M; simp [hasRTotalType_iff, ccPart_empty, hr_pos.ne]
        rw [hempty, Finset.sum_empty]; positivity
    | cons P rest =>
      have hP2 : 2 ≤ P.card := hvalid P List.mem_cons_self
      obtain ⟨hU, _, _, _⟩ := hcanon
      have hempty : Finset.univ.filter (fun M : KHypergraph k n m ↦
          ccPart M U = P :: rest ∧ HasRTotalType M U r) = ∅ := by
        ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]
        intro hcc _
        rw [ccPart_of_nonempty M hU] at hcc
        have hPeq := (List.cons.inj hcc).1
        have hr0 : compRType M (U.min' hU) = 0 := Nat.eq_zero_of_le_zero <| by
          rw [compRType_eq_card]; exact (Finset.card_le_univ _).trans_eq (by simp [hm0])
        rw [leftComp_eq_singleton_of_compRType_zero M hr0] at hPeq
        have hle1 : P.card ≤ 1 := hPeq ▸ (Finset.card_le_card Finset.inter_subset_right).trans_eq
          (Finset.card_singleton _)
        omega
      rw [hempty, Finset.sum_empty]
      refine mul_nonneg (by positivity) (List.prod_nonneg fun x hx ↦ ?_)
      rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; positivity
  -- Now `m ≥ 1`, so `16 * k ^ 2 ≤ n`, giving both `n - k * m ≥ n / 2 + 1` and `n - k * m ≥ k`!
  have h16k2 : 16 * (k : ℝ) ^ 2 ≤ (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ α * (n : ℝ) := (show (1 : ℝ) ≤ m by exact_mod_cast hm_pos).trans hm_α
    have hden : 16 * (k : ℝ) ^ 2 ≤ 2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (k : ℝ)]
    have hα_le : α ≤ 1 / (16 * (k : ℝ) ^ 2) :=
      hα.2.trans (one_div_le_one_div_of_le (by positivity) hden)
    have hmul := mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg n)
    have h2 : (1 : ℝ) ≤ (n : ℝ) / (16 * (k : ℝ) ^ 2) :=
      h1.trans (hmul.trans_eq (by ring))
    exact (one_le_div (by positivity)).mp h2
  have hkm_le : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) / 16 := by
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hden : 16 * (k : ℝ) ≤ 2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 := by nlinarith
    have hα_le : α ≤ 1 / (16 * (k : ℝ)) :=
      hα.2.trans (one_div_le_one_div_of_le (by positivity) hden)
    calc (k : ℝ) * (m : ℝ) ≤ (k : ℝ) * (α * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_α (Nat.cast_nonneg k)
      _ = ((k : ℝ) * α) * (n : ℝ) := by ring
      _ ≤ ((k : ℝ) * (1 / (16 * (k : ℝ)))) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα_le (Nat.cast_nonneg k))
            (Nat.cast_nonneg n)
      _ = (n : ℝ) / 16 := by field_simp [(Nat.cast_pos.mpr hk).ne']
  have hn4_r : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hrem : (n : ℝ) / 2 + 1 ≤ (n : ℝ) - (k : ℝ) * (m : ℝ) := by linarith
  have hk_rem : (k : ℝ) ≤ (n : ℝ) - (k : ℝ) * (m : ℝ) := by
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  -- Every valid realization has `R`-type `rs = [r_1, ..., r_t]` with `r_i ≥ 1` and `∑ r_i = r`,
  -- so `t ≤ r`.
  by_cases htr : r < t
  · have hempty : Finset.univ.filter (fun M : KHypergraph k n m ↦
        ccPart M U = parts ∧ HasRTotalType M U r) = ∅ := by
      ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hcc hrt
      rw [hasRTotalType_iff, hcc] at hrt
      have hall1 : ∀ P ∈ parts, 1 ≤ partRType M P := fun P hP ↦ by
        obtain ⟨u, _, hPeq⟩ := (mem_ccPart_iff M U P).mp (hcc ▸ hP)
        have hP2 : 2 ≤ P.card := hvalid P hP
        obtain ⟨v, hvP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        have hsub : P ⊆ leftComp M v := by
          rw [leftComp_eq_of_mem M (Finset.mem_inter.mp (hPeq ▸ hvP)).2]
          exact hPeq ▸ Finset.inter_subset_right
        rw [partRType_eq_compRType M hvP hsub]
        by_contra h0
        have hr0 : compRType M v = 0 := by omega
        rw [leftComp_eq_singleton_of_compRType_zero M hr0] at hsub
        have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v)
        omega
      have hsum_aux : ∀ L : List (Finset (Fin n)), (∀ P ∈ L, 1 ≤ partRType M P) →
          L.length ≤ (L.map (partRType M)).sum := by
        intro L; induction L with
        | nil => simp
        | cons Q tl ihtl =>
          intro hall
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hall Q List.mem_cons_self
          have h2 := ihtl (fun R hR ↦ hall R (List.mem_cons_of_mem _ hR))
          omega
      have hsum_ge := hsum_aux parts hall1
      omega
    rw [hempty, Finset.sum_empty]
    refine mul_nonneg (by positivity) (List.prod_nonneg fun x hx ↦ ?_)
    rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; positivity
  have ht_le_r : t ≤ r := not_lt.mp htr
  -- Union bound over `f : {f : Fin t → Fin (r + 1) // ∑ (f i).val = r}` with `∀ i, 1 ≤ (f i).val`!
  let CompIdx := {f : Fin t → Fin (r + 1) // ∑ i : Fin t, (f i).val = r}
  let listOf (f : CompIdx) : List ℕ := List.ofFn fun i : Fin t ↦ (f.1 i).val
  let compEvt (f : CompIdx) : Finset (KHypergraph k n m) :=
    if ∀ r₁ ∈ listOf f, 1 ≤ r₁ then
      Finset.univ.filter fun M ↦ ccPart M U = parts ∧ HasRType M parts (listOf f)
    else ∅
  have hsub : Finset.univ.filter (fun M : KHypergraph k n m ↦
        ccPart M U = parts ∧ HasRTotalType M U r) ⊆
      (Finset.univ : Finset CompIdx).biUnion compEvt := fun M hM ↦ by
    obtain ⟨hcc, hrt⟩ := (Finset.mem_filter.mp hM).2
    rw [hasRTotalType_iff, hcc] at hrt
    have hall1 : ∀ i : Fin t, 1 ≤ partRType M (parts[i.val]) := fun i ↦ by
      let P := parts[i.val]
      have hP : P ∈ parts := List.getElem_mem i.isLt
      obtain ⟨u, _, hPeq⟩ := (mem_ccPart_iff M U P).mp (hcc ▸ hP)
      have hP2 : 2 ≤ P.card := hvalid P hP
      obtain ⟨v, hvP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      have hsubP : P ⊆ leftComp M v := by
        rw [leftComp_eq_of_mem M (Finset.mem_inter.mp (hPeq ▸ hvP)).2]
        exact hPeq ▸ Finset.inter_subset_right
      rw [partRType_eq_compRType M hvP hsubP]
      by_contra h0
      rw [leftComp_eq_singleton_of_compRType_zero M (by omega)] at hsubP
      have := (Finset.card_le_card hsubP).trans_eq (Finset.card_singleton v); omega
    have hsum_fn : ∑ i : Fin t, partRType M parts[i.val] = r := by
      have : (List.ofFn fun i : Fin t ↦ partRType M parts[i.val]) = parts.map (partRType M) :=
        List.ext_getElem (by simp [t]) fun i _ _ ↦ by simp
      rw [← List.sum_ofFn, this, hrt]
    let f : CompIdx := ⟨fun i ↦ ⟨partRType M parts[i.val], Nat.lt_succ_of_le <| by
      rw [← hsum_fn]
      exact Finset.single_le_sum (f := fun j : Fin t ↦ partRType M parts[j.val])
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)⟩,
      hsum_fn⟩
    have hlist_eq : listOf f = parts.map (partRType M) :=
      List.ext_getElem (by simp [listOf, t]) fun i _ _ ↦ by simp [listOf, f]
    have hpos_f : ∀ r₁ ∈ listOf f, 1 ≤ r₁ := fun r₁ hr₁ ↦ by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr₁; exact hall1 i
    exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ f, by
      dsimp only [compEvt]; rw [ite_eq_left hpos_f]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ M, hcc, (hasRType_iff M _ _).mpr hlist_eq.symm⟩⟩
  let perFactor : ℝ := (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r : ℝ) / 2) *
    (2 * (k : ℝ) / (n : ℝ)) ^ (U.card - t) *
    ((parts.map fun P ↦ ((P.card - 1 : ℕ) : ℝ) ^ (P.card - 1)).prod)
  have hzip_prod : ∀ (L : List (Finset (Fin n))) (R : List ℕ),
      L.length = R.length → (∀ Q ∈ L, 1 ≤ Q.card) →
      (List.zipWith (fun (Q : Finset (Fin n)) (ri : ℕ) ↦
        (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((ri : ℝ) / 2) *
          (2 * (k : ℝ) * ((Q.card - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (Q.card - 1)) L R).prod =
      (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((R.sum : ℝ) / 2) *
        (2 * (k : ℝ) / (n : ℝ)) ^ ((L.map Finset.card).sum - L.length) *
        ((L.map fun Q ↦ ((Q.card - 1 : ℕ) : ℝ) ^ (Q.card - 1)).prod) := by
    intro L; induction L with
    | nil => intro R hlen _; cases R with | nil => simp | cons _ _ => simp at hlen
    | cons Q tl ihtl =>
      intro R hlen hge1
      cases R with
      | nil => simp at hlen
      | cons ri rtl =>
        have hQ1 : 1 ≤ Q.card := hge1 Q List.mem_cons_self
        have htl_ge : tl.length ≤ (tl.map Finset.card).sum := by
          have haux : ∀ X : List (Finset (Fin n)), (∀ Y ∈ X, 1 ≤ Y.card) →
              X.length ≤ (X.map Finset.card).sum := by
            intro X; induction X with
            | nil => simp
            | cons Y ys ihy =>
              intro hall
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have := hall Y List.mem_cons_self
              have := ihy (fun Z hZ ↦ hall Z (List.mem_cons_of_mem _ hZ)); omega
          exact haux tl fun X hX ↦ hge1 X (List.mem_cons_of_mem _ hX)
        simp only [List.zipWith_cons_cons, List.prod_cons,
          ihtl rtl (Nat.succ.inj hlen) (fun X hX ↦ hge1 X (List.mem_cons_of_mem _ hX)),
          List.sum_cons, List.map_cons, List.length_cons]
        have hsub_add : Q.card + (tl.map Finset.card).sum - (tl.length + 1) =
            (Q.card - 1) + ((tl.map Finset.card).sum - tl.length) := by omega
        have hrpow : (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ (((ri + rtl.sum : ℕ) : ℝ) / 2) =
            (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((ri : ℝ) / 2) *
            (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((rtl.sum : ℝ) / 2) := by
          rw [← Real.rpow_add (by positivity)]; congr 1; push_cast; ring
        have hfacQ : (2 * (k : ℝ) * ((Q.card - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (Q.card - 1) =
            (2 * (k : ℝ) / (n : ℝ)) ^ (Q.card - 1) * ((Q.card - 1 : ℕ) : ℝ) ^ (Q.card - 1) := by
          rw [← mul_pow]; congr 1; ring
        rw [hsub_add, pow_add, hrpow, hfacQ]; ring
  have hper_f : ∀ f : CompIdx, (∑ M ∈ compEvt f, (D M).toReal) ≤ perFactor := fun f ↦ by
    dsimp only [compEvt]
    split_ifs with hpos_f
    · have hsum_f : (listOf f).sum = r := by dsimp only [listOf]; rw [List.sum_ofFn, f.2]
      have htp := tPart_fixed_rType_prob_le hk hα t hkn le_rfl hm_α hrem hk_rem
        U parts (listOf f) rfl (by simp [listOf]) hpos_f hcanon
      rw [pmf_toOuterMeasure_eq_sum_filter] at htp
      refine htp.trans_eq ?_
      rw [hzip_prod parts (listOf f) (by simp [listOf, t])
        (fun Q hQ ↦ by have := hvalid Q hQ; omega), hsum_f, hcanon.sum_card]
    · rw [Finset.sum_empty]; dsimp only [perFactor]
      refine mul_nonneg (by positivity) (List.prod_nonneg fun x hx ↦ ?_)
      rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; positivity
  have hcount_4r : (Fintype.card CompIdx : ℝ) ≤ (4 : ℝ) ^ r := by
    have hnat : Fintype.card CompIdx ≤ 4 ^ r := by
      calc Fintype.card CompIdx ≤ Nat.choose (r + t) t := card_nat_lists_eq_choose t r
        _ ≤ ∑ j ∈ Finset.range (r + t + 1), Nat.choose (r + t) j :=
            Finset.single_le_sum (f := Nat.choose (r + t)) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_range.mpr (by omega))
        _ = 2 ^ (r + t) := Nat.sum_range_choose (r + t)
        _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ r := by rw [pow_mul]; norm_num
    exact_mod_cast hnat
  have h4_merge : (4 : ℝ) ^ r * (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r : ℝ) / 2) =
      (32 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r : ℝ) / 2) := by
    have h4 : (4 : ℝ) ^ r = (16 : ℝ) ^ ((r : ℝ) / 2) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [h4, ← Real.mul_rpow (by norm_num) (by positivity)]
    congr 1; ring
  calc ∑ M ∈ Finset.univ.filter _, (D M).toReal
      ≤ ∑ f : CompIdx, ∑ M ∈ compEvt f, (D M).toReal :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
          (sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg)
    _ ≤ ∑ _f : CompIdx, perFactor := Finset.sum_le_sum fun f _ ↦ hper_f f
    _ = (Fintype.card CompIdx : ℝ) * perFactor := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (4 : ℝ) ^ r * perFactor := mul_le_mul_of_nonneg_right hcount_4r (by
        dsimp [perFactor]; refine mul_nonneg (by positivity) (List.prod_nonneg fun x hx ↦ ?_)
        rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; positivity)
    _ = _ := by dsimp only [perFactor, t]; rw [← mul_assoc, ← mul_assoc, h4_merge]

end MultiComponentBounds

end Papers.arxiv_2207_07158
