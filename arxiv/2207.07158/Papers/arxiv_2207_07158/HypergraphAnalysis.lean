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
public import Papers.arxiv_2207_07158.HypergraphPartitions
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

/-- Canonical-partition counting bound of fixed `L`-type `ls = [ℓ_1, ..., ℓ_t]` (`∀ ℓ_i ≥ 2`,
`∑ ℓ_i = U.card = ℓ`): `N(U, ls) * ∏ (ℓ_i - 1) ^ (ℓ_i - 1) ≤ (e * U.card) ^ (U.card - ls.length)`
(`files/05-hypergraphs.tex:158–160`). -/
private lemma card_canonicalPartitions_of_lType_mul_le {n : ℕ} :
    ∀ (ls : List ℕ) (U : Finset (Fin n)),
      (∀ a ∈ ls, 2 ≤ a) → ls.sum = U.card →
      ∀ (S : Finset (Fin ls.length → Finset (Fin n))),
        (∀ f ∈ S, IsCanonicalPartition U (List.ofFn f) ∧ (List.ofFn f).map Finset.card = ls) →
        (S.card : ℝ) * ((ls.map fun a ↦ ((a - 1 : ℕ) : ℝ) ^ (a - 1)).prod) ≤
          (Real.exp 1 * (U.card : ℝ)) ^ (U.card - ls.length) := by
  classical
  intro ls
  induction ls with
  | nil =>
    intro U _ hsum S _
    simp only [List.sum_nil] at hsum
    have hU0 : U = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hU0
    simp only [List.length_nil, List.map_nil, List.prod_nil, mul_one, Finset.card_empty,
      Nat.sub_self, pow_zero]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp)
  | cons a tl ih =>
    intro U hge2 hsum S hS
    have ha2 : 2 ≤ a := hge2 a List.mem_cons_self
    have htl_ge2 : ∀ x ∈ tl, 2 ≤ x := fun x hx ↦ hge2 x (List.mem_cons_of_mem _ hx)
    simp only [List.sum_cons] at hsum
    have hU_card_ge : a ≤ U.card := by omega
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    let u := U.min' hUne
    let Pchoices := (U.erase u).powersetCard (a - 1)
    -- Every valid `f : Fin (tl.length + 1) → Finset (Fin n)` picks `Q = f 0 \ {u} ∈ Pchoices` and
    -- `g = Fin.tail f` a canonical partition of `U \ insert u Q` of L-type `tl`!
    let Good (W : Finset (Fin n)) (L : List ℕ) :=
      Finset.univ.filter fun f : Fin L.length → Finset (Fin n) ↦
        IsCanonicalPartition W (List.ofFn f) ∧ (List.ofFn f).map Finset.card = L
    have hS_le : (S.card : ℝ) ≤ ((Good U (a :: tl)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun f hf ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ f, hS f hf⟩
    refine (mul_le_mul_of_nonneg_right hS_le (List.prod_nonneg fun x hx ↦ by
      rw [List.mem_map] at hx; obtain ⟨_, _, rfl⟩ := hx; positivity)).trans ?_
    have hsplit : (Good U (a :: tl)).card = ∑ Q ∈ Pchoices, (Good (U \ insert u Q) tl).card := by
      rw [← Fintype.card_coe]
      have hsig : ∑ Q ∈ Pchoices, (Good (U \ insert u Q) tl).card =
          Fintype.card (Σ Q : {Q // Q ∈ Pchoices}, {g // g ∈ Good (U \ insert u Q.1) tl}) := by
        rw [Fintype.card_sigma, ← Finset.sum_coe_sort Pchoices]
        exact Finset.sum_congr rfl fun _ _ ↦ (Fintype.card_coe _).symm
      rw [hsig]
      refine Fintype.card_congr
        { toFun := fun s ↦
            have hmem := (Finset.mem_filter.mp s.2).2
            have hof : List.ofFn s.1 = s.1 0 :: List.ofFn (Fin.tail s.1) := List.ofFn_succ
            have hc' : IsCanonicalPartition U (s.1 0 :: List.ofFn (Fin.tail s.1)) := hof ▸ hmem.1
            have hf0U : s.1 0 ⊆ U := hc'.2.1
            have huf0 : u ∈ s.1 0 := hc'.2.2.1
            have hctl : IsCanonicalPartition (U \ s.1 0) (List.ofFn (Fin.tail s.1)) := hc'.2.2.2
            have hcons : (s.1 0).card :: (List.ofFn (Fin.tail s.1)).map Finset.card = a :: tl := by
              simpa only [hof, List.map_cons] using hmem.2
            have hQmem : (s.1 0).erase u ∈ Pchoices := Finset.mem_powersetCard.mpr
              ⟨Finset.erase_subset_erase u hf0U,
                by rw [Finset.card_erase_of_mem huf0, (List.cons.inj hcons).1]⟩
            have hins : insert u ((s.1 0).erase u) = s.1 0 := Finset.insert_erase huf0
            ⟨⟨(s.1 0).erase u, hQmem⟩, ⟨Fin.tail s.1, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hins.symm ▸ hctl, (List.cons.inj hcons).2⟩⟩⟩
          invFun := fun ⟨⟨Q, hQ⟩, ⟨g, hg⟩⟩ ↦
            have ⟨hQU, hQc⟩ := Finset.mem_powersetCard.mp hQ
            have huQ : u ∉ Q := fun h ↦ (Finset.mem_erase.mp (hQU h)).1 rfl
            have ⟨hcg, hmg⟩ := (Finset.mem_filter.mp hg).2
            let f : Fin (tl.length + 1) → Finset (Fin n) := Fin.cons (insert u Q) g
            have htail : (fun i : Fin tl.length ↦ f i.succ) = g := funext fun _ ↦ rfl
            ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [List.ofFn_succ, htail]
              exact ⟨hUne, Finset.insert_subset_iff.mpr
                ⟨Finset.min'_mem U hUne, hQU.trans (Finset.erase_subset u U)⟩,
                Finset.mem_insert_self u Q, hcg⟩,
              by rw [List.ofFn_succ, List.map_cons, htail, show f 0 = insert u Q from rfl,
                   Finset.card_insert_of_notMem huQ, hQc, show a - 1 + 1 = a by omega, hmg]⟩⟩
          left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| by
            have ⟨hc, _⟩ := (Finset.mem_filter.mp hf).2
            rw [List.ofFn_succ] at hc
            obtain ⟨_, _, huf0, _⟩ := hc
            funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i
            exact Finset.insert_erase huf0
          right_inv := fun ⟨⟨Q, hQ⟩, ⟨g, _⟩⟩ ↦ by
            have huQ : u ∉ Q := fun h ↦
              (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hQ).1 h)).1 rfl
            refine Sigma.ext (Subtype.ext (Finset.erase_insert huQ))
              ((Subtype.heq_iff_coe_eq fun _ ↦ by
                simp only [Fin.cons_zero, Finset.erase_insert huQ]).mpr rfl) }
    have htl_ge_len : tl.length ≤ tl.sum := by
      have haux : ∀ L : List ℕ, (∀ x ∈ L, 2 ≤ x) → L.length ≤ L.sum := by
        intro L; induction L with
        | nil => simp
        | cons x xs ihx =>
          intro hall
          simp only [List.length_cons, List.sum_cons]
          have := hall x List.mem_cons_self
          have := ihx (fun y hy ↦ hall y (List.mem_cons_of_mem _ hy)); omega
      exact haux tl htl_ge2
    have hP_bound : (Pchoices.card : ℝ) * ((a - 1 : ℕ) : ℝ) ^ (a - 1) ≤
        (Real.exp 1 * (U.card : ℝ)) ^ (a - 1) := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.min'_mem U hUne)]
      refine (choose_mul_pow_self_le (U.card - 1) (a - 1)).trans
        (pow_le_pow_left₀ (by positivity) ?_ (a - 1))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le U.card 1) (Real.exp_pos 1).le
    change ((Good U (a :: tl)).card : ℝ) * _ ≤ _
    rw [hsplit, Nat.cast_sum, List.map_cons, List.prod_cons, ← mul_assoc,
      mul_comm (∑ Q ∈ Pchoices, _) (((a - 1 : ℕ) : ℝ) ^ (a - 1)), mul_assoc, Finset.sum_mul]
    have hper_Q : ∀ Q ∈ Pchoices,
        ((Good (U \ insert u Q) tl).card : ℝ) *
          ((tl.map fun x ↦ ((x - 1 : ℕ) : ℝ) ^ (x - 1)).prod) ≤
        (Real.exp 1 * (U.card : ℝ)) ^ (tl.sum - tl.length) := fun Q hQ ↦ by
      obtain ⟨hQU, hQc⟩ := Finset.mem_powersetCard.mp hQ
      have huQ : u ∉ Q := fun h ↦ (Finset.mem_erase.mp (hQU h)).1 rfl
      have hsubU : insert u Q ⊆ U := Finset.insert_subset_iff.mpr
        ⟨Finset.min'_mem U hUne, hQU.trans (Finset.erase_subset u U)⟩
      have hcard_sd : (U \ insert u Q).card = tl.sum := by
        rw [Finset.card_sdiff_of_subset hsubU, Finset.card_insert_of_notMem huQ, hQc]; omega
      calc ((Good (U \ insert u Q) tl).card : ℝ) * _
          ≤ (Real.exp 1 * ((U \ insert u Q).card : ℝ)) ^ ((U \ insert u Q).card - tl.length) :=
            ih (U \ insert u Q) htl_ge2 hcard_sd.symm (Good (U \ insert u Q) tl)
              (fun _ hg ↦ (Finset.mem_filter.mp hg).2)
        _ ≤ (Real.exp 1 * (U.card : ℝ)) ^ (tl.sum - tl.length) := by
            rw [hcard_sd]
            exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
              (by exact_mod_cast (by omega : tl.sum ≤ U.card)) (Real.exp_pos 1).le) _
    have hsub_split : U.card - (a :: tl).length = (a - 1) + (tl.sum - tl.length) := by
      simp only [List.length_cons]; omega
    calc ((a - 1 : ℕ) : ℝ) ^ (a - 1) * ∑ Q ∈ Pchoices, _
        ≤ ((a - 1 : ℕ) : ℝ) ^ (a - 1) *
            ∑ _Q ∈ Pchoices, (Real.exp 1 * (U.card : ℝ)) ^ (tl.sum - tl.length) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_Q) (by positivity)
      _ = ((Pchoices.card : ℝ) * ((a - 1 : ℕ) : ℝ) ^ (a - 1)) *
            (Real.exp 1 * (U.card : ℝ)) ^ (tl.sum - tl.length) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (Real.exp 1 * (U.card : ℝ)) ^ (a - 1) *
            (Real.exp 1 * (U.card : ℝ)) ^ (tl.sum - tl.length) :=
          mul_le_mul_of_nonneg_right hP_bound (by positivity)
      _ = (Real.exp 1 * (U.card : ℝ)) ^ (U.card - (a :: tl).length) := by
          rw [hsub_split, pow_add]

/-- **Lemma 5.6** (`\label{lem:comb:r}`, `files/05-hypergraphs.tex:146–151`):
for `1 ≤ k ≤ n`, `n ≥ 4`, `0 < α ≤ 1 / (2 e ^ 3 k ^ 2)`, `U ⊆ Fin n` with `ℓ = U.card ≤
n / (4 e k)`, and `r : ℕ`,
`Pr_{M ~ 𝒢_{k, α}(n)}[IsValidPartition (ccPart M U) ∧ HasRTotalType M U r] ≤
2 * (32 e k ^ 2 α) ^ (r / 2) * (32 e k ℓ / n) ^ (ℓ / 2)`. -/
theorem valid_rTotalType_prob_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hn4 : 4 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / (2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2)))
    (r : ℕ) (U : Finset (Fin n)) (hℓ : (U.card : ℝ) ≤ (n : ℝ) / (4 * Real.exp 1 * (k : ℝ))) :
    let ℓ := U.card
    (((randomHypergraphPMF k n ⌊α * (n : ℝ)⌋₊ hkn).toOuterMeasure
      {M | IsValidPartition (ccPart M U) ∧ HasRTotalType M U r}).toReal) ≤
      2 * (32 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r : ℝ) / 2) *
        (32 * Real.exp 1 * (k : ℝ) * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2) := by
  classical
  intro ℓ
  rw [pmf_toOuterMeasure_eq_sum_filter]
  have hα_pos : 0 < α := hα.1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  set m : ℕ := ⌊α * (n : ℝ)⌋₊
  let D := randomHypergraphPMF k n m hkn
  let A : ℝ := (32 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r : ℝ) / 2)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  -- Edge cases `ℓ = 0` and `ℓ = 1`.
  rcases (show ℓ = 0 ∨ ℓ = 1 ∨ 2 ≤ ℓ by omega) with hℓ0 | hℓ1 | hℓ2
  · have hU0 : U = ∅ := Finset.card_eq_zero.mp hℓ0
    simp only [hℓ0, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
      calc ∑ M ∈ Finset.univ.filter _, (D M).toReal
          ≤ ∑ M, (D M).toReal := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
        _ = 1 := by
            have h := congrArg ENNReal.toReal D.tsum_coe
            rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ D.apply_ne_top _,
              ENNReal.toReal_one] at h
        _ ≤ 2 := by norm_num
    · have hempty : Finset.univ.filter (fun M : KHypergraph k n m ↦
          IsValidPartition (ccPart M U) ∧ HasRTotalType M U r) = ∅ := by
        ext M; simp [hU0, ccPart_empty, hasRTotalType_iff, hr_pos.ne]
      rw [hempty, Finset.sum_empty]; positivity
  · have hempty : Finset.univ.filter (fun M : KHypergraph k n m ↦
        IsValidPartition (ccPart M U) ∧ HasRTotalType M U r) = ∅ := by
      ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_and]
      intro hv _
      have hUne : U.Nonempty := Finset.card_pos.mp (by dsimp [ℓ] at hℓ1; omega)
      have hP2 := hv (U ∩ leftComp M (U.min' hUne))
        (by rw [ccPart_of_nonempty M hUne]; exact List.mem_cons_self)
      have hle1 : (U ∩ leftComp M (U.min' hUne)).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hℓ1
      omega
    rw [hempty, Finset.sum_empty]; positivity
  -- Main case `2 ≤ ℓ`: union bound over `t ∈ Icc 1 (ℓ / 2)`, valid L-types `ls`, and partitions!
  let y : ℝ := 2 * Real.exp 1 * (k : ℝ) * (ℓ : ℝ) / (n : ℝ)
  have hy_pos : 0 < y := by dsimp [y]; positivity
  have hy_le_half : y ≤ 1 / 2 := by
    have hmul := (le_div_iff₀ (show 0 < 4 * Real.exp 1 * (k : ℝ) by positivity)).mp hℓ
    dsimp [y]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let tEvt (t : ℕ) : Finset (KHypergraph k n m) :=
    Finset.univ.filter fun M ↦
      (ccPart M U).length = t ∧ IsValidPartition (ccPart M U) ∧ HasRTotalType M U r
  have hsub_t : Finset.univ.filter (fun M : KHypergraph k n m ↦
        IsValidPartition (ccPart M U) ∧ HasRTotalType M U r) ⊆
      (Finset.Icc 1 (ℓ / 2)).biUnion tEvt := fun M hM ↦ by
    obtain ⟨hv, hr⟩ := (Finset.mem_filter.mp hM).2
    let parts := ccPart M U
    have hsum : (parts.map Finset.card).sum = ℓ := (ccPart_isCanonicalPartition M U).sum_card
    have ht_pos : 1 ≤ parts.length := by
      cases hp : parts with
      | nil => simp [hp] at hsum; omega
      | cons _ _ => simp
    have h2t : 2 * parts.length ≤ (parts.map Finset.card).sum := by
      have haux : ∀ L : List (Finset (Fin n)), (∀ P ∈ L, 2 ≤ P.card) →
          2 * L.length ≤ (L.map Finset.card).sum := by
        intro L; induction L with
        | nil => simp
        | cons P tl ih =>
          intro hall
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have := hall P List.mem_cons_self
          have := ih (fun Q hQ ↦ hall Q (List.mem_cons_of_mem _ hQ)); omega
      exact haux parts hv
    exact Finset.mem_biUnion.mpr ⟨parts.length, Finset.mem_Icc.mpr ⟨ht_pos, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ M, rfl, hv, hr⟩⟩
  have hper_t : ∀ t ∈ Finset.Icc 1 (ℓ / 2),
      (∑ M ∈ tEvt t, (D M).toReal) ≤ (4 : ℝ) ^ ℓ * A * y ^ (ℓ - t) := fun t ht ↦ by
    have ht_le : t ≤ ℓ := (Finset.mem_Icc.mp ht).2.trans (Nat.div_le_self ℓ 2)
    let LIdx := {g : Fin t → Fin (ℓ + 1) // ∑ i : Fin t, (g i).val = ℓ}
    let lOf (g : LIdx) : List ℕ := List.ofFn fun i : Fin t ↦ (g.1 i).val
    let lEvt (g : LIdx) : Finset (KHypergraph k n m) :=
      if ∀ a ∈ lOf g, 2 ≤ a then
        Finset.univ.filter fun M ↦
          (ccPart M U).map Finset.card = lOf g ∧ HasRTotalType M U r
      else ∅
    have ht_sub : tEvt t ⊆ (Finset.univ : Finset LIdx).biUnion lEvt := fun M hM ↦ by
      obtain ⟨hlen, hv, hr⟩ := (Finset.mem_filter.mp hM).2
      have hsum_fn : ∑ i : Fin t, ((ccPart M U)[i.val]'(hlen ▸ i.isLt)).card = ℓ := by
        have heq : (List.ofFn fun i : Fin t ↦ ((ccPart M U)[i.val]'(hlen ▸ i.isLt)).card) =
            (ccPart M U).map Finset.card := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp
        rw [← List.sum_ofFn, heq, (ccPart_isCanonicalPartition M U).sum_card]
      let g : LIdx := ⟨fun i ↦ ⟨((ccPart M U)[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm)).card,
        Nat.lt_succ_of_le ((Finset.single_le_sum
          (f := fun j : Fin t ↦ ((ccPart M U)[j.val]'(lt_of_lt_of_eq j.isLt hlen.symm)).card)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum_fn)⟩, hsum_fn⟩
      have hl_eq : (ccPart M U).map Finset.card = lOf g :=
        List.ext_getElem (by simp [lOf, hlen]) fun i _ _ ↦ by simp [lOf, g]
      have hge2 : ∀ a ∈ lOf g, 2 ≤ a := fun a ha ↦ by
        rw [← hl_eq, List.mem_map] at ha; obtain ⟨P, hP, rfl⟩ := ha; exact hv P hP
      exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, by
        dsimp only [lEvt]; rw [ite_eq_left hge2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ M, hl_eq, hr⟩⟩
    have hper_g : ∀ g : LIdx, (∑ M ∈ lEvt g, (D M).toReal) ≤ A * y ^ (ℓ - t) := fun g ↦ by
      dsimp only [lEvt]
      split_ifs with hge2
      · let ls := lOf g
        have hls_len : ls.length = t := by simp [ls, lOf]
        have hls_sum : ls.sum = ℓ := by dsimp only [ls, lOf]; rw [List.sum_ofFn, g.2]
        let Parts := Finset.univ.filter fun f : Fin ls.length → Finset (Fin n) ↦
          IsCanonicalPartition U (List.ofFn f) ∧ (List.ofFn f).map Finset.card = ls
        let pEvt (f : Fin ls.length → Finset (Fin n)) : Finset (KHypergraph k n m) :=
          Finset.univ.filter fun M ↦ ccPart M U = List.ofFn f ∧ HasRTotalType M U r
        have hl_sub : Finset.univ.filter (fun M : KHypergraph k n m ↦
              (ccPart M U).map Finset.card = ls ∧ HasRTotalType M U r) ⊆
            Parts.biUnion pEvt := fun M hM ↦ by
          obtain ⟨hmap, hr⟩ := (Finset.mem_filter.mp hM).2
          have hclen : (ccPart M U).length = ls.length := by
            rw [← List.length_map Finset.card, hmap]
          let f : Fin ls.length → Finset (Fin n) :=
            fun i ↦ (ccPart M U)[i.val]'(lt_of_lt_of_eq i.isLt hclen.symm)
          have hof : List.ofFn f = ccPart M U :=
            List.ext_getElem (by simp [hclen]) fun i _ _ ↦ by simp [f]
          exact Finset.mem_biUnion.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f,
            hof.symm ▸ ccPart_isCanonicalPartition M U, by rw [hof, hmap]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ M, hof.symm, hr⟩⟩
        let prodL : ℝ := (ls.map fun a ↦ ((a - 1 : ℕ) : ℝ) ^ (a - 1)).prod
        have hper_p : ∀ f ∈ Parts,
            (∑ M ∈ pEvt f, (D M).toReal) ≤
              A * (2 * (k : ℝ) / (n : ℝ)) ^ (ℓ - t) * prodL := fun f hf ↦ by
          obtain ⟨hc, hmap⟩ := (Finset.mem_filter.mp hf).2
          have hv : IsValidPartition (List.ofFn f) := fun P hP ↦
            hge2 P.card (by change P.card ∈ ls; rw [← hmap]; exact List.mem_map_of_mem hP)
          have hprod_eq : ((List.ofFn f).map fun P ↦ ((P.card - 1 : ℕ) : ℝ) ^ (P.card - 1)).prod =
              prodL := by
            have hml : (List.ofFn f).map (fun P : Finset (Fin n) ↦
                ((P.card - 1 : ℕ) : ℝ) ^ (P.card - 1)) =
                ((List.ofFn f).map Finset.card).map (fun a ↦ ((a - 1 : ℕ) : ℝ) ^ (a - 1)) := by
              rw [List.map_map]; rfl
            rw [hml, hmap]
          have hl55 := valid_tPart_rTotalType_prob_le hk hkn hn4 hα r U (List.ofFn f) hc hv
          rw [pmf_toOuterMeasure_eq_sum_filter] at hl55
          exact hl55.trans_eq (by rw [List.length_ofFn, hprod_eq, hls_len])
        calc ∑ M ∈ Finset.univ.filter _, (D M).toReal
            ≤ ∑ f ∈ Parts, ∑ M ∈ pEvt f, (D M).toReal :=
              (Finset.sum_le_sum_of_subset_of_nonneg hl_sub fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
                (sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg)
          _ ≤ ∑ _f ∈ Parts, (A * (2 * (k : ℝ) / (n : ℝ)) ^ (ℓ - t) * prodL) :=
              Finset.sum_le_sum hper_p
          _ = (A * (2 * (k : ℝ) / (n : ℝ)) ^ (ℓ - t)) * ((Parts.card : ℝ) * prodL) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (A * (2 * (k : ℝ) / (n : ℝ)) ^ (ℓ - t)) *
                (Real.exp 1 * (ℓ : ℝ)) ^ (ℓ - t) :=
              mul_le_mul_of_nonneg_left
                ((card_canonicalPartitions_of_lType_mul_le ls U hge2 hls_sum Parts
                  (fun _ hf ↦ (Finset.mem_filter.mp hf).2)).trans_eq (by rw [hls_len]))
                (by positivity)
          _ = A * y ^ (ℓ - t) := by
              rw [mul_assoc, ← mul_pow]; congr 2; dsimp [y]; ring
      · rw [Finset.sum_empty]; positivity
    have hcard_L : (Fintype.card LIdx : ℝ) ≤ (4 : ℝ) ^ ℓ := by
      have hnat : Fintype.card LIdx ≤ 4 ^ ℓ := by
        calc Fintype.card LIdx ≤ Nat.choose (ℓ + t) t := card_nat_lists_eq_choose t ℓ
          _ ≤ 2 ^ (ℓ + t) := Nat.choose_le_two_pow (ℓ + t) t
          _ ≤ 2 ^ (2 * ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 ^ ℓ := by rw [pow_mul]; norm_num
      exact_mod_cast hnat
    calc ∑ M ∈ tEvt t, (D M).toReal
        ≤ ∑ g : LIdx, ∑ M ∈ lEvt g, (D M).toReal :=
          (Finset.sum_le_sum_of_subset_of_nonneg ht_sub fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
            (sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg)
      _ ≤ ∑ _g : LIdx, A * y ^ (ℓ - t) := Finset.sum_le_sum fun g _ ↦ hper_g g
      _ = (Fintype.card LIdx : ℝ) * (A * y ^ (ℓ - t)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (4 : ℝ) ^ ℓ * A * y ^ (ℓ - t) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hcard_L (by positivity)
  have hsum_y : ∑ t ∈ Finset.Icc 1 (ℓ / 2), y ^ (ℓ - t) ≤ 2 * y ^ ((ℓ : ℝ) / 2) := by
    let m0 := ℓ - ℓ / 2
    have hm0_ge : (ℓ : ℝ) / 2 ≤ (m0 : ℝ) := by
      have : ℓ ≤ 2 * m0 := by omega
      have hr : (ℓ : ℝ) ≤ 2 * (m0 : ℝ) := by exact_mod_cast this
      linarith
    have hreindex : ∑ t ∈ Finset.Icc 1 (ℓ / 2), y ^ (ℓ - t) =
        y ^ m0 * ∑ j ∈ Finset.range (ℓ / 2), y ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun t _ ↦ ℓ / 2 - t)
        (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ht; omega))
        (fun t₁ h1 t₂ h2 h ↦ by have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
        (fun j hj ↦ ⟨ℓ / 2 - j, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩)
        (fun t ht ↦ by
          rw [← pow_add]; congr 1; have := Finset.mem_Icc.mp ht; omega)
    have hgeom : ∑ j ∈ Finset.range (ℓ / 2), y ^ j ≤ 2 := by
      have hgs := mul_neg_geom_sum y (ℓ / 2)
      have h1 : (1 - y) * ∑ j ∈ Finset.range (ℓ / 2), y ^ j = 1 - y ^ (ℓ / 2) := by linarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (ℓ / 2), y ^ j :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hy_pos.le _
      nlinarith [pow_nonneg hy_pos.le (ℓ / 2)]
    rw [hreindex]
    calc y ^ m0 * ∑ j ∈ Finset.range (ℓ / 2), y ^ j
        ≤ y ^ m0 * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 * y ^ (m0 : ℝ) := by rw [mul_comm, Real.rpow_natCast]
      _ ≤ 2 * y ^ ((ℓ : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hy_pos (by linarith) hm0_ge) (by norm_num)
  have h4ℓ : (4 : ℝ) ^ ℓ * y ^ ((ℓ : ℝ) / 2) =
      (32 * Real.exp 1 * (k : ℝ) * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2) := by
    have h4 : (4 : ℝ) ^ ℓ = (16 : ℝ) ^ ((ℓ : ℝ) / 2) := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
        mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [h4, ← Real.mul_rpow (by norm_num) hy_pos.le]; congr 1; dsimp [y]; ring
  calc ∑ M ∈ Finset.univ.filter _, (D M).toReal
      ≤ ∑ t ∈ Finset.Icc 1 (ℓ / 2), ∑ M ∈ tEvt t, (D M).toReal :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_t fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
          (sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg)
    _ ≤ ∑ t ∈ Finset.Icc 1 (ℓ / 2), (4 : ℝ) ^ ℓ * A * y ^ (ℓ - t) := Finset.sum_le_sum hper_t
    _ = (4 : ℝ) ^ ℓ * A * ∑ t ∈ Finset.Icc 1 (ℓ / 2), y ^ (ℓ - t) := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 : ℝ) ^ ℓ * A * (2 * y ^ ((ℓ : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hsum_y (by positivity)
    _ = 2 * A * ((4 : ℝ) ^ ℓ * y ^ ((ℓ : ℝ) / 2)) := by ring
    _ = _ := by rw [h4ℓ]

/-- Quantitative `α`-explicit bound proved in `files/05-hypergraphs.tex:184–197`: for all
`q ≥ 2`, `k ≥ 2`, `n ≥ k`, `ℓ : ℕ`, and `α ∈ (0, 1 / (128 e ^ 3 k ^ 2 q ^ (2 k)))`,
`h_{k, α}(ℓ, n) ≤ ((128 e k * (32 e k ^ 2 q ^ (2 k) α) ^ (1 / k)) * ℓ / n) ^ (ℓ / 2)`.
Yields both **Lemma 4.2** (`c_h = 128 e k`) and the concluding **Remark** of Section 4 (arbitrary
`c_h > 0` by taking `α₀` small). -/
theorem combParam_le_explicit (q k : ℕ) [NeZero q] (hq : 2 ≤ q) (hk : 2 ≤ k) {n : ℕ} (hkn : k ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ)
      (1 / (128 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k)))) (ℓ : ℕ) :
    combParam q k n α ℓ hkn ≤
      ((128 * Real.exp 1 * (k : ℝ) *
          (32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) * α) ^ ((1 : ℝ) / (k : ℝ))) *
        (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2) := by
  classical
  have : NeZero q := ⟨by omega⟩
  set cα : ℝ := 128 * Real.exp 1 * (k : ℝ) *
    (32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) * α) ^ ((1 : ℝ) / (k : ℝ))
  have hcα_pos : 0 < cα := by
    have : 0 < 32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) * α := by
      have := hα.1; positivity
    dsimp [cα]; positivity
  -- Suffices to bound `combExpect hkn v` for every `v : Fin n → ZMod q` with `‖v‖₀ = ℓ`.
  refine combParam_le_of_forall hkn (by positivity) fun v hv_card ↦ ?_
  · have hα_pos : 0 < α := hα.1
    set m : ℕ := ⌊α * (n : ℝ)⌋₊
    let D := randomHypergraphPMF k n m hkn
    have hD_sum : ∑ M : KHypergraph k n m, (D M).toReal = 1 := by
      have h := congrArg ENNReal.toReal D.tsum_coe
      rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ D.apply_ne_top _, ENNReal.toReal_one] at h
    -- Case `ℓ = 0`: `v = 0`, `X(M) ≤ 1 = RHS`.
    rcases (show ℓ = 0 ∨ ℓ = 1 ∨ 2 ≤ ℓ by omega) with rfl | rfl | hℓ2
    · simp only [Nat.cast_zero, zero_div, Real.rpow_zero]
      have hU0 : vecSupport v = ∅ := Finset.card_eq_zero.mp hv_card
      rw [combExpect_eq_sum]
      calc ∑ M : KHypergraph k n m,
              (D M).toReal * (if IsCycleFree M then ((svalidSolutions M v).card : ℝ) else 0)
          ≤ ∑ M : KHypergraph k n m, (D M).toReal * 1 := Finset.sum_le_sum fun M _ ↦
              mul_le_mul_of_nonneg_left (by
                split_ifs with hcf
                · have hle := (cycleFree_svalid_solutions_prop M hcf v).2 0
                    (by simp [hasRTotalType_iff, hU0, ccPart_empty])
                  simpa using (show ((svalidSolutions M v).card : ℝ) ≤ (q ^ 0 : ℕ) by
                    exact_mod_cast hle)
                · norm_num) ENNReal.toReal_nonneg
        _ = 1 := by simp [hD_sum]
    · -- Case `ℓ = 1`: no partition of a 1-element set is valid, so `combExpect = 0 ≤ RHS`.
      have hzero : combExpect (m := m) hkn v = 0 := by
        rw [combExpect_eq_sum]
        refine Finset.sum_eq_zero fun M _ ↦ ?_
        split_ifs with hcf
        · have hempty : svalidSolutions M v = ∅ := by
            by_contra hne_s
            have hv_part := (cycleFree_svalid_solutions_prop M hcf v).1
              (Finset.nonempty_iff_ne_empty.mpr hne_s)
            have hUne : (vecSupport v).Nonempty := Finset.card_pos.mp (by omega)
            have h2 := hv_part _ (by rw [ccPart_of_nonempty M hUne]; exact List.mem_cons_self)
            have h1 : (vecSupport v ∩ leftComp M ((vecSupport v).min' hUne)).card ≤ 1 :=
              (Finset.card_le_card Finset.inter_subset_left).trans_eq hv_card
            omega
          simp [hempty]
        · simp
      rw [hzero]; positivity
    · -- Case `ℓ ≥ 2`: if `ℓ > k * m`, `svalidSolutions M v = ∅` for every `M`!
      by_cases hℓ_gt : k * m < ℓ
      · have hzero : combExpect (m := m) hkn v = 0 := by
          rw [combExpect_eq_sum]
          refine Finset.sum_eq_zero fun M _ ↦ ?_
          split_ifs with hcf
          · have hempty : svalidSolutions M v = ∅ := by
              by_contra hne_s
              obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne_s
              have hsv := (mem_svalidSolutions_iff M v s).mp hs
              have hsub : vecSupport v ⊆ Finset.univ.biUnion (fun i : Fin m ↦ edgeSet (M i)) :=
                fun u hu ↦ by
                  have hvu : v u ≠ 0 := (mem_vecSupport_iff v u).mp hu
                  rw [← hsv.2, hypergraphTransposeMul_apply] at hvu
                  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvu
                  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
                  by_cases hMr : M i r = u
                  · exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
                      (mem_edgeSet_iff _ _).mpr ⟨r, hMr⟩⟩
                  · simp [hMr] at hr
              have hle : ℓ ≤ k * m := by
                calc ℓ = (vecSupport v).card := hv_card.symm
                  _ ≤ (Finset.univ.biUnion fun i : Fin m ↦ edgeSet (M i)).card :=
                      Finset.card_le_card hsub
                  _ ≤ ∑ i : Fin m, (edgeSet (M i)).card := Finset.card_biUnion_le
                  _ = k * m := by simp [mul_comm]
              omega
            simp [hempty]
          · simp
        rw [hzero]; positivity
      -- Now `2 ≤ ℓ ≤ k * m`, so `m ≥ 1`, `n ≥ 4`, and `ℓ ≤ n / (4 e k)` automatically!
      have hℓ_le_km : ℓ ≤ k * m := not_lt.mp hℓ_gt
      have hm_pos : 1 ≤ m := by
        by_contra h0; have hm0 : m = 0 := by omega
        rw [hm0, Nat.mul_zero] at hℓ_le_km; omega
      have hq2k_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (2 * k) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q))
      have he_ge1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hα_l56 : α ∈ Set.Ioc (0 : ℝ) (1 / (2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2)) :=
        ⟨hα.1, hα.2.le.trans (one_div_le_one_div_of_le (by positivity) <| by
          have : 2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 ≤
              128 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 * 1 := by
            nlinarith [pow_pos (Real.exp_pos 1) 3, sq_nonneg (k : ℝ)]
          exact this.trans (mul_le_mul_of_nonneg_left hq2k_ge1 (by positivity)))⟩
      have hm_α : (m : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
      have hn4 : 4 ≤ n := by
        have h1 : (1 : ℝ) ≤ α * (n : ℝ) := (show (1 : ℝ) ≤ m by exact_mod_cast hm_pos).trans hm_α
        have hα_small : α < 1 / 4 := hα.2.trans (one_div_lt_one_div_of_lt (by norm_num) <| by
          have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by
            have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk
            nlinarith
          have he3 : (1 : ℝ) ≤ (Real.exp 1) ^ 3 := one_le_pow₀ he_ge1
          have hek : (4 : ℝ) ≤ (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 := by
            linarith [mul_le_mul he3 hk2 (by norm_num) (by positivity)]
          calc (4 : ℝ) < 128 * 4 * 1 := by norm_num
            _ ≤ 128 * ((Real.exp 1) ^ 3 * (k : ℝ) ^ 2) * (q : ℝ) ^ (2 * k) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hek (by norm_num)) hq2k_ge1 zero_le_one
                  (by positivity)
            _ = 128 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) := by ring)
        have h4n : (4 : ℝ) < n := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        exact_mod_cast h4n.le
      have hℓ_bound : ((vecSupport v).card : ℝ) ≤ (n : ℝ) / (4 * Real.exp 1 * (k : ℝ)) := by
        rw [hv_card]
        have hα_le : α ≤ 1 / (4 * Real.exp 1 * (k : ℝ) ^ 2) :=
          hα_l56.2.trans (one_div_le_one_div_of_le (by positivity) <| by
            have he2 : (2 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
            have : (4 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
            have hrw : 2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 =
                (2 * (Real.exp 1) ^ 2) * (Real.exp 1 * (k : ℝ) ^ 2) := by ring
            rw [hrw]
            nlinarith [mul_nonneg (Real.exp_pos 1).le (sq_nonneg (k : ℝ))])
        calc (ℓ : ℝ) ≤ (k : ℝ) * (m : ℝ) := by exact_mod_cast hℓ_le_km
          _ ≤ (k : ℝ) * (α * (n : ℝ)) := mul_le_mul_of_nonneg_left hm_α (Nat.cast_nonneg k)
          _ ≤ (k : ℝ) * ((1 / (4 * Real.exp 1 * (k : ℝ) ^ 2)) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg n)) (Nat.cast_nonneg k)
          _ = (n : ℝ) / (4 * Real.exp 1 * (k : ℝ)) := by
              field_simp [(Nat.cast_pos.mpr (by omega : 0 < k)).ne', (Real.exp_pos 1).ne']
      -- Decompose `combExpect hkn v` over `R`-total-type `r ∈ Icc r₀ m`, where `r₀ = (ℓ + k -
      -- 1)/k`.
      let U := vecSupport v
      let r₀ : ℕ := (ℓ + k - 1) / k
      have hr₀_ge : (ℓ : ℝ) / (k : ℝ) ≤ (r₀ : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hnat : ℓ ≤ r₀ * k := by
          have hdm := Nat.div_add_mod (ℓ + k - 1) k
          have hmod := Nat.mod_lt (ℓ + k - 1) (by omega : 0 < k)
          change ℓ ≤ ((ℓ + k - 1) / k) * k
          rw [Nat.mul_comm]; omega
        exact_mod_cast hnat
      have hr_range : ∀ M : KHypergraph k n m, IsCycleFree M → (svalidSolutions M v).Nonempty →
          IsValidPartition (ccPart M U) ∧
          ((ccPart M U).map (partRType M)).sum ∈ Finset.Icc r₀ m := fun M hcf hne_s ↦ by
        have hv_p := (cycleFree_svalid_solutions_prop M hcf v).1 hne_s
        refine ⟨hv_p, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
        · rw [sum_partRType_ccPart_eq_card_rightTouch]
          -- Every `u ∈ U` lies in some `edgeSet (M j)` with `j ∈ rightTouch M U`, so `ℓ ≤ k * r`!
          obtain ⟨s, hs⟩ := hne_s
          have hsv := (mem_svalidSolutions_iff M v s).mp hs
          have hU_sub : U ⊆ (rightTouch M U).biUnion (fun j ↦ edgeSet (M j)) := fun u hu ↦ by
            have hvu : v u ≠ 0 := (mem_vecSupport_iff v u).mp hu
            rw [← hsv.2, hypergraphTransposeMul_apply] at hvu
            obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvu
            obtain ⟨idx, _, hidx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
            by_cases hMj : M j idx = u
            · exact Finset.mem_biUnion.mpr ⟨j, (mem_rightTouch_iff M U j).mpr
                ⟨u, hu, SimpleGraph.Adj.reachable ((incidenceGraph_adj_inl_inr M u j).mpr
                  ⟨idx, hMj⟩)⟩, (mem_edgeSet_iff _ _).mpr ⟨idx, hMj⟩⟩
            · simp [hMj] at hidx
          have hℓ_kr : ℓ ≤ (rightTouch M U).card * k := by
            calc ℓ = U.card := hv_card.symm
              _ ≤ ((rightTouch M U).biUnion fun j ↦ edgeSet (M j)).card :=
                  Finset.card_le_card hU_sub
              _ ≤ ∑ j ∈ rightTouch M U, (edgeSet (M j)).card := Finset.card_biUnion_le
              _ = (rightTouch M U).card * k := by simp
          dsimp only [r₀]
          rw [mul_comm] at hℓ_kr
          exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
        · rw [sum_partRType_ccPart_eq_card_rightTouch]
          exact (Finset.card_le_univ _).trans_eq (by simp)
      let B : ℝ := (32 * Real.exp 1 * (k : ℝ) * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2)
      let W : ℝ := 32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) * α
      have hW_pos : 0 < W := by dsimp [W]; have := hα.1; positivity
      have hW_lt : W < 1 / 4 := by
        have h := mul_lt_mul_of_pos_left hα.2
          (show 0 < 32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) by positivity)
        refine h.trans_le ?_
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hq_ne : (q : ℝ) ^ (2 * k) ≠ 0 := by positivity
        have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have he2 : (1 : ℝ) ≤ (Real.exp 1) ^ 2 := one_le_pow₀ he_ge1
        have hpos : 0 ≤ 128 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) := by positivity
        have hrw : 128 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) =
            (128 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k)) * (Real.exp 1) ^ 2 := by ring
        rw [hrw]; nlinarith
      let ρ : ℝ := Real.sqrt W
      have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hW_pos
      have hρ_lt : ρ < 1 / 2 := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt hW_pos.le hW_lt
      have hcomb_decomp : combExpect (m := m) hkn v ≤
          ∑ r ∈ Finset.Icc r₀ m, (q : ℝ) ^ (k * r) *
            ∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n m ↦
              IsValidPartition (ccPart M U) ∧ HasRTotalType M U r), (D M).toReal := by
        have hrhs_eq : (∑ r ∈ Finset.Icc r₀ m, (q : ℝ) ^ (k * r) *
            ∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n m ↦
              IsValidPartition (ccPart M U) ∧ HasRTotalType M U r), (D M).toReal) =
            ∑ M : KHypergraph k n m, ∑ r ∈ Finset.Icc r₀ m,
              (q : ℝ) ^ (k * r) *
                (if M ∈ Finset.univ.filter (fun M' : KHypergraph k n m ↦
                    IsValidPartition (ccPart M' U) ∧ HasRTotalType M' U r)
                 then (D M).toReal else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_filter]
          exact congrArg _ (Finset.sum_congr rfl fun M _ ↦ by
            by_cases h : IsValidPartition (ccPart M U) ∧ HasRTotalType M U r <;> simp [h])
        rw [hrhs_eq, combExpect_eq_sum]
        refine Finset.sum_le_sum fun M _ ↦ ?_
        split_ifs with hcf
        · by_cases hne_s : (svalidSolutions M v).Nonempty
          · obtain ⟨hv_p, hr_mem⟩ := hr_range M hcf hne_s
            let rM := ((ccPart M U).map (partRType M)).sum
            have hle_q : ((svalidSolutions M v).card : ℝ) ≤ (q : ℝ) ^ (k * rM) := by
              exact_mod_cast (cycleFree_svalid_solutions_prop M hcf v).2 rM
                ((hasRTotalType_iff M U rM).mpr rfl)
            have hstep1 : (D M).toReal * ((svalidSolutions M v).card : ℝ) ≤
                (q : ℝ) ^ (k * rM) * (D M).toReal := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hle_q ENNReal.toReal_nonneg
            have hM_in : M ∈ Finset.univ.filter (fun M' : KHypergraph k n m ↦
                IsValidPartition (ccPart M' U) ∧ HasRTotalType M' U rM) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ M, hv_p, (hasRTotalType_iff M U rM).mpr rfl⟩
            refine hstep1.trans ?_
            refine le_trans ?_
              (Finset.single_le_sum
                (f := fun r ↦ (q : ℝ) ^ (k * r) *
                  if M ∈ Finset.univ.filter (fun M' ↦
                      IsValidPartition (ccPart M' U) ∧ HasRTotalType M' U r)
                  then (D M).toReal else 0)
                (fun r _ ↦ mul_nonneg (by positivity) (by split_ifs <;> positivity)) hr_mem)
            rw [ite_eq_left hM_in]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne_s, Finset.card_empty, Nat.cast_zero,
              mul_zero]
            exact Finset.sum_nonneg fun _ _ ↦
              mul_nonneg (by positivity) (by split_ifs <;> positivity)
        · rw [mul_zero]
          exact Finset.sum_nonneg fun _ _ ↦
            mul_nonneg (by positivity) (by split_ifs <;> positivity)
      have hterm_eq : ∀ r : ℕ,
          (q : ℝ) ^ (k * r) * (32 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r : ℝ) / 2) = ρ ^ r :=
        fun r ↦ by
          have hqr : (q : ℝ) ^ (k * r) = ((q : ℝ) ^ (2 * k)) ^ ((r : ℝ) / 2) := by
            rw [← Real.rpow_natCast (q : ℝ) (2 * k), ← Real.rpow_mul (Nat.cast_nonneg q),
              ← Real.rpow_natCast (q : ℝ) (k * r)]
            congr 1; push_cast; ring
          rw [hqr, ← Real.mul_rpow (by positivity) (by positivity),
            show (q : ℝ) ^ (2 * k) * (32 * Real.exp 1 * (k : ℝ) ^ 2 * α) = W by dsimp [W]; ring]
          dsimp [ρ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hW_pos.le]
          congr 1; ring
      have hgeom : ∑ r ∈ Finset.Icc r₀ m, ρ ^ r ≤ 2 * ρ ^ r₀ := by
        by_cases hrm : r₀ ≤ m
        · let emb : ℕ ↪ ℕ := ⟨fun j ↦ r₀ + j, fun a b h ↦ Nat.add_left_cancel h⟩
          have heq : Finset.Icc r₀ m = (Finset.range (m - r₀ + 1)).map emb := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, emb]
            exact ⟨fun ⟨_, _⟩ ↦ ⟨r - r₀, by omega, by change r₀ + (r - r₀) = r; omega⟩,
              fun ⟨j, _, h⟩ ↦ by change r₀ + j = r at h; omega⟩
          have hpow : ∑ j ∈ Finset.range (m - r₀ + 1), ρ ^ emb j =
              ρ ^ r₀ * ∑ j ∈ Finset.range (m - r₀ + 1), ρ ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_add ρ r₀ j
          rw [heq, Finset.sum_map, hpow, mul_comm 2 (ρ ^ r₀)]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hρ_pos.le r₀)
          have hgs := mul_neg_geom_sum ρ (m - r₀ + 1)
          have h1 : (1 - ρ) * ∑ j ∈ Finset.range (m - r₀ + 1), ρ ^ j =
              1 - ρ ^ (m - r₀ + 1) := by linarith
          have hnn : 0 ≤ ∑ j ∈ Finset.range (m - r₀ + 1), ρ ^ j :=
            Finset.sum_nonneg fun _ _ ↦ pow_nonneg hρ_pos.le _
          nlinarith [pow_nonneg hρ_pos.le (m - r₀ + 1)]
        · rw [Finset.Icc_eq_empty_of_lt (not_le.mp hrm), Finset.sum_empty]
          exact mul_nonneg zero_le_two (pow_nonneg hρ_pos.le r₀)
      have hρ_r0 : ρ ^ r₀ ≤ W ^ ((ℓ : ℝ) / (2 * (k : ℝ))) := by
        calc ρ ^ r₀ = W ^ ((r₀ : ℝ) / 2) := by
              dsimp [ρ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hW_pos.le]
              congr 1; ring
          _ ≤ W ^ ((ℓ : ℝ) / (2 * (k : ℝ))) :=
              Real.rpow_le_rpow_of_exponent_ge hW_pos (by linarith) <| by
                rw [show (ℓ : ℝ) / (2 * (k : ℝ)) = ((ℓ : ℝ) / (k : ℝ)) / 2 by ring]
                exact div_le_div_of_nonneg_right hr₀_ge zero_le_two
      have h4_le : (4 : ℝ) ≤ (4 : ℝ) ^ ((ℓ : ℝ) / 2) := by
        conv_lhs => rw [← Real.rpow_one (4 : ℝ)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hℓ2r : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
        linarith
      calc combExpect (m := m) hkn v
          ≤ ∑ r ∈ Finset.Icc r₀ m, (q : ℝ) ^ (k * r) *
              (2 * (32 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r : ℝ) / 2) * B) :=
            hcomb_decomp.trans <| Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
              (by
                have hl56 := valid_rTotalType_prob_le (by omega) hkn hn4 hα_l56 r U hℓ_bound
                dsimp only at hl56
                rw [pmf_toOuterMeasure_eq_sum_filter] at hl56
                exact hl56.trans_eq (by dsimp only [B]; rw [show U.card = ℓ from hv_card]))
              (by positivity)
        _ = 2 * B * ∑ r ∈ Finset.Icc r₀ m, ρ ^ r := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [← hterm_eq r]; ring
        _ ≤ 4 * W ^ ((ℓ : ℝ) / (2 * (k : ℝ))) * B := by
            calc 2 * B * ∑ r ∈ Finset.Icc r₀ m, ρ ^ r
                ≤ 2 * B * (2 * ρ ^ r₀) := mul_le_mul_of_nonneg_left hgeom (by positivity)
              _ ≤ 2 * B * (2 * W ^ ((ℓ : ℝ) / (2 * (k : ℝ)))) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ = 4 * W ^ ((ℓ : ℝ) / (2 * (k : ℝ))) * B := by ring
        _ ≤ (4 : ℝ) ^ ((ℓ : ℝ) / 2) * (W ^ ((1 : ℝ) / (k : ℝ))) ^ ((ℓ : ℝ) / 2) * B := by
            have hW_rw : W ^ ((ℓ : ℝ) / (2 * (k : ℝ))) =
                (W ^ ((1 : ℝ) / (k : ℝ))) ^ ((ℓ : ℝ) / 2) := by
              rw [← Real.rpow_mul hW_pos.le]; congr 1; ring
            rw [← hW_rw]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h4_le (by positivity)) (by positivity)
        _ = (cα * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2) := by
            dsimp only [B, cα, W]
            rw [← Real.mul_rpow (by norm_num) (by positivity),
              ← Real.mul_rpow (by positivity) (by positivity)]
            congr 1; ring

/-- **Lemma 4.2** (`\label{lemma:comb-ub}`, `files/04-lb-proof.tex:48–50`; proved in
`files/05-hypergraphs.tex:183–198`): for all `q ≥ 2` and `k ≥ 2`, there exist `c_h > 0`
(`c_h = 128 * e * k`) and `α₀ > 0` (`α₀ = 1 / (128 * e ^ 3 * k ^ 2 * q ^ (2 * k))`) such that for
all `n ≥ k`, `α ∈ (0, α₀)`, and `ℓ : ℕ`, `h_{k, α}(ℓ, n) ≤ (c_h * ℓ / n) ^ (ℓ / 2)`. -/
theorem combParam_le (q k : ℕ) [NeZero q] (hq : 2 ≤ q) (hk : 2 ≤ k) :
    ∃ c_h : ℝ, 0 < c_h ∧ ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ (n : ℕ) (hkn : k ≤ n) (α : ℝ), α ∈ Set.Ioo (0 : ℝ) α₀ → ∀ ℓ : ℕ,
        combParam q k n α ℓ hkn ≤ (c_h * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2) := by
  refine ⟨128 * Real.exp 1 * (k : ℝ), by positivity,
    1 / (128 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k)), by positivity,
    fun n hkn α hα ℓ ↦ (combParam_le_explicit q k hq hk hkn hα ℓ).trans ?_⟩
  refine Real.rpow_le_rpow (by have := hα.1; positivity) ?_ (by positivity)
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg ℓ))
    (Nat.cast_nonneg n)
  refine mul_le_of_le_one_right (by positivity) (Real.rpow_le_one (by have := hα.1; positivity) ?_
    (by positivity))
  have h := mul_lt_mul_of_pos_left hα.2
    (show 0 < 32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) by positivity)
  refine h.le.trans ?_
  rw [mul_one_div, div_le_one (by positivity)]
  have he2 : (1 : ℝ) ≤ (Real.exp 1) ^ 2 := one_le_pow₀ (Real.one_le_exp zero_le_one)
  have hpos : 0 ≤ 32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) := by positivity
  have hrw : 128 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) =
      4 * (Real.exp 1) ^ 2 * (32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k)) := by ring
  rw [hrw]; nlinarith

/-- **Remark after Theorem 3.3** (`files/04-lb-proof.tex:102–104`, `files/05-hypergraphs.tex:197`):
Lemma 4.2 strengthens to *any* prescribed `c_h > 0` by taking `α₀ > 0` sufficiently small. -/
theorem combParam_le_arbitrary_const (q k : ℕ) [NeZero q] (hq : 2 ≤ q) (hk : 2 ≤ k) {c_h : ℝ}
    (hc_h : 0 < c_h) :
    ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ (n : ℕ) (hkn : k ≤ n) (α : ℝ), α ∈ Set.Ioo (0 : ℝ) α₀ → ∀ ℓ : ℕ,
        combParam q k n α ℓ hkn ≤ (c_h * (ℓ : ℝ) / (n : ℝ)) ^ ((ℓ : ℝ) / 2) := by
  let α₁ : ℝ := 1 / (128 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k))
  let α₂ : ℝ := (c_h / (128 * Real.exp 1 * (k : ℝ))) ^ k /
    (32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k))
  refine ⟨min α₁ α₂, lt_min (by positivity) (by positivity), fun n hkn α hα ℓ ↦ ?_⟩
  have hα₁ : α ∈ Set.Ioo (0 : ℝ) α₁ := ⟨hα.1, lt_of_lt_of_le hα.2 (min_le_left _ _)⟩
  have hα₂ : α ≤ α₂ := hα.2.le.trans (min_le_right _ _)
  refine (combParam_le_explicit q k hq hk hkn hα₁ ℓ).trans ?_
  refine Real.rpow_le_rpow (by have := hα.1; positivity)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg ℓ))
      (Nat.cast_nonneg n)) (by positivity)
  have hW_le : 32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) * α ≤
      (c_h / (128 * Real.exp 1 * (k : ℝ))) ^ k := by
    have hmul := mul_le_mul_of_nonneg_left hα₂
      (show 0 ≤ 32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at hmul
  calc 128 * Real.exp 1 * (k : ℝ) *
          (32 * Real.exp 1 * (k : ℝ) ^ 2 * (q : ℝ) ^ (2 * k) * α) ^ ((1 : ℝ) / (k : ℝ))
      ≤ 128 * Real.exp 1 * (k : ℝ) *
          ((c_h / (128 * Real.exp 1 * (k : ℝ))) ^ k) ^ ((1 : ℝ) / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by have := hα.1; positivity) hW_le
          (by positivity)) (by positivity)
    _ = c_h := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one,
          mul_div_cancel₀ _ (by positivity)]

end MultiComponentBounds

end Papers.arxiv_2207_07158
