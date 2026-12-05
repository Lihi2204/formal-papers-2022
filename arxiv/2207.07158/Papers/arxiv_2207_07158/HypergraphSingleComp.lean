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

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Component `R`-Type Tail Bounds in Random `k`-Hypergraphs

This module formalizes Lemmas 5.3 and 5.4 (`files/05-hypergraphs.tex:67–117`) of Saxena, Singer,
Sudan, and Velusamy, *"Streaming complexity of CSPs with randomly ordered constraints"*
(`arXiv:2207.07158`), under standard Lean axioms:

- **Lemma 5.3** (`\label{lemma:comb-comp-vert}`, `comp_rType_ge_prob_le`): exponential upper
  bound `(2 e k² α)^{r₁}` on the probability that a fixed vertex lies in a component of `R`-type
  at least `r₁`.
- **Lemma 5.4** (`\label{lem:comb-single-comp}`, `single_comp_rType_prob_le`): upper bound
  `(2 e k² α)^{r₁/2} (2 k (ℓ₁ - 1) / n)^{ℓ₁ - 1}` on the probability that a fixed `ℓ₁`-subset
  `U₁` forms a single connected component of `R`-type `r₁`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open scoped BigOperators ENNReal NNReal

/-! ### Section 5.3: Component Probability Bounds (Lemmas 5.3–5.6 & Lemma 4.2) -/

section ComponentProbabilityBounds

/-- Elementary factorial-exponential bound `r ^ r ≤ r! * exp r` for all `r : ℕ`. -/
private lemma pow_self_le_factorial_mul_exp (r : ℕ) :
    (r : ℝ) ^ r ≤ (Nat.factorial r : ℝ) * Real.exp (r : ℝ) := by
  have hterm : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤
      ∑ i ∈ Finset.range (r + 1), (r : ℝ) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i ↦ (r : ℝ) ^ i / (Nat.factorial i : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self r))
  have hexp := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1)
  have hfac : (0 : ℝ) < Nat.factorial r := Nat.cast_pos.mpr (Nat.factorial_pos r)
  rw [mul_comm]; exact (div_le_iff₀ hfac).mp (hterm.trans hexp)

/-- Binomial-power bound `m.choose r * r ^ r ≤ (exp 1 * m) ^ r` for all `m r : ℕ`. -/
lemma choose_mul_pow_self_le (m r : ℕ) :
    (Nat.choose m r : ℝ) * (r : ℝ) ^ r ≤ (Real.exp 1 * (m : ℝ)) ^ r := by
  have hch : (Nat.choose m r : ℝ) * (Nat.factorial r : ℝ) ≤ (m : ℝ) ^ r := by
    have hnat : Nat.choose m r * Nat.factorial r ≤ m ^ r := by
      have h1 : r.factorial * m.choose r ≤ m ^ r :=
        Nat.descFactorial_eq_factorial_mul_choose m r ▸ Nat.descFactorial_le_pow m r
      rwa [mul_comm] at h1
    exact_mod_cast hnat
  have hfac : (0 : ℝ) < Nat.factorial r := Nat.cast_pos.mpr (Nat.factorial_pos r)
  calc (Nat.choose m r : ℝ) * (r : ℝ) ^ r
      ≤ ((m : ℝ) ^ r / (Nat.factorial r : ℝ)) * ((Nat.factorial r : ℝ) * Real.exp (r : ℝ)) :=
        mul_le_mul ((le_div_iff₀ hfac).mpr hch) (pow_self_le_factorial_mul_exp r)
          (by positivity) (by positivity)
    _ = (m : ℝ) ^ r * Real.exp (r : ℝ) := by field_simp [hfac.ne']
    _ = (Real.exp 1 * (m : ℝ)) ^ r := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_comm]

/-- For a fixed `k`-subset `A ⊆ Fin n'`, a uniform random `k`-hyperedge meets `A` with probability
at most `k ^ 2 / n'`. -/
private lemma single_edge_inter_prob_le {k n' : ℕ} (hkn' : k ≤ n') (hn' : 0 < n')
    {A : Finset (Fin n')} (hA : A.card ≤ k) :
    ((Finset.univ.filter fun e : KHyperedge k n' ↦ (edgeSet e ∩ A).Nonempty).card : ℝ) /
      (Fintype.card (KHyperedge k n') : ℝ) ≤ (k : ℝ) ^ 2 / (n' : ℝ) := by
  classical
  have : Nonempty (KHyperedge k n') := ⟨Fin.castLEEmb hkn'⟩
  have htot : (0 : ℝ) < Fintype.card (KHyperedge k n') := Nat.cast_pos.mpr Fintype.card_pos
  have hsub : (Finset.univ.filter fun e : KHyperedge k n' ↦ (edgeSet e ∩ A).Nonempty) ⊆
      A.biUnion (fun v ↦ Finset.univ.filter fun e ↦ v ∈ edgeSet e) := fun e he ↦ by
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp he).2
    exact Finset.mem_biUnion.mpr ⟨v, (Finset.mem_inter.mp hv).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).1⟩⟩
  calc ((Finset.univ.filter fun e : KHyperedge k n' ↦ (edgeSet e ∩ A).Nonempty).card : ℝ) /
          (Fintype.card (KHyperedge k n') : ℝ)
      ≤ (∑ v ∈ A, ((Finset.univ.filter fun e : KHyperedge k n' ↦ v ∈ edgeSet e).card : ℝ) /
          (Fintype.card (KHyperedge k n') : ℝ)) := by
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ htot.le
        exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ = (A.card : ℝ) * ((k : ℝ) / (n' : ℝ)) := by
        simp_rw [single_edge_mem_prob hkn' hn']
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ 2 / (n' : ℝ) := by
        rw [sq, ← mul_div_assoc]
        have hAr : (A.card : ℝ) ≤ k := by exact_mod_cast hA
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hAr (Nat.cast_nonneg k)) (Nat.cast_nonneg n')

/-- Sequential tree probability lemma: given an ordered subset of `r₁ ≥ 1` distinct hyperedge
indices `seq : Fin r₁ ↪ Fin m` and parent pointers `par t < t` for `t ≥ 1`, the probability that
`u ∈ M (seq 0)` and every `M (seq t)` intersects `M (seq (par t))` is at most
`(k / n') * (k ^ 2 / n') ^ (r₁ - 1)`. -/
private lemma rooted_tree_event_prob_le {k n' m : ℕ} (hkn' : k ≤ n') (hn' : 0 < n') (u : Fin n') :
    ∀ (r₁ : ℕ) (hr₁ : 1 ≤ r₁) (seq : Fin r₁ ↪ Fin m)
      (par : ∀ t : Fin r₁, 0 < t.val → {s : Fin r₁ // s.val < t.val}),
      (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦
          u ∈ edgeSet (M (seq ⟨0, hr₁⟩)) ∧
          ∀ (t : Fin r₁) (ht : 0 < t.val),
            (edgeSet (M (seq t)) ∩ edgeSet (M (seq (par t ht).1))).Nonempty),
        ((randomHypergraphPMF k n' m hkn') M).toReal) ≤
      ((k : ℝ) / (n' : ℝ)) * ((k : ℝ) ^ 2 / (n' : ℝ)) ^ (r₁ - 1) := by
  classical
  let : Nonempty (KHyperedge k n') := ⟨Fin.castLEEmb hkn'⟩
  let N : ℝ := (Fintype.card (KHyperedge k n') : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  -- First prove on `Fin r₁ → KHyperedge k n'` by induction on `r₁`, then pull back along `seq`.
  have htuple : ∀ (d : ℕ) (hd : 1 ≤ d)
      (par : ∀ t : Fin d, 0 < t.val → {s : Fin d // s.val < t.val}),
      ((Finset.univ.filter fun E : Fin d → KHyperedge k n' ↦
          u ∈ edgeSet (E ⟨0, hd⟩) ∧
          ∀ (t : Fin d) (ht : 0 < t.val),
            (edgeSet (E t) ∩ edgeSet (E (par t ht).1)).Nonempty).card : ℝ) / N ^ d ≤
      ((k : ℝ) / (n' : ℝ)) * ((k : ℝ) ^ 2 / (n' : ℝ)) ^ (d - 1) := by
    intro d
    induction d with
    | zero => intro hd; omega
    | succ d ih =>
      intro hd par
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp only [Nat.sub_self, pow_zero, mul_one]
        have heq : ((Finset.univ.filter fun E : Fin 1 → KHyperedge k n' ↦
            u ∈ edgeSet (E ⟨0, hd⟩) ∧
            ∀ (t : Fin 1) (ht : 0 < t.val),
              (edgeSet (E t) ∩ edgeSet (E (par t ht).1)).Nonempty).card : ℝ) =
            ((Finset.univ.filter fun e : KHyperedge k n' ↦ u ∈ edgeSet e).card : ℝ) := by
          congr 1; rw [← Fintype.card_subtype, ← Fintype.card_subtype]
          exact Fintype.card_congr
            { toFun := fun ⟨E, hE⟩ ↦ ⟨E 0, hE.1⟩
              invFun := fun ⟨e, he⟩ ↦ ⟨fun _ ↦ e, he, fun t ht ↦ by have := t.isLt; omega⟩
              left_inv := fun ⟨E, _⟩ ↦ Subtype.ext (funext fun t ↦ by fin_cases t; rfl)
              right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [pow_one, heq]; dsimp only [N]; exact (single_edge_mem_prob hkn' hn' u).le
      · let par' : ∀ t : Fin d, 0 < t.val → {s : Fin d // s.val < t.val} := fun t ht ↦
          let p := par t.castSucc ht
          ⟨⟨p.1.val, lt_trans p.2 t.isLt⟩, p.2⟩
        let lastIdx : Fin (d + 1) := Fin.last d
        let pLast : Fin d := ⟨(par lastIdx hd_pos).1.val, (par lastIdx hd_pos).2⟩
        let prevSet := Finset.univ.filter fun E : Fin d → KHyperedge k n' ↦
          u ∈ edgeSet (E ⟨0, hd_pos⟩) ∧
          ∀ (t : Fin d) (ht : 0 < t.val),
            (edgeSet (E t) ∩ edgeSet (E (par' t ht).1)).Nonempty
        have hsplit : (Finset.univ.filter fun E : Fin (d + 1) → KHyperedge k n' ↦
            u ∈ edgeSet (E ⟨0, hd⟩) ∧
            ∀ (t : Fin (d + 1)) (ht : 0 < t.val),
              (edgeSet (E t) ∩ edgeSet (E (par t ht).1)).Nonempty).card =
            ∑ E₀ ∈ prevSet, (Finset.univ.filter fun e : KHyperedge k n' ↦
              (edgeSet e ∩ edgeSet (E₀ pLast)).Nonempty).card := by
          let eqv := (Fin.snocEquiv (fun _ : Fin (d + 1) ↦ KHyperedge k n')).symm
          rw [← Fintype.card_subtype]
          have hsum_sigma : ∑ E₀ ∈ prevSet,
              (Finset.univ.filter fun e : KHyperedge k n' ↦
                (edgeSet e ∩ edgeSet (E₀ pLast)).Nonempty).card =
              Fintype.card (Σ E₀ : {E // E ∈ prevSet},
                {e : KHyperedge k n' // (edgeSet e ∩ edgeSet (E₀.1 pLast)).Nonempty}) := by
            rw [Fintype.card_sigma, ← Finset.sum_coe_sort prevSet]
            exact Finset.sum_congr rfl fun _ _ ↦ (Fintype.card_subtype _).symm
          rw [hsum_sigma]
          refine Fintype.card_congr
            { toFun := fun ⟨E, h0, hall⟩ ↦
                ⟨⟨Fin.init E, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  by simpa [Fin.init] using h0, fun t ht ↦ by
                    have h := hall t.castSucc ht
                    simpa [Fin.init, par'] using h⟩⟩,
                 ⟨E lastIdx, by
                    have h := hall lastIdx hd_pos
                    have hp : Fin.init E pLast = E (par lastIdx hd_pos).1 := by
                      simp [Fin.init, pLast]
                    change (edgeSet (E lastIdx) ∩ edgeSet (Fin.init E pLast)).Nonempty
                    rwa [hp]⟩⟩
              invFun := fun ⟨⟨E₀, hE₀⟩, ⟨e, he⟩⟩ ↦
                let sn : Fin (d + 1) → KHyperedge k n' :=
                  Fin.snoc (α := fun _ ↦ KHyperedge k n') E₀ e
                ⟨sn, by
                  have h0 := (Finset.mem_filter.mp hE₀).2.1
                  have hsn : sn ⟨0, hd⟩ = E₀ ⟨0, hd_pos⟩ :=
                    Fin.snoc_castSucc (α := fun _ ↦ KHyperedge k n') e E₀ ⟨0, hd_pos⟩
                  rwa [hsn],
                 fun t ht ↦ by
                  obtain ⟨_, hall₀⟩ := (Finset.mem_filter.mp hE₀).2
                  refine Fin.lastCases ?_ ?_ t ht
                  · intro _
                    have h1 : sn (Fin.last d) = e :=
                      Fin.snoc_last (α := fun _ ↦ KHyperedge k n') e E₀
                    have h2 : sn (par lastIdx hd_pos).1 = E₀ pLast := by
                      have hcs : (par lastIdx hd_pos).1 = pLast.castSucc := Fin.ext rfl
                      rw [hcs]; exact Fin.snoc_castSucc (α := fun _ ↦ KHyperedge k n') e E₀ pLast
                    change
                      (edgeSet (sn (Fin.last d)) ∩ edgeSet (sn (par lastIdx hd_pos).1)).Nonempty
                    rwa [h1, h2]
                  · intro s hs
                    have h1 : sn s.castSucc = E₀ s :=
                      Fin.snoc_castSucc (α := fun _ ↦ KHyperedge k n') e E₀ s
                    have h2 : sn (par s.castSucc hs).1 = E₀ (par' s hs).1 := by
                      have hcs : (par s.castSucc hs).1 = (par' s hs).1.castSucc := Fin.ext rfl
                      rw [hcs]
                      exact Fin.snoc_castSucc (α := fun _ ↦ KHyperedge k n') e E₀ (par' s hs).1
                    have hpar_s := hall₀ s hs
                    change (edgeSet (sn s.castSucc) ∩ edgeSet (sn (par s.castSucc hs).1)).Nonempty
                    rwa [h1, h2]⟩
              left_inv := fun ⟨E, _⟩ ↦ Subtype.ext (Fin.snoc_init_self E)
              right_inv := fun ⟨⟨E₀, _⟩, ⟨e, _⟩⟩ ↦ by
                have hi : Fin.init (Fin.snoc (α := fun _ ↦ KHyperedge k n') E₀ e) = E₀ :=
                  Fin.init_snoc (α := fun _ ↦ KHyperedge k n') e E₀
                have hl : Fin.snoc (α := fun _ ↦ KHyperedge k n') E₀ e lastIdx = e :=
                  Fin.snoc_last (α := fun _ ↦ KHyperedge k n') e E₀
                refine Sigma.ext (Subtype.ext hi) ?_
                refine (Subtype.heq_iff_coe_eq ?_).mpr hl
                intro x; dsimp only; rw [hi] }
        rw [hsplit, Nat.cast_sum, pow_succ, mul_comm (N ^ d) N, ← div_div, Finset.sum_div]
        calc (∑ E₀ ∈ prevSet, ((Finset.univ.filter fun e : KHyperedge k n' ↦
                (edgeSet e ∩ edgeSet (E₀ pLast)).Nonempty).card : ℝ) / N) / N ^ d
            ≤ (∑ _E₀ ∈ prevSet, (k : ℝ) ^ 2 / (n' : ℝ)) / N ^ d :=
              div_le_div_of_nonneg_right (Finset.sum_le_sum fun E₀ _ ↦
                single_edge_inter_prob_le hkn' hn' (card_edgeSet _).le) (by positivity)
          _ = ((prevSet.card : ℝ) / N ^ d) * ((k : ℝ) ^ 2 / (n' : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
          _ ≤ (((k : ℝ) / (n' : ℝ)) * ((k : ℝ) ^ 2 / (n' : ℝ)) ^ (d - 1)) *
                ((k : ℝ) ^ 2 / (n' : ℝ)) :=
              mul_le_mul_of_nonneg_right (ih hd_pos par') (by positivity)
          _ = ((k : ℝ) / (n' : ℝ)) * ((k : ℝ) ^ 2 / (n' : ℝ)) ^ d := by
              rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd_pos]
  -- Pull back `htuple` from `Fin r₁ → KHyperedge k n'` to `KHypergraph k n' m` along `seq`.
  intro r₁ hr₁ seq par
  let S : Finset (Fin m) := Finset.univ.map seq
  let Rest := {j : Fin m // j ∉ S} → KHyperedge k n'
  let eqv : KHypergraph k n' m ≃ ((Fin r₁ → KHyperedge k n') × Rest) :=
    { toFun := fun M ↦ (fun t ↦ M (seq t), fun j ↦ M j.1)
      invFun := fun ⟨E, B⟩ j ↦
        if hj : j ∈ S then E (Classical.choose (Finset.mem_map.mp hj)) else B ⟨j, hj⟩
      left_inv := fun M ↦ funext fun j ↦ by
        by_cases hj : j ∈ S
        · have hsp := (Classical.choose_spec (Finset.mem_map.mp hj)).2
          simp only [hj, ↓reduceDIte]; exact congrArg M hsp
        · simp only [hj, ↓reduceDIte]
      right_inv := fun ⟨E, B⟩ ↦ by
        ext t
        · have ht : seq t ∈ S := Finset.mem_map_of_mem seq (Finset.mem_univ t)
          have hch : Classical.choose (Finset.mem_map.mp ht) = t :=
            seq.injective (Classical.choose_spec (Finset.mem_map.mp ht)).2
          simp only [ht, ↓reduceDIte, hch]
        · simp only [t.2, ↓reduceDIte] }
  let Ptuple (E : Fin r₁ → KHyperedge k n') : Prop :=
    u ∈ edgeSet (E ⟨0, hr₁⟩) ∧
    ∀ (t : Fin r₁) (ht : 0 < t.val), (edgeSet (E t) ∩ edgeSet (E (par t ht).1)).Nonempty
  have hcard_eq : (Finset.univ.filter fun M : KHypergraph k n' m ↦ Ptuple (eqv M).1).card =
      (Finset.univ.filter Ptuple).card * Fintype.card Rest := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_prod]
    exact Fintype.card_congr
      { toFun := fun ⟨M, hM⟩ ↦ (⟨(eqv M).1, hM⟩, (eqv M).2)
        invFun := fun ⟨⟨E, hE⟩, B⟩ ↦ ⟨eqv.symm (E, B), by
          have hf : (eqv (eqv.symm (E, B))).1 = E :=
            congrArg Prod.fst (eqv.apply_symm_apply (E, B))
          rwa [hf]⟩
        left_inv := fun ⟨M, _⟩ ↦ Subtype.ext (eqv.symm_apply_apply M)
        right_inv := fun ⟨⟨E, _⟩, B⟩ ↦
          Prod.ext
            (Subtype.ext (funext fun t ↦
              congrFun (congrArg Prod.fst (eqv.apply_symm_apply (E, B))) t))
            (funext fun j ↦
              congrFun (congrArg Prod.snd (eqv.apply_symm_apply (E, B))) j) }
  have htot_eq : Fintype.card (KHypergraph k n' m) =
      (Fintype.card (KHyperedge k n')) ^ r₁ * Fintype.card Rest := by
    rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have hrest_ne : (Fintype.card Rest : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [randomHypergraphPMF_apply_toReal, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  change ((Finset.univ.filter fun M : KHypergraph k n' m ↦ Ptuple (eqv M).1).card : ℝ) /
    (Fintype.card (KHypergraph k n' m) : ℝ) ≤ _
  rw [hcard_eq, htot_eq, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hrest_ne, Nat.cast_pow]
  exact htuple r₁ hr₁ par

/-- Acyclicity of a parent map `p : R → R` fixing a root `j₀ ∈ R`: `p^[r] x = j₀` for all `x ∈ R`.
Every such `(R, j₀, p)` admits a topological ordering `seq : Fin r₁ ↪ Fin m` with `seq 0 = j₀` and
`p (seq t) = seq (par t)` for some `par t < t`. -/
private lemma exists_topo_order_of_rooted_parent {m r₁ : ℕ} (hr₁ : 1 ≤ r₁) (R : Finset (Fin m))
    (hR : R.card = r₁) (j₀ : {j // j ∈ R}) (p : {j // j ∈ R} → {j // j ∈ R})
    (_hp0 : p j₀ = j₀) (hacyc : ∀ x : {j // j ∈ R}, p^[r₁] x = j₀) :
    ∃ (seq : Fin r₁ ↪ Fin m) (par : ∀ t : Fin r₁, 0 < t.val → {s : Fin r₁ // s.val < t.val})
      (hmem : ∀ t, seq t ∈ R),
      seq ⟨0, hr₁⟩ = j₀.1 ∧
      ∀ (t : Fin r₁) (ht : 0 < t.val), seq (par t ht).1 = (p ⟨seq t, hmem t⟩).1 := by
  classical
  have depth_ex : ∀ x : {j // j ∈ R}, ∃ d : ℕ, p^[d] x = j₀ := fun x ↦ ⟨r₁, hacyc x⟩
  let depth (x : {j // j ∈ R}) : ℕ := Nat.find (depth_ex x)
  have hdepth_zero : ∀ x, depth x = 0 ↔ x = j₀ := fun x ↦ by
    refine ⟨fun h ↦ ?_,
      fun h ↦ Nat.eq_zero_of_le_zero (Nat.find_min' (depth_ex x) (by simpa using h))⟩
    have hsp := Nat.find_spec (depth_ex x)
    change p^[depth x] x = j₀ at hsp
    rwa [h, Function.iterate_zero_apply] at hsp
  have hdepth_parent : ∀ x, x ≠ j₀ → depth (p x) < depth x := fun x hx ↦ by
    have hd_pos : 0 < depth x := Nat.pos_of_ne_zero fun h ↦ hx ((hdepth_zero x).mp h)
    have hspec : p^[depth x - 1] (p x) = j₀ := by
      have h := Nat.find_spec (depth_ex x)
      change p^[depth x] x = j₀ at h
      have hdeq : depth x = (depth x - 1) + 1 := by omega
      rwa [hdeq, Function.iterate_succ_apply] at h
    exact lt_of_le_of_lt (Nat.find_min' (depth_ex (p x)) hspec) (by omega)
  -- Encode `x : {j // j ∈ R}` injectively into `ℕ` by `key x = depth x * (m + 1) + x.1.val`,
  -- which strictly refines `depth`, and sort via `Finset.orderEmbOfFin`!
  let key (x : {j // j ∈ R}) : ℕ := depth x * (m + 1) + x.1.val
  have hkey_inj : Function.Injective key := fun a b h ↦ by
    have hmod := congrArg (· % (m + 1)) h
    dsimp only [key] at hmod
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt a.1.isLt),
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt b.1.isLt)] at hmod
    exact Subtype.ext (Fin.ext hmod)
  have hkey_lt_of_depth : ∀ a b, depth a < depth b → key a < key b := fun a b hd ↦ by
    dsimp only [key]
    have ha := a.1.isLt
    have hmul : (depth a + 1) * (m + 1) ≤ depth b * (m + 1) :=
      Nat.mul_le_mul_right (m + 1) hd
    nlinarith
  let Kset : Finset ℕ := (Finset.univ : Finset {j // j ∈ R}).image key
  have hK_card : Kset.card = r₁ := by
    rw [Finset.card_image_of_injective _ hkey_inj, Finset.card_univ, Fintype.card_coe, hR]
  let ord : Fin r₁ ↪o ℕ := Kset.orderEmbOfFin hK_card
  have hord_mem : ∀ t : Fin r₁, ∃ x : {j // j ∈ R}, key x = ord t := fun t ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem Kset hK_card t)
    exact ⟨x, hx⟩
  let getR (t : Fin r₁) : {j // j ∈ R} := Classical.choose (hord_mem t)
  have hkey_getR : ∀ t : Fin r₁, key (getR t) = ord t := fun t ↦
    Classical.choose_spec (hord_mem t)
  have hgetR_inj : Function.Injective getR := fun t₁ t₂ h ↦
    ord.injective ((hkey_getR t₁).symm.trans ((congrArg key h).trans (hkey_getR t₂)))
  have hgetR_surj : Function.Surjective getR := fun x ↦ by
    have hkx : key x ∈ Kset := Finset.mem_image_of_mem key (Finset.mem_univ x)
    have hmem_range : key x ∈ Set.range ord := by
      rw [Finset.range_orderEmbOfFin]; exact hkx
    obtain ⟨t, ht⟩ := hmem_range
    exact ⟨t, hkey_inj ((hkey_getR t).trans ht)⟩
  let seq : Fin r₁ ↪ Fin m :=
    ⟨fun t ↦ (getR t).1, fun t₁ t₂ h ↦ hgetR_inj (Subtype.ext h)⟩
  have hseq_mem : ∀ t, seq t ∈ R := fun t ↦ (getR t).2
  have hseq0 : getR ⟨0, hr₁⟩ = j₀ := by
    by_contra hne
    obtain ⟨s, hs⟩ := hgetR_surj j₀
    have hs_pos : (⟨0, hr₁⟩ : Fin r₁) < s := Fin.lt_def.mpr
      (Nat.pos_of_ne_zero fun h0 ↦ hne ((congrArg getR (Fin.ext h0)).symm.trans hs))
    have hord_lt : key (getR ⟨0, hr₁⟩) < key (getR s) := by
      rw [hkey_getR, hkey_getR]; exact ord.strictMono hs_pos
    have hdp : depth j₀ < depth (getR ⟨0, hr₁⟩) := by
      rw [(hdepth_zero j₀).mpr rfl]
      exact Nat.pos_of_ne_zero fun h ↦ hne ((hdepth_zero _).mp h)
    have hrev := hkey_lt_of_depth j₀ (getR ⟨0, hr₁⟩) hdp
    rw [hs] at hord_lt; omega
  have hpar_ex : ∀ (t : Fin r₁) (ht : 0 < t.val),
      ∃ s : Fin r₁, s.val < t.val ∧ getR s = p (getR t) := fun t ht ↦ by
    obtain ⟨s, hs⟩ := hgetR_surj (p (getR t))
    refine ⟨s, ?_, hs⟩
    have hne0 : getR t ≠ j₀ := fun h ↦ by
      have ht0 : t = ⟨0, hr₁⟩ := hgetR_inj (h.trans hseq0.symm)
      exact ht.ne' (congrArg Fin.val ht0)
    have hlt_k : ord s < ord t := by
      rw [← hkey_getR, ← hkey_getR, hs]
      exact hkey_lt_of_depth _ _ (hdepth_parent (getR t) hne0)
    exact ord.lt_iff_lt.mp hlt_k
  let par (t : Fin r₁) (ht : 0 < t.val) : {s : Fin r₁ // s.val < t.val} :=
    ⟨Classical.choose (hpar_ex t ht), (Classical.choose_spec (hpar_ex t ht)).1⟩
  refine ⟨seq, par, hseq_mem, congrArg Subtype.val hseq0, fun t ht ↦ ?_⟩
  have hspec := (Classical.choose_spec (hpar_ex t ht)).2
  exact congrArg Subtype.val hspec

/-- If `r₁ ≤ compRType M u` (`r₁ ≥ 1`), then `rightComp M u` contains an `r₁`-element subset `R`, a
root `j₀ ∈ R` with `u ∈ edgeSet (M j₀)`, and an acyclic parent map `p : R → R` such that every
`x ≠ j₀` in `R` has `(edgeSet (M x) ∩ edgeSet (M (p x))).Nonempty`. -/
private lemma exists_rooted_tree_of_compRType_ge {k n' m : ℕ} (M : KHypergraph k n' m) (u : Fin n')
    {r₁ : ℕ} (hr₁ : 1 ≤ r₁) (hge : r₁ ≤ compRType M u) :
    ∃ (R : Finset (Fin m)) (_ : R.card = r₁) (j₀ : {j // j ∈ R})
      (p : {j // j ∈ R} → {j // j ∈ R}),
      p j₀ = j₀ ∧ (∀ x, p^[r₁] x = j₀) ∧ u ∈ edgeSet (M j₀.1) ∧
      ∀ x : {j // j ∈ R}, x ≠ j₀ → (edgeSet (M x.1) ∩ edgeSet (M (p x).1)).Nonempty := by
  classical
  -- Hyperedge-intersection adjacency on `rightComp M u`.
  let C := rightComp M u
  let adjE (i j : Fin m) : Prop := (edgeSet (M i) ∩ edgeSet (M j)).Nonempty
  have hgeC : r₁ ≤ C.card := by rwa [← compRType_eq_card]
  -- First pick `j_root ∈ C` containing `u`.
  have hroot_ex : ∃ j ∈ C, u ∈ edgeSet (M j) := by
    obtain ⟨j_any, hj_any⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (hr₁.trans hgeC))
    obtain ⟨w⟩ := (mem_rightComp_iff M u j_any).mp hj_any
    cases w with
    | @cons _ b _ hadj _ =>
      cases b with
      | inl _ => exact absurd hadj (incidenceGraph_not_adj_inl M _ _)
      | inr j =>
        exact ⟨j, (mem_rightComp_iff M u j).mpr (SimpleGraph.Adj.reachable hadj),
          (mem_edgeSet_iff _ _).mpr ((incidenceGraph_adj_inl_inr M u j).mp hadj)⟩
  obtain ⟨j_root, hj_root_C, hu_root⟩ := hroot_ex
  -- Every `j ∈ C \ {j_root}` is connected to `j_root` inside `C` via `adjE`!
  have hconn : ∀ S : Finset (Fin m), j_root ∈ S → S ⊂ C →
      ∃ j_new ∈ C \ S, ∃ j_par ∈ S, adjE j_new j_par := fun S hrootS hssub ↦ by
    obtain ⟨j_tgt, hjC, hjS⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨w⟩ := (mem_rightComp_iff M u j_tgt).mp hjC
    -- Walk `w` from `Sum.inl u` to `Sum.inr j_tgt` visits a sequence of right vertices in `C`,
    -- starting with some `j₁` containing `u` (so `j₁ = j_root` or `adjE j₁ j_root`) and consecutive
    -- right vertices sharing their intermediate left vertex!
    have hlen_ind : ∀ (L : ℕ) (j : Fin m)
        (q : (incidenceGraph M).Walk (Sum.inr j) (Sum.inl u)),
        q.length ≤ L → j ∈ C → j ∉ S →
        ∃ j_new ∈ C \ S, ∃ j_par ∈ S, adjE j_new j_par := by
      intro L
      induction L with
      | zero => intro j q hL; cases q; simp at hL
      | succ L ihL =>
        intro j q hL hjC' hjS'
        cases q with
        | @cons _ b _ h1 q1 =>
          cases b with
          | inr _ => exact absurd h1 (incidenceGraph_not_adj_inr M _ _)
          | inl v =>
            cases q1 with
            | nil =>
              exact ⟨j, Finset.mem_sdiff.mpr ⟨hjC', hjS'⟩, j_root, hrootS,
                ⟨u, Finset.mem_inter.mpr
                  ⟨(mem_edgeSet_iff _ _).mpr ((incidenceGraph_adj_inr_inl M j u).mp h1),
                    hu_root⟩⟩⟩
            | @cons _ c _ h2 q2 =>
              cases c with
              | inl _ => exact absurd h2 (incidenceGraph_not_adj_inl M _ _)
              | inr j_prev =>
                have hprev_C : j_prev ∈ C :=
                  (mem_rightComp_iff M u j_prev).mpr ⟨q2.reverse⟩
                by_cases hprev_S : j_prev ∈ S
                · exact ⟨j, Finset.mem_sdiff.mpr ⟨hjC', hjS'⟩, j_prev, hprev_S,
                    ⟨v, Finset.mem_inter.mpr
                      ⟨(mem_edgeSet_iff _ _).mpr ((incidenceGraph_adj_inr_inl M j v).mp h1),
                        (mem_edgeSet_iff _ _).mpr
                          ((incidenceGraph_adj_inl_inr M v j_prev).mp h2)⟩⟩⟩
                · exact ihL j_prev q2 (by simp at hL; omega) hprev_C hprev_S
    exact hlen_ind w.reverse.length j_tgt w.reverse le_rfl hjC hjS
  -- Greedily grow `(R_d, par_d)` for `d = 1, ..., r₁`.
  have hgrow : ∀ d : ℕ, 1 ≤ d → d ≤ r₁ →
      ∃ (R : Finset (Fin m)) (par : Fin m → Fin m),
        R ⊆ C ∧ R.card = d ∧ j_root ∈ R ∧ par j_root = j_root ∧
        (∀ j ∈ R, par j ∈ R) ∧ (∀ j ∈ R, par^[d] j = j_root) ∧
        (∀ j ∈ R, j ≠ j_root → adjE j (par j)) := by
    intro d
    induction d with
    | zero => intro h; omega
    | succ d ih =>
      intro _ hdr
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · refine ⟨{j_root}, fun _ ↦ j_root, Finset.singleton_subset_iff.mpr hj_root_C,
          Finset.card_singleton _, Finset.mem_singleton_self _, rfl,
          by simp, by simp, fun j hj hne ↦ absurd (Finset.mem_singleton.mp hj) hne⟩
      · obtain ⟨R, par, hRC, hRcard, hrootR, hpar0, hparR, hiter, hadj_par⟩ :=
          ih hd_pos (by omega)
        have hssub : R ⊂ C := Finset.ssubset_iff_subset_ne.mpr
          ⟨hRC, fun hEq ↦ by have : C.card = d := hEq ▸ hRcard; omega⟩
        obtain ⟨j_new, hj_new_sd, j_par, hj_par_R, hadj_new⟩ := hconn R hrootR hssub
        obtain ⟨hj_new_C, hj_new_notR⟩ := Finset.mem_sdiff.mp hj_new_sd
        let R' := insert j_new R
        let par' (j : Fin m) : Fin m := if j = j_new then j_par else par j
        have hagree : ∀ (s : ℕ) (j : Fin m), j ∈ R → par'^[s] j = par^[s] j := by
          intro s; induction s with
          | zero => simp
          | succ s ihs =>
            intro j hj
            have hne : j ≠ j_new := fun h ↦ hj_new_notR (h ▸ hj)
            simp only [Function.iterate_succ_apply, par', hne, ↓reduceIte]
            exact ihs (par j) (hparR j hj)
        refine ⟨R', par', Finset.insert_subset_iff.mpr ⟨hj_new_C, hRC⟩,
          by rw [Finset.card_insert_of_notMem hj_new_notR, hRcard],
          Finset.mem_insert_of_mem hrootR,
          by simp [par', show j_root ≠ j_new from fun h ↦ hj_new_notR (h ▸ hrootR), hpar0],
          fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj hne ↦ ?_⟩
        · rcases Finset.mem_insert.mp hj with hjeq | hjR
          · rw [hjeq]; simp only [par', ↓reduceIte]; exact Finset.mem_insert_of_mem hj_par_R
          · have hne : j ≠ j_new := fun h ↦ hj_new_notR (h ▸ hjR)
            simp only [par', hne, ↓reduceIte]; exact Finset.mem_insert_of_mem (hparR j hjR)
        · rcases Finset.mem_insert.mp hj with hjeq | hjR
          · rw [hjeq, Function.iterate_succ_apply, show par' j_new = j_par by simp [par'],
              hagree d j_par hj_par_R, hiter j_par hj_par_R]
          · rw [hagree (d + 1) j hjR, Function.iterate_succ_apply', hiter j hjR, hpar0]
        · rcases Finset.mem_insert.mp hj with rfl | hjR
          · simpa [par'] using hadj_new
          · simpa [par', show j ≠ j_new from fun h ↦ hj_new_notR (h ▸ hjR)] using hadj_par j hjR hne
  obtain ⟨R, par, _, hRcard, hrootR, hpar0, hparR, hiter, hadj_par⟩ := hgrow r₁ hr₁ le_rfl
  let j₀ : {j // j ∈ R} := ⟨j_root, hrootR⟩
  let p : {j // j ∈ R} → {j // j ∈ R} := fun x ↦ ⟨par x.1, hparR x.1 x.2⟩
  have hp_iter : ∀ (s : ℕ) (x : {j // j ∈ R}), (p^[s] x).1 = par^[s] x.1 := by
    intro s; induction s with
    | zero => simp
    | succ s ihs => intro x; simp [Function.iterate_succ_apply, ihs, p]
  exact ⟨R, hRcard, j₀, p, Subtype.ext hpar0, fun x ↦ Subtype.ext (by rw [hp_iter, hiter x.1 x.2]),
    hu_root, fun x hx ↦ hadj_par x.1 x.2 fun h ↦ hx (Subtype.ext h)⟩

/-- **Lemma 5.3** (`\label{lemma:comb-comp-vert}`, `files/05-hypergraphs.tex:67–69`):
for `1 ≤ k ≤ n'`, `n / 2 + 1 ≤ n' ≤ n`, `α ∈ (0, 1)`, any `m` with `m ≤ α * n` (in particular
`m = ⌊α * n⌋₊ = ⌊α' * n'⌋₊` for `α' = α * n / n'`), every `u ∈ Fin n'`, and every `r₁ : ℕ`,
`Pr_{M ~ 𝒢_{k, m}(n')}[r₁ ≤ compRType M u] ≤ (2 * e * k ^ 2 * α) ^ r₁`. -/
theorem comp_rType_ge_prob_le {k n n' m : ℕ} (hk : 1 ≤ k) (hkn' : k ≤ n')
    (hn'_lo : (n : ℝ) / 2 + 1 ≤ (n' : ℝ)) (hn'_hi : n' ≤ n) {α : ℝ} (hα : 0 < α)
    (hm : (m : ℝ) ≤ α * (n : ℝ)) (u : Fin n') (r₁ : ℕ) :
    (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦ r₁ ≤ compRType M u),
      ((randomHypergraphPMF k n' m hkn') M).toReal) ≤
      (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ r₁ := by
  classical
  let D := randomHypergraphPMF k n' m hkn'
  have hn'_pos : 0 < n' := lt_of_lt_of_le hk hkn'
  have hn_pos : 0 < n := lt_of_lt_of_le hn'_pos hn'_hi
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · simp only [pow_zero]
    calc ∑ M ∈ Finset.univ.filter _, (D M).toReal
        ≤ ∑ M : KHypergraph k n' m, (D M).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
      _ = 1 := by
          have h := congrArg ENNReal.toReal D.tsum_coe
          rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ D.apply_ne_top _, ENNReal.toReal_one] at h
  by_cases hrm : m < r₁
  · have hempty : Finset.univ.filter (fun M : KHypergraph k n' m ↦ r₁ ≤ compRType M u) = ∅ := by
      ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]
      rw [compRType_eq_card]
      exact lt_of_le_of_lt ((rightComp M u).card_le_univ.trans_eq (Fintype.card_fin m)) hrm
    rw [hempty, Finset.sum_empty]; positivity
  have hr₁_le_m : r₁ ≤ m := not_lt.mp hrm
  -- Index candidate rooted trees by `Σ R : powersetCard r₁ univ, Σ j₀ : R, ({x : R // x ≠ j₀} →
  -- R)`.
  let Rset := (Finset.univ : Finset (Fin m)).powersetCard r₁
  let TreeIdx := Σ R : {R // R ∈ Rset},
    Σ j₀ : {j // j ∈ R.1}, ({x : {j // j ∈ R.1} // x ≠ j₀} → {j // j ∈ R.1})
  let extendPar {R : Finset (Fin m)} (j₀ : {j // j ∈ R})
      (f : {x : {j // j ∈ R} // x ≠ j₀} → {j // j ∈ R}) (x : {j // j ∈ R}) : {j // j ∈ R} :=
    if hx : x = j₀ then j₀ else f ⟨x, hx⟩
  let treeEvt (T : TreeIdx) : Finset (KHypergraph k n' m) :=
    let R := T.1.1
    let j₀ := T.2.1
    let p := extendPar j₀ T.2.2
    if hacyc : ∀ x : {j // j ∈ R}, p^[r₁] x = j₀ then
      Finset.univ.filter fun M ↦
        u ∈ edgeSet (M j₀.1) ∧
        ∀ x : {j // j ∈ R}, x ≠ j₀ → (edgeSet (M x.1) ∩ edgeSet (M (p x).1)).Nonempty
    else ∅
  have hsub : Finset.univ.filter (fun M : KHypergraph k n' m ↦ r₁ ≤ compRType M u) ⊆
      (Finset.univ : Finset TreeIdx).biUnion treeEvt := fun M hM ↦ by
    obtain ⟨R, hR, j₀, p, hp0, hacyc, hu0, hadj⟩ :=
      exists_rooted_tree_of_compRType_ge M u hr₁ (Finset.mem_filter.mp hM).2
    have hRmem : R ∈ Rset := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ R, hR⟩
    let T : TreeIdx := ⟨⟨R, hRmem⟩, ⟨j₀, fun x ↦ p x.1⟩⟩
    have hp_eq : extendPar j₀ T.2.2 = p := funext fun x ↦ by
      by_cases hx : x = j₀
      · subst hx; simp [extendPar, hp0]
      · simp [extendPar, hx, T]
    refine Finset.mem_biUnion.mpr ⟨T, Finset.mem_univ T, ?_⟩
    have hacyc' : ∀ x : {j // j ∈ T.1.1}, (extendPar T.2.1 T.2.2)^[r₁] x = T.2.1 := by
      change ∀ x : {j // j ∈ R}, (extendPar j₀ T.2.2)^[r₁] x = j₀
      rw [hp_eq]; exact hacyc
    have hadj' : ∀ x : {j // j ∈ T.1.1}, x ≠ T.2.1 →
        (edgeSet (M x.1) ∩ edgeSet (M (extendPar T.2.1 T.2.2 x).1)).Nonempty := by
      change ∀ x : {j // j ∈ R}, x ≠ j₀ →
        (edgeSet (M x.1) ∩ edgeSet (M (extendPar j₀ T.2.2 x).1)).Nonempty
      rw [hp_eq]; exact hadj
    dsimp only [treeEvt]
    rw [dite_eq_left hacyc']
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ M, hu0, hadj'⟩
  have hper_T : ∀ T : TreeIdx,
      (∑ M ∈ treeEvt T, (D M).toReal) ≤ (2 * (k : ℝ) ^ 2 / (n : ℝ)) ^ r₁ := fun T ↦ by
    dsimp only [treeEvt]
    split_ifs with hacyc
    · have hR : T.1.1.card = r₁ := (Finset.mem_powersetCard.mp T.1.2).2
      let p := extendPar T.2.1 T.2.2
      have hp0 : p T.2.1 = T.2.1 := by simp [p, extendPar]
      obtain ⟨seq, par, hseqR, hseq0, hpar_eq⟩ :=
        exists_topo_order_of_rooted_parent hr₁ T.1.1 hR T.2.1 p hp0 hacyc
      have hevt_sub : Finset.univ.filter (fun M : KHypergraph k n' m ↦
            u ∈ edgeSet (M T.2.1.1) ∧
            ∀ x : {j // j ∈ T.1.1}, x ≠ T.2.1 →
              (edgeSet (M x.1) ∩ edgeSet (M (p x).1)).Nonempty) ⊆
          Finset.univ.filter (fun M : KHypergraph k n' m ↦
            u ∈ edgeSet (M (seq ⟨0, hr₁⟩)) ∧
            ∀ (t : Fin r₁) (ht : 0 < t.val),
              (edgeSet (M (seq t)) ∩ edgeSet (M (seq (par t ht).1))).Nonempty) := fun M hM ↦ by
        obtain ⟨hu0, hadj⟩ := (Finset.mem_filter.mp hM).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ M, hseq0 ▸ hu0, fun t ht ↦ ?_⟩
        have hne : (⟨seq t, hseqR t⟩ : {j // j ∈ T.1.1}) ≠ T.2.1 := fun h ↦ by
          have ht0 : t = ⟨0, hr₁⟩ := seq.injective ((congrArg Subtype.val h).trans hseq0.symm)
          exact ht.ne' (congrArg Fin.val ht0)
        rw [hpar_eq t ht]
        exact hadj ⟨seq t, hseqR t⟩ hne
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk_le_k2 : (k : ℝ) / (n' : ℝ) ≤ (k : ℝ) ^ 2 / (n' : ℝ) :=
        div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      have hn'_ge : (k : ℝ) ^ 2 / (n' : ℝ) ≤ 2 * (k : ℝ) ^ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn'_pos) (Nat.cast_pos.mpr hn_pos)]
        have : (n : ℝ) ≤ 2 * (n' : ℝ) := by linarith
        nlinarith [sq_nonneg (k : ℝ)]
      calc ∑ M ∈ Finset.univ.filter _, (D M).toReal
          ≤ ((k : ℝ) / (n' : ℝ)) * ((k : ℝ) ^ 2 / (n' : ℝ)) ^ (r₁ - 1) :=
            (Finset.sum_le_sum_of_subset_of_nonneg hevt_sub fun _ _ _ ↦
              ENNReal.toReal_nonneg).trans (rooted_tree_event_prob_le hkn' hn'_pos u r₁ hr₁ seq par)
        _ ≤ ((k : ℝ) ^ 2 / (n' : ℝ)) ^ r₁ := by
            conv_rhs => rw [show r₁ = (r₁ - 1) + 1 by omega, pow_succ']
            exact mul_le_mul_of_nonneg_right hk_le_k2 (by positivity)
        _ ≤ (2 * (k : ℝ) ^ 2 / (n : ℝ)) ^ r₁ := pow_le_pow_left₀ (by positivity) hn'_ge r₁
    · rw [Finset.sum_empty]; positivity
  have hcard_Tree : Fintype.card TreeIdx = Nat.choose m r₁ * r₁ ^ r₁ := by
    simp only [TreeIdx, Fintype.card_sigma, Fintype.card_fun, Fintype.card_subtype_compl,
      Fintype.card_unique]
    have hinner : ∀ R : {R // R ∈ Rset},
        (∑ _j₀ : {j // j ∈ R.1},
          Fintype.card {j // j ∈ R.1} ^ (Fintype.card {j // j ∈ R.1} - 1)) = r₁ ^ r₁ := fun R ↦ by
      have hc : Fintype.card {j // j ∈ R.1} = r₁ :=
        (Fintype.card_coe R.1).trans (Finset.mem_powersetCard.mp R.2).2
      rw [Finset.sum_const, Finset.card_univ, hc, smul_eq_mul, ← pow_succ',
        Nat.sub_add_cancel hr₁]
    rw [Finset.sum_congr rfl fun R _ ↦ hinner R, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hnr_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hbu : ∀ (S : Finset TreeIdx) (g : TreeIdx → Finset (KHypergraph k n' m)),
      (∑ M ∈ S.biUnion g, (D M).toReal) ≤ ∑ T ∈ S, ∑ M ∈ g T, (D M).toReal := by
    intro S g; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := g a) (s₂ := S.biUnion g) (f := fun M ↦ (D M).toReal)
      have hnn : 0 ≤ ∑ M ∈ g a ∩ S.biUnion g, (D M).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      linarith
  calc ∑ M ∈ Finset.univ.filter (fun M ↦ r₁ ≤ compRType M u), (D M).toReal
      ≤ ∑ T : TreeIdx, ∑ M ∈ treeEvt T, (D M).toReal :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
          (hbu _ _)
    _ ≤ ∑ _T : TreeIdx, (2 * (k : ℝ) ^ 2 / (n : ℝ)) ^ r₁ :=
        Finset.sum_le_sum fun T _ ↦ hper_T T
    _ = ((Nat.choose m r₁ : ℝ) * (r₁ : ℝ) ^ r₁) * (2 * (k : ℝ) ^ 2 / (n : ℝ)) ^ r₁ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_Tree, Nat.cast_mul,
          Nat.cast_pow]
    _ ≤ (Real.exp 1 * (m : ℝ)) ^ r₁ * (2 * (k : ℝ) ^ 2 / (n : ℝ)) ^ r₁ :=
        mul_le_mul_of_nonneg_right (choose_mul_pow_self_le m r₁) (by positivity)
    _ ≤ (Real.exp 1 * (α * (n : ℝ))) ^ r₁ * (2 * (k : ℝ) ^ 2 / (n : ℝ)) ^ r₁ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm (Real.exp_pos 1).le) r₁)
          (by positivity)
    _ = (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ r₁ := by
        rw [← mul_pow]; congr 1; field_simp [hnr_ne]

/-- Permutation action of `π : Equiv.Perm (Fin n')` on `k`-hypergraphs `KHypergraph k n' m`. -/
private def permHypergraph {k n' m : ℕ} (π : Equiv.Perm (Fin n')) (M : KHypergraph k n' m) :
    KHypergraph k n' m :=
  fun j ↦ (M j).trans π.toEmbedding

private lemma permHypergraph_bijective {k n' m : ℕ} (π : Equiv.Perm (Fin n')) :
    Function.Bijective (permHypergraph (k := k) (m := m) π) :=
  ⟨fun M₁ M₂ h ↦ funext fun j ↦ Function.Embedding.ext fun r ↦
      π.injective (by simpa [permHypergraph] using congrArg (fun M ↦ M j r) h),
   fun M ↦ ⟨permHypergraph π.symm M, funext fun j ↦ Function.Embedding.ext fun r ↦ by
      simp [permHypergraph]⟩⟩

private lemma incidenceGraph_perm_reachable {k n' m : ℕ} (π : Equiv.Perm (Fin n'))
    (M : KHypergraph k n' m) (a b : Fin n' ⊕ Fin m) :
    (incidenceGraph (permHypergraph π M)).Reachable (Sum.map π id a) (Sum.map π id b) ↔
      (incidenceGraph M).Reachable a b := by
  have hadj : ∀ x y, (incidenceGraph (permHypergraph π M)).Adj (Sum.map π id x) (Sum.map π id y) ↔
      (incidenceGraph M).Adj x y := fun x y ↦ by
    cases x with
    | inl v =>
      cases y with
      | inl w =>
        simp [incidenceGraph_not_adj_inl]
      | inr j =>
        simp [incidenceGraph_adj_inl_inr, permHypergraph]
    | inr j =>
      cases y with
      | inl v =>
        simp [incidenceGraph_adj_inr_inl, permHypergraph]
      | inr i =>
        simp [incidenceGraph_not_adj_inr]
  refine ⟨fun ⟨w⟩ ↦ ?_, fun ⟨w⟩ ↦ ⟨w.map ⟨Sum.map π id, fun h ↦ (hadj _ _).mpr h⟩⟩⟩
  let fInv : Fin n' ⊕ Fin m → Fin n' ⊕ Fin m := Sum.map π.symm id
  have hadj_inv : ∀ x y, (incidenceGraph (permHypergraph π M)).Adj x y →
      (incidenceGraph M).Adj (fInv x) (fInv y) := fun x y h ↦ by
    refine (hadj (fInv x) (fInv y)).mp ?_
    have hx : Sum.map π id (fInv x) = x := by cases x <;> simp [fInv]
    have hy : Sum.map π id (fInv y) = y := by cases y <;> simp [fInv]
    rwa [hx, hy]
  have ha : fInv (Sum.map π id a) = a := by cases a <;> simp [fInv]
  have hb : fInv (Sum.map π id b) = b := by cases b <;> simp [fInv]
  exact ha ▸ hb ▸ ⟨w.map ⟨fInv, fun h ↦ hadj_inv _ _ h⟩⟩

/-- Binomial ratio bound `s.choose b ≤ N.choose b * (s / N) ^ b` for `s ≤ N` and `1 ≤ N`. -/
private lemma choose_div_choose_le_pow {s N b : ℕ} (hsN : s ≤ N) (hN : 1 ≤ N) :
    (Nat.choose s b : ℝ) / (Nat.choose N b : ℝ) ≤ ((s : ℝ) / (N : ℝ)) ^ b := by
  by_cases hbs : b ≤ s
  · have hbN : b ≤ N := hbs.trans hsN
    have hcN_pos : (0 : ℝ) < Nat.choose N b := Nat.cast_pos.mpr (Nat.choose_pos hbN)
    have hfac_pos : (0 : ℝ) < Nat.factorial b := Nat.cast_pos.mpr (Nat.factorial_pos b)
    have hrw : (Nat.choose s b : ℝ) / (Nat.choose N b : ℝ) =
        (s.descFactorial b : ℝ) / (N.descFactorial b : ℝ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hfac_pos.ne']
    rw [hrw, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
      Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    have hprod : ∀ d ≤ b,
        (∏ i ∈ Finset.range d, ((s - i : ℕ) : ℝ) / ((N - i : ℕ) : ℝ)) ≤
          ((s : ℝ) / (N : ℝ)) ^ d := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hdb
        rw [Finset.prod_range_succ, pow_succ]
        have hnn : (0 : ℝ) ≤ (s : ℝ) / (N : ℝ) :=
          div_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg N)
        refine mul_le_mul (ih (Nat.le_of_succ_le hdb)) ?_
          (div_nonneg (Nat.cast_nonneg (s - d)) (Nat.cast_nonneg (N - d))) (pow_nonneg hnn d)
        have hNd_pos : (0 : ℝ) < ((N - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ hNd_pos hN_pos,
          Nat.cast_sub (by omega : d ≤ s), Nat.cast_sub (by omega : d ≤ N)]
        have hsNr : (s : ℝ) ≤ N := by exact_mod_cast hsN
        nlinarith [Nat.cast_nonneg (α := ℝ) d]
    exact hprod b le_rfl
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hbs), Nat.cast_zero, zero_div]; positivity

/-- Symmetry lemma: for fixed subsets `W, S ⊆ {u}ᶜ` in `Fin n'` with `W.card = b`, the fraction of
permutations `π` of `Fin n'` fixing `u` such that `W ⊆ S.image π` is `S.card.choose b /
(n' - 1).choose b`. -/
private lemma frac_perm_fixing_subset {n' : ℕ} (u : Fin n') {W S : Finset (Fin n')}
    (huW : u ∉ W) (huS : u ∉ S) :
    let Gfix := Finset.univ.filter fun π : Equiv.Perm (Fin n') ↦ π u = u
    ((Gfix.filter fun π ↦ W ⊆ S.image (fun x ↦ π x)).card : ℝ) / (Gfix.card : ℝ) =
      (Nat.choose S.card W.card : ℝ) / (Nat.choose (n' - 1) W.card : ℝ) := by
  classical
  intro Gfix
  let b := W.card
  let N := n' - 1
  have hcard_compl : (Finset.univ.erase u).card = N := by simp [N]
  have hGfix_pos : (0 : ℝ) < Gfix.card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  -- For every `b`-subset `T ⊆ univ.erase u`, `#{π ∈ Gfix | T.image π = W}` is independent of `T`!
  let Pset := (Finset.univ.erase u).powersetCard b
  have hW_mem : W ∈ Pset := Finset.mem_powersetCard.mpr
    ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ huW (h ▸ hx), Finset.mem_univ x⟩, rfl⟩
  have hsame : ∀ T ∈ Pset,
      (Gfix.filter fun π ↦ T.image (fun x ↦ π x) = W).card =
        (Gfix.filter fun π ↦ W.image (fun x ↦ π x) = W).card :=
    fun T hT ↦ by
      have hT_card : T.card = W.card := (Finset.mem_powersetCard.mp hT).2
      have hcompl_card : ((Finset.univ.erase u) \ T).card = ((Finset.univ.erase u) \ W).card := by
        rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hT).1,
          Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hW_mem).1, hT_card]
      obtain ⟨e₁⟩ := Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hT_card] :
        Fintype.card ↥T = Fintype.card ↥W)
      obtain ⟨e₂⟩ := Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hcompl_card] :
        Fintype.card ↥((Finset.univ.erase u) \ T) = Fintype.card ↥((Finset.univ.erase u) \ W))
      have hmem_c : ∀ (A : Finset (Fin n')) {x : Fin n'}, x ≠ u → x ∉ A →
          x ∈ (Finset.univ.erase u) \ A := fun A {_} hx hxA ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, hxA⟩
      let σ : Equiv.Perm (Fin n') :=
        { toFun := fun x ↦
            if hxu : x = u then u
            else if hxT : x ∈ T then (e₁ ⟨x, hxT⟩).1
            else (e₂ ⟨x, hmem_c T hxu hxT⟩).1
          invFun := fun y ↦
            if hyu : y = u then u
            else if hyW : y ∈ W then (e₁.symm ⟨y, hyW⟩).1
            else (e₂.symm ⟨y, hmem_c W hyu hyW⟩).1
          left_inv := fun x ↦ by
            by_cases hxu : x = u
            · simp [hxu]
            · by_cases hxT : x ∈ T
              · have h1 := (e₁ ⟨x, hxT⟩).2
                have hne : (e₁ ⟨x, hxT⟩).1 ≠ u := fun h ↦ huW (h ▸ h1)
                simp [hxu, hxT, hne, h1]
              · have h2 := (e₂ ⟨x, hmem_c T hxu hxT⟩).2
                have hne : (e₂ ⟨x, hmem_c T hxu hxT⟩).1 ≠ u :=
                  (Finset.mem_erase.mp (Finset.mem_sdiff.mp h2).1).1
                have hnW : (e₂ ⟨x, hmem_c T hxu hxT⟩).1 ∉ W := (Finset.mem_sdiff.mp h2).2
                simp [hxu, hxT, hne, hnW]
          right_inv := fun y ↦ by
            by_cases hyu : y = u
            · simp [hyu]
            · by_cases hyW : y ∈ W
              · have h1 := (e₁.symm ⟨y, hyW⟩).2
                have hne : (e₁.symm ⟨y, hyW⟩).1 ≠ u :=
                  (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h1)).1
                simp [hyu, hyW, hne, h1]
              · have h2 := (e₂.symm ⟨y, hmem_c W hyu hyW⟩).2
                have hne : (e₂.symm ⟨y, hmem_c W hyu hyW⟩).1 ≠ u :=
                  (Finset.mem_erase.mp (Finset.mem_sdiff.mp h2).1).1
                have hnT : (e₂.symm ⟨y, hmem_c W hyu hyW⟩).1 ∉ T := (Finset.mem_sdiff.mp h2).2
                simp [hyu, hyW, hne, hnT] }
      have hσu : σ u = u := by simp [σ]
      have hσT : T.image (fun x ↦ σ x) = W := by
        ext y; simp only [Finset.mem_image]
        refine ⟨fun ⟨x, hxT, hxy⟩ ↦ ?_, fun hyW ↦ ?_⟩
        · have hxu : x ≠ u := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 hxT)).1
          have : σ x ∈ W := by simp only [σ, Equiv.coe_fn_mk, hxu, hxT, ↓reduceDIte]; exact (e₁ _).2
          rwa [← hxy]
        · let x := e₁.symm ⟨y, hyW⟩
          have hxu : x.1 ≠ u := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 x.2)).1
          refine ⟨x.1, x.2, ?_⟩
          simp only [σ, Equiv.coe_fn_mk, hxu, x.2, ↓reduceDIte]
          exact congrArg Subtype.val (e₁.apply_symm_apply ⟨y, hyW⟩)
      refine Finset.card_bij (fun π _ ↦ π * σ.symm) (fun π hπ ↦ ?_)
        (fun π₁ _ π₂ _ h ↦ mul_right_cancel h)
        (fun π hπ ↦ ⟨π * σ, ?_, mul_inv_cancel_right π σ⟩)
      · obtain ⟨hπG, hπT⟩ := Finset.mem_filter.mp hπ
        have hπu := (Finset.mem_filter.mp hπG).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have : σ.symm u = u := σ.symm_apply_eq.mpr hσu.symm
          simp [Equiv.Perm.mul_apply, this, hπu]
        · have hWσ : W.image (fun x ↦ σ.symm x) = T := by
            rw [← hσT, Finset.image_image]; simp [Function.comp_def]
          rw [show (fun x ↦ (π * σ.symm) x) = (fun x ↦ π x) ∘ (fun x ↦ σ.symm x) from rfl,
            ← Finset.image_image, hWσ, hπT]
      · obtain ⟨hπG, hπW⟩ := Finset.mem_filter.mp hπ
        have hπu := (Finset.mem_filter.mp hπG).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [Equiv.Perm.mul_apply, hσu, hπu]⟩, ?_⟩
        rw [show (fun x ↦ (π * σ) x) = (fun x ↦ π x) ∘ (fun x ↦ σ x) from rfl,
          ← Finset.image_image, hσT, hπW]
  let c0 := (Gfix.filter fun π ↦ W.image (fun x ↦ π x) = W).card
  have hpart_all : Gfix.card = Pset.card * c0 := by
    have hunion : Gfix = Pset.biUnion (fun T ↦ Gfix.filter fun π ↦ T.image (fun x ↦ π x) = W) := by
      ext π; simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hπ ↦ ⟨W.image (fun x ↦ π.symm x), ?_, hπ,
        by rw [Finset.image_image]; simp [Function.comp_def]⟩,
        fun ⟨_, _, hπ, _⟩ ↦ hπ⟩
      have hπu : π.symm u = u := π.symm_apply_eq.mpr (Finset.mem_filter.mp hπ).2.symm
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
        Finset.card_image_of_injective _ π.symm.injective⟩
      obtain ⟨y, hyW, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_erase.mpr ⟨fun h ↦ huW (π.symm.injective (h.trans hπu.symm) ▸ hyW),
        Finset.mem_univ _⟩
    have hdisj : (Pset : Set (Finset (Fin n'))).PairwiseDisjoint
        (fun T ↦ Gfix.filter fun π ↦ T.image (fun x ↦ π x) = W) := fun T₁ _ T₂ _ hne ↦
      Finset.disjoint_left.mpr fun π h1 h2 ↦ hne <| by
        have heq := (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
        simpa [Finset.image_image] using congrArg (Finset.image (fun x ↦ π.symm x)) heq
    rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl hsame, Finset.sum_const,
      smul_eq_mul]
  let PS := S.powersetCard b
  have hPS_sub : PS ⊆ Pset := fun T hT ↦ Finset.mem_powersetCard.mpr
    ⟨(Finset.mem_powersetCard.mp hT).1.trans fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ huS (h ▸ hx), Finset.mem_univ x⟩,
     (Finset.mem_powersetCard.mp hT).2⟩
  have hpart_S : (Gfix.filter fun π ↦ W ⊆ S.image (fun x ↦ π x)).card = PS.card * c0 := by
    have hunion : Gfix.filter (fun π ↦ W ⊆ S.image (fun x ↦ π x)) =
        PS.biUnion (fun T ↦ Gfix.filter fun π ↦ T.image (fun x ↦ π x) = W) := by
      ext π; simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun ⟨hπ, hsub⟩ ↦ ⟨W.image (fun x ↦ π.symm x),
        Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_,
          Finset.card_image_of_injective _ π.symm.injective⟩, hπ,
            by rw [Finset.image_image]; simp [Function.comp_def]⟩,
        fun ⟨T, hT, hπ, hTW⟩ ↦ ⟨hπ,
          hTW ▸ Finset.image_subset_image (Finset.mem_powersetCard.mp hT).1⟩⟩
      obtain ⟨y, hyW, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hzS, hzy⟩ := Finset.mem_image.mp (hsub hyW)
      simpa [← hzy] using hzS
    have hdisj : (PS : Set (Finset (Fin n'))).PairwiseDisjoint
        (fun T ↦ Gfix.filter fun π ↦ T.image (fun x ↦ π x) = W) := fun T₁ _ T₂ _ hne ↦
      Finset.disjoint_left.mpr fun π h1 h2 ↦ hne <| by
        have heq := (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
        simpa [Finset.image_image] using congrArg (Finset.image (fun x ↦ π.symm x)) heq
    rw [hunion, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun T hT ↦ hsame T (hPS_sub hT),
      Finset.sum_const, smul_eq_mul]
  have hc0_ne : (c0 : ℝ) ≠ 0 := by
    intro h0; have : (Gfix.card : ℝ) = 0 := by rw [hpart_all, Nat.cast_mul, h0, mul_zero]
    linarith
  rw [hpart_S, hpart_all, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hc0_ne,
    Finset.card_powersetCard, Finset.card_powersetCard, hcard_compl]

/-- **Lemma 5.4** (`\label{lem:comb-single-comp}`, `files/05-hypergraphs.tex:85–90`):
for `1 ≤ k ≤ n'`, `n / 2 + 1 ≤ n' ≤ n`, `0 < α ≤ 1 / (2 * e ^ 3 * k ^ 2)`, any `m` with
`m ≤ α * n`, `r₁ : ℕ`, and `U₁ : Finset (Fin n')` of size `ℓ₁ = U₁.card`, the probability that
`B_M` places all of `U₁` in a single connected component of `R`-type `r₁` is at most
`(2 * e * k ^ 2 * α) ^ (r₁ / 2) * (2 * k * (ℓ₁ - 1) / n) ^ (ℓ₁ - 1)`. -/
theorem single_comp_rType_prob_le {k n n' m : ℕ} (hk : 1 ≤ k) (hkn' : k ≤ n')
    (hn'_lo : (n : ℝ) / 2 + 1 ≤ (n' : ℝ)) (hn'_hi : n' ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) (1 / (2 * (Real.exp 1) ^ 3 * (k : ℝ) ^ 2)))
    (hm : (m : ℝ) ≤ α * (n : ℝ)) (r₁ : ℕ) (U₁ : Finset (Fin n')) :
    let ℓ₁ := U₁.card
    (((randomHypergraphPMF k n' m hkn').toOuterMeasure
      {M | (ccPart M U₁).length = 1 ∧ HasRTotalType M U₁ r₁}).toReal) ≤
      (2 * Real.exp 1 * (k : ℝ) ^ 2 * α) ^ ((r₁ : ℝ) / 2) *
        (2 * (k : ℝ) * ((ℓ₁ - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (ℓ₁ - 1) := by
  classical
  intro ℓ₁
  rw [pmf_toOuterMeasure_eq_sum_filter]
  let D := randomHypergraphPMF k n' m hkn'
  let base : ℝ := 2 * Real.exp 1 * (k : ℝ) ^ 2 * α
  have hbase_pos : 0 < base :=
    mul_pos (mul_pos (mul_pos zero_lt_two (Real.exp_pos 1))
      (sq_pos_of_pos (Nat.cast_pos.mpr hk))) hα.1
  have hbase_le : base ≤ (Real.exp 1) ^ (-2 : ℤ) := by
    have h := mul_le_mul_of_nonneg_left hα.2 (show 0 ≤ 2 * Real.exp 1 * (k : ℝ) ^ 2 by positivity)
    refine h.trans_eq ?_
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    rw [zpow_neg, zpow_two]; field_simp [hk_ne, he_ne]
  have hbase_le1 : base ≤ 1 := hbase_le.trans <| by
    rw [zpow_neg, zpow_two, ← sq]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_exp zero_le_one))
  by_cases hU₁ : U₁.Nonempty
  · let u := U₁.min' hU₁
    let b := ℓ₁ - 1
    let W := U₁.erase u
    have hW_card : W.card = b := Finset.card_erase_of_mem (Finset.min'_mem U₁ hU₁)
    have huW : u ∉ W := Finset.notMem_erase u U₁
    have hevt_sub : Finset.univ.filter (fun M : KHypergraph k n' m ↦
          (ccPart M U₁).length = 1 ∧ HasRTotalType M U₁ r₁) ⊆
        Finset.univ.filter (fun M : KHypergraph k n' m ↦
          compRType M u = r₁ ∧ W ⊆ (leftComp M u).erase u) := fun M hM ↦ by
      obtain ⟨hlen1, hr⟩ := (Finset.mem_filter.mp hM).2
      rw [hasRTotalType_iff] at hr
      rw [ccPart_of_nonempty M hU₁] at hlen1 hr
      simp only [List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen1
      have hsdiff_empty : U₁ \ (U₁ ∩ leftComp M u) = ∅ := by
        by_contra hne
        have hcons := ccPart_of_nonempty M (Finset.nonempty_iff_ne_empty.mpr hne)
        rw [hlen1] at hcons; cases hcons
      have hU_sub : U₁ ⊆ leftComp M u := fun v hv ↦ by
        by_contra hnot
        have : v ∈ U₁ \ (U₁ ∩ leftComp M u) :=
          Finset.mem_sdiff.mpr ⟨hv, fun h ↦ hnot (Finset.mem_inter.mp h).2⟩
        simp [hsdiff_empty] at this
      have hprt : partRType M (U₁ ∩ leftComp M u) = r₁ := by
        change (List.map (partRType M)
          ((U₁ ∩ leftComp M u) :: ccPart M (U₁ \ (U₁ ∩ leftComp M u)))).sum = r₁ at hr
        rw [hlen1] at hr
        simpa using hr
      rw [partRType_eq_compRType M
        (Finset.mem_inter.mpr ⟨Finset.min'_mem U₁ hU₁, mem_leftComp_self M u⟩)
        Finset.inter_subset_right] at hprt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ M, hprt, fun v hv ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, hU_sub (Finset.mem_erase.mp hv).2⟩⟩
    rcases Nat.eq_zero_or_pos b with hb0 | hb_pos
    · change _ ≤ base ^ ((r₁ : ℝ) / 2) * (2 * (k : ℝ) * ((b : ℕ) : ℝ) / (n : ℝ)) ^ b
      simp only [hb0, pow_zero, mul_one]
      have hsub2 : Finset.univ.filter (fun M : KHypergraph k n' m ↦
            compRType M u = r₁ ∧ W ⊆ (leftComp M u).erase u) ⊆
          Finset.univ.filter (fun M ↦ r₁ ≤ compRType M u) :=
        fun M hM ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ M, (Finset.mem_filter.mp hM).2.1.ge⟩
      calc ∑ M ∈ Finset.univ.filter _, (D M).toReal
          ≤ base ^ r₁ :=
            (Finset.sum_le_sum_of_subset_of_nonneg (hevt_sub.trans hsub2)
              fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
              (comp_rType_ge_prob_le hk hkn' hn'_lo hn'_hi hα.1 hm u r₁)
        _ = base ^ (r₁ : ℝ) := (Real.rpow_natCast base r₁).symm
        _ ≤ base ^ ((r₁ : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1
              (by have hnn : (0 : ℝ) ≤ r₁ := Nat.cast_nonneg r₁; linarith)
    · rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁_pos
      · have hempty : Finset.univ.filter (fun M : KHypergraph k n' m ↦
            compRType M u = 0 ∧ W ⊆ (leftComp M u).erase u) = ∅ := by
          ext M; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and]
          intro hr0 hWsub
          rw [leftComp_eq_singleton_of_compRType_zero M hr0, Finset.erase_singleton,
            Finset.subset_empty] at hWsub
          have : W.card = 0 := by simp [hWsub]
          omega
        have h0sum : (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦
            (ccPart M U₁).length = 1 ∧ HasRTotalType M U₁ 0), (D M).toReal) ≤ 0 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hevt_sub
            fun _ _ _ ↦ ENNReal.toReal_nonneg).trans ?_
          rw [hempty, Finset.sum_empty]
        exact h0sum.trans (mul_nonneg (Real.rpow_nonneg hbase_pos.le _) (by positivity))
      · -- Average over all permutations `π ∈ Gfix` fixing `u`!
        let Gfix := Finset.univ.filter fun π : Equiv.Perm (Fin n') ↦ π u = u
        have hGfix_pos : (0 : ℝ) < Gfix.card := Nat.cast_pos.mpr
          (Finset.card_pos.mpr ⟨Equiv.refl _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
        have hD_const : ∀ M₁ M₂ : KHypergraph k n' m, (D M₁).toReal = (D M₂).toReal :=
          fun _ _ ↦ by simp [D, randomHypergraphPMF_apply_toReal]
        have hperm_inv : ∀ π ∈ Gfix,
            (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦
                compRType M u = r₁ ∧ W ⊆ (leftComp M u).erase u), (D M).toReal) =
            (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦
                compRType M u = r₁ ∧ W ⊆ ((leftComp M u).erase u).image (fun x ↦ π x)),
              (D M).toReal) :=
          fun π hπ ↦ by
            have hπu : π u = u := (Finset.mem_filter.mp hπ).2
            have hrtype : ∀ M : KHypergraph k n' m,
                compRType (permHypergraph π M) u = compRType M u := fun M ↦ by
              simp only [compRType_eq_card]; congr 1; ext j
              simp only [mem_rightComp_iff]
              have h := incidenceGraph_perm_reachable π M (Sum.inl u) (Sum.inr j)
              simpa [hπu] using h
            have hlcomp : ∀ M : KHypergraph k n' m, (leftComp (permHypergraph π M) u).erase u =
                ((leftComp M u).erase u).image (fun x ↦ π x) := fun M ↦ by
              ext w; simp only [Finset.mem_erase, Finset.mem_image, mem_leftComp_iff]
              refine ⟨fun ⟨hwu, hreach⟩ ↦
                  ⟨π.symm w, ⟨fun h ↦ hwu (by rw [← hπu, ← h]; simp), ?_⟩, by simp⟩,
                fun ⟨v, ⟨hvu, hreach⟩, hvw⟩ ↦ ⟨by rw [← hvw, ← hπu]; exact π.injective.ne hvu, ?_⟩⟩
              · have h := (incidenceGraph_perm_reachable π M (Sum.inl u) (Sum.inl (π.symm w))).mp
                exact h (by simpa [hπu] using hreach)
              · rw [← hvw]
                have h := (incidenceGraph_perm_reachable π M (Sum.inl u) (Sum.inl v)).mpr hreach
                simpa [hπu] using h
            symm
            refine Finset.sum_bij (fun M _ ↦ permHypergraph π M) (fun M hM ↦ ?_)
              (fun M₁ _ M₂ _ h ↦ (permHypergraph_bijective π).1 h)
              (fun M' hM' ↦ by
                obtain ⟨M, rfl⟩ := (permHypergraph_bijective π).2 M'
                obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hM').2
                exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hrtype M ▸ h1, hlcomp M ▸ h2⟩,
                  rfl⟩)
              (fun M _ ↦ hD_const _ _)
            obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hM).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hrtype M).trans h1, (hlcomp M) ▸ h2⟩
        have hn'1_ge : (n : ℝ) / 2 ≤ ((n' - 1 : ℕ) : ℝ) := by
          have : 1 ≤ n' := lt_of_lt_of_le hk hkn'
          rw [Nat.cast_sub this, Nat.cast_one]; linarith
        have hn_pos : 0 < n := lt_of_lt_of_le (lt_of_lt_of_le hk hkn') hn'_hi
        have hn'1_pos : 1 ≤ n' - 1 := by
          have : (0 : ℝ) < ((n' - 1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hn'1_ge
          exact_mod_cast this
        have havg : (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦
              compRType M u = r₁ ∧ W ⊆ (leftComp M u).erase u), (D M).toReal) ≤
            base ^ r₁ * (2 * (k : ℝ) * (r₁ : ℝ) / (n : ℝ)) ^ b := by
          have hsum_eq : (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦
                compRType M u = r₁ ∧ W ⊆ (leftComp M u).erase u), (D M).toReal) =
              (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦ compRType M u = r₁),
                (D M).toReal *
                  (((Gfix.filter fun π ↦
                      W ⊆ ((leftComp M u).erase u).image (fun x ↦ π x)).card : ℝ) /
                    (Gfix.card : ℝ))) := by
            have h1 : (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦
                  compRType M u = r₁ ∧ W ⊆ (leftComp M u).erase u), (D M).toReal) *
                (Gfix.card : ℝ) =
                ∑ π ∈ Gfix, ∑ M ∈ Finset.univ.filter (fun M ↦
                  compRType M u = r₁ ∧
                    W ⊆ ((leftComp M u).erase u).image (fun x ↦ π x)), (D M).toReal := by
              rw [← Finset.sum_congr rfl fun π hπ ↦ hperm_inv π hπ, Finset.sum_const, nsmul_eq_mul,
                mul_comm]
            rw [← eq_div_iff hGfix_pos.ne'] at h1
            rw [h1]
            have hinner : ∀ π : Equiv.Perm (Fin n'),
                (∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦
                  compRType M u = r₁ ∧
                    W ⊆ ((leftComp M u).erase u).image (fun x ↦ π x)), (D M).toReal) =
                ∑ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦ compRType M u = r₁),
                  if W ⊆ ((leftComp M u).erase u).image (fun x ↦ π x) then (D M).toReal else 0 :=
                    fun π ↦ by
              rw [← Finset.sum_filter, Finset.filter_filter]
            simp_rw [hinner]
            rw [Finset.sum_comm, Finset.sum_div]
            refine Finset.sum_congr rfl fun M _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
            ring
          rw [hsum_eq]
          have hcond_le : ∀ M ∈ Finset.univ.filter (fun M : KHypergraph k n' m ↦ compRType M u =
            r₁),
              ((Gfix.filter fun π ↦ W ⊆ ((leftComp M u).erase u).image (fun x ↦ π x)).card : ℝ) /
                (Gfix.card : ℝ) ≤ (2 * (k : ℝ) * (r₁ : ℝ) / (n : ℝ)) ^ b := fun M hM ↦ by
            have hrM : compRType M u = r₁ := (Finset.mem_filter.mp hM).2
            let S := (leftComp M u).erase u
            have hS_le_N : S.card ≤ n' - 1 := by
              have hsub : S ⊆ Finset.univ.erase u :=
                Finset.erase_subset_erase u (Finset.subset_univ _)
              simpa using Finset.card_le_card hsub
            have hS_le_kr : (S.card : ℝ) ≤ (k : ℝ) * (r₁ : ℝ) := by
              have hnat : S.card ≤ k * r₁ := (Finset.card_erase_le).trans
                (hrM ▸ card_leftComp_le_mul_compRType M (hrM ▸ hr₁_pos))
              exact_mod_cast hnat
            rw [frac_perm_fixing_subset u huW (Finset.notMem_erase u _), hW_card]
            refine (choose_div_choose_le_pow hS_le_N hn'1_pos).trans
              (pow_le_pow_left₀ (by positivity) ?_ b)
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn'1_pos) (Nat.cast_pos.mpr hn_pos)]
            have hmul := mul_le_mul hS_le_kr (show (n : ℝ) ≤ 2 * ((n' - 1 : ℕ) : ℝ) by linarith)
              (by positivity) (by positivity)
            linarith
          calc ∑ M ∈ Finset.univ.filter (fun M ↦ compRType M u = r₁), (D M).toReal * _
              ≤ ∑ M ∈ Finset.univ.filter (fun M ↦ compRType M u = r₁),
                  (D M).toReal * (2 * (k : ℝ) * (r₁ : ℝ) / (n : ℝ)) ^ b :=
                Finset.sum_le_sum fun M hM ↦
                  mul_le_mul_of_nonneg_left (hcond_le M hM) ENNReal.toReal_nonneg
            _ = (∑ M ∈ Finset.univ.filter (fun M ↦ compRType M u = r₁), (D M).toReal) *
                  (2 * (k : ℝ) * (r₁ : ℝ) / (n : ℝ)) ^ b := (Finset.sum_mul _ _ _).symm
            _ ≤ base ^ r₁ * (2 * (k : ℝ) * (r₁ : ℝ) / (n : ℝ)) ^ b :=
                mul_le_mul_of_nonneg_right
                  ((Finset.sum_le_sum_of_subset_of_nonneg
                    (fun M hM ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ M,
                      (Finset.mem_filter.mp hM).2.ge⟩)
                    fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
                    (comp_rType_ge_prob_le hk hkn' hn'_lo hn'_hi hα.1 hm u r₁))
                  (by positivity)
        -- Apply `base ^ (r₁ / 2) * r₁ ^ b ≤ exp (-r₁) * r₁ ^ b ≤ b ^ b`!
        have hexp_opt : base ^ ((r₁ : ℝ) / 2) * (r₁ : ℝ) ^ b ≤ (b : ℝ) ^ b := by
          have hb_r : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
          have ha_le : base ^ ((r₁ : ℝ) / 2) ≤ Real.exp (-(r₁ : ℝ)) := by
            calc base ^ ((r₁ : ℝ) / 2)
                ≤ ((Real.exp 1) ^ (-2 : ℤ)) ^ ((r₁ : ℝ) / 2) :=
                  Real.rpow_le_rpow hbase_pos.le hbase_le (by positivity)
              _ = Real.exp (-(r₁ : ℝ)) := by
                  have he2 : (Real.exp 1) ^ (-2 : ℤ) = Real.exp (-2) := by
                    rw [zpow_neg, zpow_two, ← Real.exp_add, ← Real.exp_neg]; congr 1; norm_num
                  rw [he2, ← Real.exp_mul]; congr 1; ring
          have hxe : ((r₁ : ℝ) / (b : ℝ)) * Real.exp (-((r₁ : ℝ) / (b : ℝ))) ≤ 1 := by
            have h1 := Real.add_one_le_exp ((r₁ : ℝ) / (b : ℝ) - 1)
            have h2 : (r₁ : ℝ) / (b : ℝ) ≤ Real.exp ((r₁ : ℝ) / (b : ℝ) - 1) := by linarith
            calc ((r₁ : ℝ) / (b : ℝ)) * Real.exp (-((r₁ : ℝ) / (b : ℝ)))
                ≤ Real.exp ((r₁ : ℝ) / (b : ℝ) - 1) * Real.exp (-((r₁ : ℝ) / (b : ℝ))) :=
                  mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
              _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
              _ ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
          have hpow := pow_le_pow_left₀ (by positivity) hxe b
          rw [mul_pow, div_pow, ← Real.exp_nat_mul,
            show (b : ℝ) * -((r₁ : ℝ) / (b : ℝ)) = -(r₁ : ℝ) by field_simp [hb_r.ne'],
            one_pow, div_mul_eq_mul_div, div_le_one (pow_pos hb_r b)] at hpow
          calc base ^ ((r₁ : ℝ) / 2) * (r₁ : ℝ) ^ b
              ≤ Real.exp (-(r₁ : ℝ)) * (r₁ : ℝ) ^ b :=
                mul_le_mul_of_nonneg_right ha_le (by positivity)
            _ ≤ (b : ℝ) ^ b := by linarith
        have hbase_split : base ^ r₁ = base ^ ((r₁ : ℝ) / 2) * base ^ ((r₁ : ℝ) / 2) := by
          rw [← Real.rpow_add hbase_pos, add_halves, Real.rpow_natCast]
        refine (Finset.sum_le_sum_of_subset_of_nonneg hevt_sub fun _ _ _ ↦
          ENNReal.toReal_nonneg).trans (havg.trans ?_)
        rw [hbase_split,
          show (2 * (k : ℝ) * (r₁ : ℝ) / (n : ℝ)) ^ b =
            (2 * (k : ℝ) / (n : ℝ)) ^ b * (r₁ : ℝ) ^ b by rw [← mul_pow]; congr 1; ring,
          show (2 * (k : ℝ) * (b : ℝ) / (n : ℝ)) ^ b =
            (2 * (k : ℝ) / (n : ℝ)) ^ b * (b : ℝ) ^ b by rw [← mul_pow]; congr 1; ring]
        calc (base ^ ((r₁ : ℝ) / 2) * base ^ ((r₁ : ℝ) / 2)) *
                ((2 * (k : ℝ) / (n : ℝ)) ^ b * (r₁ : ℝ) ^ b)
            = (base ^ ((r₁ : ℝ) / 2) * (2 * (k : ℝ) / (n : ℝ)) ^ b) *
                (base ^ ((r₁ : ℝ) / 2) * (r₁ : ℝ) ^ b) := by ring
          _ ≤ (base ^ ((r₁ : ℝ) / 2) * (2 * (k : ℝ) / (n : ℝ)) ^ b) * (b : ℝ) ^ b :=
              mul_le_mul_of_nonneg_left hexp_opt (by positivity)
          _ = base ^ ((r₁ : ℝ) / 2) * ((2 * (k : ℝ) / (n : ℝ)) ^ b * (b : ℝ) ^ b) := by ring
  · have hempty : Finset.univ.filter (fun M : KHypergraph k n' m ↦
        (ccPart M U₁).length = 1 ∧ HasRTotalType M U₁ r₁) = ∅ := by
      ext M; simp [Finset.not_nonempty_iff_eq_empty.mp hU₁, ccPart_empty]
    rw [hempty, Finset.sum_empty]; positivity

end ComponentProbabilityBounds

end Papers.arxiv_2207_07158
