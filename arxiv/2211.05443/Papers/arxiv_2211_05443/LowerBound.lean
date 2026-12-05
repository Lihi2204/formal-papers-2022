module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Optimal exact
   quantum algorithm for the promised element distinctness problem", arXiv:2211.05443,
   https://arxiv.org/abs/2211.05443, DOI: https://doi.org/10.1016/j.tcs.2024.114551. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05443.Defs
public import Papers.arxiv_2211_05443.FXRSearch
public import Papers.arxiv_2211_05443.LowerBoundOperator
public import Papers.arxiv_2211_05443.ValueSpectralAdversary

import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query Lower Bound (Lemma 3) and Tight `Θ(N^(2/3))` Optimality

This module completes Section 3.4 of Guanzhong Li and Lvzhou Li, *Optimal exact quantum algorithm
for the promised element distinctness problem* (`arXiv:2211.05443`), giving a self-contained proof
under standard Lean axioms of:

1. Rosmanis's `Ω(N^(2/3))` negative-weight spectral adversary lower bound
   `ADV±(ED_{N, M}) ≥ (1 / 63) N^(2/3)` for all `N ≥ 2` and `M ≥ N`, proved via the sparse
   collision-permutation operator `A` (`LowerBoundOperator`) composed with the averaged
   partial-bijection filtration projection `M_K` (`LowerBoundFiltration`), and lifted from
   `M = N` to `M ≥ N` via `valueGeneralAdversary_mono_embedding`.
2. **Lemma 3 (`thm:lower`)**: both the bounded-error decision query lower bound and the exact
   (`ε = 0`) search/decision query lower bound `(1 / 126) N^(2/3) ≤ T` for Problem 1
   (`problem:at_most_1`) in the quantum value-query model.
3. **Tight optimality corollary**: combining Theorem 1 (`theorem_exact_promised_ed`) and Lemma 3
   (`lemma_lower_bound_exact`) establishes that the exact quantum query complexity of Problem 1 is
   `Θ(N^(2/3))`.

## Main results

* `Papers.arxiv_2211_05443.adv_promisedED_ge`:
  `(1 / 63) N^(2/3) ≤ valueGeneralAdversary HasAtMostOneCollision promisedEDDecision` for all
  `2 ≤ N ≤ M`.
* `Papers.arxiv_2211_05443.lemma_lower_bound_decision_bounded`: bounded-error quantum query
  lower bound `(1 - 2√(ε(1-ε))) / 126 * N^(2/3) ≤ T` for the decision version of Problem 1.
* `Papers.arxiv_2211_05443.lemma_lower_bound_decision_exact`: exact quantum query lower bound
  `(1 / 126) N^(2/3) ≤ T` for the decision version of Problem 1.
* `Papers.arxiv_2211_05443.lemma_lower_bound_exact`: **Lemma 3 (`thm:lower`)**, exact quantum
  query lower bound `(1 / 126) N^(2/3) ≤ T` for Problem 1 (`problem:at_most_1`).
* `Papers.arxiv_2211_05443.theorem_optimal_promised_ed`: tight `Θ(N^(2/3))` optimality of
  Algorithm 1 for Problem 1.

## References

* G. Li, L. Li, *Optimal exact quantum algorithm for the promised element distinctness problem*,
  Section 3.4, Lemma 3 (`thm:lower`), `arXiv:2211.05443`.
* A. Rosmanis, *Quantum adversary lower bound for element distinctness with small range*,
  Chicago J. Theoret. Comput. Sci., 2014.
* P. Høyer, T. Lee, R. Špalek, *Negative weights make adversaries stronger*, STOC 2007.
-/

public section

namespace Papers.arxiv_2211_05443

open Finset Cslib.Quantum
open scoped RealInnerProductSpace

/-! ### Bounding the Remainder `R_0` on `a ≠ 0` and `a = 0` -/

private theorem swap_zero_mul_swap_zero {N : ℕ} [NeZero N] {b c : Fin N} (hb : b ≠ 0)
    (hc : c ≠ 0) (hbc : b ≠ c) :
    Equiv.swap (0 : Fin N) b * Equiv.swap (0 : Fin N) c =
      Equiv.swap (0 : Fin N) c * Equiv.swap b c := by
  refine Equiv.ext fun k ↦ ?_
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases h0 : k = 0
  · subst h0; simp [hc, hb.symm, hc.symm, hbc.symm]
  · by_cases hkb : k = b
    · subst hkb; simp [hb, hc, hbc]
    · by_cases hkc : k = c
      · subst hkc; simp [hb, hc, hbc, hbc.symm]
      · simp [h0, hkb, hkc]

private theorem sum_orderedPair_eq_filter {N : ℕ} (F : Fin N × Fin N → ℝ) :
    ∑ p : OrderedPair N, F p.1 = ∑ p : Fin N × Fin N with p.1 < p.2, F p := by
  refine Finset.sum_bij (fun p _ ↦ p.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
  · intro p _; exact mem_filter.mpr ⟨mem_univ _, p.2⟩
  · intro p hp; exact ⟨⟨p, (mem_filter.mp hp).2⟩, mem_univ _, rfl⟩

/-- Sum-of-squares bound for `a ≠ 0` terms of `R_0`: `≤ 81 B`. -/
private theorem rem0_ne_zero_sum_sq_le {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (h : Fin N → PermSpace N) {B : ℝ} (hB : ∑ u : Fin N, ‖h u‖ ^ 2 ≤ B) :
    ∑ q : CollIndex N with q.1.1.1 ≠ 0,
      (∑ z : Equiv.Perm (Fin N),
        magicMat N q z * ((h (z 0)).ofLp z - (h (collInput q 0)).ofLp z)) ^ 2 ≤ 81 * B := by
  have hN2pos : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hB0 : 0 ≤ B := (sum_nonneg fun _ _ ↦ sq_nonneg _).trans hB
  have hformula : ∀ q : CollIndex N, q.1.1.1 ≠ 0 →
      (∑ z : Equiv.Perm (Fin N),
        magicMat N q z * ((h (z 0)).ofLp z - (h (collInput q 0)).ofLp z)) =
      ((N : ℝ) - 2)⁻¹ *
        (((h ((q.2 * Equiv.swap q.1.1.1 0) 0)).ofLp (q.2 * Equiv.swap q.1.1.1 0) +
          (h ((q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 0) 0)).ofLp
            (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 0) -
          (h ((q.2 * Equiv.swap q.1.1.2 0) 0)).ofLp (q.2 * Equiv.swap q.1.1.2 0) -
          (h ((q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 0) 0)).ofLp
            (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 0)) -
         ((h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.1 0) +
          (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 0) -
          (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.2 0) -
          (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 0))) := by
    intro q ha0
    have hb0 : q.1.1.2 ≠ 0 := by
      intro hb
      have hlt : q.1.1.1.val < q.1.1.2.val := q.1.2
      rw [hb] at hlt
      simp at hlt
    have hx0 : collInput q 0 = q.2 0 := by
      rw [collInput_apply]
      simp only [Ne.symm ha0, ↓reduceIte]
    rw [sum_magicMat_mul, hx0]
    have hswab0 : (q.2 * Equiv.swap q.1.1.1 q.1.1.2) 0 = q.2 0 := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) (Ne.symm hb0)]
    rw [sub_self, hswab0, sub_self, add_zero, zero_add]
    congr 1
    have hmem0 : (0 : Fin N) ∈ univ.filter fun c : Fin N ↦ c ≠ q.1.1.1 ∧ c ≠ q.1.1.2 :=
      mem_filter.mpr ⟨mem_univ _, Ne.symm ha0, Ne.symm hb0⟩
    rw [Finset.sum_eq_single (0 : Fin N)]
    · ring
    · intro c _ hc0
      have hc0' : (0 : Fin N) ≠ c := Ne.symm hc0
      have h1 : (q.2 * Equiv.swap q.1.1.1 c) 0 = q.2 0 := by
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) hc0']
      have h2 : (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 c) 0 = q.2 0 := by
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hb0) hc0',
          Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) (Ne.symm hb0)]
      have h3 : (q.2 * Equiv.swap q.1.1.2 c) 0 = q.2 0 := by
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hb0) hc0']
      have h4 : (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 c) 0 = q.2 0 := by
        simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) hc0',
          Equiv.swap_apply_of_ne_of_ne (Ne.symm ha0) (Ne.symm hb0)]
      rw [h1, h2, h3, h4]
      ring
    · intro hnot; exact (hnot hmem0).elim
  have htype1 : ∀ σ : OrderedPair N → Equiv.Perm (Fin N),
      ∑ q : CollIndex N with q.1.1.1 ≠ 0,
        (((N : ℝ) - 2)⁻¹ * (h ((q.2 * σ q.1) 0)).ofLp (q.2 * σ q.1)) ^ 2 ≤ (3 / 2 : ℝ) * B := by
    intro σ
    have hinner : ∀ p : OrderedPair N,
        ∑ y : Equiv.Perm (Fin N), ((h ((y * σ p) 0)).ofLp (y * σ p)) ^ 2 ≤ B := by
      intro p
      have hreidx : ∑ y : Equiv.Perm (Fin N), ((h ((y * σ p) 0)).ofLp (y * σ p)) ^ 2 =
          ∑ z : Equiv.Perm (Fin N), ((h (z 0)).ofLp z) ^ 2 :=
        Fintype.sum_equiv (Equiv.mulRight (σ p)) _ _ fun _ ↦ rfl
      rw [hreidx]
      calc ∑ z : Equiv.Perm (Fin N), ((h (z 0)).ofLp z) ^ 2
          ≤ ∑ z : Equiv.Perm (Fin N), ∑ u : Fin N, ((h u).ofLp z) ^ 2 :=
            sum_le_sum fun z _ ↦
              single_le_sum (f := fun u : Fin N ↦ ((h u).ofLp z) ^ 2)
                (fun u _ ↦ sq_nonneg _) (mem_univ (z 0))
        _ = ∑ u : Fin N, ∑ z : Equiv.Perm (Fin N), ‖(h u).ofLp z‖ ^ 2 := by
            rw [Finset.sum_comm]
            exact sum_congr rfl fun u _ ↦ sum_congr rfl fun z _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        _ = ∑ u : Fin N, ‖h u‖ ^ 2 :=
            sum_congr rfl fun u _ ↦ (EuclideanSpace.norm_sq_eq (h u)).symm
        _ ≤ B := hB
    have hcard_le : (Fintype.card (OrderedPair N) : ℝ) / ((N : ℝ) - 2) ^ 2 ≤ 3 / 2 := by
      have hcard_real : (Fintype.card (OrderedPair N) : ℝ) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
        have hnat := two_mul_card_orderedPair N
        have hcast : ((2 * Fintype.card (OrderedPair N) : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hcast
        linarith
      rw [div_le_iff₀ (sq_pos_of_pos hN2pos)]
      have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    calc ∑ q : CollIndex N with q.1.1.1 ≠ 0,
          (((N : ℝ) - 2)⁻¹ * (h ((q.2 * σ q.1) 0)).ofLp (q.2 * σ q.1)) ^ 2
        ≤ ∑ q : CollIndex N,
          (((N : ℝ) - 2)⁻¹ * (h ((q.2 * σ q.1) 0)).ofLp (q.2 * σ q.1)) ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = (((N : ℝ) - 2) ^ 2)⁻¹ *
          ∑ p : OrderedPair N, ∑ y : Equiv.Perm (Fin N),
            ((h ((y * σ p) 0)).ofLp (y * σ p)) ^ 2 := by
          rw [Fintype.sum_prod_type, mul_sum]
          refine sum_congr rfl fun p _ ↦ ?_
          rw [mul_sum]
          exact sum_congr rfl fun y _ ↦ by rw [mul_pow, inv_pow]
      _ ≤ (((N : ℝ) - 2) ^ 2)⁻¹ * ∑ _p : OrderedPair N, B :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun p _ ↦ hinner p) (by positivity)
      _ = ((Fintype.card (OrderedPair N) : ℝ) / ((N : ℝ) - 2) ^ 2) * B := by
          simp [div_eq_mul_inv, mul_comm, mul_left_comm]
      _ ≤ (3 / 2 : ℝ) * B := mul_le_mul_of_nonneg_right hcard_le hB0
  have htype2_fst : ∀ σ : OrderedPair N → Equiv.Perm (Fin N),
      (∀ p : OrderedPair N, p.1.1 ≠ 0 → (σ p)⁻¹ 0 = p.1.1) →
      ∑ q : CollIndex N with q.1.1.1 ≠ 0,
        (((N : ℝ) - 2)⁻¹ * (h (q.2 0)).ofLp (q.2 * σ q.1)) ^ 2 ≤ B := by
    intro σ hσ
    have hinner : ∀ p : OrderedPair N, p.1.1 ≠ 0 →
        ∑ y : Equiv.Perm (Fin N), ((h (y 0)).ofLp (y * σ p)) ^ 2 =
          ∑ z : Equiv.Perm (Fin N), ((h (z p.1.1)).ofLp z) ^ 2 := by
      intro p hp
      refine Fintype.sum_equiv (Equiv.mulRight (σ p)) _ _ fun y ↦ ?_
      simp only [Equiv.coe_mulRight]
      have hz : (y * σ p) p.1.1 = y 0 := by
        rw [← hσ p hp, Equiv.Perm.mul_apply, perm_apply_inv]
      rw [hz]
    have hsum_pair : ∑ p : OrderedPair N, ∑ z : Equiv.Perm (Fin N),
        ((h (z p.1.1)).ofLp z) ^ 2 ≤ (N : ℝ) * B := by
      calc ∑ p : OrderedPair N, ∑ z : Equiv.Perm (Fin N), ((h (z p.1.1)).ofLp z) ^ 2
          = ∑ p : Fin N × Fin N with p.1 < p.2,
              ∑ z : Equiv.Perm (Fin N), ((h (z p.1)).ofLp z) ^ 2 :=
            sum_orderedPair_eq_filter fun p ↦ ∑ z : Equiv.Perm (Fin N), ((h (z p.1)).ofLp z) ^ 2
        _ ≤ ∑ p : Fin N × Fin N, ∑ z : Equiv.Perm (Fin N), ((h (z p.1)).ofLp z) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
        _ = ∑ a : Fin N, ∑ _b : Fin N, ∑ z : Equiv.Perm (Fin N), ((h (z a)).ofLp z) ^ 2 :=
            Fintype.sum_prod_type _
        _ = (N : ℝ) * ∑ z : Equiv.Perm (Fin N), ∑ a : Fin N, ((h (z a)).ofLp z) ^ 2 := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
            rw [Finset.sum_comm]
        _ = (N : ℝ) * ∑ z : Equiv.Perm (Fin N), ∑ u : Fin N, ((h u).ofLp z) ^ 2 := by
            congr 1
            refine sum_congr rfl fun z _ ↦ Fintype.sum_equiv z _ _ fun _ ↦ rfl
        _ = (N : ℝ) * ∑ u : Fin N, ‖h u‖ ^ 2 := by
            congr 1
            rw [Finset.sum_comm]
            refine sum_congr rfl fun u _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            exact sum_congr rfl fun z _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ (N : ℝ) * B := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg N)
    have hdiv : (N : ℝ) / ((N : ℝ) - 2) ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (sq_pos_of_pos hN2pos)]
      have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hfilt : ∑ q : CollIndex N with q.1.1.1 ≠ 0,
          (((N : ℝ) - 2)⁻¹ * (h (q.2 0)).ofLp (q.2 * σ q.1)) ^ 2 =
        (((N : ℝ) - 2) ^ 2)⁻¹ *
          ∑ p : OrderedPair N with p.1.1 ≠ 0,
            ∑ y : Equiv.Perm (Fin N), ((h (y 0)).ofLp (y * σ p)) ^ 2 := by
      rw [sum_filter, Fintype.sum_prod_type, sum_filter, mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1.1 = 0
      · simp [hp]
      · simp only [ne_eq, hp, not_false_eq_true, ↓reduceIte, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [mul_pow, inv_pow]
    rw [hfilt]
    calc (((N : ℝ) - 2) ^ 2)⁻¹ *
          ∑ p : OrderedPair N with p.1.1 ≠ 0,
            ∑ y : Equiv.Perm (Fin N), ((h (y 0)).ofLp (y * σ p)) ^ 2
        = (((N : ℝ) - 2) ^ 2)⁻¹ *
          ∑ p : OrderedPair N with p.1.1 ≠ 0,
            ∑ z : Equiv.Perm (Fin N), ((h (z p.1.1)).ofLp z) ^ 2 := by
          congr 1
          exact sum_congr rfl fun p hp ↦ hinner p (mem_filter.mp hp).2
      _ ≤ (((N : ℝ) - 2) ^ 2)⁻¹ *
          ∑ p : OrderedPair N, ∑ z : Equiv.Perm (Fin N), ((h (z p.1.1)).ofLp z) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ ≤ (((N : ℝ) - 2) ^ 2)⁻¹ * ((N : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum_pair (by positivity)
      _ = ((N : ℝ) / ((N : ℝ) - 2) ^ 2) * B := by ring
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hdiv hB0
      _ = B := one_mul B
  have htype2_snd : ∀ σ : OrderedPair N → Equiv.Perm (Fin N),
      (∀ p : OrderedPair N, p.1.1 ≠ 0 → (σ p)⁻¹ 0 = p.1.2) →
      ∑ q : CollIndex N with q.1.1.1 ≠ 0,
        (((N : ℝ) - 2)⁻¹ * (h (q.2 0)).ofLp (q.2 * σ q.1)) ^ 2 ≤ B := by
    intro σ hσ
    have hinner : ∀ p : OrderedPair N, p.1.1 ≠ 0 →
        ∑ y : Equiv.Perm (Fin N), ((h (y 0)).ofLp (y * σ p)) ^ 2 =
          ∑ z : Equiv.Perm (Fin N), ((h (z p.1.2)).ofLp z) ^ 2 := by
      intro p hp
      refine Fintype.sum_equiv (Equiv.mulRight (σ p)) _ _ fun y ↦ ?_
      simp only [Equiv.coe_mulRight]
      have hz : (y * σ p) p.1.2 = y 0 := by
        rw [← hσ p hp, Equiv.Perm.mul_apply, perm_apply_inv]
      rw [hz]
    have hsum_pair : ∑ p : OrderedPair N, ∑ z : Equiv.Perm (Fin N),
        ((h (z p.1.2)).ofLp z) ^ 2 ≤ (N : ℝ) * B := by
      calc ∑ p : OrderedPair N, ∑ z : Equiv.Perm (Fin N), ((h (z p.1.2)).ofLp z) ^ 2
          = ∑ p : Fin N × Fin N with p.1 < p.2,
              ∑ z : Equiv.Perm (Fin N), ((h (z p.2)).ofLp z) ^ 2 :=
            sum_orderedPair_eq_filter fun p ↦ ∑ z : Equiv.Perm (Fin N), ((h (z p.2)).ofLp z) ^ 2
        _ ≤ ∑ p : Fin N × Fin N, ∑ z : Equiv.Perm (Fin N), ((h (z p.2)).ofLp z) ^ 2 :=
            sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
        _ = ∑ _a : Fin N, ∑ b : Fin N, ∑ z : Equiv.Perm (Fin N), ((h (z b)).ofLp z) ^ 2 :=
            Fintype.sum_prod_type _
        _ = (N : ℝ) * ∑ z : Equiv.Perm (Fin N), ∑ b : Fin N, ((h (z b)).ofLp z) ^ 2 := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [Finset.sum_comm]
        _ = (N : ℝ) * ∑ z : Equiv.Perm (Fin N), ∑ u : Fin N, ((h u).ofLp z) ^ 2 := by
            congr 1
            refine sum_congr rfl fun z _ ↦ Fintype.sum_equiv z _ _ fun _ ↦ rfl
        _ = (N : ℝ) * ∑ u : Fin N, ‖h u‖ ^ 2 := by
            congr 1
            rw [Finset.sum_comm]
            refine sum_congr rfl fun u _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            exact sum_congr rfl fun z _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ (N : ℝ) * B := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg N)
    have hdiv : (N : ℝ) / ((N : ℝ) - 2) ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (sq_pos_of_pos hN2pos)]
      have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith
    have hfilt : ∑ q : CollIndex N with q.1.1.1 ≠ 0,
          (((N : ℝ) - 2)⁻¹ * (h (q.2 0)).ofLp (q.2 * σ q.1)) ^ 2 =
        (((N : ℝ) - 2) ^ 2)⁻¹ *
          ∑ p : OrderedPair N with p.1.1 ≠ 0,
            ∑ y : Equiv.Perm (Fin N), ((h (y 0)).ofLp (y * σ p)) ^ 2 := by
      rw [sum_filter, Fintype.sum_prod_type, sum_filter, mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      by_cases hp : p.1.1 = 0
      · simp [hp]
      · simp only [ne_eq, hp, not_false_eq_true, ↓reduceIte, mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [mul_pow, inv_pow]
    rw [hfilt]
    calc (((N : ℝ) - 2) ^ 2)⁻¹ *
          ∑ p : OrderedPair N with p.1.1 ≠ 0,
            ∑ y : Equiv.Perm (Fin N), ((h (y 0)).ofLp (y * σ p)) ^ 2
        = (((N : ℝ) - 2) ^ 2)⁻¹ *
          ∑ p : OrderedPair N with p.1.1 ≠ 0,
            ∑ z : Equiv.Perm (Fin N), ((h (z p.1.2)).ofLp z) ^ 2 := by
          congr 1
          exact sum_congr rfl fun p hp ↦ hinner p (mem_filter.mp hp).2
      _ ≤ (((N : ℝ) - 2) ^ 2)⁻¹ *
          ∑ p : OrderedPair N, ∑ z : Equiv.Perm (Fin N), ((h (z p.1.2)).ofLp z) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ ≤ (((N : ℝ) - 2) ^ 2)⁻¹ * ((N : ℝ) * B) :=
          mul_le_mul_of_nonneg_left hsum_pair (by positivity)
      _ = ((N : ℝ) / ((N : ℝ) - 2) ^ 2) * B := by ring
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right hdiv hB0
      _ = B := one_mul B
  have h8sq : ∀ t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ : ℝ,
      (t₁ + t₂ - t₃ - t₄ - (t₅ + t₆ - t₇ - t₈)) ^ 2 ≤
        8 * (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 + t₅ ^ 2 + t₆ ^ 2 + t₇ ^ 2 + t₈ ^ 2) := by
    intro t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈
    let a : Fin 8 → ℝ := ![t₁, t₂, -t₃, -t₄, -t₅, -t₆, t₇, t₈]
    have hcs := sq_sum_le_card_mul_sum_sq (univ : Finset (Fin 8)) a
    simp only [Fin.sum_univ_eight, card_univ, Fintype.card_fin, Nat.cast_ofNat, a,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_sq] at hcs
    linarith
  have hpt : ∀ q ∈ univ.filter fun q : CollIndex N ↦ q.1.1.1 ≠ 0,
      (∑ z : Equiv.Perm (Fin N),
        magicMat N q z * ((h (z 0)).ofLp z - (h (collInput q 0)).ofLp z)) ^ 2 ≤
      8 * ((((N : ℝ) - 2)⁻¹ *
            (h ((q.2 * Equiv.swap q.1.1.1 0) 0)).ofLp (q.2 * Equiv.swap q.1.1.1 0)) ^ 2 +
           (((N : ℝ) - 2)⁻¹ *
            (h ((q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 0) 0)).ofLp
              (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 0)) ^ 2 +
           (((N : ℝ) - 2)⁻¹ *
            (h ((q.2 * Equiv.swap q.1.1.2 0) 0)).ofLp (q.2 * Equiv.swap q.1.1.2 0)) ^ 2 +
           (((N : ℝ) - 2)⁻¹ *
            (h ((q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 0) 0)).ofLp
              (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 0)) ^ 2 +
           (((N : ℝ) - 2)⁻¹ *
            (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.1 0)) ^ 2 +
           (((N : ℝ) - 2)⁻¹ *
            (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 0)) ^ 2 +
           (((N : ℝ) - 2)⁻¹ *
            (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.2 0)) ^ 2 +
           (((N : ℝ) - 2)⁻¹ *
            (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 0)) ^ 2) := by
    intro q hq
    rw [hformula q (mem_filter.mp hq).2]
    have hrew := h8sq
      (((N : ℝ) - 2)⁻¹ * (h ((q.2 * Equiv.swap q.1.1.1 0) 0)).ofLp (q.2 * Equiv.swap q.1.1.1 0))
      (((N : ℝ) - 2)⁻¹ * (h ((q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 0) 0)).ofLp
        (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 0))
      (((N : ℝ) - 2)⁻¹ * (h ((q.2 * Equiv.swap q.1.1.2 0) 0)).ofLp (q.2 * Equiv.swap q.1.1.2 0))
      (((N : ℝ) - 2)⁻¹ * (h ((q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 0) 0)).ofLp
        (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 0))
      (((N : ℝ) - 2)⁻¹ * (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.1 0))
      (((N : ℝ) - 2)⁻¹ * (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.2 0))
      (((N : ℝ) - 2)⁻¹ * (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.2 0))
      (((N : ℝ) - 2)⁻¹ * (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.1 q.1.1.2 * Equiv.swap q.1.1.1 0))
    convert hrew using 2
    ring
  have hb1 := htype1 (fun p ↦ Equiv.swap p.1.1 0)
  have hb2 := htype1 (fun p ↦ Equiv.swap p.1.1 p.1.2 * Equiv.swap p.1.2 0)
  have hb3 := htype1 (fun p ↦ Equiv.swap p.1.2 0)
  have hb4 := htype1 (fun p ↦ Equiv.swap p.1.1 p.1.2 * Equiv.swap p.1.1 0)
  have hb5 := htype2_fst (fun p ↦ Equiv.swap p.1.1 0) fun p _ ↦ by simp
  have hb6 := htype2_snd (fun p ↦ Equiv.swap p.1.1 p.1.2 * Equiv.swap p.1.2 0) fun p hp ↦ by
    have hb0 : p.1.2 ≠ 0 := by
      intro hb; have hlt : p.1.1.val < p.1.2.val := p.2; rw [hb] at hlt; simp at hlt
    simp [mul_inv_rev, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hp) (Ne.symm hb0)]
  have hb7 := htype2_snd (fun p ↦ Equiv.swap p.1.2 0) fun p _ ↦ by simp
  have hb8 := htype2_fst (fun p ↦ Equiv.swap p.1.1 p.1.2 * Equiv.swap p.1.1 0) fun p hp ↦ by
    have hb0 : p.1.2 ≠ 0 := by
      intro hb; have hlt : p.1.1.val < p.1.2.val := p.2; rw [hb] at hlt; simp at hlt
    simp [mul_inv_rev, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hp) (Ne.symm hb0)]
  have hsum := sum_le_sum hpt
  simp only [← mul_sum, sum_add_distrib] at hsum
  simp only [mul_assoc] at hsum hb2 hb4 hb6 hb8
  linarith

/-- Sum-of-squares bound for `a = 0` terms of `R_0`: `≤ 196 K B` when every `h u ∈ V_{K-1}`. -/
private theorem rem0_eq_zero_sum_sq_le {N K : ℕ} [NeZero N] (hN : 4 ≤ N) (hK : 1 ≤ K)
    (h : Fin N → PermSpace N) (hmem : ∀ u : Fin N, h u ∈ filtSubspace N (K - 1))
    {B : ℝ} (hB : ∑ u : Fin N, ‖h u‖ ^ 2 ≤ B) :
    ∑ q : CollIndex N with q.1.1.1 = 0,
      (∑ z : Equiv.Perm (Fin N),
        magicMat N q z * ((h (z 0)).ofLp z - (h (collInput q 0)).ofLp z)) ^ 2 ≤
      196 * (K : ℝ) * B := by
  have hN2pos : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (4 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hB0 : 0 ≤ B := (sum_nonneg fun _ _ ↦ sq_nonneg _).trans hB
  let S (b : Fin N) : Finset (Fin N) := univ.filter fun c : Fin N ↦ c ≠ 0 ∧ c ≠ b
  have hScard : ∀ b : Fin N, b ≠ 0 → (S b).card = N - 2 := fun b hb ↦
    card_filter_ne_two (Ne.symm hb)
  have hformula : ∀ q : CollIndex N, q.1.1.1 = 0 →
      (∑ z : Equiv.Perm (Fin N),
        magicMat N q z * ((h (z 0)).ofLp z - (h (collInput q 0)).ofLp z)) =
      ((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
        (((h (q.2 0)).ofLp q.2 - (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.2 c)) +
         ((h ((q.2 * Equiv.swap 0 c) 0)).ofLp (q.2 * Equiv.swap 0 c) -
          (h ((q.2 * Equiv.swap 0 c) 0)).ofLp
            ((q.2 * Equiv.swap 0 c) * Equiv.swap q.1.1.2 c)) -
         ((h (q.2 q.1.1.2)).ofLp q.2 - (h (q.2 q.1.1.2)).ofLp (q.2 * Equiv.swap q.1.1.2 c)) -
         ((h ((q.2 * Equiv.swap 0 c) q.1.1.2)).ofLp (q.2 * Equiv.swap 0 c) -
          (h ((q.2 * Equiv.swap 0 c) q.1.1.2)).ofLp
            ((q.2 * Equiv.swap 0 c) * Equiv.swap q.1.1.2 c))) := by
    intro q ha0
    set b := q.1.1.2
    set y := q.2
    have hb0 : b ≠ 0 := by rw [← ha0]; exact q.1.2.ne'
    have hx0 : collInput q 0 = y b := by
      rw [collInput_apply]
      simp only [ha0, ↓reduceIte, b, y]
    rw [sum_magicMat_mul, ha0, hx0]
    have hsw0b : (y * Equiv.swap 0 b) 0 = y b := by simp [Equiv.Perm.mul_apply]
    rw [hsw0b, sub_self, add_zero]
    have hconst : (h (y 0)).ofLp y - (h (y b)).ofLp y =
        ((N : ℝ) - 2)⁻¹ * ∑ _c ∈ S b, ((h (y 0)).ofLp y - (h (y b)).ofLp y) := by
      rw [sum_const, hScard b hb0, nsmul_eq_mul, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
      field_simp [hN2pos.ne']
    conv_lhs => rw [hconst]
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun c hc ↦ ?_
    obtain ⟨hc0, hcb⟩ := (mem_filter.mp hc).2
    have h0bc : (y * Equiv.swap 0 b * Equiv.swap b c) 0 = y b := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hb0) (Ne.symm hc0)]
    have hbc0 : (y * Equiv.swap b c) 0 = y 0 := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hb0) (Ne.symm hc0)]
    have h0c0 : (y * Equiv.swap 0 c) 0 = y c := by simp [Equiv.Perm.mul_apply]
    have h0cb : (y * Equiv.swap 0 c) b = y b := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hb0 (Ne.symm hcb)]
    have hperm : y * Equiv.swap 0 b * Equiv.swap 0 c =
        (y * Equiv.swap 0 c) * Equiv.swap b c := by
      rw [mul_assoc, swap_zero_mul_swap_zero hb0 hc0 (Ne.symm hcb), ← mul_assoc]
    have h0b0c0 : ((y * Equiv.swap 0 c) * Equiv.swap b c) 0 = y c := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hb0) (Ne.symm hc0)]
    rw [h0bc, sub_self, add_zero, hbc0, hperm, h0b0c0, h0c0, h0cb]
    ring
  have hlap_bound :
      ((N : ℝ) - 2)⁻¹ *
        ∑ b : Fin N with b ≠ 0, ∑ c ∈ S b, ∑ u : Fin N,
          ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 ≤ 12 * (K : ℝ) * B := by
    have hper_u : ∀ u : Fin N,
        ∑ b : Fin N with b ≠ 0, ∑ c ∈ S b,
          ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 ≤
        8 * (K : ℝ) * ((N : ℝ) - 1) * ‖h u‖ ^ 2 := by
      intro u
      have hrhs_eq :
          ∑ p : Fin N × Fin N with p.1 < p.2,
            ‖h u - rightPerm (Equiv.swap p.1 p.2) (h u)‖ ^ 2 =
          ∑ b : Fin N, ∑ c : Fin N with b < c,
            ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 := by
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun b _ ↦ (sum_filter _ _).symm
      have hpair_lt :
          ∑ b : Fin N with b ≠ 0, ∑ c ∈ (S b).filter (fun c ↦ b < c),
            ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 ≤
          ∑ p : Fin N × Fin N with p.1 < p.2,
            ‖h u - rightPerm (Equiv.swap p.1 p.2) (h u)‖ ^ 2 := by
        rw [hrhs_eq]
        calc ∑ b : Fin N with b ≠ 0, ∑ c ∈ (S b).filter (fun c ↦ b < c),
              ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2
            ≤ ∑ b : Fin N with b ≠ 0, ∑ c : Fin N with b < c,
                ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 :=
              sum_le_sum fun b _ ↦ sum_le_sum_of_subset_of_nonneg
                (fun c hc ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
                (fun _ _ _ ↦ sq_nonneg _)
          _ ≤ ∑ b : Fin N, ∑ c : Fin N with b < c,
                ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 :=
              sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
      have hpair_gt :
          ∑ b : Fin N with b ≠ 0, ∑ c ∈ (S b).filter (fun c ↦ c < b),
            ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 ≤
          ∑ p : Fin N × Fin N with p.1 < p.2,
            ‖h u - rightPerm (Equiv.swap p.1 p.2) (h u)‖ ^ 2 := by
        rw [hrhs_eq]
        calc ∑ b : Fin N with b ≠ 0, ∑ c ∈ (S b).filter (fun c ↦ c < b),
              ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2
            ≤ ∑ b : Fin N with b ≠ 0, ∑ c : Fin N with c < b,
                ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 :=
              sum_le_sum fun b _ ↦ sum_le_sum_of_subset_of_nonneg
                (fun c hc ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
                (fun _ _ _ ↦ sq_nonneg _)
          _ ≤ ∑ b : Fin N, ∑ c : Fin N with c < b,
                ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 :=
              sum_le_univ_sum_of_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
          _ = ∑ c : Fin N, ∑ b : Fin N with c < b,
                ‖h u - rightPerm (Equiv.swap c b) (h u)‖ ^ 2 := by
              simp only [sum_filter]
              rw [Finset.sum_comm]
              refine sum_congr rfl fun c _ ↦ sum_congr rfl fun b _ ↦ ?_
              rw [Equiv.swap_comm b c]
      have hsplit : ∀ b : Fin N,
          ∑ c ∈ S b, ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 =
          (∑ c ∈ (S b).filter (fun c ↦ b < c),
            ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2) +
          (∑ c ∈ (S b).filter (fun c ↦ c < b),
            ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2) := by
        intro b
        rw [← sum_union]
        · congr 1
          ext c
          simp only [mem_union, mem_filter]
          constructor
          · intro hc
            have hcb : c ≠ b := (mem_filter.mp hc).2.2
            rcases lt_or_gt_of_ne hcb with hlt | hgt
            · exact Or.inr ⟨hc, hlt⟩
            · exact Or.inl ⟨hc, hgt⟩
          · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
        · rw [Finset.disjoint_left]
          intro c h1 h2
          exact lt_asymm (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have hlap := sum_swap_diff_norm_sq_le_on_filtSubspace (by omega : 1 ≤ N) (hmem u)
      have hKm1 : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
      have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
        have : (4 : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      calc ∑ b : Fin N with b ≠ 0, ∑ c ∈ S b, ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2
          = (∑ b : Fin N with b ≠ 0, ∑ c ∈ (S b).filter (fun c ↦ b < c),
              ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2) +
            (∑ b : Fin N with b ≠ 0, ∑ c ∈ (S b).filter (fun c ↦ c < b),
              ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2) := by
              rw [← sum_add_distrib]; exact sum_congr rfl fun b _ ↦ hsplit b
        _ ≤ 2 * ∑ p : Fin N × Fin N with p.1 < p.2,
              ‖h u - rightPerm (Equiv.swap p.1 p.2) (h u)‖ ^ 2 := by linarith
        _ ≤ 2 * (4 * ((K - 1 : ℕ) : ℝ) * ((N : ℝ) - 1) * ‖h u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hlap (by norm_num)
        _ ≤ 8 * (K : ℝ) * ((N : ℝ) - 1) * ‖h u‖ ^ 2 := by
            nlinarith [mul_nonneg hN1 (sq_nonneg ‖h u‖)]
    have hcomm :
        ∑ b : Fin N with b ≠ 0, ∑ c ∈ S b, ∑ u : Fin N,
          ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 =
        ∑ u : Fin N, ∑ b : Fin N with b ≠ 0, ∑ c ∈ S b,
          ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 := by
      conv_lhs => enter [2, b]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [hcomm]
    have hfrac : 8 * ((N : ℝ) - 1) / ((N : ℝ) - 2) ≤ 12 := by
      rw [div_le_iff₀ hN2pos]
      have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have hN1 : (0 : ℝ) ≤ (N : ℝ) - 1 := by
      have : (4 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    calc ((N : ℝ) - 2)⁻¹ * ∑ u : Fin N, ∑ b : Fin N with b ≠ 0, ∑ c ∈ S b,
            ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2
        ≤ ((N : ℝ) - 2)⁻¹ * ∑ u : Fin N, 8 * (K : ℝ) * ((N : ℝ) - 1) * ‖h u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun u _ ↦ hper_u u) (inv_pos.mpr hN2pos).le
      _ = (8 * ((N : ℝ) - 1) / ((N : ℝ) - 2)) * (K : ℝ) * ∑ u : Fin N, ‖h u‖ ^ 2 := by
          rw [← mul_sum]; ring
      _ ≤ 12 * (K : ℝ) * B := by
          have h1 : (8 * ((N : ℝ) - 1) / ((N : ℝ) - 2)) * (K : ℝ) ≤ 12 * (K : ℝ) :=
            mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg K)
          have h2 : 0 ≤ 12 * (K : ℝ) := by positivity
          have h3 : 0 ≤ ∑ u : Fin N, ‖h u‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
          have h4 : 0 ≤ (8 * ((N : ℝ) - 1) / ((N : ℝ) - 2)) * (K : ℝ) :=
            mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hN1) hN2pos.le) (Nat.cast_nonneg K)
          exact mul_le_mul h1 hB h3 h2
  have hsingle_T : ∀ (shift : Fin N → Equiv.Perm (Fin N)) (idx : Fin N → Fin N),
      ∑ q : CollIndex N with q.1.1.1 = 0,
        (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
          ((h ((q.2 * shift c) (idx q.1.1.2))).ofLp (q.2 * shift c) -
           (h ((q.2 * shift c) (idx q.1.1.2))).ofLp
             ((q.2 * shift c) * Equiv.swap q.1.1.2 c))) ^ 2 ≤ 12 * (K : ℝ) * B := by
    intro shift idx
    have hcs_q : ∀ q : CollIndex N, q.1.1.1 = 0 →
        (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
          ((h ((q.2 * shift c) (idx q.1.1.2))).ofLp (q.2 * shift c) -
           (h ((q.2 * shift c) (idx q.1.1.2))).ofLp
             ((q.2 * shift c) * Equiv.swap q.1.1.2 c))) ^ 2 ≤
        ((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
          ((h ((q.2 * shift c) (idx q.1.1.2))).ofLp (q.2 * shift c) -
           (h ((q.2 * shift c) (idx q.1.1.2))).ofLp
             ((q.2 * shift c) * Equiv.swap q.1.1.2 c)) ^ 2 := by
      intro q ha0
      have hb0 : q.1.1.2 ≠ 0 := by rw [← ha0]; exact q.1.2.ne'
      have hcs := sq_sum_le_card_mul_sum_sq (S q.1.1.2) fun c ↦
        (h ((q.2 * shift c) (idx q.1.1.2))).ofLp (q.2 * shift c) -
        (h ((q.2 * shift c) (idx q.1.1.2))).ofLp ((q.2 * shift c) * Equiv.swap q.1.1.2 c)
      rw [hScard q.1.1.2 hb0, Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat] at hcs
      rw [mul_pow]
      calc (((N : ℝ) - 2)⁻¹) ^ 2 * (∑ c ∈ S q.1.1.2, _) ^ 2
          ≤ (((N : ℝ) - 2)⁻¹) ^ 2 * (((N : ℝ) - 2) * ∑ c ∈ S q.1.1.2, _) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2, _ := by
            field_simp [hN2pos.ne']
    have hreidx_b :
        ∑ q : CollIndex N with q.1.1.1 = 0,
          ∑ c ∈ S q.1.1.2,
            ((h ((q.2 * shift c) (idx q.1.1.2))).ofLp (q.2 * shift c) -
             (h ((q.2 * shift c) (idx q.1.1.2))).ofLp
               ((q.2 * shift c) * Equiv.swap q.1.1.2 c)) ^ 2 =
        ∑ b : Fin N with b ≠ 0, ∑ c ∈ S b, ∑ z : Equiv.Perm (Fin N),
          ((h (z (idx b))).ofLp z - (h (z (idx b))).ofLp (z * Equiv.swap b c)) ^ 2 := by
      rw [sum_filter, Fintype.sum_prod_type]
      have hsub :
          ∑ p : OrderedPair N, ∑ y : Equiv.Perm (Fin N),
            (if p.1.1 = 0 then ∑ c ∈ S p.1.2,
              ((h ((y * shift c) (idx p.1.2))).ofLp (y * shift c) -
               (h ((y * shift c) (idx p.1.2))).ofLp
                 ((y * shift c) * Equiv.swap p.1.2 c)) ^ 2 else 0) =
          ∑ b : Fin N with b ≠ 0, ∑ y : Equiv.Perm (Fin N), ∑ c ∈ S b,
            ((h ((y * shift c) (idx b))).ofLp (y * shift c) -
             (h ((y * shift c) (idx b))).ofLp ((y * shift c) * Equiv.swap b c)) ^ 2 := by
        have hfilt_p :
            ∑ p : OrderedPair N, (if p.1.1 = 0 then
              ∑ y : Equiv.Perm (Fin N), ∑ c ∈ S p.1.2,
                ((h ((y * shift c) (idx p.1.2))).ofLp (y * shift c) -
                 (h ((y * shift c) (idx p.1.2))).ofLp
                   ((y * shift c) * Equiv.swap p.1.2 c)) ^ 2 else 0) =
            ∑ p : OrderedPair N with p.1.1 = 0,
              ∑ y : Equiv.Perm (Fin N), ∑ c ∈ S p.1.2,
                ((h ((y * shift c) (idx p.1.2))).ofLp (y * shift c) -
                 (h ((y * shift c) (idx p.1.2))).ofLp
                   ((y * shift c) * Equiv.swap p.1.2 c)) ^ 2 := (sum_filter _ _).symm
        calc ∑ p : OrderedPair N, ∑ y : Equiv.Perm (Fin N),
              (if p.1.1 = 0 then ∑ c ∈ S p.1.2, _ else 0)
            = ∑ p : OrderedPair N, (if p.1.1 = 0 then
                ∑ y : Equiv.Perm (Fin N), ∑ c ∈ S p.1.2, _ else 0) :=
              sum_congr rfl fun p _ ↦ by by_cases hp : p.1.1 = 0 <;> simp [hp]
          _ = ∑ p : OrderedPair N with p.1.1 = 0,
                ∑ y : Equiv.Perm (Fin N), ∑ c ∈ S p.1.2, _ := hfilt_p
          _ = ∑ b : Fin N with b ≠ 0,
                ∑ y : Equiv.Perm (Fin N), ∑ c ∈ S b, _ := by
              refine Finset.sum_bij (fun p _ ↦ p.1.2) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro p hp
                rw [mem_filter] at hp ⊢
                exact ⟨mem_univ _, by rw [← hp.2]; exact p.2.ne'⟩
              · intro p₁ hp₁ p₂ hp₂ heq
                exact Subtype.ext (Prod.ext ((mem_filter.mp hp₁).2.trans
                  (mem_filter.mp hp₂).2.symm) heq)
              · intro b hb
                have hb0 : (0 : Fin N) < b := Fin.pos_iff_ne_zero.mpr (mem_filter.mp hb).2
                exact ⟨⟨(0, b), hb0⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
      rw [hsub]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun c _ ↦ Fintype.sum_equiv (Equiv.mulRight (shift c)) _ _ fun _ ↦ rfl
    calc ∑ q : CollIndex N with q.1.1.1 = 0,
          (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2, _) ^ 2
        ≤ ∑ q : CollIndex N with q.1.1.1 = 0,
            ((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2, _ :=
          sum_le_sum fun q hq ↦ hcs_q q (mem_filter.mp hq).2
      _ = ((N : ℝ) - 2)⁻¹ *
            ∑ q : CollIndex N with q.1.1.1 = 0, ∑ c ∈ S q.1.1.2, _ := (mul_sum _ _ _).symm
      _ = ((N : ℝ) - 2)⁻¹ *
            ∑ b : Fin N with b ≠ 0, ∑ c ∈ S b, ∑ z : Equiv.Perm (Fin N),
              ((h (z (idx b))).ofLp z - (h (z (idx b))).ofLp (z * Equiv.swap b c)) ^ 2 := by
            rw [hreidx_b]
      _ ≤ ((N : ℝ) - 2)⁻¹ *
            ∑ b : Fin N with b ≠ 0, ∑ c ∈ S b, ∑ u : Fin N,
              ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ sum_le_sum fun c _ ↦ ?_)
            (inv_pos.mpr hN2pos).le
          calc ∑ z : Equiv.Perm (Fin N),
                ((h (z (idx b))).ofLp z - (h (z (idx b))).ofLp (z * Equiv.swap b c)) ^ 2
              ≤ ∑ z : Equiv.Perm (Fin N), ∑ u : Fin N,
                ((h u).ofLp z - (h u).ofLp (z * Equiv.swap b c)) ^ 2 :=
                sum_le_sum fun z _ ↦
                  single_le_sum
                    (f := fun u : Fin N ↦
                      ((h u).ofLp z - (h u).ofLp (z * Equiv.swap b c)) ^ 2)
                    (fun u _ ↦ sq_nonneg _) (mem_univ (z (idx b)))
            _ = ∑ u : Fin N, ‖h u - rightPerm (Equiv.swap b c) (h u)‖ ^ 2 := by
                rw [Finset.sum_comm]
                refine sum_congr rfl fun u _ ↦ ?_
                rw [EuclideanSpace.norm_sq_eq]
                refine sum_congr rfl fun z _ ↦ ?_
                rw [WithLp.ofLp_sub, Pi.sub_apply, rightPerm_apply, Real.norm_eq_abs, sq_abs]
      _ ≤ 12 * (K : ℝ) * B := hlap_bound
  have h4sq : ∀ t₁ t₂ t₃ t₄ : ℝ,
      (t₁ + t₂ - t₃ - t₄) ^ 2 ≤ 4 * (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2) := by
    intro t₁ t₂ t₃ t₄
    nlinarith [sq_nonneg (t₁ - t₂), sq_nonneg (t₁ + t₃), sq_nonneg (t₁ + t₄),
      sq_nonneg (t₂ + t₃), sq_nonneg (t₂ + t₄), sq_nonneg (t₃ - t₄)]
  have hpt : ∀ q ∈ univ.filter fun q : CollIndex N ↦ q.1.1.1 = 0,
      (∑ z : Equiv.Perm (Fin N),
        magicMat N q z * ((h (z 0)).ofLp z - (h (collInput q 0)).ofLp z)) ^ 2 ≤
      4 * ((((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
              ((h ((q.2 * 1) 0)).ofLp (q.2 * 1) -
               (h ((q.2 * 1) 0)).ofLp ((q.2 * 1) * Equiv.swap q.1.1.2 c))) ^ 2 +
           (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
              ((h ((q.2 * Equiv.swap 0 c) 0)).ofLp (q.2 * Equiv.swap 0 c) -
               (h ((q.2 * Equiv.swap 0 c) 0)).ofLp
                 ((q.2 * Equiv.swap 0 c) * Equiv.swap q.1.1.2 c))) ^ 2 +
           (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
              ((h ((q.2 * 1) q.1.1.2)).ofLp (q.2 * 1) -
               (h ((q.2 * 1) q.1.1.2)).ofLp ((q.2 * 1) * Equiv.swap q.1.1.2 c))) ^ 2 +
           (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
              ((h ((q.2 * Equiv.swap 0 c) q.1.1.2)).ofLp (q.2 * Equiv.swap 0 c) -
               (h ((q.2 * Equiv.swap 0 c) q.1.1.2)).ofLp
                 ((q.2 * Equiv.swap 0 c) * Equiv.swap q.1.1.2 c))) ^ 2) := by
    intro q hq
    rw [hformula q (mem_filter.mp hq).2]
    have hsplit_sum :
        ((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
          (((h (q.2 0)).ofLp q.2 - (h (q.2 0)).ofLp (q.2 * Equiv.swap q.1.1.2 c)) +
           ((h ((q.2 * Equiv.swap 0 c) 0)).ofLp (q.2 * Equiv.swap 0 c) -
            (h ((q.2 * Equiv.swap 0 c) 0)).ofLp
              ((q.2 * Equiv.swap 0 c) * Equiv.swap q.1.1.2 c)) -
           ((h (q.2 q.1.1.2)).ofLp q.2 - (h (q.2 q.1.1.2)).ofLp (q.2 * Equiv.swap q.1.1.2 c)) -
           ((h ((q.2 * Equiv.swap 0 c) q.1.1.2)).ofLp (q.2 * Equiv.swap 0 c) -
            (h ((q.2 * Equiv.swap 0 c) q.1.1.2)).ofLp
              ((q.2 * Equiv.swap 0 c) * Equiv.swap q.1.1.2 c))) =
        (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
          ((h ((q.2 * 1) 0)).ofLp (q.2 * 1) -
           (h ((q.2 * 1) 0)).ofLp ((q.2 * 1) * Equiv.swap q.1.1.2 c))) +
        (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
          ((h ((q.2 * Equiv.swap 0 c) 0)).ofLp (q.2 * Equiv.swap 0 c) -
           (h ((q.2 * Equiv.swap 0 c) 0)).ofLp
             ((q.2 * Equiv.swap 0 c) * Equiv.swap q.1.1.2 c))) -
        (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
          ((h ((q.2 * 1) q.1.1.2)).ofLp (q.2 * 1) -
           (h ((q.2 * 1) q.1.1.2)).ofLp ((q.2 * 1) * Equiv.swap q.1.1.2 c))) -
        (((N : ℝ) - 2)⁻¹ * ∑ c ∈ S q.1.1.2,
          ((h ((q.2 * Equiv.swap 0 c) q.1.1.2)).ofLp (q.2 * Equiv.swap 0 c) -
           (h ((q.2 * Equiv.swap 0 c) q.1.1.2)).ofLp
             ((q.2 * Equiv.swap 0 c) * Equiv.swap q.1.1.2 c))) := by
      simp only [mul_one, sum_sub_distrib, sum_add_distrib]
      ring
    rw [hsplit_sum]
    exact h4sq _ _ _ _
  have ht1 := hsingle_T (fun _ ↦ 1) (fun _ ↦ 0)
  have ht2 := hsingle_T (fun c ↦ Equiv.swap 0 c) (fun _ ↦ 0)
  have ht3 := hsingle_T (fun _ ↦ 1) (fun b ↦ b)
  have ht4 := hsingle_T (fun c ↦ Equiv.swap 0 c) (fun b ↦ b)
  have hsum := sum_le_sum hpt
  simp only [← mul_sum, sum_add_distrib] at hsum
  have hKB0 : 0 ≤ (K : ℝ) * B := mul_nonneg (Nat.cast_nonneg K) hB0
  linarith

/-! ### Full Coordinate-Masked Norm Bound `‖(B ∘ Δ_i) f‖ ≤ 63 N^(1/3) ‖f‖` -/

private theorem norm_bDiffOp_zero_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (f : PermSpace N) :
    let K : ℕ := ⌊(N : ℝ) ^ ((2 : ℝ) / 3)⌋₊
    ‖bDiffOp N K 0 f‖ ≤ 63 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖ := by
  intro K
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h1ltN : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hK1 : 1 ≤ K :=
    Nat.le_floor (by simpa using Real.one_le_rpow h1N (by norm_num : (0 : ℝ) ≤ 2 / 3))
  have hKltN : K < N := by
    refine (Nat.floor_lt (by positivity)).mpr ?_
    calc (N : ℝ) ^ ((2 : ℝ) / 3) < (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt h1ltN (by norm_num)
      _ = N := Real.rpow_one _
  have hKN : K ≤ N := hKltN.le
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK_le : (K : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hK_ge : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ 2 * (K : ℝ) := by
    have hlt : (N : ℝ) ^ ((2 : ℝ) / 3) < (K : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1K : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    linarith
  have hN13_sq : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
  have hN_split : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hNpos]; norm_num
  have hN_div_K : (N : ℝ) / (K : ℝ) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [div_le_iff₀ hKpos]
    conv_lhs => rw [hN_split]
    have := mul_le_mul_of_nonneg_left hK_ge (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3))
    linarith
  have hsqrtK : √(K : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by rw [hN13_sq]; exact hK_le⟩
  have h1_le_N13 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow h1N (by norm_num)
  let h : Fin N → PermSpace N := fun u ↦ filtAvg N K (coordDiag 0 u f)
  let g : PermSpace N := filtAvg N K f - ∑ u : Fin N, coordDiag 0 u (h u)
  let rem : CollSpace N := WithLp.toLp 2 fun q ↦
    ∑ z : Equiv.Perm (Fin N), magicMat N q z * ((h (z 0)).ofLp z - (h (collInput q 0)).ofLp z)
  have hdecomp : bDiffOp N K 0 f = magicOp N g + rem := by
    ext q
    rw [WithLp.ofLp_add, Pi.add_apply]
    exact bDiffOp_eq_decomp 0 f q
  have hnorm_g : ‖magicOp N g‖ ≤ 40 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖ := by
    have hg := filtAvg_coordDiff_norm_le hK1 hKN 0 f
    have hA := norm_magicOp_le hN g
    calc ‖magicOp N g‖
        ≤ 5 * (N : ℝ) * ‖g‖ := hA
      _ ≤ 5 * (N : ℝ) * ((4 / (K : ℝ)) * ‖f‖) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
      _ = 20 * ((N : ℝ) / (K : ℝ)) * ‖f‖ := by ring
      _ ≤ 20 * (2 * (N : ℝ) ^ ((1 : ℝ) / 3)) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN_div_K (by norm_num))
            (norm_nonneg _)
      _ = 40 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖ := by ring
  have hB : ∑ u : Fin N, ‖h u‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← sum_norm_sq_coordDiag 0 f]
    refine sum_le_sum fun u _ ↦ ?_
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (filtAvg_norm_le_one hK1 _)
  have hmem : ∀ u : Fin N, h u ∈ filtSubspace N (K - 1) :=
    fun u ↦ filtAvg_mem_filtSubspace hK1 hKN _
  have hrem_sq : ‖rem‖ ^ 2 ≤ (23 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖) ^ 2 := by
    have h1 := rem0_ne_zero_sum_sq_le hN h hB
    have h2 := rem0_eq_zero_sum_sq_le hN hK1 h hmem hB
    have hsplit : ‖rem‖ ^ 2 =
        (∑ q : CollIndex N with q.1.1.1 = 0, (rem.ofLp q) ^ 2) +
        (∑ q : CollIndex N with q.1.1.1 ≠ 0, (rem.ofLp q) ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, ← sum_filter_add_sum_filter_not univ
        (fun q : CollIndex N ↦ q.1.1.1 = 0)]
      congr 1 <;> exact sum_congr rfl fun q _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hrem_le : ‖rem‖ ^ 2 ≤ (9 * ‖f‖ + 14 * √(K : ℝ) * ‖f‖) ^ 2 := by
      rw [hsplit]
      have hcross : 0 ≤ 2 * (9 * ‖f‖) * (14 * √(K : ℝ) * ‖f‖) := by positivity
      have hsqK : (√(K : ℝ)) ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
      calc (∑ q : CollIndex N with q.1.1.1 = 0, (rem.ofLp q) ^ 2) +
            (∑ q : CollIndex N with q.1.1.1 ≠ 0, (rem.ofLp q) ^ 2)
          ≤ 196 * (K : ℝ) * ‖f‖ ^ 2 + 81 * ‖f‖ ^ 2 := add_le_add h2 h1
        _ = (9 * ‖f‖) ^ 2 + (14 * √(K : ℝ) * ‖f‖) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, hsqK]; ring
        _ ≤ (9 * ‖f‖ + 14 * √(K : ℝ) * ‖f‖) ^ 2 := by nlinarith
    have hlin : 9 * ‖f‖ + 14 * √(K : ℝ) * ‖f‖ ≤ 23 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖ := by
      nlinarith [mul_le_mul_of_nonneg_right h1_le_N13 (norm_nonneg f),
        mul_le_mul_of_nonneg_right hsqrtK (norm_nonneg f)]
    exact hrem_le.trans ((sq_le_sq₀ (by positivity) (by positivity)).mpr hlin)
  have hnorm_rem : ‖rem‖ ≤ 23 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖ :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hrem_sq
  rw [hdecomp]
  calc ‖magicOp N g + rem‖
      ≤ ‖magicOp N g‖ + ‖rem‖ := norm_add_le _ _
    _ ≤ 40 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖ + 23 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖ :=
        add_le_add hnorm_g hnorm_rem
    _ = 63 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖ := by ring

private theorem norm_bDiffOp_le {N : ℕ} [NeZero N] (hN : 4 ≤ N) (i : Fin N) (f : PermSpace N) :
    let K : ℕ := ⌊(N : ℝ) ^ ((2 : ℝ) / 3)⌋₊
    ‖bDiffOp N K i f‖ ≤ 63 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖f‖ := by
  intro K
  let τ : Equiv.Perm (Fin N) := Equiv.swap (0 : Fin N) i
  have hτ0 : τ 0 = i := Equiv.swap_apply_left 0 i
  have hpoint : ∀ q : CollIndex N,
      (bDiffOp N K i f).ofLp (collPerm τ q) = (bDiffOp N K 0 (rightPerm τ⁻¹ f)).ofLp q := by
    intro q
    rw [bDiffOp_apply, bDiffOp_apply]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun y ↦ ?_
    simp only [Equiv.coe_mulRight, rightPerm_apply]
    have hx : collInput (collPerm τ q) i = collInput q 0 := by
      rw [← hτ0, collInput_collPerm]
    have hy : (y * τ⁻¹) i = y 0 := by
      rw [← hτ0, Equiv.Perm.mul_apply, perm_inv_apply]
    simp only [hx, hy, bEntry_collPerm]
  have hnorm_eq : ‖bDiffOp N K i f‖ = ‖bDiffOp N K 0 (rightPerm τ⁻¹ f)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    symm
    refine Fintype.sum_equiv (collPermEquiv τ) _ _ fun q ↦ ?_
    rw [collPermEquiv_apply, hpoint q]
  rw [hnorm_eq]
  have h0 := norm_bDiffOp_zero_le hN (rightPerm τ⁻¹ f)
  rwa [(rightPerm τ⁻¹).norm_map] at h0

/-! ### Negative-Weight Spectral Adversary Bound `ADV±(ED_{N, M}) ≥ (1 / 63) N^(2/3)` -/

/-- Disjointness of unique-collision and all-distinct inputs. -/
private theorem not_hasUniqueCollision_and_isAllDistinct {N M : ℕ} (z : Fin N → Fin M) :
    ¬(HasUniqueCollision z ∧ IsAllDistinct z) := by
  rintro ⟨⟨i, j, hij, heq, _⟩, hinj⟩
  exact hij.ne (hinj heq)

/-- Adversary bound for `M = N` and `N ≥ 2`: `(1 / 63) N^(2/3) ≤ ADV±(ED_{N, N})`. -/
private theorem adv_promisedED_self_ge {N : ℕ} (hN2 : 2 ≤ N) :
    (1 / 63 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤
      valueGeneralAdversary HasAtMostOneCollision (promisedEDDecision (N := N) (M := N)) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have hX : ∀ x : Fin N → Fin N, HasUniqueCollision x →
      HasAtMostOneCollision x ∧ promisedEDDecision x = true := fun x hx ↦
    ⟨Or.inr hx, (promisedEDDecision_eq_true_iff (Or.inr hx)).mpr hx⟩
  have hY : ∀ y : Fin N → Fin N, IsAllDistinct y →
      HasAtMostOneCollision y ∧ promisedEDDecision y = false := fun y hy ↦
    ⟨Or.inl hy, promisedEDDecision_eq_false_iff.mpr hy⟩
  by_cases hN4 : 4 ≤ N
  · let K : ℕ := ⌊(N : ℝ) ^ ((2 : ℝ) / 3)⌋₊
    have h1N : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have h1ltN : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
    have hK1 : 1 ≤ K :=
      Nat.le_floor (by simpa using Real.one_le_rpow h1N (by norm_num : (0 : ℝ) ≤ 2 / 3))
    have hKN : K ≤ N := ((Nat.floor_lt (by positivity)).mpr <| by
      calc (N : ℝ) ^ ((2 : ℝ) / 3) < (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt h1ltN (by norm_num)
        _ = N := Real.rpow_one _).le
    let bFn : (Fin N → Fin N) → (Fin N → Fin N) → ℝ := fun x y ↦
      if hx : HasUniqueCollision x then
        if hy : IsAllDistinct y then
          bEntry N K ((collEquiv N).symm ⟨x, hx⟩) ((permEquiv N).symm ⟨y, hy⟩)
        else 0
      else 0
    have hbFn_apply : ∀ (q : CollIndex N) (y : Equiv.Perm (Fin N)),
        bFn (collInput q) y = bEntry N K q y := by
      intro q y
      have hx : HasUniqueCollision (collInput q) := collInput_hasUniqueCollision q
      have hy : IsAllDistinct (y : Fin N → Fin N) := y.injective
      have hq : (collEquiv N).symm ⟨collInput q, hx⟩ = q := by
        have h1 : (⟨collInput q, hx⟩ : { x // HasUniqueCollision x }) = collEquiv N q :=
          Subtype.ext (collEquiv_apply q).symm
        rw [h1, (collEquiv N).symm_apply_apply]
      have hy' : (permEquiv N).symm ⟨y, hy⟩ = y := by
        have h1 : (⟨y, hy⟩ : { y // IsAllDistinct y }) = permEquiv N y :=
          Subtype.ext (permEquiv_apply y).symm
        rw [h1, (permEquiv N).symm_apply_apply]
      simp only [bFn, hx, hy, ↓reduceDIte, hq, hy']
    let Γ := bipartiteAdversaryMatrix HasUniqueCollision IsAllDistinct bFn
    have hsym : Γ.IsSymm :=
      bipartiteAdversaryMatrix_isSymm _ _ not_hasUniqueCollision_and_isAllDistinct bFn
    have hadv : IsValueAdversaryMatrix HasAtMostOneCollision promisedEDDecision Γ :=
      bipartiteAdversaryMatrix_isAdversary _ _ hX hY bFn
    have hsumX : ∀ g : (Fin N → Fin N) → ℝ,
        ∑ x with HasUniqueCollision x, g x = ∑ q : CollIndex N, g (collInput q) := fun g ↦ by
      symm
      refine Finset.sum_bij (fun q _ ↦ collInput q)
        (fun q _ ↦ mem_filter.mpr ⟨mem_univ _, collInput_hasUniqueCollision q⟩)
        (fun _ _ _ _ h ↦ collInput_injective N h) ?_ (fun _ _ ↦ rfl)
      intro x hx
      refine ⟨(collEquiv N).symm ⟨x, (mem_filter.mp hx).2⟩, mem_univ _, ?_⟩
      rw [← collEquiv_apply, (collEquiv N).apply_symm_apply]
    have hsumY : ∀ g : (Fin N → Fin N) → ℝ,
        ∑ y with IsAllDistinct y, g y = ∑ y : Equiv.Perm (Fin N), g y := fun g ↦ by
      symm
      refine Finset.sum_bij (fun (y : Equiv.Perm (Fin N)) _ ↦ (y : Fin N → Fin N))
        (fun y _ ↦ mem_filter.mpr ⟨mem_univ _, y.injective⟩)
        (fun _ _ _ _ h ↦ DFunLike.ext' h) ?_ (fun _ _ ↦ rfl)
      intro y hy
      refine ⟨(permEquiv N).symm ⟨y, (mem_filter.mp hy).2⟩, mem_univ _, ?_⟩
      rw [← permEquiv_apply, (permEquiv N).apply_symm_apply]
    have hnorm_lb : (N : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := by
      have hB1 : ∀ q : CollIndex N, (bOp N K (constOnePerm N)).ofLp q = 2 := fun q ↦ by
        rw [bOp_apply_magicOp, filtAvg_constOnePerm hK1 hKN, magicOp_constOnePerm]
      have hcard_real : (Fintype.card (OrderedPair N) : ℝ) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
        have hnat := two_mul_card_orderedPair N
        have hcast : ((2 * Fintype.card (OrderedPair N) : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast [Nat.cast_sub (by omega : 1 ≤ N)] at hcast
        linarith
      have hnorm_v0_pos : 0 < ‖constOnePerm N‖ := by
        have hsq : ‖constOnePerm N‖ ^ 2 = (Nat.factorial N : ℝ) := norm_sq_constOnePerm N
        have hpos : (0 : ℝ) < (Nat.factorial N : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
        nlinarith [norm_nonneg (constOnePerm N)]
      have hnorm_u0_sq : ‖bOp N K (constOnePerm N)‖ ^ 2 =
          2 * (N : ℝ) * ((N : ℝ) - 1) * ‖constOnePerm N‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, norm_sq_constOnePerm]
        simp only [hB1, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          sum_const, card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]
        nlinarith [hcard_real]
      have hnorm_u0_ge : (N : ℝ) * ‖constOnePerm N‖ ≤ ‖bOp N K (constOnePerm N)‖ := by
        have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
        have hsq : ((N : ℝ) * ‖constOnePerm N‖) ^ 2 ≤ ‖bOp N K (constOnePerm N)‖ ^ 2 := by
          rw [hnorm_u0_sq, mul_pow]
          nlinarith [sq_nonneg ‖constOnePerm N‖]
        exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
      have hnorm_u0_pos : 0 < ‖bOp N K (constOnePerm N)‖ :=
        lt_of_lt_of_le (by positivity) hnorm_u0_ge
      let u : EuclideanSpace ℝ (Fin N → Fin N) := WithLp.toLp 2 fun x ↦
        if hx : HasUniqueCollision x then
          ‖bOp N K (constOnePerm N)‖⁻¹ *
            (bOp N K (constOnePerm N)).ofLp ((collEquiv N).symm ⟨x, hx⟩)
        else 0
      let v : EuclideanSpace ℝ (Fin N → Fin N) := WithLp.toLp 2 fun y ↦
        if IsAllDistinct y then ‖constOnePerm N‖⁻¹ else 0
      have hu_norm : ‖u‖ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).2 <| by
        have hfilt : ∑ x : Fin N → Fin N, u.ofLp x ^ 2 =
            ∑ x with HasUniqueCollision x, u.ofLp x ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl fun x _ ↦ by
            by_cases hx : HasUniqueCollision x <;> simp [u, hx]
        rw [hfilt, hsumX]
        have heval : ∀ q : CollIndex N, u.ofLp (collInput q) ^ 2 =
            (‖bOp N K (constOnePerm N)‖ ^ 2)⁻¹ * ((bOp N K (constOnePerm N)).ofLp q) ^ 2 := by
          intro q
          have hx := collInput_hasUniqueCollision q
          have hq : (collEquiv N).symm ⟨collInput q, hx⟩ = q := by
            have h1 : (⟨collInput q, hx⟩ : { x // HasUniqueCollision x }) = collEquiv N q :=
              Subtype.ext (collEquiv_apply q).symm
            rw [h1, (collEquiv N).symm_apply_apply]
          simp only [u, hx, ↓reduceDIte, hq, mul_pow, inv_pow]
        simp_rw [heval, ← mul_sum]
        have hsum_sq : ∑ q : CollIndex N, ((bOp N K (constOnePerm N)).ofLp q) ^ 2 =
            ‖bOp N K (constOnePerm N)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact sum_congr rfl fun q _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        rw [hsum_sq, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_u0_pos.ne')]
      have hv_norm : ‖v‖ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).2 <| by
        have hfilt : ∑ y : Fin N → Fin N, v.ofLp y ^ 2 =
            ∑ y with IsAllDistinct y, v.ofLp y ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl fun y _ ↦ by
            by_cases hy : IsAllDistinct y <;> simp [v, hy]
        rw [hfilt, hsumY]
        have heval : ∀ y : Equiv.Perm (Fin N), v.ofLp y ^ 2 = (‖constOnePerm N‖ ^ 2)⁻¹ := by
          intro y
          have hy : IsAllDistinct (y : Fin N → Fin N) := y.injective
          simp only [v, hy, ↓reduceIte, inv_pow]
        simp_rw [heval, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
          ← norm_sq_constOnePerm]
        rw [mul_inv_cancel₀ (pow_ne_zero 2 hnorm_v0_pos.ne')]
      have hinner : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v) =
          ‖bOp N K (constOnePerm N)‖ / ‖constOnePerm N‖ := by
        rw [Matrix.inner_toEuclideanCLM]
        simp only [dotProduct, Matrix.mulVec, mul_sum]
        have hterm : ∀ x y : Fin N → Fin N,
            u.ofLp x * (Γ x y * v.ofLp y) =
              if HasUniqueCollision x ∧ IsAllDistinct y then
                bFn x y * u.ofLp x * v.ofLp y
              else 0 := by
          intro x y
          by_cases hx : HasUniqueCollision x <;> by_cases hy : IsAllDistinct y
          · simp only [Γ, bipartiteAdversaryMatrix_apply, hx, hy, and_self, ↓reduceIte]
            ring
          · simp [v, hy]
          · simp [u, hx]
          · simp [u, hx]
        simp_rw [hterm]
        have hred : ∑ x : Fin N → Fin N, ∑ y : Fin N → Fin N,
              (if HasUniqueCollision x ∧ IsAllDistinct y then
                bFn x y * u.ofLp x * v.ofLp y else 0) =
            ∑ x with HasUniqueCollision x, ∑ y with IsAllDistinct y,
              bFn x y * u.ofLp x * v.ofLp y := by
          simp only [sum_filter]
          refine sum_congr rfl fun x _ ↦ ?_
          by_cases hx : HasUniqueCollision x <;> simp [hx]
        rw [hred, hsumX]
        have hinner_q : ∀ q : CollIndex N,
            (∑ y with IsAllDistinct y, bFn (collInput q) y * u.ofLp (collInput q) * v.ofLp y) =
            (‖bOp N K (constOnePerm N)‖⁻¹ * ‖constOnePerm N‖⁻¹) *
              ((bOp N K (constOnePerm N)).ofLp q) ^ 2 := by
          intro q
          rw [hsumY]
          have hx := collInput_hasUniqueCollision q
          have hq : (collEquiv N).symm ⟨collInput q, hx⟩ = q := by
            have h1 : (⟨collInput q, hx⟩ : { x // HasUniqueCollision x }) = collEquiv N q :=
              Subtype.ext (collEquiv_apply q).symm
            rw [h1, (collEquiv N).symm_apply_apply]
          have huq : u.ofLp (collInput q) =
              ‖bOp N K (constOnePerm N)‖⁻¹ * (bOp N K (constOnePerm N)).ofLp q := by
            simp only [u, hx, ↓reduceDIte, hq]
          have hb_sum : ∑ y : Equiv.Perm (Fin N), bEntry N K q y =
              (bOp N K (constOnePerm N)).ofLp q := by
            rw [bOp_apply_eq_sum]
            exact sum_congr rfl fun y _ ↦ by rw [constOnePerm_apply, mul_one]
          calc ∑ y : Equiv.Perm (Fin N), bFn (collInput q) y * u.ofLp (collInput q) * v.ofLp y
              = ∑ y : Equiv.Perm (Fin N),
                  bEntry N K q y * (u.ofLp (collInput q) * ‖constOnePerm N‖⁻¹) := by
                refine sum_congr rfl fun y _ ↦ ?_
                rw [hbFn_apply q y]
                have hy : IsAllDistinct (y : Fin N → Fin N) := y.injective
                simp only [v, hy, ↓reduceIte, mul_assoc]
            _ = (∑ y : Equiv.Perm (Fin N), bEntry N K q y) *
                  (u.ofLp (collInput q) * ‖constOnePerm N‖⁻¹) := (sum_mul _ _ _).symm
            _ = (‖bOp N K (constOnePerm N)‖⁻¹ * ‖constOnePerm N‖⁻¹) *
                  ((bOp N K (constOnePerm N)).ofLp q) ^ 2 := by
                rw [hb_sum, huq]; ring
        simp_rw [hinner_q, ← mul_sum]
        have hsum_sq : ∑ q : CollIndex N, ((bOp N K (constOnePerm N)).ofLp q) ^ 2 =
            ‖bOp N K (constOnePerm N)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact sum_congr rfl fun q _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        rw [hsum_sq]
        field_simp [hnorm_u0_pos.ne', hnorm_v0_pos.ne']
      have hge :=
        (le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm Γ hu_norm hv_norm)
      rw [hinner] at hge
      exact ((le_div_iff₀ hnorm_v0_pos).mpr hnorm_u0_ge).trans hge
    have hmax_ub : valueMaxDiffNorm Γ ≤ 63 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
      refine (valueMaxDiffNorm_le_iff (by positivity)).mpr fun i ↦ ?_
      have hhad : Γ.hadamard (valueDiffMatrix i) =
          bipartiteAdversaryMatrix HasUniqueCollision IsAllDistinct
            (fun x y ↦ if x i ≠ y i then bFn x y else 0) := by
        ext x y
        simp only [Matrix.hadamard_apply, valueDiffMatrix_apply, Γ, bipartiteAdversaryMatrix_apply]
        by_cases h1 : HasUniqueCollision x ∧ IsAllDistinct y
        · by_cases hne : x i ≠ y i <;> simp [h1, hne]
        · by_cases h2 : IsAllDistinct x ∧ HasUniqueCollision y
          · by_cases hne : x i ≠ y i
            · simp [h1, h2, hne, Ne.symm hne]
            · simp [h1, h2, hne, eq_comm]
          · simp [h1, h2]
      rw [hhad]
      refine opNorm_bipartite_le HasUniqueCollision IsAllDistinct
        not_hasUniqueCollision_and_isAllDistinct _ (by positivity) fun u v ↦ ?_
      let uC : CollSpace N := WithLp.toLp 2 fun q ↦ u (collInput q)
      let vP : PermSpace N := WithLp.toLp 2 fun y ↦ v y
      have huC_norm : ‖uC‖ = √(∑ x with HasUniqueCollision x, u x ^ 2) := by
        rw [hsumX, ← Real.sqrt_sq (norm_nonneg uC), EuclideanSpace.norm_sq_eq]
        congr 1
        exact sum_congr rfl fun q _ ↦ by simp [uC, Real.norm_eq_abs, sq_abs]
      have hvP_norm : ‖vP‖ = √(∑ y with IsAllDistinct y, v y ^ 2) := by
        rw [hsumY, ← Real.sqrt_sq (norm_nonneg vP), EuclideanSpace.norm_sq_eq]
        congr 1
        exact sum_congr rfl fun y _ ↦ by simp [vP, Real.norm_eq_abs, sq_abs]
      have hbilin :
          (∑ x with HasUniqueCollision x, ∑ y with IsAllDistinct y,
            (if x i ≠ y i then bFn x y else 0) * u x * v y) = ⟪uC, bDiffOp N K i vP⟫ := by
        rw [hsumX, PiLp.inner_apply]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [hsumY, RCLike.inner_apply, conj_trivial, bDiffOp_apply, sum_mul]
        refine sum_congr rfl fun y _ ↦ ?_
        rw [hbFn_apply q y]
        dsimp only [uC, vP]
        by_cases heq : collInput q i = y i
        · simp [heq]
        · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]; ring
      rw [hbilin, ← huC_norm, ← hvP_norm]
      calc |⟪uC, bDiffOp N K i vP⟫|
          ≤ ‖uC‖ * ‖bDiffOp N K i vP‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖uC‖ * (63 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖vP‖) :=
            mul_le_mul_of_nonneg_left (norm_bDiffOp_le hN4 i vP) (norm_nonneg _)
        _ = 63 * (N : ℝ) ^ ((1 : ℝ) / 3) * ‖uC‖ * ‖vP‖ := by ring
    have hmax_pos : 0 < valueMaxDiffNorm Γ := by
      rcases (valueMaxDiffNorm_nonneg Γ).eq_or_lt with h0 | hpos
      · exfalso
        have hΓ0 : Γ = 0 := eq_zero_of_valueMaxDiffNorm_eq_zero hadv h0.symm
        rw [hΓ0, map_zero, norm_zero] at hnorm_lb
        have : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
        linarith
      · exact hpos
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN13_pos : (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hNpos _
    have hN_split : (N : ℝ) = (N : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hNpos]; norm_num
    calc (1 / 63 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)
        = (N : ℝ) / (63 * (N : ℝ) ^ ((1 : ℝ) / 3)) := by
          conv_rhs => enter [1]; rw [hN_split]
          field_simp [hN13_pos.ne']
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / valueMaxDiffNorm Γ := by
          rw [div_le_div_iff₀ (by positivity) hmax_pos]
          exact mul_le_mul hnorm_lb hmax_ub (valueMaxDiffNorm_nonneg Γ) (norm_nonneg _)
      _ ≤ valueGeneralAdversary HasAtMostOneCollision promisedEDDecision :=
          le_valueGeneralAdversary hsym hadv
  · -- Small cases `N = 2` and `N = 3`: trivial 1-entry adversary matrix gives `ADV± ≥ 1`.
    have hN3 : N ≤ 3 := by omega
    let x₀ : Fin N → Fin N := fun k ↦ if k.val = 0 then ⟨1, by omega⟩ else k
    let y₀ : Fin N → Fin N := id
    have hx₀ : HasUniqueCollision x₀ := by
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.lt_def], by simp [x₀], ?_⟩
      intro a b hab heq
      dsimp only [x₀] at heq
      by_cases ha : a.val = 0
      · have hb : b.val ≠ 0 := by omega
        simp only [ha, ↓reduceIte, hb] at heq
        exact ⟨Fin.ext ha, Fin.ext (congrArg Fin.val heq).symm⟩
      · have hb : b.val ≠ 0 := by omega
        simp only [ha, hb, ↓reduceIte] at heq
        exact (hab.ne heq).elim
    have hy₀ : IsAllDistinct y₀ := Function.injective_id
    let bTriv : (Fin N → Fin N) → (Fin N → Fin N) → ℝ := fun x y ↦
      if x = x₀ ∧ y = y₀ then 1 else 0
    let Γ := bipartiteAdversaryMatrix HasUniqueCollision IsAllDistinct bTriv
    have hsym : Γ.IsSymm :=
      bipartiteAdversaryMatrix_isSymm _ _ not_hasUniqueCollision_and_isAllDistinct bTriv
    have hadv : IsValueAdversaryMatrix HasAtMostOneCollision promisedEDDecision Γ :=
      bipartiteAdversaryMatrix_isAdversary _ _ hX hY bTriv
    have hnorm_lb : (1 : ℝ) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ := by
      let u : EuclideanSpace ℝ (Fin N → Fin N) := WithLp.toLp 2 fun x ↦ if x = x₀ then 1 else 0
      let v : EuclideanSpace ℝ (Fin N → Fin N) := WithLp.toLp 2 fun y ↦ if y = y₀ then 1 else 0
      have hu : ‖u‖ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).2 <| by
        rw [Finset.sum_eq_single x₀]
        · simp [u]
        · intro x _ hx; simp [u, hx]
        · intro h; exact (h (mem_univ _)).elim
      have hv : ‖v‖ ≤ 1 := (EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).2 <| by
        rw [Finset.sum_eq_single y₀]
        · simp [v]
        · intro y _ hy; simp [v, hy]
        · intro h; exact (h (mem_univ _)).elim
      have hinner : inner ℝ u (Matrix.toEuclideanCLM (𝕜 := ℝ) Γ v) = 1 := by
        rw [Matrix.inner_toEuclideanCLM]
        simp only [dotProduct, Matrix.mulVec]
        rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single y₀]
          · simp [u, v, Γ, bipartiteAdversaryMatrix_apply, bTriv, hx₀, hy₀]
          · intro y _ hy; simp [v, hy]
          · intro h; exact (h (mem_univ _)).elim
        · intro x _ hx; simp [u, hx]
        · intro h; exact (h (mem_univ _)).elim
      have hge := (le_abs_self _).trans (Matrix.abs_inner_toEuclideanCLM_le_opNorm Γ hu hv)
      rwa [hinner] at hge
    have hmax_ub : valueMaxDiffNorm Γ ≤ 1 := by
      refine (valueMaxDiffNorm_le_iff zero_le_one).mpr fun i ↦ ?_
      have hhad : Γ.hadamard (valueDiffMatrix i) =
          bipartiteAdversaryMatrix HasUniqueCollision IsAllDistinct
            (fun x y ↦ if x i ≠ y i then bTriv x y else 0) := by
        ext x y
        simp only [Matrix.hadamard_apply, valueDiffMatrix_apply, Γ, bipartiteAdversaryMatrix_apply]
        by_cases h1 : HasUniqueCollision x ∧ IsAllDistinct y
        · by_cases hne : x i ≠ y i <;> simp [h1, hne]
        · by_cases h2 : IsAllDistinct x ∧ HasUniqueCollision y
          · by_cases hne : x i ≠ y i
            · simp [h1, h2, hne, Ne.symm hne]
            · simp [h1, h2, hne, eq_comm]
          · simp [h1, h2]
      rw [hhad]
      refine opNorm_bipartite_le HasUniqueCollision IsAllDistinct
        not_hasUniqueCollision_and_isAllDistinct _ zero_le_one fun u v ↦ ?_
      have hsum : ∑ x with HasUniqueCollision x, ∑ y with IsAllDistinct y,
            (if x i ≠ y i then bTriv x y else 0) * u x * v y =
          if x₀ i ≠ y₀ i then u x₀ * v y₀ else 0 := by
        rw [Finset.sum_eq_single x₀]
        · rw [Finset.sum_eq_single y₀]
          · by_cases hne : x₀ i ≠ y₀ i <;> simp [bTriv, hne]
          · intro y _ hy; simp [bTriv, hy]
          · intro hnot; exact (hnot (mem_filter.mpr ⟨mem_univ _, hy₀⟩)).elim
        · intro x _ hx; refine sum_eq_zero fun y _ ↦ by simp [bTriv, hx]
        · intro hnot; exact (hnot (mem_filter.mpr ⟨mem_univ _, hx₀⟩)).elim
      rw [hsum, one_mul]
      have hu0 : |u x₀| ≤ √(∑ x with HasUniqueCollision x, u x ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (single_le_sum (f := fun x ↦ u x ^ 2) (fun _ _ ↦ sq_nonneg _)
            (mem_filter.mpr ⟨mem_univ _, hx₀⟩))
      have hv0 : |v y₀| ≤ √(∑ y with IsAllDistinct y, v y ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (single_le_sum (f := fun y ↦ v y ^ 2) (fun _ _ ↦ sq_nonneg _)
            (mem_filter.mpr ⟨mem_univ _, hy₀⟩))
      by_cases heq : x₀ i = y₀ i
      · simp only [ne_eq, heq, not_true_eq_false, ↓reduceIte, abs_zero]
        positivity
      · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte, abs_mul]
        exact mul_le_mul hu0 hv0 (abs_nonneg _) (Real.sqrt_nonneg _)
    have hmax_pos : 0 < valueMaxDiffNorm Γ := by
      rcases (valueMaxDiffNorm_nonneg Γ).eq_or_lt with h0 | hpos
      · exfalso
        have hΓ0 : Γ = 0 := eq_zero_of_valueMaxDiffNorm_eq_zero hadv h0.symm
        rw [hΓ0, map_zero, norm_zero] at hnorm_lb
        linarith
      · exact hpos
    have hN23_le : (N : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      have hN3' : (N : ℝ) ≤ 3 := by exact_mod_cast hN3
      calc (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
        _ ≤ 3 := hN3'
    calc (1 / 63 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3)
        ≤ (1 : ℝ) := by linarith
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Γ‖ / valueMaxDiffNorm Γ := by
          rw [le_div_iff₀ hmax_pos, one_mul]; exact hmax_ub.trans hnorm_lb
      _ ≤ valueGeneralAdversary HasAtMostOneCollision promisedEDDecision :=
          le_valueGeneralAdversary hsym hadv

/-- **Negative-weight spectral adversary lower bound for Promised Element Distinctness**
(Section 3.4 of `arXiv:2211.05443`, generalizing Rosmanis 2014 from `M = N` to all `M ≥ N`):
for every `2 ≤ N ≤ M`, `(1 / 63) N^(2/3) ≤ ADV±(ED_{N, M})`. -/
theorem adv_promisedED_ge {N M : ℕ} (hN2 : 2 ≤ N) (hNM : N ≤ M) :
    (1 / 63 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤
      valueGeneralAdversary HasAtMostOneCollision (promisedEDDecision (N := N) (M := M)) := by
  refine (adv_promisedED_self_ge hN2).trans ?_
  refine valueGeneralAdversary_mono_embedding (Fin.castLEEmb hNM) ?_ ?_
  · intro x hx
    rcases hx with hinj | ⟨i, j, hij, heq, huniq⟩
    · exact Or.inl ((Fin.castLEEmb hNM).injective.comp hinj)
    · refine Or.inr ⟨i, j, hij, by simp [heq], fun a b hab h ↦ huniq a b hab ?_⟩
      exact (Fin.castLEEmb hNM).injective h
  · intro x hx
    by_cases hinj : Function.Injective x
    · have hinj' : Function.Injective ((Fin.castLEEmb hNM) ∘ x) :=
        (Fin.castLEEmb hNM).injective.comp hinj
      rw [promisedEDDecision_eq_false_iff.mpr hinj, promisedEDDecision_eq_false_iff.mpr hinj']
    · have hcoll : HasUniqueCollision x := hx.resolve_left hinj
      have hcoll' : HasUniqueCollision ((Fin.castLEEmb hNM) ∘ x) := by
        rcases hcoll with ⟨i, j, hij, heq, huniq⟩
        exact ⟨i, j, hij, by simp [heq], fun a b hab h ↦
          huniq a b hab ((Fin.castLEEmb hNM).injective h)⟩
      rw [(promisedEDDecision_eq_true_iff hx).mpr hcoll,
        (promisedEDDecision_eq_true_iff (Or.inr hcoll')).mpr hcoll']

/-! ### Lemma 3 (`thm:lower`): Quantum Query Lower Bounds for Problem 1 -/

/-- Bounded-error decision query lower bound for Problem 1 (`problem:at_most_1`) in the general
quantum value-query model: `(1 - 2√(ε(1-ε))) / 126 * N^(2/3) ≤ T`. -/
theorem lemma_lower_bound_decision_bounded {N M : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] (hN2 : 2 ≤ N) (hNM : N ≤ M)
    (step : Fin M → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin N) V W →ₗᵢ[ℂ] ValueState (Fin N) V W)
    {ψ₀ : ValueState (Fin N) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin N × V × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : 2 * ε ≤ 1)
    (h₁ : ∀ x : Fin N → Fin M, HasAtMostOneCollision x → promisedEDDecision x = true →
      1 - ε ≤ measureProb (runValue step U ψ₀ x T) S_acc)
    (h₀ : ∀ x : Fin N → Fin M, HasAtMostOneCollision x → promisedEDDecision x = false →
      measureProb (runValue step U ψ₀ x T) S_acc ≤ ε) :
    ((1 - 2 * √(ε * (1 - ε))) / 126) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (T : ℝ) := by
  have hbound := one_sub_mul_valueGeneralAdversary_le_boolean step U hψ₀ T S_acc hε0 hε h₁ h₀
  have hadv := adv_promisedED_ge hN2 hNM
  have hc_nonneg : 0 ≤ 1 - 2 * √(ε * (1 - ε)) := by
    have h4 : 4 * (ε * (1 - ε)) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * ε)]
    have hsq : (2 * √(ε * (1 - ε))) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hε0 (by linarith))]; linarith
    have := (sq_le_sq₀ (by positivity) zero_le_one).mp hsq
    linarith
  have hmul := mul_le_mul_of_nonneg_left hadv hc_nonneg
  linarith

/-- Exact (`ε = 0`) decision query lower bound for Problem 1: `(1 / 126) N^(2/3) ≤ T`. -/
theorem lemma_lower_bound_decision_exact {N M : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] (hN2 : 2 ≤ N) (hNM : N ≤ M)
    (step : Fin M → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin N) V W →ₗᵢ[ℂ] ValueState (Fin N) V W)
    {ψ₀ : ValueState (Fin N) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin N × V × W))
    (h₁ : ∀ x : Fin N → Fin M, HasAtMostOneCollision x → promisedEDDecision x = true →
      measureProb (runValue step U ψ₀ x T) S_acc = 1)
    (h₀ : ∀ x : Fin N → Fin M, HasAtMostOneCollision x → promisedEDDecision x = false →
      measureProb (runValue step U ψ₀ x T) S_acc = 0) :
    (1 / 126 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (T : ℝ) := by
  have hbound := valueGeneralAdversary_le_two_mul_exact step U hψ₀ T S_acc h₁ h₀
  have hadv := adv_promisedED_ge hN2 hNM
  linarith

/-- **Lemma 3 (`thm:lower`)**: Every exact (zero-error) quantum value-query algorithm solving
Problem 1 (`problem:at_most_1`) for `2 ≤ N ≤ M` makes at least `(1 / 126) N^(2/3)` queries
(`Ω(N^(2/3))`). -/
theorem lemma_lower_bound_exact {N M : ℕ} {V W : Type*}
    [Fintype V] [Fintype W] (hN2 : 2 ≤ N) (hNM : N ≤ M)
    (step : Fin M → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
    (U : ℕ → ValueState (Fin N) V W →ₗᵢ[ℂ] ValueState (Fin N) V W)
    {ψ₀ : ValueState (Fin N) V W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (readout : Fin N × V × W → PromisedEDOutput N)
    (hsolve : ∀ (x : Fin N → Fin M), HasAtMostOneCollision x →
      ∀ hnorm : ‖runValue step U ψ₀ x T‖ = 1,
      ∃ out : PromisedEDOutput N, IsCorrectOutput x out ∧
        measureOut (runValue step U ψ₀ x T) hnorm readout = PMF.pure out) :
    (1 / 126 : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (T : ℝ) := by
  classical
  let S_acc : Finset (Fin N × V × W) := univ.filter fun p ↦ (readout p).isSome
  refine lemma_lower_bound_decision_exact hN2 hNM step U hψ₀ T S_acc ?_ ?_
  · intro x hx hdec
    have hnorm : ‖runValue step U ψ₀ x T‖ = 1 := by rw [norm_runValue, hψ₀]
    obtain ⟨out, hcorr, hmeas⟩ := hsolve x hx hnorm
    have hcoll : HasUniqueCollision x := (promisedEDDecision_eq_true_iff hx).mp hdec
    cases out with
    | none =>
      exact (not_hasUniqueCollision_and_isAllDistinct x ⟨hcoll, hcorr⟩).elim
    | some p =>
      have h1 : measureOut (runValue step U ψ₀ x T) hnorm readout (some p) = 1 := by
        rw [hmeas, PMF.pure_apply_self]
      rw [measureOut_eq_ofReal_measureProb] at h1
      have hprob_eq : measureProb (runValue step U ψ₀ x T)
          (univ.filter fun q ↦ readout q = some p) = 1 := by
        have hnn : 0 ≤ measureProb (runValue step U ψ₀ x T)
            (univ.filter fun q ↦ readout q = some p) :=
          sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one] at h1
        exact h1
      have hsub : (univ.filter fun q ↦ readout q = some p) ⊆ S_acc := by
        intro q hq
        rw [mem_filter] at hq ⊢
        exact ⟨mem_univ _, by simp [hq.2]⟩
      have hle1 : measureProb (runValue step U ψ₀ x T) S_acc ≤ 1 := by
        have hsq : ‖runValue step U ψ₀ x T‖ ^ 2 = 1 := by rw [hnorm, one_pow]
        rw [measureProb, ← hsq, EuclideanSpace.norm_sq_eq]
        exact sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hge1 : 1 ≤ measureProb (runValue step U ψ₀ x T) S_acc := by
        rw [← hprob_eq]
        exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      exact le_antisymm hle1 hge1
  · intro x hx hdec
    have hnorm : ‖runValue step U ψ₀ x T‖ = 1 := by rw [norm_runValue, hψ₀]
    obtain ⟨out, hcorr, hmeas⟩ := hsolve x hx hnorm
    have hdist : IsAllDistinct x := promisedEDDecision_eq_false_iff.mp hdec
    cases out with
    | some p =>
      exact (not_hasUniqueCollision_and_isAllDistinct x ⟨⟨p.1.1, p.1.2, hcorr⟩, hdist⟩).elim
    | none =>
      have h1 : measureOut (runValue step U ψ₀ x T) hnorm readout none = 1 := by
        rw [hmeas, PMF.pure_apply_self]
      rw [measureOut_eq_ofReal_measureProb] at h1
      have hprob_none : measureProb (runValue step U ψ₀ x T)
          (univ.filter fun q ↦ readout q = none) = 1 := by
        have hnn : 0 ≤ measureProb (runValue step U ψ₀ x T)
            (univ.filter fun q ↦ readout q = none) :=
          sum_nonneg fun _ _ ↦ sq_nonneg _
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one] at h1
        exact h1
      have htot : measureProb (runValue step U ψ₀ x T) S_acc +
          measureProb (runValue step U ψ₀ x T) (univ.filter fun q ↦ readout q = none) = 1 := by
        have hsq : ‖runValue step U ψ₀ x T‖ ^ 2 = 1 := by rw [hnorm, one_pow]
        rw [measureProb, measureProb, ← hsq, EuclideanSpace.norm_sq_eq, ← sum_union]
        · refine sum_congr ?_ fun _ _ ↦ rfl
          ext q
          simp only [mem_union, mem_filter, mem_univ, true_and, S_acc]
          cases readout q <;> simp
        · rw [Finset.disjoint_left]
          intro q h1 h2
          simp only [mem_filter, mem_univ, true_and, S_acc] at h1 h2
          rw [h2] at h1
          simp at h1
      linarith

/-! ### Tight `Θ(N^(2/3))` Optimality Corollary (Theorem 1 + Lemma 3) -/

/-- **Tight `Θ(N^(2/3))` Optimality of Algorithm 1 for Problem 1**: combining Theorem 1
(`theorem_exact_promised_ed`) and Lemma 3 (`lemma_lower_bound_exact`), there exist constants
`0 < c ≤ C` such that for every `N ≥ 2`:
1. there is an exact quantum value-query algorithm solving Problem 1 for all `M ≥ N`, `M ≤ 2^m`
   using `T ≤ C * N^(2/3)` queries; and
2. every exact quantum value-query algorithm solving Problem 1 for any `M ≥ N` uses at least
   `c * N^(2/3)` queries. -/
theorem theorem_optimal_promised_ed :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧
      (∀ (N : ℕ) [NeZero N],
        ∃ T : ℕ, (T : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3) ∧
        ∀ (M m : ℕ), N ≤ M → M ≤ 2 ^ m →
          ∃ (Work : Type) (_ : Fintype Work) (_ : DecidableEq Work)
            (U : ℕ → ValueState (Fin N) (BitWord m) Work →ₗᵢ[ℂ]
              ValueState (Fin N) (BitWord m) Work)
            (init : ValueState (Fin N) (BitWord m) Work)
            (readout : Fin N × BitWord m × Work → PromisedEDOutput N),
            ‖init‖ = 1 ∧
            ∀ (x : Fin N → Fin M), HasAtMostOneCollision x →
              ∀ hnorm : ‖runValue (xorStep m M) U init x T‖ = 1,
              ∃ out : PromisedEDOutput N, IsCorrectOutput x out ∧
                measureOut (runValue (xorStep m M) U init x T) hnorm readout = PMF.pure out) ∧
      (∀ {N M : ℕ} {V W : Type*} [Fintype V] [Fintype W],
        2 ≤ N → N ≤ M →
        ∀ (step : Fin M → (EuclideanSpace ℂ V ≃ₗᵢ[ℂ] EuclideanSpace ℂ V))
          (U : ℕ → ValueState (Fin N) V W →ₗᵢ[ℂ] ValueState (Fin N) V W)
          (ψ₀ : ValueState (Fin N) V W), ‖ψ₀‖ = 1 →
          ∀ (T : ℕ) (readout : Fin N × V × W → PromisedEDOutput N),
            (∀ (x : Fin N → Fin M), HasAtMostOneCollision x →
              ∀ hnorm : ‖runValue step U ψ₀ x T‖ = 1,
              ∃ out : PromisedEDOutput N, IsCorrectOutput x out ∧
                measureOut (runValue step U ψ₀ x T) hnorm readout = PMF.pure out) →
            c * (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (T : ℝ)) := by
  obtain ⟨C, hCpos, hupper⟩ := theorem_exact_promised_ed
  refine ⟨1 / 126, max C (1 / 126), by norm_num, le_max_right _ _, ?_, ?_⟩
  · intro N _
    obtain ⟨T, hT, halg⟩ := hupper N
    exact ⟨T, hT.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)), halg⟩
  · intro N M V W _ _ hN2 hNM step U ψ₀ hψ₀ T readout hsolve
    exact lemma_lower_bound_exact hN2 hNM step U hψ₀ T readout hsolve

end Papers.arxiv_2211_05443
