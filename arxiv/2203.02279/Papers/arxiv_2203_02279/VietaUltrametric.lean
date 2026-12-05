module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.Polynomial.Vieta

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Normed.Ring.Ultra

/-!
# Ultrametric Strict-Maximum Sums, Polynomial Shifts, and Vieta Norm Bounds

This module develops the algebraic and ultrametric prerequisites for the non-Archimedean
Gauss--Lucas theorem inside `Papers.arxiv_2203_02279`:
1. **Strict-maximum ultrametric sum norm** (`norm_sum_eq_of_lt`): when a single term in a finite
   sum over an ultrametric seminormed group strictly dominates every other term, the norm of the
   sum equals the norm of that dominant term.
2. **Shift invariance** (`forall_mem_roots_comp_X_add_C_iff`,
   `card_filter_closedBall_roots_comp_X_add_C`): translating a polynomial by `X + C a` centers all
   roots and derivative roots from `a` to `0` while preserving closed-ball root counts.
3. **Vieta formulas and ultrametric coefficient bounds**: over a characteristic-zero field, Vieta
   identities relate `P.coeff k / P.leadingCoeff` and `(k / n) * (P.coeff k / P.leadingCoeff)` to
   the elementary symmetric functions of `P.roots` and `P.derivative.roots`
   (`coeff_div_leadingCoeff_eq_esymm_roots`,
   `natCast_div_mul_coeff_div_eq_esymm_roots_derivative`), yielding ultrametric disk bounds
   `norm_coeff_div_leadingCoeff_le` and `norm_esymm_roots_derivative_le`.

## Main declarations

- `Papers.arxiv_2203_02279.norm_sum_eq_of_lt`
- `Papers.arxiv_2203_02279.forall_mem_roots_comp_X_add_C_iff`,
  `Papers.arxiv_2203_02279.card_filter_closedBall_roots_comp_X_add_C`
- `Papers.arxiv_2203_02279.coeff_div_leadingCoeff_eq_esymm_roots`,
  `Papers.arxiv_2203_02279.natCast_div_mul_coeff_div_eq_esymm_roots_derivative`
- `Papers.arxiv_2203_02279.norm_esymm_le_pow_of_forall_norm_le`,
  `Papers.arxiv_2203_02279.norm_coeff_div_leadingCoeff_le`,
  `Papers.arxiv_2203_02279.norm_esymm_roots_derivative_le`

## Source correspondence

Corresponds to Section 3 (, lines 87--142) of
`main.tex` (`arXiv:2203.02279`): shift invariance (line 88), Vieta
formulas, ultrametric elementary symmetric bound, and the strict-maximum ultrametric sum norm
identity (lines 137--138).
-/

public section

namespace Papers.arxiv_2203_02279

open Polynomial

section UltrametricSum

/-- In an ultrametric seminormed commutative group, if a term `f x₀` has norm strictly greater than
every other term `f x` (`x ∈ s`, `x ≠ x₀`), then `‖∑ x ∈ s, f x‖ = ‖f x₀‖`. -/
theorem norm_sum_eq_of_lt {ι E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    {s : Finset ι} {f : ι → E} {x₀ : ι} (hx₀ : x₀ ∈ s)
    (hlt : ∀ x ∈ s, x ≠ x₀ → ‖f x‖ < ‖f x₀‖) :
    ‖∑ x ∈ s, f x‖ = ‖f x₀‖ := by
  classical
  rw [← Finset.add_sum_erase s f hx₀]
  rcases (s.erase x₀).eq_empty_or_nonempty with h_empty | h_ne
  · simp [h_empty]
  · obtain ⟨y, hy, hy_le⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h_ne f
    obtain ⟨hy_ne, hy_mem⟩ := Finset.mem_erase.mp hy
    have h_lt : ‖∑ x ∈ s.erase x₀, f x‖ < ‖f x₀‖ := hy_le.trans_lt (hlt y hy_mem hy_ne)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h_lt.ne', max_eq_left h_lt.le]

end UltrametricSum

section Shift

private lemma roots_comp_X_add_C {R : Type*} [CommRing R] [IsDomain R] (P : R[X]) (a : R) :
    (P.comp (X + C a)).roots = P.roots.map (· - a) := by
  simpa using roots_comp_C_mul_X_add_C P 1 a isUnit_one

/-- All roots of `P(X + a)` lie in `closedBall 0 r` iff all roots of `P` lie in `closedBall a r`. -/
theorem forall_mem_roots_comp_X_add_C_iff {K : Type*} [NormedField K] (P : K[X]) (a : K)
    (r : ℝ) :
    (∀ z ∈ (P.comp (X + C a)).roots, z ∈ Metric.closedBall (0 : K) r) ↔
      (∀ z ∈ P.roots, z ∈ Metric.closedBall a r) := by
  simp only [roots_comp_X_add_C, Multiset.mem_map, Metric.mem_closedBall, dist_eq_norm, sub_zero]
  refine ⟨fun h z hz ↦ h (z - a) ⟨z, hz, rfl⟩, ?_⟩
  rintro h z ⟨w, hw, rfl⟩
  exact h w hw

/-- Translating `P` by `X + C a` preserves the number of roots in a closed ball centered at `a`
versus `0`. -/
theorem card_filter_closedBall_roots_comp_X_add_C {K : Type*} [NormedField K] (P : K[X]) (a : K)
    (R : ℝ) :
    ((P.comp (X + C a)).roots.filter (dist · (0 : K) ≤ R)).card =
      (P.roots.filter (dist · a ≤ R)).card := by
  rw [roots_comp_X_add_C, Multiset.filter_map, Multiset.card_map]
  congr 1
  exact Multiset.filter_congr fun z _ ↦ by simp [dist_eq_norm]

end Shift

section Vieta

/-- **Vieta's formula** for the normalized coefficients of a nonzero split polynomial over a
field: `(-1)^(n - k) * (a_k / a_n) = e_{n - k}(roots P)` for `k ≤ n`. -/
theorem coeff_div_leadingCoeff_eq_esymm_roots {K : Type*} [Field K] {P : K[X]}
    (hP0 : P ≠ 0) (hsplit : P.Splits) {k : ℕ} (hk : k ≤ P.natDegree) :
    (-1 : K) ^ (P.natDegree - k) * (P.coeff k / P.leadingCoeff) =
      P.roots.esymm (P.natDegree - k) := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hv := coeff_eq_esymm_roots_of_splits hsplit hk
  rw [hv, mul_assoc, mul_div_cancel_left₀ _ hlc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul]

/-- **Vieta's formula for the derivative** over a characteristic-zero field: for `1 ≤ k ≤ n = deg P`
with `P.derivative` split, `(-1)^(n - k) * (k / n) * (a_k / a_n) = e_{n - k}(roots P')`. -/
theorem natCast_div_mul_coeff_div_eq_esymm_roots_derivative {K : Type*} [Field K] [CharZero K]
    {P : K[X]} (hP : 1 ≤ P.natDegree) (hderiv : P.derivative.Splits)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ P.natDegree) :
    (-1 : K) ^ (P.natDegree - k) * (((k : K) / (P.natDegree : K)) *
        (P.coeff k / P.leadingCoeff)) =
      P.derivative.roots.esymm (P.natDegree - k) := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have hn : (P.natDegree : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdeg : P.derivative.natDegree = P.natDegree - 1 := natDegree_derivative P
  have hdl : P.derivative.leadingCoeff = P.leadingCoeff * (P.natDegree : K) :=
    leadingCoeff_derivative P
  have hkm : k - 1 ≤ P.derivative.natDegree := by omega
  have hsub : P.derivative.natDegree - (k - 1) = P.natDegree - k := by omega
  have hv := coeff_eq_esymm_roots_of_splits hderiv hkm
  rw [hsub, hdl, coeff_derivative, Nat.sub_add_cancel hk1, ← Nat.cast_add_one,
    Nat.sub_add_cancel hk1] at hv
  have hcalc : (-1 : K) ^ (P.natDegree - k) * (((k : K) / (P.natDegree : K)) *
      (P.coeff k / P.leadingCoeff)) =
      (-1 : K) ^ (P.natDegree - k) * ((P.coeff k * (k : K)) /
        (P.leadingCoeff * (P.natDegree : K))) := by
    ring
  rw [hcalc, hv, mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero hlc hn), ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

end Vieta

section UltrametricBounds

private lemma norm_multiset_sum_le_of_forall_le {E : Type*} [SeminormedAddCommGroup E]
    [IsUltrametricDist E] (m : Multiset E) {C : ℝ} (hC : 0 ≤ C) (hm : ∀ x ∈ m, ‖x‖ ≤ C) :
    ‖m.sum‖ ≤ C := by
  induction m using Multiset.induction_on with
  | empty => simpa using hC
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hm a (Multiset.mem_cons_self a t))
        (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)))

/-- In an ultrametric normed field, if every element of a multiset `s` has norm at most `r` (with
`0 ≤ r`), then `‖s.esymm m‖ ≤ r ^ m`. -/
theorem norm_esymm_le_pow_of_forall_norm_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {s : Multiset K} {r : ℝ} (hr : 0 ≤ r) (hs : ∀ z ∈ s, ‖z‖ ≤ r) (m : ℕ) :
    ‖s.esymm m‖ ≤ r ^ m := by
  rw [Multiset.esymm]
  refine norm_multiset_sum_le_of_forall_le _ (pow_nonneg hr m) ?_
  intro x hx
  rw [Multiset.mem_map] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨hts, hcard⟩ := Multiset.mem_powersetCard.mp ht
  have ht_le : ∀ z ∈ t, ‖z‖ ≤ r := fun z hz ↦ hs z (Multiset.subset_of_le hts hz)
  have hprod : ‖t.prod‖ ≤ (t.map norm).prod := by
    clear ht hts hcard ht_le hs
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_mul_of_nonneg_left ih (norm_nonneg a)
  have hpow : (t.map norm).prod ≤ r ^ t.card := by
    clear ht hts hcard hprod hs
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      exact mul_le_mul (ht_le a (Multiset.mem_cons_self a t))
        (ih fun z hz ↦ ht_le z (Multiset.mem_cons_of_mem hz))
        (Multiset.prod_nonneg fun y hy ↦ by
          obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hy
          exact norm_nonneg z)
        hr
  exact hprod.trans (hcard ▸ hpow)

/-- If all roots of a nonzero split polynomial `P` over an ultrametric normed field lie in
`closedBall 0 r` (`0 ≤ r`), then `‖P.coeff k / P.leadingCoeff‖ ≤ r ^ (P.natDegree - k)` for all
`k ≤ P.natDegree`. -/
theorem norm_coeff_div_leadingCoeff_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {P : K[X]} (hP0 : P ≠ 0) (hsplit : P.Splits) {r : ℝ} (hr : 0 ≤ r)
    (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall (0 : K) r) {k : ℕ} (hk : k ≤ P.natDegree) :
    ‖P.coeff k / P.leadingCoeff‖ ≤ r ^ (P.natDegree - k) := by
  have hnorm_esymm : ‖P.roots.esymm (P.natDegree - k)‖ = ‖P.coeff k / P.leadingCoeff‖ := by
    rw [← coeff_div_leadingCoeff_eq_esymm_roots hP0 hsplit hk, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
  rw [← hnorm_esymm]
  refine norm_esymm_le_pow_of_forall_norm_le hr (fun z hz ↦ ?_) _
  simpa [Metric.mem_closedBall, dist_zero_right] using hroots z hz

/-- Under the hypotheses of the non-Archimedean Gauss--Lucas theorem over an ultrametric
characteristic-zero normed field, `‖e_{n - k}(roots P')‖ ≤ ‖k / n‖ * r ^ (n - k)`. -/
theorem norm_esymm_roots_derivative_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CharZero K] {P : K[X]} (hP : 1 ≤ P.natDegree) (hsplit : P.Splits)
    (hderiv : P.derivative.Splits) {r : ℝ}
    (hroots : ∀ z ∈ P.roots, z ∈ Metric.closedBall (0 : K) r)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ P.natDegree) :
    ‖P.derivative.roots.esymm (P.natDegree - k)‖ ≤
      ‖(k : K) / (P.natDegree : K)‖ * r ^ (P.natDegree - k) := by
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hr : 0 ≤ r := by
    have hcard : P.roots.card = P.natDegree := splits_iff_card_roots.mp hsplit
    have hne : P.roots ≠ 0 := Multiset.card_pos.mp (hcard ▸ hP)
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hne
    have hzr := hroots z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzr
    exact (norm_nonneg z).trans hzr
  have hvieta := natCast_div_mul_coeff_div_eq_esymm_roots_derivative hP hderiv hk1 hk
  have hnorm : ‖P.derivative.roots.esymm (P.natDegree - k)‖ =
      ‖(k : K) / (P.natDegree : K)‖ * ‖P.coeff k / P.leadingCoeff‖ := by
    rw [← hvieta, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_mul]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left
    (norm_coeff_div_leadingCoeff_le hP0 hsplit hr hroots hk) (norm_nonneg _)

end UltrametricBounds

end Papers.arxiv_2203_02279
