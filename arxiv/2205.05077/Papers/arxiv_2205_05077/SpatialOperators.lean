module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Ngondiep, "Unconditional Stability Of
   A Two-Step Fourth-Order Modified Explicit Euler/Crank-Nicolson Approach For Solving
   Time-Variable Fractional Mobile-Immobile Advection-Dispersion Equation", arXiv:2205.05077,
   https://arxiv.org/abs/2205.05077. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05077.SchemeAndMatrices

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial Operator Bounds, Discrete Poincaré–Friedrichs, and Unique Solvability

Formalizes algebraic closure of `HasHomogeneousTwoLayerBC`, skew-symmetry and bounds of
`fourthOrderFirstDiff`, symmetry and coercivity of `-fourthOrderSecondDiff`, discrete
Poincaré–Friedrichs, advection-dispersion bounds and coercivity (`\label{l5}`–`\label{l6}`),
smooth finite-`h` counterexamples, resolvent bounds, invertibility of `matrixA₀`/`matrixA`, and
unique solvability of `IsTwoStepEulerCNSol` from Sections 2–3 of `arXiv:2205.05077v1`.
-/

public section
namespace Papers.arxiv_2205_05077
noncomputable section
open MeasureTheory NumericalAnalysis
open scoped ContDiff Matrix

/-! ### 1. Algebraic Closure and Support of `HasHomogeneousTwoLayerBC` -/
section HomogeneousBC

/-- The zero grid vector satisfies homogeneous two-layer Dirichlet boundary conditions. -/
lemma hasHomogeneousTwoLayerBC_zero (M : ℕ) : HasHomogeneousTwoLayerBC (0 : Fin (M + 1) → ℝ) :=
  (hasHomogeneousTwoLayerBC_iff _).mpr (by simp)
/-- Homogeneous two-layer boundary conditions are closed under addition. -/
lemma HasHomogeneousTwoLayerBC.add {M : ℕ} {u v : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u)
    (hv : HasHomogeneousTwoLayerBC v) : HasHomogeneousTwoLayerBC (u + v) := by
  rw [hasHomogeneousTwoLayerBC_iff] at *; simp [*]
/-- Homogeneous two-layer boundary conditions are closed under subtraction. -/
lemma HasHomogeneousTwoLayerBC.sub {M : ℕ} {u v : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u)
    (hv : HasHomogeneousTwoLayerBC v) : HasHomogeneousTwoLayerBC (u - v) := by
  rw [hasHomogeneousTwoLayerBC_iff] at *; simp [*]
/-- Homogeneous two-layer boundary conditions are closed under scalar multiplication. -/
lemma HasHomogeneousTwoLayerBC.smul {M : ℕ} (c : ℝ) {u : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) : HasHomogeneousTwoLayerBC (c • u) := by
  rw [hasHomogeneousTwoLayerBC_iff] at *; simp [*]
/-- Homogeneous two-layer boundary conditions are closed under negation. -/
lemma HasHomogeneousTwoLayerBC.neg {M : ℕ} {u : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) :
    HasHomogeneousTwoLayerBC (-u) := by rw [hasHomogeneousTwoLayerBC_iff] at *; simp [*]

private lemma valAt_eq_zero_of_not_mem_bc {M j : ℕ} {u : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) (hj : j ∉ Finset.Icc 2 (M - 2)) : valAt u j = 0 := by
  rw [hasHomogeneousTwoLayerBC_iff] at hu; by_cases hjM : M < j; · exact valAt_of_gt u hjM
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = M - 1 ∨ j = M) with rfl | rfl | h2 | h3 <;>
    first | exact hu.1 | exact hu.2.1 | (rw [h2]; exact hu.2.2.1) | (rw [h3]; exact hu.2.2.2)

/-- Under `HasHomogeneousTwoLayerBC`, `spaceForwardDiff` vanishes outside `{1, ..., M - 2}`. -/
lemma valAt_spaceForwardDiff_of_not_mem {M j : ℕ} (h : ℝ) {u : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) (hj : j ∉ Finset.Icc 1 (M - 2)) :
    valAt (spaceForwardDiff h u) j = 0 := by
  by_cases hjM : M < j; · exact valAt_of_gt _ hjM
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  rw [valAt_spaceForwardDiff h u (not_lt.mp hjM), valAt_eq_zero_of_not_mem_bc hu (by simp; omega),
    valAt_eq_zero_of_not_mem_bc hu (by simp; omega)]; ring
/-- Under `HasHomogeneousTwoLayerBC`, the forward spatial difference vanishes at index `0`. -/
lemma valAt_spaceForwardDiff_zero {M : ℕ} (h : ℝ) {u : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) : valAt (spaceForwardDiff h u) 0 = 0 :=
  valAt_spaceForwardDiff_of_not_mem h hu (by simp)
/-- Under `HasHomogeneousTwoLayerBC`, the forward spatial difference vanishes at `M - 1`. -/
lemma valAt_spaceForwardDiff_sub_one {M : ℕ} (h : ℝ) {u : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) : valAt (spaceForwardDiff h u) (M - 1) = 0 :=
  valAt_spaceForwardDiff_of_not_mem h hu (by simp; omega)
/-- For `M ≤ 3`, the interior grid inner product vanishes identically. -/
lemma gridInner_eq_zero_of_le_three {M : ℕ} (hM : M ≤ 3) (h : ℝ) (u v : Fin (M + 1) → ℝ) :
    gridInner h u v = 0 := by
  rw [gridInner_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero]

private lemma valAt_spaceForwardDiff_of_le_three {M : ℕ} (hM : M ≤ 3) (h : ℝ)
    {u : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) (j : ℕ) :
    valAt (spaceForwardDiff h u) j = 0 := by
  by_cases hj : M < j; · exact valAt_of_gt _ hj
  rw [valAt_spaceForwardDiff h u (not_lt.mp hj), valAt_eq_zero_of_not_mem_bc hu (by simp; omega),
    valAt_eq_zero_of_not_mem_bc hu (by simp; omega)]; ring
/-- For `M ≤ 3`, the discrete gradient inner product vanishes under homogeneous two-layer BCs. -/
lemma gridGradInner_eq_zero_of_le_three {M : ℕ} (hM : M ≤ 3) (h : ℝ) {u : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) (v : Fin (M + 1) → ℝ) : gridGradInner h u v = 0 := by
  simp [gridGradInner_def, valAt_spaceForwardDiff_of_le_three hM h hu]
/-- For `M ≤ 3`, the discrete gradient norm squared vanishes under homogeneous two-layer BCs. -/
lemma gridGradNormSq_eq_zero_of_le_three {M : ℕ} (hM : M ≤ 3) (h : ℝ) {u : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) : gridGradNormSq h u = 0 :=
  gridGradNormSq_def h u ▸ gridGradInner_eq_zero_of_le_three hM h hu u

end HomogeneousBC

/-! ### 2. Skew-Symmetry of `δ_x^4` and Symmetry/Coercivity of `-δ_{2x}^4` -/
section SummationByParts

private lemma sum_Icc_shift (a b k : ℕ) {a' b' : ℕ} (ha : a' = a + k) (hb : b' = b + k)
    (f : ℕ → ℝ) : ∑ m ∈ Finset.Icc a' b', f m = ∑ m ∈ Finset.Icc a b, f (m + k) := by
  subst ha hb; exact (Finset.sum_nbij' (· + k) (· - k) (fun _ h ↦ by simp at h ⊢; omega)
    (fun _ h ↦ by simp at h ⊢; omega) (fun _ _ ↦ by omega) (fun _ h ↦ by simp at h ⊢; omega)
    fun _ _ ↦ rfl).symm
private lemma sum_Icc_insert_right {a b : ℕ} (ha : a ≤ b) (hb : 0 < b) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc a b, f m = (∑ m ∈ Finset.Icc a (b - 1), f m) + f b := by
  rw [show Finset.Icc a b = insert b (Finset.Icc a (b - 1)) by ext; simp; omega,
    Finset.sum_insert (by simp; omega), add_comm]
private lemma sum_Icc_endpoints {M : ℕ} (hM : 4 ≤ M) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc 1 (M - 2), f m = f 1 + ∑ m ∈ Finset.Icc 1 (M - 3), f (m + 1)) ∧
    (∑ m ∈ Finset.Icc 1 (M - 2), f m = (∑ m ∈ Finset.Icc 1 (M - 3), f m) + f (M - 2)) :=
  ⟨by rw [show Finset.Icc 1 (M - 2) = insert 1 (Finset.Icc 2 (M - 2)) by ext; simp; omega,
        Finset.sum_insert (by simp), sum_Icc_shift 1 (M - 3) 1 rfl (by omega)],
   by rw [sum_Icc_insert_right (by omega : 1 ≤ M - 2) (by omega : 0 < M - 2),
        show M - 2 - 1 = M - 3 by omega]⟩
private lemma sum_Icc_valAt_shift {M s : ℕ} (hs : s ≤ 2) {u v : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) (hv : HasHomogeneousTwoLayerBC v) :
    ∑ j ∈ Finset.Icc 2 (M - 2), valAt u (j + s) * valAt v j =
      ∑ k ∈ Finset.Icc 2 (M - 2), valAt u k * valAt v (k - s) := by
  have hsub w (hw : HasHomogeneousTwoLayerBC w) (f : ℕ → ℝ) {N} (hN : M ≤ N) : ∑ j ∈ Finset.Icc 2
      (M - 2), valAt w j * f j = ∑ j ∈ Finset.range (N + 1), valAt w j * f j := Finset.sum_subset
    (fun _ h ↦ Finset.mem_range.mpr (by simp at h; omega))
    fun _ _ h ↦ by rw [valAt_eq_zero_of_not_mem_bc hw h, zero_mul]
  have hz : ∑ k ∈ Finset.range s, valAt u k * valAt v (k - s) = 0 := Finset.sum_eq_zero
    fun k hk ↦ by rw [valAt_eq_zero_of_not_mem_bc hu (by simp at hk ⊢; omega), zero_mul]
  rw [show ∑ j ∈ Finset.Icc 2 (M - 2), valAt u (j + s) * valAt v j = ∑ j ∈ Finset.range (M + 1),
      valAt v j * valAt u (j + s) by simp_rw [mul_comm (valAt u _)]; exact hsub v hv _ le_rfl,
    hsub u hu _ (by omega : M ≤ s + M), show s + M + 1 = s + (M + 1) by omega,
    Finset.sum_range_add _ s (M + 1), hz, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, add_comm s j, Nat.add_sub_cancel]

/-- Skew-symmetry of `fourthOrderFirstDiff` with respect to `gridInner` under homogeneous
two-layer boundary conditions. -/
theorem gridInner_fourthOrderFirstDiff_skew {M : ℕ} (h : ℝ) {u v : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) (hv : HasHomogeneousTwoLayerBC v) :
    gridInner h (fourthOrderFirstDiff h u) v = -gridInner h u (fourthOrderFirstDiff h v) := by
  have hexp (a b : Fin (M + 1) → ℝ) : gridInner h (fourthOrderFirstDiff h a) b = (h / (12 * h)) *
      (-(∑ j ∈ Finset.Icc 2 (M - 2), valAt a (j + 2) * valAt b j) + 8 * (∑ j ∈ Finset.Icc 2
        (M - 2), valAt a (j + 1) * valAt b j) - 8 * (∑ j ∈ Finset.Icc 2 (M - 2), valAt a (j - 1)
        * valAt b j) + (∑ j ∈ Finset.Icc 2 (M - 2), valAt a (j - 2) * valAt b j)) := by
    rw [gridInner_def, show ∑ j ∈ Finset.Icc 2 (M - 2), valAt (fourthOrderFirstDiff h a) j *
        valAt b j = (∑ j ∈ Finset.Icc 2 (M - 2), (-(valAt a (j + 2) * valAt b j) + 8 * (valAt a
          (j + 1) * valAt b j) - 8 * (valAt a (j - 1) * valAt b j) + valAt a (j - 2) *
          valAt b j)) / (12 * h) by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j hj ↦ by
        rw [valAt_fourthOrderFirstDiff h a (by simp only [Finset.mem_Icc] at hj; omega)]; ring]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      ← Finset.mul_sum]; ring
  rw [hexp u v, gridInner_comm h u _, hexp v u, sum_Icc_valAt_shift (s := 2) le_rfl hu hv,
    sum_Icc_valAt_shift (s := 1) (by omega) hu hv, sum_Icc_valAt_shift (s := 2) le_rfl hv hu,
    sum_Icc_valAt_shift (s := 1) (by omega) hv hu]; simp only [mul_comm (valAt v _)]; ring

/-- Orthogonality `(δ_x^4 u, u) = 0` under homogeneous two-layer boundary conditions. -/
theorem gridInner_fourthOrderFirstDiff_self {M : ℕ} (h : ℝ) {u : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) : gridInner h (fourthOrderFirstDiff h u) u = 0 := by
  linarith [gridInner_fourthOrderFirstDiff_skew h hu hu,
    gridInner_comm h u (fourthOrderFirstDiff h u)]

private lemma abs_sum_mul_shift_le {M : ℕ} {h : ℝ} (hh : 0 < h) {v : Fin (M + 1) → ℝ}
    (hv : HasHomogeneousTwoLayerBC v) (u : Fin (M + 1) → ℝ) (σ : ℕ → ℕ)
    (hσ : Set.InjOn σ (Finset.Icc 2 (M - 2))) :
    |h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt u j * valAt (spaceForwardDiff h v) (σ j)| ≤
      gridNorm h u * gridGradNorm h v := by
  let I := Finset.Icc 2 (M - 2); let J := Finset.Icc 1 (M - 2)
  let d := valAt (spaceForwardDiff h v)
  have hz : ∑ j ∈ I.filter (fun j ↦ σ j ∉ J), d (σ j) ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
    dsimp only [d]; rw [valAt_spaceForwardDiff_of_not_mem h hv (Finset.mem_filter.mp hj).2]; ring
  have hsub : ∑ j ∈ I, d (σ j) ^ 2 ≤ ∑ m ∈ J, d m ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not I (fun j ↦ σ j ∈ J), hz, add_zero,
      ← Finset.sum_image (f := fun m ↦ d m ^ 2) fun _ ha _ hb e ↦ hσ
        (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨_, hj, rfl⟩; exact (Finset.mem_filter.mp hj).2)
      fun _ _ _ ↦ sq_nonneg _
  have hsq : (h * ∑ j ∈ I, valAt u j * d (σ j)) ^ 2 ≤ (gridNorm h u * gridGradNorm h v) ^ 2 := by
    rw [mul_pow, mul_pow, sq_gridNorm hh.le u, sq_gridGradNorm hh.le v, gridNormSq_def,
      gridInner_def, gridGradNormSq_def, gridGradInner_def]; simp_rw [← sq]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq I (valAt u) (fun j ↦ d (σ j)))
      (sq_nonneg h)).trans ((by ring : h ^ 2 * _ = (h * ∑ j ∈ I, valAt u j ^ 2) *
      (h * ∑ j ∈ I, d (σ j) ^ 2)).trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      hsub hh.le) (mul_nonneg hh.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))))
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq
    (mul_nonneg (gridNorm_nonneg h u) (gridGradNorm_nonneg h v)))

/-- Sharp bound `|(δ_x^4 u, v)| ≤ (4 / 3) ‖u‖_2 ‖δ_x v‖_2` under homogeneous two-layer BCs. -/
theorem abs_gridInner_fourthOrderFirstDiff_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {u v : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) (hv : HasHomogeneousTwoLayerBC v) :
    |gridInner h (fourthOrderFirstDiff h u) v| ≤ (4 / 3 : ℝ) * gridNorm h u * gridGradNorm h v := by
  rw [gridInner_fourthOrderFirstDiff_skew h hu hv, abs_neg]
  rcases hh.eq_or_lt with rfl | hh_pos; · simp [gridInner_def, gridNorm_def, gridNormSq_def]
  let d := valAt (spaceForwardDiff h v)
  let T (σ : ℕ → ℕ) := h * ∑ j ∈ Finset.Icc 2 (M - 2), valAt u j * d (σ j)
  have heq : gridInner h u (fourthOrderFirstDiff h v) = (1 / 12 : ℝ) *
      (-T (· + 1) + 7 * T id + 7 * T (· - 1) - T (· - 2)) := by
    rw [gridInner_def, show ∑ j ∈ Finset.Icc 2 (M - 2), valAt u j * valAt (fourthOrderFirstDiff h v)
        j = (∑ j ∈ Finset.Icc 2 (M - 2), (-(valAt u j * d (j + 1)) + 7 * (valAt u j * d j) +
          7 * (valAt u j * d (j - 1)) - valAt u j * d (j - 2))) / 12 by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j hj ↦ by
        simp only [Finset.mem_Icc] at hj; dsimp only [d]
        rw [valAt_fourthOrderFirstDiff h v (by omega), valAt_spaceForwardDiff h v (by omega),
          valAt_spaceForwardDiff h v (by omega), valAt_spaceForwardDiff h v (by omega),
          valAt_spaceForwardDiff h v (by omega), show j - 1 + 1 = j by omega,
          show j - 2 + 1 = j - 1 by omega]; field_simp [hh_pos.ne']; ring]
    dsimp only [T, id]; simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  have hT σ (hσ : Set.InjOn σ (Finset.Icc 2 (M - 2))) :=
    abs_le.mp (abs_sum_mul_shift_le hh_pos hv u σ hσ)
  have h1 := hT (· + 1) (fun _ _ _ _ e ↦ by dsimp at e; omega); have h2 := hT id fun _ _ _ _ e ↦ e
  have h3 := hT (· - 1) (fun _ ha _ hb e ↦ by simp at ha hb; dsimp at e; omega)
  have h4 := hT (· - 2) (fun _ ha _ hb e ↦ by simp at ha hb; dsimp at e; omega)
  rw [heq]; exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sum_diff_mul_valAt {M : ℕ} (hM : 4 ≤ M) {h : ℝ} (hh : h ≠ 0)
    {v : Fin (M + 1) → ℝ} (hv : HasHomogeneousTwoLayerBC v) (a : ℕ → ℝ) :
    ∑ j ∈ Finset.Icc 2 (M - 2), (a j - a (j - 1)) * valAt v j =
      -h * ∑ m ∈ Finset.Icc 1 (M - 2), a m * valAt (spaceForwardDiff h v) m := by
  have hbc := (hasHomogeneousTwoLayerBC_iff v).mp hv
  rw [Finset.mul_sum, show ∑ m ∈ Finset.Icc 1 (M - 2), -h * (a m * valAt (spaceForwardDiff h v) m)
      = ∑ m ∈ Finset.Icc 1 (M - 2), (a m * valAt v m - a m * valAt v (m + 1)) from
    Finset.sum_congr rfl fun m hm ↦ by
      rw [valAt_spaceForwardDiff h v (by simp only [Finset.mem_Icc] at hm; omega)]
      field_simp [hh]; ring]
  rw [Finset.sum_sub_distrib, (sum_Icc_endpoints hM _).1, hbc.2.1, mul_zero, zero_add,
    (sum_Icc_endpoints hM _).2, show M - 2 + 1 = M - 1 by omega, hbc.2.2.1, mul_zero, add_zero,
    ← Finset.sum_sub_distrib, sum_Icc_shift 1 (M - 3) 1 (by omega) (by omega)
    (fun j ↦ (a j - a (j - 1)) * valAt v j)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel]; ring

/-- Polarization identity for `-fourthOrderSecondDiff` under homogeneous two-layer BCs. -/
theorem gridInner_neg_fourthOrderSecondDiff_eq {M : ℕ} (h : ℝ) {u v : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) (hv : HasHomogeneousTwoLayerBC v) :
    gridInner h (-fourthOrderSecondDiff h u) v = gridGradInner h u v + (h / 12) *
      (valAt (spaceForwardDiff h u) 1 * valAt (spaceForwardDiff h v) 1 +
        valAt (spaceForwardDiff h u) (M - 2) * valAt (spaceForwardDiff h v) (M - 2) +
        ∑ m ∈ Finset.Icc 1 (M - 3),
          (valAt (spaceForwardDiff h u) (m + 1) - valAt (spaceForwardDiff h u) m) *
            (valAt (spaceForwardDiff h v) (m + 1) - valAt (spaceForwardDiff h v) m)) := by
  by_cases hM : M ≤ 3
  · rw [gridInner_eq_zero_of_le_three hM, gridGradInner_eq_zero_of_le_three hM h hu v,
      valAt_spaceForwardDiff_of_le_three hM h hu 1, valAt_spaceForwardDiff_of_le_three hM h hu
      (M - 2), Finset.Icc_eq_empty (by omega), Finset.sum_empty]; ring
  rcases eq_or_ne h 0 with rfl | hh; · simp [gridInner_def, gridGradInner_def]
  let d := valAt (spaceForwardDiff h u); let w := valAt (spaceForwardDiff h v)
  have hM4 : 4 ≤ M := by omega
  have hs1 : ∑ j ∈ Finset.Icc 2 (M - 2), (d (j + 1) - d j) * valAt v j =
      -h * ∑ m ∈ Finset.Icc 1 (M - 3), d (m + 1) * w m := by
    have h0 := sum_diff_mul_valAt hM4 hh hv fun m ↦ d (m + 1)
    rw [(sum_Icc_endpoints hM4 _).2, show d (M - 2 + 1) = 0 by
      simpa [show M - 2 + 1 = M - 1 by omega] using valAt_spaceForwardDiff_sub_one h hu,
      zero_mul, add_zero] at h0
    exact (Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj; rw [show j - 1 + 1 = j by omega]).trans h0
  have hs2 : ∑ j ∈ Finset.Icc 2 (M - 2), (d (j - 1) - d (j - 2)) * valAt v j =
      -h * ∑ m ∈ Finset.Icc 1 (M - 3), d m * w (m + 1) := by
    have h0 := sum_diff_mul_valAt hM4 hh hv fun m ↦ d (m - 1)
    rw [(sum_Icc_endpoints hM4 _).1, show d (1 - 1) = 0 from valAt_spaceForwardDiff_zero h hu,
      zero_mul, zero_add] at h0
    exact h0.trans (congrArg (-h * ·) (Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.add_sub_cancel]))
  obtain ⟨hc1, hc2⟩ := sum_Icc_endpoints hM4 fun m ↦ d m * w m
  have hsd : 2 * ∑ m ∈ Finset.Icc 1 (M - 2), d m * w m - ∑ m ∈ Finset.Icc 1 (M - 3),
      d (m + 1) * w m - ∑ m ∈ Finset.Icc 1 (M - 3), d m * w (m + 1) = d 1 * w 1 + d (M - 2) *
      w (M - 2) + ∑ m ∈ Finset.Icc 1 (M - 3), (d (m + 1) - d m) * (w (m + 1) - w m) := by
    simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]; linarith
  rw [gridInner_def, show ∑ j ∈ Finset.Icc 2 (M - 2), valAt (-fourthOrderSecondDiff h u) j *
      valAt v j = (∑ j ∈ Finset.Icc 2 (M - 2), ((d (j + 1) - d j) * valAt v j - 14 * ((d j -
        d (j - 1)) * valAt v j) + (d (j - 1) - d (j - 2)) * valAt v j)) / (12 * h) by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j hj ↦ by
      simp only [Finset.mem_Icc] at hj; dsimp only [d]
      rw [valAt_neg, valAt_fourthOrderSecondDiff h u (by omega), valAt_spaceForwardDiff h u
        (by omega), valAt_spaceForwardDiff h u (by omega), valAt_spaceForwardDiff h u (by omega),
        valAt_spaceForwardDiff h u (by omega), show j - 1 + 1 = j by omega,
        show j - 2 + 1 = j - 1 by omega]; field_simp [hh]; ring]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs1, hs2,
    sum_diff_mul_valAt hM4 hh hv d, gridGradInner_def]
  change _ = h * _ + (h / 12) * _; rw [← hsd]; field_simp [hh]; ring

/-- Symmetry of `-fourthOrderSecondDiff` under homogeneous two-layer boundary conditions. -/
theorem gridInner_neg_fourthOrderSecondDiff_symm {M : ℕ} (h : ℝ) {u v : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) (hv : HasHomogeneousTwoLayerBC v) :
    gridInner h (-fourthOrderSecondDiff h u) v = gridInner h u (-fourthOrderSecondDiff h v) := by
  rw [gridInner_comm h u _, gridInner_neg_fourthOrderSecondDiff_eq h hu hv,
    gridInner_neg_fourthOrderSecondDiff_eq h hv hu, gridGradInner_comm]; congr 2; congr 1
  · rw [mul_comm (valAt (spaceForwardDiff h u) 1), mul_comm (valAt (spaceForwardDiff h u) (M - 2))]
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Coercivity lower bound `‖δ_x u‖_2^2 ≤ (-δ_{2x}^4 u, u)` under homogeneous two-layer BCs. -/
theorem gridGradNormSq_le_gridInner_neg_fourthOrderSecondDiff {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {u : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) :
    gridGradNormSq h u ≤ gridInner h (-fourthOrderSecondDiff h u) u := by
  rw [gridInner_neg_fourthOrderSecondDiff_eq h hu hu, ← gridGradNormSq_def]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (add_nonneg (add_nonneg
    (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)))

/-- Upper bound `(-δ_{2x}^4 u, u) ≤ (4 / 3) ‖δ_x u‖_2^2` under homogeneous two-layer BCs. -/
theorem gridInner_neg_fourthOrderSecondDiff_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {u : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) :
    gridInner h (-fourthOrderSecondDiff h u) u ≤ (4 / 3 : ℝ) * gridGradNormSq h u := by
  by_cases hM : M ≤ 3
  · rw [gridInner_eq_zero_of_le_three hM, gridGradNormSq_eq_zero_of_le_three hM h hu, mul_zero]
  rw [gridInner_neg_fourthOrderSecondDiff_eq h hu hu, ← gridGradNormSq_def]
  let d := valAt (spaceForwardDiff h u)
  obtain ⟨h1, h2⟩ := sum_Icc_endpoints (by omega : 4 ≤ M) fun m ↦ d m * d m
  have hsum : ∑ m ∈ Finset.Icc 1 (M - 3), (d (m + 1) - d m) * (d (m + 1) - d m) ≤
      2 * ∑ m ∈ Finset.Icc 1 (M - 3), d (m + 1) * d (m + 1) +
        2 * ∑ m ∈ Finset.Icc 1 (M - 3), d m * d m := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun m _ ↦ by nlinarith [sq_nonneg (d (m + 1) + d m)]
  have hlin : d 1 * d 1 + d (M - 2) * d (M - 2) + ∑ m ∈ Finset.Icc 1 (M - 3),
      (d (m + 1) - d m) * (d (m + 1) - d m) ≤ 4 * ∑ m ∈ Finset.Icc 1 (M - 2), d m * d m := by
    linarith [mul_self_nonneg (d 1), mul_self_nonneg (d (M - 2))]
  have hS : (h / 12) * (4 * ∑ m ∈ Finset.Icc 1 (M - 2), d m * d m) =
      (1 / 3 : ℝ) * gridGradNormSq h u := by rw [gridGradNormSq_def, gridGradInner_def]; ring
  linarith [mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ h / 12)]

/-- Cauchy–Schwarz inequality for the positive semidefinite form `(-δ_{2x}^4 u, v)`. -/
theorem abs_gridInner_neg_fourthOrderSecondDiff_le_sqrt {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {u v : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) (hv : HasHomogeneousTwoLayerBC v) :
    |gridInner h (-fourthOrderSecondDiff h u) v| ≤ Real.sqrt (gridInner h (-fourthOrderSecondDiff
      h u) u) * Real.sqrt (gridInner h (-fourthOrderSecondDiff h v) v) := by
  let a := gridInner h (-fourthOrderSecondDiff h u) u
  let b := gridInner h (-fourthOrderSecondDiff h u) v
  let c := gridInner h (-fourthOrderSecondDiff h v) v
  have ha : 0 ≤ a :=
    (gridGradNormSq_nonneg hh u).trans (gridGradNormSq_le_gridInner_neg_fourthOrderSecondDiff hh hu)
  have hc : 0 ≤ c :=
    (gridGradNormSq_nonneg hh v).trans (gridGradNormSq_le_gridInner_neg_fourthOrderSecondDiff hh hv)
  have hquad t : 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    have hnn := (gridGradNormSq_nonneg hh (u + t • v)).trans
      (gridGradNormSq_le_gridInner_neg_fourthOrderSecondDiff hh (hu.add (hv.smul t)))
    rw [fourthOrderSecondDiff_add, fourthOrderSecondDiff_smul, neg_add, gridInner_add_left,
      gridInner_add_right, gridInner_add_right, ← smul_neg, gridInner_smul_left,
      gridInner_smul_right, gridInner_smul_left, gridInner_smul_right, gridInner_comm h
      (-fourthOrderSecondDiff h v) u, ← gridInner_neg_fourthOrderSecondDiff_symm h hu hv] at hnn
    dsimp only [a, b, c] at *; linarith
  have hsq : b ^ 2 ≤ a * c := by
    by_cases hc0 : c = 0
    · by_contra hlt; have hb0 : b ≠ 0 := by nlinarith
      have h1 := hquad (-(a + 1) / (2 * b))
      rw [hc0, mul_zero, add_zero, show a + 2 * (-(a + 1) / (2 * b)) * b = -1 by
        field_simp [hb0]; ring] at h1; linarith
    · exact (div_le_iff₀ (hc.lt_of_ne' hc0)).mp (sub_nonneg.mp ((hquad (-b / c)).trans_eq
        (by field_simp [hc0]; ring)))
  rw [← Real.sqrt_mul ha]; exact abs_le.mpr (abs_le_of_sq_le_sq'
    (by rw [Real.sq_sqrt (mul_nonneg ha hc)]; exact hsq) (Real.sqrt_nonneg _))

/-- Sharp bound `|(δ_{2x}^4 u, v)| ≤ (4 / 3) ‖δ_x u‖_2 ‖δ_x v‖_2` under homogeneous BCs. -/
theorem abs_gridInner_fourthOrderSecondDiff_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {u v : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) (hv : HasHomogeneousTwoLayerBC v) :
    |gridInner h (fourthOrderSecondDiff h u) v| ≤
      (4 / 3 : ℝ) * gridGradNorm h u * gridGradNorm h v := by
  rw [show gridInner h (fourthOrderSecondDiff h u) v =
    -gridInner h (-fourthOrderSecondDiff h u) v by rw [gridInner_neg_left, neg_neg], abs_neg]
  have hmul := mul_le_mul (Real.sqrt_le_sqrt (gridInner_neg_fourthOrderSecondDiff_le hh hu))
    (Real.sqrt_le_sqrt (gridInner_neg_fourthOrderSecondDiff_le hh hv))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num), ← gridGradNorm_def,
    ← gridGradNorm_def] at hmul
  exact (abs_gridInner_neg_fourthOrderSecondDiff_le_sqrt hh hu hv).trans (hmul.trans_eq
    (by rw [mul_mul_mul_comm, Real.mul_self_sqrt (by norm_num)]; ring))

end SummationByParts

/-! ### 3. Discrete Poincaré–Friedrichs Inequality and Advection-Dispersion Bounds -/
section PoincareAndBounds

/-- Discrete Poincaré–Friedrichs inequality: `‖u‖_2^2 ≤ (L - L₀)^2 ‖δ_x u‖_2^2` when `u_1 = 0`. -/
theorem gridNormSq_le_sq_mul_gridGradNormSq {L₀ L : ℝ} {M : ℕ} (hL : L₀ ≤ L) (hM : 0 < M)
    {u : Fin (M + 1) → ℝ} (hu1 : valAt u 1 = 0) :
    gridNormSq (gridStepX L₀ L M) u ≤ (L - L₀) ^ 2 * gridGradNormSq (gridStepX L₀ L M) u := by
  let h := gridStepX L₀ L M; have hh : 0 ≤ h := gridStepX_nonneg hL
  rcases le_or_gt M 3 with h3 | h4
  · rw [gridNormSq_def, gridInner_eq_zero_of_le_three h3]; positivity [gridGradNormSq_nonneg hh u]
  rcases hh.eq_or_lt with hh0 | hh_pos
  · rw [gridNormSq_def, gridInner_def, gridGradNormSq_def, gridGradInner_def]
    change h * _ ≤ _ * (h * _); rw [← hh0]; simp
  have hMh : (M : ℝ) * h = L - L₀ := mul_gridStepX hM
  let d := valAt (spaceForwardDiff h u); let S := ∑ m ∈ Finset.Icc 1 (M - 2), d m ^ 2
  have htel k (hk : k + 1 ≤ M) : h * ∑ m ∈ Finset.Icc 1 k, d m = valAt u (k + 1) := by
    induction k with
    | zero => simp [hu1]
    | succ k ih =>
      rw [sum_Icc_insert_right (by omega : 1 ≤ k + 1) (Nat.succ_pos k) d, Nat.add_sub_cancel,
        mul_add, ih (by omega)]; dsimp only [d]; rw [valAt_spaceForwardDiff h u (by omega)]
      field_simp [hh_pos.ne']; ring
  have hpt j (hj : j ∈ Finset.Icc 2 (M - 2)) : valAt u j ^ 2 ≤ (L - L₀) * h * S := by
    simp only [Finset.mem_Icc] at hj
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (j - 1)) (fun _ ↦ (1 : ℝ)) d
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
      show j - 1 + 1 - 1 = j - 1 by omega] at hcs
    have hsub : ∑ m ∈ Finset.Icc 1 (j - 1), d m ^ 2 ≤ S := Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega) fun _ _ _ ↦ sq_nonneg _
    rw [← show j - 1 + 1 = j by omega, ← htel (j - 1) (by omega), mul_pow]
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul ((Nat.cast_le (α := ℝ)).mpr
      (by omega : j - 1 ≤ M)) hsub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Nat.cast_nonneg _))) (sq_nonneg h)).trans_eq (by rw [← hMh]; ring)
  have hcard : ((Finset.Icc 2 (M - 2)).card : ℝ) ≤ M := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : _ ≤ M)
  have hsum := (Finset.sum_le_sum hpt).trans (by
    simpa only [Finset.sum_const, nsmul_eq_mul] using mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hL) hh) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
  rw [gridNormSq_def, gridInner_def, gridGradNormSq_def, gridGradInner_def]; simp_rw [← sq]
  exact (mul_le_mul_of_nonneg_left hsum hh).trans_eq (by change _ = _ * (h * S); rw [← hMh]; ring)

/-- Discrete Poincaré–Friedrichs inequality `‖u‖_2 ≤ (L - L₀) ‖δ_x u‖_2` when `u_1 = 0`. -/
theorem gridNorm_le_sub_mul_gridGradNorm {L₀ L : ℝ} {M : ℕ} (hL : L₀ ≤ L) (hM : 0 < M)
    {u : Fin (M + 1) → ℝ} (hu1 : valAt u 1 = 0) :
    gridNorm (gridStepX L₀ L M) u ≤ (L - L₀) * gridGradNorm (gridStepX L₀ L M) u := by
  rw [gridNorm_def, gridGradNorm_def, ← Real.sqrt_sq (sub_nonneg.mpr hL),
    ← Real.sqrt_mul (sq_nonneg (L - L₀))]
  exact Real.sqrt_le_sqrt (gridNormSq_le_sq_mul_gridGradNormSq hL hM hu1)

private lemma gridInner_discreteAdvDiffOp_eq (h : ℝ) {M : ℕ} (u v : Fin (M + 1) → ℝ) :
    gridInner h (discreteAdvDiffOp h u) v =
      gridInner h (fourthOrderSecondDiff h u) v - gridInner h (fourthOrderFirstDiff h u) v := by
  simp only [gridInner_def, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [valAt_discreteAdvDiffOp h u (by simp only [Finset.mem_Icc] at hj; omega)]; ring

/-- Discrete advection-dispersion inner product bound in terms of `‖δ_x u‖_2 + ‖u‖_2`. -/
theorem abs_gridInner_discreteAdvDiffOp_le {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {u v : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) (hv : HasHomogeneousTwoLayerBC v) :
    |gridInner h (discreteAdvDiffOp h u) v| ≤
      (4 / 3 : ℝ) * gridGradNorm h v * (gridGradNorm h u + gridNorm h u) := by
  rw [gridInner_discreteAdvDiffOp_eq]; exact (abs_sub _ _).trans (by
    linarith [abs_gridInner_fourthOrderSecondDiff_le hh hu hv,
      abs_gridInner_fourthOrderFirstDiff_le hh hu hv])

/-- Discrete advection-dispersion inner product bound `|(L_h u, v)| ≤ C ‖δ_x v‖_2 ‖δ_x u‖_2`. -/
theorem abs_gridInner_discreteAdvDiffOp_le_mul_gridGradNorm {L₀ L : ℝ} {M : ℕ} (hL : L₀ ≤ L)
    (hM : 0 < M) {u v : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u)
    (hv : HasHomogeneousTwoLayerBC v) : let h := gridStepX L₀ L M
    |gridInner h (discreteAdvDiffOp h u) v| ≤
      (4 / 3 : ℝ) * (1 + (L - L₀)) * gridGradNorm h v * gridGradNorm h u := by
  intro h
  have h2 :=
    gridNorm_le_sub_mul_gridGradNorm hL hM ((hasHomogeneousTwoLayerBC_iff u).mp hu).2.1
  exact (abs_gridInner_discreteAdvDiffOp_le (gridStepX_nonneg hL) hu hv).trans
    ((mul_le_mul_of_nonneg_left (add_le_add_right h2 (gridGradNorm h u)) (mul_nonneg
      (by norm_num : (0 : ℝ) ≤ 4 / 3) (gridGradNorm_nonneg h v))).trans_eq (by ring))

end PoincareAndBounds

/-! ### 4. Discrete Coercivity of `-L_h` and Smooth Counterexamples -/
section DiscreteCoercivityAndCounterexamples

/-- Skew-symmetry of `fourthOrderFirstDiff` reduces `(-L_h u, u)` to `(-δ_{2x}^4 u, u)`. -/
theorem gridInner_neg_discreteAdvDiffOp_self {M : ℕ} (h : ℝ) {u : Fin (M + 1) → ℝ}
    (hu : HasHomogeneousTwoLayerBC u) :
    gridInner h (-discreteAdvDiffOp h u) u = gridInner h (-fourthOrderSecondDiff h u) u := by
  rw [gridInner_neg_left, gridInner_neg_left, gridInner_discreteAdvDiffOp_eq,
    gridInner_fourthOrderFirstDiff_self h hu, sub_zero]
/-- Discrete coercivity `‖δ_x u‖_2^2 ≤ (-L_h u, u)` under homogeneous two-layer BCs. -/
theorem gridGradNormSq_le_gridInner_neg_discreteAdvDiffOp {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {u : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) :
    gridGradNormSq h u ≤ gridInner h (-discreteAdvDiffOp h u) u :=
  (gridInner_neg_discreteAdvDiffOp_self h hu).symm ▸
    gridGradNormSq_le_gridInner_neg_fourthOrderSecondDiff hh hu
/-- Half-coercivity `(1 / 2) ‖δ_x u‖_2^2 ≤ (-L_h u, u)` under homogeneous two-layer BCs. -/
theorem half_gridGradNormSq_le_gridInner_neg_discreteAdvDiffOp {M : ℕ} {h : ℝ} (hh : 0 ≤ h)
    {u : Fin (M + 1) → ℝ} (hu : HasHomogeneousTwoLayerBC u) :
    (1 / 2 : ℝ) * gridGradNormSq h u ≤ gridInner h (-discreteAdvDiffOp h u) u := by
  linarith [gridGradNormSq_nonneg hh u, gridGradNormSq_le_gridInner_neg_discreteAdvDiffOp hh hu]

private lemma gridGradNormSq_four_eq (h : ℝ) (U : Fin 5 → ℝ) : gridGradNormSq h U =
    h * (((valAt U 2 - valAt U 1) / h) ^ 2 + ((valAt U 3 - valAt U 2) / h) ^ 2) := by
  rw [gridGradNormSq_def, gridGradInner_def, show (4 - 2 : ℕ) = 2 by omega,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    valAt_spaceForwardDiff h U (by omega), valAt_spaceForwardDiff h U (by omega)]; ring

/-- Counterexample showing single-layer Dirichlet BCs `u(0, t) = u(1, t) = 0` do not suffice
for coercivity when `U_1 = U_{M-1} ≠ 0`: here `(-L u, U) = (-L_h U, U) = 0 < ‖δ_x U‖_2^2`. -/
theorem not_lemma36_without_twoLayerBC :
    let u : ℝ → ℝ → ℝ := fun x _ ↦ x * (1 - x) * (x - 1 / 2) ^ 2
    let h : ℝ := gridStepX 0 1 4
    let U : Fin 5 → ℝ := sampleGrid 0 h 4 (fun x ↦ u x 0)
    (∀ t ∈ Set.Icc (0 : ℝ) 1, u 0 t = 0 ∧ u 1 t = 0) ∧
    (∀ t, ContDiff ℝ ∞ (fun x ↦ u x t)) ∧ (∀ x, ContDiff ℝ ∞ (fun t ↦ u x t)) ∧
    gridInner h (sampleGrid 0 h 4 (fun x ↦ -continuousAdvDiffOp u x 0)) U = 0 ∧
    gridInner h (-discreteAdvDiffOp h U) U = 0 ∧ 0 < gridGradNormSq h U := by
  intro u h U; have hh : h = 1 / 4 := by norm_num [h, gridStepX_def]
  have hUv j (hj : j ≤ 4) : valAt U j = u (j * (1 / 4)) 0 := by
    rw [valAt_sampleGrid _ hj, gridNodeX_def, zero_add, hh]
  have hU123 : valAt U 1 = 3 / 256 ∧ valAt U 2 = 0 ∧ valAt U 3 = 3 / 256 := by
    simp only [hUv 1 (by omega), hUv 2 (by omega), hUv 3 (by omega), u]; norm_num
  refine ⟨fun t _ ↦ ⟨by simp [u], by simp [u]⟩, fun _ ↦ (contDiff_id.mul
    (contDiff_const.sub contDiff_id)).mul ((contDiff_id.sub contDiff_const).pow 2),
    fun _ ↦ contDiff_const, by simp [gridInner_def, hU123.2.1], by simp [gridInner_def, hU123.2.1],
    by rw [gridGradNormSq_four_eq, hU123.1, hU123.2.1, hU123.2.2, hh]; norm_num⟩

/-- Counterexample showing that even with `HasHomogeneousTwoLayerBC U`, the continuous operator
inner product `(-L u(·, 0), U)` can be negative while `0 < ‖δ_x U‖_2^2`. -/
theorem not_lemma36_continuous_with_twoLayerBC :
    let u : ℝ → ℝ → ℝ := fun x _ ↦
      64 * (1 / 4 - (x - 1 / 2) ^ 2) * (1 / 16 - (x - 1 / 2) ^ 2) * (1 + 25 * (x - 1 / 2) ^ 2)
    let h : ℝ := gridStepX 0 1 4
    let U : Fin 5 → ℝ := sampleGrid 0 h 4 (fun x ↦ u x 0)
    (∀ t ∈ Set.Icc (0 : ℝ) 1, u 0 t = 0 ∧ u 1 t = 0) ∧
    (∀ t, ContDiff ℝ ∞ (fun x ↦ u x t)) ∧ (∀ x, ContDiff ℝ ∞ (fun t ↦ u x t)) ∧
    HasHomogeneousTwoLayerBC U ∧
    gridInner h (sampleGrid 0 h 4 (fun x ↦ -continuousAdvDiffOp u x 0)) U < 0 ∧
    0 < gridGradNormSq h U := by
  intro u h U; have hh : h = 1 / 4 := by norm_num [h, gridStepX_def]
  have hs (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y - 1 / 2) 1 x := (hasDerivAt_id x).sub_const _
  have hd1 x : HasDerivAt (fun y ↦ u y 0)
      (10 * (x - 1 / 2) - 1744 * (x - 1 / 2) ^ 3 + 9600 * (x - 1 / 2) ^ 5) x := by
    rw [show (fun y ↦ u y 0) = fun y ↦ 1 + 5 * (y - 1 / 2) ^ 2 - 436 * (y - 1 / 2) ^ 4 +
      1600 * (y - 1 / 2) ^ 6 from funext fun y ↦ by simp only [u]; ring]
    convert ((((hs x).pow 2).const_mul 5).const_add 1 |>.sub (((hs x).pow 4).const_mul
      436)).add (((hs x).pow 6).const_mul 1600) using 1; ring
  have hd2 : HasDerivAt (deriv (fun y ↦ u y 0)) 10 (1 / 2) := by
    rw [show deriv (fun y ↦ u y 0) = _ from funext fun x ↦ (hd1 x).deriv]
    convert (((hs (1 / 2)).const_mul 10).sub (((hs _).pow 3).const_mul 1744)).add
      (((hs _).pow 5).const_mul 9600) using 1; norm_num
  have hUv j (hj : j ≤ 4) : valAt U j = u (j * (1 / 4)) 0 := by
    rw [valAt_sampleGrid _ hj, gridNodeX_def, zero_add, hh]
  have hU123 : valAt U 1 = 0 ∧ valAt U 2 = 1 ∧ valAt U 3 = 0 := by
    simp only [hUv 1 (by omega), hUv 2 (by omega), hUv 3 (by omega), u]; norm_num
  have hsq : ContDiff ℝ ∞ (fun x : ℝ ↦ (x - 1 / 2) ^ 2) := (contDiff_id.sub contDiff_const).pow 2
  refine ⟨fun _ _ ↦ ⟨by dsimp [u]; norm_num, by dsimp [u]; norm_num⟩, fun _ ↦
    ((contDiff_const.mul (contDiff_const.sub hsq)).mul (contDiff_const.sub hsq)).mul
      (contDiff_const.add (contDiff_const.mul hsq)), fun _ ↦ contDiff_const, ?_, ?_, ?_⟩
  · rw [hasHomogeneousTwoLayerBC_iff]; exact ⟨by simp only [hUv 0 (by omega), u]; norm_num,
      hU123.1, by simpa using hU123.2.2, by simp only [hUv 4 (by omega), u]; norm_num⟩
  · have hL : continuousAdvDiffOp u (1 / 2) 0 = 10 := by
      rw [continuousAdvDiffOp_def, hd2.deriv, (hd1 (1 / 2)).deriv]; norm_num
    have hnode : gridNodeX 0 h 2 = 1 / 2 := by rw [gridNodeX_def, hh]; norm_num
    rw [gridInner_def, show (4 - 2 : ℕ) = 2 by omega, Finset.Icc_self, Finset.sum_singleton,
      valAt_sampleGrid _ (by omega), hnode, hL, hU123.2.1, hh]; norm_num
  · rw [gridGradNormSq_four_eq, hU123.1, hU123.2.1, hU123.2.2, hh]; norm_num

end DiscreteCoercivityAndCounterexamples

/-! ### 5. Resolvent Contraction, Matrix Invertibility, and Unique Solvability -/
section ResolventAndSolvability

/-- Energy bound for implicit equations `(1 + d_j) w_j - c (L_h w)_j = r_j` with `d_j ≥ 0`. -/
theorem gridNormSq_add_mul_le_of_implicit_advDiff {M : ℕ} {h c : ℝ} (hh : 0 ≤ h) (d : ℕ → ℝ)
    (hd : ∀ j ∈ Finset.Icc 2 (M - 2), 0 ≤ d j) {w r : Fin (M + 1) → ℝ} (heq : ∀ j, 2 ≤ j →
      j ≤ M - 2 → (1 + d j) * valAt w j - c * valAt (discreteAdvDiffOp h w) j = valAt r j) :
    gridNormSq h w + c * gridInner h (-discreteAdvDiffOp h w) w ≤ gridNorm h r * gridNorm h w := by
  refine le_trans ?_ (gridInner_le_mul_gridNorm hh r w)
  rw [gridNormSq_def, gridInner_def, gridInner_neg_left, gridInner_def, gridInner_def, ← mul_neg,
    mul_comm c (h * _), mul_assoc, ← mul_add]; refine mul_le_mul_of_nonneg_left ?_ hh
  rw [← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj ↦ ?_; simp only [Finset.mem_Icc] at hj
  nlinarith [show valAt w j * valAt w j + -(valAt (discreteAdvDiffOp h w) j * valAt w j) * c +
      d j * (valAt w j * valAt w j) = valAt r j * valAt w j by rw [← heq j hj.1 hj.2]; ring,
    mul_nonneg (hd j (Finset.mem_Icc.mpr hj)) (mul_self_nonneg (valAt w j))]

/-- Contraction estimate `‖w‖_2 ≤ ‖r‖_2` for `(1 + d_j) w_j - c (L_h w)_j = r_j` (`c, d_j ≥ 0`). -/
theorem gridNorm_le_of_implicit_advDiff {M : ℕ} {h c : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ c) (d : ℕ → ℝ)
    (hd : ∀ j ∈ Finset.Icc 2 (M - 2), 0 ≤ d j) {w r : Fin (M + 1) → ℝ}
    (hw : HasHomogeneousTwoLayerBC w) (heq : ∀ j, 2 ≤ j → j ≤ M - 2 →
      (1 + d j) * valAt w j - c * valAt (discreteAdvDiffOp h w) j = valAt r j) :
    gridNorm h w ≤ gridNorm h r := by
  have he := gridNormSq_add_mul_le_of_implicit_advDiff hh d hd heq
  have hcoerc : 0 ≤ c * gridInner h (-discreteAdvDiffOp h w) w := mul_nonneg hc
    ((gridGradNormSq_nonneg hh w).trans (gridGradNormSq_le_gridInner_neg_discreteAdvDiffOp hh hw))
  have hsq : gridNorm h w * gridNorm h w ≤ gridNorm h r * gridNorm h w := by
    rw [← sq, sq_gridNorm hh w]; linarith
  rcases (gridNorm_nonneg h w).eq_or_lt with hw0 | hw_pos
  · exact hw0 ▸ gridNorm_nonneg h r
  · exact le_of_mul_le_mul_right hsq hw_pos

/-- Contraction bound for implicit-explicit step `w - c₁ L_h w = v + c₂ L_h v + g`. -/
theorem gridNorm_le_of_implicit_explicit_advDiff {M : ℕ} {h c₁ c₂ : ℝ} (hh : 0 ≤ h)
    (hc₁ : 0 < c₁) {w v g : Fin (M + 1) → ℝ} (hw : HasHomogeneousTwoLayerBC w)
    (hv : HasHomogeneousTwoLayerBC v) (heq : ∀ j, 2 ≤ j → j ≤ M - 2 → valAt w j - c₁ *
      valAt (discreteAdvDiffOp h w) j = valAt v j + c₂ * valAt (discreteAdvDiffOp h v) j +
      valAt g j) : gridNorm h w ≤ (|c₂ / c₁| + |1 + c₂ / c₁|) * gridNorm h v + gridNorm h g := by
  let γ := c₂ / c₁; let z := w + γ • v; let r := (1 + γ) • v + g
  have hz_eq j (hj2 : 2 ≤ j) (hjM : j ≤ M - 2) :
      (1 + (0 : ℝ)) * valAt z j - c₁ * valAt (discreteAdvDiffOp h z) j = valAt r j := by
    simp only [z, r, add_zero, one_mul, discreteAdvDiffOp_add, discreteAdvDiffOp_smul, valAt_add,
      valAt_smul, mul_add]
    rw [← mul_assoc c₁ γ, mul_div_cancel₀ c₂ hc₁.ne']; linarith [heq j hj2 hjM]
  have hz_le := gridNorm_le_of_implicit_advDiff hh hc₁.le (fun _ ↦ 0) (fun _ _ ↦ le_rfl)
    (hw.add (hv.smul γ)) hz_eq
  have hr_le : gridNorm h r ≤ |1 + γ| * gridNorm h v + gridNorm h g := by
    simpa only [r, gridNorm_smul] using gridNorm_add_le hh ((1 + γ) • v) g
  have hw_le := gridNorm_add_le hh z ((-γ) • v)
  rw [show z + (-γ) • v = w by ext; simp [z], gridNorm_smul, abs_neg] at hw_le; linarith

private def padZeroTwoLayer {M : ℕ} (x : Fin (M - 3) → ℝ) : Fin (M + 1) → ℝ :=
  fun j ↦ if hj : 2 ≤ j.1 ∧ j.1 ≤ M - 2 then x ⟨j.1 - 2, by omega⟩ else 0
private lemma hasHomogeneousTwoLayerBC_padZeroTwoLayer {M : ℕ} (x : Fin (M - 3) → ℝ) :
    HasHomogeneousTwoLayerBC (padZeroTwoLayer x) := by
  have h0 j (hj : ¬(2 ≤ j ∧ j ≤ M - 2)) : valAt (padZeroTwoLayer x) j = 0 := by
    by_cases hM : j ≤ M; · rw [valAt_of_le _ hM]; simp [padZeroTwoLayer, hj]
    exact valAt_of_gt _ (by omega)
  rw [hasHomogeneousTwoLayerBC_iff]
  exact ⟨h0 0 (by omega), h0 1 (by omega), h0 (M - 1) (by omega), h0 M (by omega)⟩
private lemma valAt_padZeroTwoLayer_add_two {M : ℕ} (x : Fin (M - 3) → ℝ) (i : Fin (M - 3)) :
    valAt (padZeroTwoLayer x) (i.1 + 2) = x i := by
  have hi := i.isLt; rw [valAt_of_le _ (by omega : i.1 + 2 ≤ M)]
  simp only [padZeroTwoLayer, show 2 ≤ i.1 + 2 ∧ i.1 + 2 ≤ M - 2 by omega]; rfl
private lemma implicit_step_eq {M : ℕ} {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c) (d : ℕ → ℝ)
    (hd : ∀ j ∈ Finset.Icc 2 (M - 2), 0 ≤ d j) {U V : Fin (M + 1) → ℝ}
    (h0 : valAt V 0 = valAt U 0) (h1 : valAt V 1 = valAt U 1) (hM1 : valAt V (M - 1) =
      valAt U (M - 1)) (hM : valAt V M = valAt U M) (heq : ∀ j, 2 ≤ j → j ≤ M - 2 →
      (1 + d j) * valAt V j - c * valAt (discreteAdvDiffOp h V) j = (1 + d j) * valAt U j - c *
      valAt (discreteAdvDiffOp h U) j) : V = U := by
  have hD : HasHomogeneousTwoLayerBC (V - U) := by
    rw [hasHomogeneousTwoLayerBC_iff]; simp [h0, h1, hM1, hM]
  have hsq : gridNormSq h (V - U) = 0 := by
    rw [← sq_gridNorm hh.le _, le_antisymm ((gridNorm_le_of_implicit_advDiff hh.le hc d hd hD
      fun j hj2 hjM ↦ by rw [valAt_sub, discreteAdvDiffOp_sub, valAt_sub, valAt_zero]
                         linarith [heq j hj2 hjM]).trans_eq (gridNorm_zero h M))
      (gridNorm_nonneg h _), sq, zero_mul]
  rw [gridNormSq_def, gridInner_def, mul_eq_zero] at hsq
  have hall :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ mul_self_nonneg _).mp (hsq.resolve_left hh.ne')
  rw [← sub_eq_zero]; ext j; rw [Pi.zero_apply, ← valAt_fin (V - U) j]
  by_cases hj : j.1 ∈ Finset.Icc 2 (M - 2)
  · exact mul_self_eq_zero.mp (hall j.1 hj)
  · exact valAt_eq_zero_of_not_mem_bc hD hj
private lemma add_diagonal_mulVec_padZeroTwoLayer {M : ℕ} {h c : ℝ}
    (mat : Matrix (Fin (M - 3)) (Fin (M - 3)) ℝ) (hmul : ∀ W : Fin (M + 1) → ℝ,
      HasHomogeneousTwoLayerBC W → ∀ i : Fin (M - 3), (mat *ᵥ fun r : Fin (M - 3) ↦ valAt W
      (r.1 + 2)) i = valAt W (i.1 + 2) - c * valAt (discreteAdvDiffOp h W) (i.1 + 2))
    (d x : Fin (M - 3) → ℝ) (i : Fin (M - 3)) : ((mat + Matrix.diagonal d) *ᵥ x) i =
      (1 + d i) * valAt (padZeroTwoLayer x) (i.1 + 2) - c * valAt (discreteAdvDiffOp h
      (padZeroTwoLayer x)) (i.1 + 2) := by
  rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
  conv_lhs => lhs; rw [(funext (valAt_padZeroTwoLayer_add_two x)).symm,
    hmul _ (hasHomogeneousTwoLayerBC_padZeroTwoLayer x) i]
  rw [valAt_padZeroTwoLayer_add_two x i]; ring
private lemma isUnit_add_diagonal_of_mulVec_eq {M : ℕ} {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (mat : Matrix (Fin (M - 3)) (Fin (M - 3)) ℝ) (hmul : ∀ W : Fin (M + 1) → ℝ,
      HasHomogeneousTwoLayerBC W → ∀ i : Fin (M - 3), (mat *ᵥ fun r : Fin (M - 3) ↦ valAt W
      (r.1 + 2)) i = valAt W (i.1 + 2) - c * valAt (discreteAdvDiffOp h W) (i.1 + 2))
    (d : Fin (M - 3) → ℝ) (hd : ∀ i, 0 ≤ d i) : IsUnit (mat + Matrix.diagonal d) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro x y hxy
  have hsub : (mat + Matrix.diagonal d) *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  let W := padZeroTwoLayer (x - y)
  have hW := (hasHomogeneousTwoLayerBC_iff W).mp (hasHomogeneousTwoLayerBC_padZeroTwoLayer _)
  let df j := if hj : 2 ≤ j ∧ j ≤ M - 2 then d ⟨j - 2, by omega⟩ else 0
  have hW0 : W = 0 := implicit_step_eq hh hc df
    (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; simp [df, hj.1, hj.2, hd])
    (by simp [hW.1]) (by simp [hW.2.1]) (by simp [hW.2.2.1]) (by simp [hW.2.2.2]) fun j hj2 hjM ↦ by
      let i : Fin (M - 3) := ⟨j - 2, by omega⟩
      have hr :=
        (add_diagonal_mulVec_padZeroTwoLayer mat hmul d (x - y) i).symm.trans (congrFun hsub i)
      rw [show df j = d i by simp only [df, i, show 2 ≤ j ∧ j ≤ M - 2 by omega]; rfl]
      rw [show i.1 + 2 = j by dsimp [i]; omega] at hr
      simpa [valAt_zero, discreteAdvDiffOp_zero] using hr
  ext i; rw [← sub_eq_zero, ← Pi.sub_apply, ← valAt_padZeroTwoLayer_add_two (x - y) i]
  exact (congrArg (fun f : Fin (M + 1) → ℝ ↦ valAt f (i.1 + 2)) hW0).trans (valAt_zero M _)

/-- Invertibility of `matrixA₀` for `h > 0`, `k ≥ 0`, `α ≥ 0`. -/
theorem isUnit_matrixA₀ {M : ℕ} {k h α : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hα : 0 ≤ α) :
    IsUnit (matrixA₀ M k h α) := by
  simpa using isUnit_add_diagonal_of_mulVec_eq hh (mul_nonneg hα hk) (matrixA₀ M k h α)
    (fun _ hW i ↦ matrixA₀_mulVec_eq hh.ne' hW i) 0 (fun _ ↦ le_rfl)
/-- Invertibility of `matrixA` for `h > 0`, `k ≥ 0`, `α ≥ -1 / 4`. -/
theorem isUnit_matrixA {M : ℕ} {k h α : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hα : -1 / 4 ≤ α) :
    IsUnit (matrixA M k h α) := by
  simpa using isUnit_add_diagonal_of_mulVec_eq hh (mul_nonneg (by linarith) hk)
    (matrixA M k h α) (fun _ hW i ↦ matrixA_mulVec_eq hh.ne' hW i) 0 (fun _ ↦ le_rfl)

private lemma exists_implicit_step {M : ℕ} (hM : 4 ≤ M) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c)
    (mat : Matrix (Fin (M - 3)) (Fin (M - 3)) ℝ) (hmul : ∀ W : Fin (M + 1) → ℝ,
      HasHomogeneousTwoLayerBC W → ∀ i : Fin (M - 3), (mat *ᵥ fun r : Fin (M - 3) ↦ valAt W
      (r.1 + 2)) i = valAt W (i.1 + 2) - c * valAt (discreteAdvDiffOp h W) (i.1 + 2))
    (d : ℕ → ℝ) (hd : ∀ j ∈ Finset.Icc 2 (M - 2), 0 ≤ d j) (v₀ v₁ vM1 vM : ℝ) (rhs : ℕ → ℝ) :
    ∃ U : Fin (M + 1) → ℝ, valAt U 0 = v₀ ∧ valAt U 1 = v₁ ∧ valAt U (M - 1) = vM1 ∧
      valAt U M = vM ∧ ∀ j, 2 ≤ j → j ≤ M - 2 →
        (1 + d j) * valAt U j - c * valAt (discreteAdvDiffOp h U) j = rhs j := by
  let B : Fin (M + 1) → ℝ := fun j ↦ if j.1 = 0 then v₀ else if j.1 = 1 then v₁
    else if j.1 = M - 1 then vM1 else if j.1 = M then vM else 0
  have hB j (hj : j ≤ M) : valAt B j = if j = 0 then v₀ else if j = 1 then v₁
      else if j = M - 1 then vM1 else if j = M then vM else 0 := valAt_of_le _ hj
  let d' : Fin (M - 3) → ℝ := fun i ↦ d (i.1 + 2)
  obtain ⟨x, hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (isUnit_add_diagonal_of_mulVec_eq hh hc
    mat hmul d' fun i ↦ hd _ (Finset.mem_Icc.mpr (by omega)))
    fun i ↦ rhs (i.1 + 2) + c * valAt (discreteAdvDiffOp h B) (i.1 + 2)
  let W := padZeroTwoLayer x
  have hW := (hasHomogeneousTwoLayerBC_iff W).mp (hasHomogeneousTwoLayerBC_padZeroTwoLayer x)
  refine ⟨W + B, by simp [hW.1, hB 0 (by omega)], by simp [hW.2.1, hB 1 (by omega)],
    by simp [hW.2.2.1, hB (M - 1) (by omega), show M - 1 ≠ 0 by omega, show M - 1 ≠ 1 by omega],
    by simp [hW.2.2.2, hB M le_rfl, show M ≠ 0 by omega, show M ≠ 1 by omega,
      show M ≠ M - 1 by omega], fun j hj2 hjM ↦ ?_⟩
  let i : Fin (M - 3) := ⟨j - 2, by omega⟩
  have hrow := (add_diagonal_mulVec_padZeroTwoLayer mat hmul d' x i).symm.trans (congrFun hx i)
  have hBj : valAt B j = 0 := by simp [hB j (by omega), show j ≠ 0 by omega,
    show j ≠ 1 by omega, show j ≠ M - 1 by omega, show j ≠ M by omega]
  rw [show d' i = d j by dsimp [d', i]; congr 1; omega, show i.1 + 2 = j by dsimp [i]; omega]
    at hrow
  rw [valAt_add, discreteAdvDiffOp_add, valAt_add, hBj, add_zero]; linarith
private def caputoFullTail (k α β : ℝ) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (2 * n + 1), thetaWeightFull k α β n r * ((w (r + 1) - w r) / (k / 2))
private lemma sum_caputo_congr {K M j : ℕ} {k : ℝ} (w : ℕ → ℝ) {U V : ℕ → Fin (M + 1) → ℝ}
    (hUV : ∀ r ≤ K, U r = V r) :
    ∑ r ∈ Finset.range K, w r * ((valAt (U (r + 1)) j - valAt (U r) j) / (k / 2)) =
      ∑ r ∈ Finset.range K, w r * ((valAt (V (r + 1)) j - valAt (V r) j) / (k / 2)) :=
  Finset.sum_congr rfl fun r hr ↦ by
    rw [Finset.mem_range] at hr; rw [hUV r (by omega), hUV (r + 1) (by omega)]
private lemma quarter_mul_discreteCaputoFull (k α β : ℝ) (w : ℕ → ℝ) (n : ℕ) (hk : k ≠ 0) :
    (k / 4) * discreteCaputoFull k α β w n = (k / 4) * caputoFullTail k α β w n +
      (1 / 2) * thetaWeightFull k α β n (2 * n + 1) * (w (2 * n + 2) - w (2 * n + 1)) := by
  rw [discreteCaputoFull_def, Finset.sum_range_succ, mul_add (k / 4)]
  congr 1; field_simp [hk]; ring

/-- Existence and uniqueness of the discrete solution to `IsTwoStepEulerCNSol` given initial,
Dirichlet boundary, and near-boundary data (`U_1`, `U_{M-1}`), under initial-boundary
compatibility and Caputo positivity hypotheses. -/
theorem existsUnique_isTwoStepEulerCNSol {L₀ L T α : ℝ} {M N : ℕ}
    (hL : L₀ < L) (hT : 0 < T) (hM : 4 ≤ M) (hN : 0 < N) (hα : 0 < α)
    (β f : ℝ → ℝ → ℝ) (u₀ g₁ g₂ : ℝ → ℝ) (b₁ b₂ : ℕ → ℝ)
    (hu₀_left : u₀ L₀ = g₁ 0) (hu₀_right : u₀ L = g₂ 0)
    (hβ : ∀ m ≤ 2 * N, ∀ j, 2 ≤ j → j ≤ M - 2 →
      β (gridNodeX L₀ (gridStepX L₀ L M) j) (gridNodeTShift (gridStepT T N) α m) < 2)
    (hcoeff : ∀ n < N, ∀ j, 2 ≤ j → j ≤ M - 2 → 0 ≤ caputoCoeffFull α (β (gridNodeX L₀
      (gridStepX L₀ L M) j) (gridNodeTShift (gridStepT T N) α (2 * n + 2))) n (2 * n + 1)) :
    ∃! U : ℕ → Fin (M + 1) → ℝ,
      IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U ∧
      (∀ m, 1 ≤ m → m ≤ 2 * N → valAt (U m) 1 = b₁ m ∧ valAt (U m) (M - 1) = b₂ m) ∧
      (∀ m, 2 * N < m → U m = 0) := by
  let h := gridStepX L₀ L M; let k := gridStepT T N
  have hh : 0 < h := gridStepX_pos hL (by omega); have hk : 0 < k := gridStepT_pos hT hN
  have hc0 : 0 ≤ α * k := mul_nonneg hα.le hk.le
  have hc2 : 0 ≤ (1 + 4 * α) / 4 * k := mul_nonneg (by linarith) hk.le
  let xb j m := β (gridNodeX L₀ h j) (gridNodeTShift k α m)
  let xf j m := f (gridNodeX L₀ h j) (gridNodeTShift k α m)
  let BCs m (Z : Fin (M + 1) → ℝ) := valAt Z 0 = g₁ (gridNodeHalfT k m) ∧ valAt Z 1 = b₁ m ∧
    valAt Z (M - 1) = b₂ m ∧ valAt Z M = g₂ (gridNodeHalfT k m)
  let d₀ j := 2 * α * thetaWeightInitAlpha k α (xb j 0)
  have hd₀ j (hj : j ∈ Finset.Icc 2 (M - 2)) : 0 ≤ d₀ j := by
    rw [Finset.mem_Icc] at hj; dsimp only [d₀]; rw [thetaWeightInitAlpha_def]
    exact mul_nonneg (by positivity) (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hk _).le
      (Real.Gamma_pos_of_pos (sub_pos.mpr (hβ 0 (Nat.zero_le _) j hj.1 hj.2))).le)
      (mul_nonneg (by norm_num) (Real.rpow_pos_of_pos hα _).le))
  let d₂ n j := (1 / 2) * thetaWeightFull k α (xb j (2 * n + 2)) n (2 * n + 1)
  let d₂' n j := if hn : n < N then d₂ n j else 0
  have hd₂' n j (hj : j ∈ Finset.Icc 2 (M - 2)) : 0 ≤ d₂' n j := by
    by_cases hn : n < N
    · rw [Finset.mem_Icc] at hj
      simpa only [d₂', dite_eq_left_of_eq_true (eq_true hn), d₂, thetaWeightFull_def] using
        mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos hk _).le
          (Real.Gamma_pos_of_pos (sub_pos.mpr (hβ (2 * n + 2) (by omega) j hj.1 hj.2))).le)
          (hcoeff n hn j hj.1 hj.2))
    · simp [d₂', hn]
  let ex0 d hd m rhs := exists_implicit_step hM hh hc0 (matrixA₀ M k h α)
    (fun _ hW i ↦ matrixA₀_mulVec_eq hh.ne' hW i) d hd
    (g₁ (gridNodeHalfT k m)) (b₁ m) (b₂ m) (g₂ (gridNodeHalfT k m)) rhs
  let ex2 n m rhs := exists_implicit_step hM hh hc2 (matrixA M k h α)
    (fun _ hW i ↦ matrixA_mulVec_eq hh.ne' hW i) (d₂' n) (hd₂' n)
    (g₁ (gridNodeHalfT k m)) (b₁ m) (b₂ m) (g₂ (gridNodeHalfT k m)) rhs
  let rhs0 (up : Fin (M + 1) → ℝ) j := (1 + d₀ j) * valAt up j +
    (1 / 2 - α) * k * valAt (discreteAdvDiffOp h up) j + (k / 2) * xf j 0
  let rhs1 n (H : ℕ → Fin (M + 1) → ℝ) j := valAt (H (2 * n)) j - (k / 2) * discreteCaputoFull
    k α (xb j (2 * n)) (fun r ↦ valAt (H r) j) (n - 1) +
    (1 / 2 - α) * k * valAt (discreteAdvDiffOp h (H (2 * n))) j + (k / 2) * xf j (2 * n)
  let rhs2 n (H : ℕ → Fin (M + 1) → ℝ) j := (1 + d₂ n j) * valAt (H (2 * n + 1)) j - (k / 4) *
    (caputoFullTail k α (xb j (2 * n + 2)) (fun r ↦ valAt (H r) j) n +
      discreteCaputoHalfRepaired k α (xb j (2 * n + 1)) (fun r ↦ valAt (H r) j) n) +
    ((1 - 4 * α) / 4) * k * valAt (discreteAdvDiffOp h (H (2 * n + 1))) j +
    (k / 4) * (xf j (2 * n + 2) + xf j (2 * n + 1))
  let step : ∀ m : ℕ, (∀ r < m, Fin (M + 1) → ℝ) → Fin (M + 1) → ℝ := fun m prev ↦
    let H r := if hr : r < m then prev r hr else 0
    match m with
    | 0 => fun j ↦ u₀ (gridNodeX L₀ h j.1)
    | 1 => (ex0 d₀ hd₀ 1 (rhs0 (H 0))).choose
    | r + 2 => if 2 * N < r + 2 then 0
      else if r % 2 = 1 then
        (ex0 (fun _ ↦ 0) (fun _ _ ↦ le_rfl) (r + 2) (rhs1 (r / 2 + 1) H)).choose
      else (ex2 (r / 2) (r + 2) (rhs2 (r / 2) H)).choose
  let U := Nat.lt_wfRel.wf.fix step
  have hU_fix m : U m = step m (fun r _ ↦ U r) := WellFounded.fix_eq _ step m
  have hU0 : U 0 = fun j ↦ u₀ (gridNodeX L₀ h j.1) := hU_fix 0
  have hU_gt m (hm : 2 * N < m) : U m = 0 := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    rw [hU_fix (r + 2)]; dsimp only [step]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
  have hs0 : BCs 1 (U 1) ∧ ∀ j, 2 ≤ j → j ≤ M - 2 →
      (1 + d₀ j) * valAt (U 1) j - (α * k) * valAt (discreteAdvDiffOp h (U 1)) j = rhs0 (U 0) j :=
    by have hsp := (show U 1 = (ex0 d₀ hd₀ 1 (rhs0 (if hr : 0 < 1 then U 0 else 0))).choose by
         rw [hU_fix 1]) ▸ (ex0 d₀ hd₀ 1 (rhs0 (if hr : 0 < 1 then U 0 else 0))).choose_spec
       simp only [dite_eq_left_of_eq_true (eq_true Nat.one_pos)] at hsp
       exact ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩, hsp.2.2.2.2⟩
  have hs1 n (hn1 : 1 ≤ n) (hnN : n < N) : let m := 2 * n + 1; BCs m (U m) ∧ ∀ j, 2 ≤ j →
      j ≤ M - 2 → valAt (U m) j - (α * k) * valAt (discreteAdvDiffOp h (U m)) j = rhs1 n U j := by
    intro m; obtain ⟨r, hr⟩ : ∃ r, m = r + 2 := ⟨2 * n - 1, by omega⟩
    let H q := if hq : q < m then U q else 0
    have hsp := (show U m = (ex0 (fun _ ↦ 0) (fun _ _ ↦ le_rfl) m (rhs1 n H)).choose by
      rw [hr, hU_fix (r + 2)]; dsimp only [step]
      rw [ite_eq_right_iff.mpr (fun _ ↦ by omega),
        ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        show r / 2 + 1 = n by omega, ← hr]) ▸
      (ex0 (fun _ ↦ 0) (fun _ _ ↦ le_rfl) m (rhs1 n H)).choose_spec
    have hH q (hq : q < m) : H q = U q := dite_eq_left_of_eq_true (eq_true hq)
    refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩, fun j hj2 hjM ↦ ?_⟩
    have heq := hsp.2.2.2.2 j hj2 hjM; simp only [add_zero, one_mul] at heq; rw [heq]
    dsimp only [rhs1]; simp only [discreteCaputoFull_def]
    rw [hH (2 * n) (by omega), sum_caputo_congr (K := 2 * (n - 1) + 2) _ fun q hq ↦ hH q (by omega)]
  have hs2 n (hnN : n < N) : let m := 2 * n + 2; BCs m (U m) ∧ ∀ j, 2 ≤ j → j ≤ M - 2 →
      (1 + d₂ n j) * valAt (U m) j - (((1 + 4 * α) / 4) * k) * valAt (discreteAdvDiffOp h (U m)) j
        = rhs2 n U j := by
    intro m; let H q := if hq : q < m then U q else 0
    have hsp := (show U m = (ex2 n m (rhs2 n H)).choose by
      rw [hU_fix (2 * n + 2)]; dsimp only [step]
      rw [ite_eq_right_iff.mpr (fun _ ↦ by omega), ite_eq_right_iff.mpr (fun _ ↦ by omega),
        show 2 * n / 2 = n by omega]) ▸ (ex2 n m (rhs2 n H)).choose_spec
    have hH q (hq : q < m) : H q = U q := dite_eq_left_of_eq_true (eq_true hq)
    refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1⟩, fun j hj2 hjM ↦ ?_⟩
    have heq := hsp.2.2.2.2 j hj2 hjM
    rw [show d₂' n j = d₂ n j from dite_eq_left_of_eq_true (eq_true hnN)] at heq
    rw [heq]; dsimp only [rhs2]; simp only [caputoFullTail, discreteCaputoHalfRepaired_def]
    rw [hH (2 * n + 1) (by omega), sum_caputo_congr (K := 2 * n + 1) _ fun q hq ↦ hH q (by omega),
      sum_caputo_congr (K := 2 * n + 1) _ fun q hq ↦ hH q (by omega)]
  have hU_bc1 m (hm1 : 1 ≤ m) (hm2N : m ≤ 2 * N) : BCs m (U m) := by
    rcases eq_or_ne m 1 with rfl | _; · exact hs0.1
    rcases Nat.mod_two_eq_zero_or_one m with _ | _
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 2 := ⟨(m - 2) / 2, by omega⟩; exact (hs2 n (by omega)).1
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨(m - 1) / 2, by omega⟩
      exact (hs1 n (by omega) (by omega)).1
  have hcancel j (Z₀ Z₁ : Fin (M + 1) → ℝ) (hj : j ≤ M) :
      α * k * thetaWeightInitAlpha k α (xb j 0) * valAt (halfStepTimeDiff k Z₀ Z₁) j =
        d₀ j * (valAt Z₁ j - valAt Z₀ j) := by
    rw [valAt_halfStepTimeDiff k Z₀ Z₁ hj]; dsimp only [d₀]; field_simp [hk.ne']
  have hU_sol : IsTwoStepEulerCNSol L₀ L T M N α β f u₀ g₁ g₂ U := by
    rw [isTwoStepEulerCNSol_iff]; refine ⟨fun _ ↦ by rw [hU0], fun m hm ↦ ?_, ?_, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm1
      · rw [valAt_of_le _ (Nat.zero_le M), valAt_of_le _ le_rfl, hU0]; dsimp only
        rw [gridNodeX_zero, gridNodeX_last (by omega), gridNodeHalfT_zero]
        exact ⟨hu₀_left, hu₀_right⟩
      · exact ⟨(hU_bc1 m hm1 hm).1, (hU_bc1 m hm1 hm).2.2.2⟩
    · intro _ j hj2 hjM; rw [hcancel j (U 0) (U 1) (by omega)]
      have hs := hs0.2 j hj2 hjM; dsimp only [rhs0] at hs; linarith [hs]
    · intro n hn1 hnN j hj2 hjM; exact (hs1 n hn1 hnN).2 j hj2 hjM
    · intro n hnN j hj2 hjM; have hs := (hs2 n hnN).2 j hj2 hjM; dsimp only [rhs2] at hs
      change _ = _; rw [mul_add (k / 4), quarter_mul_discreteCaputoFull k α (xb j (2 * n + 2))
        (fun m ↦ valAt (U m) j) n hk.ne']; dsimp only [d₂] at hs ⊢; linarith
  refine ⟨U, ⟨hU_sol, fun m hm1 hm2N ↦ ⟨(hU_bc1 m hm1 hm2N).2.1, (hU_bc1 m hm1 hm2N).2.2.1⟩,
    hU_gt⟩, fun V ⟨hV_sol, hV_b, hV_gt⟩ ↦ funext fun m ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm1; · ext j; rw [hV_sol.ic j, hU_sol.ic j]
    by_cases hm2N : 2 * N < m; · rw [hV_gt m hm2N, hU_gt m hm2N]
    have hbc (hm : m ≤ 2 * N) {c : ℝ} (hc : 0 ≤ c) d (hd : ∀ j ∈ Finset.Icc 2 (M - 2), 0 ≤ d j)
        (heq : ∀ j, 2 ≤ j → j ≤ M - 2 → (1 + d j) * valAt (V m) j - c * valAt (discreteAdvDiffOp
          h (V m)) j = (1 + d j) * valAt (U m) j - c * valAt (discreteAdvDiffOp h (U m)) j) :
        V m = U m :=
      let hVb := hV_sol.bc hm; let hUb := hU_sol.bc hm; let hVb1 := hV_b m hm1 hm
      let hUb1 := hU_bc1 m hm1 hm
      implicit_step_eq hh hc d hd (by rw [hVb.1, hUb.1]) (by rw [hVb1.1, hUb1.2.1])
        (by rw [hVb1.2, hUb1.2.2.1]) (by rw [hVb.2, hUb.2]) heq
    rcases eq_or_ne m 1 with rfl | _
    · refine hbc (by omega) hc0 d₀ hd₀ fun j hj2 hjM ↦ ?_
      have hV0 := hV_sol.step0 hN hj2 hjM; have hU0' := hU_sol.step0 hN hj2 hjM
      dsimp only at hV0 hU0'; rw [hcancel j (V 0) (V 1) (by omega), ih 0 Nat.one_pos] at hV0
      rw [hcancel j (U 0) (U 1) (by omega)] at hU0'; linarith
    rcases Nat.mod_two_eq_zero_or_one m with _ | _
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 2 := ⟨(m - 2) / 2, by omega⟩
      refine hbc (by omega) hc2 (fun j ↦ d₂' n j) (hd₂' n) fun j hj2 hjM ↦ ?_
      rw [show d₂' n j = d₂ n j from dite_eq_left_of_eq_true (eq_true (by omega))]
      have hV2 := hV_sol.step2 (by omega : n < N) hj2 hjM
      have hU2 := hU_sol.step2 (by omega : n < N) hj2 hjM; dsimp only at hV2 hU2
      rw [mul_add (k / 4), quarter_mul_discreteCaputoFull k α (xb j (2 * n + 2)) _ n hk.ne']
        at hV2 hU2
      simp only [caputoFullTail, discreteCaputoHalfRepaired_def] at hV2 hU2
      rw [sum_caputo_congr (K := 2 * n + 1) _ (fun r hr ↦ ih r (by omega)),
        sum_caputo_congr (K := 2 * n + 1) _ (fun r hr ↦ ih r (by omega)),
        ih (2 * n + 1) (by omega)] at hV2
      dsimp only [d₂] at hV2 hU2 ⊢; linarith
    · obtain ⟨n, rfl⟩ : ∃ n, m = 2 * n + 1 := ⟨(m - 1) / 2, by omega⟩
      refine hbc (by omega) hc0 (fun _ ↦ 0) (fun _ _ ↦ le_rfl) fun j hj2 hjM ↦ ?_
      have hV1 := hV_sol.step1 (by omega : 1 ≤ n) (by omega : n < N) hj2 hjM
      have hU1 := hU_sol.step1 (by omega : 1 ≤ n) (by omega : n < N) hj2 hjM; dsimp only at hV1 hU1
      simp only [discreteCaputoFull_def] at hV1 hU1
      rw [ih (2 * n) (by omega), sum_caputo_congr (K := 2 * (n - 1) + 2) _ fun r hr ↦
        ih r (by omega)] at hV1
      simp only [add_zero, one_mul]; linarith

end ResolventAndSolvability
end
end Papers.arxiv_2205_05077
