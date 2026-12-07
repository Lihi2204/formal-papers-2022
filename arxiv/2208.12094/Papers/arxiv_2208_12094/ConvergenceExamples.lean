module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v2, 2023-04-19),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2208_12094.Algorithm
public import Papers.arxiv_2208_12094.Examples
import Papers.arxiv_2208_12094.KKTConvergence
import Papers.arxiv_2208_12094.QuasiStationary

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Numerical Benchmark Problems and Concrete Convergence Witnesses

Formalization of the numerical benchmark problems from Manuel Berkemeier and Sebastian Peitz,
*Multi-Objective Trust-Region Filter Method for Nonlinear Constraints using Inexact Gradients*
(`arXiv:2208.12094v2`), together with concrete intended-domain witnesses verifying the joint
consistency and non-vacuity of the algorithm execution structures, standing assumptions, and main
convergence theorems under standard Lean axioms:

1. **Pareto critical set of `twoParabolasProblem`**: explicit parameterization and verification of
   both components of the Pareto critical set `𝒫_c`, namely the interior vertical segment
   `{[2, s]ᵀ : s ∈ [-1, 1]}` and the active unit-circle boundary arc
   `{[cos t, sin t]ᵀ : t ∈ [π - arctan(1/2), π + arctan(1/2)]}` (`cos t ≤ -2 / √5`).
2. **Non-convex test problem `W3`**: exact formalization of the
   three-variable, two-objective, two-inequality benchmark `mw3Problem` with helper functions
   `mw3D` and `mw3L`, algebraic objective identities, and a concrete strictly feasible witness.
3. **Intended-domain joint non-vacuity witnesses on `twoParabolasProblem`**:
   - `witnessConstants` and `witnessRun`: a non-degenerate `TrustRegionFilterRun` with strictly
     distinct iterates `x_k = (2 + 2^{-(k+2)}, 0)` converging to `(2, 0)`, satisfying all
     standing smoothness, compactness, norm-equivalence, full-linearity, Hessian-bound,
     normal-step, and sufficient-decrease assumptions jointly, and instantiating both
     `kkt_of_inexact_quasiStationary_limit` and `quasiStationary_of_successful_restoration`.
   - `witnessInfiniteCrit`: a concrete `CriticalityRoutineInfinite` trace at `(2, 0)` with
     geometrically shrinking radii `δ_j = (1/2)^j * (1/4)`, instantiating
     `quasiStationary_of_infiniteCrit` and `quasiStationary_of_successful_restoration`.

## Main declarations

- `Papers.arxiv_2208_12094.twoParabolasLinePoint`,
  `Papers.arxiv_2208_12094.twoParabolasProblem_isMultiobjectiveKKT_line`,
  `Papers.arxiv_2208_12094.twoParabolasArcPoint`,
  `Papers.arxiv_2208_12094.twoParabolasProblem_isMultiobjectiveKKT_arc`,
  `Papers.arxiv_2208_12094.twoParabolasProblem_isMultiobjectiveKKT_arc_Icc`,
  `Papers.arxiv_2208_12094.twoParabolasCriticalSet`,
  `Papers.arxiv_2208_12094.twoParabolasProblem_isParetoCritical_iff_mem_criticalSet`.
- `Papers.arxiv_2208_12094.mw3D`, `Papers.arxiv_2208_12094.mw3L`,
  `Papers.arxiv_2208_12094.mw3Problem`, `Papers.arxiv_2208_12094.one_le_mw3D`,
  `Papers.arxiv_2208_12094.mw3Problem_obj_one_eq`,
  `Papers.arxiv_2208_12094.mw3Problem_obj_sum`,
  `Papers.arxiv_2208_12094.mw3L_eq_sqrt_two_mul_obj_sub`,
  `Papers.arxiv_2208_12094.mw3Problem_feasible_witness`.
- `Papers.arxiv_2208_12094.witnessConstants`, `Papers.arxiv_2208_12094.witnessRun`,
  `Papers.arxiv_2208_12094.witnessRun_all_assumptions`,
  `Papers.arxiv_2208_12094.witnessInfiniteCrit`,
  `Papers.arxiv_2208_12094.witnessInfiniteCrit_properties`,
  `Papers.arxiv_2208_12094.witnessRun_quasiStationary_and_kkt`,
  `Papers.arxiv_2208_12094.witnessInfiniteCrit_quasiStationary_and_kkt`,
  `Papers.arxiv_2208_12094.witnessRun_algorithmic_kkt`.

## Source correspondence

Anchored to (`arXiv:2208.12094v2`):
`multiobjective_trust_region_filter_method_for_nonlinear_constraints_using_inexact_gradients.tex`

- Constrained two-parabolas problem (Section 6.1, `.tex:4271-4404`, Pareto critical set `𝒫_c`):
  `twoParabolasLinePoint`, `twoParabolasProblem_isMultiobjectiveKKT_line`,
  `twoParabolasArcPoint`, `twoParabolasProblem_isMultiobjectiveKKT_arc`,
  `twoParabolasProblem_isMultiobjectiveKKT_arc_Icc`, `twoParabolasCriticalSet`,
  `twoParabolasProblem_isParetoCritical_iff_mem_criticalSet`.
- Non-convex test problem `W3` (Section 6.2, `.tex:4406-4480`): `mw3D`, `mw3L`, `mw3Problem`,
  `one_le_mw3D`, `mw3Problem_obj_one_eq`, `mw3Problem_obj_sum`, `mw3L_eq_sqrt_two_mul_obj_sub`,
  `mw3Problem_feasible_witness`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Gradient InnerProductSpace Topology

namespace Papers.arxiv_2208_12094

/-! ### 1. Pareto Critical Set of `twoParabolasProblem` -/

section TwoParabolasCriticalSet

/-- Point `(2, s)` on the interior vertical line component of the Pareto critical set of
`twoParabolasProblem`. -/
def twoParabolasLinePoint (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2, s]

/-- Unfolding equation for `twoParabolasLinePoint`. -/
theorem twoParabolasLinePoint_def (s : ℝ) :
    twoParabolasLinePoint s = WithLp.toLp 2 ![2, s] := by rfl

/-- First coordinate of `twoParabolasLinePoint s`. -/
@[simp, grind =]
theorem twoParabolasLinePoint_apply_zero (s : ℝ) :
    twoParabolasLinePoint s 0 = 2 := by rfl

/-- Second coordinate of `twoParabolasLinePoint s`. -/
@[simp, grind =]
theorem twoParabolasLinePoint_apply_one (s : ℝ) :
    twoParabolasLinePoint s 1 = s := by rfl

/-- Point `(cos t, sin t)` on the unit-circle boundary arc component of the Pareto critical set of
`twoParabolasProblem`. -/
noncomputable def twoParabolasArcPoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- Unfolding equation for `twoParabolasArcPoint`. -/
theorem twoParabolasArcPoint_def (t : ℝ) :
    twoParabolasArcPoint t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by rfl

/-- First coordinate of `twoParabolasArcPoint t`. -/
@[simp, grind =]
theorem twoParabolasArcPoint_apply_zero (t : ℝ) :
    twoParabolasArcPoint t 0 = Real.cos t := by rfl

/-- Second coordinate of `twoParabolasArcPoint t`. -/
@[simp, grind =]
theorem twoParabolasArcPoint_apply_one (t : ℝ) :
    twoParabolasArcPoint t 1 = Real.sin t := by rfl

/-- The two-component Pareto critical set `𝒫_c` of `twoParabolasProblem`, equal to the union of
`{[2, s]ᵀ : s ∈ [-1, 1]}` and `{[cos t, sin t]ᵀ : t ∈ [π - arctan(1/2), π + arctan(1/2)]}`. -/
noncomputable def twoParabolasCriticalSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  (twoParabolasLinePoint '' Set.Icc (-1 : ℝ) 1) ∪
    (twoParabolasArcPoint ''
      Set.Icc (Real.pi - Real.arctan (1 / 2)) (Real.pi + Real.arctan (1 / 2)))

/-- Unfolding equation for `twoParabolasCriticalSet`. -/
theorem twoParabolasCriticalSet_def :
    twoParabolasCriticalSet =
      (twoParabolasLinePoint '' Set.Icc (-1 : ℝ) 1) ∪
        (twoParabolasArcPoint ''
          Set.Icc (Real.pi - Real.arctan (1 / 2)) (Real.pi + Real.arctan (1 / 2))) := by rfl

private lemma twoParabolasProblem_hasMFCQ (x : EuclideanSpace ℝ (Fin 2)) :
    twoParabolasProblem.HasMFCQ x := by
  rw [twoParabolasProblem.hasMFCQ_iff]
  by_cases hact : (0 : Fin 1) ∈ twoParabolasProblem.activeSet x
  · refine ⟨linearIndependent_empty_type, x, fun i ↦ Fin.elim0 i, fun j _ ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    have hcir : x 0 ^ 2 + x 1 ^ 2 = 1 := by
      have h0 : 1 - x 0 ^ 2 - x 1 ^ 2 = 0 := by
        rw [← twoParabolasProblem_ineqCon_zero x]
        exact (twoParabolasProblem.mem_activeSet_iff).mp hact
      linarith
    rw [gradient_twoParabolasProblem_ineqCon, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    nlinarith
  · refine ⟨linearIndependent_empty_type, 0, fun i ↦ Fin.elim0 i, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact False.elim (hact hj)

/-- Every point `twoParabolasLinePoint s` with `s ∈ [-1, 1]` is a multi-objective KKT point of
`twoParabolasProblem` and satisfies MFCQ. -/
theorem twoParabolasProblem_isMultiobjectiveKKT_line {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    twoParabolasProblem.IsMultiobjectiveKKT (twoParabolasLinePoint s) ∧
      twoParabolasProblem.HasMFCQ (twoParabolasLinePoint s) := by
  have hfeas : twoParabolasProblem.IsFeasible (twoParabolasLinePoint s) := by
    rw [twoParabolasProblem.isFeasible_iff]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [twoParabolasProblem_ineqCon_zero, twoParabolasLinePoint_apply_zero,
      twoParabolasLinePoint_apply_one]
    nlinarith [sq_nonneg s]
  have hx_mem : twoParabolasLinePoint s ∈ twoParabolasProblem.feasibleSet :=
    (MultiobjectiveProblem.mem_feasibleSet_iff _).mpr hfeas
  refine ⟨(twoParabolasProblem.isMultiobjectiveKKT_iff _).mpr
    ⟨hfeas,
      fun l ↦ twoParabolasProblem_assSmoothOn.differentiableAt_obj hx_mem l,
      fun i ↦ Fin.elim0 i,
      fun j ↦ twoParabolasProblem_assSmoothOn.differentiableAt_ineqCon hx_mem j,
      ![(1 + s) / 2, (1 - s) / 2], Fin.elim0, ![0],
      fun l ↦ by fin_cases l <;> simp <;> linarith [hs.1, hs.2],
      by simp [Fin.sum_univ_two]; ring,
      fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; norm_num,
      fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp, ?_⟩,
    twoParabolasProblem_hasMFCQ (twoParabolasLinePoint s)⟩
  ext k
  fin_cases k
  · simp [twoParabolasLinePoint_def, Fin.sum_univ_two, gradient_twoParabolasProblem_obj_zero,
      gradient_twoParabolasProblem_obj_one]
  · simp [twoParabolasLinePoint_def, Fin.sum_univ_two, gradient_twoParabolasProblem_obj_zero,
      gradient_twoParabolasProblem_obj_one]
    ring

/-- Every point `twoParabolasArcPoint t` on the unit circle with `cos t ≤ -2 / √5` is a
multi-objective KKT point of `twoParabolasProblem` and satisfies MFCQ. -/
theorem twoParabolasProblem_isMultiobjectiveKKT_arc {t : ℝ}
    (ht : Real.cos t ≤ -2 / Real.sqrt 5) :
    twoParabolasProblem.IsMultiobjectiveKKT (twoParabolasArcPoint t) ∧
      twoParabolasProblem.HasMFCQ (twoParabolasArcPoint t) := by
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hcos_neg : Real.cos t < 0 :=
    lt_of_le_of_lt ht (div_neg_of_neg_of_pos (by norm_num) hsqrt5_pos)
  have hcos_ne : Real.cos t ≠ 0 := hcos_neg.ne
  have hcos_sq : 4 / 5 ≤ Real.cos t ^ 2 := by
    have hle : 2 / Real.sqrt 5 ≤ -Real.cos t := by
      have hneg := neg_le_neg ht; rwa [neg_div, neg_neg] at hneg
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rw [div_pow, Real.sq_sqrt (by norm_num), neg_sq] at hsq
    linarith
  have hsin_abs : |Real.sin t| ≤ -(1 / 2) * Real.cos t := by
    have hsin_sq : Real.sin t ^ 2 ≤ (-(1 / 2) * Real.cos t) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    have habs := sq_le_sq.mp hsin_sq
    rwa [abs_of_nonneg (by linarith : 0 ≤ -(1 / 2) * Real.cos t)] at habs
  have htan_bounds : -1 ≤ 2 * (Real.sin t / Real.cos t) ∧ 2 * (Real.sin t / Real.cos t) ≤ 1 := by
    refine abs_le.mp ?_
    rw [← mul_div_assoc, abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_neg hcos_neg,
      div_le_iff₀ (neg_pos.mpr hcos_neg)]
    linarith
  have hfeas : twoParabolasProblem.IsFeasible (twoParabolasArcPoint t) := by
    rw [twoParabolasProblem.isFeasible_iff]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [twoParabolasProblem_ineqCon_zero, twoParabolasArcPoint_apply_zero,
      twoParabolasArcPoint_apply_one]
    linarith [Real.cos_sq_add_sin_sq t]
  have hx_mem : twoParabolasArcPoint t ∈ twoParabolasProblem.feasibleSet :=
    (MultiobjectiveProblem.mem_feasibleSet_iff _).mpr hfeas
  let q : ℝ := 2 * (Real.sin t / Real.cos t)
  let lam0 : ℝ := (2 - Real.cos t) / (-Real.cos t)
  refine ⟨(twoParabolasProblem.isMultiobjectiveKKT_iff _).mpr
    ⟨hfeas,
      fun l ↦ twoParabolasProblem_assSmoothOn.differentiableAt_obj hx_mem l,
      fun i ↦ Fin.elim0 i,
      fun j ↦ twoParabolasProblem_assSmoothOn.differentiableAt_ineqCon hx_mem j,
      ![(1 + q) / 2, (1 - q) / 2], Fin.elim0, ![lam0],
      fun l ↦ by fin_cases l <;> simp [q] <;> linarith [htan_bounds.1, htan_bounds.2],
      by simp [Fin.sum_univ_two]; ring,
      fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        exact div_nonneg (by linarith) (by linarith),
      fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        simp only [Matrix.cons_val_zero, twoParabolasProblem_ineqCon_zero,
          twoParabolasArcPoint_apply_zero, twoParabolasArcPoint_apply_one]
        have h0 : 1 - Real.cos t ^ 2 - Real.sin t ^ 2 = 0 := by linarith [Real.cos_sq_add_sin_sq t]
        rw [h0, mul_zero], ?_⟩,
    twoParabolasProblem_hasMFCQ (twoParabolasArcPoint t)⟩
  ext k
  fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, twoParabolasArcPoint_def, Fin.sum_univ_two,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero, gradient_twoParabolasProblem_obj_zero,
      gradient_twoParabolasProblem_obj_one, gradient_twoParabolasProblem_ineqCon, WithLp.ofLp_add,
      WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, q, lam0] <;>
    field_simp [hcos_ne] <;>
    ring

/-- Every point `twoParabolasArcPoint t` on the parameter interval
`t ∈ [π - arctan(1/2), π + arctan(1/2)]` satisfies `cos t ≤ -2 / √5` and is therefore a
multi-objective KKT point of `twoParabolasProblem` satisfying MFCQ. -/
theorem twoParabolasProblem_isMultiobjectiveKKT_arc_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (Real.pi - Real.arctan (1 / 2)) (Real.pi + Real.arctan (1 / 2))) :
    twoParabolasProblem.IsMultiobjectiveKKT (twoParabolasArcPoint t) ∧
      twoParabolasProblem.HasMFCQ (twoParabolasArcPoint t) := by
  refine twoParabolasProblem_isMultiobjectiveKKT_arc ?_
  let θ := Real.arctan (1 / 2)
  let u := t - Real.pi
  have hu_abs : |u| ≤ θ := abs_le.mpr ⟨by dsimp [u, θ]; linarith [ht.1],
    by dsimp [u, θ]; linarith [ht.2]⟩
  have hcos_le : Real.cos θ ≤ Real.cos |u| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u)
      (by linarith [Real.arctan_lt_pi_div_two (1 / 2), Real.pi_pos]) hu_abs
  rw [Real.cos_abs] at hcos_le
  have hcos_θ : Real.cos θ = 2 / Real.sqrt 5 := by
    dsimp [θ]
    rw [Real.cos_arctan, show (1 : ℝ) + (1 / 2) ^ 2 = 5 / 4 by norm_num,
      Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    field_simp
  have hcos_t : Real.cos t = -Real.cos u := by
    rw [show t = u + Real.pi by ring, Real.cos_add_pi]
  rw [hcos_t, neg_div]
  linarith

/-- Complete characterization of Pareto-critical and multi-objective KKT points of
`twoParabolasProblem`: both sets coincide with `twoParabolasCriticalSet`. -/
theorem twoParabolasProblem_isParetoCritical_iff_mem_criticalSet (x : EuclideanSpace ℝ (Fin 2)) :
    (twoParabolasProblem.IsParetoCritical x ↔ x ∈ twoParabolasCriticalSet) ∧
      (twoParabolasProblem.IsMultiobjectiveKKT x ↔ x ∈ twoParabolasCriticalSet) := by
  have hkkt_iff_mem : twoParabolasProblem.IsMultiobjectiveKKT x ↔ x ∈ twoParabolasCriticalSet := by
    rw [twoParabolasCriticalSet_def]
    constructor
    · rw [twoParabolasProblem.isMultiobjectiveKKT_iff]
      rintro ⟨_, -, -, -, w, _, lam, hw_nn, hw_sum, hlam_nn, hcomp, hstat⟩
      have hw01 : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw_sum
      have hw1 : w 1 = 1 - w 0 := by linarith
      have hw_diff : |w 0 - w 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hw_nn 0, hw_nn 1], by linarith [hw_nn 0, hw_nn 1]⟩
      have hstat0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hstat
      have hstat1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hstat
      simp only [Fin.sum_univ_two, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Finset.univ_eq_empty, Finset.sum_empty, add_zero, gradient_twoParabolasProblem_obj_zero,
        gradient_twoParabolasProblem_obj_one, gradient_twoParabolasProblem_ineqCon,
        WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hstat0 hstat1
      have heq0 : (1 - lam 0) * x 0 = 2 := by
        have hlin0 : 2 * ((1 - lam 0) * x 0 - 2) = 0 := by
          calc 2 * ((1 - lam 0) * x 0 - 2)
              = w 0 * (2 * (x 0 - 2)) + (1 - w 0) * (2 * (x 0 - 2)) + lam 0 * (-2 * x 0) := by ring
            _ = 0 := by rw [← hw1]; exact hstat0
        linarith
      have heq1 : (1 - lam 0) * x 1 = w 0 - w 1 := by
        have hlin1 : 2 * ((1 - lam 0) * x 1 - (2 * w 0 - 1)) = 0 := by
          calc 2 * ((1 - lam 0) * x 1 - (2 * w 0 - 1))
              = w 0 * (2 * (x 1 - 1)) + (1 - w 0) * (2 * (x 1 + 1)) + lam 0 * (-2 * x 1) := by ring
            _ = 0 := by rw [← hw1]; exact hstat1
        linarith
      rcases eq_or_lt_of_le (hlam_nn 0) with hlam0 | hlam_pos
      · left
        rw [← hlam0] at heq0
        have hx0 : x 0 = 2 := by linarith
        refine ⟨x 1, ⟨by rw [← hlam0] at heq1; linarith [(abs_le.mp hw_diff).1],
          by rw [← hlam0] at heq1; linarith [(abs_le.mp hw_diff).2]⟩, ?_⟩
        ext i; fin_cases i <;> simp [twoParabolasLinePoint_def, hx0]
      · right
        have hcir : x 0 ^ 2 + x 1 ^ 2 = 1 := by
          have hc0 := (mul_eq_zero.mp (hcomp 0)).resolve_left hlam_pos.ne'
          simp only [twoParabolasProblem_ineqCon_zero] at hc0; linarith
        have hx0_le : x 0 ≤ 1 := by nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - 1)]
        have h1_sub_neg : 1 - lam 0 < 0 := by
          by_contra hge; push Not at hge
          have hle1 : 1 - lam 0 ≤ 1 := by linarith
          nlinarith
        have hx0_neg : x 0 < 0 := by nlinarith
        have hx0_ne : x 0 ≠ 0 := hx0_neg.ne
        have hratio_abs : |x 1 / x 0| ≤ 1 / 2 := by
          have h2 : |2 * (x 1 / x 0)| ≤ 1 := by
            have hprod : 2 * (x 1 / x 0) = w 0 - w 1 := by
              rw [← mul_div_assoc, div_eq_iff hx0_ne]
              linear_combination x 0 * heq1 - x 1 * heq0
            rwa [hprod]
          rw [abs_mul, abs_of_pos zero_lt_two] at h2; linarith
        let u := Real.arctan (x 1 / x 0)
        have hu_mem : Real.pi + u ∈
            Set.Icc (Real.pi - Real.arctan (1 / 2)) (Real.pi + Real.arctan (1 / 2)) := by
          have h1 := abs_le.mp hratio_abs
          have ha1 : -Real.arctan (1 / 2) ≤ u := by
            rw [← Real.arctan_neg]; exact Real.arctan_mono h1.1
          exact ⟨by linarith, by linarith [Real.arctan_mono h1.2]⟩
        have hsqrt_eq : Real.sqrt (1 + (x 1 / x 0) ^ 2) = 1 / (-x 0) := by
          have h1 : 1 + (x 1 / x 0) ^ 2 = (1 / (-x 0)) ^ 2 := by
            field_simp [hx0_ne, neg_ne_zero.mpr hx0_ne]; linarith
          rw [h1, Real.sqrt_sq (div_nonneg zero_le_one (by linarith))]
        refine ⟨Real.pi + u, hu_mem, ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, twoParabolasArcPoint_apply_zero]
          rw [add_comm Real.pi u, Real.cos_add_pi, Real.cos_arctan, hsqrt_eq]
          field_simp [hx0_ne, neg_ne_zero.mpr hx0_ne]
        · simp only [Fin.mk_one, Fin.isValue, twoParabolasArcPoint_apply_one]
          rw [add_comm Real.pi u, Real.sin_add_pi, Real.sin_arctan, hsqrt_eq]
          field_simp [hx0_ne, neg_ne_zero.mpr hx0_ne]
    · rintro (⟨s, hs, rfl⟩ | ⟨t, ht, rfl⟩)
      · exact (twoParabolasProblem_isMultiobjectiveKKT_line hs).1
      · exact (twoParabolasProblem_isMultiobjectiveKKT_arc_Icc ht).1
  refine ⟨⟨fun hcrit ↦ ?_, fun hmem ↦ ?_⟩, hkkt_iff_mem⟩
  · have hfeas := (twoParabolasProblem.mem_feasibleSet_iff).mpr hcrit.isFeasible
    exact hkkt_iff_mem.mp ((isParetoCritical_iff_isMultiobjectiveKKT_of_hasMFCQ
      (fun l ↦ twoParabolasProblem_assSmoothOn.differentiableAt_obj hfeas l)
      (fun i ↦ Fin.elim0 i)
      (fun j ↦ twoParabolasProblem_assSmoothOn.differentiableAt_ineqCon hfeas j)
      (twoParabolasProblem_hasMFCQ x)).mp hcrit)
  · exact (hkkt_iff_mem.mpr hmem).isParetoCritical

end TwoParabolasCriticalSet

/-! ### 2. Non-Convex Test Problem `W3` -/

section MW3Example

/-- Auxiliary positive distance function `d(x)` for the three-variable benchmark problem
`mw3Problem`: `1 + 2 (x₂ + (x₁ - 1/2)² - 1)² + 2 (x₃ + (x₂ - 1/2)² - 1)²`. -/
noncomputable def mw3D (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  1 + 2 * (x 1 + (x 0 - 1 / 2) ^ 2 - 1) ^ 2 + 2 * (x 2 + (x 1 - 1 / 2) ^ 2 - 1) ^ 2

/-- Unfolding equation for `mw3D`. -/
theorem mw3D_def (x : EuclideanSpace ℝ (Fin 3)) :
    mw3D x = 1 + 2 * (x 1 + (x 0 - 1 / 2) ^ 2 - 1) ^ 2 +
      2 * (x 2 + (x 1 - 1 / 2) ^ 2 - 1) ^ 2 := by rfl

/-- Auxiliary oscillatory phase function `l(x) = √2 ((d(x) - x₁) - x₁)` for `mw3Problem`. -/
noncomputable def mw3L (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt 2 * ((mw3D x - x 0) - x 0)

/-- Unfolding equation for `mw3L`. -/
theorem mw3L_def (x : EuclideanSpace ℝ (Fin 3)) :
    mw3L x = Real.sqrt 2 * ((mw3D x - x 0) - x 0) := by rfl

/-- Non-convex three-variable, two-objective, two-inequality benchmark problem `W3`. -/
noncomputable def mw3Problem : MultiobjectiveProblem 3 2 0 2 where
  obj l x := if l = 0 then x 0 else mw3D x * (1 - x 0 / mw3D x)
  eqCon i _ := Fin.elim0 i
  ineqCon j x :=
    let f0 := x 0
    let f1 := mw3D x * (1 - x 0 / mw3D x)
    if j = 0 then
      f0 + f1 - (21 / 20 : ℝ) -
        (9 / 20 : ℝ) * (Real.sin ((3 / 4 : ℝ) * Real.pi * mw3L x)) ^ 6
    else
      -f0 - f1 + (17 / 20 : ℝ) +
        (3 / 10 : ℝ) * (Real.sin ((3 / 4 : ℝ) * Real.pi * mw3L x)) ^ 2

/-- First objective evaluation for `mw3Problem`. -/
@[simp, grind =]
theorem mw3Problem_obj_zero (x : EuclideanSpace ℝ (Fin 3)) :
    mw3Problem.obj 0 x = x 0 := by rfl

/-- Second objective evaluation for `mw3Problem`. -/
@[simp, grind =]
theorem mw3Problem_obj_one (x : EuclideanSpace ℝ (Fin 3)) :
    mw3Problem.obj 1 x = mw3D x * (1 - x 0 / mw3D x) := by rfl

/-- First inequality constraint evaluation for `mw3Problem`. -/
@[simp, grind =]
theorem mw3Problem_ineqCon_zero (x : EuclideanSpace ℝ (Fin 3)) :
    mw3Problem.ineqCon 0 x =
      mw3Problem.obj 0 x + mw3Problem.obj 1 x - (21 / 20 : ℝ) -
        (9 / 20 : ℝ) * (Real.sin ((3 / 4 : ℝ) * Real.pi * mw3L x)) ^ 6 := by rfl

/-- Second inequality constraint evaluation for `mw3Problem`. -/
@[simp, grind =]
theorem mw3Problem_ineqCon_one (x : EuclideanSpace ℝ (Fin 3)) :
    mw3Problem.ineqCon 1 x =
      -mw3Problem.obj 0 x - mw3Problem.obj 1 x + (17 / 20 : ℝ) +
        (3 / 10 : ℝ) * (Real.sin ((3 / 4 : ℝ) * Real.pi * mw3L x)) ^ 2 := by rfl

/-- The auxiliary function `mw3D x` is bounded below by `1` everywhere on `ℝ³`. -/
theorem one_le_mw3D (x : EuclideanSpace ℝ (Fin 3)) : 1 ≤ mw3D x := by
  rw [mw3D_def]
  nlinarith [sq_nonneg (x 1 + (x 0 - 1 / 2) ^ 2 - 1), sq_nonneg (x 2 + (x 1 - 1 / 2) ^ 2 - 1)]

/-- Because `mw3D x ≥ 1 > 0`, the second objective `d(x) (1 - x₁ / d(x))` simplifies identically
to `mw3D x - x 0`. -/
theorem mw3Problem_obj_one_eq (x : EuclideanSpace ℝ (Fin 3)) :
    mw3Problem.obj 1 x = mw3D x - x 0 := by
  have hd_pos : 0 < mw3D x := lt_of_lt_of_le zero_lt_one (one_le_mw3D x)
  rw [mw3Problem_obj_one]
  field_simp [hd_pos.ne']

/-- The sum of the two objectives of `mw3Problem` equals `mw3D x` everywhere on `ℝ³`. -/
theorem mw3Problem_obj_sum (x : EuclideanSpace ℝ (Fin 3)) :
    mw3Problem.obj 0 x + mw3Problem.obj 1 x = mw3D x := by
  rw [mw3Problem_obj_zero, mw3Problem_obj_one_eq]; ring

/-- `mw3L x` coincides with `√2 * (f₂(x) - f₁(x))` everywhere on `ℝ³`. -/
theorem mw3L_eq_sqrt_two_mul_obj_sub (x : EuclideanSpace ℝ (Fin 3)) :
    mw3L x = Real.sqrt 2 * (mw3Problem.obj 1 x - mw3Problem.obj 0 x) := by
  rw [mw3L_def, mw3Problem_obj_one_eq, mw3Problem_obj_zero]

/-- Concrete strictly feasible witness `x = (1/2, 1, 3/4)` for `mw3Problem` lying on the
unconstrained Pareto manifold `mw3D x = 1`. -/
theorem mw3Problem_feasible_witness :
    let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1, 3 / 4]
    mw3D x = 1 ∧ mw3Problem.obj 0 x = 1 / 2 ∧ mw3Problem.obj 1 x = 1 / 2 ∧
      mw3L x = 0 ∧ mw3Problem.ineqCon 0 x = -1 / 20 ∧
      mw3Problem.ineqCon 1 x = -3 / 20 ∧ mw3Problem.IsFeasible x := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 2, 1, 3 / 4]
  have hd : mw3D x = 1 := by simp [mw3D_def, x]; norm_num
  have hf0 : mw3Problem.obj 0 x = 1 / 2 := by simp [x]
  have hf1 : mw3Problem.obj 1 x = 1 / 2 := by rw [mw3Problem_obj_one_eq, hd]; simp [x]; norm_num
  have hl : mw3L x = 0 := by rw [mw3L_def, hd]; simp [x]; norm_num
  have hc0 : mw3Problem.ineqCon 0 x = -1 / 20 := by
    rw [mw3Problem_ineqCon_zero, hf0, hf1, hl, mul_zero, Real.sin_zero]; norm_num
  have hc1 : mw3Problem.ineqCon 1 x = -3 / 20 := by
    rw [mw3Problem_ineqCon_one, hf0, hf1, hl, mul_zero, Real.sin_zero]; norm_num
  refine ⟨hd, hf0, hf1, hl, hc0, hc1,
    (mw3Problem.isFeasible_iff _).mpr ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩⟩
  fin_cases j
  · change mw3Problem.ineqCon 0 x ≤ 0; rw [hc0]; norm_num
  · change mw3Problem.ineqCon 1 x ≤ 0; rw [hc1]; norm_num

end MW3Example

/-! ### 3. Intended-Domain Joint Non-Vacuity Witnesses on `twoParabolasProblem` -/

section IntendedDomainWitnesses

/-- Concrete rational `AlgorithmConstants` tuple used for intended-domain convergence and
criticality witnesses on `twoParabolasProblem`. -/
noncomputable def witnessConstants : AlgorithmConstants :=
  { ΔInit := 1 / 4, ΔMax := 1, hΔInit_pos := by norm_num, hΔInit_le := by norm_num,
    γ₀ := 1 / 4, γ₁ := 1 / 2, γ₂ := 2,
    hγ₀_pos := by norm_num, hγ₀_le_γ₁ := by norm_num,
    hγ₁_lt_one := by norm_num, hone_le_γ₂ := by norm_num,
    ν₁ := 1 / 4, ν₀ := 1 / 2,
    hν₁_pos := by norm_num, hν₁_le_ν₀ := by norm_num, hν₀_lt_one := by norm_num,
    δn := 1, cUbn := 1, hδn_pos := by norm_num, hcUbn_pos := by norm_num,
    εχ := 1 / 2, εθ := 1 / 2,
    hεχ_pos := by norm_num, hεχ_lt_one := by norm_num,
    hεθ_pos := by norm_num, hεθ_le_δn := by norm_num,
    cDelta := 1 / 2, cMu := 1, μ := 1 / 2,
    hcDelta_pos := by norm_num, hcDelta_lt_one := by norm_num,
    hcMu_pos := by norm_num, hμ_pos := by norm_num, hμ_lt_one := by norm_num,
    κθ := 1 / 2, ψ := 2,
    hκθ_pos := by norm_num, hκθ_lt_one := by norm_num, hψ_gt := by norm_num,
    B := 1 / 4, M := 1, α := 1 / 2,
    hB_pos := by norm_num, hB_lt_M := by norm_num,
    hα_pos := by norm_num, hα_lt_one := by norm_num,
    cSd := 1 / 4, W := 1,
    hcSd_pos := by norm_num, hcSd_lt_one := by norm_num, hW_ge_one := by norm_num,
    γθ := 1 / 4, hγθ_pos := by norm_num, hγθ_lt_one := by norm_num }

private noncomputable def witnessR (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 2)

private noncomputable def witnessA (k : ℕ) : ℝ :=
  (3 + 4 * witnessR k + witnessR k ^ 2) / (2 * (2 + witnessR k))

private noncomputable def witnessDeltaBar : ℕ → ℝ
  | 0 => 1 / 4
  | k + 1 => witnessR k

private lemma witnessR_pos (k : ℕ) : 0 < witnessR k := by dsimp [witnessR]; positivity

private lemma witnessR_le_quarter (k : ℕ) : witnessR k ≤ 1 / 4 := by
  dsimp [witnessR]
  calc (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 := by rw [pow_add]
    _ ≤ 1 * (1 / 2 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
    _ = 1 / 4 := by norm_num

private lemma witnessR_succ (k : ℕ) : witnessR (k + 1) = witnessR k / 2 := by
  dsimp [witnessR]; rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]; ring

private lemma witnessA_bounds (k : ℕ) : 3 / 4 < witnessA k ∧ witnessA k < 1 := by
  have hr_pos := witnessR_pos k
  have hr_le := witnessR_le_quarter k
  have hden_pos : 0 < 2 * (2 + witnessR k) := by linarith
  dsimp [witnessA]
  exact ⟨(lt_div_iff₀ hden_pos).mpr (by nlinarith), (div_lt_iff₀ hden_pos).mpr (by nlinarith)⟩

private lemma witness_x_feasible (u : ℝ) (hu : 0 ≤ u) :
    twoParabolasProblem.IsFeasible (WithLp.toLp 2 ![2 + u, 0]) := by
  rw [twoParabolasProblem.isFeasible_iff]
  refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp only [twoParabolasProblem_ineqCon_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith

private lemma witness_maxScalar_eq (u : ℝ) :
    maxScalar twoParabolasProblem.obj (WithLp.toLp 2 ![2 + u, 0]) = u ^ 2 + 1 := by
  refine le_antisymm ?_ ?_
  · rw [maxScalar_le_iff]; intro l; fin_cases l <;> simp
  · simpa using le_maxScalar twoParabolasProblem.obj (WithLp.toLp 2 ![2 + u, 0]) 0

private lemma witness_prob_maxScalar_eq (u : ℝ) :
    twoParabolasProblem.maxScalar (WithLp.toLp 2 ![2 + u, 0]) = u ^ 2 + 1 := by
  rw [twoParabolasProblem.maxScalar_def, ← maxScalar_def]
  exact witness_maxScalar_eq u

private lemma witness_normalStep_zero (u : ℝ) (hu : 0 ≤ u) :
    IsNormalStep twoParabolasProblem.eqCon twoParabolasProblem.ineqCon
      (WithLp.toLp 2 ![2 + u, 0]) 0 := by
  rw [isNormalStep_iff]
  refine ⟨?_, fun v _ ↦ by simp⟩
  rw [add_mem_approxLinearizedFeasibleSet_iff]
  refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  rw [inner_zero_right, add_zero]
  exact ((twoParabolasProblem.isFeasible_iff _).mp (witness_x_feasible u hu)).2 0

private lemma witness_tangential_and_critVal (k : ℕ) :
    let xk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 + witnessR k, 0]
    let Lk := approxLinearizedFeasibleSet twoParabolasProblem.eqCon
      twoParabolasProblem.ineqCon xk
    let dk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-witnessA k, 0]
    IsTangentialMinimizer twoParabolasProblem.obj (xk + 0) Lk (normTwoSeminorm 2) dk ∧
      critVal twoParabolasProblem.obj (xk + 0) Lk (normTwoSeminorm 2) =
        2 * witnessR k * witnessA k := by
  let xk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 + witnessR k, 0]
  let Lk := approxLinearizedFeasibleSet twoParabolasProblem.eqCon twoParabolasProblem.ineqCon xk
  let dk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-witnessA k, 0]
  have hr_pos := witnessR_pos k
  have ha := witnessA_bounds k
  have hden_ne : 2 * (2 + witnessR k) ≠ 0 := by linarith
  have hxN_eq : xk + 0 = xk := add_zero xk
  have hdk_mem : (xk + 0) + dk ∈ Lk := by
    rw [hxN_eq, add_mem_approxLinearizedFeasibleSet_iff]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [gradient_twoParabolasProblem_ineqCon, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    simp only [twoParabolasProblem_ineqCon_zero, xk, dk, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_trivial, witnessA]
    field_simp [hden_ne]
    ring_nf
    exact le_rfl
  have hdk_norm : normTwoSeminorm 2 dk ≤ 1 := by
    rw [normTwoSeminorm_apply]
    have hsq : ‖dk‖ ^ 2 = witnessA k ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [dk]
    nlinarith [norm_nonneg dk, ha.2]
  have hsup_dk : (Finset.univ.sup' Finset.univ_nonempty fun l ↦
      ⟪gradient (twoParabolasProblem.obj l) (xk + 0), dk⟫_ℝ) = -(2 * witnessR k * witnessA k) := by
    have hval : ∀ l : Fin 2, ⟪gradient (twoParabolasProblem.obj l) (xk + 0), dk⟫_ℝ =
        -(2 * witnessR k * witnessA k) := fun l ↦ by
      rw [hxN_eq]
      fin_cases l
      · change ⟪gradient (twoParabolasProblem.obj 0) xk, dk⟫_ℝ = _
        rw [gradient_twoParabolasProblem_obj_zero, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two]
        simp [xk, dk]; ring
      · change ⟪gradient (twoParabolasProblem.obj 1) xk, dk⟫_ℝ = _
        rw [gradient_twoParabolasProblem_obj_one, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_two]
        simp [xk, dk]; ring
    refine le_antisymm (Finset.sup'_le _ _ fun l _ ↦ (hval l).le) ?_
    have h0 := Finset.le_sup'
      (fun l ↦ ⟪gradient (twoParabolasProblem.obj l) (xk + 0), dk⟫_ℝ)
      (Finset.mem_univ (0 : Fin 2))
    linarith [hval 0]
  have hcrit_ge : 2 * witnessR k * witnessA k ≤
      critVal twoParabolasProblem.obj (xk + 0) Lk (normTwoSeminorm 2) := by
    have hle := neg_max_inner_le_critRadiusVal (mf := twoParabolasProblem.obj)
      (isEquivNorm_normTwoSeminorm 2) hdk_mem hdk_norm
    rwa [hsup_dk, neg_neg, ← critVal_def] at hle
  have hcrit_le : critVal twoParabolasProblem.obj (xk + 0) Lk (normTwoSeminorm 2) ≤
      2 * witnessR k * witnessA k := by
    have hxN_mem : xk + 0 ∈ Lk := (witness_normalStep_zero (witnessR k) hr_pos.le).mem
    obtain ⟨d, hdL, _, hdeq⟩ := exists_critRadiusVal_minimizer (mf := twoParabolasProblem.obj)
      hxN_mem (isClosed_approxLinearizedFeasibleSet _ _ _) (isEquivNorm_normTwoSeminorm 2)
      zero_le_one
    rw [critVal_def, ← hdeq]
    have hdL' : xk + d ∈ Lk := by rwa [hxN_eq] at hdL
    have hineq := ((add_mem_approxLinearizedFeasibleSet_iff _ _).mp hdL').2 0
    rw [gradient_twoParabolasProblem_ineqCon, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two] at hineq
    simp only [twoParabolasProblem_ineqCon_zero, xk, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_trivial, mul_zero, add_zero] at hineq
    have hd0_ge : -witnessA k ≤ d 0 := by
      have hpos2 : 0 < 2 * (2 + witnessR k) := by linarith
      dsimp [witnessA]
      have h1 : (-(3 + 4 * witnessR k + witnessR k ^ 2)) / (2 * (2 + witnessR k)) ≤ d 0 :=
        (div_le_iff₀ hpos2).mpr (by linarith)
      linarith [show -((3 + 4 * witnessR k + witnessR k ^ 2) / (2 * (2 + witnessR k))) =
        (-(3 + 4 * witnessR k + witnessR k ^ 2)) / (2 * (2 + witnessR k)) by ring]
    have hi0 : ⟪gradient (twoParabolasProblem.obj 0) (xk + 0), d⟫_ℝ =
        2 * witnessR k * d 0 - 2 * d 1 := by
      rw [hxN_eq, gradient_twoParabolasProblem_obj_zero, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      simp [xk]; ring
    have hi1 : ⟪gradient (twoParabolasProblem.obj 1) (xk + 0), d⟫_ℝ =
        2 * witnessR k * d 0 + 2 * d 1 := by
      rw [hxN_eq, gradient_twoParabolasProblem_obj_one, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      simp [xk]; ring
    have hsup_ge : -(2 * witnessR k * witnessA k) ≤
        Finset.univ.sup' Finset.univ_nonempty fun l ↦
          ⟪gradient (twoParabolasProblem.obj l) (xk + 0), d⟫_ℝ := by
      by_cases hd1 : 0 ≤ d 1
      · have hle1 := Finset.le_sup'
          (fun l ↦ ⟪gradient (twoParabolasProblem.obj l) (xk + 0), d⟫_ℝ)
          (Finset.mem_univ (1 : Fin 2))
        nlinarith
      · have hle0 := Finset.le_sup'
          (fun l ↦ ⟪gradient (twoParabolasProblem.obj l) (xk + 0), d⟫_ℝ)
          (Finset.mem_univ (0 : Fin 2))
        nlinarith
    linarith
  have hcrit_eq : critVal twoParabolasProblem.obj (xk + 0) Lk (normTwoSeminorm 2) =
      2 * witnessR k * witnessA k := le_antisymm hcrit_le hcrit_ge
  exact ⟨(isTangentialMinimizer_iff ..).mpr ⟨hdk_mem, hdk_norm, by rw [hsup_dk, neg_neg, hcrit_eq]⟩,
    hcrit_eq⟩

private lemma witness_trial_eq_succ (k : ℕ) :
    (WithLp.toLp 2 ![2 + witnessR k, 0] : EuclideanSpace ℝ (Fin 2)) +
      (0 + (witnessR k / (2 * witnessA k)) • WithLp.toLp 2 ![-witnessA k, 0]) =
      WithLp.toLp 2 ![2 + witnessR (k + 1), 0] := by
  have ha_ne : witnessA k ≠ 0 := by linarith [(witnessA_bounds k).1]
  ext i
  fin_cases i
  · simp [witnessR_succ]; field_simp [ha_ne]; ring
  · simp

private lemma witness_infeasibility_zero (k : ℕ) :
    twoParabolasProblem.infeasibility (WithLp.toLp 2 ![2 + witnessR k, 0]) = 0 :=
  (twoParabolasProblem.infeasibility_eq_zero_iff _).mpr
    (witness_x_feasible (witnessR k) (witnessR_pos k).le)

private lemma witness_modCrit_eq (k : ℕ) :
    modCrit (2 * witnessR k * witnessA k) = 2 * witnessR k * witnessA k := by
  rw [modCrit_apply]
  exact min_eq_right (by nlinarith [witnessR_pos k, witnessR_le_quarter k, (witnessA_bounds k).2])

/-- Concrete non-degenerate `TrustRegionFilterRun` on `twoParabolasProblem` with iterates
`x_k = (2 + 2^{-(k+2)}, 0)` converging strictly to the Pareto-optimal KKT point `(2, 0)`. -/
noncomputable def witnessRun :
    TrustRegionFilterRun 2 2 0 1 twoParabolasProblem witnessConstants where
  xSeq k := WithLp.toLp 2 ![2 + witnessR k, 0]
  nSeq _ := 0
  dSeq k := WithLp.toLp 2 ![-witnessA k, 0]
  σSeq k := witnessR k / (2 * witnessA k)
  ΔBarSeq := witnessDeltaBar
  ΔSeq := witnessR
  νTr _ := normTwoSeminorm 2
  νProb _ := normTwoSeminorm 2
  mf _ := twoParabolasProblem.obj
  mg _ := twoParabolasProblem.ineqCon
  mh _ := twoParabolasProblem.eqCon
  filterSeq _ := ∅
  restoreIndices := ∅
  acceptIndices := Set.univ
  filterIndices := ∅
  critBreakIndices := ∅
  critBreakMh _ := twoParabolasProblem.eqCon
  critBreakMg _ := twoParabolasProblem.ineqCon
  hF0 := rfl
  hΔBar0 := rfl
  hΔ_pos := witnessR_pos
  hΔ_le_ΔBar k := by
    cases k with
    | zero => exact witnessR_le_quarter 0
    | succ k => rw [witnessDeltaBar, witnessR_succ]; linarith [witnessR_pos k]
  hΔBar_le_ΔMax k := by
    cases k with
    | zero => norm_num [witnessDeltaBar, witnessConstants]
    | succ k => exact (witnessR_le_quarter k).trans (by norm_num [witnessConstants])
  hrestore_subset_filter := Set.empty_subset _
  hrestore_disjoint_accept := by simp
  hrestore_step _ hk := False.elim hk
  hnonrestore_normal k _ := by
    refine ⟨witness_normalStep_zero (witnessR k) (witnessR_pos k).le, ?_⟩
    rw [isCompatibleNormalStep_iff, map_zero]
    exact mul_nonneg (mul_nonneg (by norm_num [witnessConstants]) (witnessR_pos k).le)
      (le_min zero_le_one (mul_nonneg (by norm_num [witnessConstants])
        (Real.rpow_nonneg (witnessR_pos k).le _)))
  hnonrestore_tangent k _ := (witness_tangential_and_critVal k).1
  hnonrestore_step_mem k _ := by
    have hr_pos := witnessR_pos k
    have ha := witnessA_bounds k
    have ha_ne : witnessA k ≠ 0 := by linarith [ha.1]
    refine ⟨div_pos hr_pos (by linarith [ha.1]), ?_, ?_⟩
    · rw [add_mem_approxLinearizedFeasibleSet_iff]
      refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
      obtain rfl : j = 0 := Subsingleton.elim j 0
      rw [gradient_twoParabolasProblem_ineqCon, EuclideanSpace.inner_eq_star_dotProduct,
        dotProduct, Fin.sum_univ_two]
      simp only [twoParabolasProblem_ineqCon_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, mul_zero, add_zero]
      have hstep : witnessR k / (2 * witnessA k) * -witnessA k = -(witnessR k / 2) := by
        field_simp [ha_ne]
      rw [hstep]; nlinarith
    · rw [mem_trustRegionBall_iff, add_sub_cancel_left, normTwoSeminorm_apply]
      have hsq : ‖(0 : EuclideanSpace ℝ (Fin 2)) +
          (witnessR k / (2 * witnessA k)) • WithLp.toLp 2 ![-witnessA k, 0]‖ ^ 2 =
          (witnessR k / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, zero_add, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero]
        field_simp [ha_ne]
      nlinarith [norm_nonneg ((0 : EuclideanSpace ℝ (Fin 2)) +
        (witnessR k / (2 * witnessA k)) • WithLp.toLp 2 ![-witnessA k, 0])]
  hnonrestore_crit_radius k _ := by
    rw [(witness_tangential_and_critVal k).2, witness_modCrit_eq]
    exact (min_le_left _ _).trans
      (by dsimp [witnessConstants]; nlinarith [witnessR_pos k, (witnessA_bounds k).2])
  hcrit_break_imp _ hk := False.elim hk
  hnonrestore_crit_test k _ _ _ := by
    rw [(witness_tangential_and_critVal k).2, witness_modCrit_eq]
    exact (min_le_right _ _).trans
      (by dsimp [witnessConstants]; nlinarith [witnessR_pos k, (witnessA_bounds k).1])
  hnonrestore_accept_iff k _ := by
    simp only [Set.mem_univ, true_iff]; rw [witness_trial_eq_succ]
    refine ⟨?_, fun _ ↦ ?_⟩
    · rw [isAcceptablePair_insert_iff, witness_infeasibility_zero k,
        witness_infeasibility_zero (k + 1)]
      exact ⟨Or.inl (by norm_num), isAcceptablePair_empty _ _ _⟩
    · rw [witness_prob_maxScalar_eq, witness_prob_maxScalar_eq, witness_maxScalar_eq,
        witness_maxScalar_eq, witnessR_succ]
      have hpos : (witnessR k ^ 2 + 1) - ((witnessR k / 2) ^ 2 + 1) ≠ 0 := by
        have := witnessR_pos k; nlinarith
      rw [div_self hpos]; norm_num [witnessConstants]
  hnonrestore_reject k _ hkA := False.elim (hkA (Set.mem_univ k))
  hnonrestore_accept k _ := by
    rw [witness_trial_eq_succ]
    have hr_pos := witnessR_pos k
    have hdec_eq : maxScalar twoParabolasProblem.obj (WithLp.toLp 2 ![2 + witnessR k, 0]) -
        maxScalar twoParabolasProblem.obj (WithLp.toLp 2 ![2 + witnessR (k + 1), 0]) =
        (3 / 4 : ℝ) * witnessR k ^ 2 := by
      rw [witness_maxScalar_eq, witness_maxScalar_eq, witnessR_succ]; ring
    have hρ_eq : (twoParabolasProblem.maxScalar (WithLp.toLp 2 ![2 + witnessR k, 0]) -
        twoParabolasProblem.maxScalar (WithLp.toLp 2 ![2 + witnessR (k + 1), 0])) /
        (maxScalar twoParabolasProblem.obj (WithLp.toLp 2 ![2 + witnessR k, 0]) -
          maxScalar twoParabolasProblem.obj (WithLp.toLp 2 ![2 + witnessR (k + 1), 0])) = 1 := by
      rw [witness_prob_maxScalar_eq, witness_prob_maxScalar_eq, witness_maxScalar_eq,
        witness_maxScalar_eq, witnessR_succ]
      have hpos : (witnessR k ^ 2 + 1) - ((witnessR k / 2) ^ 2 + 1) ≠ 0 := by nlinarith
      exact div_self hpos
    refine ⟨rfl, ?_, fun hk ↦ False.elim hk, fun _ ↦ rfl, fun hlt ↦ ?_, fun _ ↦ ?_⟩
    · simp only [Set.mem_empty_iff_false, false_iff, not_lt, hdec_eq, witness_infeasibility_zero k]
      rw [show witnessConstants.ψ = 2 by rfl, Real.zero_rpow two_ne_zero, mul_zero]; positivity
    · rw [hρ_eq] at hlt; norm_num [witnessConstants] at hlt
    · exact ⟨le_rfl, le_min (by dsimp [witnessDeltaBar, witnessConstants]; linarith)
        (by dsimp [witnessDeltaBar, witnessConstants]; linarith [witnessR_le_quarter k])⟩

private lemma contDiffOn_twoParabolas_obj (l : Fin 2) :
    ContDiffOn ℝ 2 (twoParabolasProblem.obj l) Set.univ := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
  fin_cases l
  · change ContDiffOn ℝ 2 (twoParabolasProblem.obj 0) Set.univ
    have heq : twoParabolasProblem.obj 0 =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (p0 x - 2) ^ 2 + (p1 x - 1) ^ 2 :=
      funext twoParabolasProblem_obj_zero
    rw [heq]
    exact (((p0.contDiff.sub contDiff_const).pow 2).add
      ((p1.contDiff.sub contDiff_const).pow 2)).contDiffOn
  · change ContDiffOn ℝ 2 (twoParabolasProblem.obj 1) Set.univ
    have heq : twoParabolasProblem.obj 1 =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ (p0 x - 2) ^ 2 + (p1 x + 1) ^ 2 :=
      funext twoParabolasProblem_obj_one
    rw [heq]
    exact (((p0.contDiff.sub contDiff_const).pow 2).add
      ((p1.contDiff.add contDiff_const).pow 2)).contDiffOn

private lemma contDiffOn_twoParabolas_ineq :
    ContDiffOn ℝ 2 (twoParabolasProblem.ineqCon 0) Set.univ := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (𝕜 := ℝ) 1
  have heq : twoParabolasProblem.ineqCon 0 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ 1 - p0 x ^ 2 - p1 x ^ 2 :=
    funext twoParabolasProblem_ineqCon_zero
  rw [heq]
  exact ((contDiff_const.sub (p0.contDiff.pow 2)).sub (p1.contDiff.pow 2)).contDiffOn

private lemma isSmoothLipGradOn_twoParabolas_obj (S : Set (EuclideanSpace ℝ (Fin 2))) (l : Fin 2) :
    IsSmoothLipGradOn (twoParabolasProblem.obj l) S 2 := by
  rw [isSmoothLipGradOn_def]
  refine ⟨by norm_num, Set.univ, isOpen_univ, Set.subset_univ S, contDiffOn_twoParabolas_obj l,
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
  have hdiff : gradient (twoParabolasProblem.obj l) x - gradient (twoParabolasProblem.obj l) y =
      (2 : ℝ) • (x - y) := by
    ext m
    fin_cases l <;> fin_cases m <;>
      simp [gradient_twoParabolasProblem_obj_zero, gradient_twoParabolasProblem_obj_one] <;> ring
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num),
    Real.coe_toNNReal 2 (by norm_num)]

private lemma isSmoothLipGradOn_twoParabolas_ineq (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsSmoothLipGradOn (twoParabolasProblem.ineqCon 0) S 2 := by
  rw [isSmoothLipGradOn_def]
  refine ⟨by norm_num, Set.univ, isOpen_univ, Set.subset_univ S, contDiffOn_twoParabolas_ineq,
    LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
  have hdiff : gradient (twoParabolasProblem.ineqCon 0) x -
      gradient (twoParabolasProblem.ineqCon 0) y = (-2 : ℝ) • (x - y) := by
    ext m; fin_cases m <;> simp [gradient_twoParabolasProblem_ineqCon] <;> ring
  rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num,
    Real.coe_toNNReal 2 (by norm_num)]

private lemma isFullyLinearOn_exact_of_smooth {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hφ_univ : IsSmoothLipGradOn φ Set.univ 2)
    (x : EuclideanSpace ℝ (Fin 2)) {Δ : ℝ} (hΔ : 0 < Δ) :
    IsFullyLinearOn φ φ S x Δ (normTwoSeminorm 2) 4 4 2 := by
  rw [isFullyLinearOn_def]
  refine ⟨by norm_num, by norm_num, by norm_num,
    fun z ↦ hφ_univ.differentiableAt (Set.mem_univ z),
    lipschitzOnWith_univ.mp hφ_univ.lipschitzOnWith, fun ξ _ ↦ ?_⟩
  simp only [sub_self, norm_zero, abs_zero]
  exact ⟨by positivity, by positivity⟩

private lemma witness_norm_xSeq_sub (k : ℕ) :
    ‖witnessRun.xSeq k - WithLp.toLp 2 ![2, 0]‖ = witnessR k := by
  have hsq : ‖witnessRun.xSeq k - WithLp.toLp 2 ![2, 0]‖ ^ 2 = witnessR k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [witnessRun]
  exact (sq_eq_sq₀ (norm_nonneg _) (witnessR_pos k).le).mp hsq

/-- Joint intended-domain verification on `witnessRun`: all standing smoothness, compactness,
norm-equivalence, full-linearity, Hessian-bound, normal-step, and sufficient-decrease assumptions
hold simultaneously, the iterates `x_k` are strictly distinct from `(2, 0)` and converge to
`(2, 0)` with `Δ_k → 0` and `χ_k → 0`, and `kkt_of_inexact_quasiStationary_limit` applied directly
to `witnessRun` recovers multi-objective KKT optimality at `(2, 0)`. -/
theorem witnessRun_all_assumptions :
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    AssClosedBoundedSmooth twoParabolasProblem witnessRun.covering 2 2 2 ∧
      IsUniformlyEquivNorms 1 witnessRun.νTr witnessRun.νProb ∧
      IsFullyLinearProblemModels twoParabolasProblem.obj twoParabolasProblem.ineqCon
        twoParabolasProblem.eqCon witnessRun.mf witnessRun.mg witnessRun.mh witnessRun.covering
        witnessRun.xSeq witnessRun.ΔSeq witnessRun.νTr 1 2 2 2 4 4 2 4 4 2 4 4 2 ∧
      AssHessNormBounded witnessRun.mf witnessRun.xSeq witnessRun.ΔSeq witnessRun.νTr 2 ∧
      witnessRun.NormalStepsBounded ∧
      AssSufficientDecrease witnessRun.mf witnessRun.mg witnessRun.mh witnessRun.xSeq
        witnessRun.nSeq witnessRun.dSeq witnessRun.σSeq witnessRun.ΔSeq
        witnessRun.restoreIndices witnessConstants.cSd witnessConstants.W ∧
      (∀ k, witnessRun.xSeq k ≠ xBar) ∧
      Tendsto witnessRun.xSeq atTop (𝓝 xBar) ∧
      Tendsto witnessRun.ΔSeq atTop (𝓝 0) ∧
      Tendsto witnessRun.χ atTop (𝓝 0) ∧
      twoParabolasProblem.IsMultiobjectiveKKT xBar := by
  let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let Kset : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall xBar 1
  have hcov_sub : witnessRun.covering ⊆ Kset := by
    intro y hy
    obtain ⟨k, hk⟩ := (witnessRun.mem_covering_iff y).mp hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hΔBar_le : witnessRun.ΔBarSeq k ≤ 1 / 4 := by
      cases k with
      | zero => norm_num [witnessRun, witnessDeltaBar]
      | succ k => exact witnessR_le_quarter k
    have hxk_dist : ‖witnessRun.xSeq k - xBar‖ ≤ 1 / 4 := by
      dsimp [xBar]; rw [witness_norm_xSeq_sub k]; exact witnessR_le_quarter k
    have hyx0 : ‖y - witnessRun.xSeq k‖ ≤ witnessRun.ΔBarSeq k := by simpa [witnessRun] using hk
    have hyx : ‖y - witnessRun.xSeq k‖ ≤ 1 / 4 := hyx0.trans hΔBar_le
    calc ‖y - xBar‖ = ‖(y - witnessRun.xSeq k) + (witnessRun.xSeq k - xBar)‖ := by congr 1; abel
      _ ≤ ‖y - witnessRun.xSeq k‖ + ‖witnessRun.xSeq k - xBar‖ := norm_add_le _ _
      _ ≤ 1 := by linarith
  have hsmoothK : IsProblemSmoothOn twoParabolasProblem.obj twoParabolasProblem.ineqCon
      twoParabolasProblem.eqCon Kset 2 2 2 := by
    rw [isProblemSmoothOn_def, isSmoothLipGradFamilyOn_def, isSmoothLipGradFamilyOn_def,
      isSmoothLipGradFamilyOn_def]
    exact ⟨⟨by norm_num, isSmoothLipGradOn_twoParabolas_obj Kset⟩,
      ⟨by norm_num, fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        exact isSmoothLipGradOn_twoParabolas_ineq Kset⟩,
      ⟨by norm_num, fun i ↦ Fin.elim0 i⟩⟩
  have hCBS : AssClosedBoundedSmooth twoParabolasProblem witnessRun.covering 2 2 2 :=
    (assClosedBoundedSmooth_iff ..).mpr ⟨Kset, isCompact_closedBall xBar 1, hcov_sub, hsmoothK⟩
  have hnorms : IsUniformlyEquivNorms 1 witnessRun.νTr witnessRun.νProb := by
    rw [isUniformlyEquivNorms_def]
    exact ⟨le_rfl, fun _ ↦ ⟨isEquivNorm_normTwoSeminorm 2, isEquivNorm_normTwoSeminorm 2⟩⟩
  have henl : IsEnlargedConstants 1 2 2 4 4 :=
    (isEnlargedConstants_def ..).mpr ⟨by norm_num, by norm_num⟩
  have hmodels : IsFullyLinearProblemModels twoParabolasProblem.obj twoParabolasProblem.ineqCon
      twoParabolasProblem.eqCon witnessRun.mf witnessRun.mg witnessRun.mh witnessRun.covering
      witnessRun.xSeq witnessRun.ΔSeq witnessRun.νTr 1 2 2 2 4 4 2 4 4 2 4 4 2 := by
    rw [isFullyLinearProblemModels_def]
    simp only [isFullyLinearVecOn_def, isInterpolatingVecAt_def]
    refine ⟨henl, henl, henl, fun k ↦ ⟨?_, ?_, ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ Fin.elim0 i⟩⟩
    · exact ⟨by norm_num, by norm_num, by norm_num, fun l ↦
        isFullyLinearOn_exact_of_smooth witnessRun.covering
          (isSmoothLipGradOn_twoParabolas_obj Set.univ l) _ (witnessR_pos k)⟩
    · refine ⟨by norm_num, by norm_num, by norm_num, fun j ↦ ?_⟩
      obtain rfl : j = 0 := Subsingleton.elim j 0
      exact isFullyLinearOn_exact_of_smooth witnessRun.covering
        (isSmoothLipGradOn_twoParabolas_ineq Set.univ) _ (witnessR_pos k)
    · exact ⟨by norm_num, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
  have hhess : AssHessNormBounded witnessRun.mf witnessRun.xSeq witnessRun.ΔSeq
      witnessRun.νTr 2 := by
    rw [assHessNormBounded_iff]
    refine ⟨by norm_num, fun k l ↦ ?_⟩
    have hu := isSmoothLipGradOn_twoParabolas_obj Set.univ l
    exact ⟨fun z _ ↦ hu.differentiableAt (Set.mem_univ z),
      hu.lipschitzOnWith.mono (Set.subset_univ _)⟩
  have hnormBdd : witnessRun.NormalStepsBounded := by
    rw [witnessRun.normalStepsBounded_iff]
    refine fun k ↦ ⟨(assNormalStepExistsBounded_iff ..).mpr fun _ ↦
      ⟨0, witness_normalStep_zero (witnessR k) (witnessR_pos k).le, ?_⟩, fun hbrk ↦ ?_⟩
    · simp only [witnessRun, normTwoSeminorm_apply, norm_zero]
      exact mul_nonneg (by norm_num [witnessConstants])
        (twoParabolasProblem.infeasibility_nonneg _)
    · exact False.elim (by simp [witnessRun] at hbrk)
  have hsd : AssSufficientDecrease witnessRun.mf witnessRun.mg witnessRun.mh witnessRun.xSeq
      witnessRun.nSeq witnessRun.dSeq witnessRun.σSeq witnessRun.ΔSeq witnessRun.restoreIndices
      witnessConstants.cSd witnessConstants.W := by
    rw [assSufficientDecrease_iff]
    intro k _
    dsimp only [witnessRun]
    rw [(witness_tangential_and_critVal k).2]
    have hstep : (WithLp.toLp 2 ![2 + witnessR k, 0] : EuclideanSpace ℝ (Fin 2)) + 0 +
        (witnessR k / (2 * witnessA k)) • WithLp.toLp 2 ![-witnessA k, 0] =
        WithLp.toLp 2 ![2 + witnessR (k + 1), 0] := by
      rw [add_assoc]; exact witness_trial_eq_succ k
    rw [hstep, add_zero, witness_maxScalar_eq, witness_maxScalar_eq, witnessR_succ]
    have hr_pos := witnessR_pos k
    have hr_le := witnessR_le_quarter k
    have ha := witnessA_bounds k
    rw [min_eq_left (by linarith : witnessR k ≤ 1),
      min_eq_right (by dsimp [witnessConstants]; nlinarith :
        witnessR k ≤ 2 * witnessR k * witnessA k / witnessConstants.W)]
    dsimp [witnessConstants]; nlinarith
  have hne : ∀ k, witnessRun.xSeq k ≠ xBar := fun k heq ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
    simp only [witnessRun, xBar, Matrix.cons_val_zero] at h0
    linarith [witnessR_pos k]
  have hΔ_lim : Tendsto witnessRun.ΔSeq atTop (𝓝 0) := by
    have hEq : witnessRun.ΔSeq = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 4 : ℝ) := by
      ext k; dsimp [witnessRun, witnessR]; rw [pow_add]; norm_num
    rw [hEq]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)
    simpa using hpow.mul_const (1 / 4 : ℝ)
  have hx_lim : Tendsto witnessRun.xSeq atTop (𝓝 xBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hΔ_lim
    dsimp [xBar]; rw [witness_norm_xSeq_sub k]; exact le_rfl
  have hω_lim : Tendsto (fun k ↦ critVal (witnessRun.mf k) (witnessRun.xSeq k + witnessRun.nSeq k)
      (approxLinearizedFeasibleSet (witnessRun.mh k) (witnessRun.mg k) (witnessRun.xSeq k))
      (normTwoSeminorm 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ critVal_nonneg
      (witnessRun.hnonrestore_normal k (Set.notMem_empty k)).1.mem
      (isEquivNorm_normTwoSeminorm 2)) (fun k ↦ ?_)
      (by simpa using hΔ_lim.const_mul (2 : ℝ))
    dsimp only [witnessRun]
    rw [(witness_tangential_and_critVal k).2]
    nlinarith [witnessR_pos k, (witnessA_bounds k).2]
  have hχ_lim : Tendsto witnessRun.χ atTop (𝓝 0) := by
    have hχ_eq : witnessRun.χ = fun k ↦ modCrit (critVal (witnessRun.mf k)
        (witnessRun.xSeq k + witnessRun.nSeq k)
        (approxLinearizedFeasibleSet (witnessRun.mh k) (witnessRun.mg k) (witnessRun.xSeq k))
        (normTwoSeminorm 2)) := by
      ext k
      rw [witnessRun.χ_def, witnessRun.ω_def, witnessRun.xN_def, witnessRun.linFeas_def]
      rfl
    rw [hχ_eq]; exact (tendsto_modCrit_zero_iff _).mp hω_lim
  have hkkt_recovered : twoParabolasProblem.IsMultiobjectiveKKT xBar := by
    obtain ⟨hfeas, hmfcq, -, -, -⟩ := twoParabolasProblem_x20_properties
    have hmodelsk := fun k ↦ (((isFullyLinearProblemModels_def ..).mp hmodels).2.2.2 k)
    refine kkt_of_inexact_quasiStationary_limit
      ⟨Set.univ, isOpen_univ, Set.mem_univ xBar, contDiffOn_twoParabolas_obj,
        fun i ↦ Fin.elim0 i,
        fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; exact contDiffOn_twoParabolas_ineq⟩
      witnessRun.iterate_mem_covering
      (fun k ↦ ⟨by simpa [witnessRun] using (witnessR_pos k).le,
        by simpa [witnessRun] using witnessRun.iterate_mem_covering k⟩)
      (fun k ↦ (hmodelsk k).1)
      (fun k ↦ (hmodelsk k).2.1)
      (fun k ↦ (hmodelsk k).2.2.1)
      (fun k ↦ (witnessRun.hnonrestore_normal k (Set.notMem_empty k)).1.mem)
      hx_lim tendsto_const_nhds hΔ_lim hfeas hω_lim hmfcq
  exact ⟨hCBS, hnorms, hmodels, hhess, hnormBdd, hsd, hne, hx_lim, hΔ_lim, hχ_lim, hkkt_recovered⟩

/-- Concrete infinite execution of the Criticality Routine at the KKT point `(2, 0)` of
`twoParabolasProblem` with geometrically shrinking radii `δ_j = (1/2)^j * (1/4)`. -/
noncomputable def witnessInfiniteCrit :
    CriticalityRoutineInfinite 2 2 0 1 witnessConstants
      (WithLp.toLp 2 ![2, 0]) (1 / 4) (normTwoSeminorm 2) (normTwoSeminorm 2) where
  hΔBar_pos := by norm_num
  δ j := (1 / 2 : ℝ) ^ j * (1 / 4)
  hδ0 := by norm_num
  hδ_step j := by dsimp [witnessConstants]; rw [pow_succ']; ring
  mf _ := twoParabolasProblem.obj
  mg _ := twoParabolasProblem.ineqCon
  mh _ := twoParabolasProblem.eqCon
  nStep _ := 0
  hnorm _ := by
    have h0 := witness_normalStep_zero 0 le_rfl
    rwa [add_zero] at h0
  hcomp j := by
    rw [isCompatibleNormalStep_iff, map_zero]
    have hδ : 0 ≤ (1 / 2 : ℝ) ^ j * (1 / 4) := by positivity
    exact mul_nonneg (mul_nonneg (by norm_num [witnessConstants]) hδ)
      (le_min zero_le_one (mul_nonneg (by norm_num [witnessConstants]) (Real.rpow_nonneg hδ _)))
  hloop_cond j := by
    obtain ⟨_, _, hkkt, _, _⟩ := twoParabolasProblem_x20_properties
    rw [add_zero, approxLinearizedFeasibleSet_eq_linearizedFeasibleSet,
      critVal_eq_exactLinSubproblemValue,
      exactLinSubproblemValue_eq_zero_of_isMultiobjectiveKKT hkkt,
      modCrit_apply, min_eq_right zero_le_one, mul_zero]
    positivity

/-- Verification of vanishing criticality and radius convergence for `witnessInfiniteCrit`. -/
theorem witnessInfiniteCrit_properties :
    (∀ j, witnessInfiniteCrit.chi j = 0) ∧
      Tendsto witnessInfiniteCrit.δ atTop (𝓝 0) ∧
      Tendsto witnessInfiniteCrit.chi atTop (𝓝 0) := by
  refine ⟨fun j ↦ ?_, witnessInfiniteCrit.tendsto_δ_zero,
    witnessInfiniteCrit.tendsto_chi_zero (isEquivNorm_normTwoSeminorm 2)⟩
  obtain ⟨_, _, hkkt, _, _⟩ := twoParabolasProblem_x20_properties
  rw [witnessInfiniteCrit.chi_def]
  dsimp [witnessInfiniteCrit]
  rw [add_zero, approxLinearizedFeasibleSet_eq_linearizedFeasibleSet,
    critVal_eq_exactLinSubproblemValue, exactLinSubproblemValue_eq_zero_of_isMultiobjectiveKKT hkkt]
  norm_num

/-- End-to-end instantiation of `quasiStationary_of_successful_restoration` and `convergence1` on
`witnessRun`, proving convergence of `witnessRun`'s iterates, infeasibility, criticality values,
radii, and normal steps to the feasible KKT limit `(2, 0)` of `twoParabolasProblem`. -/
theorem witnessRun_quasiStationary_and_kkt :
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ r, φ r ∉ witnessRun.restoreIndices) ∧
      Tendsto (witnessRun.xSeq ∘ φ) atTop (𝓝 xBar) ∧
      twoParabolasProblem.IsFeasible xBar ∧
      twoParabolasProblem.infeasibility xBar = 0 ∧
      Tendsto (witnessRun.θ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (witnessRun.χ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (witnessRun.χTwo ∘ φ) atTop (𝓝 0) ∧
      Tendsto (witnessRun.ΔSeq ∘ φ) atTop (𝓝 0) ∧
      Tendsto (witnessRun.nSeq ∘ φ) atTop (𝓝 0) ∧
      twoParabolasProblem.IsMultiobjectiveKKT xBar := by
  let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  obtain ⟨hCBS, hnorms, hmodels, hhess, hnormBdd, hsd, _, hx_full, _, _, _⟩ :=
    witnessRun_all_assumptions
  obtain ⟨xLim, φ, hφ_mono, hφ_nonR, hxLim_sub, hfeas, hθ0, hθ_lim, hχ_lim, hχTwo_lim, hΔ_lim,
      hn_lim, hkkt_of_mfcq⟩ :=
    quasiStationary_of_successful_restoration hCBS (.inr witnessRun)
      ⟨subset_rfl, hnorms, hmodels, hhess, hsd, hnormBdd⟩
  have hxLim_eq : xLim = xBar :=
    tendsto_nhds_unique hxLim_sub (hx_full.comp hφ_mono.tendsto_atTop)
  obtain ⟨_, hmfcq, -, -, -⟩ := twoParabolasProblem_x20_properties
  subst hxLim_eq
  exact ⟨φ, hφ_mono, hφ_nonR, hxLim_sub, hfeas, hθ0, hθ_lim, hχ_lim, hχTwo_lim, hΔ_lim, hn_lim,
    hkkt_of_mfcq hmfcq⟩

/-- End-to-end instantiation of `quasiStationary_of_successful_restoration` on
`witnessInfiniteCrit`, establishing feasibility, radius/criticality decay, and KKT optimality at
`(2, 0)` of `twoParabolasProblem`. -/
theorem witnessInfiniteCrit_quasiStationary_and_kkt :
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    twoParabolasProblem.IsFeasible xBar ∧
      twoParabolasProblem.infeasibility xBar = 0 ∧
      twoParabolasProblem.IsMultiobjectiveKKT xBar ∧
      Tendsto witnessInfiniteCrit.δ atTop (𝓝 0) ∧
      Tendsto witnessInfiniteCrit.chi atTop (𝓝 0) := by
  let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall xBar 1
  have hsmoothS : IsProblemSmoothOn twoParabolasProblem.obj twoParabolasProblem.ineqCon
      twoParabolasProblem.eqCon S 2 2 2 := by
    rw [isProblemSmoothOn_def, isSmoothLipGradFamilyOn_def, isSmoothLipGradFamilyOn_def,
      isSmoothLipGradFamilyOn_def]
    exact ⟨⟨by norm_num, isSmoothLipGradOn_twoParabolas_obj S⟩,
      ⟨by norm_num, fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0
        exact isSmoothLipGradOn_twoParabolas_ineq S⟩,
      ⟨by norm_num, fun i ↦ Fin.elim0 i⟩⟩
  have hCBS : AssClosedBoundedSmooth twoParabolasProblem S 2 2 2 :=
    (assClosedBoundedSmooth_iff ..).mpr ⟨S, isCompact_closedBall xBar 1, subset_rfl, hsmoothS⟩
  have hball : trustRegionBall (normTwoSeminorm 2) xBar (1 / 4) ⊆ S := by
    intro y hy
    rw [mem_trustRegionBall_iff, normTwoSeminorm_apply] at hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy.trans (by norm_num)
  have hfl_f : ∀ j : ℕ, IsFullyLinearVecOn twoParabolasProblem.obj (witnessInfiniteCrit.mf j) S
      xBar (witnessInfiniteCrit.δ j) (normTwoSeminorm 2) 4 4 2 := fun j ↦ by
    rw [isFullyLinearVecOn_def]
    exact ⟨by norm_num, by norm_num, by norm_num, fun l ↦
      isFullyLinearOn_exact_of_smooth S (isSmoothLipGradOn_twoParabolas_obj Set.univ l) xBar
        (witnessInfiniteCrit.δ_pos j)⟩
  have hfl_g : ∀ j : ℕ, IsFullyLinearVecOn twoParabolasProblem.ineqCon
      (witnessInfiniteCrit.mg j) S xBar (witnessInfiniteCrit.δ j) (normTwoSeminorm 2) 4 4 2 :=
    fun j ↦ by
      rw [isFullyLinearVecOn_def]
      refine ⟨by norm_num, by norm_num, by norm_num, fun l ↦ by
        obtain rfl : l = 0 := Subsingleton.elim l 0
        exact isFullyLinearOn_exact_of_smooth S (isSmoothLipGradOn_twoParabolas_ineq Set.univ) xBar
          (witnessInfiniteCrit.δ_pos j)⟩
  have hfl_h : ∀ j : ℕ, IsFullyLinearVecOn twoParabolasProblem.eqCon
      (witnessInfiniteCrit.mh j) S xBar (witnessInfiniteCrit.δ j) (normTwoSeminorm 2) 4 4 2 :=
    fun _ ↦ (isFullyLinearVecOn_def ..).mpr
      ⟨by norm_num, by norm_num, by norm_num, fun i ↦ Fin.elim0 i⟩
  obtain ⟨hfeas, hθ0, hδ, hχ, hkkt⟩ := quasiStationary_of_successful_restoration
    (c := 1) (Lf := 2) (Lg := 2) (Lh := 2)
    (ef := 4) (edotF := 4) (LhatF := 2) (eg := 4) (edotG := 4) (LhatG := 2)
    (eh := 4) (edotH := 4) (LhatH := 2) (H := 2) hCBS
    (.inl ⟨xBar, 1 / 4, normTwoSeminorm 2, normTwoSeminorm 2, witnessInfiniteCrit⟩)
    ⟨hball, isEquivNorm_normTwoSeminorm 2, isEquivNorm_normTwoSeminorm 2,
      hfl_f, hfl_g, hfl_h,
      fun _ ↦ (isInterpolatingVecAt_def ..).mpr fun _ ↦ rfl,
      fun _ ↦ (isInterpolatingVecAt_def ..).mpr fun i ↦ Fin.elim0 i⟩
  obtain ⟨_, hmfcq, -, -, -⟩ := twoParabolasProblem_x20_properties
  exact ⟨hfeas, hθ0, hkkt hmfcq, hδ, hχ⟩

/-- Concrete non-vacuity instantiation of literal Lemma 21
(`kkt_of_algorithmic_quasiStationary_limit`) and `tendsto_normalStep_zero_of_hasMFCQ` on the
non-degenerate `witnessRun` sequence `x_k = (2 + 2^{-(k+2)}, 0) → (2, 0)`. -/
theorem witnessRun_algorithmic_kkt :
    twoParabolasProblem.IsMultiobjectiveKKT (WithLp.toLp 2 ![2, 0]) := by
  let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  obtain ⟨_, _, hmodels, _, _, _, _, hx_lim, hΔ_lim, hχ_lim, _⟩ := witnessRun_all_assumptions
  obtain ⟨hfeas, hmfcq, -, -, -⟩ := twoParabolasProblem_x20_properties
  have hCf : ∀ l : Fin 2, ContDiff ℝ 2 (twoParabolasProblem.obj l) :=
    fun l ↦ contDiffOn_univ.mp (contDiffOn_twoParabolas_obj l)
  have hCh : ∀ i : Fin 0, ContDiff ℝ 2 (twoParabolasProblem.eqCon i) := fun i ↦ Fin.elim0 i
  have hCg : ∀ j : Fin 1, ContDiff ℝ 2 (twoParabolasProblem.ineqCon j) := fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact contDiffOn_univ.mp contDiffOn_twoParabolas_ineq
  have hmodelsk := fun k ↦ (((isFullyLinearProblemModels_def ..).mp hmodels).2.2.2 k)
  have hω_lim : Tendsto (fun k ↦ critVal twoParabolasProblem.obj
      (witnessRun.xSeq k + witnessRun.nSeq k)
      (approxLinearizedFeasibleSet (witnessRun.mh k) (witnessRun.mg k) (witnessRun.xSeq k))
      (normTwoSeminorm 2)) atTop (𝓝 0) := by
    have hχ_eq : witnessRun.χ = fun k ↦ modCrit (critVal twoParabolasProblem.obj
        (witnessRun.xSeq k + witnessRun.nSeq k)
        (approxLinearizedFeasibleSet (witnessRun.mh k) (witnessRun.mg k) (witnessRun.xSeq k))
        (normTwoSeminorm 2)) := by
      ext k
      rw [witnessRun.χ_def, witnessRun.ω_def, witnessRun.xN_def, witnessRun.linFeas_def]
      rfl
    exact (tendsto_modCrit_zero_iff _).mpr (hχ_eq ▸ hχ_lim)
  have hcrit_inf : Tendsto (fun k ↦ critVal twoParabolasProblem.obj
      (witnessRun.xSeq k + witnessRun.nSeq k)
      (approxLinearizedFeasibleSet (witnessRun.mh k) (witnessRun.mg k) (witnessRun.xSeq k))
      (normInfSeminorm 2)) atTop (𝓝 0) := by
    have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    refine squeeze_zero (fun k ↦ critVal_nonneg
        (witnessRun.hnonrestore_normal k (Set.notMem_empty k)).1.mem
        (isEquivNorm_normInfSeminorm 2)) (fun k ↦ ?_)
      (by simpa using hω_lim.const_mul (Real.sqrt 2))
    have h1 := (critVal_equiv_normTwo_sharp (mf := twoParabolasProblem.obj)
      (witnessRun.hnonrestore_normal k (Set.notMem_empty k)).1.mem
      (convex_approxLinearizedFeasibleSet (witnessRun.mh k) (witnessRun.mg k)
        (witnessRun.xSeq k))
      (by simpa using isEquivNorm_normInfSeminorm (n := 2))).1
    rwa [one_div, inv_mul_le_iff₀ hsqrt_pos] at h1
  exact kkt_of_algorithmic_quasiStationary_limit hCf hCh hCg
    witnessRun.iterate_mem_covering (fun k ↦ (witnessRun.hΔ_pos k).le)
    (fun k ↦ (hmodelsk k).2.1) (fun k ↦ (hmodelsk k).2.2.1)
    (fun k ↦ (hmodelsk k).2.2.2.2.1) (fun k ↦ (hmodelsk k).2.2.2.2.2)
    (fun k ↦ (witnessRun.hnonrestore_normal k (Set.notMem_empty k)).1)
    hx_lim hΔ_lim hfeas hcrit_inf hmfcq

end IntendedDomainWitnesses

end Papers.arxiv_2208_12094
