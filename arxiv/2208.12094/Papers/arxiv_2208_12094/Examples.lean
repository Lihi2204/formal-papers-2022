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

public import Papers.arxiv_2208_12094.Optimality

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Numerical Examples and Concrete Intended-Domain Witnesses

Formalization of the analytical benchmark examples from Manuel Berkemeier and Sebastian Peitz
(*Multi-Objective Trust-Region Filter Method for Nonlinear Constraints using Inexact
Gradients*, `arXiv:2208.12094v2`), covering the constrained two-parabolas benchmark.

## Main declarations

- `Papers.arxiv_2208_12094.twoParabolasProblem`,
  `Papers.arxiv_2208_12094.twoParabolasProblem_assSmoothOn`,
  `Papers.arxiv_2208_12094.twoParabolasProblem_x20_properties`,
  `Papers.arxiv_2208_12094.twoParabolasProblem_xm10_properties`,
  `Papers.arxiv_2208_12094.rawInfeasibility_counterexample_x20`.

## Source correspondence

Anchored to (`arXiv:2208.12094v2`):
`multiobjective_trust_region_filter_method_for_nonlinear_constraints_using_inexact_gradients.tex`

- Section 6.1 constrained two-parabolas problem (`.tex:4271-4404`): `twoParabolasProblem`,
  `twoParabolasProblem_assSmoothOn`, `twoParabolasProblem_x20_properties`,
  `twoParabolasProblem_xm10_properties`, `rawInfeasibility_counterexample_x20`.

## Formalization Notes

1. **Unclamped constraint violation (`rawInfeasibility_counterexample_x20`)**:
   At the strictly feasible Pareto-optimal point `(2, 0)` of `twoParabolasProblem`, the unclamped
   expression `rawInfeasibility` equals `-3 < 0`, contradicting `θ(x) ≥ 0` and normal-step bounds
   `‖n‖ ≤ c_ubn θ(x)`.
-/

public section

open scoped Gradient

namespace Papers.arxiv_2208_12094

section TwoParabolasExample

private noncomputable abbrev proj2 (i : Fin 2) : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.proj (𝕜 := ℝ) i

/-- Constrained two-parabolas test problem:
minimize `[(x₁ - 2)² + (x₂ - 1)², (x₁ - 2)² + (x₂ + 1)²]` subject to `1 - x₁² - x₂² ≤ 0`. -/
def twoParabolasProblem : MultiobjectiveProblem 2 2 0 1 where
  obj l x := if l = 0 then (x 0 - 2) ^ 2 + (x 1 - 1) ^ 2 else (x 0 - 2) ^ 2 + (x 1 + 1) ^ 2
  eqCon i _ := Fin.elim0 i
  ineqCon _ x := 1 - x 0 ^ 2 - x 1 ^ 2

@[simp] theorem twoParabolasProblem_obj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    twoParabolasProblem.obj 0 x = (x 0 - 2) ^ 2 + (x 1 - 1) ^ 2 := by rfl

@[simp] theorem twoParabolasProblem_obj_one (x : EuclideanSpace ℝ (Fin 2)) :
    twoParabolasProblem.obj 1 x = (x 0 - 2) ^ 2 + (x 1 + 1) ^ 2 := by rfl

@[simp] theorem twoParabolasProblem_ineqCon_zero (x : EuclideanSpace ℝ (Fin 2)) :
    twoParabolasProblem.ineqCon 0 x = 1 - x 0 ^ 2 - x 1 ^ 2 := by rfl

private lemma gradient_twoParabolas_helper (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - a) ^ 2 + (y 1 - b) ^ 2) x =
      WithLp.toLp 2 ![2 * (x 0 - a), 2 * (x 1 - b)] := by
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - a) ^ 2)
      ((2 * (x 0 - a)) • proj2 0) x := by
    refine (((proj2 0).hasFDerivAt.sub_const a).pow 2).congr_fderiv ?_
    ext d; simp [proj2, smul_eq_mul]
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1 - b) ^ 2)
      ((2 * (x 1 - b)) • proj2 1) x := by
    refine (((proj2 1).hasFDerivAt.sub_const b).pow 2).congr_fderiv ?_
    ext d; simp [proj2, smul_eq_mul]
  have hf := hf0.fun_add hf1
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, hf.fderiv]
  ext d; rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]; simp [proj2, smul_eq_mul, mul_comm]

/-- Exact gradient of the first objective of `twoParabolasProblem`. -/
theorem gradient_twoParabolasProblem_obj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (twoParabolasProblem.obj 0) x = WithLp.toLp 2 ![2 * (x 0 - 2), 2 * (x 1 - 1)] :=
  gradient_twoParabolas_helper 2 1 x

/-- Exact gradient of the second objective of `twoParabolasProblem`. -/
theorem gradient_twoParabolasProblem_obj_one (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (twoParabolasProblem.obj 1) x = WithLp.toLp 2 ![2 * (x 0 - 2), 2 * (x 1 + 1)] := by
  have hfun : twoParabolasProblem.obj 1 =
      fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - 2) ^ 2 + (y 1 - (-1)) ^ 2 := by
    ext y; simp [sub_neg_eq_add]
  rw [hfun, gradient_twoParabolas_helper 2 (-1) x]; ext i; fin_cases i <;> simp

/-- Exact gradient of the inequality constraint of `twoParabolasProblem`. -/
theorem gradient_twoParabolasProblem_ineqCon (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (twoParabolasProblem.ineqCon 0) x = WithLp.toLp 2 ![-2 * x 0, -2 * x 1] := by
  have hf0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2) ((2 * x 0) • proj2 0) x := by
    refine ((proj2 0).hasFDerivAt.pow 2).congr_fderiv ?_
    ext d; simp [proj2, smul_eq_mul]
  have hf1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2) ((2 * x 1) • proj2 1) x := by
    refine ((proj2 1).hasFDerivAt.pow 2).congr_fderiv ?_
    ext d; simp [proj2, smul_eq_mul]
  have hf : HasFDerivAt (twoParabolasProblem.ineqCon 0)
      (-((2 * x 0) • proj2 0) - (2 * x 1) • proj2 1) x := by
    have hc : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x
    refine ((hc.fun_sub hf0).fun_sub hf1).congr_fderiv ?_
    ext d; simp [smul_eq_mul]
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective
  rw [toDual_gradient, hf.fderiv]
  ext d
  rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two]
  simp [proj2, smul_eq_mul, mul_comm]; ring

/-- `twoParabolasProblem` satisfies the smoothness and Lipschitz-gradient regularity assumption
`AssSmoothOn` on its feasible set (and in fact on `Set.univ`). -/
theorem twoParabolasProblem_assSmoothOn :
    twoParabolasProblem.AssSmoothOn twoParabolasProblem.feasibleSet := by
  rw [MultiobjectiveProblem.assSmoothOn_iff]
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    fin_cases l
    · exact (((((proj2 0).contDiff.sub contDiff_const).pow 2).add
        (((proj2 1).contDiff.sub contDiff_const).pow 2)).contDiffOn)
    · exact (((((proj2 0).contDiff.sub contDiff_const).pow 2).add
        (((proj2 1).contDiff.add contDiff_const).pow 2)).contDiffOn)
  · intro i; exact Fin.elim0 i
  · intro j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    exact (((contDiff_const.sub ((proj2 0).contDiff.pow 2)).sub
      ((proj2 1).contDiff.pow 2)).contDiffOn)
  · intro l
    refine ⟨2, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    have hdiff : gradient (twoParabolasProblem.obj l) x - gradient (twoParabolasProblem.obj l) y =
        (2 : ℝ) • (x - y) := by
      ext k
      fin_cases l
      · fin_cases k <;> simp [gradient_twoParabolasProblem_obj_zero] <;> ring
      · fin_cases k <;> simp [gradient_twoParabolasProblem_obj_one] <;> ring
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    rfl
  · intro i; exact Fin.elim0 i
  · intro j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    refine ⟨2, LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_⟩
    have hdiff : gradient (twoParabolasProblem.ineqCon 0) x -
        gradient (twoParabolasProblem.ineqCon 0) y = (-2 : ℝ) • (x - y) := by
      ext k
      fin_cases k <;> simp [gradient_twoParabolasProblem_ineqCon] <;> ring
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_smul, show ‖(-2 : ℝ)‖ = 2 by norm_num]
    rfl

private lemma twoParabolas_x20_feasible :
    twoParabolasProblem.IsFeasible (WithLp.toLp 2 ![2, 0]) := by
  rw [MultiobjectiveProblem.isFeasible_iff]
  refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp only [twoParabolasProblem_ineqCon_zero]; norm_num

/-- At `(2, 0)`, `twoParabolasProblem` is feasible, satisfies MFCQ, is a multi-objective KKT
point, is Pareto-critical, and is globally Pareto-optimal. -/
theorem twoParabolasProblem_x20_properties :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    twoParabolasProblem.IsFeasible x ∧ twoParabolasProblem.HasMFCQ x ∧
    twoParabolasProblem.IsMultiobjectiveKKT x ∧ twoParabolasProblem.IsParetoCritical x ∧
    twoParabolasProblem.IsGlobalParetoOptimal x := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hfeas : twoParabolasProblem.IsFeasible x := twoParabolas_x20_feasible
  have hact : twoParabolasProblem.activeSet x = ∅ := by
    ext j; obtain rfl : j = 0 := Subsingleton.elim j 0
    simp only [MultiobjectiveProblem.mem_activeSet_iff, twoParabolasProblem_ineqCon_zero,
      Set.mem_empty_iff_false, iff_false]
    norm_num [x]
  have hmfcq : twoParabolasProblem.HasMFCQ x := by
    rw [MultiobjectiveProblem.hasMFCQ_iff]
    exact ⟨linearIndependent_empty_type, 0, fun i ↦ Fin.elim0 i,
      fun j hj ↦ False.elim (by rwa [hact] at hj)⟩
  have hkkt : twoParabolasProblem.IsMultiobjectiveKKT x := by
    rw [MultiobjectiveProblem.isMultiobjectiveKKT_iff]
    have hx_mem : x ∈ twoParabolasProblem.feasibleSet :=
      (MultiobjectiveProblem.mem_feasibleSet_iff _).mpr hfeas
    refine ⟨hfeas,
      fun l ↦ twoParabolasProblem_assSmoothOn.differentiableAt_obj hx_mem l,
      fun i ↦ Fin.elim0 i,
      fun j ↦ twoParabolasProblem_assSmoothOn.differentiableAt_ineqCon hx_mem j,
      ![1 / 2, 1 / 2], Fin.elim0, ![0],
      fun l ↦ by fin_cases l <;> norm_num, by norm_num, fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0; norm_num,
      fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp, ?_⟩
    ext k
    fin_cases k <;>
      simp [x, Fin.sum_univ_two, gradient_twoParabolasProblem_obj_zero,
        gradient_twoParabolasProblem_obj_one]
  have hcrit : twoParabolasProblem.IsParetoCritical x := hkkt.isParetoCritical
  have hglob : twoParabolasProblem.IsGlobalParetoOptimal x := by
    rw [MultiobjectiveProblem.isGlobalParetoOptimal_iff]
    refine ⟨hfeas, fun y _ hlt ↦ ?_⟩
    have hle := hlt.le
    have h0 : (y 0 - 2) ^ 2 + (y 1 - 1) ^ 2 ≤ 1 := by simpa [x, twoParabolasProblem] using hle 0
    have h1 : (y 0 - 2) ^ 2 + (y 1 + 1) ^ 2 ≤ 1 := by simpa [x, twoParabolasProblem] using hle 1
    have hsum : 2 * (y 0 - 2) ^ 2 + 2 * y 1 ^ 2 + 2 ≤ 2 := by linarith
    have hy0 : y 0 = 2 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0 - 2)]
    have hy1 : y 1 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0 - 2)]
    have hyx : y = x := by ext i; fin_cases i <;> simp [x, hy0, hy1]
    rw [hyx] at hlt; exact lt_irrefl _ hlt
  exact ⟨hfeas, hmfcq, hkkt, hcrit, hglob⟩

/-- At `(-1, 0)` on the unit circle boundary, `twoParabolasProblem` is feasible with active
constraint `0`, satisfies MFCQ, is a multi-objective KKT point, and is Pareto-critical. -/
theorem twoParabolasProblem_xm10_properties :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    twoParabolasProblem.IsFeasible x ∧ (0 : Fin 1) ∈ twoParabolasProblem.activeSet x ∧
    twoParabolasProblem.HasMFCQ x ∧ twoParabolasProblem.IsMultiobjectiveKKT x ∧
    twoParabolasProblem.IsParetoCritical x := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  have hfeas : twoParabolasProblem.IsFeasible x := by
    rw [MultiobjectiveProblem.isFeasible_iff]
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0; simp [twoParabolasProblem, x]
  have hact : (0 : Fin 1) ∈ twoParabolasProblem.activeSet x := by simp [twoParabolasProblem, x]
  have hmfcq : twoParabolasProblem.HasMFCQ x := by
    rw [MultiobjectiveProblem.hasMFCQ_iff]
    refine ⟨linearIndependent_empty_type, WithLp.toLp 2 ![-1, 0],
      fun i ↦ Fin.elim0 i, fun j _ ↦ ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim j 0
    rw [gradient_twoParabolasProblem_ineqCon, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    norm_num [x]
  have hkkt : twoParabolasProblem.IsMultiobjectiveKKT x := by
    rw [MultiobjectiveProblem.isMultiobjectiveKKT_iff]
    have hx_mem : x ∈ twoParabolasProblem.feasibleSet :=
      (MultiobjectiveProblem.mem_feasibleSet_iff _).mpr hfeas
    refine ⟨hfeas,
      fun l ↦ twoParabolasProblem_assSmoothOn.differentiableAt_obj hx_mem l,
      fun i ↦ Fin.elim0 i,
      fun j ↦ twoParabolasProblem_assSmoothOn.differentiableAt_ineqCon hx_mem j,
      ![1 / 2, 1 / 2], Fin.elim0, ![3],
      fun l ↦ by fin_cases l <;> norm_num, by norm_num, fun j ↦ by
        obtain rfl : j = 0 := Subsingleton.elim j 0; norm_num,
      fun j ↦ by obtain rfl : j = 0 := Subsingleton.elim j 0; simp [twoParabolasProblem, x], ?_⟩
    ext k
    fin_cases k
    · simp [x, Fin.sum_univ_two, gradient_twoParabolasProblem_obj_zero,
        gradient_twoParabolasProblem_obj_one, gradient_twoParabolasProblem_ineqCon]
      norm_num
    · simp [x, Fin.sum_univ_two, gradient_twoParabolasProblem_obj_zero,
        gradient_twoParabolasProblem_obj_one, gradient_twoParabolasProblem_ineqCon]
  have hcrit : twoParabolasProblem.IsParetoCritical x := hkkt.isParetoCritical
  exact ⟨hfeas, hact, hmfcq, hkkt, hcrit⟩

/-- Counterexample to the unclamped infeasibility definition: at the strictly feasible
Pareto-optimal point `(2, 0)` of `twoParabolasProblem`, `rawInfeasibility` equals `-3 < 0`
(making `0 ≤ n_norm ≤ c_ubn * rawInfeasibility x` impossible for any `c_ubn > 0`), whereas the
clamped `infeasibility` equals `0`. -/
theorem rawInfeasibility_counterexample_x20 :
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    twoParabolasProblem.infeasibility x = 0 ∧ twoParabolasProblem.rawInfeasibility x = -3 ∧
    twoParabolasProblem.rawInfeasibility x < 0 ∧
    ∀ c_ubn > 0, ∀ n_norm ≥ 0, ¬ (n_norm ≤ c_ubn * twoParabolasProblem.rawInfeasibility x) := by
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hinf : twoParabolasProblem.infeasibility x = 0 :=
    (twoParabolasProblem.infeasibility_eq_zero_iff x).mpr twoParabolas_x20_feasible
  have hraw : twoParabolasProblem.rawInfeasibility x = -3 := by
    rw [MultiobjectiveProblem.rawInfeasibility_eq_sup'_ineq]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro j _; obtain rfl : j = 0 := Subsingleton.elim j 0
      simp only [twoParabolasProblem_ineqCon_zero]; norm_num [x]
    · have h0 := Finset.le_sup' (fun j ↦ twoParabolasProblem.ineqCon j x)
        (Finset.mem_univ (0 : Fin 1))
      have hval : (-3 : ℝ) ≤ twoParabolasProblem.ineqCon 0 x := by
        simp only [twoParabolasProblem_ineqCon_zero]; norm_num [x]
      exact hval.trans h0
  refine ⟨hinf, hraw, by linarith, fun c hc n_norm hn hle ↦ ?_⟩
  rw [hraw] at hle; linarith

end TwoParabolasExample

end Papers.arxiv_2208_12094
