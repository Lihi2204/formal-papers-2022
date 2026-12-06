module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloy Garcia, Isaac Weintraub, David W.
   Casbeer, Meir Pachter, "Optimal Strategies for the Game of Protecting a Plane in 3-D",
   arXiv:2202.01826v1, https://arxiv.org/abs/2202.01826. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

import Papers.arxiv_2202_01826.ConvexityBridge
public import Papers.arxiv_2202_01826.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Optimal State-Feedback Strategies, Value Function, and HJI Verification

Formalizes Section III of `arXiv:2202.01826v1`: dominance half-spaces
(`Eq. (11)`–`Eq. (13)`), algebraic cofactor identities (`Eq. (18)`,
`Eq. (22)`, `Eq. (32)`, `Eq. (36)`), unique characterization of
the optimal interception point `I^*(x)`, gradient and `C¹` regularity of the Value function
`V(x)` (`Eq. (45)`–`Eq. (47)`), Hamilton–Jacobi–Isaacs (HJI) PDE verification,
minimax saddle-point derivation on `interior (ℛ_p ∩ ℬ_{xy})`, and closed-loop straight-line
optimal trajectory synthesis.

## Main declarations

- `bisectorPlaneFn_eq_half_dist_sq_sub`, `bisectorPlaneFn_eq_zero_iff_dist_eq`,
  `mem_evaderHalfSpace_iff_dist_lt`, `mem_evaderReachableRegion_iff_forall_dist_lt`:
  geometric characterization of the dominance half-spaces `ℰ_i` and reachable region `ℰ`
  (`Eq. (11)`–`Eq. (13)`).
- `nu_sum_sub_nuE`, `mu_sum_sub_muE`, `eta_sum_sub_etaE`, `detLambda_eq_matrix_det`,
  `muE_mul_nu_sub_nuE_mul_mu_zero`: exact determinant and cofactor identities.
- `bisectorPlaneFn_interceptionPoint_eq_zero`, `interceptionPoint_unique`,
  `distP_eq_distE`, `distE_pos`, `optStrategyE_mem_controlSet`, `optStrategyP_mem_controlSet`:
  existence, uniqueness, equidistance, and unit-speed admissibility of `I^*(x)` and
  `(u_E^*(x), u_i^*(x))`.
- `valueFnFDeriv`, `hasFDerivAt_valueFn`, `contDiffOn_valueFn`, `valueFn_satisfies_hji`,
  `valueFn_satisfies_minimax_hji_of_pos`, `valueFn_satisfies_minimax_hji`,
  `optimal_feedback_trajectory_captures`: Theorem 2.

## Source correspondence

- `GPlane3D.tex`: Section III (Theorem 2, lines 217–436).

## Formalization Notes

- In `GPlane3D.tex` lines 374 and 383 (proof of Theorem 2), the factor `(y_1 - y_2) Λ` in the
  `R_3²` cofactor identity was printed as `(y_3 - y_1) Λ`. The corrected identity
  `μ_E ν_3 - ν_E μ_3 - (y_1 - y_2) Λ = 0` is proved below and used to derive `Eq. (45)`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2202_01826

/-! ### Dominance Half-Spaces (`Eq. (11)`–`Eq. (13)`) -/

private lemma point3_norm_sq (p : Point3) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq]

/-- The bisector plane functional `H_i(x, p)` equals `(‖p - x_i‖₂² - ‖p - x_E‖₂²) / 2`
(`Eq. (11)`). -/
theorem bisectorPlaneFn_eq_half_dist_sq_sub (x : State) (i : Fin 3) (p : Point3) :
    bisectorPlaneFn x i p = (‖p - x.2 i‖ ^ 2 - ‖p - x.1‖ ^ 2) / 2 := by
  simp only [bisectorPlaneFn_def, point3_norm_sq, PiLp.sub_apply]
  ring

/-- `H_i(x, p) = 0` holds if and only if `p` is equidistant from `x_E` and `x_i`. -/
theorem bisectorPlaneFn_eq_zero_iff_dist_eq (x : State) (i : Fin 3) (p : Point3) :
    bisectorPlaneFn x i p = 0 ↔ ‖p - x.1‖ = ‖p - x.2 i‖ := by
  rw [bisectorPlaneFn_eq_half_dist_sq_sub]
  constructor
  · intro h
    have hsq : ‖p - x.1‖ ^ 2 = ‖p - x.2 i‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (p - x.1), norm_nonneg (p - x.2 i)]
  · intro h
    rw [h, sub_self, zero_div]

/-- `p ∈ ℰ_i(x)` if and only if `‖p - x_E‖₂ < ‖p - x_i‖₂` (`Eq. (12)`). -/
theorem mem_evaderHalfSpace_iff_dist_lt (x : State) (i : Fin 3) (p : Point3) :
    p ∈ evaderHalfSpace x i ↔ ‖p - x.1‖ < ‖p - x.2 i‖ := by
  rw [mem_evaderHalfSpace_iff, bisectorPlaneFn_eq_half_dist_sq_sub]
  constructor
  · intro h
    have hsq : ‖p - x.1‖ ^ 2 < ‖p - x.2 i‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (p - x.1), norm_nonneg (p - x.2 i)]
  · intro h
    have hsq : ‖p - x.1‖ ^ 2 < ‖p - x.2 i‖ ^ 2 := by
      nlinarith [norm_nonneg (p - x.1), norm_nonneg (p - x.2 i)]
    linarith

/-- `p ∈ ℰ(x)` if and only if `E` is strictly closer to `p` than all three pursuers
(`Eq. (13)`). -/
theorem mem_evaderReachableRegion_iff_forall_dist_lt (x : State) (p : Point3) :
    p ∈ evaderReachableRegion x ↔ ∀ i : Fin 3, ‖p - x.1‖ < ‖p - x.2 i‖ := by
  rw [mem_evaderReachableRegion_iff]
  exact forall_congr' fun i ↦
    (mem_evaderHalfSpace_iff x i p).symm.trans (mem_evaderHalfSpace_iff_dist_lt x i p)

/-! ### Determinant and Cofactor Algebraic Identities -/

/-- Exact cofactor sum identity `ν_1 + ν_2 + ν_3 - ν_E = 0` (`GPlane3D.tex`, line 434). -/
theorem nu_sum_sub_nuE (x : State) :
    nu x 0 + nu x 1 + nu x 2 - nuE x = 0 := by
  simp only [nu_zero, nu_one, nu_two, nuE_def]
  ring

/-- Exact cofactor sum identity `μ_1 + μ_2 + μ_3 - μ_E = 0`. -/
theorem mu_sum_sub_muE (x : State) :
    mu x 0 + mu x 1 + mu x 2 - muE x = 0 := by
  simp only [mu_zero, mu_one, mu_two, muE_def]
  ring

/-- Exact cofactor sum identity `η_1 + η_2 + η_3 - η_E = 0`. -/
theorem eta_sum_sub_etaE (x : State) :
    eta x 0 + eta x 1 + eta x 2 - etaE x = 0 := by
  simp only [eta_zero, eta_one, eta_two, etaE_def]
  ring

/-- `Λ(x)` equals the `3 × 3` determinant of the relative position matrix
`[(x_E - x_1), (x_E - x_2), (x_E - x_3)]ᵀ` (`Eq. (22)`). -/
theorem detLambda_eq_matrix_det (x : State) :
    detLambda x =
      Matrix.det (Matrix.of fun i j : Fin 3 ↦ x.1 j - x.2 i j) := by
  rw [Matrix.det_fin_three]
  simp only [detLambda_def, Matrix.of_apply]
  ring

/-- Row-wise cofactor expansion of `Λ(x)` against `(μ_E, η_E, ν_E)`. -/
theorem detLambda_eq_cofactor_E (x : State) (i : Fin 3) :
    (x.1 0 - x.2 i 0) * muE x + (x.1 1 - x.2 i 1) * etaE x + (x.1 2 - x.2 i 2) * nuE x =
      detLambda x := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, muE_def, etaE_def,
    nuE_def, detLambda_def] <;> ring

/-- Diagonal cofactor expansion of `Λ(x)` against `(μ_i, η_i, ν_i)`. -/
theorem detLambda_eq_cofactor_P (x : State) (i : Fin 3) :
    (x.1 0 - x.2 i 0) * mu x i + (x.1 1 - x.2 i 1) * eta x i + (x.1 2 - x.2 i 2) * nu x i =
      detLambda x := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mu_zero, mu_one, mu_two,
    eta_zero, eta_one, eta_two, nu_zero, nu_one, nu_two, detLambda_def] <;> ring

/-- Off-diagonal cofactor orthogonality for `(μ_i, η_i, ν_i)`. -/
theorem cofactor_P_orthog (x : State) {i j : Fin 3} (hij : j ≠ i) :
    (x.1 0 - x.2 j 0) * mu x i + (x.1 1 - x.2 j 1) * eta x i + (x.1 2 - x.2 j 2) * nu x i = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false] <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, mu_zero, mu_one, mu_two, eta_zero,
      eta_one, eta_two, nu_zero, nu_one, nu_two] <;> ring

/-- Plücker cofactor identities for `x_E`-derivatives (`GPlane3D.tex`, lines 381–383, with the
corrected `(y_1 - y_2) Λ` factor for `i = 2`). -/
theorem muE_mul_nu_sub_nuE_mul_mu_zero (x : State) :
    muE x * nu x 0 - nuE x * mu x 0 - (x.2 1 1 - x.2 2 1) * detLambda x = 0 ∧
    muE x * nu x 1 - nuE x * mu x 1 - (x.2 2 1 - x.2 0 1) * detLambda x = 0 ∧
    muE x * nu x 2 - nuE x * mu x 2 - (x.2 0 1 - x.2 1 1) * detLambda x = 0 := by
  simp only [muE_def, nuE_def, mu_zero, mu_one, mu_two, nu_zero, nu_one, nu_two, detLambda_def]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Plücker cofactor identities for `y_E`-derivatives. -/
theorem etaE_mul_nu_sub_nuE_mul_eta_zero (x : State) :
    etaE x * nu x 0 - nuE x * eta x 0 - (x.2 2 0 - x.2 1 0) * detLambda x = 0 ∧
    etaE x * nu x 1 - nuE x * eta x 1 - (x.2 0 0 - x.2 2 0) * detLambda x = 0 ∧
    etaE x * nu x 2 - nuE x * eta x 2 - (x.2 1 0 - x.2 0 0) * detLambda x = 0 := by
  simp only [etaE_def, nuE_def, eta_zero, eta_one, eta_two, nu_zero, nu_one, nu_two, detLambda_def]
  refine ⟨?_, ?_, ?_⟩ <;> ring

private lemma cofactor_P_cross_identities (x : State) :
    (mu x 0 * nu x 1 - nu x 0 * mu x 1 = (x.2 2 1 - x.1 1) * detLambda x) ∧
    (mu x 0 * nu x 2 - nu x 0 * mu x 2 = (x.1 1 - x.2 1 1) * detLambda x) ∧
    (mu x 1 * nu x 0 - nu x 1 * mu x 0 = (x.1 1 - x.2 2 1) * detLambda x) ∧
    (mu x 1 * nu x 2 - nu x 1 * mu x 2 = (x.2 0 1 - x.1 1) * detLambda x) ∧
    (mu x 2 * nu x 0 - nu x 2 * mu x 0 = (x.2 1 1 - x.1 1) * detLambda x) ∧
    (mu x 2 * nu x 1 - nu x 2 * mu x 1 = (x.1 1 - x.2 0 1) * detLambda x) ∧
    (eta x 0 * nu x 1 - nu x 0 * eta x 1 = (x.1 0 - x.2 2 0) * detLambda x) ∧
    (eta x 0 * nu x 2 - nu x 0 * eta x 2 = (x.2 1 0 - x.1 0) * detLambda x) ∧
    (eta x 1 * nu x 0 - nu x 1 * eta x 0 = (x.2 2 0 - x.1 0) * detLambda x) ∧
    (eta x 1 * nu x 2 - nu x 1 * eta x 2 = (x.1 0 - x.2 0 0) * detLambda x) ∧
    (eta x 2 * nu x 0 - nu x 2 * eta x 0 = (x.1 0 - x.2 1 0) * detLambda x) ∧
    (eta x 2 * nu x 1 - nu x 2 * eta x 1 = (x.2 0 0 - x.1 0) * detLambda x) := by
  simp only [mu_zero, mu_one, mu_two, nu_zero, nu_one, nu_two, eta_zero, eta_one, eta_two,
    detLambda_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-! ### Unique Optimal Interception Point and Equidistance -/

/-- When `Λ(x) ≠ 0`, the optimal interception point `I^*(x) = (x^*(x), y^*(x), V(x))` lies on
all three bisector planes `H_i(x, I^*(x)) = 0` (`GPlane3D.tex`, line 345). -/
theorem bisectorPlaneFn_interceptionPoint_eq_zero {x : State} (hlam : detLambda x ≠ 0)
    (i : Fin 3) :
    bisectorPlaneFn x i (interceptionPoint x) = 0 := by
  have h2lam : 2 * detLambda x ≠ 0 := mul_ne_zero two_ne_zero hlam
  simp only [bisectorPlaneFn_def, interceptionPoint_apply_zero, interceptionPoint_apply_one,
    interceptionPoint_apply_two, xOpt_def, yOpt_def, valueFn_def]
  field_simp
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, muE_def, etaE_def, nuE_def, mu_zero,
      mu_one, mu_two, eta_zero, eta_one, eta_two, nu_zero, nu_one, nu_two, detLambda_def] <;> ring

/-- When `Λ(x) ≠ 0`, `I^*(x)` is the unique point in `ℝ³` satisfying `H_i(x, p) = 0` for
`i = 1, 2, 3` (`GPlane3D.tex`, line 345). -/
theorem interceptionPoint_unique {x : State} (hlam : detLambda x ≠ 0) (p : Point3) :
    (∀ i : Fin 3, bisectorPlaneFn x i p = 0) ↔ p = interceptionPoint x := by
  constructor
  · intro hp
    have h2lam : 2 * detLambda x ≠ 0 := mul_ne_zero two_ne_zero hlam
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    simp only [bisectorPlaneFn_def] at h0 h1 h2
    ext j
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [interceptionPoint_apply_zero, xOpt_def, eq_div_iff h2lam]
      have hcomb : mu x 0 * ((x.1 0 - x.2 0 0) * p 0 + (x.1 1 - x.2 0 1) * p 1 +
          (x.1 2 - x.2 0 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 0‖ ^ 2) / 2) +
        mu x 1 * ((x.1 0 - x.2 1 0) * p 0 + (x.1 1 - x.2 1 1) * p 1 +
          (x.1 2 - x.2 1 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 1‖ ^ 2) / 2) +
        mu x 2 * ((x.1 0 - x.2 2 0) * p 0 + (x.1 1 - x.2 2 1) * p 1 +
          (x.1 2 - x.2 2 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 2‖ ^ 2) / 2) = 0 := by
        rw [h0, h1, h2]; ring
      have hid : 2 * (mu x 0 * ((x.1 0 - x.2 0 0) * p 0 + (x.1 1 - x.2 0 1) * p 1 +
          (x.1 2 - x.2 0 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 0‖ ^ 2) / 2) +
        mu x 1 * ((x.1 0 - x.2 1 0) * p 0 + (x.1 1 - x.2 1 1) * p 1 +
          (x.1 2 - x.2 1 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 1‖ ^ 2) / 2) +
        mu x 2 * ((x.1 0 - x.2 2 0) * p 0 + (x.1 1 - x.2 2 1) * p 1 +
          (x.1 2 - x.2 2 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 2‖ ^ 2) / 2)) =
        p 0 * (2 * detLambda x) -
          (muE x * ‖x.1‖ ^ 2 - mu x 0 * ‖x.2 0‖ ^ 2 - mu x 1 * ‖x.2 1‖ ^ 2 -
            mu x 2 * ‖x.2 2‖ ^ 2) := by
        simp only [muE_def, mu_zero, mu_one, mu_two, detLambda_def]; ring
      linarith
    · rw [interceptionPoint_apply_one, yOpt_def, eq_div_iff h2lam]
      have hcomb : eta x 0 * ((x.1 0 - x.2 0 0) * p 0 + (x.1 1 - x.2 0 1) * p 1 +
          (x.1 2 - x.2 0 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 0‖ ^ 2) / 2) +
        eta x 1 * ((x.1 0 - x.2 1 0) * p 0 + (x.1 1 - x.2 1 1) * p 1 +
          (x.1 2 - x.2 1 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 1‖ ^ 2) / 2) +
        eta x 2 * ((x.1 0 - x.2 2 0) * p 0 + (x.1 1 - x.2 2 1) * p 1 +
          (x.1 2 - x.2 2 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 2‖ ^ 2) / 2) = 0 := by
        rw [h0, h1, h2]; ring
      have hid : 2 * (eta x 0 * ((x.1 0 - x.2 0 0) * p 0 + (x.1 1 - x.2 0 1) * p 1 +
          (x.1 2 - x.2 0 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 0‖ ^ 2) / 2) +
        eta x 1 * ((x.1 0 - x.2 1 0) * p 0 + (x.1 1 - x.2 1 1) * p 1 +
          (x.1 2 - x.2 1 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 1‖ ^ 2) / 2) +
        eta x 2 * ((x.1 0 - x.2 2 0) * p 0 + (x.1 1 - x.2 2 1) * p 1 +
          (x.1 2 - x.2 2 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 2‖ ^ 2) / 2)) =
        p 1 * (2 * detLambda x) -
          (etaE x * ‖x.1‖ ^ 2 - eta x 0 * ‖x.2 0‖ ^ 2 - eta x 1 * ‖x.2 1‖ ^ 2 -
            eta x 2 * ‖x.2 2‖ ^ 2) := by
        simp only [etaE_def, eta_zero, eta_one, eta_two, detLambda_def]; ring
      linarith
    · rw [interceptionPoint_apply_two, valueFn_def, eq_div_iff h2lam]
      have hcomb : nu x 0 * ((x.1 0 - x.2 0 0) * p 0 + (x.1 1 - x.2 0 1) * p 1 +
          (x.1 2 - x.2 0 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 0‖ ^ 2) / 2) +
        nu x 1 * ((x.1 0 - x.2 1 0) * p 0 + (x.1 1 - x.2 1 1) * p 1 +
          (x.1 2 - x.2 1 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 1‖ ^ 2) / 2) +
        nu x 2 * ((x.1 0 - x.2 2 0) * p 0 + (x.1 1 - x.2 2 1) * p 1 +
          (x.1 2 - x.2 2 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 2‖ ^ 2) / 2) = 0 := by
        rw [h0, h1, h2]; ring
      have hid : 2 * (nu x 0 * ((x.1 0 - x.2 0 0) * p 0 + (x.1 1 - x.2 0 1) * p 1 +
          (x.1 2 - x.2 0 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 0‖ ^ 2) / 2) +
        nu x 1 * ((x.1 0 - x.2 1 0) * p 0 + (x.1 1 - x.2 1 1) * p 1 +
          (x.1 2 - x.2 1 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 1‖ ^ 2) / 2) +
        nu x 2 * ((x.1 0 - x.2 2 0) * p 0 + (x.1 1 - x.2 2 1) * p 1 +
          (x.1 2 - x.2 2 2) * p 2 - (‖x.1‖ ^ 2 - ‖x.2 2‖ ^ 2) / 2)) =
        p 2 * (2 * detLambda x) -
          (nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2 -
            nu x 2 * ‖x.2 2‖ ^ 2) := by
        simp only [nuE_def, nu_zero, nu_one, nu_two, detLambda_def]; ring
      linarith
  · rintro rfl
    exact bisectorPlaneFn_interceptionPoint_eq_zero hlam

/-- When `Λ(x) ≠ 0`, the optimal interception point `I^*(x)` is equidistant from the evader and
all three pursuers: `d_i(x) = d_E(x)` (`GPlane3D.tex`, line 426). -/
theorem distP_eq_distE {x : State} (hlam : detLambda x ≠ 0) (i : Fin 3) :
    distP x i = distE x := by
  rw [distP_def, distE_def]
  exact ((bisectorPlaneFn_eq_zero_iff_dist_eq x i (interceptionPoint x)).mp
    (bisectorPlaneFn_interceptionPoint_eq_zero hlam i)).symm

/-- When `Λ(x) ≠ 0`, the distance `d_E(x) = ‖I^*(x) - x_E‖₂` is strictly positive. -/
theorem distE_pos {x : State} (hlam : detLambda x ≠ 0) :
    0 < distE x := by
  rw [distE_def, norm_pos_iff]
  intro hzero
  have hE : interceptionPoint x = x.1 := sub_eq_zero.mp hzero
  have hd0 : ‖interceptionPoint x - x.2 0‖ = 0 := by
    rw [← distP_def, distP_eq_distE hlam 0, distE_def, hzero, norm_zero]
  have hP0 : interceptionPoint x = x.2 0 := sub_eq_zero.mp (norm_eq_zero.mp hd0)
  have hx : x.1 = x.2 0 := hE.symm.trans hP0
  apply hlam
  simp only [detLambda_def, hx]
  ring

/-- When `Λ(x) ≠ 0`, the evader optimal strategy `u_E^*(x)` lies on the unit sphere `𝒰`
(`Eq. (24)`). -/
theorem optStrategyE_mem_controlSet {x : State} (hlam : detLambda x ≠ 0) :
    optStrategyE x ∈ controlSet := by
  rw [mem_controlSet_iff, optStrategyE_def, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (distE_pos hlam), ← distE_def, inv_mul_cancel₀ (ne_of_gt (distE_pos hlam))]

/-- When `Λ(x) ≠ 0`, each pursuer's optimal strategy `u_i^*(x)` lies on the unit sphere `𝒰`
(`Eq. (26)`). -/
theorem optStrategyP_mem_controlSet {x : State} (hlam : detLambda x ≠ 0) (i : Fin 3) :
    optStrategyP x i ∈ controlSet := by
  rw [mem_controlSet_iff, optStrategyP_def, norm_smul, Real.norm_eq_abs, abs_inv, ← distP_def,
    distP_eq_distE hlam i, abs_of_pos (distE_pos hlam), inv_mul_cancel₀ (ne_of_gt (distE_pos hlam))]

/-! ### Value Function Gradient, `C¹` Regularity, and HJI Verification -/

/-- Explicit differential `dV(x)` of the Value function (`Eq. (45)`–`Eq. (47)`):
`dV(x)(δx) = (ν_E / Λ) ⟨x_E - I^*(x), δx_E⟩ - ∑_{i=1}^3 (ν_i / Λ) ⟨x_i - I^*(x), δx_i⟩`. -/
noncomputable def valueFnFDeriv (x : State) : State →L[ℝ] ℝ :=
  ((nuE x / detLambda x) • innerSL ℝ (x.1 - interceptionPoint x)).comp
      (ContinuousLinearMap.fst ℝ Point3 (Fin 3 → Point3)) -
    ∑ i : Fin 3,
      ((nu x i / detLambda x) • innerSL ℝ (x.2 i - interceptionPoint x)).comp
        ((ContinuousLinearMap.proj i).comp
          (ContinuousLinearMap.snd ℝ Point3 (Fin 3 → Point3)))

theorem valueFnFDeriv_apply (x δ : State) :
    valueFnFDeriv x δ =
      (nuE x / detLambda x) * inner ℝ (x.1 - interceptionPoint x) δ.1 -
        ∑ i : Fin 3, (nu x i / detLambda x) * inner ℝ (x.2 i - interceptionPoint x) (δ.2 i) := by
  simp [valueFnFDeriv, inner_sub_left]

private noncomputable def coordE (j : Fin 3) : State →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp (ContinuousLinearMap.fst ℝ Point3 (Fin 3 → Point3))

private noncomputable def coordP (i j : Fin 3) : State →L[ℝ] ℝ :=
  (EuclideanSpace.proj j).comp
    ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ Point3 (Fin 3 → Point3)))

private lemma contDiff_coordE (j : Fin 3) : ContDiff ℝ 1 (fun y : State ↦ y.1 j) :=
  (coordE j).contDiff

private lemma contDiff_coordP (i j : Fin 3) : ContDiff ℝ 1 (fun y : State ↦ y.2 i j) :=
  (coordP i j).contDiff

private noncomputable def update3 (p : Point3) (j : Fin 3) (s : ℝ) : Point3 :=
  WithLp.toLp 2 (Function.update p.ofLp j s)

@[simp]
private lemma update3_apply (p : Point3) (j : Fin 3) (s : ℝ) (k : Fin 3) :
    update3 p j s k = if k = j then s else p k := by
  by_cases hk : k = j
  · subst hk; simp [update3]
  · simp [update3, hk]

private lemma update3_self (p : Point3) (j : Fin 3) :
    update3 p j (p j) = p := by
  ext k; by_cases hk : k = j <;> simp [hk]

private lemma hasDerivAt_quad_const (a b c s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * (s ^ 2 + b) + c) (a * (2 * s₀)) s₀ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + b) (2 * s₀) s₀ := by
    simpa using (hasDerivAt_id s₀).pow 2 |>.add_const b
  simpa using (h1.const_mul a).add_const c

private lemma hasDerivAt_affine_const (a b s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a * s + b) a s₀ := by
  simpa using ((hasDerivAt_id s₀).const_mul a).add_const b

private lemma hasDerivAt_den_shift (c₀ c₁ s₁ s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * (c₀ + (s - s₁) * c₁)) (2 * c₁) s₀ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s - s₁) 1 s₀ := by
    simpa using (hasDerivAt_id s₀).sub_const s₁
  have h2 : HasDerivAt (fun s : ℝ ↦ c₀ + (s - s₁) * c₁) c₁ s₀ := by
    simpa using (h1.mul_const c₁).const_add c₀
  simpa using h2.const_mul 2

/-- `V(x)` is continuously differentiable (`C¹`) on `{x | Λ(x) ≠ 0}` (`GPlane3D.tex`, line 409). -/
theorem contDiffOn_valueFn :
    ContDiffOn ℝ 1 valueFn {x : State | detLambda x ≠ 0} := by
  have hd : ∀ i j : Fin 3, ContDiff ℝ 1 (fun y : State ↦ y.1 j - y.2 i j) := fun i j ↦
    (contDiff_coordE j).sub (contDiff_coordP i j)
  have hnu0 : ContDiff ℝ 1 (fun y : State ↦ nu y 0) := by
    have h : (fun y : State ↦ nu y 0) = fun y ↦
        (y.1 0 - y.2 1 0) * (y.1 1 - y.2 2 1) - (y.1 0 - y.2 2 0) * (y.1 1 - y.2 1 1) := by
      ext y; simp [nu_zero]; ring
    rw [h]; exact ((hd 1 0).mul (hd 2 1)).sub ((hd 2 0).mul (hd 1 1))
  have hnu1 : ContDiff ℝ 1 (fun y : State ↦ nu y 1) := by
    have h : (fun y : State ↦ nu y 1) = fun y ↦
        (y.1 0 - y.2 2 0) * (y.1 1 - y.2 0 1) - (y.1 0 - y.2 0 0) * (y.1 1 - y.2 2 1) := by
      ext y; simp [nu_one]; ring
    rw [h]; exact ((hd 2 0).mul (hd 0 1)).sub ((hd 0 0).mul (hd 2 1))
  have hnu2 : ContDiff ℝ 1 (fun y : State ↦ nu y 2) := by
    have h : (fun y : State ↦ nu y 2) = fun y ↦
        (y.1 0 - y.2 0 0) * (y.1 1 - y.2 1 1) - (y.1 0 - y.2 1 0) * (y.1 1 - y.2 0 1) := by
      ext y; simp [nu_two]; ring
    rw [h]; exact ((hd 0 0).mul (hd 1 1)).sub ((hd 1 0).mul (hd 0 1))
  have hnuE : ContDiff ℝ 1 nuE := by
    have h : nuE = fun y ↦ nu y 0 + nu y 1 + nu y 2 := by
      ext y; linarith [nu_sum_sub_nuE y]
    rw [h]; exact (hnu0.add hnu1).add hnu2
  have hnormE : ContDiff ℝ 1 (fun y : State ↦ ‖y.1‖ ^ 2) := by
    have h : (fun y : State ↦ ‖y.1‖ ^ 2) = fun y ↦ y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 := by
      ext y; exact point3_norm_sq y.1
    rw [h]
    exact (((contDiff_coordE 0).pow 2).add ((contDiff_coordE 1).pow 2)).add
      ((contDiff_coordE 2).pow 2)
  have hnormP : ∀ i : Fin 3, ContDiff ℝ 1 (fun y : State ↦ ‖y.2 i‖ ^ 2) := fun i ↦ by
    have h : (fun y : State ↦ ‖y.2 i‖ ^ 2) =
        fun y ↦ y.2 i 0 ^ 2 + y.2 i 1 ^ 2 + y.2 i 2 ^ 2 := by
      ext y; exact point3_norm_sq (y.2 i)
    rw [h]
    exact (((contDiff_coordP i 0).pow 2).add ((contDiff_coordP i 1).pow 2)).add
      ((contDiff_coordP i 2).pow 2)
  have hval : valueFn = fun y : State ↦
      (nuE y * ‖y.1‖ ^ 2 - nu y 0 * ‖y.2 0‖ ^ 2 - nu y 1 * ‖y.2 1‖ ^ 2 - nu y 2 * ‖y.2 2‖ ^ 2) /
        (2 * detLambda y) := by
    ext y; exact valueFn_def y
  rw [hval]
  have hnum : ContDiff ℝ 1 (fun y : State ↦
      nuE y * ‖y.1‖ ^ 2 - nu y 0 * ‖y.2 0‖ ^ 2 - nu y 1 * ‖y.2 1‖ ^ 2 - nu y 2 * ‖y.2 2‖ ^ 2) :=
    (((hnuE.mul hnormE).sub (hnu0.mul (hnormP 0))).sub (hnu1.mul (hnormP 1))).sub
      (hnu2.mul (hnormP 2))
  have hlam_cd : ContDiff ℝ 1 detLambda := by
    have h : detLambda = fun y ↦
        (y.1 0 - y.2 0 0) *
          ((y.1 1 - y.2 1 1) * (y.1 2 - y.2 2 2) - (y.1 1 - y.2 2 1) * (y.1 2 - y.2 1 2)) -
        (y.1 1 - y.2 0 1) *
          ((y.1 0 - y.2 1 0) * (y.1 2 - y.2 2 2) - (y.1 0 - y.2 2 0) * (y.1 2 - y.2 1 2)) +
        (y.1 2 - y.2 0 2) *
          ((y.1 0 - y.2 1 0) * (y.1 1 - y.2 2 1) - (y.1 0 - y.2 2 0) * (y.1 1 - y.2 1 1)) := by
      ext y; simp [detLambda_def]; ring
    rw [h]
    exact (((hd 0 0).mul (((hd 1 1).mul (hd 2 2)).sub ((hd 2 1).mul (hd 1 2)))).sub
      ((hd 0 1).mul (((hd 1 0).mul (hd 2 2)).sub ((hd 2 0).mul (hd 1 2))))).add
      ((hd 0 2).mul (((hd 1 0).mul (hd 2 1)).sub ((hd 2 0).mul (hd 1 1))))
  have hden : ContDiff ℝ 1 (fun y : State ↦ 2 * detLambda y) :=
    contDiff_const.mul hlam_cd
  exact hnum.contDiffOn.div hden.contDiffOn fun x hx ↦ mul_ne_zero two_ne_zero hx

private lemma differentiableAt_valueFn {x : State} (hlam : detLambda x ≠ 0) :
    DifferentiableAt ℝ valueFn x := by
  have hcont : Continuous detLambda := by
    have hd : ∀ i j : Fin 3, Continuous (fun y : State ↦ y.1 j - y.2 i j) := fun i j ↦
      (contDiff_coordE j).continuous.sub (contDiff_coordP i j).continuous
    have h : detLambda = fun y ↦
        (y.1 0 - y.2 0 0) *
          ((y.1 1 - y.2 1 1) * (y.1 2 - y.2 2 2) - (y.1 1 - y.2 2 1) * (y.1 2 - y.2 1 2)) -
        (y.1 1 - y.2 0 1) *
          ((y.1 0 - y.2 1 0) * (y.1 2 - y.2 2 2) - (y.1 0 - y.2 2 0) * (y.1 2 - y.2 1 2)) +
        (y.1 2 - y.2 0 2) *
          ((y.1 0 - y.2 1 0) * (y.1 1 - y.2 2 1) - (y.1 0 - y.2 2 0) * (y.1 1 - y.2 1 1)) := by
      ext y; simp [detLambda_def]; ring
    rw [h]
    exact (((hd 0 0).mul (((hd 1 1).mul (hd 2 2)).sub ((hd 2 1).mul (hd 1 2)))).sub
      ((hd 0 1).mul (((hd 1 0).mul (hd 2 2)).sub ((hd 2 0).mul (hd 1 2))))).add
      ((hd 0 2).mul (((hd 1 0).mul (hd 2 1)).sub ((hd 2 0).mul (hd 1 1))))
  have hopen : IsOpen {y : State | detLambda y ≠ 0} := isOpen_ne.preimage hcont
  exact (contDiffOn_valueFn.differentiableOn one_ne_zero).differentiableAt (hopen.mem_nhds hlam)

private lemma partial_valueFn_evader_coord {x : State} (hlam : detLambda x ≠ 0) (j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ valueFn (update3 x.1 j s, x.2))
      ((nuE x / detLambda x) * (x.1 j - interceptionPoint x j)) (x.1 j) := by
  have h2lam : 2 * detLambda x ≠ 0 := mul_ne_zero two_ne_zero hlam
  have hxOpt : 2 * detLambda x * xOpt x =
      muE x * ‖x.1‖ ^ 2 - mu x 0 * ‖x.2 0‖ ^ 2 - mu x 1 * ‖x.2 1‖ ^ 2 - mu x 2 * ‖x.2 2‖ ^ 2 := by
    rw [xOpt_def, mul_div_cancel₀ _ h2lam]
  have hyOpt : 2 * detLambda x * yOpt x =
      etaE x * ‖x.1‖ ^ 2 - eta x 0 * ‖x.2 0‖ ^ 2 -
        eta x 1 * ‖x.2 1‖ ^ 2 - eta x 2 * ‖x.2 2‖ ^ 2 := by
    rw [yOpt_def, mul_div_cancel₀ _ h2lam]
  have hV : 2 * detLambda x * valueFn x =
      nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2 := by
    rw [valueFn_def, mul_div_cancel₀ _ h2lam]
  rcases muE_mul_nu_sub_nuE_mul_mu_zero x with ⟨hμ0, hμ1, hμ2⟩
  rcases etaE_mul_nu_sub_nuE_mul_eta_zero x with ⟨hη0, hη1, hη2⟩
  have hval_fn : (fun s : ℝ ↦ valueFn (update3 x.1 j s, x.2)) =
      fun s : ℝ ↦
        (nuE (update3 x.1 j s, x.2) * ‖update3 x.1 j s‖ ^ 2 -
          nu (update3 x.1 j s, x.2) 0 * ‖x.2 0‖ ^ 2 -
          nu (update3 x.1 j s, x.2) 1 * ‖x.2 1‖ ^ 2 -
          nu (update3 x.1 j s, x.2) 2 * ‖x.2 2‖ ^ 2) /
        (2 * detLambda (update3 x.1 j s, x.2)) := by
    ext s; exact valueFn_def _
  rw [hval_fn]
  fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hfn_num : (fun s : ℝ ↦
        nuE (update3 x.1 0 s, x.2) * ‖update3 x.1 0 s‖ ^ 2 -
        nu (update3 x.1 0 s, x.2) 0 * ‖x.2 0‖ ^ 2 -
        nu (update3 x.1 0 s, x.2) 1 * ‖x.2 1‖ ^ 2 -
        nu (update3 x.1 0 s, x.2) 2 * ‖x.2 2‖ ^ 2) = fun s : ℝ ↦
        nuE x * (s ^ 2 + (x.1 1 ^ 2 + x.1 2 ^ 2)) +
        (-((x.2 1 1 - x.2 2 1) * ‖x.2 0‖ ^ 2 + (x.2 2 1 - x.2 0 1) * ‖x.2 1‖ ^ 2 +
            (x.2 0 1 - x.2 1 1) * ‖x.2 2‖ ^ 2) * s +
          (-((x.2 1 0 * (x.2 2 1 - x.1 1) + x.2 2 0 * (x.1 1 - x.2 1 1)) * ‖x.2 0‖ ^ 2 +
              (x.2 2 0 * (x.2 0 1 - x.1 1) + x.2 0 0 * (x.1 1 - x.2 2 1)) * ‖x.2 1‖ ^ 2 +
              (x.2 0 0 * (x.2 1 1 - x.1 1) + x.2 1 0 * (x.1 1 - x.2 0 1)) * ‖x.2 2‖ ^ 2))) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (update3 x.1 0 s, x.2) * ‖update3 x.1 0 s‖ ^ 2 -
        nu (update3 x.1 0 s, x.2) 0 * ‖x.2 0‖ ^ 2 -
        nu (update3 x.1 0 s, x.2) 1 * ‖x.2 1‖ ^ 2 -
        nu (update3 x.1 0 s, x.2) 2 * ‖x.2 2‖ ^ 2)
        (nuE x * (2 * x.1 0) +
          -((x.2 1 1 - x.2 2 1) * ‖x.2 0‖ ^ 2 + (x.2 2 1 - x.2 0 1) * ‖x.2 1‖ ^ 2 +
            (x.2 0 1 - x.2 1 1) * ‖x.2 2‖ ^ 2)) (x.1 0) := by
      rw [hfn_num]
      have hq : HasDerivAt (fun s : ℝ ↦ nuE x * (s ^ 2 + (x.1 1 ^ 2 + x.1 2 ^ 2)))
          (nuE x * (2 * x.1 0)) (x.1 0) := by
        simpa only [add_zero] using hasDerivAt_quad_const (nuE x) (x.1 1 ^ 2 + x.1 2 ^ 2) 0 (x.1 0)
      exact hq.add (hasDerivAt_affine_const _ _ (x.1 0))
    have hfn_den : (fun s : ℝ ↦ 2 * detLambda (update3 x.1 0 s, x.2)) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.1 0) * muE x) := by
      ext s; simp only [detLambda_def, muE_def, update3_apply, Fin.reduceEq, ↓reduceIte]; ring
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * detLambda (update3 x.1 0 s, x.2))
        (2 * muE x) (x.1 0) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [update3_self]; exact h2lam) using 1
    rw [update3_self, interceptionPoint_apply_zero]
    field_simp
    linear_combination
      -nuE x * hxOpt -
      ‖x.2 0‖ ^ 2 * hμ0 - ‖x.2 1‖ ^ 2 * hμ1 - ‖x.2 2‖ ^ 2 * hμ2
  · have hfn_num : (fun s : ℝ ↦
        nuE (update3 x.1 1 s, x.2) * ‖update3 x.1 1 s‖ ^ 2 -
        nu (update3 x.1 1 s, x.2) 0 * ‖x.2 0‖ ^ 2 -
        nu (update3 x.1 1 s, x.2) 1 * ‖x.2 1‖ ^ 2 -
        nu (update3 x.1 1 s, x.2) 2 * ‖x.2 2‖ ^ 2) = fun s : ℝ ↦
        nuE x * (s ^ 2 + (x.1 0 ^ 2 + x.1 2 ^ 2)) +
        (-((x.2 2 0 - x.2 1 0) * ‖x.2 0‖ ^ 2 + (x.2 0 0 - x.2 2 0) * ‖x.2 1‖ ^ 2 +
            (x.2 1 0 - x.2 0 0) * ‖x.2 2‖ ^ 2) * s +
          (-((x.2 1 0 * x.2 2 1 - x.2 2 0 * x.2 1 1 + x.1 0 * (x.2 1 1 - x.2 2 1)) * ‖x.2 0‖ ^ 2 +
              (x.2 2 0 * x.2 0 1 - x.2 0 0 * x.2 2 1 + x.1 0 * (x.2 2 1 - x.2 0 1)) * ‖x.2 1‖ ^ 2 +
              (x.2 0 0 * x.2 1 1 - x.2 1 0 * x.2 0 1 +
                x.1 0 * (x.2 0 1 - x.2 1 1)) * ‖x.2 2‖ ^ 2))) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (update3 x.1 1 s, x.2) * ‖update3 x.1 1 s‖ ^ 2 -
        nu (update3 x.1 1 s, x.2) 0 * ‖x.2 0‖ ^ 2 -
        nu (update3 x.1 1 s, x.2) 1 * ‖x.2 1‖ ^ 2 -
        nu (update3 x.1 1 s, x.2) 2 * ‖x.2 2‖ ^ 2)
        (nuE x * (2 * x.1 1) +
          -((x.2 2 0 - x.2 1 0) * ‖x.2 0‖ ^ 2 + (x.2 0 0 - x.2 2 0) * ‖x.2 1‖ ^ 2 +
            (x.2 1 0 - x.2 0 0) * ‖x.2 2‖ ^ 2)) (x.1 1) := by
      rw [hfn_num]
      have hq : HasDerivAt (fun s : ℝ ↦ nuE x * (s ^ 2 + (x.1 0 ^ 2 + x.1 2 ^ 2)))
          (nuE x * (2 * x.1 1)) (x.1 1) := by
        simpa only [add_zero] using hasDerivAt_quad_const (nuE x) (x.1 0 ^ 2 + x.1 2 ^ 2) 0 (x.1 1)
      exact hq.add (hasDerivAt_affine_const _ _ (x.1 1))
    have hfn_den : (fun s : ℝ ↦ 2 * detLambda (update3 x.1 1 s, x.2)) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.1 1) * etaE x) := by
      ext s; simp only [detLambda_def, etaE_def, update3_apply, Fin.reduceEq, ↓reduceIte]; ring
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * detLambda (update3 x.1 1 s, x.2))
        (2 * etaE x) (x.1 1) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [update3_self]; exact h2lam) using 1
    rw [update3_self, interceptionPoint_apply_one]
    field_simp
    linear_combination
      -nuE x * hyOpt -
      ‖x.2 0‖ ^ 2 * hη0 - ‖x.2 1‖ ^ 2 * hη1 - ‖x.2 2‖ ^ 2 * hη2
  · have hfn_num : (fun s : ℝ ↦
        nuE (update3 x.1 2 s, x.2) * ‖update3 x.1 2 s‖ ^ 2 -
        nu (update3 x.1 2 s, x.2) 0 * ‖x.2 0‖ ^ 2 -
        nu (update3 x.1 2 s, x.2) 1 * ‖x.2 1‖ ^ 2 -
        nu (update3 x.1 2 s, x.2) 2 * ‖x.2 2‖ ^ 2) = fun s : ℝ ↦
        nuE x * (s ^ 2 + (x.1 0 ^ 2 + x.1 1 ^ 2)) +
        (-nu x 0 * ‖x.2 0‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (update3 x.1 2 s, x.2) * ‖update3 x.1 2 s‖ ^ 2 -
        nu (update3 x.1 2 s, x.2) 0 * ‖x.2 0‖ ^ 2 -
        nu (update3 x.1 2 s, x.2) 1 * ‖x.2 1‖ ^ 2 -
        nu (update3 x.1 2 s, x.2) 2 * ‖x.2 2‖ ^ 2)
        (nuE x * (2 * x.1 2)) (x.1 2) := by
      rw [hfn_num]; exact hasDerivAt_quad_const _ _ _ (x.1 2)
    have hfn_den : (fun s : ℝ ↦ 2 * detLambda (update3 x.1 2 s, x.2)) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.1 2) * nuE x) := by
      ext s; simp only [detLambda_def, nuE_def, update3_apply, Fin.reduceEq, ↓reduceIte]; ring
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * detLambda (update3 x.1 2 s, x.2))
        (2 * nuE x) (x.1 2) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [update3_self]; exact h2lam) using 1
    rw [update3_self, interceptionPoint_apply_two]
    field_simp
    linear_combination -nuE x * hV

private lemma partial_valueFn_pursuer_z {x : State} (hlam : detLambda x ≠ 0) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ valueFn (x.1, Function.update x.2 i (update3 (x.2 i) 2 s)))
      (-(nu x i / detLambda x) * (x.2 i 2 - interceptionPoint x 2)) (x.2 i 2) := by
  have h2lam : 2 * detLambda x ≠ 0 := mul_ne_zero two_ne_zero hlam
  have hV : 2 * detLambda x * valueFn x =
      nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2 := by
    rw [valueFn_def, mul_div_cancel₀ _ h2lam]
  have hval_fn : (fun s : ℝ ↦ valueFn (x.1, Function.update x.2 i (update3 (x.2 i) 2 s))) =
      fun s : ℝ ↦
        (nuE (x.1, Function.update x.2 i (update3 (x.2 i) 2 s)) * ‖x.1‖ ^ 2 -
          nu (x.1, Function.update x.2 i (update3 (x.2 i) 2 s)) 0 *
            ‖Function.update x.2 i (update3 (x.2 i) 2 s) 0‖ ^ 2 -
          nu (x.1, Function.update x.2 i (update3 (x.2 i) 2 s)) 1 *
            ‖Function.update x.2 i (update3 (x.2 i) 2 s) 1‖ ^ 2 -
          nu (x.1, Function.update x.2 i (update3 (x.2 i) 2 s)) 2 *
            ‖Function.update x.2 i (update3 (x.2 i) 2 s) 2‖ ^ 2) /
        (2 * detLambda (x.1, Function.update x.2 i (update3 (x.2 i) 2 s))) := by
    ext s; exact valueFn_def _
  rw [hval_fn]
  have hupd_id : Function.update x.2 i (update3 (x.2 i) 2 (x.2 i 2)) = x.2 := by
    rw [update3_self, Function.update_eq_self]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
  · have hfn_num : (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s)) 0 *
          ‖Function.update x.2 0 (update3 (x.2 0) 2 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s)) 1 *
          ‖Function.update x.2 0 (update3 (x.2 0) 2 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s)) 2 *
          ‖Function.update x.2 0 (update3 (x.2 0) 2 s) 2‖ ^ 2) = fun s : ℝ ↦
        (-nu x 0) * (s ^ 2 + (x.2 0 0 ^ 2 + x.2 0 1 ^ 2)) +
        (nuE x * ‖x.1‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s)) 0 *
          ‖Function.update x.2 0 (update3 (x.2 0) 2 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s)) 1 *
          ‖Function.update x.2 0 (update3 (x.2 0) 2 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s)) 2 *
          ‖Function.update x.2 0 (update3 (x.2 0) 2 s) 2‖ ^ 2)
        ((-nu x 0) * (2 * x.2 0 2)) (x.2 0 2) := by
      rw [hfn_num]; exact hasDerivAt_quad_const _ _ _ (x.2 0 2)
    have hfn_den : (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s))) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.2 0 2) * (-nu x 0)) := by
      ext s; simp [detLambda_def, nu_zero, update3_apply]; ring
    have hden : HasDerivAt (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 0 (update3 (x.2 0) 2 s)))
        (2 * (-nu x 0)) (x.2 0 2) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [hupd_id]; exact h2lam) using 1
    rw [hupd_id, interceptionPoint_apply_two]
    field_simp
    linear_combination nu x 0 * hV
  · have hfn_num : (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s)) 0 *
          ‖Function.update x.2 1 (update3 (x.2 1) 2 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s)) 1 *
          ‖Function.update x.2 1 (update3 (x.2 1) 2 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s)) 2 *
          ‖Function.update x.2 1 (update3 (x.2 1) 2 s) 2‖ ^ 2) = fun s : ℝ ↦
        (-nu x 1) * (s ^ 2 + (x.2 1 0 ^ 2 + x.2 1 1 ^ 2)) +
        (nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s)) 0 *
          ‖Function.update x.2 1 (update3 (x.2 1) 2 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s)) 1 *
          ‖Function.update x.2 1 (update3 (x.2 1) 2 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s)) 2 *
          ‖Function.update x.2 1 (update3 (x.2 1) 2 s) 2‖ ^ 2)
        ((-nu x 1) * (2 * x.2 1 2)) (x.2 1 2) := by
      rw [hfn_num]; exact hasDerivAt_quad_const _ _ _ (x.2 1 2)
    have hfn_den : (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s))) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.2 1 2) * (-nu x 1)) := by
      ext s; simp [detLambda_def, nu_one, update3_apply]; ring
    have hden : HasDerivAt (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 1 (update3 (x.2 1) 2 s)))
        (2 * (-nu x 1)) (x.2 1 2) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [hupd_id]; exact h2lam) using 1
    rw [hupd_id, interceptionPoint_apply_two]
    field_simp
    linear_combination nu x 1 * hV
  · have hfn_num : (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s)) 0 *
          ‖Function.update x.2 2 (update3 (x.2 2) 2 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s)) 1 *
          ‖Function.update x.2 2 (update3 (x.2 2) 2 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s)) 2 *
          ‖Function.update x.2 2 (update3 (x.2 2) 2 s) 2‖ ^ 2) = fun s : ℝ ↦
        (-nu x 2) * (s ^ 2 + (x.2 2 0 ^ 2 + x.2 2 1 ^ 2)) +
        (nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s)) 0 *
          ‖Function.update x.2 2 (update3 (x.2 2) 2 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s)) 1 *
          ‖Function.update x.2 2 (update3 (x.2 2) 2 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s)) 2 *
          ‖Function.update x.2 2 (update3 (x.2 2) 2 s) 2‖ ^ 2)
        ((-nu x 2) * (2 * x.2 2 2)) (x.2 2 2) := by
      rw [hfn_num]; exact hasDerivAt_quad_const _ _ _ (x.2 2 2)
    have hfn_den : (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s))) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.2 2 2) * (-nu x 2)) := by
      ext s; simp [detLambda_def, nu_two, update3_apply]; ring
    have hden : HasDerivAt (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 2 (update3 (x.2 2) 2 s)))
        (2 * (-nu x 2)) (x.2 2 2) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [hupd_id]; exact h2lam) using 1
    rw [hupd_id, interceptionPoint_apply_two]
    field_simp
    linear_combination nu x 2 * hV

private lemma partial_valueFn_pursuer_x {x : State} (hlam : detLambda x ≠ 0) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ valueFn (x.1, Function.update x.2 i (update3 (x.2 i) 0 s)))
      (-(nu x i / detLambda x) * (x.2 i 0 - interceptionPoint x 0)) (x.2 i 0) := by
  have h2lam : 2 * detLambda x ≠ 0 := mul_ne_zero two_ne_zero hlam
  have hxOpt : 2 * detLambda x * xOpt x =
      muE x * ‖x.1‖ ^ 2 - mu x 0 * ‖x.2 0‖ ^ 2 - mu x 1 * ‖x.2 1‖ ^ 2 - mu x 2 * ‖x.2 2‖ ^ 2 := by
    rw [xOpt_def, mul_div_cancel₀ _ h2lam]
  have hV : 2 * detLambda x * valueFn x =
      nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2 := by
    rw [valueFn_def, mul_div_cancel₀ _ h2lam]
  rcases muE_mul_nu_sub_nuE_mul_mu_zero x with ⟨hμ0, hμ1, hμ2⟩
  rcases cofactor_P_cross_identities x with
    ⟨h01, h02, h10, h12, h20, h21, _, _, _, _, _, _⟩
  have hval_fn : (fun s : ℝ ↦ valueFn (x.1, Function.update x.2 i (update3 (x.2 i) 0 s))) =
      fun s : ℝ ↦
        (nuE (x.1, Function.update x.2 i (update3 (x.2 i) 0 s)) * ‖x.1‖ ^ 2 -
          nu (x.1, Function.update x.2 i (update3 (x.2 i) 0 s)) 0 *
            ‖Function.update x.2 i (update3 (x.2 i) 0 s) 0‖ ^ 2 -
          nu (x.1, Function.update x.2 i (update3 (x.2 i) 0 s)) 1 *
            ‖Function.update x.2 i (update3 (x.2 i) 0 s) 1‖ ^ 2 -
          nu (x.1, Function.update x.2 i (update3 (x.2 i) 0 s)) 2 *
            ‖Function.update x.2 i (update3 (x.2 i) 0 s) 2‖ ^ 2) /
        (2 * detLambda (x.1, Function.update x.2 i (update3 (x.2 i) 0 s))) := by
    ext s; exact valueFn_def _
  rw [hval_fn]
  have hupd_id : Function.update x.2 i (update3 (x.2 i) 0 (x.2 i 0)) = x.2 := by
    rw [update3_self, Function.update_eq_self]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
  · have hfn_num : (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s)) 0 *
          ‖Function.update x.2 0 (update3 (x.2 0) 0 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s)) 1 *
          ‖Function.update x.2 0 (update3 (x.2 0) 0 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s)) 2 *
          ‖Function.update x.2 0 (update3 (x.2 0) 0 s) 2‖ ^ 2) = fun s : ℝ ↦
        (-nu x 0) * (s ^ 2 + (x.2 0 1 ^ 2 + x.2 0 2 ^ 2)) +
        (((x.2 1 1 - x.2 2 1) * ‖x.1‖ ^ 2 - (x.1 1 - x.2 2 1) * ‖x.2 1‖ ^ 2 -
            (x.2 1 1 - x.1 1) * ‖x.2 2‖ ^ 2) * s +
          ((x.2 1 0 * (x.2 2 1 - x.2 0 1) + x.2 2 0 * (x.2 0 1 - x.2 1 1)) * ‖x.1‖ ^ 2 -
            (x.2 2 0 * (x.2 0 1 - x.1 1) + x.1 0 * (x.2 2 1 - x.2 0 1)) * ‖x.2 1‖ ^ 2 -
            (x.2 1 0 * (x.1 1 - x.2 0 1) + x.1 0 * (x.2 0 1 - x.2 1 1)) * ‖x.2 2‖ ^ 2)) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s)) 0 *
          ‖Function.update x.2 0 (update3 (x.2 0) 0 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s)) 1 *
          ‖Function.update x.2 0 (update3 (x.2 0) 0 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s)) 2 *
          ‖Function.update x.2 0 (update3 (x.2 0) 0 s) 2‖ ^ 2)
        ((-nu x 0) * (2 * x.2 0 0) +
          ((x.2 1 1 - x.2 2 1) * ‖x.1‖ ^ 2 - (x.1 1 - x.2 2 1) * ‖x.2 1‖ ^ 2 -
            (x.2 1 1 - x.1 1) * ‖x.2 2‖ ^ 2)) (x.2 0 0) := by
      rw [hfn_num]
      convert (hasDerivAt_quad_const (-nu x 0) (x.2 0 1 ^ 2 + x.2 0 2 ^ 2) 0 (x.2 0 0)).add
        (hasDerivAt_affine_const
          ((x.2 1 1 - x.2 2 1) * ‖x.1‖ ^ 2 - (x.1 1 - x.2 2 1) * ‖x.2 1‖ ^ 2 -
            (x.2 1 1 - x.1 1) * ‖x.2 2‖ ^ 2)
          ((x.2 1 0 * (x.2 2 1 - x.2 0 1) + x.2 2 0 * (x.2 0 1 - x.2 1 1)) * ‖x.1‖ ^ 2 -
            (x.2 2 0 * (x.2 0 1 - x.1 1) + x.1 0 * (x.2 2 1 - x.2 0 1)) * ‖x.2 1‖ ^ 2 -
            (x.2 1 0 * (x.1 1 - x.2 0 1) + x.1 0 * (x.2 0 1 - x.2 1 1)) * ‖x.2 2‖ ^ 2)
          (x.2 0 0)) using 1
      ext s; simp
    have hfn_den : (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s))) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.2 0 0) * (-mu x 0)) := by
      ext s; simp [detLambda_def, mu_zero, update3_apply]; ring
    have hden : HasDerivAt (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 0 (update3 (x.2 0) 0 s)))
        (2 * (-mu x 0)) (x.2 0 0) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [hupd_id]; exact h2lam) using 1
    rw [hupd_id, interceptionPoint_apply_zero]
    field_simp
    linear_combination
      nu x 0 * hxOpt + ‖x.1‖ ^ 2 * hμ0 + ‖x.2 1‖ ^ 2 * h01 + ‖x.2 2‖ ^ 2 * h02
  · have hfn_num : (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s)) 0 *
          ‖Function.update x.2 1 (update3 (x.2 1) 0 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s)) 1 *
          ‖Function.update x.2 1 (update3 (x.2 1) 0 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s)) 2 *
          ‖Function.update x.2 1 (update3 (x.2 1) 0 s) 2‖ ^ 2) = fun s : ℝ ↦
        (-nu x 1) * (s ^ 2 + (x.2 1 1 ^ 2 + x.2 1 2 ^ 2)) +
        (((x.2 2 1 - x.2 0 1) * ‖x.1‖ ^ 2 - (x.2 2 1 - x.1 1) * ‖x.2 0‖ ^ 2 -
            (x.1 1 - x.2 0 1) * ‖x.2 2‖ ^ 2) * s +
          ((x.2 0 0 * (x.2 1 1 - x.2 2 1) + x.2 2 0 * (x.2 0 1 - x.2 1 1)) * ‖x.1‖ ^ 2 -
            (x.2 2 0 * (x.1 1 - x.2 1 1) + x.1 0 * (x.2 1 1 - x.2 2 1)) * ‖x.2 0‖ ^ 2 -
            (x.2 0 0 * (x.2 1 1 - x.1 1) + x.1 0 * (x.2 0 1 - x.2 1 1)) * ‖x.2 2‖ ^ 2)) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s)) 0 *
          ‖Function.update x.2 1 (update3 (x.2 1) 0 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s)) 1 *
          ‖Function.update x.2 1 (update3 (x.2 1) 0 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s)) 2 *
          ‖Function.update x.2 1 (update3 (x.2 1) 0 s) 2‖ ^ 2)
        ((-nu x 1) * (2 * x.2 1 0) +
          ((x.2 2 1 - x.2 0 1) * ‖x.1‖ ^ 2 - (x.2 2 1 - x.1 1) * ‖x.2 0‖ ^ 2 -
            (x.1 1 - x.2 0 1) * ‖x.2 2‖ ^ 2)) (x.2 1 0) := by
      rw [hfn_num]
      convert (hasDerivAt_quad_const (-nu x 1) (x.2 1 1 ^ 2 + x.2 1 2 ^ 2) 0 (x.2 1 0)).add
        (hasDerivAt_affine_const
          ((x.2 2 1 - x.2 0 1) * ‖x.1‖ ^ 2 - (x.2 2 1 - x.1 1) * ‖x.2 0‖ ^ 2 -
            (x.1 1 - x.2 0 1) * ‖x.2 2‖ ^ 2)
          ((x.2 0 0 * (x.2 1 1 - x.2 2 1) + x.2 2 0 * (x.2 0 1 - x.2 1 1)) * ‖x.1‖ ^ 2 -
            (x.2 2 0 * (x.1 1 - x.2 1 1) + x.1 0 * (x.2 1 1 - x.2 2 1)) * ‖x.2 0‖ ^ 2 -
            (x.2 0 0 * (x.2 1 1 - x.1 1) + x.1 0 * (x.2 0 1 - x.2 1 1)) * ‖x.2 2‖ ^ 2)
          (x.2 1 0)) using 1
      ext s; simp
    have hfn_den : (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s))) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.2 1 0) * (-mu x 1)) := by
      ext s; simp [detLambda_def, mu_one, update3_apply]; ring
    have hden : HasDerivAt (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 1 (update3 (x.2 1) 0 s)))
        (2 * (-mu x 1)) (x.2 1 0) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [hupd_id]; exact h2lam) using 1
    rw [hupd_id, interceptionPoint_apply_zero]
    field_simp
    linear_combination
      nu x 1 * hxOpt + ‖x.1‖ ^ 2 * hμ1 + ‖x.2 0‖ ^ 2 * h10 + ‖x.2 2‖ ^ 2 * h12
  · have hfn_num : (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s)) 0 *
          ‖Function.update x.2 2 (update3 (x.2 2) 0 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s)) 1 *
          ‖Function.update x.2 2 (update3 (x.2 2) 0 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s)) 2 *
          ‖Function.update x.2 2 (update3 (x.2 2) 0 s) 2‖ ^ 2) = fun s : ℝ ↦
        (-nu x 2) * (s ^ 2 + (x.2 2 1 ^ 2 + x.2 2 2 ^ 2)) +
        (((x.2 0 1 - x.2 1 1) * ‖x.1‖ ^ 2 - (x.1 1 - x.2 1 1) * ‖x.2 0‖ ^ 2 -
            (x.2 0 1 - x.1 1) * ‖x.2 1‖ ^ 2) * s +
          ((x.2 0 0 * (x.2 1 1 - x.2 2 1) + x.2 1 0 * (x.2 2 1 - x.2 0 1)) * ‖x.1‖ ^ 2 -
            (x.2 1 0 * (x.2 2 1 - x.1 1) + x.1 0 * (x.2 1 1 - x.2 2 1)) * ‖x.2 0‖ ^ 2 -
            (x.2 0 0 * (x.1 1 - x.2 2 1) + x.1 0 * (x.2 2 1 - x.2 0 1)) * ‖x.2 1‖ ^ 2)) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s)) 0 *
          ‖Function.update x.2 2 (update3 (x.2 2) 0 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s)) 1 *
          ‖Function.update x.2 2 (update3 (x.2 2) 0 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s)) 2 *
          ‖Function.update x.2 2 (update3 (x.2 2) 0 s) 2‖ ^ 2)
        ((-nu x 2) * (2 * x.2 2 0) +
          ((x.2 0 1 - x.2 1 1) * ‖x.1‖ ^ 2 - (x.1 1 - x.2 1 1) * ‖x.2 0‖ ^ 2 -
            (x.2 0 1 - x.1 1) * ‖x.2 1‖ ^ 2)) (x.2 2 0) := by
      rw [hfn_num]
      convert (hasDerivAt_quad_const (-nu x 2) (x.2 2 1 ^ 2 + x.2 2 2 ^ 2) 0 (x.2 2 0)).add
        (hasDerivAt_affine_const
          ((x.2 0 1 - x.2 1 1) * ‖x.1‖ ^ 2 - (x.1 1 - x.2 1 1) * ‖x.2 0‖ ^ 2 -
            (x.2 0 1 - x.1 1) * ‖x.2 1‖ ^ 2)
          ((x.2 0 0 * (x.2 1 1 - x.2 2 1) + x.2 1 0 * (x.2 2 1 - x.2 0 1)) * ‖x.1‖ ^ 2 -
            (x.2 1 0 * (x.2 2 1 - x.1 1) + x.1 0 * (x.2 1 1 - x.2 2 1)) * ‖x.2 0‖ ^ 2 -
            (x.2 0 0 * (x.1 1 - x.2 2 1) + x.1 0 * (x.2 2 1 - x.2 0 1)) * ‖x.2 1‖ ^ 2)
          (x.2 2 0)) using 1
      ext s; simp
    have hfn_den : (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s))) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.2 2 0) * (-mu x 2)) := by
      ext s; simp [detLambda_def, mu_two, update3_apply]; ring
    have hden : HasDerivAt (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 2 (update3 (x.2 2) 0 s)))
        (2 * (-mu x 2)) (x.2 2 0) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [hupd_id]; exact h2lam) using 1
    rw [hupd_id, interceptionPoint_apply_zero]
    field_simp
    linear_combination
      nu x 2 * hxOpt + ‖x.1‖ ^ 2 * hμ2 + ‖x.2 0‖ ^ 2 * h20 + ‖x.2 1‖ ^ 2 * h21

private lemma partial_valueFn_pursuer_y {x : State} (hlam : detLambda x ≠ 0) (i : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ valueFn (x.1, Function.update x.2 i (update3 (x.2 i) 1 s)))
      (-(nu x i / detLambda x) * (x.2 i 1 - interceptionPoint x 1)) (x.2 i 1) := by
  have h2lam : 2 * detLambda x ≠ 0 := mul_ne_zero two_ne_zero hlam
  have hyOpt : 2 * detLambda x * yOpt x =
      etaE x * ‖x.1‖ ^ 2 - eta x 0 * ‖x.2 0‖ ^ 2 - eta x 1 * ‖x.2 1‖ ^ 2 -
        eta x 2 * ‖x.2 2‖ ^ 2 := by
    rw [yOpt_def, mul_div_cancel₀ _ h2lam]
  have hV : 2 * detLambda x * valueFn x =
      nuE x * ‖x.1‖ ^ 2 - nu x 0 * ‖x.2 0‖ ^ 2 - nu x 1 * ‖x.2 1‖ ^ 2 - nu x 2 * ‖x.2 2‖ ^ 2 := by
    rw [valueFn_def, mul_div_cancel₀ _ h2lam]
  rcases etaE_mul_nu_sub_nuE_mul_eta_zero x with ⟨hη0, hη1, hη2⟩
  rcases cofactor_P_cross_identities x with
    ⟨_, _, _, _, _, _, h01, h02, h10, h12, h20, h21⟩
  have hval_fn : (fun s : ℝ ↦ valueFn (x.1, Function.update x.2 i (update3 (x.2 i) 1 s))) =
      fun s : ℝ ↦
        (nuE (x.1, Function.update x.2 i (update3 (x.2 i) 1 s)) * ‖x.1‖ ^ 2 -
          nu (x.1, Function.update x.2 i (update3 (x.2 i) 1 s)) 0 *
            ‖Function.update x.2 i (update3 (x.2 i) 1 s) 0‖ ^ 2 -
          nu (x.1, Function.update x.2 i (update3 (x.2 i) 1 s)) 1 *
            ‖Function.update x.2 i (update3 (x.2 i) 1 s) 1‖ ^ 2 -
          nu (x.1, Function.update x.2 i (update3 (x.2 i) 1 s)) 2 *
            ‖Function.update x.2 i (update3 (x.2 i) 1 s) 2‖ ^ 2) /
        (2 * detLambda (x.1, Function.update x.2 i (update3 (x.2 i) 1 s))) := by
    ext s; exact valueFn_def _
  rw [hval_fn]
  have hupd_id : Function.update x.2 i (update3 (x.2 i) 1 (x.2 i 1)) = x.2 := by
    rw [update3_self, Function.update_eq_self]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
  · have hfn_num : (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s)) 0 *
          ‖Function.update x.2 0 (update3 (x.2 0) 1 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s)) 1 *
          ‖Function.update x.2 0 (update3 (x.2 0) 1 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s)) 2 *
          ‖Function.update x.2 0 (update3 (x.2 0) 1 s) 2‖ ^ 2) = fun s : ℝ ↦
        (-nu x 0) * (s ^ 2 + (x.2 0 0 ^ 2 + x.2 0 2 ^ 2)) +
        (((x.2 2 0 - x.2 1 0) * ‖x.1‖ ^ 2 - (x.2 2 0 - x.1 0) * ‖x.2 1‖ ^ 2 -
            (x.1 0 - x.2 1 0) * ‖x.2 2‖ ^ 2) * s +
          ((x.2 0 0 * (x.2 1 1 - x.2 2 1) + x.2 1 0 * x.2 2 1 - x.2 2 0 * x.2 1 1) * ‖x.1‖ ^ 2 -
            (-x.2 2 0 * x.1 1 + x.2 0 0 * (x.1 1 - x.2 2 1) + x.1 0 * x.2 2 1) * ‖x.2 1‖ ^ 2 -
            (x.2 0 0 * (x.2 1 1 - x.1 1) + x.2 1 0 * x.1 1 - x.1 0 * x.2 1 1) * ‖x.2 2‖ ^ 2)) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s)) 0 *
          ‖Function.update x.2 0 (update3 (x.2 0) 1 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s)) 1 *
          ‖Function.update x.2 0 (update3 (x.2 0) 1 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s)) 2 *
          ‖Function.update x.2 0 (update3 (x.2 0) 1 s) 2‖ ^ 2)
        ((-nu x 0) * (2 * x.2 0 1) +
          ((x.2 2 0 - x.2 1 0) * ‖x.1‖ ^ 2 - (x.2 2 0 - x.1 0) * ‖x.2 1‖ ^ 2 -
            (x.1 0 - x.2 1 0) * ‖x.2 2‖ ^ 2)) (x.2 0 1) := by
      rw [hfn_num]
      convert (hasDerivAt_quad_const (-nu x 0) (x.2 0 0 ^ 2 + x.2 0 2 ^ 2) 0 (x.2 0 1)).add
        (hasDerivAt_affine_const
          ((x.2 2 0 - x.2 1 0) * ‖x.1‖ ^ 2 - (x.2 2 0 - x.1 0) * ‖x.2 1‖ ^ 2 -
            (x.1 0 - x.2 1 0) * ‖x.2 2‖ ^ 2)
          ((x.2 0 0 * (x.2 1 1 - x.2 2 1) + x.2 1 0 * x.2 2 1 - x.2 2 0 * x.2 1 1) * ‖x.1‖ ^ 2 -
            (-x.2 2 0 * x.1 1 + x.2 0 0 * (x.1 1 - x.2 2 1) + x.1 0 * x.2 2 1) * ‖x.2 1‖ ^ 2 -
            (x.2 0 0 * (x.2 1 1 - x.1 1) + x.2 1 0 * x.1 1 - x.1 0 * x.2 1 1) * ‖x.2 2‖ ^ 2)
          (x.2 0 1)) using 1
      ext s; simp
    have hfn_den : (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s))) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.2 0 1) * (-eta x 0)) := by
      ext s; simp [detLambda_def, eta_zero, update3_apply]; ring
    have hden : HasDerivAt (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 0 (update3 (x.2 0) 1 s)))
        (2 * (-eta x 0)) (x.2 0 1) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [hupd_id]; exact h2lam) using 1
    rw [hupd_id, interceptionPoint_apply_one]
    field_simp
    linear_combination
      nu x 0 * hyOpt + ‖x.1‖ ^ 2 * hη0 + ‖x.2 1‖ ^ 2 * h01 + ‖x.2 2‖ ^ 2 * h02
  · have hfn_num : (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s)) 0 *
          ‖Function.update x.2 1 (update3 (x.2 1) 1 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s)) 1 *
          ‖Function.update x.2 1 (update3 (x.2 1) 1 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s)) 2 *
          ‖Function.update x.2 1 (update3 (x.2 1) 1 s) 2‖ ^ 2) = fun s : ℝ ↦
        (-nu x 1) * (s ^ 2 + (x.2 1 0 ^ 2 + x.2 1 2 ^ 2)) +
        (((x.2 0 0 - x.2 2 0) * ‖x.1‖ ^ 2 - (x.1 0 - x.2 2 0) * ‖x.2 0‖ ^ 2 -
            (x.2 0 0 - x.1 0) * ‖x.2 2‖ ^ 2) * s +
          ((-x.2 0 0 * x.2 2 1 + x.2 1 0 * (x.2 2 1 - x.2 0 1) + x.2 2 0 * x.2 0 1) * ‖x.1‖ ^ 2 -
            (x.2 1 0 * (x.2 2 1 - x.1 1) + x.2 2 0 * x.1 1 - x.1 0 * x.2 2 1) * ‖x.2 0‖ ^ 2 -
            (-x.2 0 0 * x.1 1 + x.2 1 0 * (x.1 1 - x.2 0 1) + x.1 0 * x.2 0 1) * ‖x.2 2‖ ^ 2)) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s)) 0 *
          ‖Function.update x.2 1 (update3 (x.2 1) 1 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s)) 1 *
          ‖Function.update x.2 1 (update3 (x.2 1) 1 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s)) 2 *
          ‖Function.update x.2 1 (update3 (x.2 1) 1 s) 2‖ ^ 2)
        ((-nu x 1) * (2 * x.2 1 1) +
          ((x.2 0 0 - x.2 2 0) * ‖x.1‖ ^ 2 - (x.1 0 - x.2 2 0) * ‖x.2 0‖ ^ 2 -
            (x.2 0 0 - x.1 0) * ‖x.2 2‖ ^ 2)) (x.2 1 1) := by
      rw [hfn_num]
      convert (hasDerivAt_quad_const (-nu x 1) (x.2 1 0 ^ 2 + x.2 1 2 ^ 2) 0 (x.2 1 1)).add
        (hasDerivAt_affine_const
          ((x.2 0 0 - x.2 2 0) * ‖x.1‖ ^ 2 - (x.1 0 - x.2 2 0) * ‖x.2 0‖ ^ 2 -
            (x.2 0 0 - x.1 0) * ‖x.2 2‖ ^ 2)
          ((-x.2 0 0 * x.2 2 1 + x.2 1 0 * (x.2 2 1 - x.2 0 1) + x.2 2 0 * x.2 0 1) * ‖x.1‖ ^ 2 -
            (x.2 1 0 * (x.2 2 1 - x.1 1) + x.2 2 0 * x.1 1 - x.1 0 * x.2 2 1) * ‖x.2 0‖ ^ 2 -
            (-x.2 0 0 * x.1 1 + x.2 1 0 * (x.1 1 - x.2 0 1) + x.1 0 * x.2 0 1) * ‖x.2 2‖ ^ 2)
          (x.2 1 1)) using 1
      ext s; simp
    have hfn_den : (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s))) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.2 1 1) * (-eta x 1)) := by
      ext s; simp [detLambda_def, eta_one, update3_apply]; ring
    have hden : HasDerivAt (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 1 (update3 (x.2 1) 1 s)))
        (2 * (-eta x 1)) (x.2 1 1) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [hupd_id]; exact h2lam) using 1
    rw [hupd_id, interceptionPoint_apply_one]
    field_simp
    linear_combination
      nu x 1 * hyOpt + ‖x.1‖ ^ 2 * hη1 + ‖x.2 0‖ ^ 2 * h10 + ‖x.2 2‖ ^ 2 * h12
  · have hfn_num : (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s)) 0 *
          ‖Function.update x.2 2 (update3 (x.2 2) 1 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s)) 1 *
          ‖Function.update x.2 2 (update3 (x.2 2) 1 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s)) 2 *
          ‖Function.update x.2 2 (update3 (x.2 2) 1 s) 2‖ ^ 2) = fun s : ℝ ↦
        (-nu x 2) * (s ^ 2 + (x.2 2 0 ^ 2 + x.2 2 2 ^ 2)) +
        (((x.2 1 0 - x.2 0 0) * ‖x.1‖ ^ 2 - (x.2 1 0 - x.1 0) * ‖x.2 0‖ ^ 2 -
            (x.1 0 - x.2 0 0) * ‖x.2 1‖ ^ 2) * s +
          ((x.2 0 0 * x.2 1 1 - x.2 1 0 * x.2 0 1 + x.2 2 0 * (x.2 0 1 - x.2 1 1)) * ‖x.1‖ ^ 2 -
            (-x.2 1 0 * x.1 1 + x.2 2 0 * (x.1 1 - x.2 1 1) + x.1 0 * x.2 1 1) * ‖x.2 0‖ ^ 2 -
            (x.2 2 0 * (x.2 0 1 - x.1 1) + x.2 0 0 * x.1 1 - x.1 0 * x.2 0 1) * ‖x.2 1‖ ^ 2)) := by
      ext s; simp [nuE_def, nu_zero, nu_one, nu_two, point3_norm_sq, update3_apply]; ring
    have hnum : HasDerivAt (fun s : ℝ ↦
        nuE (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s)) * ‖x.1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s)) 0 *
          ‖Function.update x.2 2 (update3 (x.2 2) 1 s) 0‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s)) 1 *
          ‖Function.update x.2 2 (update3 (x.2 2) 1 s) 1‖ ^ 2 -
        nu (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s)) 2 *
          ‖Function.update x.2 2 (update3 (x.2 2) 1 s) 2‖ ^ 2)
        ((-nu x 2) * (2 * x.2 2 1) +
          ((x.2 1 0 - x.2 0 0) * ‖x.1‖ ^ 2 - (x.2 1 0 - x.1 0) * ‖x.2 0‖ ^ 2 -
            (x.1 0 - x.2 0 0) * ‖x.2 1‖ ^ 2)) (x.2 2 1) := by
      rw [hfn_num]
      convert (hasDerivAt_quad_const (-nu x 2) (x.2 2 0 ^ 2 + x.2 2 2 ^ 2) 0 (x.2 2 1)).add
        (hasDerivAt_affine_const
          ((x.2 1 0 - x.2 0 0) * ‖x.1‖ ^ 2 - (x.2 1 0 - x.1 0) * ‖x.2 0‖ ^ 2 -
            (x.1 0 - x.2 0 0) * ‖x.2 1‖ ^ 2)
          ((x.2 0 0 * x.2 1 1 - x.2 1 0 * x.2 0 1 + x.2 2 0 * (x.2 0 1 - x.2 1 1)) * ‖x.1‖ ^ 2 -
            (-x.2 1 0 * x.1 1 + x.2 2 0 * (x.1 1 - x.2 1 1) + x.1 0 * x.2 1 1) * ‖x.2 0‖ ^ 2 -
            (x.2 2 0 * (x.2 0 1 - x.1 1) + x.2 0 0 * x.1 1 - x.1 0 * x.2 0 1) * ‖x.2 1‖ ^ 2)
          (x.2 2 1)) using 1
      ext s; simp
    have hfn_den : (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s))) =
        fun s : ℝ ↦ 2 * (detLambda x + (s - x.2 2 1) * (-eta x 2)) := by
      ext s; simp [detLambda_def, eta_two, update3_apply]; ring
    have hden : HasDerivAt (fun s : ℝ ↦
        2 * detLambda (x.1, Function.update x.2 2 (update3 (x.2 2) 1 s)))
        (2 * (-eta x 2)) (x.2 2 1) := by
      rw [hfn_den]; exact hasDerivAt_den_shift _ _ _ _
    convert HasDerivAt.div hnum hden (by rw [hupd_id]; exact h2lam) using 1
    rw [hupd_id, interceptionPoint_apply_one]
    field_simp
    linear_combination
      nu x 2 * hyOpt + ‖x.1‖ ^ 2 * hη2 + ‖x.2 0‖ ^ 2 * h20 + ‖x.2 1‖ ^ 2 * h21

private lemma partial_valueFn_pursuer_coord {x : State} (hlam : detLambda x ≠ 0) (i j : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ valueFn (x.1, Function.update x.2 i (update3 (x.2 i) j s)))
      (-(nu x i / detLambda x) * (x.2 i j - interceptionPoint x j)) (x.2 i j) := by
  fin_cases j
  · exact partial_valueFn_pursuer_x hlam i
  · exact partial_valueFn_pursuer_y hlam i
  · exact partial_valueFn_pursuer_z hlam i

/-- Whenever `Λ(x) ≠ 0`, `V` is Fréchet differentiable at `x` with exact derivative
`valueFnFDeriv x` (`Eq. (45)`–`Eq. (47)`). -/
theorem hasFDerivAt_valueFn {x : State} (hlam : detLambda x ≠ 0) :
    HasFDerivAt valueFn (valueFnFDeriv x) x := by
  have hdiff : DifferentiableAt ℝ valueFn x := differentiableAt_valueFn hlam
  suffices hfd : fderiv ℝ valueFn x = valueFnFDeriv x by
    rw [← hfd]; exact hdiff.hasFDerivAt
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  let eE : Fin 3 → State := fun j ↦ (update3 0 j 1, 0)
  let eP : Fin 3 → Fin 3 → State := fun i j ↦
    (0, Function.update 0 i (update3 0 j 1))
  have hdecomp : δ =
      (∑ j : Fin 3, δ.1 j • eE j) + ∑ i : Fin 3, ∑ j : Fin 3, δ.2 i j • eP i j := by
    refine Prod.ext ?_ ?_
    · ext m
      fin_cases m <;> simp [eE, eP, Fin.sum_univ_three]
    · funext i
      ext m
      fin_cases i <;> fin_cases m <;> simp [eE, eP, Fin.sum_univ_three]
  have hbasisE : ∀ j : Fin 3,
      fderiv ℝ valueFn x (eE j) = (nuE x / detLambda x) * (x.1 j - interceptionPoint x j) := by
    intro j
    have hg : (fun s : ℝ ↦ (update3 x.1 j s, x.2)) =
        fun s : ℝ ↦ x + (s - x.1 j) • eE j := by
      funext s
      refine Prod.ext ?_ ?_
      · ext k
        by_cases hk : k = j
        · subst hk; simp [eE]
        · simp [eE, hk]
      · simp [eE]
    have h1 : HasDerivAt (fun s : ℝ ↦ x + (s - x.1 j) • eE j) (eE j) (x.1 j) := by
      have hid : HasDerivAt (fun s : ℝ ↦ s - x.1 j) 1 (x.1 j) := by
        simpa using (hasDerivAt_id (x.1 j)).sub_const (x.1 j)
      simpa using (hid.smul_const (eE j)).const_add x
    rw [← hg] at h1
    have hdiffE : HasFDerivAt valueFn (fderiv ℝ valueFn x) (update3 x.1 j (x.1 j), x.2) := by
      convert hdiff.hasFDerivAt using 1
      rw [update3_self]
    have hcomp := hdiffE.comp_hasDerivAt (x.1 j) h1
    exact ((partial_valueFn_evader_coord hlam j).unique hcomp).symm
  have hbasisP : ∀ i j : Fin 3,
      fderiv ℝ valueFn x (eP i j) =
        -(nu x i / detLambda x) * (x.2 i j - interceptionPoint x j) := by
    intro i j
    have hg : (fun s : ℝ ↦ (x.1, Function.update x.2 i (update3 (x.2 i) j s))) =
        fun s : ℝ ↦ x + (s - x.2 i j) • eP i j := by
      funext s
      refine Prod.ext ?_ ?_
      · simp [eP]
      · funext k
        ext m
        by_cases hk : k = i
        · subst hk
          by_cases hm : m = j
          · subst hm; simp [eP]
          · simp [eP, hm]
        · simp [eP, hk]
    have h1 : HasDerivAt (fun s : ℝ ↦ x + (s - x.2 i j) • eP i j) (eP i j) (x.2 i j) := by
      have hid : HasDerivAt (fun s : ℝ ↦ s - x.2 i j) 1 (x.2 i j) := by
        simpa using (hasDerivAt_id (x.2 i j)).sub_const (x.2 i j)
      simpa using (hid.smul_const (eP i j)).const_add x
    rw [← hg] at h1
    have hdiffP : HasFDerivAt valueFn (fderiv ℝ valueFn x)
        (x.1, Function.update x.2 i (update3 (x.2 i) j (x.2 i j))) := by
      convert hdiff.hasFDerivAt using 1
      rw [update3_self, Function.update_eq_self]
    have hcomp := hdiffP.comp_hasDerivAt (x.2 i j) h1
    exact ((partial_valueFn_pursuer_coord hlam i j).unique hcomp).symm
  conv_lhs => rw [hdecomp]
  simp only [map_add, ContinuousLinearMap.map_smul, smul_eq_mul, hbasisE, hbasisP,
    valueFnFDeriv_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
    Fin.sum_univ_three]
  ring

/-- **Hamilton–Jacobi–Isaacs (HJI) PDE verification (`GPlane3D.tex`, lines 418–434)**:
along the optimal state-feedback strategies `(u_E^*(x), u_1^*(x), u_2^*(x), u_3^*(x))`,
`∇_x V(x) · f(x, u_E^*(x), u_i^*(x)) = 0`. -/
theorem valueFn_satisfies_hji {x : State} (hlam : detLambda x ≠ 0) :
    valueFnFDeriv x (optStrategyE x, optStrategyP x) = 0 := by
  have hd_pos : 0 < distE x := distE_pos hlam
  have hd_ne : distE x ≠ 0 := ne_of_gt hd_pos
  have hE_term : inner ℝ (x.1 - interceptionPoint x) (optStrategyE x) = -distE x := by
    rw [optStrategyE_def, inner_smul_right]
    have hneg : x.1 - interceptionPoint x = -(interceptionPoint x - x.1) := (neg_sub _ _).symm
    rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, ← distE_def]
    field_simp
  have hP_term :
      ∀ i : Fin 3, inner ℝ (x.2 i - interceptionPoint x) (optStrategyP x i) = -distE x := by
    intro i
    rw [optStrategyP_def, inner_smul_right]
    have hneg : x.2 i - interceptionPoint x = -(interceptionPoint x - x.2 i) := (neg_sub _ _).symm
    rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, ← distP_def, distP_eq_distE hlam i]
    field_simp
  rw [valueFnFDeriv_apply, hE_term, Fin.sum_univ_three, hP_term 0, hP_term 1, hP_term 2]
  have hsum := nu_sum_sub_nuE x
  have halg : (nuE x / detLambda x) * (-distE x) -
      ((nu x 0 / detLambda x) * (-distE x) + (nu x 1 / detLambda x) * (-distE x) +
        (nu x 2 / detLambda x) * (-distE x)) =
      (distE x / detLambda x) * (nu x 0 + nu x 1 + nu x 2 - nuE x) := by
    field_simp
    ring
  rw [halg, hsum, mul_zero]

/-- **Saddle-point minimax HJI property (sign-parameterized form)**: when `ν_E / Λ > 0` and
`ν_i / Λ ≥ 0` (`i = 1, 2, 3`), `u_E^*(x)` minimizes and `(u_1^*(x), u_2^*(x), u_3^*(x))`
maximizes `∇_x V(x) · f(x, u_E, u_P)` over `𝒰`, with saddle value `0`. -/
theorem valueFn_satisfies_minimax_hji_of_pos {x : State} (hlam : detLambda x ≠ 0)
    (hnuE_pos : 0 < nuE x / detLambda x) (hnuP_nonneg : ∀ i : Fin 3, 0 ≤ nu x i / detLambda x) :
    (∀ uE ∈ controlSet, 0 ≤ valueFnFDeriv x (uE, optStrategyP x)) ∧
    (∀ uP : Fin 3 → Point3, (∀ i : Fin 3, uP i ∈ controlSet) →
      valueFnFDeriv x (optStrategyE x, uP) ≤ 0) := by
  have hd_pos : 0 < distE x := distE_pos hlam
  have hd_ne : distE x ≠ 0 := ne_of_gt hd_pos
  have hhji := valueFn_satisfies_hji hlam
  constructor
  · intro uE huE
    rw [← hhji, valueFnFDeriv_apply, valueFnFDeriv_apply]
    suffices hle : (nuE x / detLambda x) * inner ℝ (x.1 - interceptionPoint x) (optStrategyE x) ≤
        (nuE x / detLambda x) * inner ℝ (x.1 - interceptionPoint x) uE by linarith
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hnuE_pos)
    have hE_opt : inner ℝ (x.1 - interceptionPoint x) (optStrategyE x) = -distE x := by
      rw [optStrategyE_def, inner_smul_right]
      have hneg : x.1 - interceptionPoint x = -(interceptionPoint x - x.1) := (neg_sub _ _).symm
      rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, ← distE_def]
      field_simp
    rw [hE_opt]
    have hcs : |inner ℝ (x.1 - interceptionPoint x) uE| ≤
        ‖x.1 - interceptionPoint x‖ * ‖uE‖ := abs_real_inner_le_norm _ _
    rw [(mem_controlSet_iff uE).mp huE, mul_one, norm_sub_rev, ← distE_def] at hcs
    linarith [(abs_le.mp hcs).1]
  · intro uP huP
    rw [← hhji, valueFnFDeriv_apply, valueFnFDeriv_apply]
    suffices hle :
        ∑ i : Fin 3, (nu x i / detLambda x) *
          inner ℝ (x.2 i - interceptionPoint x) (optStrategyP x i) ≤
        ∑ i : Fin 3, (nu x i / detLambda x) *
          inner ℝ (x.2 i - interceptionPoint x) (uP i) by
      linarith
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hnuP_nonneg i)
    have hP_opt : inner ℝ (x.2 i - interceptionPoint x) (optStrategyP x i) = -distE x := by
      rw [optStrategyP_def, inner_smul_right]
      have hneg : x.2 i - interceptionPoint x = -(interceptionPoint x - x.2 i) := (neg_sub _ _).symm
      rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq, ← distP_def, distP_eq_distE hlam i]
      field_simp
    rw [hP_opt]
    have hcs : |inner ℝ (x.2 i - interceptionPoint x) (uP i)| ≤
        ‖x.2 i - interceptionPoint x‖ * ‖uP i‖ := abs_real_inner_le_norm _ _
    rw [(mem_controlSet_iff (uP i)).mp (huP i), mul_one, norm_sub_rev, ← distP_def,
      distP_eq_distE hlam i] at hcs
    linarith [(abs_le.mp hcs).1]

/-- **Saddle-point minimax HJI property on `int(ℛ_p ∩ ℬ_{xy})`**: on the interior of
`ℛ_p ∩ ℬ_{xy}`, the sign conditions `0 < ν_E(x) / Λ(x)` and `0 < ν_i(x) / Λ(x)` are derived
automatically, so `u_E^*(x)` minimizes and `(u_1^*(x), u_2^*(x), u_3^*(x))` maximizes
`∇_x V(x) · f(x, u_E, u_P)` over `𝒰` with saddle value `0`. -/
theorem valueFn_satisfies_minimax_hji {x : State}
    (hx : x ∈ interior (pursuerWinRegion ∩ barrierCylinderSet)) :
    (∀ uE ∈ controlSet, 0 ≤ valueFnFDeriv x (uE, optStrategyP x)) ∧
    (∀ uP : Fin 3 → Point3, (∀ i : Fin 3, uP i ∈ controlSet) →
      valueFnFDeriv x (optStrategyE x, uP) ≤ 0) := by
  rcases nu_div_detLambda_pos_of_mem_interior hx with ⟨_, hlam, hnuE_pos, hnuP_pos⟩
  exact valueFn_satisfies_minimax_hji_of_pos hlam hnuE_pos fun i ↦ le_of_lt (hnuP_pos i)

/-- **Closed-loop trajectory synthesis**: starting from any state `x₀` with
`Λ(x₀) ≠ 0`, the constant-heading trajectories driven by `(u_E^*(x₀), u_i^*(x₀))` are admissible,
synchronize capture of `E` by all three pursuers at `I^*(x₀)` at terminal time `t_f = d_E(x₀)`,
yield terminal separation `Φ_p(x(t_f)) = V(x₀)`, and keep `I^*(x(t)) = I^*(x₀)`,
`V(x(t)) = V(x₀)`, and `u^*(x(t)) = u^*(x₀)` invariant for all `t ∈ [0, t_f)`. -/
theorem optimal_feedback_trajectory_captures {x₀ : State} (hlam : detLambda x₀ ≠ 0) :
    let tf := distE x₀
    let x : ℝ → State := fun t ↦
      (x₀.1 + t • optStrategyE x₀, fun i ↦ x₀.2 i + t • optStrategyP x₀ i)
    0 < tf ∧
    IsAdmissibleTrajectory (Set.Icc 0 tf) x (fun _ ↦ optStrategyE x₀)
      (fun _ ↦ optStrategyP x₀) ∧
    (x tf).1 = interceptionPoint x₀ ∧
    (∀ i : Fin 3, (x tf).2 i = interceptionPoint x₀) ∧
    (x tf) ∈ captureSet ∧
    terminalPayoff (x tf) = valueFn x₀ ∧
    (∀ t ∈ Set.Ico 0 tf,
      detLambda (x t) ≠ 0 ∧
      interceptionPoint (x t) = interceptionPoint x₀ ∧
      valueFn (x t) = valueFn x₀ ∧
      optStrategyE (x t) = optStrategyE x₀ ∧
      ∀ i : Fin 3, optStrategyP (x t) i = optStrategyP x₀ i) := by
  dsimp only
  have htf_pos : 0 < distE x₀ := distE_pos hlam
  have htf_ne : distE x₀ ≠ 0 := ne_of_gt htf_pos
  have hxE_tf : x₀.1 + distE x₀ • optStrategyE x₀ = interceptionPoint x₀ := by
    simp only [optStrategyE_def, smul_smul, mul_inv_cancel₀ htf_ne, one_smul, add_sub_cancel]
  have hxP_tf : ∀ i : Fin 3, x₀.2 i + distE x₀ • optStrategyP x₀ i = interceptionPoint x₀ := by
    intro i
    have hd : distP x₀ i = distE x₀ := distP_eq_distE hlam i
    simp only [optStrategyP_def, hd, smul_smul, mul_inv_cancel₀ htf_ne, one_smul, add_sub_cancel]
  refine ⟨htf_pos, ?_, hxE_tf, hxP_tf, ?_, ?_, ?_⟩
  · rw [isAdmissibleTrajectory_def]
    intro t _
    refine ⟨optStrategyE_mem_controlSet hlam, optStrategyP_mem_controlSet hlam, ?_, ?_⟩
    · have hid : HasDerivAt (fun r : ℝ ↦ r) 1 t := hasDerivAt_id t
      simpa using (hid.smul_const (optStrategyE x₀)).const_add x₀.1
    · intro i
      have hid : HasDerivAt (fun r : ℝ ↦ r) 1 t := hasDerivAt_id t
      simpa using (hid.smul_const (optStrategyP x₀ i)).const_add (x₀.2 i)
  · rw [mem_captureSet_iff]
    exact ⟨0, (hxP_tf 0).trans hxE_tf.symm⟩
  · simp [terminalPayoff_apply, hxE_tf]
  · intro t ht
    have hs_pos : 0 < 1 - t / distE x₀ := sub_pos.mpr ((div_lt_one htf_pos).mpr ht.2)
    have hs_ne : 1 - t / distE x₀ ≠ 0 := ne_of_gt hs_pos
    have hshiftE :
        (x₀.1 + t • optStrategyE x₀) - interceptionPoint x₀ =
          (1 - t / distE x₀) • (x₀.1 - interceptionPoint x₀) := by
      simp only [optStrategyE_def, smul_smul, sub_smul, one_smul, div_eq_mul_inv]
      module
    have hshiftP : ∀ i : Fin 3,
        (x₀.2 i + t • optStrategyP x₀ i) - interceptionPoint x₀ =
          (1 - t / distE x₀) • (x₀.2 i - interceptionPoint x₀) := by
      intro i
      have hd : distP x₀ i = distE x₀ := distP_eq_distE hlam i
      simp only [optStrategyP_def, hd, smul_smul, sub_smul, one_smul, div_eq_mul_inv]
      module
    set xt : State := (x₀.1 + t • optStrategyE x₀, fun i ↦ x₀.2 i + t • optStrategyP x₀ i)
    have hrel : ∀ i j : Fin 3, xt.1 j - xt.2 i j = (1 - t / distE x₀) * (x₀.1 j - x₀.2 i j) := by
      intro i j
      have hsub : xt.1 - xt.2 i =
          (xt.1 - interceptionPoint x₀) - (xt.2 i - interceptionPoint x₀) := by abel
      rw [← PiLp.sub_apply, hsub, hshiftE, hshiftP i, ← smul_sub]
      simp [PiLp.sub_apply]
    have hlam_t : detLambda xt = (1 - t / distE x₀) ^ 3 * detLambda x₀ := by
      rw [detLambda_eq_matrix_det, detLambda_eq_matrix_det]
      have hm : (Matrix.of fun i j : Fin 3 ↦ xt.1 j - xt.2 i j) =
          (1 - t / distE x₀) • (Matrix.of fun i j : Fin 3 ↦ x₀.1 j - x₀.2 i j) := by
        ext i j; simp [hrel i j]
      rw [hm, Matrix.det_smul, Fintype.card_fin]
    have hlam_t_ne : detLambda xt ≠ 0 := by
      rw [hlam_t]
      exact mul_ne_zero (pow_ne_zero 3 hs_ne) hlam
    have hIt : interceptionPoint xt = interceptionPoint x₀ := by
      symm
      rw [← interceptionPoint_unique hlam_t_ne]
      intro i
      rw [bisectorPlaneFn_eq_zero_iff_dist_eq]
      have h1 : interceptionPoint x₀ - xt.1 = -(xt.1 - interceptionPoint x₀) :=
        (neg_sub _ _).symm
      have h2 : interceptionPoint x₀ - xt.2 i = -(xt.2 i - interceptionPoint x₀) :=
        (neg_sub _ _).symm
      rw [h1, h2, hshiftE, hshiftP i, norm_neg, norm_neg, norm_smul, norm_smul]
      have heq₀ : ‖x₀.1 - interceptionPoint x₀‖ = ‖x₀.2 i - interceptionPoint x₀‖ := by
        simpa [norm_sub_rev, distE_def, distP_def] using (distP_eq_distE hlam i).symm
      rw [heq₀]
    have hVt : valueFn xt = valueFn x₀ := by
      simpa using congrArg (fun p : Point3 ↦ p 2) hIt
    have hdEt : distE xt = (1 - t / distE x₀) * distE x₀ := by
      rw [distE_def, hIt, norm_sub_rev, hshiftE, norm_smul, Real.norm_eq_abs,
        abs_of_pos hs_pos, norm_sub_rev, ← distE_def]
    have huEt : optStrategyE xt = optStrategyE x₀ := by
      rw [optStrategyE_def, hIt, hdEt, optStrategyE_def]
      have hneg : interceptionPoint x₀ - xt.1 =
          (1 - t / distE x₀) • (interceptionPoint x₀ - x₀.1) := by
        rw [← neg_sub, hshiftE, ← smul_neg, neg_sub]
      rw [hneg, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ hs_ne]
    refine ⟨hlam_t_ne, hIt, hVt, huEt, ?_⟩
    intro i
    have hdPt : distP xt i = (1 - t / distE x₀) * distP x₀ i := by
      rw [distP_eq_distE hlam_t_ne i, hdEt, distP_eq_distE hlam i]
    rw [optStrategyP_def, hIt, hdPt, optStrategyP_def]
    have hneg : interceptionPoint x₀ - xt.2 i =
        (1 - t / distE x₀) • (interceptionPoint x₀ - x₀.2 i) := by
      rw [← neg_sub, hshiftP i, ← smul_neg, neg_sub]
    rw [hneg, smul_smul, mul_inv_rev, inv_mul_cancel_right₀ hs_ne]

end Papers.arxiv_2202_01826
