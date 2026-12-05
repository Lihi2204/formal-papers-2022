module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengyuan Wang and Mehran Mesbahi,
   "To charge in-flight or not: an inquiry into parallel-hybrid electric aircraft configurations
   via optimal control", arXiv:2208.08969 (v1), https://arxiv.org/abs/2208.08969.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_08969.ArcTranscription
public import Papers.arxiv_2208_08969.SensitivitySSC

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Analytical Calculus and Second-Order Sufficient Conditions for the Transcribed NLP

First- and second-order differential calculus and second-order sufficient conditions (SSC) for the
three-arc finite-dimensional nonlinear program (NLP) transcription of the hybrid-electric aircraft
cruise power-allocation problem from Section IV-A and Appendix B of Wang and Mesbahi
(`arXiv:2208.08969v1`):

1. **Auxiliary quantities and transcribed Lagrangian**: `transcribedF4`, `transcribedDelta`,
   and `transcribedLagrangian`.
2. **$C^2$ regularity and constraint Jacobian**: `contDiffAt_transcribedObj`,
   `contDiffAt_transcribedPhi1`–`contDiffAt_transcribedPhi4`, `transcribedJacobianMatrix`, and
   `constraintJacobianMatrix_transcribedPhi_eq`.
3. **Lagrangian gradient and stationarity equivalence**: `transcribedGradL1`–`transcribedGradL4`,
   `fderiv_transcribedLagrangian_single_zero`–`fderiv_transcribedLagrangian_single_three`, and
   `fderiv_transcribedLagrangian_eq_zero_iff`.
4. **Block-diagonal Lagrangian Hessian**: `transcribedHessL11`, `transcribedHessL12`,
   `transcribedHessL22`, `transcribedHessL33`, `transcribedHessL34`, `transcribedHessL44`,
   `transcribedHessianMatrix`, `transcribedHessianMatrix_isSymm`, and
   `hessianMatrix_transcribedLagrangian_eq`.
5. **End-to-end SSC and conceptual-HEA witness**: `transcribed_eq_ssc_of_kkt` and
   `exists_transcribed_calculus_witness`.

## Main declarations

* `transcribedF4`, `transcribedDelta`, `transcribedLagrangian`.
* `contDiffAt_transcribedObj`, `contDiffAt_transcribedPhi1`, `contDiffAt_transcribedPhi2`,
  `contDiffAt_transcribedPhi3`, `contDiffAt_transcribedPhi4`, `contDiffAt_transcribedPhi`,
  `transcribedJacobianMatrix`, `constraintJacobianMatrix_transcribedPhi_eq`.
* `transcribedGradL1`, `transcribedGradL2`, `transcribedGradL3`, `transcribedGradL4`,
  `fderiv_transcribedLagrangian_single_zero`, `fderiv_transcribedLagrangian_single_one`,
  `fderiv_transcribedLagrangian_single_two`, `fderiv_transcribedLagrangian_single_three`,
  `fderiv_transcribedLagrangian_eq_zero_iff`.
* `transcribedHessL11`, `transcribedHessL12`, `transcribedHessL22`,
  `transcribedHessL33`, `transcribedHessL34`, `transcribedHessL44`,
  `transcribedHessianMatrix`, `transcribedHessianMatrix_isSymm`,
  `hessianMatrix_transcribedLagrangian_eq`.
* `transcribed_eq_ssc_of_kkt`, `exists_transcribed_calculus_witness`.

## Source correspondence

Anchored to `arXiv:2208.08969v1`:
* Section IV-A: `transcribedLagrangian`.
* Appendix B: `transcribedF4`, `transcribedDelta`,
  `transcribedGradL1`–`transcribedGradL4`, `fderiv_transcribedLagrangian_eq_zero_iff`,
  `transcribedHessL11`–`transcribedHessL44`, `transcribedHessianMatrix`,
  `hessianMatrix_transcribedLagrangian_eq`, `transcribedJacobianMatrix`,
  `constraintJacobianMatrix_transcribedPhi_eq`, `transcribed_eq_ssc_of_kkt`, and
  `exists_transcribed_calculus_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Matrix Optimization
open scoped Topology BigOperators ContDiff

namespace Papers.arxiv_2208_08969

open Papers.arxiv_2208_08969.Dynamics
open Papers.arxiv_2208_08969.Optimization

/-! ### Private Calculus Combinators on `EuclideanSpace ℝ (Fin 4)` -/

private noncomputable abbrev proj4 (i : Fin 4) : StrongDual ℝ (EuclideanSpace ℝ (Fin 4)) :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma proj4_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) : proj4 i x = x i := rfl

private lemma proj4_single (i j : Fin 4) :
    proj4 i (EuclideanSpace.single j (1 : ℝ)) = if i = j then 1 else 0 := by
  simp [proj4]

private lemma hasFDerivAt_proj4 (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) (proj4 i) x :=
  (proj4 i).hasFDerivAt

private lemma contDiff_proj4 (i : Fin 4) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) :=
  (proj4 i).contDiff

private lemma one_div_cos_sq_eq_one_add_tan_sq {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    1 / Real.cos θ ^ 2 = 1 + Real.tan θ ^ 2 := by
  rw [← inv_inv (1 + Real.tan θ ^ 2), Real.inv_one_add_tan_sq hcos, one_div]

private lemma hasFDerivAt_tan_half (r₀ : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.tan (r₀ * y 1 / 2))
      ((r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) • proj4 1) x := by
  have hθ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ r₀ * y 1 / 2)
      ((r₀ / 2) • proj4 1) x := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 4) ↦ r₀ * y 1 / 2) =
        fun y ↦ (r₀ / 2) * y 1 := by
      ext y; ring
    rw [hfn]
    exact (hasFDerivAt_proj4 1 x).const_mul (r₀ / 2)
  suffices hderiv :
      (1 / Real.cos (r₀ * x 1 / 2) ^ 2) • ((r₀ / 2) • proj4 1) =
        (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) • proj4 1 by
    rw [← hderiv]
    exact (Real.hasDerivAt_tan hcos).comp_hasFDerivAt x hθ
  ext u
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_secSq_half (r₀ : ℝ) {x : EuclideanSpace ℝ (Fin 4)}
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 / Real.cos (r₀ * y 1 / 2) ^ 2)
      ((r₀ * Real.tan (r₀ * x 1 / 2) * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) • proj4 1) x := by
  have hθ : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ r₀ * y 1 / 2)
      ((r₀ / 2) • proj4 1) x := by
    have hfn : (fun y : EuclideanSpace ℝ (Fin 4) ↦ r₀ * y 1 / 2) =
        fun y ↦ (r₀ / 2) * y 1 := by
      ext y; ring
    rw [hfn]
    exact (hasFDerivAt_proj4 1 x).const_mul (r₀ / 2)
  have hcos_fd := (Real.hasDerivAt_cos (r₀ * x 1 / 2)).comp_hasFDerivAt x hθ
  have hinv_fd := (hasDerivAt_inv (pow_ne_zero 2 hcos)).comp_hasFDerivAt x (hcos_fd.pow 2)
  have hfn : (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 / Real.cos (r₀ * y 1 / 2) ^ 2) =
      ((fun y : ℝ ↦ y⁻¹) ∘ fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.cos (r₀ * y 1 / 2) ^ 2) := by
    ext y; simp [one_div]
  rw [hfn]
  suffices hderiv : _ =
      ((r₀ * Real.tan (r₀ * x 1 / 2) * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) • proj4 1) by
    rwa [← hderiv]
  ext u
  simp only [Function.comp_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, Real.tan_eq_sin_div_cos]
  field_simp [hcos]

private lemma hasFDerivAt_mul_proj01 {f g : EuclideanSpace ℝ (Fin 4) → ℝ}
    {a₀ a₁ b₀ b₁ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : HasFDerivAt f (a₀ • proj4 0 + a₁ • proj4 1) x)
    (hg : HasFDerivAt g (b₀ • proj4 0 + b₁ • proj4 1) x) :
    HasFDerivAt (fun y ↦ f y * g y)
      ((a₀ * g x + f x * b₀) • proj4 0 + (a₁ * g x + f x * b₁) • proj4 1) x := by
  suffices hderiv :
      f x • (b₀ • proj4 0 + b₁ • proj4 1) + g x • (a₀ • proj4 0 + a₁ • proj4 1) =
        (a₀ * g x + f x * b₀) • proj4 0 + (a₁ * g x + f x * b₁) • proj4 1 by
    rw [← hderiv]
    exact hf.fun_mul hg
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_div_proj01 {f g : EuclideanSpace ℝ (Fin 4) → ℝ}
    {a₀ a₁ b₀ b₁ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : HasFDerivAt f (a₀ • proj4 0 + a₁ • proj4 1) x)
    (hg : HasFDerivAt g (b₀ • proj4 0 + b₁ • proj4 1) x)
    (hgx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y)
      (((a₀ * g x - f x * b₀) / g x ^ 2) • proj4 0 +
        ((a₁ * g x - f x * b₁) / g x ^ 2) • proj4 1) x := by
  have hginv := (hasDerivAt_inv hgx).comp_hasFDerivAt x hg
  have h : HasFDerivAt (fun y ↦ f y / g y)
      (f x • ((-(g x ^ 2)⁻¹) • (b₀ • proj4 0 + b₁ • proj4 1)) +
        (g x)⁻¹ • (a₀ • proj4 0 + a₁ • proj4 1)) x := by
    simpa only [Function.comp_apply, div_eq_mul_inv] using hf.fun_mul hginv
  suffices hderiv :
      f x • ((-(g x ^ 2)⁻¹) • (b₀ • proj4 0 + b₁ • proj4 1)) +
        (g x)⁻¹ • (a₀ • proj4 0 + a₁ • proj4 1) =
      ((a₀ * g x - f x * b₀) / g x ^ 2) • proj4 0 +
        ((a₁ * g x - f x * b₁) / g x ^ 2) • proj4 1 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul]
  field_simp [hgx]
  ring

private lemma hasFDerivAt_mul_proj23 {f g : EuclideanSpace ℝ (Fin 4) → ℝ}
    {a₂ a₃ b₂ b₃ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hf : HasFDerivAt f (a₂ • proj4 2 + a₃ • proj4 3) x)
    (hg : HasFDerivAt g (b₂ • proj4 2 + b₃ • proj4 3) x) :
    HasFDerivAt (fun y ↦ f y * g y)
      ((a₂ * g x + f x * b₂) • proj4 2 + (a₃ * g x + f x * b₃) • proj4 3) x := by
  suffices hderiv :
      f x • (b₂ • proj4 2 + b₃ • proj4 3) + g x • (a₂ • proj4 2 + a₃ • proj4 3) =
        (a₂ * g x + f x * b₂) • proj4 2 + (a₃ * g x + f x * b₃) • proj4 3 by
    rw [← hderiv]
    exact hf.fun_mul hg
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-! ### 1. Auxiliary Quantities and Transcribed Lagrangian -/

/-- Affine expression `f₄(x) = f₁ * x₁₀ + f₂ * ξ₁ + f₃` appearing in the boundary-arc mass
matching constraint `\Phi_3(x)`. -/
def transcribedF4 (f₁ f₂ f₃ x₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  f₁ * x₁₀ + f₂ * x 0 + f₃

/-- Definitional unfolding of `transcribedF4`. -/
theorem transcribedF4_def (f₁ f₂ f₃ x₁₀ : ℝ) :
    transcribedF4 f₁ f₂ f₃ x₁₀ = fun x ↦ f₁ * x₁₀ + f₂ * x 0 + f₃ := rfl

/-- Evaluation formula for `transcribedF4`. -/
@[simp, grind =] theorem transcribedF4_apply (f₁ f₂ f₃ x₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedF4 f₁ f₂ f₃ x₁₀ x = f₁ * x₁₀ + f₂ * x 0 + f₃ := rfl

/-- Denominator factor `\Delta(x) = 1 + \tan(r₀ \xi₂ / 2) f₄(x)` in the boundary-arc mass matching
constraint `\Phi_3(x)`. -/
noncomputable def transcribedDelta (r₀ f₁ f₂ f₃ x₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  1 + Real.tan (r₀ * x 1 / 2) * transcribedF4 f₁ f₂ f₃ x₁₀ x

/-- Definitional unfolding of `transcribedDelta`. -/
theorem transcribedDelta_def (r₀ f₁ f₂ f₃ x₁₀ : ℝ) :
    transcribedDelta r₀ f₁ f₂ f₃ x₁₀ =
      fun x ↦ 1 + Real.tan (r₀ * x 1 / 2) * transcribedF4 f₁ f₂ f₃ x₁₀ x := rfl

/-- Evaluation formula for `transcribedDelta`. -/
@[simp, grind =] theorem transcribedDelta_apply (r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x =
      1 + Real.tan (r₀ * x 1 / 2) * transcribedF4 f₁ f₂ f₃ x₁₀ x := rfl

/-- Additive-multiplier NLP Lagrangian `L(x, \rho) = G(x) + \sum_{i=1}^4 \rho_i \Phi_i(x)` for
the three-arc transcribed power-allocation problem. -/
noncomputable def transcribedLagrangian
    (k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  eqLagrangianSum (transcribedObj k₁₀)
    (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀) x ρ

/-- Definitional unfolding of `transcribedLagrangian`. -/
theorem transcribedLagrangian_def
    (k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ) :
    transcribedLagrangian k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ =
      fun x ρ ↦ eqLagrangianSum (transcribedObj k₁₀)
        (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀) x ρ :=
  rfl

/-- Evaluation formula for `transcribedLagrangian`. -/
@[simp, grind =] theorem transcribedLagrangian_apply
    (k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedLagrangian
        k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ x ρ =
      eqLagrangianSum (transcribedObj k₁₀)
        (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀) x ρ :=
  rfl

/-! ### 2. $C^2$ Regularity and Explicit Constraint Jacobian -/

private lemma contDiffAt_transcribedF4 (f₁ f₂ f₃ x₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ContDiffAt ℝ 2 (transcribedF4 f₁ f₂ f₃ x₁₀) x :=
  ((contDiff_const.add (contDiff_const.mul (contDiff_proj4 0))).add contDiff_const).contDiffAt

private lemma contDiffAt_transcribedDelta {r₀ f₁ f₂ f₃ x₁₀ : ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) :
    ContDiffAt ℝ 2 (transcribedDelta r₀ f₁ f₂ f₃ x₁₀) x := by
  have hθ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ (r₀ / 2) * y 1) x :=
    (contDiff_const.mul (contDiff_proj4 1)).contDiffAt
  have hcos' : Real.cos ((r₀ / 2) * x 1) ≠ 0 := by
    rwa [show (r₀ / 2) * x 1 = r₀ * x 1 / 2 by ring]
  have htan : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.tan ((r₀ / 2) * y 1)) x :=
    ContDiffAt.comp (g := Real.tan) x ((Real.contDiffAt_tan (n := 2)).mpr hcos') hθ
  have hfn : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ =
      fun y ↦ 1 + Real.tan ((r₀ / 2) * y 1) * transcribedF4 f₁ f₂ f₃ x₁₀ y := by
    ext y
    simp only [transcribedDelta_apply]
    ring
  rw [hfn]
  exact contDiffAt_const.add (htan.mul (contDiffAt_transcribedF4 f₁ f₂ f₃ x₁₀ x))

/-- The transcribed objective `transcribedObj k₁₀` is $C^2$ at every point `x`. -/
theorem contDiffAt_transcribedObj (k₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ContDiffAt ℝ 2 (transcribedObj k₁₀) x :=
  ((contDiff_proj4 3).neg.sub (contDiff_const.mul (contDiff_proj4 2))).contDiffAt

/-- The first equality constraint `transcribedPhi1` is $C^2$ at every point `x`. -/
theorem contDiffAt_transcribedPhi1 (h₁₃ h₁₂ h₁₁ h₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ContDiffAt ℝ 2 (transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀) x :=
  ((((contDiff_const.mul ((contDiff_proj4 0).pow 3)).add
    (contDiff_const.mul ((contDiff_proj4 0).pow 2))).add
    (contDiff_const.mul (contDiff_proj4 0))).add contDiff_const |>.sub contDiff_const).contDiffAt

/-- The second equality constraint `transcribedPhi2` is $C^2$ at every point `x`. -/
theorem contDiffAt_transcribedPhi2 (g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ContDiffAt ℝ 2 (transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf) x := by
  have hx2 := contDiff_proj4 2
  have hx3 := contDiff_proj4 3
  exact ((((((contDiff_const.mul (hx2.pow 3)).add
    ((contDiff_const.mul hx3).mul (hx2.pow 2))).add
    (contDiff_const.mul (hx2.pow 2))).add
    (contDiff_const.mul hx2)).add
    ((contDiff_const.mul (hx3.pow 2)).mul hx2)).add
    ((contDiff_const.mul hx3).mul hx2)).add contDiff_const |>.sub contDiff_const |>.contDiffAt

/-- The third equality constraint `transcribedPhi3` is $C^2$ at `x` whenever
`Real.cos (r₀ * x 1 / 2) ≠ 0`, `f₁ ≠ 0`, and `transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0`. -/
theorem contDiffAt_transcribedPhi3 {r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    ContDiffAt ℝ 2 (transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀) x := by
  have hθ : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ (r₀ / 2) * y 1) x :=
    (contDiff_const.mul (contDiff_proj4 1)).contDiffAt
  have hcos' : Real.cos ((r₀ / 2) * x 1) ≠ 0 := by
    rwa [show (r₀ / 2) * x 1 = r₀ * x 1 / 2 by ring]
  have htan : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.tan ((r₀ / 2) * y 1)) x :=
    ContDiffAt.comp (g := Real.tan) x ((Real.contDiffAt_tan (n := 2)).mpr hcos') hθ
  have hnum : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        -Real.tan ((r₀ / 2) * y 1) + transcribedF4 f₁ f₂ f₃ x₁₀ y) x :=
    htan.neg.add (contDiffAt_transcribedF4 f₁ f₂ f₃ x₁₀ x)
  have hden : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ f₁ * transcribedDelta r₀ f₁ f₂ f₃ x₁₀ y) x :=
    contDiffAt_const.mul (contDiffAt_transcribedDelta hcos)
  have hdiv : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (-Real.tan ((r₀ / 2) * y 1) + transcribedF4 f₁ f₂ f₃ x₁₀ y) /
          (f₁ * transcribedDelta r₀ f₁ f₂ f₃ x₁₀ y)) x :=
    hnum.div hden (mul_ne_zero hf₁ hΔ)
  have hphi3 : transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ = fun y ↦
      y 3 - (-Real.tan ((r₀ / 2) * y 1) + transcribedF4 f₁ f₂ f₃ x₁₀ y) /
        (f₁ * transcribedDelta r₀ f₁ f₂ f₃ x₁₀ y) + k₃₁ / (2 * k₃₂) := by
    ext y
    simp only [transcribedPhi3_apply, transcribedDelta_apply, transcribedF4_apply]
    ring
  rw [hphi3]
  exact ((contDiff_proj4 3).contDiffAt.sub hdiv).add (contDiffAt_const (c := k₃₁ / (2 * k₃₂)))

/-- The fourth equality constraint `transcribedPhi4` is $C^2$ at every point `x`. -/
theorem contDiffAt_transcribedPhi4 (x : EuclideanSpace ℝ (Fin 4)) :
    ContDiffAt ℝ 2 transcribedPhi4 x :=
  ((((contDiff_proj4 0).add (contDiff_proj4 1)).add (contDiff_proj4 2)).sub
    contDiff_const).contDiffAt

/-- Every component of `transcribedPhi` is $C^2$ at `x` under `hcos`, `hf₁`, and `hΔ`. -/
theorem contDiffAt_transcribedPhi
    {h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) (i : Fin 4) :
    ContDiffAt ℝ 2
      (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ i) x := by
  fin_cases i
  · exact contDiffAt_transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀ x
  · exact contDiffAt_transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf x
  · exact contDiffAt_transcribedPhi3 hcos hf₁ hΔ
  · exact contDiffAt_transcribedPhi4 x

/-- Explicit $4 \times 4$ constraint Jacobian matrix $\Phi_x(x)$ for the three-arc transcribed
NLP. -/
noncomputable def transcribedJacobianMatrix
    (h₁₃ h₁₂ h₁₁ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![3 * h₁₃ * (x 0) ^ 2 + 2 * h₁₂ * (x 0) + h₁₁, 0, 0, 0],
    ![0, 0,
      3 * g₁₃ * (x 2) ^ 2 + 2 * g₁₂ * (x 3) * (x 2) + 2 * g₁₁ * (x 2) +
        k₂₀ + k₂₂ * (x 3) ^ 2 + k₂₃ * (x 3),
      g₁₂ * (x 2) ^ 2 + 2 * k₂₂ * (x 2) * (x 3) + k₂₃ * (x 2)],
    ![-f₂ * (1 + Real.tan (r₀ * x 1 / 2) ^ 2) / (f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2),
      r₀ * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) * (1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) /
        (2 * f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2),
      0, 1],
    ![1, 1, 1, 0]]

/-- Definitional unfolding of `transcribedJacobianMatrix`. -/
theorem transcribedJacobianMatrix_def
    (h₁₃ h₁₂ h₁₁ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    transcribedJacobianMatrix h₁₃ h₁₂ h₁₁ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x =
      Matrix.of ![
        ![3 * h₁₃ * (x 0) ^ 2 + 2 * h₁₂ * (x 0) + h₁₁, 0, 0, 0],
        ![0, 0,
          3 * g₁₃ * (x 2) ^ 2 + 2 * g₁₂ * (x 3) * (x 2) + 2 * g₁₁ * (x 2) +
            k₂₀ + k₂₂ * (x 3) ^ 2 + k₂₃ * (x 3),
          g₁₂ * (x 2) ^ 2 + 2 * k₂₂ * (x 2) * (x 3) + k₂₃ * (x 2)],
        ![-f₂ * (1 + Real.tan (r₀ * x 1 / 2) ^ 2) /
            (f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2),
          r₀ * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) * (1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) /
            (2 * f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2),
          0, 1],
        ![1, 1, 1, 0]] := rfl

/-- Entrywise evaluation of `transcribedJacobianMatrix`. -/
@[simp, grind =] theorem transcribedJacobianMatrix_apply
    (h₁₃ h₁₂ h₁₁ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    transcribedJacobianMatrix h₁₃ h₁₂ h₁₁ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x i j =
      ![
        ![3 * h₁₃ * (x 0) ^ 2 + 2 * h₁₂ * (x 0) + h₁₁, 0, 0, 0],
        ![0, 0,
          3 * g₁₃ * (x 2) ^ 2 + 2 * g₁₂ * (x 3) * (x 2) + 2 * g₁₁ * (x 2) +
            k₂₀ + k₂₂ * (x 3) ^ 2 + k₂₃ * (x 3),
          g₁₂ * (x 2) ^ 2 + 2 * k₂₂ * (x 2) * (x 3) + k₂₃ * (x 2)],
        ![-f₂ * (1 + Real.tan (r₀ * x 1 / 2) ^ 2) /
            (f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2),
          r₀ * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) * (1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) /
            (2 * f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2),
          0, 1],
        ![1, 1, 1, 0]] i j := rfl

private lemma hasFDerivAt_transcribedObj (k₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (transcribedObj k₁₀) (-proj4 3 - k₁₀ • proj4 2) x :=
  (hasFDerivAt_proj4 3 x).neg.fun_sub ((hasFDerivAt_proj4 2 x).const_mul k₁₀)

private lemma hasFDerivAt_transcribedPhi1 (h₁₃ h₁₂ h₁₁ h₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀)
      ((3 * h₁₃ * (x 0) ^ 2 + 2 * h₁₂ * (x 0) + h₁₁) • proj4 0) x := by
  have hx0 := hasFDerivAt_proj4 0 x
  have hall := (((hx0.pow 3).const_mul h₁₃).fun_add ((hx0.pow 2).const_mul h₁₂)).fun_add
    (hx0.const_mul h₁₁) |>.add_const h₁₀ |>.sub_const 1
  suffices hderiv : _ = (3 * h₁₃ * (x 0) ^ 2 + 2 * h₁₂ * (x 0) + h₁₁) • proj4 0 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
  ring

private lemma hasFDerivAt_transcribedPhi2 (g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf)
      ((3 * g₁₃ * (x 2) ^ 2 + 2 * g₁₂ * (x 3) * (x 2) + 2 * g₁₁ * (x 2) +
          k₂₀ + k₂₂ * (x 3) ^ 2 + k₂₃ * (x 3)) • proj4 2 +
        (g₁₂ * (x 2) ^ 2 + 2 * k₂₂ * (x 2) * (x 3) + k₂₃ * (x 2)) • proj4 3) x := by
  have hx2 := hasFDerivAt_proj4 2 x
  have hx3 := hasFDerivAt_proj4 3 x
  have h1 := ((hx2.pow 3).const_mul g₁₃)
  have h2 := ((hx3.const_mul g₁₂).fun_mul (hx2.pow 2))
  have h3 := ((hx2.pow 2).const_mul g₁₁)
  have h4 := (hx2.const_mul k₂₀)
  have h5 := (((hx3.pow 2).const_mul k₂₂).fun_mul hx2)
  have h6 := ((hx3.const_mul k₂₃).fun_mul hx2)
  have hall := (((((h1.fun_add h2).fun_add h3).fun_add h4).fun_add h5).fun_add h6).add_const 1
    |>.sub_const qf
  suffices hderiv : _ =
      (3 * g₁₃ * (x 2) ^ 2 + 2 * g₁₂ * (x 3) * (x 2) + 2 * g₁₁ * (x 2) +
          k₂₀ + k₂₂ * (x 3) ^ 2 + k₂₃ * (x 3)) • proj4 2 +
        (g₁₂ * (x 2) ^ 2 + 2 * k₂₂ * (x 2) * (x 3) + k₂₃ * (x 2)) • proj4 3 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
  ring

private lemma hasFDerivAt_transcribedF4 (f₁ f₂ f₃ x₁₀ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (transcribedF4 f₁ f₂ f₃ x₁₀) (f₂ • proj4 0 + (0 : ℝ) • proj4 1) x := by
  have hall := (((hasFDerivAt_proj4 0 x).const_mul f₂).const_add (f₁ * x₁₀)).add_const f₃
  suffices hderiv : _ = f₂ • proj4 0 + (0 : ℝ) • proj4 1 by
    rwa [← hderiv]
  ext u
  simp only [smul_apply, zero_smul, smul_eq_mul, add_zero]

private lemma hasFDerivAt_transcribedDelta (r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) :
    HasFDerivAt (transcribedDelta r₀ f₁ f₂ f₃ x₁₀)
      ((f₂ * Real.tan (r₀ * x 1 / 2)) • proj4 0 +
        (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) * transcribedF4 f₁ f₂ f₃ x₁₀ x) • proj4 1)
      x := by
  have htan : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.tan (r₀ * y 1 / 2))
      ((0 : ℝ) • proj4 0 + (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) • proj4 1) x := by
    rw [zero_smul, zero_add]
    exact hasFDerivAt_tan_half r₀ hcos
  have hprod := hasFDerivAt_mul_proj01 htan (hasFDerivAt_transcribedF4 f₁ f₂ f₃ x₁₀ x)
  have hall := hprod.const_add 1
  suffices hderiv : _ =
      (f₂ * Real.tan (r₀ * x 1 / 2)) • proj4 0 +
        (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) * transcribedF4 f₁ f₂ f₃ x₁₀ x) • proj4 1 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_transcribedPhi3 {r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    HasFDerivAt (transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀)
      ((-f₂ * (1 + Real.tan (r₀ * x 1 / 2) ^ 2) /
          (f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2)) • proj4 0 +
        (r₀ * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) * (1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) /
          (2 * f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2)) • proj4 1 +
        proj4 3) x := by
  have htan : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.tan (r₀ * y 1 / 2))
      ((0 : ℝ) • proj4 0 + (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) • proj4 1) x := by
    rw [zero_smul, zero_add]
    exact hasFDerivAt_tan_half r₀ hcos
  have hnum : HasFDerivAt
      (fun y ↦ -Real.tan (r₀ * y 1 / 2) + transcribedF4 f₁ f₂ f₃ x₁₀ y)
      (f₂ • proj4 0 + (-(r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2))) • proj4 1) x := by
    have hall := htan.neg.fun_add (hasFDerivAt_transcribedF4 f₁ f₂ f₃ x₁₀ x)
    suffices hderiv : _ =
        f₂ • proj4 0 + (-(r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2))) • proj4 1 by
      rwa [← hderiv]
    ext u
    simp only [add_apply, neg_apply, smul_apply, zero_smul, smul_eq_mul, zero_add, add_zero]
    ring
  have hden : HasFDerivAt
      (fun y ↦ f₁ * transcribedDelta r₀ f₁ f₂ f₃ x₁₀ y)
      ((f₁ * (f₂ * Real.tan (r₀ * x 1 / 2))) • proj4 0 +
        (f₁ * (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) *
          transcribedF4 f₁ f₂ f₃ x₁₀ x)) • proj4 1) x := by
    have hall := (hasFDerivAt_transcribedDelta r₀ f₁ f₂ f₃ x₁₀ hcos).const_mul f₁
    suffices hderiv : _ =
        (f₁ * (f₂ * Real.tan (r₀ * x 1 / 2))) • proj4 0 +
          (f₁ * (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) *
            transcribedF4 f₁ f₂ f₃ x₁₀ x)) • proj4 1 by
      rwa [← hderiv]
    ext u
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  have hquot := hasFDerivAt_div_proj01 hnum hden (mul_ne_zero hf₁ hΔ)
  have hsec := one_div_cos_sq_eq_one_add_tan_sq hcos
  have hfn : transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ = fun y ↦
      y 3 - (-Real.tan (r₀ * y 1 / 2) + transcribedF4 f₁ f₂ f₃ x₁₀ y) /
        (f₁ * transcribedDelta r₀ f₁ f₂ f₃ x₁₀ y) + k₃₁ / (2 * k₃₂) := by
    ext y
    simp only [transcribedPhi3_apply, transcribedDelta_apply, transcribedF4_apply]
    ring
  rw [hfn]
  have hall := ((hasFDerivAt_proj4 3 x).fun_sub hquot).add_const (k₃₁ / (2 * k₃₂))
  suffices hderiv : _ =
      (-f₂ * (1 + Real.tan (r₀ * x 1 / 2) ^ 2) /
          (f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2)) • proj4 0 +
        (r₀ * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) * (1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) /
          (2 * f₁ * (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2)) • proj4 1 +
        proj4 3 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, transcribedDelta_apply] at *
  have hΔ' : 1 + Real.tan (r₀ * x 1 / 2) * transcribedF4 f₁ f₂ f₃ x₁₀ x ≠ 0 := hΔ
  rw [hsec]
  field_simp [hf₁, hΔ']
  ring

private lemma hasFDerivAt_transcribedPhi4 (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt transcribedPhi4 (proj4 0 + proj4 1 + proj4 2) x :=
  (((hasFDerivAt_proj4 0 x).fun_add (hasFDerivAt_proj4 1 x)).fun_add
    (hasFDerivAt_proj4 2 x)).sub_const 1

/-- Under `hcos`, `hf₁`, and `hΔ`, the constraint Jacobian matrix of `transcribedPhi` at `x`
equals `transcribedJacobianMatrix`. -/
theorem constraintJacobianMatrix_transcribedPhi_eq
    {h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    constraintJacobianMatrix
      (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀) x =
      transcribedJacobianMatrix h₁₃ h₁₂ h₁₁ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x := by
  ext i j
  rw [constraintJacobianMatrix_apply]
  fin_cases i
  · change fderiv ℝ (transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀) x (EuclideanSpace.single j (1 : ℝ)) = _
    rw [(hasFDerivAt_transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀ x).fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ (transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf) x
      (EuclideanSpace.single j (1 : ℝ)) = _
    rw [(hasFDerivAt_transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf x).fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ (transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀) x
      (EuclideanSpace.single j (1 : ℝ)) = _
    rw [(hasFDerivAt_transcribedPhi3 (k₃₁ := k₃₁) (k₃₂ := k₃₂) hcos hf₁ hΔ).fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ transcribedPhi4 x (EuclideanSpace.single j (1 : ℝ)) = _
    rw [(hasFDerivAt_transcribedPhi4 x).fderiv]
    fin_cases j <;> simp

/-! ### 3. Explicit Lagrangian Gradient and Stationarity Equivalence -/

/-- First partial derivative $L_{\xi_1}(x, \rho)$ of the transcribed Lagrangian. -/
noncomputable def transcribedGradL1 (h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  ρ 0 * (3 * h₁₃ * (x 0) ^ 2 + 2 * h₁₂ * (x 0) + h₁₁) + ρ 3 +
    (-ρ 2 * f₂) / f₁ *
      ((1 + Real.tan (r₀ * x 1 / 2) ^ 2) / (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2)

/-- Definitional unfolding of `transcribedGradL1`. -/
theorem transcribedGradL1_def (h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ : ℝ) :
    transcribedGradL1 h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ = fun x ρ ↦
      ρ 0 * (3 * h₁₃ * (x 0) ^ 2 + 2 * h₁₂ * (x 0) + h₁₁) + ρ 3 +
        (-ρ 2 * f₂) / f₁ *
          ((1 + Real.tan (r₀ * x 1 / 2) ^ 2) / (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2) := rfl

/-- Evaluation formula for `transcribedGradL1`. -/
@[simp, grind =] theorem transcribedGradL1_apply (h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedGradL1 h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ x ρ =
      ρ 0 * (3 * h₁₃ * (x 0) ^ 2 + 2 * h₁₂ * (x 0) + h₁₁) + ρ 3 +
        (-ρ 2 * f₂) / f₁ *
          ((1 + Real.tan (r₀ * x 1 / 2) ^ 2) / (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2) := rfl

/-- Second partial derivative $L_{\xi_2}(x, \rho)$ of the transcribed Lagrangian. -/
noncomputable def transcribedGradL2 (r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  ρ 2 * r₀ / (2 * f₁) *
    ((1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) /
      (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2) + ρ 3

/-- Definitional unfolding of `transcribedGradL2`. -/
theorem transcribedGradL2_def (r₀ f₁ f₂ f₃ x₁₀ : ℝ) :
    transcribedGradL2 r₀ f₁ f₂ f₃ x₁₀ = fun x ρ ↦
      ρ 2 * r₀ / (2 * f₁) *
        ((1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) /
          (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2) + ρ 3 := rfl

/-- Evaluation formula for `transcribedGradL2`. -/
@[simp, grind =] theorem transcribedGradL2_apply (r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedGradL2 r₀ f₁ f₂ f₃ x₁₀ x ρ =
      ρ 2 * r₀ / (2 * f₁) *
        ((1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) /
          (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 2) + ρ 3 := rfl

/-- Third partial derivative $L_{\xi_3}(x, \rho)$ of the transcribed Lagrangian. -/
def transcribedGradL3 (k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  -k₁₀ + ρ 3 +
    ρ 1 * (3 * g₁₃ * (x 2) ^ 2 + 2 * g₁₂ * (x 3) * (x 2) + 2 * g₁₁ * (x 2) +
      k₂₀ + k₂₂ * (x 3) ^ 2 + k₂₃ * (x 3))

/-- Definitional unfolding of `transcribedGradL3`. -/
theorem transcribedGradL3_def (k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ : ℝ) :
    transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ = fun x ρ ↦
      -k₁₀ + ρ 3 +
        ρ 1 * (3 * g₁₃ * (x 2) ^ 2 + 2 * g₁₂ * (x 3) * (x 2) + 2 * g₁₁ * (x 2) +
          k₂₀ + k₂₂ * (x 3) ^ 2 + k₂₃ * (x 3)) := rfl

/-- Evaluation formula for `transcribedGradL3`. -/
@[simp, grind =] theorem transcribedGradL3_apply (k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ x ρ =
      -k₁₀ + ρ 3 +
        ρ 1 * (3 * g₁₃ * (x 2) ^ 2 + 2 * g₁₂ * (x 3) * (x 2) + 2 * g₁₁ * (x 2) +
          k₂₀ + k₂₂ * (x 3) ^ 2 + k₂₃ * (x 3)) := rfl

/-- Fourth partial derivative $L_z(x, \rho)$ of the transcribed Lagrangian. -/
def transcribedGradL4 (g₁₂ k₂₂ k₂₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  -1 + ρ 2 + ρ 1 * (g₁₂ * (x 2) ^ 2 + 2 * k₂₂ * (x 2) * (x 3) + k₂₃ * (x 2))

/-- Definitional unfolding of `transcribedGradL4`. -/
theorem transcribedGradL4_def (g₁₂ k₂₂ k₂₃ : ℝ) :
    transcribedGradL4 g₁₂ k₂₂ k₂₃ = fun x ρ ↦
      -1 + ρ 2 + ρ 1 * (g₁₂ * (x 2) ^ 2 + 2 * k₂₂ * (x 2) * (x 3) + k₂₃ * (x 2)) := rfl

/-- Evaluation formula for `transcribedGradL4`. -/
@[simp, grind =] theorem transcribedGradL4_apply (g₁₂ k₂₂ k₂₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedGradL4 g₁₂ k₂₂ k₂₃ x ρ =
      -1 + ρ 2 + ρ 1 * (g₁₂ * (x 2) ^ 2 + 2 * k₂₂ * (x 2) * (x 3) + k₂₃ * (x 2)) := rfl

private lemma hasFDerivAt_transcribedLagrangian
    {k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (ρ : Fin 4 → ℝ)
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    HasFDerivAt
      (fun y ↦ transcribedLagrangian
        k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ)
      (transcribedGradL1 h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 0 +
        transcribedGradL2 r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 1 +
        transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ x ρ • proj4 2 +
        transcribedGradL4 g₁₂ k₂₂ k₂₃ x ρ • proj4 3) x := by
  have hfn :
      (fun y ↦ transcribedLagrangian
        k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ) =
      fun y ↦ transcribedObj k₁₀ y +
        (ρ 0 * transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀ y +
          (ρ 1 * transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf y +
            (ρ 2 * transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y +
              ρ 3 * transcribedPhi4 y))) := by
    ext y
    simp [transcribedLagrangian_apply, eqLagrangianSum_apply, Fin.sum_univ_four, add_assoc]
  rw [hfn]
  have h0 := (hasFDerivAt_transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀ x).const_mul (ρ 0)
  have h1 := (hasFDerivAt_transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf x).const_mul (ρ 1)
  have h2 := (hasFDerivAt_transcribedPhi3 (k₃₁ := k₃₁) (k₃₂ := k₃₂) hcos hf₁ hΔ).const_mul (ρ 2)
  have h3 := (hasFDerivAt_transcribedPhi4 x).const_mul (ρ 3)
  have hall := (hasFDerivAt_transcribedObj k₁₀ x).fun_add
    (h0.fun_add (h1.fun_add (h2.fun_add h3)))
  suffices hderiv : _ =
      transcribedGradL1 h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 0 +
        transcribedGradL2 r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 1 +
        transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ x ρ • proj4 2 +
        transcribedGradL4 g₁₂ k₂₂ k₂₃ x ρ • proj4 3 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
    transcribedGradL1_apply, transcribedGradL2_apply, transcribedGradL3_apply,
    transcribedGradL4_apply]
  ring

/-- Directional derivative of `transcribedLagrangian` along the first coordinate basis vector
`EuclideanSpace.single 0 1` equals `transcribedGradL1`. -/
theorem fderiv_transcribedLagrangian_single_zero
    {k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (ρ : Fin 4 → ℝ)
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    fderiv ℝ
      (fun y ↦ transcribedLagrangian
        k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ)
      x (EuclideanSpace.single 0 (1 : ℝ)) =
      transcribedGradL1 h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ x ρ := by
  rw [(hasFDerivAt_transcribedLagrangian ρ hcos hf₁ hΔ).fderiv]
  simp

/-- Directional derivative of `transcribedLagrangian` along the second coordinate basis vector
`EuclideanSpace.single 1 1` equals `transcribedGradL2`. -/
theorem fderiv_transcribedLagrangian_single_one
    {k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (ρ : Fin 4 → ℝ)
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    fderiv ℝ
      (fun y ↦ transcribedLagrangian
        k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ)
      x (EuclideanSpace.single 1 (1 : ℝ)) =
      transcribedGradL2 r₀ f₁ f₂ f₃ x₁₀ x ρ := by
  rw [(hasFDerivAt_transcribedLagrangian ρ hcos hf₁ hΔ).fderiv]
  simp

/-- Directional derivative of `transcribedLagrangian` along the third coordinate basis vector
`EuclideanSpace.single 2 1` equals `transcribedGradL3`. -/
theorem fderiv_transcribedLagrangian_single_two
    {k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (ρ : Fin 4 → ℝ)
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    fderiv ℝ
      (fun y ↦ transcribedLagrangian
        k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ)
      x (EuclideanSpace.single 2 (1 : ℝ)) =
      transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ x ρ := by
  rw [(hasFDerivAt_transcribedLagrangian ρ hcos hf₁ hΔ).fderiv]
  simp

/-- Directional derivative of `transcribedLagrangian` along the fourth coordinate basis vector
`EuclideanSpace.single 3 1` equals `transcribedGradL4`. -/
theorem fderiv_transcribedLagrangian_single_three
    {k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (ρ : Fin 4 → ℝ)
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    fderiv ℝ
      (fun y ↦ transcribedLagrangian
        k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ)
      x (EuclideanSpace.single 3 (1 : ℝ)) =
      transcribedGradL4 g₁₂ k₂₂ k₂₃ x ρ := by
  rw [(hasFDerivAt_transcribedLagrangian ρ hcos hf₁ hΔ).fderiv]
  simp

/-- First-order stationarity of `transcribedLagrangian` at `x` holds if and only if all four
explicit gradient components `transcribedGradL1`–`transcribedGradL4` vanish at `(x, ρ)`. -/
theorem fderiv_transcribedLagrangian_eq_zero_iff
    {k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (ρ : Fin 4 → ℝ)
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    fderiv ℝ
        (fun y ↦ transcribedLagrangian
          k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ) x = 0 ↔
      transcribedGradL1 h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ x ρ = 0 ∧
        transcribedGradL2 r₀ f₁ f₂ f₃ x₁₀ x ρ = 0 ∧
        transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ x ρ = 0 ∧
        transcribedGradL4 g₁₂ k₂₂ k₂₃ x ρ = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  · rw [← fderiv_transcribedLagrangian_single_zero ρ hcos hf₁ hΔ, h, zero_apply]
  · rw [← fderiv_transcribedLagrangian_single_one ρ hcos hf₁ hΔ, h, zero_apply]
  · rw [← fderiv_transcribedLagrangian_single_two ρ hcos hf₁ hΔ, h, zero_apply]
  · rw [← fderiv_transcribedLagrangian_single_three ρ hcos hf₁ hΔ, h, zero_apply]
  · rw [(hasFDerivAt_transcribedLagrangian ρ hcos hf₁ hΔ).fderiv, h1, h2, h3, h4]
    simp

/-! ### 4. Block-Diagonal Lagrangian Hessian -/

/-- `(0, 0)` Hessian entry $L_{11}(x, \rho)$ of the transcribed Lagrangian. -/
noncomputable def transcribedHessL11 (h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  ρ 0 * (6 * h₁₃ * (x 0) + 2 * h₁₂) +
    2 * ρ 2 * f₂ ^ 2 / f₁ *
      ((Real.tan (r₀ * x 1 / 2) + Real.tan (r₀ * x 1 / 2) ^ 3) /
        (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 3)

/-- Definitional unfolding of `transcribedHessL11`. -/
theorem transcribedHessL11_def (h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ : ℝ) :
    transcribedHessL11 h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ = fun x ρ ↦
      ρ 0 * (6 * h₁₃ * (x 0) + 2 * h₁₂) +
        2 * ρ 2 * f₂ ^ 2 / f₁ *
          ((Real.tan (r₀ * x 1 / 2) + Real.tan (r₀ * x 1 / 2) ^ 3) /
            (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 3) := rfl

/-- Evaluation formula for `transcribedHessL11`. -/
@[simp, grind =] theorem transcribedHessL11_apply (h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedHessL11 h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ x ρ =
      ρ 0 * (6 * h₁₃ * (x 0) + 2 * h₁₂) +
        2 * ρ 2 * f₂ ^ 2 / f₁ *
          ((Real.tan (r₀ * x 1 / 2) + Real.tan (r₀ * x 1 / 2) ^ 3) /
            (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 3) := rfl

/-- `(0, 1)` and `(1, 0)` off-diagonal Hessian entry $L_{12}(x, \rho)$ of the transcribed
Lagrangian. -/
noncomputable def transcribedHessL12 (r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  -ρ 2 * r₀ * f₂ / f₁ *
    ((1 / Real.cos (r₀ * x 1 / 2) ^ 2) *
      (Real.tan (r₀ * x 1 / 2) - transcribedF4 f₁ f₂ f₃ x₁₀ x) /
      (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 3)

/-- Definitional unfolding of `transcribedHessL12`. -/
theorem transcribedHessL12_def (r₀ f₁ f₂ f₃ x₁₀ : ℝ) :
    transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ = fun x ρ ↦
      -ρ 2 * r₀ * f₂ / f₁ *
        ((1 / Real.cos (r₀ * x 1 / 2) ^ 2) *
          (Real.tan (r₀ * x 1 / 2) - transcribedF4 f₁ f₂ f₃ x₁₀ x) /
          (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 3) := rfl

/-- Evaluation formula for `transcribedHessL12`. -/
@[simp, grind =] theorem transcribedHessL12_apply (r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ =
      -ρ 2 * r₀ * f₂ / f₁ *
        ((1 / Real.cos (r₀ * x 1 / 2) ^ 2) *
          (Real.tan (r₀ * x 1 / 2) - transcribedF4 f₁ f₂ f₃ x₁₀ x) /
          (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 3) := rfl

/-- `(1, 1)` Hessian entry $L_{22}(x, \rho)$ of the transcribed Lagrangian. -/
noncomputable def transcribedHessL22 (r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  ρ 2 * r₀ ^ 2 * (1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) *
    (1 / Real.cos (r₀ * x 1 / 2) ^ 2) / (2 * f₁) *
    ((Real.tan (r₀ * x 1 / 2) *
        (transcribedF4 f₁ f₂ f₃ x₁₀ x * Real.tan (r₀ * x 1 / 2) + 1) -
      transcribedF4 f₁ f₂ f₃ x₁₀ x * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) /
      (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 3)

/-- Definitional unfolding of `transcribedHessL22`. -/
theorem transcribedHessL22_def (r₀ f₁ f₂ f₃ x₁₀ : ℝ) :
    transcribedHessL22 r₀ f₁ f₂ f₃ x₁₀ = fun x ρ ↦
      ρ 2 * r₀ ^ 2 * (1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) *
        (1 / Real.cos (r₀ * x 1 / 2) ^ 2) / (2 * f₁) *
        ((Real.tan (r₀ * x 1 / 2) *
            (transcribedF4 f₁ f₂ f₃ x₁₀ x * Real.tan (r₀ * x 1 / 2) + 1) -
          transcribedF4 f₁ f₂ f₃ x₁₀ x * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) /
          (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 3) := rfl

/-- Evaluation formula for `transcribedHessL22`. -/
@[simp, grind =] theorem transcribedHessL22_apply (r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedHessL22 r₀ f₁ f₂ f₃ x₁₀ x ρ =
      ρ 2 * r₀ ^ 2 * (1 + (transcribedF4 f₁ f₂ f₃ x₁₀ x) ^ 2) *
        (1 / Real.cos (r₀ * x 1 / 2) ^ 2) / (2 * f₁) *
        ((Real.tan (r₀ * x 1 / 2) *
            (transcribedF4 f₁ f₂ f₃ x₁₀ x * Real.tan (r₀ * x 1 / 2) + 1) -
          transcribedF4 f₁ f₂ f₃ x₁₀ x * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) /
          (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x) ^ 3) := rfl

/-- `(2, 2)` Hessian entry $L_{33}(x, \rho)$ of the transcribed Lagrangian. -/
def transcribedHessL33 (g₁₃ g₁₂ g₁₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  ρ 1 * (6 * g₁₃ * (x 2) + 2 * g₁₂ * (x 3) + 2 * g₁₁)

/-- Definitional unfolding of `transcribedHessL33`. -/
theorem transcribedHessL33_def (g₁₃ g₁₂ g₁₁ : ℝ) :
    transcribedHessL33 g₁₃ g₁₂ g₁₁ = fun x ρ ↦
      ρ 1 * (6 * g₁₃ * (x 2) + 2 * g₁₂ * (x 3) + 2 * g₁₁) := rfl

/-- Evaluation formula for `transcribedHessL33`. -/
@[simp, grind =] theorem transcribedHessL33_apply (g₁₃ g₁₂ g₁₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedHessL33 g₁₃ g₁₂ g₁₁ x ρ =
      ρ 1 * (6 * g₁₃ * (x 2) + 2 * g₁₂ * (x 3) + 2 * g₁₁) := rfl

/-- `(2, 3)` and `(3, 2)` off-diagonal Hessian entry $L_{34}(x, \rho)$ of the transcribed
Lagrangian. -/
def transcribedHessL34 (g₁₂ k₂₂ k₂₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  ρ 1 * (2 * g₁₂ * (x 2) + 2 * k₂₂ * (x 3) + k₂₃)

/-- Definitional unfolding of `transcribedHessL34`. -/
theorem transcribedHessL34_def (g₁₂ k₂₂ k₂₃ : ℝ) :
    transcribedHessL34 g₁₂ k₂₂ k₂₃ = fun x ρ ↦
      ρ 1 * (2 * g₁₂ * (x 2) + 2 * k₂₂ * (x 3) + k₂₃) := rfl

/-- Evaluation formula for `transcribedHessL34`. -/
@[simp, grind =] theorem transcribedHessL34_apply (g₁₂ k₂₂ k₂₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ =
      ρ 1 * (2 * g₁₂ * (x 2) + 2 * k₂₂ * (x 3) + k₂₃) := rfl

/-- `(3, 3)` Hessian entry $L_{44}(x, \rho)$ of the transcribed Lagrangian. -/
def transcribedHessL44 (k₂₂ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : ℝ :=
  ρ 1 * (2 * k₂₂ * (x 2))

/-- Definitional unfolding of `transcribedHessL44`. -/
theorem transcribedHessL44_def (k₂₂ : ℝ) :
    transcribedHessL44 k₂₂ = fun x ρ ↦ ρ 1 * (2 * k₂₂ * (x 2)) := rfl

/-- Evaluation formula for `transcribedHessL44`. -/
@[simp, grind =] theorem transcribedHessL44_apply (k₂₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedHessL44 k₂₂ x ρ = ρ 1 * (2 * k₂₂ * (x 2)) := rfl

/-- Explicit block-diagonal $4 \times 4$ Lagrangian Hessian matrix $L_{xx}(x, \rho)$. -/
noncomputable def transcribedHessianMatrix
    (h₁₃ h₁₂ g₁₃ g₁₂ g₁₁ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![transcribedHessL11 h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ x ρ,
      transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ, 0, 0],
    ![transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ,
      transcribedHessL22 r₀ f₁ f₂ f₃ x₁₀ x ρ, 0, 0],
    ![0, 0, transcribedHessL33 g₁₃ g₁₂ g₁₁ x ρ, transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ],
    ![0, 0, transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ, transcribedHessL44 k₂₂ x ρ]]

/-- Definitional unfolding of `transcribedHessianMatrix`. -/
theorem transcribedHessianMatrix_def
    (h₁₃ h₁₂ g₁₃ g₁₂ g₁₁ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    transcribedHessianMatrix h₁₃ h₁₂ g₁₃ g₁₂ g₁₁ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x ρ =
      Matrix.of ![
        ![transcribedHessL11 h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ x ρ,
          transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ, 0, 0],
        ![transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ,
          transcribedHessL22 r₀ f₁ f₂ f₃ x₁₀ x ρ, 0, 0],
        ![0, 0, transcribedHessL33 g₁₃ g₁₂ g₁₁ x ρ, transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ],
        ![0, 0, transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ, transcribedHessL44 k₂₂ x ρ]] := rfl

/-- Entrywise evaluation of `transcribedHessianMatrix`. -/
@[simp, grind =] theorem transcribedHessianMatrix_apply
    (h₁₃ h₁₂ g₁₃ g₁₂ g₁₁ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) (i j : Fin 4) :
    transcribedHessianMatrix h₁₃ h₁₂ g₁₃ g₁₂ g₁₁ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x ρ i j =
      ![
        ![transcribedHessL11 h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ x ρ,
          transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ, 0, 0],
        ![transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ,
          transcribedHessL22 r₀ f₁ f₂ f₃ x₁₀ x ρ, 0, 0],
        ![0, 0, transcribedHessL33 g₁₃ g₁₂ g₁₁ x ρ, transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ],
        ![0, 0, transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ, transcribedHessL44 k₂₂ x ρ]] i j := rfl

/-- Symmetry of `transcribedHessianMatrix`. -/
theorem transcribedHessianMatrix_isSymm
    (h₁₃ h₁₂ g₁₃ g₁₂ g₁₁ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    (transcribedHessianMatrix h₁₃ h₁₂ g₁₃ g₁₂ g₁₁ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x ρ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma hasFDerivAt_delta_sq (r₀ f₁ f₂ f₃ x₁₀ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (transcribedDelta r₀ f₁ f₂ f₃ x₁₀ y) ^ 2)
      ((2 * transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x * (f₂ * Real.tan (r₀ * x 1 / 2))) • proj4 0 +
        (2 * transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x *
          (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) *
            transcribedF4 f₁ f₂ f₃ x₁₀ x)) • proj4 1) x := by
  have hall := (hasFDerivAt_transcribedDelta r₀ f₁ f₂ f₃ x₁₀ hcos).pow 2
  suffices hderiv : _ =
      (2 * transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x * (f₂ * Real.tan (r₀ * x 1 / 2))) • proj4 0 +
        (2 * transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x *
          (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2) *
            transcribedF4 f₁ f₂ f₃ x₁₀ x)) • proj4 1 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
  ring

private lemma hasFDerivAt_transcribedGradL1
    {h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ : ℝ} {x : EuclideanSpace ℝ (Fin 4)} (ρ : Fin 4 → ℝ)
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    HasFDerivAt (fun y ↦ transcribedGradL1 h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ y ρ)
      (transcribedHessL11 h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 0 +
        transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 1) x := by
  have htan : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ Real.tan (r₀ * y 1 / 2))
      ((0 : ℝ) • proj4 0 + (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) • proj4 1) x := by
    rw [zero_smul, zero_add]
    exact hasFDerivAt_tan_half r₀ hcos
  have hnum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 + Real.tan (r₀ * y 1 / 2) ^ 2)
      ((0 : ℝ) • proj4 0 +
        (2 * Real.tan (r₀ * x 1 / 2) * (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2))) • proj4 1)
      x := by
    have hall := (htan.pow 2).const_add 1
    suffices hderiv : _ =
        (0 : ℝ) • proj4 0 +
          (2 * Real.tan (r₀ * x 1 / 2) * (r₀ / 2 * (1 / Real.cos (r₀ * x 1 / 2) ^ 2))) • proj4 1 by
      rwa [← hderiv]
    ext u
    simp only [add_apply, smul_apply, zero_smul, zero_apply, smul_eq_mul,
      Nat.add_one_sub_one, pow_one]
    ring
  have hquot := hasFDerivAt_div_proj01 hnum (hasFDerivAt_delta_sq r₀ f₁ f₂ f₃ x₁₀ hcos)
    (pow_ne_zero 2 hΔ)
  have hpoly : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        ρ 0 * (3 * h₁₃ * (y 0) ^ 2 + 2 * h₁₂ * (y 0) + h₁₁) + ρ 3)
      ((ρ 0 * (6 * h₁₃ * (x 0) + 2 * h₁₂)) • proj4 0) x := by
    have hx0 := hasFDerivAt_proj4 0 x
    have hall := (((((hx0.pow 2).const_mul (3 * h₁₃)).fun_add
      (hx0.const_mul (2 * h₁₂))).add_const h₁₁).const_mul (ρ 0)).add_const (ρ 3)
    suffices hderiv : _ = (ρ 0 * (6 * h₁₃ * (x 0) + 2 * h₁₂)) • proj4 0 by
      rwa [← hderiv]
    ext u
    simp only [add_apply, smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one]
    ring
  have hsec := one_div_cos_sq_eq_one_add_tan_sq hcos
  have hall := hpoly.fun_add (hquot.const_mul ((-ρ 2 * f₂) / f₁))
  suffices hderiv : _ =
      transcribedHessL11 h₁₃ h₁₂ r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 0 +
        transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 1 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul,
    transcribedHessL11_apply, transcribedHessL12_apply, transcribedDelta_apply] at *
  have hΔ' : 1 + Real.tan (r₀ * x 1 / 2) * transcribedF4 f₁ f₂ f₃ x₁₀ x ≠ 0 := hΔ
  rw [hsec]
  field_simp [hf₁, hΔ']
  ring

private lemma hasFDerivAt_transcribedGradL2
    {r₀ f₁ f₂ f₃ x₁₀ : ℝ} {x : EuclideanSpace ℝ (Fin 4)} (ρ : Fin 4 → ℝ)
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    HasFDerivAt (fun y ↦ transcribedGradL2 r₀ f₁ f₂ f₃ x₁₀ y ρ)
      (transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 0 +
        transcribedHessL22 r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 1) x := by
  have hf4_sq : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 + (transcribedF4 f₁ f₂ f₃ x₁₀ y) ^ 2)
      ((2 * transcribedF4 f₁ f₂ f₃ x₁₀ x * f₂) • proj4 0 + (0 : ℝ) • proj4 1) x := by
    have hall := ((hasFDerivAt_transcribedF4 f₁ f₂ f₃ x₁₀ x).pow 2).const_add 1
    suffices hderiv : _ = (2 * transcribedF4 f₁ f₂ f₃ x₁₀ x * f₂) • proj4 0 + (0 : ℝ) • proj4 1 by
      rwa [← hderiv]
    ext u
    simp only [add_apply, smul_apply, zero_smul, zero_apply, smul_eq_mul,
      Nat.add_one_sub_one, pow_one]
    ring
  have hsec_fd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ 1 / Real.cos (r₀ * y 1 / 2) ^ 2)
      ((0 : ℝ) • proj4 0 +
        (r₀ * Real.tan (r₀ * x 1 / 2) * (1 / Real.cos (r₀ * x 1 / 2) ^ 2)) • proj4 1) x := by
    rw [zero_smul, zero_add]
    exact hasFDerivAt_secSq_half r₀ hcos
  have hnum := hasFDerivAt_mul_proj01 hf4_sq hsec_fd
  have hquot := hasFDerivAt_div_proj01 hnum (hasFDerivAt_delta_sq r₀ f₁ f₂ f₃ x₁₀ hcos)
    (pow_ne_zero 2 hΔ)
  have hsec := one_div_cos_sq_eq_one_add_tan_sq hcos
  have hall := (hquot.const_mul (ρ 2 * r₀ / (2 * f₁))).add_const (ρ 3)
  suffices hderiv : _ =
      transcribedHessL12 r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 0 +
        transcribedHessL22 r₀ f₁ f₂ f₃ x₁₀ x ρ • proj4 1 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul,
    transcribedHessL12_apply, transcribedHessL22_apply, transcribedDelta_apply] at *
  have hΔ' : 1 + Real.tan (r₀ * x 1 / 2) * transcribedF4 f₁ f₂ f₃ x₁₀ x ≠ 0 := hΔ
  rw [hsec]
  field_simp [hf₁, hΔ']
  ring

private lemma hasFDerivAt_transcribedGradL3
    (k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    HasFDerivAt (fun y ↦ transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ y ρ)
      (transcribedHessL33 g₁₃ g₁₂ g₁₁ x ρ • proj4 2 +
        transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ • proj4 3) x := by
  have hx2 := hasFDerivAt_proj4 2 x
  have hx3 := hasFDerivAt_proj4 3 x
  have h1 := ((hx2.pow 2).const_mul (3 * g₁₃))
  have h2 := ((hx3.const_mul (2 * g₁₂)).fun_mul hx2)
  have h3 := (hx2.const_mul (2 * g₁₁))
  have h4 := ((hx3.pow 2).const_mul k₂₂)
  have h5 := (hx3.const_mul k₂₃)
  have hall := ((((((h1.fun_add h2).fun_add h3).add_const k₂₀).fun_add h4).fun_add h5).const_mul
    (ρ 1)).const_add (-k₁₀ + ρ 3)
  have hfn : (fun y ↦ transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ y ρ) =
      fun y ↦ -k₁₀ + ρ 3 + ρ 1 *
        ((3 * g₁₃ * y 2 ^ 2 + 2 * g₁₂ * y 3 * y 2 + 2 * g₁₁ * y 2 + k₂₀) +
          k₂₂ * y 3 ^ 2 + k₂₃ * y 3) := by
    ext y; simp only [transcribedGradL3_apply]
  rw [hfn]
  suffices hderiv : _ =
      transcribedHessL33 g₁₃ g₁₂ g₁₁ x ρ • proj4 2 +
        transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ • proj4 3 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, transcribedHessL33_apply, transcribedHessL34_apply]
  ring

private lemma hasFDerivAt_transcribedGradL4
    (g₁₂ k₂₂ k₂₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) (ρ : Fin 4 → ℝ) :
    HasFDerivAt (fun y ↦ transcribedGradL4 g₁₂ k₂₂ k₂₃ y ρ)
      (transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ • proj4 2 +
        transcribedHessL44 k₂₂ x ρ • proj4 3) x := by
  have hx2 := hasFDerivAt_proj4 2 x
  have hx3 := hasFDerivAt_proj4 3 x
  have h1 := ((hx2.pow 2).const_mul g₁₂)
  have h2 := ((hx2.const_mul (2 * k₂₂)).fun_mul hx3)
  have h3 := (hx2.const_mul k₂₃)
  have hall := (((h1.fun_add h2).fun_add h3).const_mul (ρ 1)).const_add (-1 + ρ 2)
  have hfn : (fun y ↦ transcribedGradL4 g₁₂ k₂₂ k₂₃ y ρ) =
      fun y ↦ -1 + ρ 2 + ρ 1 * ((g₁₂ * y 2 ^ 2 + 2 * k₂₂ * y 2 * y 3) + k₂₃ * y 2) := by
    ext y; simp only [transcribedGradL4_apply]
  rw [hfn]
  suffices hderiv : _ =
      transcribedHessL34 g₁₂ k₂₂ k₂₃ x ρ • proj4 2 +
        transcribedHessL44 k₂₂ x ρ • proj4 3 by
    rwa [← hderiv]
  ext u
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.add_one_sub_one, pow_one, transcribedHessL34_apply, transcribedHessL44_apply]
  ring

/-- Under `hcos`, `hf₁`, and `hΔ`, the coordinate Hessian matrix of `transcribedLagrangian` at `x`
equals `transcribedHessianMatrix`. -/
theorem hessianMatrix_transcribedLagrangian_eq
    {k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} (ρ : Fin 4 → ℝ)
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0) :
    hessianMatrix
      (fun y ↦ transcribedLagrangian
        k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ) x =
      transcribedHessianMatrix h₁₃ h₁₂ g₁₃ g₁₂ g₁₁ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x ρ := by
  let L : EuclideanSpace ℝ (Fin 4) → ℝ := fun y ↦
    transcribedLagrangian k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ
  have hcos_ev : ∀ᶠ y in 𝓝 x, Real.cos (r₀ * y 1 / 2) ≠ 0 :=
    ((Real.continuous_cos.comp
      ((continuous_const.mul (proj4 1).continuous).div_const 2)).continuousAt).eventually_ne hcos
  have hΔ_ev : ∀ᶠ y in 𝓝 x, transcribedDelta r₀ f₁ f₂ f₃ x₁₀ y ≠ 0 :=
    (contDiffAt_transcribedDelta hcos).continuousAt.eventually_ne hΔ
  have hreg_ev := hcos_ev.and hΔ_ev
  have h0_ev : (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 0 (1 : ℝ))) =ᶠ[𝓝 x]
      (fun y ↦ transcribedGradL1 h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ y ρ) :=
    hreg_ev.mono fun y hy ↦ fderiv_transcribedLagrangian_single_zero ρ hy.1 hf₁ hy.2
  have h1_ev : (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 1 (1 : ℝ))) =ᶠ[𝓝 x]
      (fun y ↦ transcribedGradL2 r₀ f₁ f₂ f₃ x₁₀ y ρ) :=
    hreg_ev.mono fun y hy ↦ fderiv_transcribedLagrangian_single_one ρ hy.1 hf₁ hy.2
  have h2_ev : (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 2 (1 : ℝ))) =ᶠ[𝓝 x]
      (fun y ↦ transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ y ρ) :=
    hreg_ev.mono fun y hy ↦ fderiv_transcribedLagrangian_single_two ρ hy.1 hf₁ hy.2
  have h3_ev : (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 3 (1 : ℝ))) =ᶠ[𝓝 x]
      (fun y ↦ transcribedGradL4 g₁₂ k₂₂ k₂₃ y ρ) :=
    hreg_ev.mono fun y hy ↦ fderiv_transcribedLagrangian_single_three ρ hy.1 hf₁ hy.2
  have hL_cd : ContDiffAt ℝ 2 L x := by
    have hL_eq : L = fun y ↦ transcribedObj k₁₀ y + ∑ i : Fin 4, ρ i *
        transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ i y := by
      ext y
      rfl
    rw [hL_eq]
    exact (contDiffAt_transcribedObj k₁₀ x).add
      (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_transcribedPhi hcos hf₁ hΔ i))
  have hd_fderiv : DifferentiableAt ℝ (fderiv ℝ L) x :=
    (hL_cd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsymm : IsSymmSndFDerivAt ℝ L x :=
    hL_cd.isSymmSndFDerivAt (by simp)
  have hcol (k : Fin 4) : fderiv ℝ (fderiv ℝ L) x (EuclideanSpace.single k (1 : ℝ)) =
      fderiv ℝ (fun y ↦ fderiv ℝ L y (EuclideanSpace.single k (1 : ℝ))) x := by
    have hclm := fderiv_clm_apply hd_fderiv
      (differentiableAt_const (EuclideanSpace.single k (1 : ℝ)))
    ext u
    have hev := congr_arg (fun T : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ ↦ T u) hclm
    have hev' : fderiv ℝ (fun y ↦ fderiv ℝ L y (EuclideanSpace.single k (1 : ℝ))) x u =
        fderiv ℝ (fderiv ℝ L) x u (EuclideanSpace.single k (1 : ℝ)) := by
      simpa using hev
    rw [hev', hsymm.eq]
  ext i j
  rw [hessianMatrix_apply]
  change fderiv ℝ (fderiv ℝ L) x (EuclideanSpace.single i (1 : ℝ))
    (EuclideanSpace.single j (1 : ℝ)) = _
  rw [hcol i]
  rcases i with ⟨_ | _ | _ | _ | _, hi⟩
  · change fderiv ℝ (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 0 (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ)) = _
    rw [h0_ev.fderiv_eq, (hasFDerivAt_transcribedGradL1 ρ hcos hf₁ hΔ).fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 1 (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ)) = _
    rw [h1_ev.fderiv_eq, (hasFDerivAt_transcribedGradL2 ρ hcos hf₁ hΔ).fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 2 (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ)) = _
    rw [h2_ev.fderiv_eq, (hasFDerivAt_transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ x ρ).fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ (fun y ↦ fderiv ℝ L y (EuclideanSpace.single 3 (1 : ℝ))) x
      (EuclideanSpace.single j (1 : ℝ)) = _
    rw [h3_ev.fderiv_eq, (hasFDerivAt_transcribedGradL4 g₁₂ k₂₂ k₂₃ x ρ).fderiv]
    fin_cases j <;> simp
  · omega

/-! ### 5. End-to-End Second-Order Sufficient Conditions and Regularity Witness -/

/-- **End-to-end second-order sufficient conditions for the three-arc transcribed NLP**: if `x`
satisfies the regularity conditions (`cos ≠ 0`, `f₁ ≠ 0`, `Δ ≠ 0`), feasibility `Φ(x) = 0`,
explicit Lagrangian gradient stationarity `L_x(x, ρ) = 0`, row linear independence of the
explicit constraint Jacobian $\Phi_x(x)$, and positive definiteness of the explicit block-diagonal
Lagrangian Hessian $L_{xx}(x, \rho)$ on $\ker \Phi_x(x) \setminus \{0\}$, then `x` is a strict
and isolated local minimizer of `transcribedObj` on `{y | ∀ i, transcribedPhi ... i y = 0}` with
locally unique primal-dual solution `(x, ρ)`. -/
theorem transcribed_eq_ssc_of_kkt
    {k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ : ℝ}
    {x : EuclideanSpace ℝ (Fin 4)} {ρ : Fin 4 → ℝ}
    (hcos : Real.cos (r₀ * x 1 / 2) ≠ 0) (hf₁ : f₁ ≠ 0)
    (hΔ : transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0)
    (hfeas : ∀ i,
      transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ i x = 0)
    (hgrad1 : transcribedGradL1 h₁₃ h₁₂ h₁₁ r₀ f₁ f₂ f₃ x₁₀ x ρ = 0)
    (hgrad2 : transcribedGradL2 r₀ f₁ f₂ f₃ x₁₀ x ρ = 0)
    (hgrad3 : transcribedGradL3 k₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ x ρ = 0)
    (hgrad4 : transcribedGradL4 g₁₂ k₂₂ k₂₃ x ρ = 0)
    (hlicq : LinearIndependent ℝ
      (transcribedJacobianMatrix h₁₃ h₁₂ h₁₁ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x))
    (hssc : ∀ v : Fin 4 → ℝ, v ≠ 0 →
      transcribedJacobianMatrix h₁₃ h₁₂ h₁₁ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x *ᵥ v = 0 →
      0 < v ⬝ᵥ (transcribedHessianMatrix h₁₃ h₁₂ g₁₃ g₁₂ g₁₁ k₂₂ k₂₃ r₀ f₁ f₂ f₃ x₁₀ x ρ *ᵥ v)) :
    IsStrictLocalMinOn (transcribedObj k₁₀)
        {y | ∀ i,
          transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀
            i y = 0} x ∧
      IsIsolatedLocalMinOn (transcribedObj k₁₀)
        {y | ∀ i,
          transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀
            i y = 0} x ∧
      ∀ᶠ y in 𝓝 x, ∀ ρ' : Fin 4 → ℝ,
        (∀ i,
          transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀
            i y = 0) →
        fderiv ℝ
          (fun z ↦ transcribedLagrangian
            k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ z ρ') y = 0 →
        y = x ∧ ρ' = ρ := by
  have hG := contDiffAt_transcribedObj k₁₀ x
  have hΦ : ∀ i, ContDiffAt ℝ 2
      (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ i) x :=
    contDiffAt_transcribedPhi hcos hf₁ hΔ
  have hstat : fderiv ℝ
      (fun y ↦ eqLagrangianSum (transcribedObj k₁₀)
        (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀)
        y ρ) x = 0 :=
    (fderiv_transcribedLagrangian_eq_zero_iff ρ hcos hf₁ hΔ).mpr ⟨hgrad1, hgrad2, hgrad3, hgrad4⟩
  have hJ := constraintJacobianMatrix_transcribedPhi_eq
    (h₁₃ := h₁₃) (h₁₂ := h₁₂) (h₁₁ := h₁₁) (h₁₀ := h₁₀)
    (g₁₃ := g₁₃) (g₁₂ := g₁₂) (g₁₁ := g₁₁) (k₂₀ := k₂₀) (k₂₂ := k₂₂) (k₂₃ := k₂₃)
    (qf := qf) (k₃₁ := k₃₁) (k₃₂ := k₃₂) hcos hf₁ hΔ
  have hH := hessianMatrix_transcribedLagrangian_eq
    (k₁₀ := k₁₀) (h₁₃ := h₁₃) (h₁₂ := h₁₂) (h₁₁ := h₁₁) (h₁₀ := h₁₀)
    (g₁₃ := g₁₃) (g₁₂ := g₁₂) (g₁₁ := g₁₁) (k₂₀ := k₂₀) (k₂₂ := k₂₂) (k₂₃ := k₂₃)
    (qf := qf) (k₃₁ := k₃₁) (k₃₂ := k₃₂) ρ hcos hf₁ hΔ
  have hlicq' : LinearIndependent ℝ
      (constraintJacobianMatrix
        (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀) x) := by
    rwa [hJ]
  have hssc' : ∀ v : Fin 4 → ℝ, v ≠ 0 →
      constraintJacobianMatrix
        (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀) x *ᵥ
        v = 0 →
      0 < v ⬝ᵥ (hessianMatrix
        (fun y ↦ eqLagrangianSum (transcribedObj k₁₀)
          (transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀)
          y ρ) x *ᵥ v) := by
    intro v hv hJv
    rw [hJ] at hJv
    change 0 < v ⬝ᵥ (hessianMatrix
      (fun y ↦ transcribedLagrangian
        k₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ y ρ) x *ᵥ v)
    rw [hH]
    exact hssc v hv hJv
  exact ⟨isStrictLocalMinOn_of_eq_ssc hG hΦ hfeas hstat hssc',
    isIsolatedLocalMinOn_of_eq_ssc hG hΦ hfeas hstat hlicq' hssc',
    exists_nhds_unique_multiplier_of_eq_ssc hG hΦ hfeas hstat hlicq' hssc'⟩

/-- **Non-degenerate regularity witness on the conceptual-HEA three-arc trajectory**:
at the conceptual-HEA cruise parameters and the feasible three-arc NLP point
`x = (1 / 5, 3 / 5, 1 / 5, z)`, the regularity conditions `Real.cos (r₀ * x 1 / 2) ≠ 0`,
`f₁ ≠ 0`, and `transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0` hold jointly alongside full NLP
feasibility. -/
theorem exists_transcribed_calculus_witness :
    ∃ (r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀ h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf z : ℝ),
      let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 5, 3 / 5, 1 / 5, z]
      Real.cos (r₀ * x 1 / 2) ≠ 0 ∧
        f₁ ≠ 0 ∧
        transcribedDelta r₀ f₁ f₂ f₃ x₁₀ x ≠ 0 ∧
        (∀ i,
          transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ x₁₀
            i x = 0) := by
  let k₁₁ := physK11 (1 / 600) 0 4000 (1 / 10000000) 560000 0 1
  let k₁₀ := physK10 (1 / 600) 0 4000 (2 / 100) (1 / 10000000) 560000 0
  let k₂₁ := physK21 (1 / 1440000) 0 4000 (95 / 100) 540 560000 0 1
  let k₂₀ := physK20 (1 / 600) (-575 / 60) (1 / 1440000) 0 4000 (909 / 1000) 32 (24 / 1000)
    (56 / 1000) (981 / 100) 80 (7 / 10) (95 / 100) 540 560000 0
  let k₂₂ := physK22 (1 / 600) (1 / 1440000) 0 4000 (909 / 1000) 32 (56 / 1000) (981 / 100) 80
    (7 / 10) (95 / 100) 540
  let k₂₃ := physK23 (1 / 600) (-575 / 60) (1 / 1440000) 0 4000 (909 / 1000) 32 (56 / 1000)
    (981 / 100) 80 (7 / 10) (95 / 100) 540
  let k₃₀ := bndK30 k₁₁ k₁₀ k₂₁ k₂₀
  let k₃₁ := bndK31 k₁₁ k₂₁ k₂₃
  let k₃₂ := bndK32 k₁₁ k₂₁ k₂₂
  let r₀ := bndR0 k₃₀ k₃₁ k₃₂
  let f₁ := bndF1 k₃₂ r₀
  let f₂ := bndF2 k₁₁ k₁₀ k₃₂ r₀
  let f₃ := bndF3 k₃₁ r₀
  let h₁₃ := maxArcH13 k₁₁ k₁₀ k₂₂
  let h₁₂ := maxArcH12 k₁₁ k₁₀ k₂₂ k₂₃ 1
  let h₁₁ := maxArcH11 k₂₁ k₂₀ k₂₂ k₂₃ 1
  let h₁₀ := 1 - (h₁₃ * (1 / 5) ^ 3 + h₁₂ * (1 / 5) ^ 2 + h₁₁ * (1 / 5))
  let g₁₃ := minArcG13 k₁₀ k₂₂
  let g₁₂ := minArcG12 k₁₀ k₂₂
  let g₁₁ := minArcG11 k₁₀ k₂₃
  let z := bndArcMass k₃₁ k₃₂ r₀ (1 / 5) (maxArcMass 1 k₁₁ k₁₀ (1 / 5)) (4 / 5)
  let qf := minArcCharge g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ z (4 / 5) 1
  have hk₁₁ : k₁₁ = -28 / 75 := by simp only [k₁₁, physK11_apply]; norm_num
  have hk₁₀ : k₁₀ = -2 / 15 := by simp only [k₁₀, physK10_apply]; norm_num
  have hk₂₁ : k₂₁ = 14000 / 4617 := by simp only [k₂₁, physK21_apply]; norm_num
  have hk₂₀ : k₂₀ = -3136140037 / 1221696000 := by simp only [k₂₀, physK20_apply]; norm_num
  have hk₂₂ : k₂₂ = -11881 / 921120 := by simp only [k₂₂, physK22_apply]; norm_num
  have hk₂₃ : k₂₃ = -273263 / 1105344 := by simp only [k₂₃, physK23_apply]; norm_num
  have hk₃₀ : k₃₀ = 762519946327 / 1696800000000 := by
    simp only [k₃₀, bndK30_apply, hk₁₁, hk₁₀, hk₂₁, hk₂₀]; norm_num
  have hk₃₁ : k₃₁ = 2459367 / 80800000 := by
    simp only [k₃₁, bndK31_apply, hk₁₁, hk₂₁, hk₂₃]; norm_num
  have hk₃₂ : k₃₂ = 320787 / 202000000 := by
    simp only [k₃₂, bndK32_apply, hk₁₁, hk₂₁, hk₂₂]; norm_num
  have hdisc_val : 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 = 133125214923 / 69042968750000 := by
    rw [hk₃₀, hk₃₁, hk₃₂]; norm_num
  have hdisc : 0 < 4 * k₃₂ * k₃₀ - k₃₁ ^ 2 := by rw [hdisc_val]; norm_num
  have hr₀_pos : 0 < r₀ := by
    simp only [r₀, bndR0_apply, hdisc_val]; exact Real.sqrt_pos.mpr (by norm_num)
  have hr₀_hi : r₀ < 440 / 10000 := by
    simp only [r₀, bndR0_apply, hdisc_val]; exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hf₁_ne : f₁ ≠ 0 := by
    simp only [f₁, bndF1_apply, hk₃₂]
    exact div_ne_zero (by norm_num) hr₀_pos.ne'
  let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1 / 5, 3 / 5, 1 / 5, z]
  have hx0 : x 0 = 1 / 5 := rfl
  have hx1 : x 1 = 3 / 5 := rfl
  have hx2 : x 2 = 1 / 5 := rfl
  have hx3 : x 3 = z := rfl
  have hθ_pos : 0 < r₀ * x 1 / 2 := by rw [hx1]; positivity
  have hθ_lt : r₀ * x 1 / 2 < Real.pi / 2 := by
    rw [hx1]; linarith [hr₀_hi, Real.two_le_pi]
  have hcos : Real.cos (r₀ * x 1 / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ_pos], hθ_lt⟩).ne'
  have htan_pos : 0 < Real.tan (r₀ * x 1 / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
  have hf4_pos : 0 < transcribedF4 f₁ f₂ f₃ 1 x := by
    simp only [transcribedF4_apply, hx0, f₁, f₂, f₃, bndF1_apply, bndF2_apply, bndF3_apply]
    have hnum : 0 < 2 * k₃₂ + 2 * k₃₂ * (k₁₁ + k₁₀) * (1 / 5) + k₃₁ := by
      rw [hk₃₂, hk₁₁, hk₁₀, hk₃₁]; norm_num
    have hrew : 2 * k₃₂ / r₀ * 1 + 2 * k₃₂ * (k₁₁ + k₁₀) / r₀ * (1 / 5) + k₃₁ / r₀ =
        (2 * k₃₂ + 2 * k₃₂ * (k₁₁ + k₁₀) * (1 / 5) + k₃₁) / r₀ := by ring
    rw [hrew]
    exact div_pos hnum hr₀_pos
  have hΔ : transcribedDelta r₀ f₁ f₂ f₃ 1 x ≠ 0 := by
    rw [transcribedDelta_apply]
    linarith [mul_pos htan_pos hf4_pos]
  have htan_c0 :
      Real.tan (bndPhaseC0 k₃₁ k₃₂ r₀ (maxArcMass 1 k₁₁ k₁₀ (1 / 5))) =
        transcribedF4 f₁ f₂ f₃ 1 x := by
    simp only [bndPhaseC0_apply, Real.tan_arctan, maxArcMass_apply, transcribedF4_apply, hx0,
      f₁, f₂, f₃, bndF1_apply, bndF2_apply, bndF3_apply]
    field_simp [hr₀_pos.ne']
  have hden : 1 + Real.tan (r₀ * (4 / 5 - 1 / 5) / 2) *
      (f₁ * 1 + f₂ * (1 / 5) + f₃) ≠ 0 := by
    have heq : 1 + Real.tan (r₀ * (4 / 5 - 1 / 5) / 2) * (f₁ * 1 + f₂ * (1 / 5) + f₃) =
        transcribedDelta r₀ f₁ f₂ f₃ 1 x := by
      simp only [transcribedDelta_apply, transcribedF4_apply, hx0, hx1]
      norm_num
    rw [heq]
    exact hΔ
  have hcos' : Real.cos (r₀ * (4 / 5 - 1 / 5) / 2) ≠ 0 := by
    convert hcos using 2
    rw [hx1]
    norm_num
  have hphi : ∀ i,
      transcribedPhi h₁₃ h₁₂ h₁₁ h₁₀ g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf r₀ f₁ f₂ f₃ k₃₁ k₃₂ 1 i x = 0 := by
    intro i
    fin_cases i
    · change transcribedPhi1 h₁₃ h₁₂ h₁₁ h₁₀ x = 0
      simp only [transcribedPhi1_apply, hx0, h₁₀]; ring
    · change transcribedPhi2 g₁₃ g₁₂ g₁₁ k₂₀ k₂₂ k₂₃ qf x = 0
      simp only [transcribedPhi2_apply, hx2, hx3, qf, minArcCharge_apply]
      ring
    · change transcribedPhi3 r₀ f₁ f₂ f₃ k₃₁ k₃₂ 1 x = 0
      have hrat := bndArcMass_eq_rational_tan (t₁ := 1 / 5) (ξ₁ := 1 / 5) (ξ₂ := 4 / 5 - 1 / 5)
        (by rw [hk₃₂]; norm_num) hr₀_pos.ne' hcos' hden
      rw [show (1 / 5 : ℝ) + (4 / 5 - 1 / 5) = 4 / 5 by norm_num,
        show (4 / 5 - 1 / 5 : ℝ) = 3 / 5 by norm_num] at hrat
      simp only [transcribedPhi3_apply, hx0, hx1, hx3]
      rw [show (z : ℝ) = bndArcMass k₃₁ k₃₂ r₀ (1 / 5) (maxArcMass 1 k₁₁ k₁₀ (1 / 5)) (4 / 5)
        from rfl, hrat]
      ring
    · change transcribedPhi4 x = 0
      simp only [transcribedPhi4_apply, hx0, hx1, hx2]
      norm_num
  exact ⟨r₀, f₁, f₂, f₃, k₃₁, k₃₂, 1, h₁₃, h₁₂, h₁₁, h₁₀, g₁₃, g₁₂, g₁₁, k₂₀, k₂₂, k₂₃, qf, z,
    hcos, hf₁_ne, hΔ, hphi⟩

end Papers.arxiv_2208_08969

end
