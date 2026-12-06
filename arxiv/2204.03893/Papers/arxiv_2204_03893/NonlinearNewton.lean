module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, "On the fast assemblage of
   finite element matrices with application to nonlinear heat transfer problems",
   arXiv:2204.03893, https://arxiv.org/abs/2204.03893, DOI:
   https://doi.org/10.1016/j.amc.2022.127516. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2204_03893.GalerkinMethod
public import Papers.arxiv_2204_03893.KhatriRaoVec

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Nonlinear Finite Element Semi-Discretization, Newton Tensors, and Tangent Symmetries

Formalization in Lean 4 under standard Lean axioms of the nonlinear FEM semi-discretization,
implicit Euler Newton–Raphson linearization, third-order tangent tensors via Fréchet
differentiation under the integral sign, rectangular domain regularity helpers, and
symmetry/nonsymmetry and affine-coefficient properties from Yannis Voet, *On the fast assemblage of
finite element matrices with application to nonlinear heat transfer problems* (`arXiv:2204.03893v2`,
Sections 5 and 7). The transient heat transfer case study from Section 6.2 is formalized in
`Papers.arxiv_2204_03893.HeatTransfer`.

## Main declarations

- `nonlinearMassMatrix`, `nonlinearConductivityMatrix`, `nonlinearReactionMatrix`,
  `nonlinearStiffnessMatrix`, `nonlinearLoadVec`, `nonlinear_galerkin_variational_iff_mulVec_eq`.
- `uniformTimeStep`, `implicitEulerResidual`, `newtonStep`, `coordJacobian_mulVec_newtonStep_sub`,
  `newtonStep_eq_self_iff` (via `AdjointSensitivity.coordJacobian`).
- `globalMassTensor`, `globalConductivityTensor`, `globalReactionTensor`, `globalStiffnessTensor`,
  `globalNeumannTangentMatrix`, `hasFDerivAt_*`, `hasDerivAt_*`,
  `coordJacobian_implicitEulerResidual`, `coordJacobian_implicitEulerResidual_of_contDiffOn`.
- `globalMassTensor_symm12/13/23`, `globalConductivityTensor_symm12`,
  `globalStiffnessTensor_symm12`, `globalNeumannTangentMatrix_isSymm`,
  `coordJacobian_implicitEulerResidual_isSymm_of_deriv_c_eq_zero`,
  `rect2D_regularity_of_continuous`, `rect2D_regularity_of_contDiff`,
  `not_isSymm_contractMode2_globalConductivityTensor_rect2D`,
  `not_isSymm_coordJacobian_implicitEulerResidual_rect2D`, `globalMassTensor_affine_const`,
  `globalConductivityTensor_affine_const`.

## Source correspondence

Corresponds to Y. Voet, *On the fast assemblage of finite element matrices with application to
nonlinear heat transfer problems*, `arXiv:2204.03893v2`, Section 5
and Section 7 (affine-coefficient constant tangent tensors).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_03893

open MeasureTheory
open scoped Matrix Topology

/-! ### 1. State-Dependent Nonlinear FEM Matrices, Load Vector, and Semi-Discrete ODE -/

section NonlinearMatrices

section
variable {I : Type*} [Fintype I] {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- State-dependent global mass matrix `M_{ij}(u) = ∫_Ω m(u_h(x)) φ_j(x) φ_i(x) dx`. -/
noncomputable def nonlinearMassMatrix (m : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : Matrix I I ℝ := globalMassMatrix Ω (fun x ↦ m (galerkinFun φ u x)) φ
theorem nonlinearMassMatrix_def (m : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) :
    nonlinearMassMatrix Ω m φ u = globalMassMatrix Ω (fun x ↦ m (galerkinFun φ u x)) φ := by rfl
@[simp, grind =] theorem nonlinearMassMatrix_apply (m : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) (i j : I) :
    nonlinearMassMatrix Ω m φ u i j = ∫ x in Ω, m (galerkinFun φ u x) * φ j x * φ i x := by
  rw [nonlinearMassMatrix_def, globalMassMatrix_apply]

/-- State-dependent global conductivity matrix `C_{ij}(u) = ∫_Ω c(u_h(x)) (∇φ_j · ∇φ_i) dx`. -/
noncomputable def nonlinearConductivityMatrix (c : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : Matrix I I ℝ :=
  globalConductivityMatrix Ω (fun x ↦ c (galerkinFun φ u x)) φ
theorem nonlinearConductivityMatrix_def (c : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : nonlinearConductivityMatrix Ω c φ u =
    globalConductivityMatrix Ω (fun x ↦ c (galerkinFun φ u x)) φ := by rfl
@[simp, grind =] theorem nonlinearConductivityMatrix_apply (c : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) (i j : I) :
    nonlinearConductivityMatrix Ω c φ u i j = ∫ x in Ω, c (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x) := by
  rw [nonlinearConductivityMatrix_def, globalConductivityMatrix_apply]

/-- State-dependent global reaction matrix `A_{ij}(u) = ∫_Ω a(u_h(x)) φ_j(x) φ_i(x) dx`. -/
noncomputable def nonlinearReactionMatrix (a : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : Matrix I I ℝ := globalReactionMatrix Ω (fun x ↦ a (galerkinFun φ u x)) φ
theorem nonlinearReactionMatrix_def (a : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) :
    nonlinearReactionMatrix Ω a φ u =
      globalReactionMatrix Ω (fun x ↦ a (galerkinFun φ u x)) φ := by rfl
@[simp, grind =] theorem nonlinearReactionMatrix_apply (a : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) (i j : I) :
    nonlinearReactionMatrix Ω a φ u i j = ∫ x in Ω, a (galerkinFun φ u x) * φ j x * φ i x := by
  rw [nonlinearReactionMatrix_def, globalReactionMatrix_apply]

/-- State-dependent global diffusion–reaction stiffness matrix `K(u)`. -/
noncomputable def nonlinearStiffnessMatrix (c a : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : Matrix I I ℝ :=
  globalStiffnessMatrix Ω (fun x ↦ c (galerkinFun φ u x)) (fun x ↦ a (galerkinFun φ u x)) φ
theorem nonlinearStiffnessMatrix_def (c a : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : nonlinearStiffnessMatrix Ω c a φ u = globalStiffnessMatrix Ω
    (fun x ↦ c (galerkinFun φ u x)) (fun x ↦ a (galerkinFun φ u x)) φ := by rfl
@[simp, grind =] theorem nonlinearStiffnessMatrix_apply (c a : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) (i j : I) :
    nonlinearStiffnessMatrix Ω c a φ u i j = diffusionReactionForm Ω
      (fun x ↦ c (galerkinFun φ u x)) (fun x ↦ a (galerkinFun φ u x)) (φ j) (φ i) := by
  rw [nonlinearStiffnessMatrix_def, globalStiffnessMatrix_apply]

/-- State-dependent load vector `f_i(u) = ∫_Ω f φ_i dx + ∫ g_N(u_h(x)) φ_i dσ`. -/
noncomputable def nonlinearLoadVec (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (gN : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : I → ℝ := globalLoadVec Ω σ f (fun x ↦ gN (galerkinFun φ u x)) φ
theorem nonlinearLoadVec_def (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (gN : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : nonlinearLoadVec Ω σ f gN φ u =
    globalLoadVec Ω σ f (fun x ↦ gN (galerkinFun φ u x)) φ := by rfl
@[simp, grind =] theorem nonlinearLoadVec_apply (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (gN : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) (i : I) : nonlinearLoadVec Ω σ f gN φ u i =
    (∫ x in Ω, f x * φ i x) + (∫ x, gN (galerkinFun φ u x) * φ i x ∂σ) := by
  rw [nonlinearLoadVec_def, globalLoadVec_apply]

/-- Structural identity `nonlinearReactionMatrix Ω a φ u = nonlinearMassMatrix Ω a φ u`. -/
theorem nonlinearReactionMatrix_eq_nonlinearMassMatrix (a : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) :
    nonlinearReactionMatrix Ω a φ u = nonlinearMassMatrix Ω a φ u := by
  rw [nonlinearReactionMatrix_def, nonlinearMassMatrix_def]
  exact globalReactionMatrix_eq_globalMassMatrix Ω _ φ

/-- Additive decomposition `K(u) = C(u) + A(u)` of the state-dependent stiffness matrix. -/
theorem nonlinearStiffnessMatrix_eq_add (c a : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : nonlinearStiffnessMatrix Ω c a φ u =
    nonlinearConductivityMatrix Ω c φ u + nonlinearReactionMatrix Ω a φ u := by
  rw [nonlinearStiffnessMatrix_def, nonlinearConductivityMatrix_def, nonlinearReactionMatrix_def]
  exact globalStiffnessMatrix_eq_add Ω _ _ φ

/-- Symmetry `M(u)ᵀ = M(u)` of `nonlinearMassMatrix`. -/
theorem nonlinearMassMatrix_isSymm (m : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : (nonlinearMassMatrix Ω m φ u).IsSymm := by
  rw [nonlinearMassMatrix_def]; exact globalMassMatrix_isSymm Ω _ φ

/-- Symmetry `C(u)ᵀ = C(u)` of `nonlinearConductivityMatrix`. -/
theorem nonlinearConductivityMatrix_isSymm (c : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : (nonlinearConductivityMatrix Ω c φ u).IsSymm := by
  rw [nonlinearConductivityMatrix_def]; exact globalConductivityMatrix_isSymm Ω _ φ

/-- Symmetry `A(u)ᵀ = A(u)` of `nonlinearReactionMatrix`. -/
theorem nonlinearReactionMatrix_isSymm (a : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : (nonlinearReactionMatrix Ω a φ u).IsSymm := by
  rw [nonlinearReactionMatrix_def]; exact globalReactionMatrix_isSymm Ω _ φ

/-- Symmetry `K(u)ᵀ = K(u)` of `nonlinearStiffnessMatrix`. -/
theorem nonlinearStiffnessMatrix_isSymm (c a : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : (nonlinearStiffnessMatrix Ω c a φ u).IsSymm := by
  rw [nonlinearStiffnessMatrix_def]; exact globalStiffnessMatrix_isSymm Ω _ _ φ
end

/-- **Nonlinear semi-discrete Galerkin equivalence**: under a.e.-differentiability of `φ` on `Ω`,
testing against every `v_h ∈ Submodule.span ℝ (Set.range φ)` is equivalent to
`M(u(t)) *ᵥ uDot + K(u(t)) *ᵥ u(t) = f(u(t), t)`. -/
theorem nonlinear_galerkin_variational_iff_mulVec_eq {I : Type*} [Fintype I] {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) {m c a : ℝ → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {gN : ℝ → ℝ} {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : I → ℝ → ℝ} {uDot : I → ℝ} {t : ℝ} (hu : ∀ j : I, HasDerivAt (u j) (uDot j) t)
    (hφ_diff : ∀ j : I, ∀ᵐ x ∂volume.restrict Ω, DifferentiableAt ℝ (φ j) x)
    (hm_int : ∀ i j : I,
      IntegrableOn (fun x ↦ m (galerkinFun φ (fun k ↦ u k t) x) * φ j x * φ i x) Ω)
    (hc_int : ∀ i j : I, IntegrableOn (fun x ↦ c (galerkinFun φ (fun k ↦ u k t) x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x)) Ω)
    (ha_int : ∀ i j : I,
      IntegrableOn (fun x ↦ a (galerkinFun φ (fun k ↦ u k t) x) * φ j x * φ i x) Ω)
    (hf_int : ∀ i : I, IntegrableOn (fun x ↦ f t x * φ i x) Ω)
    (hg_int : ∀ i : I, Integrable (fun x ↦ gN (galerkinFun φ (fun k ↦ u k t) x) * φ i x) σ) :
    (∀ v_h ∈ Submodule.span ℝ (Set.range φ),
      weakParabolicEq Ω σ (fun x ↦ m (galerkinFun φ (fun k ↦ u k t) x))
        (fun x ↦ c (galerkinFun φ (fun k ↦ u k t) x))
        (fun x ↦ a (galerkinFun φ (fun k ↦ u k t) x)) (f t)
        (fun x ↦ gN (galerkinFun φ (fun k ↦ u k t) x))
        (fun x ↦ deriv (fun s ↦ galerkinFun φ (fun k ↦ u k s) x) t)
        (galerkinFun φ (fun k ↦ u k t)) v_h) ↔
      nonlinearMassMatrix Ω m φ (fun k ↦ u k t) *ᵥ uDot +
        nonlinearStiffnessMatrix Ω c a φ (fun k ↦ u k t) *ᵥ (fun k ↦ u k t) =
        nonlinearLoadVec Ω σ (f t) gN φ (fun k ↦ u k t) := by
  rw [nonlinearMassMatrix_def, nonlinearStiffnessMatrix_def, nonlinearLoadVec_def]
  exact galerkin_variational_iff_mulVec_eq hΩ σ hu hφ_diff hm_int hc_int ha_int hf_int hg_int

end NonlinearMatrices

/-! ### 2. Implicit Euler Time Discretization and Newton Iteration -/

section ImplicitEulerAndNewton

/-- Uniform time step `Δt = T / N` dividing `[0, T]` into `N` equal sub-intervals. -/
noncomputable def uniformTimeStep (T : ℝ) (N : ℕ) : ℝ := T / (N : ℝ)
theorem uniformTimeStep_def (T : ℝ) (N : ℕ) : uniformTimeStep T N = T / (N : ℝ) := by rfl

/-- Strict positivity of `uniformTimeStep T N` when `0 < T` and `0 < N`. -/
theorem uniformTimeStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) :
    0 < uniformTimeStep T N := by rw [uniformTimeStep_def]; exact div_pos hT (Nat.cast_pos.mpr hN)

/-- `N` uniform steps of length `uniformTimeStep T N` sum to `T` whenever `0 < N`. -/
theorem mul_uniformTimeStep (T : ℝ) {N : ℕ} (hN : 0 < N) : (N : ℝ) * uniformTimeStep T N = T := by
  rw [uniformTimeStep_def]; exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')

/-- **Implicit Euler nonlinear residual**
`F(u) = M(u)(u - u_prev) + dt • (K(u) u) - dt • f(u, t_{s+1})` with step size `dt`. -/
noncomputable def implicitEulerResidual {I : Type*} [Fintype I] {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (m c a : ℝ → ℝ) (f_next : EuclideanSpace ℝ (Fin d) → ℝ) (gN : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (u_prev u : I → ℝ) : I → ℝ :=
  nonlinearMassMatrix Ω m φ u *ᵥ (u - u_prev) +
    dt • (nonlinearStiffnessMatrix Ω c a φ u *ᵥ u) - dt • nonlinearLoadVec Ω σ f_next gN φ u
theorem implicitEulerResidual_def {I : Type*} [Fintype I] {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (m c a : ℝ → ℝ) (f_next : EuclideanSpace ℝ (Fin d) → ℝ) (gN : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (u_prev u : I → ℝ) :
    implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev u =
      nonlinearMassMatrix Ω m φ u *ᵥ (u - u_prev) +
        dt • (nonlinearStiffnessMatrix Ω c a φ u *ᵥ u) -
        dt • nonlinearLoadVec Ω σ f_next gN φ u := by rfl
@[simp, grind =] theorem implicitEulerResidual_apply {I : Type*} [Fintype I] {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (m c a : ℝ → ℝ) (f_next : EuclideanSpace ℝ (Fin d) → ℝ) (gN : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (u_prev u : I → ℝ) (i : I) :
    implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev u i =
      (∑ j : I, nonlinearMassMatrix Ω m φ u i j * (u j - u_prev j)) +
        dt * (∑ j : I, nonlinearStiffnessMatrix Ω c a φ u i j * u j) -
        dt * nonlinearLoadVec Ω σ f_next gN φ u i := by
  simp only [implicitEulerResidual_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec, dotProduct, smul_eq_mul]

/-- Characterization of roots of `implicitEulerResidual`. -/
theorem implicitEulerResidual_eq_zero_iff {I : Type*} [Fintype I] {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (m c a : ℝ → ℝ) (f_next : EuclideanSpace ℝ (Fin d) → ℝ) (gN : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (u_prev u : I → ℝ) :
    implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev u = 0 ↔
      nonlinearMassMatrix Ω m φ u *ᵥ (u - u_prev) +
        dt • (nonlinearStiffnessMatrix Ω c a φ u *ᵥ u) =
        dt • nonlinearLoadVec Ω σ f_next gN φ u := by
  rw [implicitEulerResidual_def]; exact sub_eq_zero

/-- **Classical Newton–Raphson iteration step**
`u - (AdjointSensitivity.coordJacobian F u)⁻¹ *ᵥ F u`. -/
noncomputable def newtonStep {I : Type*} [Fintype I] [DecidableEq I]
    (F : (I → ℝ) → (I → ℝ)) (u : I → ℝ) : I → ℝ :=
  u - (AdjointSensitivity.coordJacobian F u)⁻¹ *ᵥ F u
theorem newtonStep_def {I : Type*} [Fintype I] [DecidableEq I] (F : (I → ℝ) → (I → ℝ))
    (u : I → ℝ) : newtonStep F u = u - (AdjointSensitivity.coordJacobian F u)⁻¹ *ᵥ F u := by rfl
@[simp, grind =] theorem newtonStep_apply {I : Type*} [Fintype I] [DecidableEq I]
    (F : (I → ℝ) → (I → ℝ)) (u : I → ℝ) (i : I) :
    newtonStep F u i = u i - ((AdjointSensitivity.coordJacobian F u)⁻¹ *ᵥ F u) i := by rfl

/-- Whenever `(AdjointSensitivity.coordJacobian F u).det ≠ 0`, `newtonStep F u - u` solves
`AdjointSensitivity.coordJacobian F u *ᵥ (newtonStep F u - u) = - F u`. -/
theorem coordJacobian_mulVec_newtonStep_sub {I : Type*} [Fintype I] [DecidableEq I]
    {F : (I → ℝ) → (I → ℝ)} {u : I → ℝ}
    (hdet : (AdjointSensitivity.coordJacobian F u).det ≠ 0) :
    AdjointSensitivity.coordJacobian F u *ᵥ (newtonStep F u - u) = - F u := by
  rw [show newtonStep F u - u = -((AdjointSensitivity.coordJacobian F u)⁻¹ *ᵥ F u) by
      rw [newtonStep_def]; exact sub_sub_cancel_left _ _,
    Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet),
    Matrix.one_mulVec]

/-- Whenever `(AdjointSensitivity.coordJacobian F u).det ≠ 0`, `newtonStep F u = u ↔ F u = 0`. -/
theorem newtonStep_eq_self_iff {I : Type*} [Fintype I] [DecidableEq I]
    {F : (I → ℝ) → (I → ℝ)} {u : I → ℝ}
    (hdet : (AdjointSensitivity.coordJacobian F u).det ≠ 0) : newtonStep F u = u ↔ F u = 0 := by
  refine ⟨fun hfix ↦ ?_, fun hroot ↦ by rw [newtonStep_def, hroot, Matrix.mulVec_zero, sub_zero]⟩
  have hlin := coordJacobian_mulVec_newtonStep_sub hdet
  rw [hfix, sub_self, Matrix.mulVec_zero] at hlin; exact neg_eq_zero.mp hlin.symm

end ImplicitEulerAndNewton

/-! ### 3. Third-Order Tangent Tensors and Differentiation Under the Integral Sign -/

section TangentTensors

variable {I : Type*} [Fintype I] {d : ℕ}

section
variable (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- **Global third-order mass tangent tensor** `𝓜_{ijk}(u) = ∫_Ω m'(u_h) φ_i φ_j φ_k dx`. -/
noncomputable def globalMassTensor (m' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : I → I → I → ℝ :=
  fun i j k ↦ ∫ x in Ω, m' (galerkinFun φ u x) * φ i x * φ j x * φ k x
theorem globalMassTensor_def (m' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) :
    globalMassTensor Ω m' φ u =
      fun i j k ↦ ∫ x in Ω, m' (galerkinFun φ u x) * φ i x * φ j x * φ k x := by rfl
@[simp, grind =] theorem globalMassTensor_apply (m' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) (i j k : I) :
    globalMassTensor Ω m' φ u i j k =
      ∫ x in Ω, m' (galerkinFun φ u x) * φ i x * φ j x * φ k x := by rfl

/-- **Global third-order conductivity tangent tensor**
`𝓒_{ijk}(u) = ∫_Ω c'(u_h) (∇φ_i · ∇φ_j) φ_k dx`. -/
noncomputable def globalConductivityTensor (c' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : I → I → I → ℝ :=
  fun i j k ↦ ∫ x in Ω, c' (galerkinFun φ u x) *
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x
theorem globalConductivityTensor_def (c' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : globalConductivityTensor Ω c' φ u = fun i j k ↦ ∫ x in Ω,
    c' (galerkinFun φ u x) * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (φ i) x) (gradient (φ j) x) * φ k x := by rfl
@[simp, grind =] theorem globalConductivityTensor_apply (c' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) (i j k : I) :
    globalConductivityTensor Ω c' φ u i j k = ∫ x in Ω, c' (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) *
        φ k x := by rfl

/-- **Global third-order reaction tangent tensor**
`𝓐_{ijk}(u) = globalMassTensor Ω a' φ u i j k`. -/
noncomputable def globalReactionTensor (a' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : I → I → I → ℝ := globalMassTensor Ω a' φ u
theorem globalReactionTensor_def (a' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) :
    globalReactionTensor Ω a' φ u = globalMassTensor Ω a' φ u := by rfl
@[simp, grind =] theorem globalReactionTensor_apply (a' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) (i j k : I) :
    globalReactionTensor Ω a' φ u i j k =
      ∫ x in Ω, a' (galerkinFun φ u x) * φ i x * φ j x * φ k x := by
  rw [globalReactionTensor_def, globalMassTensor_apply]

/-- Structural identity `globalReactionTensor Ω a' φ u = globalMassTensor Ω a' φ u`. -/
theorem globalReactionTensor_eq_globalMassTensor (a' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) :
    globalReactionTensor Ω a' φ u = globalMassTensor Ω a' φ u := by rfl

/-- **Global third-order stiffness tangent tensor**
`𝓚_{ijk}(u) = ∫_Ω (c'(u_h) (∇φ_i · ∇φ_j) φ_k + a'(u_h) φ_i φ_j φ_k) dx`. -/
noncomputable def globalStiffnessTensor (c' a' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : I → I → I → ℝ :=
  fun i j k ↦ ∫ x in Ω, (c' (galerkinFun φ u x) *
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x +
    a' (galerkinFun φ u x) * φ i x * φ j x * φ k x)
theorem globalStiffnessTensor_def (c' a' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) : globalStiffnessTensor Ω c' a' φ u = fun i j k ↦ ∫ x in Ω,
    (c' (galerkinFun φ u x) * @inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (φ i) x) (gradient (φ j) x) * φ k x +
      a' (galerkinFun φ u x) * φ i x * φ j x * φ k x) := by rfl
@[simp, grind =] theorem globalStiffnessTensor_apply (c' a' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) (i j k : I) :
    globalStiffnessTensor Ω c' a' φ u i j k = ∫ x in Ω, (c' (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x +
      a' (galerkinFun φ u x) * φ i x * φ j x * φ k x) := by rfl
end

/-- Additive decomposition `𝓚(u) = 𝓒(u) + 𝓐(u)` under integrability. -/
theorem globalStiffnessTensor_eq_add {Ω : Set (EuclideanSpace ℝ (Fin d))} {c' a' : ℝ → ℝ}
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} {u : I → ℝ}
    (hc_int : ∀ i j k : I, IntegrableOn (fun x ↦ c' (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x) Ω)
    (ha_int : ∀ i j k : I,
      IntegrableOn (fun x ↦ a' (galerkinFun φ u x) * φ i x * φ j x * φ k x) Ω) :
    globalStiffnessTensor Ω c' a' φ u =
      globalConductivityTensor Ω c' φ u + globalReactionTensor Ω a' φ u := by
  ext i j k; rw [globalStiffnessTensor_apply]; exact integral_add (hc_int i j k) (ha_int i j k)

/-- **Global Neumann boundary tangent matrix** `B_{ik}(u) = ∫ g_N'(u_h(x)) φ_i φ_k dσ`. -/
noncomputable def globalNeumannTangentMatrix (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (gN' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i k ↦ ∫ x, gN' (galerkinFun φ u x) * φ i x * φ k x ∂σ
theorem globalNeumannTangentMatrix_def (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (gN' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) :
    globalNeumannTangentMatrix σ gN' φ u =
      Matrix.of fun i k ↦ ∫ x, gN' (galerkinFun φ u x) * φ i x * φ k x ∂σ := by rfl
@[simp, grind =] theorem globalNeumannTangentMatrix_apply
    (σ : Measure (EuclideanSpace ℝ (Fin d))) (gN' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) (i k : I) :
    globalNeumannTangentMatrix σ gN' φ u i k =
      ∫ x, gN' (galerkinFun φ u x) * φ i x * φ k x ∂σ := by rfl

private lemma ae_galerkinFun_mem_Icc_univ {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (φ : I → X → ℝ) {M_φ : ℝ} (hφ_bdd : ∀ l : I, ∀ᵐ x ∂μ, |φ l x| ≤ M_φ) (u : I → ℝ) :
    ∃ a b : ℝ, Set.Icc a b ⊆ Set.univ ∧ ∀ᵐ x ∂μ, galerkinFun φ u x ∈ Set.Icc a b := by
  refine ⟨-(∑ l : I, |u l| * max M_φ 0), ∑ l : I, |u l| * max M_φ 0, Set.subset_univ _,
    (ae_all_iff.mpr fun l ↦ (hφ_bdd l).mono fun _ hx ↦ hx.trans (le_max_left M_φ 0)).mono
      fun x hx ↦ ?_⟩
  rw [Set.mem_Icc, ← abs_le, galerkinFun_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_congr rfl fun _ _ ↦
    abs_mul _ _).trans_le <| Finset.sum_le_sum fun l _ ↦
      mul_le_mul_of_nonneg_left (hx l) (abs_nonneg _)

private lemma ae_galerkinFun_mem_Icc_restrict {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_bdd : ∃ M_φ : ℝ, ∀ l : I, ∀ x ∈ Ω, |φ l x| ≤ M_φ) (u : I → ℝ) :
    ∃ a b : ℝ, Set.Icc a b ⊆ Set.univ ∧
      ∀ᵐ x ∂volume.restrict Ω, galerkinFun φ u x ∈ Set.Icc a b :=
  have ⟨_, hM_φ⟩ := hφ_bdd
  ae_galerkinFun_mem_Icc_univ φ (fun l ↦ ae_restrict_of_forall_mem hΩ fun x hx ↦ hM_φ l x hx) u

private lemma hasFDerivAt_integral_comp_galerkinFun {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (hμ : μ Set.univ ≠ ⊤) {U : Set ℝ} (hU : IsOpen U) {q : ℝ → ℝ}
    (hq : ContDiffOn ℝ 1 q U) {φ : I → X → ℝ} (hφ_meas : ∀ l : I, AEStronglyMeasurable (φ l) μ)
    {M_φ : ℝ} (hφ_bdd : ∀ l : I, ∀ᵐ x ∂μ, |φ l x| ≤ M_φ)
    {W : X → ℝ} (hW_meas : AEStronglyMeasurable W μ) {M_W : ℝ} (hW_bdd : ∀ᵐ x ∂μ, |W x| ≤ M_W)
    {a b : ℝ} (hab_sub : Set.Icc a b ⊆ U) (u : I → ℝ)
    (hgal_mem : ∀ᵐ x ∂μ, galerkinFun φ u x ∈ Set.Icc a b) :
    (∀ k : I, Integrable (fun x ↦ deriv q (galerkinFun φ u x) * φ k x * W x) μ) ∧
      HasFDerivAt (fun w ↦ ∫ x, q (galerkinFun φ w x) * W x ∂μ) (∑ k : I,
        (∫ x, deriv q (galerkinFun φ u x) * φ k x * W x ∂μ) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u := by
  by_cases hab : a ≤ b
  · classical
    have hfin : IsFiniteMeasure μ := ⟨hμ.lt_top⟩
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU a (hab_sub ⟨le_rfl, hab⟩)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hU b (hab_sub ⟨hab, le_rfl⟩)
    let η : ℝ := min r₁ r₂ / 2; have hη : 0 < η := by positivity
    let K : Set ℝ := Set.Icc (a - η) (b + η)
    have hKU : K ⊆ U := fun z hz ↦ by
      dsimp only [K, η] at hz
      rcases lt_or_ge z a with hza | haz
      · exact hball₁ <| Metric.mem_ball.mpr <| abs_sub_lt_iff.mpr
          ⟨by linarith [hr₁], by linarith [hz.1, min_le_left r₁ r₂, hr₁]⟩
      · rcases lt_or_ge b z with hbz | hzb
        · exact hball₂ <| Metric.mem_ball.mpr <| abs_sub_lt_iff.mpr
            ⟨by linarith [hz.2, min_le_right r₁ r₂, hr₂], by linarith [hr₂]⟩
        · exact hab_sub ⟨haz, hzb⟩
    let Mφ : ℝ := max M_φ 0; let MW : ℝ := max M_W 0
    have hae : ∀ᵐ x ∂μ, (∀ l : I, |φ l x| ≤ Mφ) ∧ |W x| ≤ MW ∧ galerkinFun φ u x ∈ Set.Icc a b :=
      (ae_all_iff.mpr fun l ↦ (hφ_bdd l).mono fun _ hx ↦ hx.trans (le_max_left M_φ 0)).and
        ((hW_bdd.mono fun _ hx ↦ hx.trans (le_max_left M_W 0)).and hgal_mem)
    let pr (k : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
    let L : X → (I → ℝ) →L[ℝ] ℝ := fun x ↦ ∑ l : I, φ l x • pr l
    have hL_apply (x w) : L x w = galerkinFun φ w x := by
      simp [L, pr, sum_apply, galerkinFun_apply, mul_comm]
    have hL_norm (x) (hx : ∀ l : I, |φ l x| ≤ Mφ) : ‖L x‖ ≤ (Fintype.card I : ℝ) * Mφ :=
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
        rw [Real.norm_eq_abs, hL_apply, galerkinFun_apply]
        calc |∑ l : I, v l * φ l x| ≤ ∑ l : I, |v l * φ l x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ : I, ‖v‖ * Mφ := Finset.sum_le_sum fun l _ ↦ by
            rw [abs_mul]; exact mul_le_mul ((norm_le_pi_norm v l).trans_eq' (Real.norm_eq_abs _))
              (hx l) (abs_nonneg _) (norm_nonneg _)
          _ = (Fintype.card I : ℝ) * Mφ * ‖v‖ := by simp [Finset.sum_const, mul_comm, mul_assoc]
    let S : ℝ := (Fintype.card I : ℝ) * Mφ + 1; have hS : 0 < S := by positivity
    let δ : ℝ := η / S; have hδ : 0 < δ := div_pos hη hS
    have hgal_K : ∀ x : X, (∀ l : I, |φ l x| ≤ Mφ) → galerkinFun φ u x ∈ Set.Icc a b →
        ∀ w ∈ Metric.ball u δ, galerkinFun φ w x ∈ K := fun x hx hux w hw ↦ by
      have hdiff_le : |galerkinFun φ w x - galerkinFun φ u x| ≤ η := by
        rw [← hL_apply, ← hL_apply, ← map_sub, ← Real.norm_eq_abs]
        refine ((L x).le_opNorm _).trans <| (mul_le_mul (hL_norm x hx)
          (dist_eq_norm w u ▸ (Metric.mem_ball.mp hw).le) (norm_nonneg _) (by positivity)).trans ?_
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
          (mul_div_cancel₀ η hS.ne')
      exact ⟨by linarith [(abs_le.mp hdiff_le).1, hux.1],
        by linarith [(abs_le.mp hdiff_le).2, hux.2]⟩
    have hdq_cont := hq.continuousOn_deriv_of_isOpen hU le_rfl
    obtain ⟨Mq, hMq⟩ := isCompact_Icc.bddAbove_image
      ((continuous_abs.comp_continuousOn (hq.continuousOn.mono hKU)) : ContinuousOn _ K)
    obtain ⟨Mq', hMq'⟩ := isCompact_Icc.bddAbove_image
      ((continuous_abs.comp_continuousOn (hdq_cont.mono hKU)) : ContinuousOn _ K)
    let Cq : ℝ := max Mq 0; let Cq' : ℝ := max Mq' 0
    have hgal_meas (w : I → ℝ) : AEStronglyMeasurable (galerkinFun φ w) μ := by
      rw [galerkinFun_def]
      exact Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ (hφ_meas l).const_mul (w l)
    let F : (I → ℝ) → X → ℝ := fun w x ↦ q (galerkinFun φ w x) * W x
    let F' : (I → ℝ) → X → ((I → ℝ) →L[ℝ] ℝ) := fun w x ↦ (deriv q (galerkinFun φ w x) * W x) • L x
    have mkMeas {g : ℝ → ℝ} (hg : ContinuousOn g U) : Measurable (U.piecewise g 0) :=
      hg.measurable_piecewise (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) _)
        hU.measurableSet
    have hF_meas (w) (hw : w ∈ Metric.ball u δ) : AEStronglyMeasurable (F w) μ :=
      (((mkMeas hq.continuousOn).comp_aemeasurable (hgal_meas w).aemeasurable
        ).aestronglyMeasurable.congr (hae.mono fun x ⟨hxφ, _, hux⟩ ↦
          Set.piecewise_eq_of_mem _ _ _ (hKU (hgal_K x hxφ hux w hw)))).mul hW_meas
    have hF_int : Integrable (F u) μ := (integrable_const (Cq * MW)).mono'
      (hF_meas u (Metric.mem_ball_self hδ)) (hae.mono fun x ⟨hxφ, hxW, hux⟩ ↦ by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul ((hMq ⟨_, hgal_K x hxφ hux u
          (Metric.mem_ball_self hδ), rfl⟩).trans (le_max_left _ 0)) hxW (abs_nonneg _)
          (le_max_right _ _))
    have hF'_meas : AEStronglyMeasurable (F' u) μ :=
      ((((mkMeas hdq_cont).comp_aemeasurable (hgal_meas u).aemeasurable
        ).aestronglyMeasurable.congr (hae.mono fun x ⟨hxφ, _, hux⟩ ↦ Set.piecewise_eq_of_mem _ _ _
          (hKU (hgal_K x hxφ hux u (Metric.mem_ball_self hδ))))).mul hW_meas).smul
        (Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦ (hφ_meas l).smul_const (pr l))
    let B' : ℝ := Cq' * MW * ((Fintype.card I : ℝ) * Mφ)
    have h_bound : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball u δ, ‖F' w x‖ ≤ B' :=
      hae.mono fun x ⟨hxφ, hxW, hux⟩ w hw ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul ((hMq' ⟨_, hgal_K x hxφ hux w hw, rfl⟩).trans
          (le_max_left _ 0)) hxW (abs_nonneg _) (le_max_right _ _)) (hL_norm x hxφ)
          (norm_nonneg _) (mul_nonneg (le_max_right _ _) (le_max_right _ _))
    have hF'_int : Integrable (F' u) μ := (integrable_const B').mono' hF'_meas
      (h_bound.mono fun _ hx ↦ hx u (Metric.mem_ball_self hδ))
    have h_diff : ∀ᵐ x ∂μ, ∀ w ∈ Metric.ball u δ, HasFDerivAt (F · x) (F' w x) w :=
      hae.mono fun x ⟨hxφ, _, hux⟩ w hw ↦ by
        have hqd : HasDerivAt q (deriv q (galerkinFun φ w x)) (galerkinFun φ w x) :=
          ((hq.contDiffAt (hU.mem_nhds (hKU (hgal_K x hxφ hux w hw)))).differentiableAt
            one_ne_zero).hasDerivAt
        have hL' : HasFDerivAt (fun w' ↦ galerkinFun φ w' x) (L x) w := by
          rw [show (fun w' ↦ galerkinFun φ w' x) = L x from funext fun w' ↦ (hL_apply x w').symm]
          exact (L x).hasFDerivAt
        have hcomp : HasFDerivAt (fun w' ↦ q (galerkinFun φ w' x))
            (deriv q (galerkinFun φ w x) • L x) w := by convert hqd.comp_hasFDerivAt w hL'; rfl
        simpa only [F, F', smul_smul, mul_comm (W x)] using hcomp.mul_const (W x)
    have hint_fderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.ball_mem_nhds u hδ) (Filter.eventually_of_mem (Metric.ball_mem_nhds u hδ) hF_meas)
      hF_int hF'_meas h_bound (integrable_const B') h_diff
    have hF'_single (k : I) (x : X) :
        F' u x (Pi.single k 1) = deriv q (galerkinFun φ u x) * φ k x * W x := by
      simp [F', L, pr, sum_apply, Pi.single_apply]; ring
    refine ⟨fun k ↦ by simpa only [hF'_single] using
        hF'_int.apply_continuousLinearMap (Pi.single k 1), ?_⟩
    convert hint_fderiv using 1; ext v
    have hv : v = ∑ k : I, v k • (Pi.single k 1 : I → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]; rw [map_sum]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul,
      ContinuousLinearMap.integral_apply hF'_int, hF'_single]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [mul_comm _ (v c), integral_const_mul]
  · have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp <| by
      simpa [Set.Icc_eq_empty hab, ae_iff] using hgal_mem
    subst hμ0; refine ⟨fun _ ↦ integrable_zero_measure, ?_⟩
    simpa only [integral_zero_measure, zero_smul, Finset.sum_const_zero] using
      hasFDerivAt_const (0 : ℝ) u

private lemma hasDerivAt_of_hasFDerivAt_pi [DecidableEq I] {f : (I → ℝ) → ℝ} {c : I → ℝ}
    {u : I → ℝ} (k : I) (hf : HasFDerivAt f (∑ r : I, c r •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) r) u) :
    HasDerivAt (fun s ↦ f (Function.update u k s)) (c k) (u k) := by
  have hupd : HasDerivAt (fun s : ℝ ↦ Function.update u k s) (Pi.single k 1) (u k) := by
    rw [show (fun s : ℝ ↦ Function.update u k s) = fun s ↦ u + (s - u k) • (Pi.single k 1 :
      I → ℝ) from funext fun s ↦ funext fun j ↦ by by_cases h : j = k <;> simp [h]]
    simpa using (((hasDerivAt_id (u k)).sub_const (u k)).smul_const
      (Pi.single k 1 : I → ℝ)).const_add u
  have h1 := ((Function.update_eq_self k u).symm ▸ hf).comp_hasDerivAt (u k) hupd
  rw [show (∑ r : I, c r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) r)
    (Pi.single k 1) = c k by simp [Pi.single_apply]] at h1
  exact h1

private lemma hasFDerivAt_sum_matrix_mulVec_sub
    {A : (I → ℝ) → Matrix I I ℝ} {T : I → I → I → ℝ} {u v : I → ℝ} {i : I}
    (hA : ∀ j : I, HasFDerivAt (fun w ↦ A w i j) (∑ k : I,
      T i j k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u) :
    HasFDerivAt (fun w ↦ ∑ j : I, A w i j * (w j - v j))
      (∑ k : I, ((∑ j : I, T i j k * (u j - v j)) + A u i k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u := by
  let pr (k : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  have hterm (j : I) : HasFDerivAt (fun w ↦ A w i j * (w j - v j))
      (A u i j • pr j + (u j - v j) • ∑ k : I, T i j k • pr k) u := by
    convert (hA j).fun_mul ((pr j).hasFDerivAt.sub_const (v j)) using 1 <;> simp [pr]
  rw [show (∑ k : I, ((∑ j : I, T i j k * (u j - v j)) + A u i k) • pr k) =
    ∑ j : I, (A u i j • pr j + (u j - v j) • ∑ k : I, T i j k • pr k) by
    ext w; simp only [pr, FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib,
      Finset.mul_sum, add_mul, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j k ↦ (u j - v j) * (T i j k * w k)), add_comm]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j

private lemma integrable_and_hasFDerivAt_mass_of_contDiffOn
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : ∀ l : I, AEStronglyMeasurable (φ l) (volume.restrict Ω))
    (hφ_bdd : ∃ M_φ : ℝ, ∀ l : I, ∀ x ∈ Ω, |φ l x| ≤ M_φ) {Um : Set ℝ} (hUm : IsOpen Um)
    {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m Um) {am bm : ℝ} (hm_sub : Set.Icc am bm ⊆ Um) (u : I → ℝ)
    (hm_mem : ∀ᵐ x ∂volume.restrict Ω, galerkinFun φ u x ∈ Set.Icc am bm) (i j : I) :
    (∀ k : I, IntegrableOn (fun x ↦ deriv m (galerkinFun φ u x) * φ i x * φ j x * φ k x) Ω) ∧
      HasFDerivAt (fun w ↦ nonlinearMassMatrix Ω m φ w i j) (∑ k : I,
        globalMassTensor Ω (deriv m) φ u i j k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u := by
  have ⟨M_φ, hM_φ⟩ := hφ_bdd
  have hW_ae : ∀ᵐ x ∂volume.restrict Ω, |φ j x * φ i x| ≤ max M_φ 0 * max M_φ 0 :=
    ae_restrict_of_forall_mem hΩ fun x hx ↦ (abs_mul _ _).trans_le <| mul_le_mul
      ((hM_φ j x hx).trans (le_max_left M_φ 0)) ((hM_φ i x hx).trans (le_max_left M_φ 0))
      (abs_nonneg _) (le_max_right M_φ 0)
  obtain ⟨hint, hd⟩ := hasFDerivAt_integral_comp_galerkinFun (by simpa using hvol) hUm hm hφ_meas
    (fun l ↦ ae_restrict_of_forall_mem hΩ fun x hx ↦ hM_φ l x hx)
    (W := fun x ↦ φ j x * φ i x) ((hφ_meas j).mul (hφ_meas i)) hW_ae hm_sub u hm_mem
  have hpt (k : I) : (fun x ↦ deriv m (galerkinFun φ u x) * φ k x * (φ j x * φ i x)) =
      fun x ↦ deriv m (galerkinFun φ u x) * φ i x * φ j x * φ k x := by ext x; ring
  refine ⟨fun k ↦ (hpt k) ▸ hint k, ?_⟩
  rw [show (fun w ↦ nonlinearMassMatrix Ω m φ w i j) =
    fun w ↦ ∫ x in Ω, m (galerkinFun φ w x) * (φ j x * φ i x) from
    funext fun w ↦ by rw [nonlinearMassMatrix_apply]; congr 1; ext x; ring]
  simpa only [globalMassTensor_apply, hpt] using hd

section MassParametric

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
  (hφ_meas : ∀ l : I, AEStronglyMeasurable (φ l) (volume.restrict Ω))
  (hφ_bdd : ∃ M_φ : ℝ, ∀ l : I, ∀ x ∈ Ω, |φ l x| ≤ M_φ)
include hΩ hvol hφ_meas hφ_bdd

/-- **Fréchet differentiation under the integral sign for `nonlinearMassMatrix`** on `Um`. -/
theorem hasFDerivAt_nonlinearMassMatrix_of_contDiffOn {Um : Set ℝ} (hUm : IsOpen Um)
    {m : ℝ → ℝ} (hm : ContDiffOn ℝ 1 m Um) {am bm : ℝ} (hm_sub : Set.Icc am bm ⊆ Um) (u : I → ℝ)
    (hm_mem : ∀ᵐ x ∂volume.restrict Ω, galerkinFun φ u x ∈ Set.Icc am bm) (i j : I) :
    HasFDerivAt (fun w ↦ nonlinearMassMatrix Ω m φ w i j) (∑ k : I,
      globalMassTensor Ω (deriv m) φ u i j k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u :=
  (integrable_and_hasFDerivAt_mass_of_contDiffOn hΩ hvol hφ_meas hφ_bdd hUm hm hm_sub u hm_mem
    i j).2

/-- **Fréchet differentiation under the integral sign for `nonlinearMassMatrix`**. -/
theorem hasFDerivAt_nonlinearMassMatrix {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) (u : I → ℝ) (i j : I) :
    HasFDerivAt (fun w ↦ nonlinearMassMatrix Ω m φ w i j) (∑ k : I,
      globalMassTensor Ω (deriv m) φ u i j k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u :=
  have ⟨_, _, hab_sub, hgal⟩ := ae_galerkinFun_mem_Icc_restrict hΩ hφ_bdd u
  hasFDerivAt_nonlinearMassMatrix_of_contDiffOn hΩ hvol hφ_meas hφ_bdd isOpen_univ
    hm.contDiffOn hab_sub u hgal i j

/-- **Coordinate differentiation under the integral sign for `nonlinearMassMatrix`**. -/
theorem hasDerivAt_nonlinearMassMatrix [DecidableEq I] {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m)
    (u : I → ℝ) (i j k : I) :
    HasDerivAt (fun s ↦ nonlinearMassMatrix Ω m φ (Function.update u k s) i j)
      (globalMassTensor Ω (deriv m) φ u i j k) (u k) :=
  hasDerivAt_of_hasFDerivAt_pi k (hasFDerivAt_nonlinearMassMatrix hΩ hvol hφ_meas hφ_bdd hm u i j)

/-- **Product-rule identity for `∑_j M_{ij}(u)(u_j - u_prev_j)`**. -/
theorem hasDerivAt_nonlinearMassMatrix_mulVec_sub [DecidableEq I] {m : ℝ → ℝ}
    (hm : ContDiff ℝ 1 m) (u_prev u : I → ℝ) (i k : I) :
    HasDerivAt (fun s ↦ ∑ j : I, nonlinearMassMatrix Ω m φ (Function.update u k s) i j *
        (Function.update u k s j - u_prev j))
      ((∑ j : I, globalMassTensor Ω (deriv m) φ u i j k * (u j - u_prev j)) +
        nonlinearMassMatrix Ω m φ u i k) (u k) :=
  hasDerivAt_of_hasFDerivAt_pi k <| hasFDerivAt_sum_matrix_mulVec_sub (v := u_prev) fun j ↦
    hasFDerivAt_nonlinearMassMatrix hΩ hvol hφ_meas hφ_bdd hm u i j

end MassParametric

/-- **Fréchet differentiation under the integral sign for `nonlinearLoadVec`**. -/
theorem hasFDerivAt_nonlinearLoadVec (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (f_next : EuclideanSpace ℝ (Fin d) → ℝ) {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b) (u : I → ℝ) (i : I) :
    HasFDerivAt (fun w ↦ nonlinearLoadVec Ω σ f_next gN φ w i)
      (∑ k : I, globalNeumannTangentMatrix σ (deriv gN) φ u i k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u := by
  have ⟨_, hM_b⟩ := hφ_σ_bdd
  obtain ⟨_, _, hab_sub, hgal⟩ := ae_galerkinFun_mem_Icc_univ φ hM_b u
  obtain ⟨_, hd⟩ := hasFDerivAt_integral_comp_galerkinFun hσ isOpen_univ hgN.contDiffOn
    hφ_σ_meas hM_b (hφ_σ_meas i) (hM_b i) hab_sub u hgal
  have hpt (k : I) : (fun x ↦ deriv gN (galerkinFun φ u x) * φ k x * φ i x) =
      fun x ↦ deriv gN (galerkinFun φ u x) * φ i x * φ k x := by ext x; ring
  rw [show (fun w ↦ nonlinearLoadVec Ω σ f_next gN φ w i) =
    fun w ↦ (∫ x in Ω, f_next x * φ i x) + ∫ x, gN (galerkinFun φ w x) * φ i x ∂σ from
    funext fun w ↦ nonlinearLoadVec_apply _ _ _ _ _ _ _]
  simpa only [globalNeumannTangentMatrix_apply, hpt] using hd.const_add (∫ x in Ω, f_next x * φ i x)

/-- **Coordinate differentiation under the integral sign for `nonlinearLoadVec`**. -/
theorem hasDerivAt_nonlinearLoadVec [DecidableEq I] (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (f_next : EuclideanSpace ℝ (Fin d) → ℝ) {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ} (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b) (u : I → ℝ) (i k : I) :
    HasDerivAt (fun s ↦ nonlinearLoadVec Ω σ f_next gN φ (Function.update u k s) i)
      (globalNeumannTangentMatrix σ (deriv gN) φ u i k) (u k) :=
  hasDerivAt_of_hasFDerivAt_pi k
    (hasFDerivAt_nonlinearLoadVec Ω hσ f_next hgN hφ_σ_meas hφ_σ_bdd u i)

private lemma integrable_and_hasFDerivAt_cond_of_contDiffOn
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : ∀ l : I, AEStronglyMeasurable (φ l) (volume.restrict Ω))
    (hφ_bdd : ∃ M_φ : ℝ, ∀ l : I, ∀ x ∈ Ω, |φ l x| ≤ M_φ)
    (hgrad_meas : ∀ l : I, AEStronglyMeasurable (gradient (φ l)) (volume.restrict Ω))
    (hgrad_bdd : ∃ M_g : ℝ, ∀ l : I, ∀ x ∈ Ω, ‖gradient (φ l) x‖ ≤ M_g)
    {Uc : Set ℝ} (hUc : IsOpen Uc) {c : ℝ → ℝ} (hc : ContDiffOn ℝ 1 c Uc)
    {ac bc : ℝ} (hc_sub : Set.Icc ac bc ⊆ Uc) (u : I → ℝ)
    (hc_mem : ∀ᵐ x ∂volume.restrict Ω, galerkinFun φ u x ∈ Set.Icc ac bc) (i j : I) :
    (∀ k : I, IntegrableOn (fun x ↦ deriv c (galerkinFun φ u x) *
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x) Ω) ∧
      HasFDerivAt (fun w ↦ nonlinearConductivityMatrix Ω c φ w i j) (∑ k : I,
        globalConductivityTensor Ω (deriv c) φ u i j k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u := by
  have ⟨_, hM_φ⟩ := hφ_bdd; have ⟨M_g, hM_g⟩ := hgrad_bdd
  have hW_ae : ∀ᵐ x ∂volume.restrict Ω, |@inner ℝ (EuclideanSpace ℝ (Fin d)) _
      (gradient (φ j) x) (gradient (φ i) x)| ≤ max M_g 0 * max M_g 0 :=
    ae_restrict_of_forall_mem hΩ fun x hx ↦ (abs_real_inner_le_norm _ _).trans <| mul_le_mul
      ((hM_g j x hx).trans (le_max_left M_g 0)) ((hM_g i x hx).trans (le_max_left M_g 0))
      (norm_nonneg _) (le_max_right M_g 0)
  obtain ⟨hint, hd⟩ := hasFDerivAt_integral_comp_galerkinFun (by simpa using hvol) hUc hc hφ_meas
    (fun l ↦ ae_restrict_of_forall_mem hΩ fun x hx ↦ hM_φ l x hx)
    (continuous_inner.comp_aestronglyMeasurable ((hgrad_meas j).prodMk (hgrad_meas i))) hW_ae
    hc_sub u hc_mem
  have hpt (k : I) : (fun x ↦ deriv c (galerkinFun φ u x) * φ k x *
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x) (gradient (φ i) x)) =
      fun x ↦ deriv c (galerkinFun φ u x) *
        @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ i) x) (gradient (φ j) x) * φ k x := by
    ext x; simp only [real_inner_comm (gradient (φ j) x) (gradient (φ i) x)]; ring
  refine ⟨fun k ↦ (hpt k) ▸ hint k, ?_⟩
  rw [show (fun w ↦ nonlinearConductivityMatrix Ω c φ w i j) = fun w ↦ ∫ x in Ω,
    c (galerkinFun φ w x) * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (gradient (φ j) x)
      (gradient (φ i) x) from funext fun w ↦ nonlinearConductivityMatrix_apply _ _ _ _ _ _]
  simpa only [globalConductivityTensor_apply, hpt] using hd

section ConductivityParametric

variable {Ω : Set (EuclideanSpace ℝ (Fin d))}
  (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤) {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
  (hφ_meas : ∀ l : I, AEStronglyMeasurable (φ l) (volume.restrict Ω))
  (hφ_bdd : ∃ M_φ : ℝ, ∀ l : I, ∀ x ∈ Ω, |φ l x| ≤ M_φ)
  (hgrad_meas : ∀ l : I, AEStronglyMeasurable (gradient (φ l)) (volume.restrict Ω))
  (hgrad_bdd : ∃ M_g : ℝ, ∀ l : I, ∀ x ∈ Ω, ‖gradient (φ l) x‖ ≤ M_g)
include hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd

/-- **Fréchet differentiation under the integral sign for `nonlinearConductivityMatrix`**
on `Uc`. -/
theorem hasFDerivAt_nonlinearConductivityMatrix_of_contDiffOn {Uc : Set ℝ} (hUc : IsOpen Uc)
    {c : ℝ → ℝ} (hc : ContDiffOn ℝ 1 c Uc) {ac bc : ℝ} (hc_sub : Set.Icc ac bc ⊆ Uc) (u : I → ℝ)
    (hc_mem : ∀ᵐ x ∂volume.restrict Ω, galerkinFun φ u x ∈ Set.Icc ac bc) (i j : I) :
    HasFDerivAt (fun w ↦ nonlinearConductivityMatrix Ω c φ w i j) (∑ k : I,
      globalConductivityTensor Ω (deriv c) φ u i j k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u :=
  (integrable_and_hasFDerivAt_cond_of_contDiffOn hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd
    hUc hc hc_sub u hc_mem i j).2

/-- **Fréchet differentiation under the integral sign for `nonlinearConductivityMatrix`**. -/
theorem hasFDerivAt_nonlinearConductivityMatrix {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (u : I → ℝ) (i j : I) : HasFDerivAt (fun w ↦ nonlinearConductivityMatrix Ω c φ w i j)
      (∑ k : I, globalConductivityTensor Ω (deriv c) φ u i j k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u :=
  have ⟨_, _, hab_sub, hgal⟩ := ae_galerkinFun_mem_Icc_restrict hΩ hφ_bdd u
  hasFDerivAt_nonlinearConductivityMatrix_of_contDiffOn hΩ hvol hφ_meas hφ_bdd
    hgrad_meas hgrad_bdd isOpen_univ hc.contDiffOn hab_sub u hgal i j

/-- **Fréchet differentiation under the integral sign for `nonlinearStiffnessMatrix`** on
`Uc × Ua`. -/
theorem hasFDerivAt_nonlinearStiffnessMatrix_of_contDiffOn {Uc : Set ℝ} (hUc : IsOpen Uc)
    {c : ℝ → ℝ} (hc : ContDiffOn ℝ 1 c Uc) {ac bc : ℝ} (hc_sub : Set.Icc ac bc ⊆ Uc)
    {Ua : Set ℝ} (hUa : IsOpen Ua) {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a Ua) {aa ba : ℝ}
    (ha_sub : Set.Icc aa ba ⊆ Ua) (u : I → ℝ)
    (hc_mem : ∀ᵐ x ∂volume.restrict Ω, galerkinFun φ u x ∈ Set.Icc ac bc)
    (ha_mem : ∀ᵐ x ∂volume.restrict Ω, galerkinFun φ u x ∈ Set.Icc aa ba) (i j : I) :
    HasFDerivAt (fun w ↦ nonlinearStiffnessMatrix Ω c a φ w i j) (∑ k : I,
      globalStiffnessTensor Ω (deriv c) (deriv a) φ u i j k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u := by
  let pr (k : I) : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
  obtain ⟨hc_int, hc_d⟩ := integrable_and_hasFDerivAt_cond_of_contDiffOn hΩ hvol hφ_meas hφ_bdd
    hgrad_meas hgrad_bdd hUc hc hc_sub u hc_mem i j
  obtain ⟨ha_int, ha_d⟩ := integrable_and_hasFDerivAt_mass_of_contDiffOn hΩ hvol hφ_meas hφ_bdd
    hUa ha ha_sub u ha_mem i j
  rw [show (fun w ↦ nonlinearStiffnessMatrix Ω c a φ w i j) = fun w ↦
      nonlinearConductivityMatrix Ω c φ w i j + nonlinearMassMatrix Ω a φ w i j from funext fun w ↦
      by rw [nonlinearStiffnessMatrix_eq_add, Matrix.add_apply,
        nonlinearReactionMatrix_eq_nonlinearMassMatrix],
    show (∑ k : I, globalStiffnessTensor Ω (deriv c) (deriv a) φ u i j k • pr k) =
      (∑ k : I, globalConductivityTensor Ω (deriv c) φ u i j k • pr k) +
      (∑ k : I, globalMassTensor Ω (deriv a) φ u i j k • pr k) by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, globalStiffnessTensor_apply, integral_add (hc_int k) (ha_int k),
        ← globalConductivityTensor_apply, ← globalMassTensor_apply]]
  exact hc_d.fun_add ha_d

/-- **Fréchet differentiation under the integral sign for `nonlinearStiffnessMatrix`**. -/
theorem hasFDerivAt_nonlinearStiffnessMatrix {c a : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (ha : ContDiff ℝ 1 a) (u : I → ℝ) (i j : I) :
    HasFDerivAt (fun w ↦ nonlinearStiffnessMatrix Ω c a φ w i j) (∑ k : I,
      globalStiffnessTensor Ω (deriv c) (deriv a) φ u i j k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I ↦ ℝ) k) u :=
  have ⟨_, _, hab_sub, hgal⟩ := ae_galerkinFun_mem_Icc_restrict hΩ hφ_bdd u
  hasFDerivAt_nonlinearStiffnessMatrix_of_contDiffOn hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd
    isOpen_univ hc.contDiffOn hab_sub isOpen_univ ha.contDiffOn hab_sub u hgal hgal i j

/-- **Coordinate differentiation under the integral sign for `nonlinearConductivityMatrix`**. -/
theorem hasDerivAt_nonlinearConductivityMatrix [DecidableEq I] {c : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (u : I → ℝ) (i j k : I) :
    HasDerivAt (fun s ↦ nonlinearConductivityMatrix Ω c φ (Function.update u k s) i j)
      (globalConductivityTensor Ω (deriv c) φ u i j k) (u k) :=
  hasDerivAt_of_hasFDerivAt_pi k
    (hasFDerivAt_nonlinearConductivityMatrix hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd hc u i j)

/-- **Coordinate differentiation under the integral sign for `nonlinearStiffnessMatrix`**. -/
theorem hasDerivAt_nonlinearStiffnessMatrix [DecidableEq I] {c a : ℝ → ℝ} (hc : ContDiff ℝ 1 c)
    (ha : ContDiff ℝ 1 a) (u : I → ℝ) (i j k : I) :
    HasDerivAt (fun s ↦ nonlinearStiffnessMatrix Ω c a φ (Function.update u k s) i j)
      (globalStiffnessTensor Ω (deriv c) (deriv a) φ u i j k) (u k) :=
  hasDerivAt_of_hasFDerivAt_pi k
    (hasFDerivAt_nonlinearStiffnessMatrix hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd hc ha u i j)

/-- **Product-rule identity for `∑_j K_{ij}(u) u_j`**. -/
theorem hasDerivAt_nonlinearStiffnessMatrix_mulVec [DecidableEq I] {c a : ℝ → ℝ}
    (hc : ContDiff ℝ 1 c) (ha : ContDiff ℝ 1 a) (u : I → ℝ) (i k : I) :
    HasDerivAt (fun s ↦ ∑ j : I, nonlinearStiffnessMatrix Ω c a φ (Function.update u k s) i j *
        Function.update u k s j)
      ((∑ j : I, globalStiffnessTensor Ω (deriv c) (deriv a) φ u i j k * u j) +
        nonlinearStiffnessMatrix Ω c a φ u i k) (u k) := by
  have hd := hasFDerivAt_sum_matrix_mulVec_sub (v := 0) fun j ↦
    hasFDerivAt_nonlinearStiffnessMatrix hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd hc ha u i j
  simp only [Pi.zero_apply, sub_zero] at hd; exact hasDerivAt_of_hasFDerivAt_pi k hd

private lemma hasFDerivAt_implicitEulerResidual_of_contDiffOn
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) {Uc : Set ℝ} (hUc : IsOpen Uc) {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 c Uc) {ac bc : ℝ} (hc_sub : Set.Icc ac bc ⊆ Uc)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (f_next : EuclideanSpace ℝ (Fin d) → ℝ)
    {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN) (dt : ℝ) (u_prev u : I → ℝ)
    (hc_mem : ∀ᵐ x ∂volume.restrict Ω, galerkinFun φ u x ∈ Set.Icc ac bc) :
    HasFDerivAt (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin
        (contractMode2 (globalMassTensor Ω (deriv m) φ u) (u - u_prev) +
          nonlinearMassMatrix Ω m φ u +
          dt • (contractMode2 (globalStiffnessTensor Ω (deriv c) (deriv a) φ u) u +
            nonlinearStiffnessMatrix Ω c a φ u) -
          dt • globalNeumannTangentMatrix σ (deriv gN) φ u))) u := by
  obtain ⟨_, _, hab_sub, hgal⟩ := ae_galerkinFun_mem_Icc_restrict hΩ hφ_bdd u
  have hcomp (i : I) := ((hasFDerivAt_sum_matrix_mulVec_sub (v := u_prev) fun j ↦
    hasFDerivAt_nonlinearMassMatrix hΩ hvol hφ_meas hφ_bdd hm u i j).fun_add
    ((hasFDerivAt_sum_matrix_mulVec_sub (v := 0) fun j ↦
      hasFDerivAt_nonlinearStiffnessMatrix_of_contDiffOn hΩ hvol hφ_meas hφ_bdd hgrad_meas
        hgrad_bdd hUc hc hc_sub isOpen_univ ha.contDiffOn hab_sub u hc_mem hgal i j).const_smul
      dt)).fun_sub ((hasFDerivAt_nonlinearLoadVec Ω hσ f_next hgN hφ_σ_meas hφ_σ_bdd u
    i).const_smul dt)
  rw [show implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev = fun w i ↦
      (∑ j : I, nonlinearMassMatrix Ω m φ w i j * (w j - u_prev j)) +
        dt • (∑ j : I, nonlinearStiffnessMatrix Ω c a φ w i j * (w j - 0)) -
        dt • nonlinearLoadVec Ω σ f_next gN φ w i from
      funext fun w ↦ funext fun i ↦ by simp [implicitEulerResidual_apply]]
  convert hasFDerivAt_pi.mpr hcomp using 1; ext v i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, contractMode2_apply,
    Pi.sub_apply, Pi.zero_apply, sub_zero, smul_eq_mul, ContinuousLinearMap.pi_apply, sub_apply,
    add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, Finset.sum_mul, Finset.mul_sum, add_mul, mul_add, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]

/-- **Fréchet derivative of the implicit Euler nonlinear FEM residual**:
`D_u F(u) = (𝓜(u) ∘₂ (u - u_prev) + M(u) + dt • (𝓚(u) ∘₂ u + K(u)) - dt • B(u)) *ᵥ ·`. -/
theorem hasFDerivAt_implicitEulerResidual
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m c a : ℝ → ℝ} (hm : ContDiff ℝ 1 m) (hc : ContDiff ℝ 1 c) (ha : ContDiff ℝ 1 a)
    (f_next : EuclideanSpace ℝ (Fin d) → ℝ) {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN)
    (dt : ℝ) (u_prev u : I → ℝ) :
    HasFDerivAt (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin
        (contractMode2 (globalMassTensor Ω (deriv m) φ u) (u - u_prev) +
          nonlinearMassMatrix Ω m φ u +
          dt • (contractMode2 (globalStiffnessTensor Ω (deriv c) (deriv a) φ u) u +
            nonlinearStiffnessMatrix Ω c a φ u) -
          dt • globalNeumannTangentMatrix σ (deriv gN) φ u))) u :=
  have ⟨_, _, hab_sub, hgal⟩ := ae_galerkinFun_mem_Icc_restrict hΩ hφ_bdd u
  hasFDerivAt_implicitEulerResidual_of_contDiffOn hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd
    hσ hφ_σ_meas hφ_σ_bdd hm isOpen_univ hc.contDiffOn hab_sub ha f_next hgN dt u_prev u hgal

/-- **Exact Newton Jacobian formula for the implicit Euler residual** with `c` `C¹` on `Uc`. -/
theorem coordJacobian_implicitEulerResidual_of_contDiffOn [DecidableEq I]
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 1 m) {Uc : Set ℝ} (hUc : IsOpen Uc) {c : ℝ → ℝ}
    (hc : ContDiffOn ℝ 1 c Uc) {ac bc : ℝ} (hc_sub : Set.Icc ac bc ⊆ Uc)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (f_next : EuclideanSpace ℝ (Fin d) → ℝ)
    {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN) (dt : ℝ) (u_prev u : I → ℝ)
    (hc_mem : ∀ᵐ x ∂volume.restrict Ω, galerkinFun φ u x ∈ Set.Icc ac bc) :
    AdjointSensitivity.coordJacobian
        (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev) u =
      contractMode2 (globalMassTensor Ω (deriv m) φ u) (u - u_prev) +
        nonlinearMassMatrix Ω m φ u +
        dt • (contractMode2 (globalStiffnessTensor Ω (deriv c) (deriv a) φ u) u +
          nonlinearStiffnessMatrix Ω c a φ u) -
        dt • globalNeumannTangentMatrix σ (deriv gN) φ u := by
  have hF := hasFDerivAt_implicitEulerResidual_of_contDiffOn hΩ hvol hφ_meas hφ_bdd hgrad_meas
    hgrad_bdd hσ hφ_σ_meas hφ_σ_bdd hm hUc hc hc_sub ha f_next hgN dt u_prev u hc_mem
  ext i k; rw [AdjointSensitivity.coordJacobian_apply_eq_fderiv hF.differentiableAt, hF.fderiv]
  simp [LinearMap.coe_toContinuousLinearMap', Matrix.mulVec_single]

/-- **Exact Newton Jacobian formula for the implicit Euler nonlinear FEM residual**:
`∂F(u) / ∂u = 𝓜(u) ∘₂ (u - u_prev) + M(u) + dt • (𝓚(u) ∘₂ u + K(u)) - dt • B(u)`. -/
theorem coordJacobian_implicitEulerResidual [DecidableEq I]
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m c a : ℝ → ℝ} (hm : ContDiff ℝ 1 m) (hc : ContDiff ℝ 1 c) (ha : ContDiff ℝ 1 a)
    (f_next : EuclideanSpace ℝ (Fin d) → ℝ) {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN)
    (dt : ℝ) (u_prev u : I → ℝ) :
    AdjointSensitivity.coordJacobian
        (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev) u =
      contractMode2 (globalMassTensor Ω (deriv m) φ u) (u - u_prev) +
        nonlinearMassMatrix Ω m φ u +
        dt • (contractMode2 (globalStiffnessTensor Ω (deriv c) (deriv a) φ u) u +
          nonlinearStiffnessMatrix Ω c a φ u) -
        dt • globalNeumannTangentMatrix σ (deriv gN) φ u :=
  have ⟨_, _, hab_sub, hgal⟩ := ae_galerkinFun_mem_Icc_restrict hΩ hφ_bdd u
  coordJacobian_implicitEulerResidual_of_contDiffOn hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd
    hσ hφ_σ_meas hφ_σ_bdd hm isOpen_univ hc.contDiffOn hab_sub ha f_next hgN dt u_prev u hgal

end ConductivityParametric
end TangentTensors

/-! ### 4. Symmetry, Nonsymmetry Witness, and Affine-Coefficient Constant-Tensor Properties -/

section SymmetryAndAffine

variable {I : Type*} [Fintype I] {d : ℕ}

section TensorSymmetry
variable (Ω : Set (EuclideanSpace ℝ (Fin d)))

/-- Symmetry of `globalMassTensor` in modes 1 and 2 (`𝓜_{ijk} = 𝓜_{jik}`). -/
theorem globalMassTensor_symm12 (m' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ)
    (i j k : I) : globalMassTensor Ω m' φ u i j k = globalMassTensor Ω m' φ u j i k := by
  simp only [globalMassTensor_apply]; congr 1; ext x; ring

/-- Symmetry of `globalMassTensor` in modes 1 and 3 (`𝓜_{ijk} = 𝓜_{kji}`). -/
theorem globalMassTensor_symm13 (m' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ)
    (i j k : I) : globalMassTensor Ω m' φ u i j k = globalMassTensor Ω m' φ u k j i := by
  simp only [globalMassTensor_apply]; congr 1; ext x; ring

/-- Symmetry of `globalMassTensor` in modes 2 and 3 (`𝓜_{ijk} = 𝓜_{ikj}`). -/
theorem globalMassTensor_symm23 (m' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ)
    (i j k : I) : globalMassTensor Ω m' φ u i j k = globalMassTensor Ω m' φ u i k j := by
  simp only [globalMassTensor_apply]; congr 1; ext x; ring

/-- Partial symmetry of `globalConductivityTensor` in modes 1 and 2 (`𝓒_{ijk} = 𝓒_{jik}`). -/
theorem globalConductivityTensor_symm12 (c' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) (i j k : I) :
    globalConductivityTensor Ω c' φ u i j k = globalConductivityTensor Ω c' φ u j i k := by
  simp only [globalConductivityTensor_apply]; congr 1; ext x; rw [real_inner_comm]

/-- Partial symmetry of `globalStiffnessTensor` in modes 1 and 2 (`𝓚_{ijk} = 𝓚_{jik}`). -/
theorem globalStiffnessTensor_symm12 (c' a' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : I → ℝ) (i j k : I) :
    globalStiffnessTensor Ω c' a' φ u i j k = globalStiffnessTensor Ω c' a' φ u j i k := by
  simp only [globalStiffnessTensor_apply]; congr 1; ext x; rw [real_inner_comm]; ring

/-- Equivalence of second-mode and first-mode contractions for `globalMassTensor`. -/
theorem contractMode2_globalMassTensor_eq_contractMode1 (m' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u v : I → ℝ) :
    contractMode2 (globalMassTensor Ω m' φ u) v = contractMode1 (globalMassTensor Ω m' φ u) v :=
  contractMode2_eq_contractMode1_of_symm12 (globalMassTensor_symm12 Ω m' φ u)

/-- Equivalence of second-mode and first-mode contractions for `globalConductivityTensor`. -/
theorem contractMode2_globalConductivityTensor_eq_contractMode1 (c' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u v : I → ℝ) :
    contractMode2 (globalConductivityTensor Ω c' φ u) v =
      contractMode1 (globalConductivityTensor Ω c' φ u) v :=
  contractMode2_eq_contractMode1_of_symm12 (globalConductivityTensor_symm12 Ω c' φ u)

/-- Equivalence of second-mode and first-mode contractions for `globalStiffnessTensor`. -/
theorem contractMode2_globalStiffnessTensor_eq_contractMode1 (c' a' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u v : I → ℝ) :
    contractMode2 (globalStiffnessTensor Ω c' a' φ u) v =
      contractMode1 (globalStiffnessTensor Ω c' a' φ u) v :=
  contractMode2_eq_contractMode1_of_symm12 (globalStiffnessTensor_symm12 Ω c' a' φ u)

/-- Symmetry of `globalMassTensor Ω m' φ u ∘₂ v` for every `v`. -/
theorem contractMode2_globalMassTensor_isSymm (m' : ℝ → ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u v : I → ℝ) :
    (contractMode2 (globalMassTensor Ω m' φ u) v).IsSymm :=
  contractMode2_isSymm_of_symm13 (globalMassTensor_symm13 Ω m' φ u)

end TensorSymmetry

/-- Symmetry `B(u)ᵀ = B(u)` of `globalNeumannTangentMatrix`. -/
theorem globalNeumannTangentMatrix_isSymm (σ : Measure (EuclideanSpace ℝ (Fin d)))
    (gN' : ℝ → ℝ) (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u : I → ℝ) :
    (globalNeumannTangentMatrix σ gN' φ u).IsSymm :=
  Matrix.IsSymm.ext fun _ _ ↦ by simp only [globalNeumannTangentMatrix_apply]; congr 1; ext x; ring

/-- **Symmetry of the implicit Euler Newton Jacobian when `deriv c = 0`**. -/
theorem coordJacobian_implicitEulerResidual_isSymm_of_deriv_c_eq_zero [DecidableEq I]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω) (hvol : volume Ω ≠ ⊤)
    {φ : I → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_meas : ∀ l : I, AEStronglyMeasurable (φ l) (volume.restrict Ω))
    (hφ_bdd : ∃ M_φ : ℝ, ∀ l : I, ∀ x ∈ Ω, |φ l x| ≤ M_φ)
    (hgrad_meas : ∀ l : I, AEStronglyMeasurable (gradient (φ l)) (volume.restrict Ω))
    (hgrad_bdd : ∃ M_g : ℝ, ∀ l : I, ∀ x ∈ Ω, ‖gradient (φ l) x‖ ≤ M_g)
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hσ : σ Set.univ ≠ ⊤)
    (hφ_σ_meas : ∀ l : I, AEStronglyMeasurable (φ l) σ)
    (hφ_σ_bdd : ∃ M_b : ℝ, ∀ l : I, ∀ᵐ x ∂σ, |φ l x| ≤ M_b)
    {m c a : ℝ → ℝ} (hm : ContDiff ℝ 1 m) (hc : ContDiff ℝ 1 c) (ha : ContDiff ℝ 1 a)
    (hc' : deriv c = 0) (f_next : EuclideanSpace ℝ (Fin d) → ℝ)
    {gN : ℝ → ℝ} (hgN : ContDiff ℝ 1 gN) (dt : ℝ) (u_prev u : I → ℝ) :
    (AdjointSensitivity.coordJacobian
        (implicitEulerResidual Ω σ m c a f_next gN φ dt u_prev) u).IsSymm := by
  rw [coordJacobian_implicitEulerResidual hΩ hvol hφ_meas hφ_bdd hgrad_meas hgrad_bdd
    hσ hφ_σ_meas hφ_σ_bdd hm hc ha f_next hgN dt u_prev u, hc',
    show globalStiffnessTensor Ω 0 (deriv a) φ u = globalMassTensor Ω (deriv a) φ u by
      ext; simp [globalStiffnessTensor_apply, globalMassTensor_apply]]
  exact (((contractMode2_globalMassTensor_isSymm Ω (deriv m) φ u (u - u_prev)).add
    (nonlinearMassMatrix_isSymm Ω m φ u)).add (((contractMode2_globalMassTensor_isSymm Ω (deriv a)
      φ u u).add (nonlinearStiffnessMatrix_isSymm Ω c a φ u)).smul dt)).sub
    ((globalNeumannTangentMatrix_isSymm σ (deriv gN) φ u).smul dt)

private noncomputable def rect2DEquiv : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

private lemma rect2DEquiv_apply (p : ℝ × ℝ) : rect2DEquiv p = vec2D p.1 p.2 := by
  ext r; fin_cases r <;> simp [rect2DEquiv, vec2D_zero, vec2D_one]

private lemma rect2D_continuous_bdd {J : Type*} [Finite J] (a₁ b₁ a₂ b₂ : ℝ)
    {g : J → EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ∀ l : J, Continuous (g l)) : ∃ C : ℝ, ∀ l : J,
      ∀ x ∈ rect2DEquiv '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂), |g l x| ≤ C := by
  cases nonempty_fintype J
  have hK : IsCompact (rect2DEquiv '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)) :=
    (isCompact_Icc.prod isCompact_Icc).image rect2DEquiv.continuous
  choose M hM using fun l : J ↦ hK.bddAbove_image (continuous_abs.comp (hg l)).continuousOn
  exact ⟨∑ j : J, max (M j) 0, fun l x hx ↦ (hM l ⟨x, hx, rfl⟩).trans <| (le_max_left _ 0).trans <|
    Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0) (Finset.mem_univ l)⟩

private lemma rect2D_subset_box (a₁ b₁ a₂ b₂ : ℝ) :
    rect2D a₁ b₁ a₂ b₂ ⊆ rect2DEquiv '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) := fun x hx ↦ by
  rw [mem_rect2D_iff] at hx
  exact ⟨(x 0, x 1), ⟨Set.Ioo_subset_Icc_self hx.1, Set.Ioo_subset_Icc_self hx.2⟩,
    by rw [rect2DEquiv_apply]; ext r; fin_cases r <;> simp [vec2D_zero, vec2D_one]⟩

/-- Volume, boundary-measure finiteness, and boundedness/measurability regularity on `rect2D`
for any finite family of continuous basis functions `φ`. -/
theorem rect2D_regularity_of_continuous {J : Type*} [Finite J]
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    {φ : J → EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ∀ l : J, Continuous (φ l)) :
    volume (rect2D a₁ b₁ a₂ b₂) ≠ ⊤ ∧ (rect2DBoundaryMeasure a₁ b₁ a₂ b₂) Set.univ ≠ ⊤ ∧
      (∀ l : J, AEStronglyMeasurable (φ l) (volume.restrict (rect2D a₁ b₁ a₂ b₂))) ∧
      (∃ M_φ : ℝ, ∀ l : J, ∀ x ∈ rect2D a₁ b₁ a₂ b₂, |φ l x| ≤ M_φ) ∧
      (∀ l : J, AEStronglyMeasurable (φ l) (rect2DBoundaryMeasure a₁ b₁ a₂ b₂)) ∧
      (∃ M_b : ℝ, ∀ l : J, ∀ᵐ x ∂rect2DBoundaryMeasure a₁ b₁ a₂ b₂, |φ l x| ≤ M_b) := by
  let K := rect2DEquiv '' (Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂)
  obtain ⟨C_φ, hC_φ⟩ := rect2D_continuous_bdd a₁ b₁ a₂ b₂ hφ
  have hedge {α β : ℝ} {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
      (hK : ∀ t ∈ Set.Ioo α β, (f t, g t) ∈ Set.Icc a₁ b₁ ×ˢ Set.Icc a₂ b₂) (l : J) :
      ∀ᵐ x ∂(volume.restrict (Set.Ioo α β)).map fun t ↦ vec2D (f t) (g t), |φ l x| ≤ C_φ := by
    have hγ : Continuous fun t ↦ vec2D (f t) (g t) := by
      simpa only [Function.comp_def, rect2DEquiv_apply] using
        rect2DEquiv.continuous.comp (hf.prodMk hg)
    exact (ae_map_iff hγ.measurable.aemeasurable
      (measurableSet_Iic.preimage (continuous_abs.comp (hφ l)).measurable)).mpr
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hC_φ l _
        ⟨_, hK t ht, rect2DEquiv_apply _⟩)
  have hσ_bdd (l : J) : ∀ᵐ x ∂rect2DBoundaryMeasure a₁ b₁ a₂ b₂, |φ l x| ≤ C_φ := by
    rw [rect2DBoundaryMeasure_def, ae_add_measure_iff, ae_add_measure_iff, ae_add_measure_iff]
    exact ⟨⟨⟨hedge continuous_const continuous_id (fun _ ht ↦ ⟨⟨ha₁, le_rfl⟩,
        Set.Ioo_subset_Icc_self ht⟩) l, hedge continuous_const continuous_id (fun _ ht ↦
        ⟨⟨le_rfl, ha₁⟩, Set.Ioo_subset_Icc_self ht⟩) l⟩, hedge continuous_id continuous_const
        (fun _ ht ↦ ⟨Set.Ioo_subset_Icc_self ht, ⟨ha₂, le_rfl⟩⟩) l⟩,
      hedge continuous_id continuous_const (fun _ ht ↦ ⟨Set.Ioo_subset_Icc_self ht,
        ⟨le_rfl, ha₂⟩⟩) l⟩
  exact ⟨((measure_mono (rect2D_subset_box a₁ b₁ a₂ b₂)).trans_lt
    ((isCompact_Icc.prod isCompact_Icc).image rect2DEquiv.continuous).measure_lt_top).ne,
    by rw [rect2DBoundaryMeasure_def]; simp [add_apply, ENNReal.add_eq_top],
    fun l ↦ (hφ l).aestronglyMeasurable, ⟨C_φ, fun l x hx ↦ hC_φ l x
      (rect2D_subset_box a₁ b₁ a₂ b₂ hx)⟩, fun l ↦ (hφ l).aestronglyMeasurable, ⟨C_φ, hσ_bdd⟩⟩

/-- Volume, boundary-measure finiteness, and value/gradient boundedness regularity on `rect2D`
for any finite family of `C¹` basis functions `φ`. -/
theorem rect2D_regularity_of_contDiff {J : Type*} [Finite J]
    {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂)
    {φ : J → EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ∀ l : J, ContDiff ℝ 1 (φ l)) :
    volume (rect2D a₁ b₁ a₂ b₂) ≠ ⊤ ∧ (rect2DBoundaryMeasure a₁ b₁ a₂ b₂) Set.univ ≠ ⊤ ∧
      (∀ l : J, AEStronglyMeasurable (φ l) (volume.restrict (rect2D a₁ b₁ a₂ b₂))) ∧
      (∃ M_φ : ℝ, ∀ l : J, ∀ x ∈ rect2D a₁ b₁ a₂ b₂, |φ l x| ≤ M_φ) ∧
      (∀ l : J, AEStronglyMeasurable (gradient (φ l)) (volume.restrict (rect2D a₁ b₁ a₂ b₂))) ∧
      (∃ M_g : ℝ, ∀ l : J, ∀ x ∈ rect2D a₁ b₁ a₂ b₂, ‖gradient (φ l) x‖ ≤ M_g) ∧
      (∀ l : J, AEStronglyMeasurable (φ l) (rect2DBoundaryMeasure a₁ b₁ a₂ b₂)) ∧
      (∃ M_b : ℝ, ∀ l : J, ∀ᵐ x ∂rect2DBoundaryMeasure a₁ b₁ a₂ b₂, |φ l x| ≤ M_b) := by
  obtain ⟨hvol, hσ, hφ_meas, hφ_bdd, hφ_σ_meas, hφ_σ_bdd⟩ :=
    rect2D_regularity_of_continuous ha₁ ha₂ fun l ↦ (hφ l).continuous
  obtain ⟨C_g, hC_g⟩ := rect2D_continuous_bdd a₁ b₁ a₂ b₂ (g := fun l x ↦ ‖gradient (φ l) x‖)
    fun l ↦ continuous_norm.comp (continuous_gradient (hφ l))
  exact ⟨hvol, hσ, hφ_meas, hφ_bdd, fun l ↦ (continuous_gradient (hφ l)).aestronglyMeasurable,
    ⟨C_g, fun l x hx ↦ (le_abs_self _).trans (hC_g l x (rect2D_subset_box a₁ b₁ a₂ b₂ hx))⟩,
    hφ_σ_meas, hφ_σ_bdd⟩

/-- **Concrete FEM nonsymmetry witness for `globalConductivityTensor` contraction** on
`rect2D 0 1 0 1` with `φ = ![fun _ ↦ 1, fun x ↦ x 0]`, `c = id`, and `u = ![0, 1]`. -/
theorem not_isSymm_contractMode2_globalConductivityTensor_rect2D :
    ¬ (contractMode2 (globalConductivityTensor (rect2D 0 1 0 1) (deriv (id : ℝ → ℝ))
      ![fun _ ↦ 1, fun x ↦ x 0] ![0, 1]) ![0, 1]).IsSymm := by
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun _ ↦ 1, fun x ↦ x 0]
  let u : Fin 2 → ℝ := ![0, 1]
  have hfp (r : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y r) x = EuclideanSpace.proj r :=
    (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.fderiv
  have hgrad1 (x : EuclideanSpace ℝ (Fin 2)) :
      @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (gradient (φ 1) x) (gradient (φ 1) x) = 1 := by
    dsimp only [φ, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [inner_gradient_gradient, Fin.sum_univ_two, gradient_eucl_apply, gradient_eucl_apply,
      hfp 0 x]; simp
  have harea : (∫ _ in rect2D 0 1 0 1, (1 : ℝ)) = 1 := by
    have hdiv (x : EuclideanSpace ℝ (Fin 2)) : fderivDivergence id x = 2 * (1 : ℝ) := by
      rw [fderivDivergence_apply, Fin.sum_univ_two]
      change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) x (EuclideanSpace.single 0 1) +
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) x (EuclideanSpace.single 1 1) = 2 * 1
      rw [hfp 0 x, hfp 1 x]; simp; norm_num
    have hint := integral_rect2D_fderivDivergence_id_unitSquare
    simp_rw [hdiv, integral_const_mul] at hint; linarith
  intro hsymm
  have h01 : contractMode2 (globalConductivityTensor (rect2D 0 1 0 1) (deriv (id : ℝ → ℝ)) φ u) u
      0 1 = 0 := by
    simp [contractMode2_apply, u, globalConductivityTensor_apply, φ, gradient_fun_const]
  have h10 : contractMode2
      (globalConductivityTensor (rect2D 0 1 0 1) (deriv (id : ℝ → ℝ)) φ u) u 1 0 = 1 := by
    rw [contractMode2_apply, Fin.sum_univ_two]; dsimp only [u]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, zero_add, mul_one, globalConductivityTensor_apply]
    rw [show (fun x ↦ deriv (id : ℝ → ℝ) (galerkinFun φ u x) * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _
      (gradient (φ 1) x) (gradient (φ 1) x) * φ 0 x) = fun _ ↦ (1 : ℝ) from funext fun x ↦ by
        rw [deriv_id, hgrad1 x]; change 1 * 1 * 1 = (1 : ℝ); ring, harea]
  linarith [hsymm.apply 0 1]

/-- **Concrete FEM nonsymmetry witness for `AdjointSensitivity.coordJacobian`** of
`implicitEulerResidual` on `rect2D 0 1 0 1`. -/
theorem not_isSymm_coordJacobian_implicitEulerResidual_rect2D :
    ¬ (AdjointSensitivity.coordJacobian (implicitEulerResidual (rect2D 0 1 0 1) 0 (fun _ ↦ 1) id
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ![fun _ ↦ 1, fun x ↦ x 0] 1 0) ![0, 1]).IsSymm := by
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := ![fun _ ↦ 1, fun x ↦ x 0]
  let u : Fin 2 → ℝ := ![0, 1]
  have hφ_c1 (l : Fin 2) : ContDiff ℝ 1 (φ l) := by fin_cases l; exacts [contDiff_const,
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff]
  obtain ⟨hvol, _, hφ_meas, hφ_bdd, hgrad_meas, hgrad_bdd, _, _⟩ :=
    rect2D_regularity_of_contDiff zero_le_one zero_le_one hφ_c1
  have hJ := coordJacobian_implicitEulerResidual (measurableSet_rect2D 0 1 0 1) hvol hφ_meas hφ_bdd
    hgrad_meas hgrad_bdd (σ := 0) (by simp) (fun _ ↦ aestronglyMeasurable_zero_measure _)
    ⟨0, fun _ ↦ by simp⟩ (m := fun _ ↦ 1) (c := id) (a := fun _ ↦ 0) contDiff_const contDiff_id
    contDiff_const (fun _ ↦ 0) (gN := fun _ ↦ 0) contDiff_const 1 0 u
  intro hsymm
  rw [hJ, show contractMode2 (globalMassTensor (rect2D 0 1 0 1)
      (deriv fun _ : ℝ ↦ (1 : ℝ)) φ u) (u - 0) = 0 by ext; simp,
    show globalNeumannTangentMatrix 0 (deriv fun _ : ℝ ↦ (0 : ℝ)) φ u = 0 by ext; simp,
    show globalStiffnessTensor (rect2D 0 1 0 1) (deriv (id : ℝ → ℝ)) (deriv fun _ : ℝ ↦ (0 : ℝ))
      φ u = globalConductivityTensor (rect2D 0 1 0 1) (deriv (id : ℝ → ℝ)) φ u by ext; simp,
    zero_add, one_smul, smul_zero, sub_zero] at hsymm
  exact not_isSymm_contractMode2_globalConductivityTensor_rect2D <| by
    convert hsymm.sub ((nonlinearMassMatrix_isSymm (rect2D 0 1 0 1) (fun _ ↦ 1) φ u).add
      (nonlinearStiffnessMatrix_isSymm (rect2D 0 1 0 1) id (fun _ ↦ 0) φ u)) using 1; abel

/-- **Affine mass coefficient gives a state-independent mass tangent tensor**. -/
theorem globalMassTensor_affine_const (Ω : Set (EuclideanSpace ℝ (Fin d))) (m₀ m₁ : ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u₁ u₂ : I → ℝ) :
    globalMassTensor Ω (deriv fun z ↦ m₀ + m₁ * z) φ u₁ =
      globalMassTensor Ω (deriv fun z ↦ m₀ + m₁ * z) φ u₂ := by
  have hd : (deriv fun z : ℝ ↦ m₀ + m₁ * z) = fun _ ↦ m₁ :=
    funext fun z ↦ (((hasDerivAt_id' z).const_mul m₁).const_add m₀).deriv.trans (by ring)
  simp only [hd, globalMassTensor_def]

/-- **Affine conductivity coefficient gives a state-independent conductivity tangent tensor**. -/
theorem globalConductivityTensor_affine_const (Ω : Set (EuclideanSpace ℝ (Fin d))) (c₀ c₁ : ℝ)
    (φ : I → EuclideanSpace ℝ (Fin d) → ℝ) (u₁ u₂ : I → ℝ) :
    globalConductivityTensor Ω (deriv fun z ↦ c₀ + c₁ * z) φ u₁ =
      globalConductivityTensor Ω (deriv fun z ↦ c₀ + c₁ * z) φ u₂ := by
  have hd : (deriv fun z : ℝ ↦ c₀ + c₁ * z) = fun _ ↦ c₁ :=
    funext fun z ↦ (((hasDerivAt_id' z).const_mul c₁).const_add c₀).deriv.trans (by ring)
  simp only [hd, globalConductivityTensor_def]

end SymmetryAndAffine

attribute [nolint defsWithUnderscore]
  nonlinearMassMatrix nonlinearConductivityMatrix nonlinearReactionMatrix nonlinearStiffnessMatrix
  nonlinearLoadVec uniformTimeStep implicitEulerResidual newtonStep globalMassTensor
  globalConductivityTensor globalReactionTensor globalStiffnessTensor globalNeumannTangentMatrix

end Papers.arxiv_2204_03893
