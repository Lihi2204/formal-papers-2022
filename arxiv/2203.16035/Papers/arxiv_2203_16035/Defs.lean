module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.W1p.Multiplication
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero

import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Problem Setup, Coarse Grid Hierarchy, and Local Spectral Spaces

This module formalizes the mathematical setting of Sections 1–3 of Lina Zhao and Eric Chung,
"Constraint energy minimizing generalized multiscale finite element method for convection
diffusion equation" (`arXiv:2203.16035`), on canonical Sobolev spaces `TauCeti.W1p0`, `TauCeti.W1p`,
and `TauCeti.PDE` bilinear forms.

## Main declarations

* `Papers.arxiv_2203_16035.ConvectionDiffusionPDE`: bounded open domain `Ω ⊂ ℝ²`, diffusion
  coefficient `κ` (`1 ≤ κ₀ ≤ κ ≤ κ₁`), divergence-free drift `β` (`1 ≤ β₀ ≤ ‖β‖ ≤ β₁`), and
  Poincaré constant `C_P > 0`.
* `Papers.arxiv_2203_16035.ConvectionDiffusionPDE.diffBilin`,
  `Papers.arxiv_2203_16035.ConvectionDiffusionPDE.diffBilinL`,
  `Papers.arxiv_2203_16035.ConvectionDiffusionPDE.convDiffBilin`,
  `Papers.arxiv_2203_16035.ConvectionDiffusionPDE.convDiffBilinL`: global symmetric diffusion
  form `a(u, v) = ∫_Ω κ ∇u · ∇v` and convection-diffusion form
  `A(u, v) = a(u, v) + ∫_Ω (β · ∇u) v`, together with coercivity proofs.
* `Papers.arxiv_2203_16035.ConvectionDiffusionPDE.energyNorm`,
  `Papers.arxiv_2203_16035.ConvectionDiffusionPDE.localEnergyNorm`: global and subdomain energy
  norms `‖u‖_a` and `‖u‖_{a(U)}`.
* `Papers.arxiv_2203_16035.CoarseMeshHierarchy`,
  `Papers.arxiv_2203_16035.CoarseMeshHierarchy.localSpace`: conforming coarse partition `𝒯_H`
  into `N` disjoint coarse blocks `K_i` of mesh size `H > 0`, oversampling layers `K_{i,k}`,
  finite overlap constant `C_ov`, smooth cutoff functions `χ_i^{M,m}`, and restriction spaces
  `V(K_i) = H¹₀(Ω)|_{K_i}`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem`: local eigenpairs `(λ_j^{(i)}, φ_j^{(i)})` in
  `V(K_i)`, zero-extensions `eigenfunL2` to `L²(Ω)`, local and global bilinear forms `a_i`,
  `s_i`, `s` and norm `‖u‖_s` on `L²(Ω)`, spectral truncation threshold
  `Λ = min_i λ_{l_i+1}^{(i)} > 0`, projections `π_i`, `π`, auxiliary spaces `V_aux^{(i)}`,
  `V_aux`, kernel `Ṽ`, and bubble functions `B_i`.

## Source correspondence

* `paper2.tex`:
  * Section 1: `ConvectionDiffusionPDE`.
  * Section 2: `CoarseMeshHierarchy`, `ConvectionDiffusionPDE.convDiffBilin`,
    `ConvectionDiffusionPDE.weakSolution`.
  * Section 3: `CoarseMeshHierarchy.localSpace`,
    `LocalSpectralSystem`, `LocalSpectralSystem.localProj`, `LocalSpectralSystem.globalProj`,
    `LocalSpectralSystem.auxKernel`, `LocalSpectralSystem.IsPhiOrthogonal`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

/-- The 2D Euclidean domain type `ℝ²`. -/
abbrev Domain2D := EuclideanSpace ℝ (Fin 2)

/-- Homogeneous Sobolev space `H¹₀(Ω) = W^{1,2}_0(Ω)` on an open subset `Ω ⊂ ℝ²`. -/
abbrev H10 (Omega : Opens Domain2D) := TauCeti.W1p0 volume Omega 2

/-- **Convection-diffusion equation setup** (Section 1, ):
`-∇ · (κ ∇u) + β · ∇u = f` in `Ω`, `u = 0` on `∂Ω`, with uniformly positive bounded diffusion
`1 ≤ κ₀ ≤ κ ≤ κ₁`, divergence-free velocity `β` with `1 ≤ β₀ ≤ ‖β‖ ≤ β₁`, and Poincaré
constant `C_P > 0` on `H¹₀(Ω)`. -/
structure ConvectionDiffusionPDE where
  /-- Bounded open computational domain `Ω ⊂ ℝ²`. -/
  Omega : Opens Domain2D
  /-- Heterogeneous diffusion coefficient `κ : ℝ² → ℝ`. -/
  kappa : Domain2D → ℝ
  /-- Incompressible velocity field `β : ℝ² → ℝ²`. -/
  beta : Domain2D → Domain2D
  /-- Lower diffusion bound `κ₀ ≥ 1`. -/
  kappa0 : ℝ
  /-- Upper diffusion bound `κ₁ ≥ κ₀`. -/
  kappa1 : ℝ
  /-- Lower velocity magnitude bound `β₀ ≥ 1`. -/
  beta0 : ℝ
  /-- Upper velocity magnitude bound `β₁ ≥ β₀`. -/
  beta1 : ℝ
  /-- Poincaré constant `C_P > 0` for `H¹₀(Ω)`. -/
  poincareConst : ℝ
  /-- Measurability of `κ` on `Ω`. -/
  hkappa_meas : AEStronglyMeasurable kappa (volume.restrict Omega)
  /-- Standing lower bound `1 ≤ κ₀`. -/
  hkappa0 : 1 ≤ kappa0
  /-- Uniform ellipticity and upper bound `κ₀ ≤ κ(x) ≤ κ₁` on `Ω`. -/
  hkappa_bounds : ∀ x ∈ (Omega : Set Domain2D), kappa0 ≤ kappa x ∧ kappa x ≤ kappa1
  /-- Measurability of `β` on `Ω`. -/
  hbeta_meas : AEStronglyMeasurable beta (volume.restrict Omega)
  /-- Standing lower bound `1 ≤ β₀`. -/
  hbeta0 : 1 ≤ beta0
  /-- Uniform bounds `β₀ ≤ ‖β(x)‖ ≤ β₁` on `Ω`. -/
  hbeta_bounds : ∀ x ∈ (Omega : Set Domain2D), beta0 ≤ ‖beta x‖ ∧ ‖beta x‖ ≤ beta1
  /-- Weak incompressibility `∇ · β = 0` tested against smooth compactly supported functions. -/
  hbeta_div_free : ∀ φ : 𝓓(Omega, ℝ),
    ∫ x in Omega, ⟪beta x, _root_.gradient (φ : Domain2D → ℝ) x⟫_ℝ = 0
  /-- Positivity of the Poincaré constant `C_P`. -/
  hpoincare_pos : 0 < poincareConst
  /-- Poincaré inequality `‖v‖_{L²(Ω)} ≤ C_P ‖∇v‖_{L²(Ω)}` for `v ∈ H¹₀(Ω)`. -/
  hpoincare : ∀ v : H10 Omega,
    ‖TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2)‖ ≤
      poincareConst * ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2)‖

namespace ConvectionDiffusionPDE

variable (P : ConvectionDiffusionPDE)

/-- Positivity of `κ₀`. -/
theorem kappa0_pos : 0 < P.kappa0 := lt_of_lt_of_le zero_lt_one P.hkappa0

/-- Positivity of `β₀`. -/
theorem beta0_pos : 0 < P.beta0 := lt_of_lt_of_le zero_lt_one P.hbeta0

/-- Scalar diffusion matrix field `x ↦ κ(x) I₂`. -/
@[expose] def diffMatrix (x : Domain2D) : Matrix (Fin 2) (Fin 2) ℝ :=
  P.kappa x • (1 : Matrix (Fin 2) (Fin 2) ℝ)

@[simp]
theorem diffMatrix_apply (x : Domain2D) :
    P.diffMatrix x = P.kappa x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Boundedness of the pure-diffusion energy integrand. -/
theorem memLp_diffIntegrand :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (P.diffMatrix x) 0 0) ⊤
      (volume.restrict P.Omega) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := max P.kappa1 0) (beta := 0)
    (gamma := 0) (le_max_right _ _) ?_ aestronglyMeasurable_const aestronglyMeasurable_const
    ?_ ?_ ?_
  · exact P.hkappa_meas.smul aestronglyMeasurable_const
  · intro x hx η ξ
    have hkx := P.hkappa_bounds x hx
    rw [diffMatrix_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      abs_mul, abs_of_pos (lt_of_lt_of_le P.kappa0_pos hkx.1)]
    calc
      P.kappa x * |η ⬝ᵥ ξ| ≤ P.kappa1 * (‖η‖ * ‖ξ‖) := by
        gcongr
        · exact le_trans P.kappa0_pos.le (le_trans hkx.1 hkx.2)
        · exact hkx.2
        · exact (abs_real_inner_le_norm ξ η).trans_eq (mul_comm ‖ξ‖ ‖η‖)
      _ ≤ max P.kappa1 0 * ‖η‖ * ‖ξ‖ := by
        rw [mul_assoc]
        gcongr
        exact le_max_left _ _
  · intro _ _
    simp
  · intro _ _
    simp

/-- Boundedness of the full convection-diffusion energy integrand. -/
theorem memLp_convDiffIntegrand :
    MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (P.diffMatrix x) (P.beta x) 0) ⊤
      (volume.restrict P.Omega) := by
  refine TauCeti.PDE.memLp_energyIntegrand_of_bounds (Lam := max P.kappa1 0)
    (beta := max P.beta1 0) (gamma := 0) (le_max_right _ _) ?_ P.hbeta_meas
    aestronglyMeasurable_const ?_ ?_ ?_
  · exact P.hkappa_meas.smul aestronglyMeasurable_const
  · intro x hx η ξ
    have hkx := P.hkappa_bounds x hx
    rw [diffMatrix_apply, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      abs_mul, abs_of_pos (lt_of_lt_of_le P.kappa0_pos hkx.1)]
    calc
      P.kappa x * |η ⬝ᵥ ξ| ≤ P.kappa1 * (‖η‖ * ‖ξ‖) := by
        gcongr
        · exact le_trans P.kappa0_pos.le (le_trans hkx.1 hkx.2)
        · exact hkx.2
        · exact (abs_real_inner_le_norm ξ η).trans_eq (mul_comm ‖ξ‖ ‖η‖)
      _ ≤ max P.kappa1 0 * ‖η‖ * ‖ξ‖ := by
        rw [mul_assoc]
        gcongr
        exact le_max_left _ _
  · intro x hx
    exact le_trans (P.hbeta_bounds x hx).2 (le_max_left _ _)
  · intro _ _
    simp

/-- Global symmetric diffusion bilinear form `a(u, v) = ∫_Ω κ ∇u · ∇v`. -/
def diffBilin (u v : H10 P.Omega) : ℝ :=
  TauCeti.PDE.energyFormH1 P.diffMatrix 0 0
    (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

/-- Continuous bilinear form `a : H¹₀(Ω) →L[ℝ] H¹₀(Ω) →L[ℝ] ℝ`. -/
def diffBilinL : H10 P.Omega →L[ℝ] H10 P.Omega →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 P.memLp_diffIntegrand

@[simp]
theorem diffBilinL_apply (u v : H10 P.Omega) : P.diffBilinL u v = P.diffBilin u v :=
  TauCeti.PDE.energyFormH1L0_apply P.memLp_diffIntegrand u v

/-- Integral formula `a(u, v) = ∫_Ω κ(x) (∇u(x) · ∇v(x))`. -/
theorem diffBilin_eq_integral (u v : H10 P.Omega) :
    P.diffBilin u v =
      ∫ x in P.Omega,
        P.kappa x *
          (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
            TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x) := by
  rw [diffBilin, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [diffMatrix_apply, TauCeti.PDE.matrixBilinearForm_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of `a(u, v)`. -/
theorem diffBilin_comm (u v : H10 P.Omega) : P.diffBilin u v = P.diffBilin v u := by
  rw [diffBilin_eq_integral, diffBilin_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [dotProduct_comm]

theorem diffBilin_zero_left (v : H10 P.Omega) : P.diffBilin 0 v = 0 := by
  rw [← diffBilinL_apply, map_zero, zero_apply]

theorem diffBilin_zero_right (u : H10 P.Omega) : P.diffBilin u 0 = 0 := by
  rw [P.diffBilin_comm, P.diffBilin_zero_left]

theorem diffBilin_add_left (u v w : H10 P.Omega) :
    P.diffBilin (u + v) w = P.diffBilin u w + P.diffBilin v w := by
  simp only [diffBilin, AddMemClass.coe_add]
  exact TauCeti.PDE.energyFormH1_add_left P.memLp_diffIntegrand
    (u : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2)
    (v : TauCeti.W1p volume P.Omega 2)

theorem diffBilin_add_right (u v w : H10 P.Omega) :
    P.diffBilin u (v + w) = P.diffBilin u v + P.diffBilin u w := by
  rw [P.diffBilin_comm, P.diffBilin_add_left, P.diffBilin_comm v u, P.diffBilin_comm w u]

theorem diffBilin_sub_left (u v w : H10 P.Omega) :
    P.diffBilin (u - v) w = P.diffBilin u w - P.diffBilin v w := by
  simp only [diffBilin, Submodule.coe_sub]
  exact TauCeti.PDE.energyFormH1_sub_left P.memLp_diffIntegrand
    (u : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2)
    (v : TauCeti.W1p volume P.Omega 2)

theorem diffBilin_sub_right (u v w : H10 P.Omega) :
    P.diffBilin u (v - w) = P.diffBilin u v - P.diffBilin u w := by
  rw [P.diffBilin_comm, P.diffBilin_sub_left, P.diffBilin_comm v u, P.diffBilin_comm w u]

theorem diffBilin_smul_left (c : ℝ) (u v : H10 P.Omega) :
    P.diffBilin (c • u) v = c * P.diffBilin u v := by
  simp only [diffBilin, Submodule.coe_smul]
  exact TauCeti.PDE.energyFormH1_smul_left P.diffMatrix 0 0 c
    (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

theorem diffBilin_smul_right (c : ℝ) (u v : H10 P.Omega) :
    P.diffBilin u (c • v) = c * P.diffBilin u v := by
  rw [P.diffBilin_comm, P.diffBilin_smul_left, P.diffBilin_comm v u]

theorem diffBilin_add_self (u v : H10 P.Omega) :
    P.diffBilin (u + v) (u + v) =
      P.diffBilin u u + 2 * P.diffBilin u v + P.diffBilin v v := by
  have h1 : P.diffBilin (u + v) (u + v) =
      P.diffBilin u u + P.diffBilin u v + P.diffBilin v u + P.diffBilin v v := by
    rw [P.diffBilin_add_left, P.diffBilin_add_right, P.diffBilin_add_right]
    ring
  rw [h1, P.diffBilin_comm v u]
  ring

theorem diffBilin_sub_self (u v : H10 P.Omega) :
    P.diffBilin (u - v) (u - v) =
      P.diffBilin u u - 2 * P.diffBilin u v + P.diffBilin v v := by
  have h1 : P.diffBilin (u - v) (u - v) =
      P.diffBilin u u - P.diffBilin u v - P.diffBilin v u + P.diffBilin v v := by
    rw [P.diffBilin_sub_left, P.diffBilin_sub_right, P.diffBilin_sub_right]
    ring
  rw [h1, P.diffBilin_comm v u]
  ring

theorem diffBilin_add_smul_self (t : ℝ) (u v : H10 P.Omega) :
    P.diffBilin (u + t • v) (u + t • v) =
      P.diffBilin u u + 2 * t * P.diffBilin u v + t ^ 2 * P.diffBilin v v := by
  rw [P.diffBilin_add_self, P.diffBilin_smul_right, P.diffBilin_smul_left,
    P.diffBilin_smul_right]
  ring

/-- Global convection-diffusion bilinear form `A(u, v) = a(u, v) + ∫_Ω (β · ∇u) v`
(Section 2, ). -/
def convDiffBilin (u v : H10 P.Omega) : ℝ :=
  TauCeti.PDE.energyFormH1 P.diffMatrix P.beta 0
    (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

/-- Continuous convection-diffusion bilinear form `A : H¹₀(Ω) →L[ℝ] H¹₀(Ω) →L[ℝ] ℝ`. -/
def convDiffBilinL : H10 P.Omega →L[ℝ] H10 P.Omega →L[ℝ] ℝ :=
  TauCeti.PDE.energyFormH1L0 P.memLp_convDiffIntegrand

@[simp]
theorem convDiffBilinL_apply (u v : H10 P.Omega) :
    P.convDiffBilinL u v = P.convDiffBilin u v :=
  TauCeti.PDE.energyFormH1L0_apply P.memLp_convDiffIntegrand u v

theorem convDiffBilin_sub_left (u v w : H10 P.Omega) :
    P.convDiffBilin (u - v) w = P.convDiffBilin u w - P.convDiffBilin v w := by
  simp only [convDiffBilin, Submodule.coe_sub]
  exact TauCeti.PDE.energyFormH1_sub_left P.memLp_convDiffIntegrand
    (u : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2)
    (v : TauCeti.W1p volume P.Omega 2)

theorem convDiffBilin_add_left (u v w : H10 P.Omega) :
    P.convDiffBilin (u + v) w = P.convDiffBilin u w + P.convDiffBilin v w := by
  simp only [convDiffBilin, AddMemClass.coe_add]
  exact TauCeti.PDE.energyFormH1_add_left P.memLp_convDiffIntegrand
    (u : TauCeti.W1p volume P.Omega 2) (w : TauCeti.W1p volume P.Omega 2)
    (v : TauCeti.W1p volume P.Omega 2)

theorem convDiffBilin_add_right (u v w : H10 P.Omega) :
    P.convDiffBilin u (v + w) = P.convDiffBilin u v + P.convDiffBilin u w := by
  simp only [convDiffBilin, AddMemClass.coe_add]
  exact TauCeti.PDE.energyFormH1_add_right P.memLp_convDiffIntegrand
    (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)
    (w : TauCeti.W1p volume P.Omega 2)

theorem convDiffBilin_smul_left (c : ℝ) (u v : H10 P.Omega) :
    P.convDiffBilin (c • u) v = c * P.convDiffBilin u v := by
  simp only [convDiffBilin, Submodule.coe_smul]
  exact TauCeti.PDE.energyFormH1_smul_left P.diffMatrix P.beta 0 c
    (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

/-- Decomposition `A(u, v) = a(u, v) + ∫_Ω (β · ∇u) v`. -/
theorem convDiffBilin_eq_diffBilin_add (u v : H10 P.Omega) :
    P.convDiffBilin u v =
      P.diffBilin u v +
        ∫ x in P.Omega,
          (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
            TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x := by
  have hsub := TauCeti.PDE.energyFormH1_sub P.memLp_convDiffIntegrand P.memLp_diffIntegrand
    (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)
  have hdiff :
      TauCeti.PDE.energyFormH1 (P.diffMatrix - P.diffMatrix)
          (P.beta - fun _ ↦ 0) ((fun _ ↦ (0 : ℝ)) - fun _ ↦ 0)
          (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2) =
        ∫ x in P.Omega,
          (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
            TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x := by
    rw [TauCeti.PDE.energyFormH1_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply,
      TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply,
      TauCeti.PDE.massForm_apply, Pi.sub_apply, sub_self,
      Matrix.zero_mulVec, dotProduct_zero, zero_mul, add_zero, sub_zero]
    rw [zero_add, real_inner_comm]
    rfl
  rw [convDiffBilin, diffBilin]
  change TauCeti.PDE.energyFormH1 P.diffMatrix P.beta (fun _ ↦ 0) _ _ =
    TauCeti.PDE.energyFormH1 P.diffMatrix (fun _ ↦ 0) (fun _ ↦ 0) _ _ + _
  linarith [hsub, hdiff]

/-- Skew-symmetry of the divergence-free convection term on test functions:
`∫_Ω (β · ∇φ) φ = 0` for `φ ∈ C_c^∞(Ω)`. -/
theorem integral_beta_dot_grad_testFunction_self (φ : 𝓓(P.Omega, ℝ)) :
    ∫ x in P.Omega,
      ⟪P.beta x, _root_.gradient (φ : Domain2D → ℝ) x⟫_ℝ * (φ : Domain2D → ℝ) x = 0 := by
  have hφ2_smooth :
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun x ↦ (φ : Domain2D → ℝ) x * (φ : Domain2D → ℝ) x) :=
    φ.contDiff.mul φ.contDiff
  have hφ2_supp : HasCompactSupport (fun x ↦ (φ : Domain2D → ℝ) x * (φ : Domain2D → ℝ) x) :=
    φ.hasCompactSupport.mul_left
  have hφ2_tsupp :
      tsupport (fun x ↦ (φ : Domain2D → ℝ) x * (φ : Domain2D → ℝ) x) ⊆ (P.Omega : Set Domain2D) :=
    fun _ hx ↦ φ.tsupport_subset (tsupport_mul_subset_left hx)
  let ψ : 𝓓(P.Omega, ℝ) :=
    ⟨fun x ↦ (φ : Domain2D → ℝ) x * (φ : Domain2D → ℝ) x, hφ2_smooth, hφ2_supp, hφ2_tsupp⟩
  have h0 := P.hbeta_div_free ψ
  have hgrad : ∀ x : Domain2D,
      _root_.gradient (ψ : Domain2D → ℝ) x =
        (2 * (φ : Domain2D → ℝ) x) • _root_.gradient (φ : Domain2D → ℝ) x := by
    intro x
    have hf : HasFDerivAt (φ : Domain2D → ℝ) (fderiv ℝ (φ : Domain2D → ℝ) x) x :=
      (φ.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hprod := hf.mul hf
    have hfd : fderiv ℝ (ψ : Domain2D → ℝ) x =
        (φ : Domain2D → ℝ) x • fderiv ℝ (φ : Domain2D → ℝ) x +
          (φ : Domain2D → ℝ) x • fderiv ℝ (φ : Domain2D → ℝ) x := hprod.fderiv
    simp only [_root_.gradient, hfd, map_add, map_smul]
    module
  have hrew : (∫ x in P.Omega, ⟪P.beta x, _root_.gradient (ψ : Domain2D → ℝ) x⟫_ℝ) =
      2 * ∫ x in P.Omega,
        ⟪P.beta x, _root_.gradient (φ : Domain2D → ℝ) x⟫_ℝ * (φ : Domain2D → ℝ) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hgrad x, inner_smul_right]
    ring
  linarith

/-- Skew-symmetry of the divergence-free convection term on `H¹₀(Ω)`:
`∫_Ω (β · ∇v) v = 0` for all `v ∈ H¹₀(Ω)`. -/
theorem integral_beta_dot_grad_mul_self_eq_zero (v : H10 P.Omega) :
    ∫ x in P.Omega,
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0 := by
  let Q : H10 P.Omega → ℝ := fun w ↦ P.convDiffBilinL w w - P.diffBilinL w w
  have hQ_cont : Continuous Q := by
    have h1 : Continuous fun w : H10 P.Omega ↦ P.convDiffBilinL w w :=
      P.convDiffBilinL.continuous₂.comp (continuous_id.prodMk continuous_id)
    have h2 : Continuous fun w : H10 P.Omega ↦ P.diffBilinL w w :=
      P.diffBilinL.continuous₂.comp (continuous_id.prodMk continuous_id)
    exact h1.sub h2
  have hQ_eq : ∀ w : H10 P.Omega,
      Q w = ∫ x in P.Omega,
        (P.beta x ⬝ᵥ TauCeti.W1p.gradient (w : TauCeti.W1p volume P.Omega 2) x) *
          TauCeti.W1p.value (w : TauCeti.W1p volume P.Omega 2) x := by
    intro w
    simp only [Q, convDiffBilinL_apply, diffBilinL_apply, convDiffBilin_eq_diffBilin_add]
    ring
  rw [← hQ_eq v]
  let S : Set (TauCeti.W1p volume P.Omega 2) :=
    {u | ∃ hu : u ∈ TauCeti.w1p0Submodule volume P.Omega 2, Q ⟨u, hu⟩ = 0}
  have hS_closed : IsClosed S := by
    have hsub : IsClosed ((TauCeti.w1p0Submodule volume P.Omega 2 :
        Set (TauCeti.W1p volume P.Omega 2))) :=
      (TauCeti.w1p0Submodule volume P.Omega 2).isClosed
    have hpre : IsClosed {w : H10 P.Omega | Q w = 0} := isClosed_singleton.preimage hQ_cont
    have heq : S = Subtype.val '' {w : H10 P.Omega | Q w = 0} := by
      ext u
      simp only [S, Set.mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨hu, hq⟩
        exact ⟨⟨u, hu⟩, hq, rfl⟩
      · rintro ⟨⟨w, hw⟩, hq, rfl⟩
        exact ⟨hw, hq⟩
    rw [heq]
    exact hsub.isClosedMap_subtype_val _ hpre
  have hS_test : ∀ φ : 𝓓(P.Omega, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume P.Omega 2 φ ∈ S := by
    intro φ
    refine ⟨TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule φ, ?_⟩
    rw [hQ_eq]
    have hval := TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := P.Omega) (p := 2) φ
    have hgrad : TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume P.Omega 2 φ) =ᵐ[
        volume.restrict P.Omega] _root_.gradient (φ : Domain2D → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
    calc
      ∫ x in P.Omega,
          (P.beta x ⬝ᵥ TauCeti.W1p.gradient
            (TauCeti.W1p.ofTestFunctionₗ volume P.Omega 2 φ) x) *
            TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume P.Omega 2 φ) x
        = ∫ x in P.Omega,
            ⟪P.beta x, _root_.gradient (φ : Domain2D → ℝ) x⟫_ℝ * (φ : Domain2D → ℝ) x := by
          refine integral_congr_ae ?_
          filter_upwards [hval, hgrad] with x hvx hgx
          rw [hvx, hgx, real_inner_comm]
          rfl
      _ = 0 := P.integral_beta_dot_grad_testFunction_self φ
  have hv_mem := TauCeti.w1p0Submodule_subset_of_isClosed hS_closed hS_test v.2
  rcases hv_mem with ⟨_, hq⟩
  exact hq

/-- Energy equality `A(v, v) = a(v, v)` for all `v ∈ H¹₀(Ω)` by incompressibility `∇ · β = 0`. -/
theorem convDiffBilin_self_eq_diffBilin (v : H10 P.Omega) :
    P.convDiffBilin v v = P.diffBilin v v := by
  rw [convDiffBilin_eq_diffBilin_add, P.integral_beta_dot_grad_mul_self_eq_zero v, add_zero]

/-- Antisymmetry `∫_Ω (β · ∇u) v = - ∫_Ω (β · ∇v) u` on `H¹₀(Ω)` by polarization. -/
theorem integral_beta_dot_grad_skew (u v : H10 P.Omega) :
    (∫ x in P.Omega,
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x) =
    -(∫ x in P.Omega,
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) x) := by
  have hsum := P.integral_beta_dot_grad_mul_self_eq_zero (u + v)
  have hu := P.integral_beta_dot_grad_mul_self_eq_zero u
  have hv := P.integral_beta_dot_grad_mul_self_eq_zero v
  have hlin : (∫ x in P.Omega,
      (P.beta x ⬝ᵥ TauCeti.W1p.gradient ((u + v : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x) *
        TauCeti.W1p.value ((u + v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) x) =
      (∫ x in P.Omega,
        (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
          TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) x) +
      (∫ x in P.Omega,
        (P.beta x ⬝ᵥ TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x) *
          TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x) +
      (∫ x in P.Omega,
        (P.beta x ⬝ᵥ TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x) *
          TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) x) +
      (∫ x in P.Omega,
        (P.beta x ⬝ᵥ TauCeti.W1p.gradient (v : TauCeti.W1p volume P.Omega 2) x) *
          TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x) := by
    have hA1 : P.convDiffBilin (u + v) (u + v) =
        P.convDiffBilin u u + P.convDiffBilin u v + P.convDiffBilin v u + P.convDiffBilin v v := by
      simp only [← convDiffBilinL_apply, map_add, add_apply]
      ring
    have ha1 : P.diffBilin (u + v) (u + v) =
        P.diffBilin u u + P.diffBilin u v + P.diffBilin v u + P.diffBilin v v := by
      simp only [← diffBilinL_apply, map_add, add_apply]
      ring
    simp only [convDiffBilin_eq_diffBilin_add] at hA1
    linarith
  linarith

/-- Lower bound `κ₀ ‖∇u‖_{L²(Ω)}² ≤ a(u, u)` for all `u ∈ H¹₀(Ω)`. -/
theorem kappa0_mul_norm_gradient_sq_le_diffBilin (u : H10 P.Omega) :
    P.kappa0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2)‖ ^ 2 ≤
      P.diffBilin u u := by
  rw [diffBilin_eq_integral,
    ← TauCeti.PDE.integral_norm_jetField_snd_sq_eq_norm_gradient_sq
      (u : TauCeti.W1p volume P.Omega 2),
    ← integral_const_mul]
  refine integral_mono_ae (Integrable.const_mul
    (TauCeti.PDE.integrable_norm_jetField_snd_sq _) _) ?_ ?_
  · have hint := TauCeti.PDE.integrable_energyIntegrand_jetField P.memLp_diffIntegrand
      (u : TauCeti.W1p volume P.Omega 2) (u : TauCeti.W1p volume P.Omega 2)
    refine hint.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply, diffMatrix_apply,
      TauCeti.PDE.matrixBilinearForm_apply, TauCeti.PDE.driftForm_apply, TauCeti.PDE.massForm_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, inner_zero_left,
      zero_mul, add_zero]
  · filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet] with x hxO
    have hx := P.hkappa_bounds x hxO
    simp only [TauCeti.PDE.jetField_apply]
    have hdot : TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x ⬝ᵥ
        TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x =
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      rfl
    rw [hdot]
    exact mul_le_mul_of_nonneg_right hx.1 (sq_nonneg _)

/-- Coercivity lower bound `(κ₀ / (1 + C_P²)) ‖u‖_{H¹}² ≤ a(u, u)` on `H¹₀(Ω)`. -/
theorem coercive_const_mul_norm_sq_le_diffBilin (u : H10 P.Omega) :
    (P.kappa0 / (1 + P.poincareConst ^ 2)) * ‖u‖ ^ 2 ≤ P.diffBilin u u := by
  have hden : 0 < 1 + P.poincareConst ^ 2 := by positivity
  have hnorm : ‖u‖ ^ 2 ≤ (1 + P.poincareConst ^ 2) *
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2)‖ ^ 2 := by
    have hjet : ‖u‖ ^ 2 =
        ‖TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2)‖ ^ 2 +
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2)‖ ^ 2 :=
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (u : TauCeti.W1p volume P.Omega 2)
    have hp := P.hpoincare u
    have hp2 : ‖TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2)‖ ^ 2 ≤
        P.poincareConst ^ 2 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2)‖ ^ 2 := by
      nlinarith [norm_nonneg (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2)),
        norm_nonneg (TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2)), P.hpoincare_pos]
    linarith
  calc
    (P.kappa0 / (1 + P.poincareConst ^ 2)) * ‖u‖ ^ 2
      ≤ (P.kappa0 / (1 + P.poincareConst ^ 2)) *
          ((1 + P.poincareConst ^ 2) *
            ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2)‖ ^ 2) := by
        gcongr
        exact div_nonneg P.kappa0_pos.le hden.le
    _ = P.kappa0 * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2)‖ ^ 2 := by
        field_simp [hden.ne']
    _ ≤ P.diffBilin u u := P.kappa0_mul_norm_gradient_sq_le_diffBilin u

section WeakSolution

attribute [local instance] TauCeti.W1p0.instInnerProductSpace

/-- Coercivity of the pure-diffusion bilinear form `a` on `H¹₀(Ω)`. -/
theorem isCoercive_diffBilinL : IsCoercive P.diffBilinL := by
  refine ⟨P.kappa0 / (1 + P.poincareConst ^ 2), ?_, fun u ↦ ?_⟩
  · exact div_pos P.kappa0_pos (by positivity)
  · rw [diffBilinL_apply]
    simpa only [sq, mul_assoc] using P.coercive_const_mul_norm_sq_le_diffBilin u

/-- Coercivity of the convection-diffusion bilinear form `A` on `H¹₀(Ω)`. -/
theorem isCoercive_convDiffBilinL : IsCoercive P.convDiffBilinL := by
  refine ⟨P.kappa0 / (1 + P.poincareConst ^ 2), ?_, fun u ↦ ?_⟩
  · exact div_pos P.kappa0_pos (by positivity)
  · rw [convDiffBilinL_apply, P.convDiffBilin_self_eq_diffBilin]
    simpa only [sq, mul_assoc] using P.coercive_const_mul_norm_sq_le_diffBilin u

/-- Unique weak solution `u ∈ H¹₀(Ω)` to the convection-diffusion problem (2.1)
 for `f ∈ L²(Ω)`. -/
def weakSolution (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : H10 P.Omega :=
  TauCeti.PDE.weakSolutionDirichlet P.memLp_convDiffIntegrand P.isCoercive_convDiffBilinL f

/-- Weak variational identity `A(u, v) = (f, v)` for all `v ∈ H¹₀(Ω)`. -/
theorem weakSolution_spec (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (v : H10 P.Omega) :
    P.convDiffBilin (P.weakSolution f) v =
      ∫ x in P.Omega, f x * TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x := by
  have h := TauCeti.PDE.isWeakSolutionDirichlet_weakSolutionDirichlet
    P.memLp_convDiffIntegrand P.isCoercive_convDiffBilinL f
  exact (TauCeti.PDE.isWeakSolutionDirichlet_iff f _).mp h v

end WeakSolution

/-- Continuous linear functional `v ↦ ∫_Ω f v` on `H¹₀(Ω)` for `f ∈ L²(Ω)`. -/
def rhsFunctional (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    StrongDual ℝ (H10 P.Omega) :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) f).comp
    TauCeti.W1p0.valueL

@[simp]
theorem rhsFunctional_apply (f : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (v : H10 P.Omega) :
    P.rhsFunctional f v =
      ∫ x in P.Omega, f x * TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x := by
  simp only [rhsFunctional, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    L2.inner_def, TauCeti.W1p0.valueL_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Global energy norm `‖u‖_a = (∫_Ω κ |∇u|²)^{1/2}` (Section 4). -/
def energyNorm (u : H10 P.Omega) : ℝ :=
  Real.sqrt (P.diffBilin u u)

theorem energyNorm_def (u : H10 P.Omega) : P.energyNorm u = Real.sqrt (P.diffBilin u u) := by rfl

/-- Subdomain energy norm `‖u‖_{a(U)} = (∫_U κ |∇u|²)^{1/2}` for `U ≤ Ω` (Section 4). -/
def localEnergyNorm (U : Opens Domain2D) (u : H10 P.Omega) : ℝ :=
  Real.sqrt (∫ x in U,
    P.kappa x * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2)

theorem diffBilin_self_nonneg (u : H10 P.Omega) : 0 ≤ P.diffBilin u u := by
  rw [← diffBilinL_apply]
  exact P.isCoercive_diffBilinL.apply_self_nonneg u

theorem energyNorm_nonneg (u : H10 P.Omega) : 0 ≤ P.energyNorm u :=
  Real.sqrt_nonneg _

theorem energyNorm_sq (u : H10 P.Omega) : P.energyNorm u ^ 2 = P.diffBilin u u :=
  Real.sq_sqrt (P.diffBilin_self_nonneg u)

theorem localEnergyNorm_nonneg (U : Opens Domain2D) (u : H10 P.Omega) :
    0 ≤ P.localEnergyNorm U u :=
  Real.sqrt_nonneg _

theorem localEnergyNorm_sq {U : Opens Domain2D} (hU : U ≤ P.Omega) (u : H10 P.Omega) :
    P.localEnergyNorm U u ^ 2 =
      ∫ x in U, P.kappa x * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x‖ ^ 2 := by
  refine Real.sq_sqrt (integral_nonneg_of_ae ?_)
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hxU
  have hx := P.hkappa_bounds x (hU hxU)
  exact mul_nonneg (le_trans P.kappa0_pos.le hx.1) (sq_nonneg _)

/-- Cauchy-Schwarz inequality `|a(u, v)| ≤ ‖u‖_a ‖v‖_a`. -/
theorem abs_diffBilin_le_energyNorm (u v : H10 P.Omega) :
    |P.diffBilin u v| ≤ P.energyNorm u * P.energyNorm v := by
  have h1 : ∀ t : ℝ, 0 ≤ P.diffBilin (u + t • v) (u + t • v) :=
    fun t ↦ P.diffBilin_self_nonneg (u + t • v)
  have hexp : ∀ t : ℝ,
      P.diffBilin (u + t • v) (u + t • v) =
        P.diffBilin u u + 2 * t * P.diffBilin u v + t ^ 2 * P.diffBilin v v := by
    intro t
    have hbilin : P.diffBilin (u + t • v) (u + t • v) =
        P.diffBilin u u + t * P.diffBilin u v +
          t * P.diffBilin v u + t * (t * P.diffBilin v v) := by
      simp only [← diffBilinL_apply, map_add, map_smul, add_apply,
        smul_apply, smul_eq_mul]
      ring
    rw [hbilin, P.diffBilin_comm v u]
    ring
  have hdisc : P.diffBilin u v ^ 2 ≤ P.diffBilin u u * P.diffBilin v v := by
    by_cases hv : P.diffBilin v v = 0
    · by_contra hne
      push Not at hne
      have hne0 : P.diffBilin u v ≠ 0 := by
        intro h0
        rw [h0, sq, zero_mul, hv, mul_zero] at hne
        exact lt_irrefl 0 hne
      have hneg := h1 (-(P.diffBilin u u + 1) / (2 * P.diffBilin u v))
      rw [hexp, hv, mul_zero, add_zero] at hneg
      have halg : P.diffBilin u u +
          2 * (-(P.diffBilin u u + 1) / (2 * P.diffBilin u v)) * P.diffBilin u v = -1 := by
        field_simp [hne0]
        ring
      linarith
    · have hv_pos : 0 < P.diffBilin v v :=
        lt_of_le_of_ne (P.diffBilin_self_nonneg v) (Ne.symm hv)
      have hmin := h1 (-P.diffBilin u v / P.diffBilin v v)
      rw [hexp] at hmin
      have halg : P.diffBilin v v * (P.diffBilin u u +
          2 * (-P.diffBilin u v / P.diffBilin v v) * P.diffBilin u v +
          (-P.diffBilin u v / P.diffBilin v v) ^ 2 * P.diffBilin v v) =
          P.diffBilin u u * P.diffBilin v v - P.diffBilin u v ^ 2 := by
        field_simp [hv_pos.ne']
        ring
      nlinarith
  have hsq : |P.diffBilin u v| ^ 2 ≤ (P.energyNorm u * P.energyNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, P.energyNorm_sq, P.energyNorm_sq]
    exact hdisc
  exact (abs_le_of_sq_le_sq' (by nlinarith [hsq])
    (mul_nonneg (P.energyNorm_nonneg u) (P.energyNorm_nonneg v))).2

/-- Triangle inequality `‖u + v‖_a ≤ ‖u‖_a + ‖v‖_a`. -/
theorem energyNorm_add_le (u v : H10 P.Omega) :
    P.energyNorm (u + v) ≤ P.energyNorm u + P.energyNorm v := by
  have hsq : P.energyNorm (u + v) ^ 2 ≤ (P.energyNorm u + P.energyNorm v) ^ 2 := by
    rw [P.energyNorm_sq]
    have hbilin : P.diffBilin (u + v) (u + v) =
        P.diffBilin u u + 2 * P.diffBilin u v + P.diffBilin v v := by
      have h1 : P.diffBilin (u + v) (u + v) =
          P.diffBilin u u + P.diffBilin u v + P.diffBilin v u + P.diffBilin v v := by
        simp only [← diffBilinL_apply, map_add, add_apply]
        ring
      rw [h1, P.diffBilin_comm v u]
      ring
    rw [hbilin, add_sq, P.energyNorm_sq, P.energyNorm_sq]
    linarith [le_abs_self (P.diffBilin u v), P.abs_diffBilin_le_energyNorm u v]
  nlinarith [P.energyNorm_nonneg (u + v), P.energyNorm_nonneg u, P.energyNorm_nonneg v]

theorem energyNorm_neg (u : H10 P.Omega) : P.energyNorm (-u) = P.energyNorm u := by
  have hneg : P.diffBilin (-u) (-u) = P.diffBilin u u := by
    rw [← P.diffBilinL_apply, map_neg, map_neg, neg_apply, neg_neg, P.diffBilinL_apply]
  rw [energyNorm, hneg]
  rfl

theorem energyNorm_sub_le (u v : H10 P.Omega) :
    P.energyNorm (u - v) ≤ P.energyNorm u + P.energyNorm v := by
  rw [sub_eq_add_neg, ← P.energyNorm_neg v]
  exact P.energyNorm_add_le u (-v)

theorem energyNorm_smul (c : ℝ) (u : H10 P.Omega) :
    P.energyNorm (c • u) = |c| * P.energyNorm u := by
  have hsmul : P.diffBilin (c • u) (c • u) = c ^ 2 * P.diffBilin u u := by
    rw [← P.diffBilinL_apply, map_smul, map_smul, smul_apply,
      smul_eq_mul, smul_eq_mul, P.diffBilinL_apply]
    ring
  rw [energyNorm, hsmul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rfl

/-- Zero-trace subspace `V_0(U) = {v ∈ H¹₀(Ω) | v = 0 a.e. on Ω \ U}` for `U ≤ Ω`. -/
def zeroTraceSubmodule (U : Opens Domain2D) : Submodule ℝ (H10 P.Omega) where
  carrier := {v : H10 P.Omega |
    ∀ᵐ x ∂volume.restrict P.Omega, x ∉ (U : Set Domain2D) →
      TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0}
  zero_mem' := by
    change ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D), x ∉ (U : Set Domain2D) →
      TauCeti.W1p.value ((0 : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) x = 0
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D))] with x hx _
    rw [ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
    exact hx
  add_mem' {u v} hu hv := by
    change ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D), x ∉ (U : Set Domain2D) →
      TauCeti.W1p.value ((u + v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) x = 0
    filter_upwards [hu, hv, Lp.coeFn_add
      (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2))
      (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2))] with x hux hvx hadd hxU
    rw [AddMemClass.coe_add, ← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, hadd, Pi.add_apply, hux hxU, hvx hxU, add_zero]
  smul_mem' c {u} hu := by
    change ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D), x ∉ (U : Set Domain2D) →
      TauCeti.W1p.value ((c • u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) x = 0
    filter_upwards [hu, Lp.coeFn_smul c
      (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2))] with x hux hsmul hxU
    rw [Submodule.coe_smul, ← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
      hsmul, Pi.smul_apply, hux hxU, smul_zero]

@[simp]
theorem mem_zeroTraceSubmodule_iff (U : Opens Domain2D) (v : H10 P.Omega) :
    v ∈ P.zeroTraceSubmodule U ↔
      ∀ᵐ x ∂volume.restrict P.Omega, x ∉ (U : Set Domain2D) →
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0 :=
  Iff.rfl

/-- Completeness of `V_0(U)` as a closed subspace of `H¹₀(Ω)`. -/
theorem isClosed_zeroTraceSubmodule (U : Opens Domain2D) :
    IsClosed (P.zeroTraceSubmodule U : Set (H10 P.Omega)) := by
  have heq : (P.zeroTraceSubmodule U : Set (H10 P.Omega)) =
      ⋂ (h : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
        (_ : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D), x ∈ (U : Set Domain2D) → h x = 0),
        (fun v : H10 P.Omega ↦ ⟪TauCeti.W1p0.valueL v, h⟫_ℝ) ⁻¹' {0} := by
    ext v
    simp only [SetLike.mem_coe, zeroTraceSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
    constructor
    · intro hv h hh
      rw [L2.inner_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hv, hh] with x hvx hhx
      by_cases hxU : x ∈ (U : Set Domain2D)
      · simp [hhx hxU]
      · simp [TauCeti.W1p0.valueL_apply, hvx hxU]
    · intro hall
      let g := TauCeti.W1p0.valueL v
      have hg_mem : MemLp (Set.indicator (U : Set Domain2D)ᶜ (fun x ↦ g x)) 2
          (volume.restrict (P.Omega : Set Domain2D)) :=
        (Lp.memLp g).indicator U.isOpen.measurableSet.compl.nullMeasurableSet
      let h := hg_mem.toLp (Set.indicator (U : Set Domain2D)ᶜ (fun x ↦ g x))
      have hh_ae : h =ᵐ[volume.restrict (P.Omega : Set Domain2D)]
          Set.indicator (U : Set Domain2D)ᶜ (fun x ↦ g x) := hg_mem.coeFn_toLp
      have hhU : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
          x ∈ (U : Set Domain2D) → h x = 0 := by
        filter_upwards [hh_ae] with x hx hxU
        rw [hx, Set.indicator_of_notMem (by simp [hxU])]
      have hzero := hall h hhU
      rw [L2.inner_def] at hzero
      have hint_sq :
          ∫ x in (P.Omega : Set Domain2D),
            Set.indicator (U : Set Domain2D)ᶜ (fun y ↦ g y ^ 2) x = 0 := by
        rw [← hzero]
        refine integral_congr_ae ?_
        filter_upwards [hh_ae] with x hx
        rw [hx]
        by_cases hxU : x ∈ (U : Set Domain2D)
        · simp [hxU]
        · simp [hxU, sq, g, TauCeti.W1p0.valueL_apply]
      have hae_sq :
          (fun x ↦ Set.indicator (U : Set Domain2D)ᶜ (fun y ↦ g y ^ 2) x) =ᵐ[
            volume.restrict (P.Omega : Set Domain2D)] 0 := by
        refine (integral_eq_zero_iff_of_nonneg_ae ?_ ?_).mp hint_sq
        · exact Filter.Eventually.of_forall fun x ↦
            Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
        · exact (Lp.memLp g).integrable_sq.indicator U.isOpen.measurableSet.compl
      filter_upwards [hae_sq] with x hx hxU
      have h1 : Set.indicator (U : Set Domain2D)ᶜ (fun y ↦ g y ^ 2) x = 0 := hx
      rw [Set.indicator_of_mem (by simp [hxU])] at h1
      have hg0 : g x = 0 := sq_eq_zero_iff.mp h1
      simpa only [g, TauCeti.W1p0.valueL_apply] using hg0
  rw [heq]
  refine isClosed_iInter fun h ↦ isClosed_iInter fun _ ↦ isClosed_singleton.preimage ?_
  exact (continuous_id.inner continuous_const).comp TauCeti.W1p0.valueL.continuous

scoped instance completeSpace_zeroTraceSubmodule (U : Opens Domain2D) :
    CompleteSpace (P.zeroTraceSubmodule U) :=
  (P.isClosed_zeroTraceSubmodule U).completeSpace_coe

end ConvectionDiffusionPDE

/-- **Conforming coarse mesh and oversampling hierarchy** (Sections 2 and 4):
partition `𝒯_H` of `Ω` into `N` disjoint coarse blocks `K_i` of mesh size `H > 0`, nested
oversampling regions `K_{i,k}` built from coarse blocks, finite overlap bound `C_ov (k + 1)²`,
and smooth oversampling cutoff functions `χ_i^{M,m}`. -/
structure CoarseMeshHierarchy (P : ConvectionDiffusionPDE) where
  /-- Number of coarse elements `N ≥ 1`. -/
  numCoarse : ℕ
  /-- Nonemptiness of the coarse mesh. -/
  [hnumCoarse : NeZero numCoarse]
  /-- Coarse mesh size `H > 0`. -/
  meshSize : ℝ
  /-- Positivity of `H`. -/
  hmeshSize : 0 < meshSize
  /-- Coarse elements `K_i` (`1 ≤ i ≤ N`). -/
  cell : Fin numCoarse → Opens Domain2D
  /-- Each coarse element lies inside `Ω`. -/
  hcell_le : ∀ i, cell i ≤ P.Omega
  /-- Distinct coarse elements are pairwise disjoint. -/
  hcell_disjoint : Pairwise fun i j ↦ Disjoint (cell i : Set Domain2D) (cell j : Set Domain2D)
  /-- Coarse elements cover `Ω` up to measure zero. -/
  hcell_cover : volume ((P.Omega : Set Domain2D) \ ⋃ i, (cell i : Set Domain2D)) = 0
  /-- Oversampling region `K_{i,k}` enlarging `K_i` by `k` coarse grid layers. -/
  oversample : Fin numCoarse → ℕ → Opens Domain2D
  /-- Indices of coarse blocks constituting `K_{i,k}`. -/
  oversampleCells : Fin numCoarse → ℕ → Finset (Fin numCoarse)
  /-- `K_{i,0} = K_i`. -/
  hoversample_zero : ∀ i, oversample i 0 = cell i ∧ oversampleCells i 0 = {i}
  /-- Monotonicity `K_{i,m} ⊂ K_{i,M}` for `m ≤ M`. -/
  hoversample_mono : ∀ i {m M : ℕ}, m ≤ M →
    oversample i m ≤ oversample i M ∧ oversampleCells i m ⊆ oversampleCells i M
  /-- Every oversampling domain is contained in `Ω`. -/
  hoversample_le : ∀ i k, oversample i k ≤ P.Omega
  /-- Each `K_{i,k}` is covered up to null sets by `⋃_{m ∈ oversampleCells i k} K_m`. -/
  hoversample_union : ∀ i k,
    volume ((oversample i k : Set Domain2D) \
      ⋃ m ∈ oversampleCells i k, (cell m : Set Domain2D)) = 0 ∧
      ∀ m ∈ oversampleCells i k, cell m ≤ oversample i k
  /-- Finite-overlap constant `C_ov > 0` for `(k + 1)`-layer oversampling regions. -/
  overlapConst : ℝ
  /-- Positivity of `C_ov`. -/
  hoverlap_pos : 0 < overlapConst
  /-- Every coarse block lies in at most `C_ov (k + 1)²` regions `K_{i,k+1}`. -/
  hoverlap_card : ∀ (k : ℕ) (m : Fin numCoarse),
    ((Finset.univ.filter fun i : Fin numCoarse ↦ m ∈ oversampleCells i (k + 1)).card : ℝ) ≤
      overlapConst * ((k : ℝ) + 1) ^ 2
  /-- Gradient bound constant `C_χ > 0` for coarse cutoff functions. -/
  cutoffGradConst : ℝ
  /-- Positivity of `C_χ`. -/
  hcutoffGrad_pos : 0 < cutoffGradConst
  /-- Smooth cutoff function `χ_i^{M,m}` (`m < M`, eqs. (4.6)–(4.7)). -/
  cutoff : Fin numCoarse → (M m : ℕ) → m < M → Domain2D → ℝ
  /-- Smoothness of `χ_i^{M,m}`. -/
  hcutoff_smooth : ∀ i M m (h : m < M), ContDiff ℝ (↑(⊤ : ℕ∞)) (cutoff i M m h)
  /-- Range `0 ≤ χ_i^{M,m} ≤ 1`. -/
  hcutoff_bounds : ∀ i M m (h : m < M) x, 0 ≤ cutoff i M m h x ∧ cutoff i M m h x ≤ 1
  /-- `χ_i^{M,m} = 1` on `K_{i,m}`. -/
  hcutoff_one : ∀ i M m (h : m < M), ∀ x ∈ (oversample i m : Set Domain2D), cutoff i M m h x = 1
  /-- `χ_i^{M,m} = 0` on `Ω \ K_{i,M}`. -/
  hcutoff_zero : ∀ i M m (h : m < M), ∀ x ∈ (P.Omega : Set Domain2D),
    x ∉ (oversample i M : Set Domain2D) → cutoff i M m h x = 0
  /-- Gradient bound `‖∇ χ_i^{M,m}(x)‖ ≤ C_χ H⁻¹` on `Ω`. -/
  hcutoff_grad : ∀ i M m (h : m < M), ∀ x ∈ (P.Omega : Set Domain2D),
    ‖_root_.gradient (cutoff i M m h) x‖ ≤ cutoffGradConst * meshSize⁻¹

namespace CoarseMeshHierarchy

variable {P : ConvectionDiffusionPDE} (G : CoarseMeshHierarchy P)

/-- Pointwise multiplication of `u ∈ H¹₀(Ω)` by a smooth cutoff `χ_i^{M,m}` in `H¹₀(Ω)`. -/
def cutoffMul (i : Fin G.numCoarse) (M m : ℕ) (h : m < M) (u : H10 P.Omega) : H10 P.Omega :=
  ⟨TauCeti.W1p.contDiffSMul (G.cutoff i M m h) (G.hcutoff_smooth i M m h)
    (M := max 1 (G.cutoffGradConst * G.meshSize⁻¹))
    (le_trans zero_le_one (le_max_left _ _))
    (fun x _ ↦ by
      rw [abs_of_nonneg (G.hcutoff_bounds i M m h x).1]
      exact le_trans (G.hcutoff_bounds i M m h x).2 (le_max_left _ _))
    (fun x hx ↦ le_trans (G.hcutoff_grad i M m h x hx) (le_max_right _ _))
    (u : TauCeti.W1p volume P.Omega 2),
    TauCeti.W1p.contDiffSMul_mem_w1p0Submodule (G.hcutoff_smooth i M m h)
      (le_trans zero_le_one (le_max_left _ _))
      (fun x _ ↦ by
        rw [abs_of_nonneg (G.hcutoff_bounds i M m h x).1]
        exact le_trans (G.hcutoff_bounds i M m h x).2 (le_max_left _ _))
      (fun x hx ↦ le_trans (G.hcutoff_grad i M m h x hx) (le_max_right _ _)) u.2⟩

theorem value_cutoffMul_ae (i : Fin G.numCoarse) (M m : ℕ) (h : m < M) (u : H10 P.Omega) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.value ((G.cutoffMul i M m h u : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x =
        G.cutoff i M m h x *
          TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) x := by
  filter_upwards [TauCeti.W1p.value_contDiffSMul_ae
    (G.hcutoff_smooth i M m h)
    (M := max 1 (G.cutoffGradConst * G.meshSize⁻¹))
    (le_trans zero_le_one (le_max_left _ _))
    (fun x _ ↦ by
      rw [abs_of_nonneg (G.hcutoff_bounds i M m h x).1]
      exact le_trans (G.hcutoff_bounds i M m h x).2 (le_max_left _ _))
    (fun x hx ↦ le_trans (G.hcutoff_grad i M m h x hx) (le_max_right _ _))
    (u : TauCeti.W1p volume P.Omega 2)] with x hx
  simpa only [cutoffMul, smul_eq_mul] using hx

theorem gradient_cutoffMul_ae (i : Fin G.numCoarse) (M m : ℕ) (h : m < M) (u : H10 P.Omega) :
    ∀ᵐ x ∂volume.restrict P.Omega,
      TauCeti.W1p.gradient ((G.cutoffMul i M m h u : H10 P.Omega) :
        TauCeti.W1p volume P.Omega 2) x =
        G.cutoff i M m h x •
          TauCeti.W1p.gradient (u : TauCeti.W1p volume P.Omega 2) x +
          TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) x •
            _root_.gradient (G.cutoff i M m h) x :=
  TauCeti.W1p.gradient_contDiffSMul_ae (G.hcutoff_smooth i M m h)
    (M := max 1 (G.cutoffGradConst * G.meshSize⁻¹))
    (le_trans zero_le_one (le_max_left _ _))
    (fun x _ ↦ by
      rw [abs_of_nonneg (G.hcutoff_bounds i M m h x).1]
      exact le_trans (G.hcutoff_bounds i M m h x).2 (le_max_left _ _))
    (fun x hx ↦ le_trans (G.hcutoff_grad i M m h x hx) (le_max_right _ _))
    (u : TauCeti.W1p volume P.Omega 2)

theorem cutoffMul_mem_zeroTraceSubmodule (i : Fin G.numCoarse) (M m : ℕ) (h : m < M)
    (u : H10 P.Omega) :
    G.cutoffMul i M m h u ∈ P.zeroTraceSubmodule (G.oversample i M) := by
  filter_upwards [G.value_cutoffMul_ae i M m h u,
    ae_restrict_mem P.Omega.isOpen.measurableSet] with x hx hxO hxM
  rw [hx, G.hcutoff_zero i M m h x hxO hxM, zero_mul]

/-- Local restriction space `V(K_i) = H¹₀(Ω)|_{K_i}` (Section 3). -/
def localSpace (i : Fin G.numCoarse) : Submodule ℝ (TauCeti.W1p volume (G.cell i) 2) :=
  LinearMap.range
    ((TauCeti.W1p.restrictL (mu := volume) (p := 2) (G.hcell_le i)).toLinearMap.comp
      (TauCeti.w1p0Submodule volume P.Omega 2).toSubmodule.subtype)

theorem restrictL_mem_localSpace (i : Fin G.numCoarse) (v : H10 P.Omega) :
    TauCeti.W1p.restrictL (mu := volume) (p := 2) (G.hcell_le i)
      (v : TauCeti.W1p volume P.Omega 2) ∈ G.localSpace i :=
  ⟨v, rfl⟩

theorem mem_localSpace_iff (i : Fin G.numCoarse) (u : TauCeti.W1p volume (G.cell i) 2) :
    u ∈ G.localSpace i ↔ ∃ v : H10 P.Omega,
      TauCeti.W1p.restrictL (mu := volume) (p := 2) (G.hcell_le i)
        (v : TauCeti.W1p volume P.Omega 2) = u :=
  Iff.rfl

end CoarseMeshHierarchy

/-- **Local spectral problem and auxiliary multiscale spaces** (Section 3,
, ):
on each coarse block `K_i`, the first `l_i` `s_i`-orthogonal eigenfunctions `φ_j^{(i)} ∈ V(K_i)` of
`a_i(φ_j^{(i)}, v) = λ_j^{(i)} s_i(φ_j^{(i)}, v)` span `V_aux^{(i)}`, with spectral gap
`Λ = min_i λ_{l_i+1}^{(i)} > 0` and element bubble functions `B_i` satisfying the inf-sup
constant bound `C_π > 0`. -/
structure LocalSpectralSystem (P : ConvectionDiffusionPDE) (G : CoarseMeshHierarchy P) where
  /-- Number of auxiliary eigenfunctions `l_i ≥ 1` on each coarse block `K_i`. -/
  numModes : Fin G.numCoarse → ℕ
  /-- At least one auxiliary mode per coarse block. -/
  hnumModes_pos : ∀ i, 0 < numModes i
  /-- Local eigenvalues `λ_j^{(i)} ≥ 0` (`1 ≤ j ≤ l_i`). -/
  eigenval : (i : Fin G.numCoarse) → Fin (numModes i) → ℝ
  /-- Nonnegativity of local eigenvalues. -/
  heigenval_nonneg : ∀ i j, 0 ≤ eigenval i j
  /-- Local eigenfunctions `φ_j^{(i)} ∈ H¹(K_i)`. -/
  eigenfun : (i : Fin G.numCoarse) → Fin (numModes i) → TauCeti.W1p volume (G.cell i) 2
  /-- Each `φ_j^{(i)}` lies in `V(K_i) = H¹₀(Ω)|_{K_i}`. -/
  heigenfun_mem : ∀ i j, eigenfun i j ∈ G.localSpace i
  /-- Local spectral equation (3.1): `a_i(φ_j^{(i)}, v) = λ_j^{(i)} s_i(φ_j^{(i)}, v)`
  for all `v ∈ V(K_i)`. -/
  heigen_eq : ∀ i j (v : TauCeti.W1p volume (G.cell i) 2), v ∈ G.localSpace i →
    (∫ x in G.cell i, P.kappa x *
      (TauCeti.W1p.gradient (eigenfun i j) x ⬝ᵥ TauCeti.W1p.gradient v x)) =
    eigenval i j *
      (∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value (eigenfun i j) x * TauCeti.W1p.value v x)
  /-- Mutual `s_i`-orthogonality of `φ_j^{(i)}` on `K_i`. -/
  heigenfun_orth : ∀ i {j j' : Fin (numModes i)}, j ≠ j' →
    (∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
      TauCeti.W1p.value (eigenfun i j) x * TauCeti.W1p.value (eigenfun i j') x) = 0
  /-- Positivity of `s_i(φ_j^{(i)}, φ_j^{(i)})`. -/
  heigenfun_norm_pos : ∀ i (j : Fin (numModes i)),
    0 < ∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
      TauCeti.W1p.value (eigenfun i j) x ^ 2
  /-- Spectral truncation bound `Λ = min_{1 ≤ i ≤ N} λ_{l_i+1}^{(i)} > 0`. -/
  spectralGap : ℝ
  /-- Positivity of `Λ`. -/
  hspectralGap_pos : 0 < spectralGap
  /-- Courant–Fischer spectral bound on `ker π_i`: for `w ∈ V(K_i)` with
  `s_i(w, φ_j^{(i)}) = 0` for all `j ≤ l_i`, we have `Λ s_i(w, w) ≤ a_i(w, w)`. -/
  hspectral_bound : ∀ (i : Fin G.numCoarse) (w : TauCeti.W1p volume (G.cell i) 2),
    w ∈ G.localSpace i →
    (∀ j : Fin (numModes i),
      (∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value w x * TauCeti.W1p.value (eigenfun i j) x) = 0) →
    spectralGap *
      (∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value w x ^ 2) ≤
      (∫ x in G.cell i, P.kappa x * ‖TauCeti.W1p.gradient w x‖ ^ 2)
  /-- Element bubble function `B_i` on `K_i` (Section 4, ). -/
  bubble : Fin G.numCoarse → Domain2D → ℝ
  /-- Bubble gradient bound constant `C_B > 0`. -/
  bubbleGradConst : ℝ
  /-- Positivity of `C_B`. -/
  hbubbleGrad_pos : 0 < bubbleGradConst
  /-- Bubble positivity constant `C_π > 0` (`C_π ≥ 1`). -/
  bubbleInfSupConst : ℝ
  /-- Lower bound `1 ≤ C_π`. -/
  hbubbleInfSup_ge_one : 1 ≤ bubbleInfSupConst
  /-- Smoothness of `B_i`. -/
  hbubble_smooth : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (bubble i)
  /-- Range `0 ≤ B_i ≤ 1`. -/
  hbubble_bounds : ∀ i x, 0 ≤ bubble i x ∧ bubble i x ≤ 1
  /-- `B_i = 0` outside `K_i`. -/
  hbubble_zero : ∀ i, ∀ x ∉ (G.cell i : Set Domain2D), bubble i x = 0
  /-- Compact support of `B_i` inside `K_i`. -/
  hbubble_tsupport : ∀ i,
    IsCompact (tsupport (bubble i)) ∧ tsupport (bubble i) ⊆ (G.cell i : Set Domain2D)
  /-- Gradient bound `‖∇ B_i(x)‖ ≤ C_B H⁻¹` on `Ω`. -/
  hbubble_grad : ∀ i, ∀ x ∈ (P.Omega : Set Domain2D),
    ‖_root_.gradient (bubble i) x‖ ≤ bubbleGradConst * G.meshSize⁻¹
  /-- Bubble coercivity inequality (4.2):
  `∫_{K_i} |β|² μ² ≤ C_π ∫_{K_i} |β|² B_i μ²` for `μ ∈ V_aux^{(i)}`. -/
  hbubble_coercive : ∀ (i : Fin G.numCoarse) (c : Fin (numModes i) → ℝ),
    (∫ x in G.cell i, ‖P.beta x‖ ^ 2 *
      (∑ j, c j * TauCeti.W1p.value (eigenfun i j) x) ^ 2) ≤
    bubbleInfSupConst *
      (∫ x in G.cell i, ‖P.beta x‖ ^ 2 * bubble i x *
        (∑ j, c j * TauCeti.W1p.value (eigenfun i j) x) ^ 2)

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P}

/-- Zero-extension of the local spectral eigenfunction `φ_j^{(i)} ∈ V(K_i)` to `L²(Ω)`. -/
def eigenfunL2 (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (j : Fin (S.numModes i)) : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
  TauCeti.extendByZeroLpₗᵢ ℝ volume (G.cell i).isOpen.measurableSet.nullMeasurableSet
    (G.hcell_le i) (TauCeti.W1p.value (S.eigenfun i j))

theorem coeFn_eigenfunL2_restrict (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (j : Fin (S.numModes i)) :
    (S.eigenfunL2 i j : Domain2D → ℝ) =ᵐ[volume.restrict (G.cell i : Set Domain2D)]
      (TauCeti.W1p.value (S.eigenfun i j) : Domain2D → ℝ) :=
  TauCeti.coeFn_extendByZeroLpₗᵢ_restrict ℝ
    (G.cell i).isOpen.measurableSet.nullMeasurableSet
    (G.hcell_le i) (TauCeti.W1p.value (S.eigenfun i j))

theorem eigenfunL2_ae_eq_zero_of_notMem (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (j : Fin (S.numModes i)) :
    ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
      x ∉ (G.cell i : Set Domain2D) → S.eigenfunL2 i j x = 0 :=
  TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem ℝ
    (G.cell i).isOpen.measurableSet.nullMeasurableSet
    (G.hcell_le i) (TauCeti.W1p.value (S.eigenfun i j))

/-- Local weighted bilinear form `s_i(u, v) = ∫_{K_i} H⁻² κ |β|² u v` on `L²(Ω)`. -/
def localSBilin (_ : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : ℝ :=
  ∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x * v x

/-- Local energy bilinear form `a_i(u, v) = ∫_{K_i} κ ∇u · ∇v` on `H¹(Ω)`. -/
def localABilin (_ : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (u v : TauCeti.W1p volume P.Omega 2) : ℝ :=
  ∫ x in G.cell i, P.kappa x * (TauCeti.W1p.gradient u x ⬝ᵥ TauCeti.W1p.gradient v x)

/-- Subdomain energy bilinear form `a_i(u, v) = ∫_{K_i} κ ∇u · ∇v` on `H¹(K_i)`. -/
def cellABilin (_ : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (u v : TauCeti.W1p volume (G.cell i) 2) : ℝ :=
  ∫ x in G.cell i, P.kappa x * (TauCeti.W1p.gradient u x ⬝ᵥ TauCeti.W1p.gradient v x)

/-- Global weighted inner product `s(u, v) = ∑_{i=1}^N s_i(u, v)` on `L²(Ω)` (Section 3). -/
def globalSBilin (S : LocalSpectralSystem P G)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : ℝ :=
  ∑ i : Fin G.numCoarse, S.localSBilin i u v

/-- Global weighted norm `‖u‖_s = s(u, u)^{1/2}` on `L²(Ω)` (Section 3). -/
def sNorm (S : LocalSpectralSystem P G)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : ℝ :=
  Real.sqrt (S.globalSBilin u u)

/-- Subdomain weighted norm `‖u‖_{s(U)} = (∫_U H⁻² κ |β|² u²)^{1/2}` on `L²(Ω)` for `U ≤ Ω`
(Section 4). -/
def localSNorm (_ : LocalSpectralSystem P G) (U : Opens Domain2D)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : ℝ :=
  Real.sqrt (∫ x in U, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x ^ 2)

theorem localSBilin_def (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin i u v =
      ∫ x in G.cell i,
        G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x * v x := by rfl

theorem localABilin_def (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (u v : TauCeti.W1p volume P.Omega 2) :
    S.localABilin i u v =
      ∫ x in G.cell i, P.kappa x * (TauCeti.W1p.gradient u x ⬝ᵥ TauCeti.W1p.gradient v x) := by
  rfl

theorem cellABilin_def (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (u v : TauCeti.W1p volume (G.cell i) 2) :
    S.cellABilin i u v =
      ∫ x in G.cell i, P.kappa x * (TauCeti.W1p.gradient u x ⬝ᵥ TauCeti.W1p.gradient v x) := by
  rfl

theorem globalSBilin_def (S : LocalSpectralSystem P G)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin u v = ∑ i : Fin G.numCoarse, S.localSBilin i u v := by rfl

theorem sNorm_def (S : LocalSpectralSystem P G)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.sNorm u = Real.sqrt (S.globalSBilin u u) := by rfl

theorem localSNorm_def (S : LocalSpectralSystem P G) (U : Opens Domain2D)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSNorm U u =
      Real.sqrt (∫ x in U, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x ^ 2) := by
  rfl

theorem localSBilin_eigenfunL2_eq_right (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (j : Fin (S.numModes i)) (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin i u (S.eigenfunL2 i j) =
      ∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        u x * TauCeti.W1p.value (S.eigenfun i j) x := by
  rw [S.localSBilin_def]
  refine integral_congr_ae ?_
  filter_upwards [S.coeFn_eigenfunL2_restrict i j] with x hx
  rw [hx]

theorem localSBilin_eigenfunL2_eigenfunL2 (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (j j' : Fin (S.numModes i)) :
    S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j') =
      ∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
        TauCeti.W1p.value (S.eigenfun i j) x * TauCeti.W1p.value (S.eigenfun i j') x := by
  rw [S.localSBilin_def]
  refine integral_congr_ae ?_
  filter_upwards [S.coeFn_eigenfunL2_restrict i j,
    S.coeFn_eigenfunL2_restrict i j'] with x hxj hxj'
  rw [hxj, hxj']

/-- Integrability of the `s_i(u, v)` integrand on `K_i`. -/
theorem integrable_localSBilin (i : Fin G.numCoarse)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    Integrable (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x * v x)
      (volume.restrict (G.cell i)) := by
  have hu_mem : MemLp (u : Domain2D → ℝ) 2 (volume.restrict (G.cell i)) :=
    (Lp.memLp u).mono_measure (Measure.restrict_mono_set volume (G.hcell_le i :
      (G.cell i : Set Domain2D) ⊆ (P.Omega : Set Domain2D)))
  have hv_mem : MemLp (v : Domain2D → ℝ) 2 (volume.restrict (G.cell i)) :=
    (Lp.memLp v).mono_measure (Measure.restrict_mono_set volume (G.hcell_le i :
      (G.cell i : Set Domain2D) ⊆ (P.Omega : Set Domain2D)))
  have hprod := hu_mem.integrable_mul hv_mem
  have hcoeff_meas : AEStronglyMeasurable
      (fun x ↦ G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2)
      (volume.restrict (G.cell i)) := by
    have hk := P.hkappa_meas.mono_measure (Measure.restrict_mono_set volume (G.hcell_le i :
      (G.cell i : Set Domain2D) ⊆ (P.Omega : Set Domain2D)))
    have hb := P.hbeta_meas.mono_measure (Measure.restrict_mono_set volume (G.hcell_le i :
      (G.cell i : Set Domain2D) ⊆ (P.Omega : Set Domain2D)))
    exact (aestronglyMeasurable_const.mul hk).mul (hb.norm.pow 2)
  have hcoeff_bdd : ∀ᵐ x ∂volume.restrict (G.cell i),
      ‖G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2‖ ≤
        G.meshSize ^ (-2 : ℝ) * max P.kappa1 0 * max P.beta1 0 ^ 2 := by
    filter_upwards [ae_restrict_mem (G.cell i).isOpen.measurableSet] with x hxi
    have hkx := P.hkappa_bounds x (G.hcell_le i hxi)
    have hbx := P.hbeta_bounds x (G.hcell_le i hxi)
    have hk_nonneg : 0 ≤ P.kappa x := le_trans P.kappa0_pos.le hkx.1
    have hH_nonneg : 0 ≤ G.meshSize ^ (-2 : ℝ) := Real.rpow_nonneg G.hmeshSize.le _
    rw [Real.norm_of_nonneg (by positivity)]
    gcongr
    · exact le_trans hkx.2 (le_max_left _ _)
    · exact le_trans hbx.2 (le_max_left _ _)
  refine (hprod.bdd_mul hcoeff_meas hcoeff_bdd).congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Pi.mul_apply]
  ring

theorem localSBilin_add_left (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (u v w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin i (u + v) w = S.localSBilin i u w + S.localSBilin i v w := by
  simp only [localSBilin]
  have hlp := Lp.coeFn_add u v
  have hint : (∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
      (u + v) x * w x) =
      ∫ x in G.cell i,
        (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x * w x +
         G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * v x * w x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) hlp] with x hx
    rw [hx, Pi.add_apply]
    ring
  rw [hint, integral_add (integrable_localSBilin i u w) (integrable_localSBilin i v w)]

theorem localSBilin_sub_left (S : LocalSpectralSystem P G) (i : Fin G.numCoarse)
    (u v w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin i (u - v) w = S.localSBilin i u w - S.localSBilin i v w := by
  simp only [localSBilin]
  have hlp := Lp.coeFn_sub u v
  have hint : (∫ x in G.cell i, G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
      (u - v) x * w x) =
      ∫ x in G.cell i,
        (G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * u x * w x -
         G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 * v x * w x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) hlp] with x hx
    rw [hx, Pi.sub_apply]
    ring
  rw [hint, integral_sub (integrable_localSBilin i u w) (integrable_localSBilin i v w)]

theorem localSBilin_smul_left (S : LocalSpectralSystem P G) (i : Fin G.numCoarse) (c : ℝ)
    (u w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localSBilin i (c • u) w = c * S.localSBilin i u w := by
  simp only [localSBilin]
  have hlp := Lp.coeFn_smul c u
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i) hlp] with x hx
  rw [hx, Pi.smul_apply, smul_eq_mul]
  ring

variable (S : LocalSpectralSystem P G)

/-- Local projection `π_i : L²(Ω) → L²(Ω)` onto `V_aux^{(i)}` (Section 3, eq. (3.3)). -/
def localProj (i : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
  ∑ j : Fin (S.numModes i),
    (S.localSBilin i u (S.eigenfunL2 i j) /
      S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)) •
      S.eigenfunL2 i j

/-- Global projection `π : L²(Ω) → L²(Ω)` onto `V_aux` (Section 3, eq. (3.4)). -/
def globalProj (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
  ∑ i : Fin G.numCoarse, S.localProj i u

/-- Local auxiliary multiscale space `V_aux^{(i)} = span{φ_j^{(i)} | 1 ≤ j ≤ l_i} ⊆ L²(Ω)`. -/
def localAuxSubmodule (i : Fin G.numCoarse) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :=
  Submodule.span ℝ (Set.range (S.eigenfunL2 i))

/-- Global auxiliary multiscale space `V_aux = ⨁_{i=1}^N V_aux^{(i)} ⊆ L²(Ω)`. -/
def globalAuxSubmodule :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :=
  ⨆ i : Fin G.numCoarse, S.localAuxSubmodule i

/-- Linearity and vanishing lemmas for `localProj` and `globalProj`. -/
theorem localProj_zero (i : Fin G.numCoarse) : S.localProj i 0 = 0 := by
  rw [localProj]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : S.localSBilin i 0 (S.eigenfunL2 i j) = 0 := by
    rw [localSBilin]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
      (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with x hx
    rw [hx, Pi.zero_apply, mul_zero, zero_mul]
  rw [h0, zero_div, zero_smul]

theorem localProj_add (i : Fin G.numCoarse)
    (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localProj i (u + v) = S.localProj i u + S.localProj i v := by
  rw [localProj, localProj, localProj, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [S.localSBilin_add_left, add_div, add_smul]

theorem localProj_smul (i : Fin G.numCoarse) (c : ℝ)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localProj i (c • u) = c • S.localProj i u := by
  rw [localProj, localProj, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [S.localSBilin_smul_left, mul_div_assoc, mul_smul]

theorem globalProj_zero : S.globalProj 0 = 0 := by
  rw [globalProj]
  exact Finset.sum_eq_zero fun i _ ↦ S.localProj_zero i

theorem globalProj_add (u v : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalProj (u + v) = S.globalProj u + S.globalProj v := by
  rw [globalProj, globalProj, globalProj, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ S.localProj_add i u v

theorem globalProj_smul (c : ℝ) (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalProj (c • u) = c • S.globalProj u := by
  rw [globalProj, globalProj, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ S.localProj_smul i c u

private theorem value_h10_zero (P : ConvectionDiffusionPDE) :
    TauCeti.W1p.value ((0 : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) = 0 := by
  rw [ZeroMemClass.coe_zero]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_zero (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))

private theorem value_h10_add (P : ConvectionDiffusionPDE) (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u + v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) +
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [AddMemClass.coe_add]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_add (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem value_h10_sub (P : ConvectionDiffusionPDE) (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) -
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [Submodule.coe_sub]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_sub (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem value_h10_smul (P : ConvectionDiffusionPDE) (c : ℝ) (u : H10 P.Omega) :
    TauCeti.W1p.value ((c • u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      c • TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) := by
  rw [SetLike.val_smul]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_smul (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      c (u : TauCeti.W1p volume P.Omega 2)

/-- Kernel space `Ṽ = {v ∈ H¹₀(Ω) | π(v) = 0}` (Section 3). -/
def auxKernel : Submodule ℝ (H10 P.Omega) where
  carrier := {v : H10 P.Omega |
    S.globalProj (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2)) = 0}
  zero_mem' := by
    change S.globalProj
      (TauCeti.W1p.value ((0 : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) = 0
    rw [value_h10_zero, S.globalProj_zero]
  add_mem' {u v} hu hv := by
    change S.globalProj
      (TauCeti.W1p.value ((u + v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) = 0
    have h1 : S.globalProj (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2)) = 0 := hu
    have h2 : S.globalProj (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2)) = 0 := hv
    rw [value_h10_add, S.globalProj_add, h1, h2, add_zero]
  smul_mem' c {u} hu := by
    change S.globalProj
      (TauCeti.W1p.value ((c • u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) = 0
    have h1 : S.globalProj (TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2)) = 0 := hu
    rw [value_h10_smul, S.globalProj_smul, h1, smul_zero]

/-- `φ_j^{(i)}`-orthogonality in `H¹₀(Ω)` (Section 3, eq. (3.3)):
`s(ψ, φ_j^{(i)}) = 1` and `s(ψ, φ_{j'}^{(i')}) = 0` for all `(i', j') ≠ (i, j)`. -/
def IsPhiOrthogonal (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (ψ : H10 P.Omega) : Prop :=
  S.globalSBilin (TauCeti.W1p.value (ψ : TauCeti.W1p volume P.Omega 2)) (S.eigenfunL2 i j) = 1 ∧
    ∀ (i' : Fin G.numCoarse) (j' : Fin (S.numModes i')),
      (⟨i', j'⟩ : Σ k, Fin (S.numModes k)) ≠ ⟨i, j⟩ →
        S.globalSBilin (TauCeti.W1p.value (ψ : TauCeti.W1p volume P.Omega 2))
          (S.eigenfunL2 i' j') = 0

theorem localProj_def (i : Fin G.numCoarse)
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localProj i u =
      ∑ j : Fin (S.numModes i),
        (S.localSBilin i u (S.eigenfunL2 i j) /
          S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)) •
          S.eigenfunL2 i j := by rfl

theorem globalProj_def (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalProj u = ∑ i : Fin G.numCoarse, S.localProj i u := by rfl

theorem localAuxSubmodule_def (i : Fin G.numCoarse) :
    S.localAuxSubmodule i = Submodule.span ℝ (Set.range (S.eigenfunL2 i)) := by rfl

theorem globalAuxSubmodule_def :
    S.globalAuxSubmodule = ⨆ i : Fin G.numCoarse, S.localAuxSubmodule i := by rfl

theorem mem_auxKernel_iff {v : H10 P.Omega} :
    v ∈ S.auxKernel ↔
      S.globalProj (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2)) = 0 := Iff.rfl

theorem isPhiOrthogonal_iff {i : Fin G.numCoarse} {j : Fin (S.numModes i)} {ψ : H10 P.Omega} :
    S.IsPhiOrthogonal i j ψ ↔
      S.globalSBilin (TauCeti.W1p.value (ψ : TauCeti.W1p volume P.Omega 2))
        (S.eigenfunL2 i j) = 1 ∧
        ∀ (i' : Fin G.numCoarse) (j' : Fin (S.numModes i')),
          (⟨i', j'⟩ : Σ k, Fin (S.numModes k)) ≠ ⟨i, j⟩ →
            S.globalSBilin (TauCeti.W1p.value (ψ : TauCeti.W1p volume P.Omega 2))
              (S.eigenfunL2 i' j') = 0 := Iff.rfl

/-- Pairing against a zero-extended local eigenfunction `φ_{j'}^{(i')}` reduces to `s_{i'}`. -/
theorem globalSBilin_eigenfunL2_eq_localSBilin (i' : Fin G.numCoarse) (j' : Fin (S.numModes i'))
    (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin w (S.eigenfunL2 i' j') = S.localSBilin i' w (S.eigenfunL2 i' j') := by
  rw [globalSBilin, Finset.sum_eq_single i']
  · intro k _ hki'
    rw [localSBilin]
    refine integral_eq_zero_of_ae ?_
    have hdisj : Disjoint (G.cell k : Set Domain2D) (G.cell i' : Set Domain2D) :=
      G.hcell_disjoint hki'
    have hsupp := ae_restrict_of_ae_restrict_of_subset (G.hcell_le k)
      (S.eigenfunL2_ae_eq_zero_of_notMem i' j')
    filter_upwards [ae_restrict_mem (G.cell k).isOpen.measurableSet, hsupp] with x hxk hx0
    have hxnot : x ∉ (G.cell i' : Set Domain2D) := Set.disjoint_left.mp hdisj hxk
    rw [hx0 hxnot, mul_zero]
    rfl
  · intro hmem
    exact absurd (Finset.mem_univ i') hmem

/-- Difference of two `φ_j^{(i)}`-orthogonal functions lies in the auxiliary kernel `Ṽ`. -/
theorem sub_mem_auxKernel_of_isPhiOrthogonal {i : Fin G.numCoarse} {j : Fin (S.numModes i)}
    {ψ₁ ψ₂ : H10 P.Omega} (h₁ : S.IsPhiOrthogonal i j ψ₁) (h₂ : S.IsPhiOrthogonal i j ψ₂) :
    ψ₁ - ψ₂ ∈ S.auxKernel := by
  have horth : ∀ (i' : Fin G.numCoarse) (j' : Fin (S.numModes i')),
      S.localSBilin i'
        (TauCeti.W1p.value (ψ₁ : TauCeti.W1p volume P.Omega 2) -
          TauCeti.W1p.value (ψ₂ : TauCeti.W1p volume P.Omega 2))
        (S.eigenfunL2 i' j') = 0 := by
    intro i' j'
    rw [S.localSBilin_sub_left,
      ← S.globalSBilin_eigenfunL2_eq_localSBilin, ← S.globalSBilin_eigenfunL2_eq_localSBilin]
    by_cases hij : (⟨i', j'⟩ : Σ k, Fin (S.numModes k)) = ⟨i, j⟩
    · cases hij
      rw [h₁.1, h₂.1, sub_self]
    · rw [h₁.2 i' j' hij, h₂.2 i' j' hij, sub_self]
  change S.globalProj
    (TauCeti.W1p.value ((ψ₁ - ψ₂ : H10 P.Omega) : TauCeti.W1p volume P.Omega 2)) = 0
  rw [value_h10_sub, S.globalProj_def]
  refine Finset.sum_eq_zero fun i' _ ↦ ?_
  rw [S.localProj_def]
  refine Finset.sum_eq_zero fun j' _ ↦ ?_
  rw [horth i' j', zero_div, zero_smul]

end LocalSpectralSystem

end Papers.arxiv_2203_16035
