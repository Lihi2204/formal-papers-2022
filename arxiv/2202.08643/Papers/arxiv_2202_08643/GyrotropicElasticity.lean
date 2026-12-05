module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Geometry.Symplectic.LinearCauchyRiemann
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Gyrotropic Elasticity, Zero-Index Cauchy--Riemann Point, and One-Way Interface Waves

Formalization of Section VIII.B (`Continuous elastic media`) of S. A. R. Horsley,
*Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard
Lean axioms.

## Main declarations

* Anti-plane shear & isotropic elasticity: `antiplaneDisplacement`, `elasticStrain`,
  `elasticStrain_antiplane`, `isotropicStiffness`, `stiffnessContract`,
  `stiffnessContract_isotropicStiffness`, `isotropicStress_antiplane`,
  `isotropicStress_antiplane_mat`, `isotropic_no_zero_index_direction`.
* Gyrotropic compliance, stiffness & Cauchy--Riemann bridge: `gyrotropicCompliance2D_isHermitian`,
  `gyrotropicStiffness2D_isHermitian`, `gyrotropicCompliance2D_mul_stiffness`,
  `gyrotropicStiffness2D_mul_compliance`, `gyrotropicCompliance2D_zero_index_identities`,
  `gyrotropicCompliance2D_dbar_eq_zero_of_eq`, `dbarAt_comp_planarComplexEquiv_symm_one`,
  `wirtingerDbar_eq_zero_iff_differentiableAt_complex`,
  `gyrotropicCompliance2D_holomorphic_at_zero_index`.
* Bulk Helmholtz reduction: `stressDiv`, `stressDiv_antiplane_two`, `gyrotropicStress13`,
  `gyrotropicStress23`, `gyrotropicStiffness2D_mulVec_half_grad`,
  `gyrotropic_stress_div_eq_laplacian`, `gyrotropic_elastic_eom_iff_helmholtz`.
* Vacuum-interface one-way wave: `elasticInterfaceMode`, `gyrotropicStress23_elasticInterfaceMode`,
  `gyrotropicStress23_elasticInterfaceMode_eq_zero_iff`, `elasticInterfaceMode_boundary_cond_iff`,
  `elasticInterfaceMode_helmholtz_iff`, `elasticInterfaceMode_eom_iff`,
  `elasticInterfaceMode_one_way_dispersion`, `elasticInterfaceMode_one_way_dispersion_pos`,
  `elasticInterfaceMode_exists_solution`, `elasticInterfaceMode_zero_index_holomorphic`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VIII.B (`\subsection{Continuous elastic media}`, lines 1006–1108):
, , ,
, , ,
line 1072, , ,
, ,
.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Electromagnetism Filter Matrix Topology
open scoped ContDiff Matrix

/-! ### 1. Anti-Plane Shear Strain and Isotropic Elasticity -/

/-- Anti-plane shear displacement $U(x) = (0, 0, U_3(x_0, x_1))$ for $U_3 : \mathbb{R}^2 \to
\mathbb{C}$. -/
def antiplaneDisplacement (U₃ : Vec2R → ℂ) (x : Vec3R) : Vec3C := ![0, 0, U₃ ![x 0, x 1]]

lemma antiplaneDisplacement_def (U₃ : Vec2R → ℂ) (x : Vec3R) :
    antiplaneDisplacement U₃ x = ![0, 0, U₃ ![x 0, x 1]] := by rfl

@[simp] lemma antiplaneDisplacement_zero (U₃ : Vec2R → ℂ) (x : Vec3R) :
    antiplaneDisplacement U₃ x 0 = 0 := by rfl
@[simp] lemma antiplaneDisplacement_one (U₃ : Vec2R → ℂ) (x : Vec3R) :
    antiplaneDisplacement U₃ x 1 = 0 := by rfl
@[simp] lemma antiplaneDisplacement_two (U₃ : Vec2R → ℂ) (x : Vec3R) :
    antiplaneDisplacement U₃ x 2 = U₃ ![x 0, x 1] := by rfl

/-- Symmetric linear elastic strain tensor $u_{ij} = \frac{1}{2}(\partial_i U_j + \partial_j U_i)$.
-/
noncomputable def elasticStrain (U : Vec3R → Vec3C) (x : Vec3R) : Mat3C :=
  Matrix.of fun i j ↦
    (2⁻¹ : ℂ) * (coordDeriv i (fun y ↦ U y j) x + coordDeriv j (fun y ↦ U y i) x)

lemma elasticStrain_def (U : Vec3R → Vec3C) (x : Vec3R) :
    elasticStrain U x = Matrix.of fun i j ↦
      (2⁻¹ : ℂ) * (coordDeriv i (fun y ↦ U y j) x + coordDeriv j (fun y ↦ U y i) x) := by rfl

@[simp, grind =] lemma elasticStrain_apply (U : Vec3R → Vec3C) (x : Vec3R) (i j : Fin 3) :
    elasticStrain U x i j =
      (2⁻¹ : ℂ) * (coordDeriv i (fun y ↦ U y j) x + coordDeriv j (fun y ↦ U y i) x) := by rfl

/-- Symmetry of the linear elastic strain tensor: $u^T = u$. -/
theorem elasticStrain_transpose (U : Vec3R → Vec3C) (x : Vec3R) :
    (elasticStrain U x)ᵀ = elasticStrain U x := by
  ext i j; simp [elasticStrain_apply, add_comm]

private noncomputable def proj3To2CLM : Vec3R →L[ℝ] Vec2R :=
  { toLinearMap :=
      { toFun := fun y ↦ ![y 0, y 1]
        map_add' := fun a b ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun c a ↦ by ext i; fin_cases i <;> simp }
    cont := continuous_pi fun i ↦ by fin_cases i <;> exact continuous_apply _ }

private lemma coordDeriv_comp_proj3To2 {f : Vec2R → ℂ} {x : Vec3R}
    (hf : DifferentiableAt ℝ f ![x 0, x 1]) (i : Fin 3) :
    coordDeriv i (fun y : Vec3R ↦ f ![y 0, y 1]) x =
      if i = 0 then coordDeriv 0 f ![x 0, x 1]
      else if i = 1 then coordDeriv 1 f ![x 0, x 1] else 0 := by
  have hfun : (fun y : Vec3R ↦ f ![y 0, y 1]) = f ∘ proj3To2CLM := by ext y; rfl
  have hcomp := hf.hasFDerivAt.comp x proj3To2CLM.hasFDerivAt
  rw [coordDeriv_apply, hfun, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  fin_cases i
  · have hb : proj3To2CLM (stdBasis (0 : Fin 3)) = stdBasis (0 : Fin 2) := by
      ext j; fin_cases j <;> simp [proj3To2CLM, stdBasis_apply]
    simp [hb]
  · have hb : proj3To2CLM (stdBasis (1 : Fin 3)) = stdBasis (1 : Fin 2) := by
      ext j; fin_cases j <;> simp [proj3To2CLM, stdBasis_apply]
    simp [hb]
  · have hb : proj3To2CLM (stdBasis (2 : Fin 3)) = 0 := by
      ext j; fin_cases j <;> simp [proj3To2CLM, stdBasis_apply]
    simp [hb]

/-- Components of the anti-plane shear strain tensor (`eq:simple_strain`):
$u_{02} = u_{20} = \frac{1}{2}\partial_x U_3$, $u_{12} = u_{21} = \frac{1}{2}\partial_y U_3$,
$u_{22} = 0$, and all in-plane components vanish. -/
theorem elasticStrain_antiplane {U₃ : Vec2R → ℂ} {x : Vec3R}
    (hU₃ : DifferentiableAt ℝ U₃ ![x 0, x 1]) :
    let u := elasticStrain (antiplaneDisplacement U₃) x
    u 0 2 = (2⁻¹ : ℂ) * coordDeriv 0 U₃ ![x 0, x 1] ∧
      u 2 0 = (2⁻¹ : ℂ) * coordDeriv 0 U₃ ![x 0, x 1] ∧
      u 1 2 = (2⁻¹ : ℂ) * coordDeriv 1 U₃ ![x 0, x 1] ∧
      u 2 1 = (2⁻¹ : ℂ) * coordDeriv 1 U₃ ![x 0, x 1] ∧
      u 2 2 = 0 ∧ u 0 0 = 0 ∧ u 1 1 = 0 ∧ u 0 1 = 0 ∧ u 1 0 = 0 := by
  have h0 (i : Fin 3) : coordDeriv i (fun y : Vec3R ↦ antiplaneDisplacement U₃ y 0) x = 0 := by
    simp only [antiplaneDisplacement_zero]; exact coordDeriv_const i 0 x
  have h1 (i : Fin 3) : coordDeriv i (fun y : Vec3R ↦ antiplaneDisplacement U₃ y 1) x = 0 := by
    simp only [antiplaneDisplacement_one]; exact coordDeriv_const i 0 x
  have h20 : coordDeriv 0 (fun y : Vec3R ↦ antiplaneDisplacement U₃ y 2) x =
      coordDeriv 0 U₃ ![x 0, x 1] := by simpa using coordDeriv_comp_proj3To2 hU₃ 0
  have h21 : coordDeriv 1 (fun y : Vec3R ↦ antiplaneDisplacement U₃ y 2) x =
      coordDeriv 1 U₃ ![x 0, x 1] := by simpa using coordDeriv_comp_proj3To2 hU₃ 1
  have h22 : coordDeriv 2 (fun y : Vec3R ↦ antiplaneDisplacement U₃ y 2) x = 0 := by
    simpa using coordDeriv_comp_proj3To2 hU₃ 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [elasticStrain_apply, h0, h1, h20, h21, h22, add_zero, zero_add, mul_zero]

/-- The anti-plane shear strain tensor is traceless ($\sum_k u_{kk} = 0$). -/
theorem elasticStrain_antiplane_trace {U₃ : Vec2R → ℂ} {x : Vec3R}
    (hU₃ : DifferentiableAt ℝ U₃ ![x 0, x 1]) :
    (elasticStrain (antiplaneDisplacement U₃) x).trace = 0 := by
  obtain ⟨_, _, _, _, h22, h00, h11, _, _⟩ := elasticStrain_antiplane hU₃
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, h00, h11, h22, add_zero]

/-- Isotropic stiffness tensor
$C_{ijkl} = (K - \frac{2G}{3})\delta_{ij}\delta_{kl} + 2G\delta_{ik}\delta_{jl}$
(`eq:isotropic_stiffness`). -/
noncomputable def isotropicStiffness (K G : ℝ) (i j k l : Fin 3) : ℂ :=
  ((K - 2 * G / 3 : ℝ) : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0) +
    ((2 * G : ℝ) : ℂ) * (if i = k then 1 else 0) * (if j = l then 1 else 0)

lemma isotropicStiffness_def (K G : ℝ) (i j k l : Fin 3) :
    isotropicStiffness K G i j k l =
      ((K - 2 * G / 3 : ℝ) : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0) +
        ((2 * G : ℝ) : ℂ) * (if i = k then 1 else 0) * (if j = l then 1 else 0) := by rfl

@[simp, grind =] lemma isotropicStiffness_apply (K G : ℝ) (i j k l : Fin 3) :
    isotropicStiffness K G i j k l =
      ((K - 2 * G / 3 : ℝ) : ℂ) * (if i = j then 1 else 0) * (if k = l then 1 else 0) +
        ((2 * G : ℝ) : ℂ) * (if i = k then 1 else 0) * (if j = l then 1 else 0) := by rfl

/-- Hermitian symmetry $C_{klij}^\star = C_{ijkl}$ and anti-plane entries
$C_{3131} = C_{3232} = 2G$ of `isotropicStiffness K G`. -/
theorem isotropicStiffness_hermitian_and_entries (K G : ℝ) (i j k l : Fin 3) :
    starRingEnd ℂ (isotropicStiffness K G k l i j) = isotropicStiffness K G i j k l ∧
      isotropicStiffness K G 2 0 2 0 = ((2 * G : ℝ) : ℂ) ∧
      isotropicStiffness K G 2 1 2 1 = ((2 * G : ℝ) : ℂ) ∧
      isotropicStiffness K G 2 0 2 1 = 0 := by
  refine ⟨?_, by simp, by simp, by simp⟩
  simp only [isotropicStiffness_apply, map_add, map_mul, Complex.conj_ofReal,
    apply_ite (starRingEnd ℂ), map_one, map_zero, eq_comm (a := k) (b := l),
    eq_comm (a := i) (b := j), eq_comm (a := k) (b := i), eq_comm (a := l) (b := j)]
  ring

/-- Linear elastic constitutive contraction $\sigma_{ij} = \sum_{k,l} C_{ijkl} u_{kl}$. -/
def stiffnessContract (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) (u : Mat3C) : Mat3C :=
  Matrix.of fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * u k l

lemma stiffnessContract_def (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ) (u : Mat3C) :
    stiffnessContract C u =
      Matrix.of fun i j ↦ ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * u k l := by rfl

@[simp, grind =] lemma stiffnessContract_apply (C : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℂ)
    (u : Mat3C) (i j : Fin 3) :
    stiffnessContract C u i j = ∑ k : Fin 3, ∑ l : Fin 3, C i j k l * u k l := by rfl

/-- Contraction of `isotropicStiffness K G` with any strain matrix $u$:
$\sigma_{ij} = (K - \frac{2G}{3})\delta_{ij}\,\mathrm{tr}(u) + 2G u_{ij}$. -/
theorem stiffnessContract_isotropicStiffness (K G : ℝ) (u : Mat3C) (i j : Fin 3) :
    stiffnessContract (isotropicStiffness K G) u i j =
      ((K - 2 * G / 3 : ℝ) : ℂ) * (if i = j then 1 else 0) * u.trace +
        ((2 * G : ℝ) : ℂ) * u i j := by
  simp only [stiffnessContract_apply, isotropicStiffness_apply, Matrix.trace, Matrix.diag_apply,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- For anti-plane shear in an isotropic medium, the bulk modulus drops out and
$\sigma_{3,a} = \sigma_{a,3} = G \partial_a U_3$ ($a \in \{0, 1\}$), with all other entries zero.
-/
theorem isotropicStress_antiplane (K G : ℝ) {U₃ : Vec2R → ℂ} {x : Vec3R}
    (hU₃ : DifferentiableAt ℝ U₃ ![x 0, x 1]) :
    let σ := stiffnessContract (isotropicStiffness K G) (elasticStrain (antiplaneDisplacement U₃) x)
    σ 2 0 = (G : ℂ) * coordDeriv 0 U₃ ![x 0, x 1] ∧
      σ 0 2 = (G : ℂ) * coordDeriv 0 U₃ ![x 0, x 1] ∧
      σ 2 1 = (G : ℂ) * coordDeriv 1 U₃ ![x 0, x 1] ∧
      σ 1 2 = (G : ℂ) * coordDeriv 1 U₃ ![x 0, x 1] ∧
      σ 2 2 = 0 ∧ σ 0 0 = 0 ∧ σ 1 1 = 0 ∧ σ 0 1 = 0 ∧ σ 1 0 = 0 := by
  have htr := elasticStrain_antiplane_trace hU₃
  obtain ⟨h02, h20, h12, h21, h22, h00, h11, h01, h10⟩ := elasticStrain_antiplane hU₃
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [stiffnessContract_isotropicStiffness, htr, mul_zero, zero_add, h02, h20, h12, h21,
      h22, h00, h11, h01, h10] <;> push_cast <;> ring

/-- Two-dimensional matrix form $(\sigma_{31}, \sigma_{32}) = \mathrm{diag}(G, G)\nabla U_3$ and,
for $G \neq 0$, $\nabla U_3 = \mathrm{diag}(G^{-1}, G^{-1})(\sigma_{31}, \sigma_{32})$. -/
theorem isotropicStress_antiplane_mat (K G : ℝ) {U₃ : Vec2R → ℂ} {x : Vec3R}
    (hU₃ : DifferentiableAt ℝ U₃ ![x 0, x 1]) :
    let σ := stiffnessContract (isotropicStiffness K G) (elasticStrain (antiplaneDisplacement U₃) x)
    let g : Vec2C := ![coordDeriv 0 U₃ ![x 0, x 1], coordDeriv 1 U₃ ![x 0, x 1]]
    ![σ 2 0, σ 2 1] = Matrix.diagonal ![(G : ℂ), (G : ℂ)] *ᵥ g ∧
      (G ≠ 0 → g = Matrix.diagonal ![((G⁻¹ : ℝ) : ℂ), ((G⁻¹ : ℝ) : ℂ)] *ᵥ ![σ 2 0, σ 2 1]) := by
  obtain ⟨h20, _, h21, _, _, _, _, _, _⟩ := isotropicStress_antiplane K G hU₃
  refine ⟨?_, fun hG ↦ ?_⟩
  · ext i; rw [Matrix.mulVec_diagonal]
    fin_cases i
    · change stiffnessContract (isotropicStiffness K G)
        (elasticStrain (antiplaneDisplacement U₃) x) 2 0 =
          (G : ℂ) * coordDeriv 0 U₃ ![x 0, x 1]; exact h20
    · change stiffnessContract (isotropicStiffness K G)
        (elasticStrain (antiplaneDisplacement U₃) x) 2 1 =
          (G : ℂ) * coordDeriv 1 U₃ ![x 0, x 1]; exact h21
  · have hGC : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
    ext i; rw [Matrix.mulVec_diagonal]
    fin_cases i
    · change coordDeriv 0 U₃ ![x 0, x 1] = ((G⁻¹ : ℝ) : ℂ) *
        stiffnessContract (isotropicStiffness K G)
          (elasticStrain (antiplaneDisplacement U₃) x) 2 0
      rw [h20]; push_cast; field_simp [hGC]
    · change coordDeriv 1 U₃ ![x 0, x 1] = ((G⁻¹ : ℝ) : ℂ) *
        stiffnessContract (isotropicStiffness K G)
          (elasticStrain (antiplaneDisplacement U₃) x) 2 1
      rw [h21]; push_cast; field_simp [hGC]

/-- In a non-degenerate isotropic medium ($G \neq 0$), $e^T \mathrm{diag}(G^{-1}, G^{-1}) = 0$
forces $e = 0$. -/
theorem isotropic_no_zero_index_direction {G : ℝ} (hG : G ≠ 0) {e : Vec2C}
    (he : vecMul e (Matrix.diagonal ![((G⁻¹ : ℝ) : ℂ), ((G⁻¹ : ℝ) : ℂ)]) = 0) : e = 0 := by
  have hGC : (G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
  ext i; fin_cases i
  · simpa [Matrix.vecMul_diagonal, inv_eq_zero, hGC] using congrFun he 0
  · simpa [Matrix.vecMul_diagonal, inv_eq_zero, hGC] using congrFun he 1

/-! ### 2. Gyrotropic Compliance, Stiffness, and Zero-Index Cauchy--Riemann Point -/

/-- Hermiticity of `gyrotropicCompliance2D κ α` (`eq:inverse_stiffness`). -/
theorem gyrotropicCompliance2D_isHermitian (κ α : ℝ) :
    (gyrotropicCompliance2D κ α).IsHermitian := by
  rw [gyrotropicCompliance2D_def, Matrix.IsHermitian]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Hermiticity of `gyrotropicStiffness2D κ α` (`eq:final_stiffness_tensor`). -/
theorem gyrotropicStiffness2D_isHermitian (κ α : ℝ) :
    (gyrotropicStiffness2D κ α).IsHermitian := by
  rw [gyrotropicStiffness2D_def, Matrix.IsHermitian]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Determinant $\det(\mathrm{gyrotropicCompliance2D}\,\kappa\,\alpha) = \kappa^2 - \alpha^2$. -/
theorem gyrotropicCompliance2D_det (κ α : ℝ) :
    (gyrotropicCompliance2D κ α).det = ((κ ^ 2 - α ^ 2 : ℝ) : ℂ) := by
  rw [gyrotropicCompliance2D_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf; rw [Complex.I_sq]; push_cast; ring

/-- Left-inverse relation `gyrotropicCompliance2D κ α * gyrotropicStiffness2D κ α = 2 • 1`
whenever $\kappa^2 - \alpha^2 \neq 0$ (`eq:inverse_stiffness`, `eq:final_stiffness_tensor`). -/
theorem gyrotropicCompliance2D_mul_stiffness {κ α : ℝ} (hka : κ ^ 2 - α ^ 2 ≠ 0) :
    gyrotropicCompliance2D κ α * gyrotropicStiffness2D κ α =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hkaC : (κ : ℂ) ^ 2 - (α : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hka
  rw [gyrotropicCompliance2D_def, gyrotropicStiffness2D_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hkaC]; ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring
  · field_simp [hkaC]; ring_nf; rw [Complex.I_sq]; ring

/-- Right-inverse relation `gyrotropicStiffness2D κ α * gyrotropicCompliance2D κ α = 2 • 1`
whenever $\kappa^2 - \alpha^2 \neq 0$ (`eq:inverse_stiffness`, `eq:final_stiffness_tensor`). -/
theorem gyrotropicStiffness2D_mul_compliance {κ α : ℝ} (hka : κ ^ 2 - α ^ 2 ≠ 0) :
    gyrotropicStiffness2D κ α * gyrotropicCompliance2D κ α =
      (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hkaC : (κ : ℂ) ^ 2 - (α : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hka
  rw [gyrotropicCompliance2D_def, gyrotropicStiffness2D_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [hkaC]; ring_nf; rw [Complex.I_sq]; ring
  · ring
  · ring
  · field_simp [hkaC]; ring_nf; rw [Complex.I_sq]; ring

/-- Equivalence between compliance and stiffness constitutive laws for $\kappa^2 - \alpha^2 \neq 0$:
$g = K \sigma \iff \sigma = C (\frac{1}{2} g)$. -/
theorem gyrotropicCompliance2D_mulVec_iff_stiffness {κ α : ℝ} (hka : κ ^ 2 - α ^ 2 ≠ 0)
    (g σ : Vec2C) :
    g = gyrotropicCompliance2D κ α *ᵥ σ ↔
      σ = gyrotropicStiffness2D κ α *ᵥ ((2⁻¹ : ℂ) • g) := by
  constructor <;> intro h
  · rw [h, Matrix.mulVec_smul, Matrix.mulVec_mulVec, gyrotropicStiffness2D_mul_compliance hka]
    ext i; simp [smul_mulVec]
  · rw [h, Matrix.mulVec_mulVec, gyrotropicCompliance2D_mul_stiffness hka]
    ext i; simp [smul_mulVec]

/-- Directional contraction identity (`eq:displacement_gradient`, `eq:elastic_condition`):
$e \cdot (C_{\mathrm{inv}}\,\sigma) = (e^T C_{\mathrm{inv}}) \cdot \sigma$. -/
theorem directional_grad_eq_compliance_contract (e : Vec2C) (Cinv : Matrix (Fin 2) (Fin 2) ℂ)
    (σ : Vec2C) : e ⬝ᵥ (Cinv *ᵥ σ) = (vecMul e Cinv) ⬝ᵥ σ := by
  simp [Matrix.dotProduct_mulVec]

/-- Left action of $e_+ = \frac{1}{\sqrt{2}}(1, i)$ on `gyrotropicCompliance2D κ α`:
$e_+^T K = (\kappa - \alpha)\,e_+^T$, vanishing at $\alpha = \kappa$. -/
theorem vecMul_ePlus2_gyrotropicCompliance2D (κ α : ℝ) :
    vecMul ePlus2 (gyrotropicCompliance2D κ α) = ((κ - α : ℝ) : ℂ) • ePlus2 := by
  rw [gyrotropicCompliance2D_def, ePlus2_def]
  ext i; fin_cases i <;>
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]
  · push_cast; ring_nf; rw [Complex.I_sq]; ring
  · push_cast; ring

/-- Chiral compliance identities (line 1072): if
$(\partial_x U_3, \partial_y U_3) = K_{\mathrm{gyro}}(\kappa, \alpha)\,(\sigma_{31}, \sigma_{32})$,
then $\partial_x U_3 + i\partial_y U_3 = (\kappa - \alpha)(\sigma_{31} + i\sigma_{32})$ and
$\partial_x U_3 - i\partial_y U_3 = (\kappa + \alpha)(\sigma_{31} - i\sigma_{32})$. -/
theorem gyrotropicCompliance2D_zero_index_identities {κ α : ℝ} {U₃ : Vec2R → ℂ} {x : Vec2R}
    {σ₃₁ σ₃₂ : ℂ}
    (h : ![coordDeriv 0 U₃ x, coordDeriv 1 U₃ x] =
      gyrotropicCompliance2D κ α *ᵥ ![σ₃₁, σ₃₂]) :
    coordDeriv 0 U₃ x + Complex.I * coordDeriv 1 U₃ x =
        ((κ - α : ℝ) : ℂ) * (σ₃₁ + Complex.I * σ₃₂) ∧
      coordDeriv 0 U₃ x - Complex.I * coordDeriv 1 U₃ x =
        ((κ + α : ℝ) : ℂ) * (σ₃₁ - Complex.I * σ₃₂) := by
  have h0 : coordDeriv 0 U₃ x = (κ : ℂ) * σ₃₁ - Complex.I * (α : ℂ) * σ₃₂ := by
    simpa [gyrotropicCompliance2D_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg, mul_assoc] using congrFun h 0
  have h1 : coordDeriv 1 U₃ x = Complex.I * (α : ℂ) * σ₃₁ + (κ : ℂ) * σ₃₂ := by
    simpa [gyrotropicCompliance2D_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mul_assoc] using congrFun h 1
  rw [h0, h1]; push_cast
  constructor <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- At $\alpha = \kappa$, `gyrotropicCompliance2D` forces `wirtingerDbar U₃ x = 0`. -/
theorem gyrotropicCompliance2D_dbar_eq_zero_of_eq {κ : ℝ} {U₃ : Vec2R → ℂ} {x : Vec2R}
    {σ₃₁ σ₃₂ : ℂ}
    (h : ![coordDeriv 0 U₃ x, coordDeriv 1 U₃ x] =
      gyrotropicCompliance2D κ κ *ᵥ ![σ₃₁, σ₃₂]) :
    wirtingerDbar U₃ x = 0 := by
  obtain ⟨hplus, _⟩ := gyrotropicCompliance2D_zero_index_identities h
  rw [wirtingerDbar_apply, hplus, sub_self, Complex.ofReal_zero, zero_mul]

private noncomputable def planarComplexSymmCLM : ℂ →L[ℝ] Vec2R :=
  Complex.reCLM.smulRight (stdBasis (0 : Fin 2)) +
    Complex.imCLM.smulRight (stdBasis (1 : Fin 2))

private lemma planarComplexSymmCLM_apply (z : ℂ) :
    planarComplexSymmCLM z = planarComplexEquiv.symm z := by
  ext i; fin_cases i <;> simp [planarComplexSymmCLM, stdBasis_apply]

/-- Bridge between `TauCeti.dbarAt` on $\mathbb{C}$ and `wirtingerDbar` via
`planarComplexEquiv`. -/
theorem dbarAt_comp_planarComplexEquiv_symm_one {U₃ : Vec2R → ℂ} {x : Vec2R}
    (hU₃ : DifferentiableAt ℝ U₃ x) :
    TauCeti.dbarAt (fun z ↦ U₃ (planarComplexEquiv.symm z)) (planarComplexEquiv x) 1 =
      (2⁻¹ : ℂ) * wirtingerDbar U₃ x := by
  have hfun : (fun z : ℂ ↦ U₃ (planarComplexEquiv.symm z)) = U₃ ∘ planarComplexSymmCLM :=
    funext fun z ↦ by dsimp; rw [planarComplexSymmCLM_apply]
  have hx : planarComplexSymmCLM (planarComplexEquiv x) = x := by
    rw [planarComplexSymmCLM_apply]; exact planarComplexEquiv.symm_apply_apply x
  have hU₃' : DifferentiableAt ℝ U₃ (planarComplexSymmCLM (planarComplexEquiv x)) := by rwa [hx]
  have hcomp := hU₃'.hasFDerivAt.comp (planarComplexEquiv x) planarComplexSymmCLM.hasFDerivAt
  have hs1 : planarComplexSymmCLM 1 = stdBasis (0 : Fin 2) := by
    ext i; fin_cases i <;> simp [planarComplexSymmCLM, stdBasis_apply]
  have hsI : planarComplexSymmCLM Complex.I = stdBasis (1 : Fin 2) := by
    ext i; fin_cases i <;> simp [planarComplexSymmCLM, stdBasis_apply]
  rw [TauCeti.dbarAt_apply, hfun, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, mul_one, hs1, hsI, hx, ← coordDeriv_apply,
    Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat, wirtingerDbar_apply]

/-- Vanishing equivalence between `TauCeti.dbarAt` and `wirtingerDbar`. -/
theorem dbarAt_comp_planarComplexEquiv_symm_eq_zero_iff {U₃ : Vec2R → ℂ} {x : Vec2R}
    (hU₃ : DifferentiableAt ℝ U₃ x) :
    TauCeti.dbarAt (fun z ↦ U₃ (planarComplexEquiv.symm z)) (planarComplexEquiv x) = 0 ↔
      wirtingerDbar U₃ x = 0 := by
  constructor
  · intro hd
    have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) hd
    rw [dbarAt_comp_planarComplexEquiv_symm_one hU₃, zero_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero (by norm_num))
  · intro hw; ext v
    rw [TauCeti.dbarAt_apply_eq_conj_smul, dbarAt_comp_planarComplexEquiv_symm_one hU₃, hw,
      mul_zero, smul_zero, zero_apply]

/-- A real-differentiable field $U_3 : \mathbb{R}^2 \to \mathbb{C}$ satisfies
`wirtingerDbar U₃ x = 0` iff $z \mapsto U_3(x_0 + i x_1)$ is `ℂ`-differentiable at
`planarComplexEquiv x`. -/
theorem wirtingerDbar_eq_zero_iff_differentiableAt_complex {U₃ : Vec2R → ℂ} {x : Vec2R}
    (hU₃ : DifferentiableAt ℝ U₃ x) :
    wirtingerDbar U₃ x = 0 ↔
      DifferentiableAt ℂ (fun z ↦ U₃ (planarComplexEquiv.symm z)) (planarComplexEquiv x) := by
  have hfun : (fun z : ℂ ↦ U₃ (planarComplexEquiv.symm z)) = U₃ ∘ planarComplexSymmCLM :=
    funext fun z ↦ by dsimp; rw [planarComplexSymmCLM_apply]
  have hx : planarComplexSymmCLM (planarComplexEquiv x) = x := by
    rw [planarComplexSymmCLM_apply]; exact planarComplexEquiv.symm_apply_apply x
  have hU₃' : DifferentiableAt ℝ U₃ (planarComplexSymmCLM (planarComplexEquiv x)) := by rwa [hx]
  have hdiffR : DifferentiableAt ℝ (fun z ↦ U₃ (planarComplexEquiv.symm z))
      (planarComplexEquiv x) := by
    rw [hfun]; exact hU₃'.comp (planarComplexEquiv x) planarComplexSymmCLM.differentiableAt
  rw [← dbarAt_comp_planarComplexEquiv_symm_eq_zero_iff hU₃]
  exact TauCeti.dbarAt_eq_zero_iff_differentiableAt_complex hdiffR

/-- At $\alpha = \kappa$, $U_3$ has vanishing `TauCeti.dbarAt` and is `ℂ`-differentiable in
$z = x + i y$. -/
theorem gyrotropicCompliance2D_holomorphic_at_zero_index {κ : ℝ} {U₃ : Vec2R → ℂ} {x : Vec2R}
    {σ₃₁ σ₃₂ : ℂ} (hU₃ : DifferentiableAt ℝ U₃ x)
    (h : ![coordDeriv 0 U₃ x, coordDeriv 1 U₃ x] =
      gyrotropicCompliance2D κ κ *ᵥ ![σ₃₁, σ₃₂]) :
    TauCeti.dbarAt (fun z ↦ U₃ (planarComplexEquiv.symm z)) (planarComplexEquiv x) = 0 ∧
      DifferentiableAt ℂ (fun z ↦ U₃ (planarComplexEquiv.symm z)) (planarComplexEquiv x) := by
  have hw := gyrotropicCompliance2D_dbar_eq_zero_of_eq h
  exact ⟨(dbarAt_comp_planarComplexEquiv_symm_eq_zero_iff hU₃).mpr hw,
    (wirtingerDbar_eq_zero_iff_differentiableAt_complex hU₃).mp hw⟩

/-! ### 3. Stress Divergence and Bulk Elastic Helmholtz Equation -/

/-- Three-dimensional stress divergence $(\nabla \cdot \sigma)_j = \sum_{i=0}^2 \partial_i
\sigma_{ij}$ (`eq:elasticity_eom`). -/
noncomputable def stressDiv (σ : Vec3R → Mat3C) (x : Vec3R) : Vec3C :=
  fun j ↦ ∑ i : Fin 3, coordDeriv i (fun y ↦ σ y i j) x

lemma stressDiv_def (σ : Vec3R → Mat3C) (x : Vec3R) :
    stressDiv σ x = fun j ↦ ∑ i : Fin 3, coordDeriv i (fun y ↦ σ y i j) x := by rfl

@[simp, grind =] lemma stressDiv_apply (σ : Vec3R → Mat3C) (x : Vec3R) (j : Fin 3) :
    stressDiv σ x j = ∑ i : Fin 3, coordDeriv i (fun y ↦ σ y i j) x := by rfl

/-- Reduction of $(\nabla \cdot \sigma)_3$ for a $z$-independent anti-plane shear stress tensor
with $\sigma_{13}, \sigma_{23}$ depending only on $(x, y)$ and $\sigma_{33} = 0$. -/
theorem stressDiv_antiplane_two {σ₁₃ σ₂₃ : Vec2R → ℂ} {x : Vec3R}
    (h13 : DifferentiableAt ℝ σ₁₃ ![x 0, x 1]) (h23 : DifferentiableAt ℝ σ₂₃ ![x 0, x 1]) :
    let σ : Vec3R → Mat3C := fun y ↦
      Matrix.of ![![0, 0, σ₁₃ ![y 0, y 1]], ![0, 0, σ₂₃ ![y 0, y 1]],
        ![σ₁₃ ![y 0, y 1], σ₂₃ ![y 0, y 1], 0]]
    stressDiv σ x 2 = coordDeriv 0 σ₁₃ ![x 0, x 1] + coordDeriv 1 σ₂₃ ![x 0, x 1] := by
  dsimp only
  rw [stressDiv_apply, Fin.sum_univ_three]
  have h0 : coordDeriv 0 (fun y : Vec3R ↦ σ₁₃ ![y 0, y 1]) x = coordDeriv 0 σ₁₃ ![x 0, x 1] := by
    simpa using coordDeriv_comp_proj3To2 h13 0
  have h1 : coordDeriv 1 (fun y : Vec3R ↦ σ₂₃ ![y 0, y 1]) x = coordDeriv 1 σ₂₃ ![x 0, x 1] := by
    simpa using coordDeriv_comp_proj3To2 h23 1
  have h2 : coordDeriv 2 (fun _ : Vec3R ↦ (0 : ℂ)) x = 0 := coordDeriv_const 2 0 x
  change coordDeriv 0 (fun y : Vec3R ↦ σ₁₃ ![y 0, y 1]) x +
      coordDeriv 1 (fun y : Vec3R ↦ σ₂₃ ![y 0, y 1]) x +
      coordDeriv 2 (fun _ : Vec3R ↦ (0 : ℂ)) x = _
  rw [h0, h1, h2, add_zero]

/-- Shear stress component $\sigma_{13}(x) = \frac{1}{\kappa^2 - \alpha^2}
(\kappa\,\partial_x U_3(x) + i\alpha\,\partial_y U_3(x))$. -/
noncomputable def gyrotropicStress13 (κ α : ℝ) (U₃ : Vec2R → ℂ) (x : Vec2R) : ℂ :=
  ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ *
    ((κ : ℂ) * coordDeriv 0 U₃ x + Complex.I * (α : ℂ) * coordDeriv 1 U₃ x)

lemma gyrotropicStress13_def (κ α : ℝ) (U₃ : Vec2R → ℂ) (x : Vec2R) :
    gyrotropicStress13 κ α U₃ x = ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ *
      ((κ : ℂ) * coordDeriv 0 U₃ x + Complex.I * (α : ℂ) * coordDeriv 1 U₃ x) := by rfl

@[simp, grind =] lemma gyrotropicStress13_apply (κ α : ℝ) (U₃ : Vec2R → ℂ) (x : Vec2R) :
    gyrotropicStress13 κ α U₃ x = ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ *
      ((κ : ℂ) * coordDeriv 0 U₃ x + Complex.I * (α : ℂ) * coordDeriv 1 U₃ x) := by rfl

/-- Shear stress component $\sigma_{23}(x) = \frac{1}{\kappa^2 - \alpha^2}
(-i\alpha\,\partial_x U_3(x) + \kappa\,\partial_y U_3(x))$ (`eq:vanishing_stress`). -/
noncomputable def gyrotropicStress23 (κ α : ℝ) (U₃ : Vec2R → ℂ) (x : Vec2R) : ℂ :=
  ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ *
    (-Complex.I * (α : ℂ) * coordDeriv 0 U₃ x + (κ : ℂ) * coordDeriv 1 U₃ x)

lemma gyrotropicStress23_def (κ α : ℝ) (U₃ : Vec2R → ℂ) (x : Vec2R) :
    gyrotropicStress23 κ α U₃ x = ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ *
      (-Complex.I * (α : ℂ) * coordDeriv 0 U₃ x + (κ : ℂ) * coordDeriv 1 U₃ x) := by rfl

@[simp, grind =] lemma gyrotropicStress23_apply (κ α : ℝ) (U₃ : Vec2R → ℂ) (x : Vec2R) :
    gyrotropicStress23 κ α U₃ x = ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ *
      (-Complex.I * (α : ℂ) * coordDeriv 0 U₃ x + (κ : ℂ) * coordDeriv 1 U₃ x) := by rfl

/-- Contraction of `gyrotropicStiffness2D κ α` with $\frac{1}{2}\nabla U_3$ yields
`![gyrotropicStress13 κ α U₃ x, gyrotropicStress23 κ α U₃ x]`. -/
theorem gyrotropicStiffness2D_mulVec_half_grad (κ α : ℝ) (U₃ : Vec2R → ℂ) (x : Vec2R) :
    gyrotropicStiffness2D κ α *ᵥ ((2⁻¹ : ℂ) • ![coordDeriv 0 U₃ x, coordDeriv 1 U₃ x]) =
      ![gyrotropicStress13 κ α U₃ x, gyrotropicStress23 κ α U₃ x] := by
  rw [gyrotropicStiffness2D_def, gyrotropicStress13_def, gyrotropicStress23_def]
  ext i; fin_cases i <;> · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- For $C^2$ $U_3$, mixed partials cancel via `coordDeriv_comm`, giving
$\partial_x \sigma_{13} + \partial_y \sigma_{23} = \frac{\kappa}{\kappa^2 - \alpha^2}
(\partial_x^2 U_3 + \partial_y^2 U_3)$. -/
theorem gyrotropic_stress_div_eq_laplacian (κ α : ℝ) {U₃ : Vec2R → ℂ} {x : Vec2R}
    (hU₃ : ContDiffAt ℝ 2 U₃ x) :
    coordDeriv 0 (gyrotropicStress13 κ α U₃) x +
        coordDeriv 1 (gyrotropicStress23 κ α U₃) x =
      ((κ / (κ ^ 2 - α ^ 2) : ℝ) : ℂ) *
        (coordDeriv 0 (coordDeriv 0 U₃) x + coordDeriv 1 (coordDeriv 1 U₃) x) := by
  have hd0 := differentiableAt_coordDeriv_of_contDiffAt 0 hU₃
  have hd1 := differentiableAt_coordDeriv_of_contDiffAt 1 hU₃
  have hs13 : coordDeriv 0 (gyrotropicStress13 κ α U₃) x =
      ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ * ((κ : ℂ) * coordDeriv 0 (coordDeriv 0 U₃) x +
        Complex.I * (α : ℂ) * coordDeriv 0 (coordDeriv 1 U₃) x) := by
    change coordDeriv 0 (fun y ↦ ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ *
      ((κ : ℂ) * coordDeriv 0 U₃ y + Complex.I * (α : ℂ) * coordDeriv 1 U₃ y)) x = _
    rw [coordDeriv_const_mul 0 _ ((hd0.const_mul _).fun_add (hd1.const_mul _)),
      coordDeriv_add 0 (hd0.const_mul _) (hd1.const_mul _),
      coordDeriv_const_mul 0 _ hd0, coordDeriv_const_mul 0 _ hd1]
  have hs23 : coordDeriv 1 (gyrotropicStress23 κ α U₃) x =
      ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ * (-Complex.I * (α : ℂ) * coordDeriv 1 (coordDeriv 0 U₃) x +
        (κ : ℂ) * coordDeriv 1 (coordDeriv 1 U₃) x) := by
    change coordDeriv 1 (fun y ↦ ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ *
      (-Complex.I * (α : ℂ) * coordDeriv 0 U₃ y + (κ : ℂ) * coordDeriv 1 U₃ y)) x = _
    rw [coordDeriv_const_mul 1 _ ((hd0.const_mul _).fun_add (hd1.const_mul _)),
      coordDeriv_add 1 (hd0.const_mul _) (hd1.const_mul _),
      coordDeriv_const_mul 1 _ hd0, coordDeriv_const_mul 1 _ hd1]
  rw [hs13, hs23, coordDeriv_comm 0 1 hU₃]; push_cast [div_eq_mul_inv]; ring

/-- Bulk elastic Helmholtz reduction (`eq:elastic_helmholtz`): for $C^2$ $U_3$ with
$\kappa \neq 0, \kappa^2 - \alpha^2 \neq 0$,
$\partial_x \sigma_{13} + \partial_y \sigma_{23} + \rho\omega^2 U_3 = 0 \iff
\partial_x^2 U_3 + \partial_y^2 U_3 + \frac{\rho\omega^2}{\kappa}(\kappa^2 - \alpha^2) U_3 = 0$.
-/
theorem gyrotropic_elastic_eom_iff_helmholtz {κ α ρ omega : ℝ} (hκ : κ ≠ 0)
    (hka : κ ^ 2 - α ^ 2 ≠ 0) {U₃ : Vec2R → ℂ} {x : Vec2R} (hU₃ : ContDiffAt ℝ 2 U₃ x) :
    coordDeriv 0 (gyrotropicStress13 κ α U₃) x +
        coordDeriv 1 (gyrotropicStress23 κ α U₃) x +
        ((ρ * omega ^ 2 : ℝ) : ℂ) * U₃ x = 0 ↔
      coordDeriv 0 (coordDeriv 0 U₃) x + coordDeriv 1 (coordDeriv 1 U₃) x +
        (((ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) : ℝ) : ℂ) * U₃ x = 0 := by
  rw [gyrotropic_stress_div_eq_laplacian κ α hU₃]
  have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hkaC : (κ : ℂ) ^ 2 - (α : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hka
  constructor <;> intro h
  · have hm := congrArg ((((κ ^ 2 - α ^ 2 : ℝ) : ℂ) / (κ : ℂ)) * ·) h
    simp only [mul_zero, mul_add] at hm; convert hm using 1; push_cast; field_simp [hκC, hkaC]
  · have hm := congrArg (((κ / (κ ^ 2 - α ^ 2) : ℝ) : ℂ) * ·) h
    simp only [mul_zero, mul_add] at hm; convert hm using 1; push_cast; field_simp [hκC, hkaC]

/-! ### 4. Vacuum-Interface One-Way Elastic Wave -/

/-- Vacuum-interface mode $U_3(x, y) = \exp(i k x + \beta y)$ decaying into $y < 0$ for $\beta > 0$.
-/
noncomputable def elasticInterfaceMode (k β : ℝ) (p : Vec2R) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (p 0 : ℂ) + (β : ℂ) * (p 1 : ℂ))

lemma elasticInterfaceMode_def (k β : ℝ) (p : Vec2R) :
    elasticInterfaceMode k β p =
      Complex.exp (Complex.I * (k : ℂ) * (p 0 : ℂ) + (β : ℂ) * (p 1 : ℂ)) := by rfl

@[simp, grind =] lemma elasticInterfaceMode_apply (k β : ℝ) (p : Vec2R) :
    elasticInterfaceMode k β p =
      Complex.exp (Complex.I * (k : ℂ) * (p 0 : ℂ) + (β : ℂ) * (p 1 : ℂ)) := by rfl

private noncomputable def interfacePhaseCLM (k β : ℝ) : Vec2R →L[ℝ] ℂ :=
  (Complex.I * (k : ℂ)) • Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
    (β : ℂ) • Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)

private lemma interfacePhaseCLM_apply (k β : ℝ) (p : Vec2R) :
    interfacePhaseCLM k β p = Complex.I * (k : ℂ) * (p 0 : ℂ) + (β : ℂ) * (p 1 : ℂ) := by
  simp [interfacePhaseCLM, Complex.real_smul, mul_assoc]

/-- `elasticInterfaceMode k β` is smooth ($C^\infty$) on $\mathbb{R}^2$. -/
theorem contDiff_elasticInterfaceMode (k β : ℝ) : ContDiff ℝ ⊤ (elasticInterfaceMode k β) := by
  have hfun : elasticInterfaceMode k β = fun p ↦ Complex.exp (interfacePhaseCLM k β p) := by
    ext p; simp only [elasticInterfaceMode_apply, interfacePhaseCLM_apply]
  rw [hfun]; exact (interfacePhaseCLM k β).contDiff.cexp

private lemma hasFDerivAt_elasticInterfaceMode (k β : ℝ) (p : Vec2R) :
    HasFDerivAt (elasticInterfaceMode k β)
      ((elasticInterfaceMode k β p) • interfacePhaseCLM k β) p := by
  have hfun : elasticInterfaceMode k β = Complex.exp ∘ interfacePhaseCLM k β := by
    ext q; simp only [Function.comp_apply, elasticInterfaceMode_apply, interfacePhaseCLM_apply]
  have hd := ((Complex.hasDerivAt_exp (interfacePhaseCLM k β p)).hasFDerivAt.restrictScalars ℝ).comp
    p (interfacePhaseCLM k β).hasFDerivAt
  rw [hfun]; refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [interfacePhaseCLM_apply, smul_eq_mul, mul_comm]

/-- First $x$-derivative $\partial_x U_3(p) = i k U_3(p)$ of `elasticInterfaceMode k β`. -/
theorem coordDeriv_zero_elasticInterfaceMode (k β : ℝ) (p : Vec2R) :
    coordDeriv 0 (elasticInterfaceMode k β) p =
      Complex.I * (k : ℂ) * elasticInterfaceMode k β p := by
  rw [coordDeriv_apply, (hasFDerivAt_elasticInterfaceMode k β p).fderiv]
  simp [smul_apply, smul_eq_mul, interfacePhaseCLM_apply, stdBasis_apply, mul_comm]

/-- First $y$-derivative $\partial_y U_3(p) = \beta U_3(p)$ of `elasticInterfaceMode k β`. -/
theorem coordDeriv_one_elasticInterfaceMode (k β : ℝ) (p : Vec2R) :
    coordDeriv 1 (elasticInterfaceMode k β) p = (β : ℂ) * elasticInterfaceMode k β p := by
  rw [coordDeriv_apply, (hasFDerivAt_elasticInterfaceMode k β p).fderiv]
  simp [smul_apply, smul_eq_mul, interfacePhaseCLM_apply, stdBasis_apply, mul_comm]

/-- Second $x$-derivative $\partial_x^2 U_3(p) = -k^2 U_3(p)$ of `elasticInterfaceMode k β`. -/
theorem coordDeriv_zero_zero_elasticInterfaceMode (k β : ℝ) (p : Vec2R) :
    coordDeriv 0 (coordDeriv 0 (elasticInterfaceMode k β)) p =
      -((k : ℂ) ^ 2) * elasticInterfaceMode k β p := by
  have hfun : coordDeriv 0 (elasticInterfaceMode k β) =
      fun q ↦ (Complex.I * (k : ℂ)) * elasticInterfaceMode k β q :=
    funext (coordDeriv_zero_elasticInterfaceMode k β)
  rw [hfun, coordDeriv_const_mul 0 _ (hasFDerivAt_elasticInterfaceMode k β p).differentiableAt,
    coordDeriv_zero_elasticInterfaceMode]
  calc (Complex.I * (k : ℂ)) * (Complex.I * (k : ℂ) * elasticInterfaceMode k β p)
      = Complex.I ^ 2 * (k : ℂ) ^ 2 * elasticInterfaceMode k β p := by ring
    _ = -((k : ℂ) ^ 2) * elasticInterfaceMode k β p := by rw [Complex.I_sq]; ring

/-- Second $y$-derivative $\partial_y^2 U_3(p) = \beta^2 U_3(p)$ of `elasticInterfaceMode k β`. -/
theorem coordDeriv_one_one_elasticInterfaceMode (k β : ℝ) (p : Vec2R) :
    coordDeriv 1 (coordDeriv 1 (elasticInterfaceMode k β)) p =
      (β : ℂ) ^ 2 * elasticInterfaceMode k β p := by
  have hfun : coordDeriv 1 (elasticInterfaceMode k β) =
      fun q ↦ (β : ℂ) * elasticInterfaceMode k β q :=
    funext (coordDeriv_one_elasticInterfaceMode k β)
  rw [hfun, coordDeriv_const_mul 1 _ (hasFDerivAt_elasticInterfaceMode k β p).differentiableAt,
    coordDeriv_one_elasticInterfaceMode]; ring

/-- Normal shear stress $\sigma_{23}(p) = \frac{\alpha k + \kappa \beta}{\kappa^2 - \alpha^2}
U_3(p)$ (`eq:vanishing_stress`). -/
theorem gyrotropicStress23_elasticInterfaceMode (κ α k β : ℝ) (p : Vec2R) :
    gyrotropicStress23 κ α (elasticInterfaceMode k β) p =
      ((κ ^ 2 - α ^ 2 : ℝ) : ℂ)⁻¹ *
        (((α * k + κ * β : ℝ) : ℂ) * elasticInterfaceMode k β p) := by
  rw [gyrotropicStress23_apply, coordDeriv_zero_elasticInterfaceMode,
    coordDeriv_one_elasticInterfaceMode]
  congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring

/-- Vacuum-interface boundary condition (`eq:vanishing_stress`): when $\kappa^2 - \alpha^2 \neq 0$,
$\sigma_{23}(p) = 0 \iff \alpha k + \kappa \beta = 0$. -/
theorem gyrotropicStress23_elasticInterfaceMode_eq_zero_iff {κ α k β : ℝ}
    (hka : κ ^ 2 - α ^ 2 ≠ 0) (p : Vec2R) :
    gyrotropicStress23 κ α (elasticInterfaceMode k β) p = 0 ↔ α * k + κ * β = 0 := by
  rw [gyrotropicStress23_elasticInterfaceMode]
  have hkaC : (κ : ℂ) ^ 2 - (α : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hka
  have hexp : elasticInterfaceMode k β p ≠ 0 := Complex.exp_ne_zero _
  simp only [mul_eq_zero, inv_eq_zero, Complex.ofReal_sub, Complex.ofReal_pow, hkaC, hexp,
    false_or, or_false, Complex.ofReal_eq_zero]

/-- Boundary-condition wavenumber relation (`eq:elastic_boundary_condition`): for $\alpha \neq 0$,
$\alpha k + \kappa \beta = 0 \iff k = -(\kappa / \alpha)\beta$, so for $\kappa > 0, \beta > 0$,
$\alpha > 0 \implies k < 0$ and $\alpha < 0 \implies k > 0$. -/
theorem elasticInterfaceMode_boundary_cond_iff {α κ k β : ℝ} (hα : α ≠ 0) :
    (α * k + κ * β = 0 ↔ k = -(κ / α) * β) ∧
      (0 < κ → 0 < β → α * k + κ * β = 0 → (0 < α → k < 0) ∧ (α < 0 → 0 < k)) := by
  have hiff : α * k + κ * β = 0 ↔ k = -(κ / α) * β := by
    constructor
    · intro h
      have hk : k = -(κ * β) / α := eq_div_of_mul_eq hα (by linarith)
      rw [hk]; ring
    · intro h; rw [h]; field_simp [hα]; ring
  refine ⟨hiff, fun hκ hβ hbc ↦ ?_⟩
  rw [hiff.mp hbc]
  exact ⟨fun hαp ↦ by nlinarith [div_pos hκ hαp],
    fun hαn ↦ by nlinarith [div_neg_of_pos_of_neg hκ hαn]⟩

/-- Helmholtz dispersion equivalence (`eq:elastic_one_way_dispersion`): `elasticInterfaceMode k β`
solves `eq:elastic_helmholtz` at $p$ iff
$k^2 - \beta^2 = \frac{\rho \omega^2}{\kappa}(\kappa^2 - \alpha^2)$. -/
theorem elasticInterfaceMode_helmholtz_iff {κ α ρ omega k β : ℝ} (p : Vec2R) :
    coordDeriv 0 (coordDeriv 0 (elasticInterfaceMode k β)) p +
        coordDeriv 1 (coordDeriv 1 (elasticInterfaceMode k β)) p +
        (((ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) : ℝ) : ℂ) * elasticInterfaceMode k β p = 0 ↔
      k ^ 2 - β ^ 2 = (ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) := by
  rw [coordDeriv_zero_zero_elasticInterfaceMode, coordDeriv_one_one_elasticInterfaceMode]
  have hexp : elasticInterfaceMode k β p ≠ 0 := Complex.exp_ne_zero _
  have hfac : -((k : ℂ) ^ 2) * elasticInterfaceMode k β p +
        (β : ℂ) ^ 2 * elasticInterfaceMode k β p +
        (((ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) : ℝ) : ℂ) * elasticInterfaceMode k β p =
      (((-(k ^ 2 - β ^ 2) + (ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) : ℝ) : ℂ)) *
        elasticInterfaceMode k β p := by push_cast; ring
  rw [hfac, mul_eq_zero, or_iff_left hexp, Complex.ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- Equation-of-motion dispersion equivalence for `elasticInterfaceMode k β` when
$\kappa \neq 0, \kappa^2 - \alpha^2 \neq 0$. -/
theorem elasticInterfaceMode_eom_iff {κ α ρ omega k β : ℝ} (hκ : κ ≠ 0) (hka : κ ^ 2 - α ^ 2 ≠ 0)
    (p : Vec2R) :
    coordDeriv 0 (gyrotropicStress13 κ α (elasticInterfaceMode k β)) p +
        coordDeriv 1 (gyrotropicStress23 κ α (elasticInterfaceMode k β)) p +
        ((ρ * omega ^ 2 : ℝ) : ℂ) * elasticInterfaceMode k β p = 0 ↔
      k ^ 2 - β ^ 2 = (ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) := by
  have hcd : ContDiffAt ℝ 2 (elasticInterfaceMode k β) p :=
    (contDiff_elasticInterfaceMode k β).contDiffAt.of_le (by simp)
  rw [gyrotropic_elastic_eom_iff_helmholtz hκ hka hcd, elasticInterfaceMode_helmholtz_iff p]

/-- Unidirectional interface dispersion (`eq:elastic_one_way_dispersion`): combining
$\sigma_{23}(p) = 0$ with `eq:elastic_helmholtz` for
$\beta > 0, \kappa > 0, \omega > 0, \rho \ge 0, \alpha \neq 0, \kappa^2 - \alpha^2 \neq 0$ gives
$k^2 = \rho \kappa \omega^2$ and $k = -\mathrm{sign}(\alpha)\sqrt{\rho \kappa}\,\omega$. -/
theorem elasticInterfaceMode_one_way_dispersion {κ α ρ omega k β : ℝ}
    (hκ : 0 < κ) (hω : 0 < omega) (hρ : 0 ≤ ρ) (hβ : 0 < β) (hα : α ≠ 0)
    (hka : κ ^ 2 - α ^ 2 ≠ 0) {p : Vec2R}
    (hbc : gyrotropicStress23 κ α (elasticInterfaceMode k β) p = 0)
    (hhelm : coordDeriv 0 (coordDeriv 0 (elasticInterfaceMode k β)) p +
      coordDeriv 1 (coordDeriv 1 (elasticInterfaceMode k β)) p +
      (((ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) : ℝ) : ℂ) * elasticInterfaceMode k β p = 0) :
    k ^ 2 = ρ * κ * omega ^ 2 ∧ k = -realSign α * Real.sqrt (ρ * κ) * omega := by
  have hal := (gyrotropicStress23_elasticInterfaceMode_eq_zero_iff hka p).mp hbc
  have hk_bc := (elasticInterfaceMode_boundary_cond_iff hα).1.mp hal
  have hdisp := (elasticInterfaceMode_helmholtz_iff (κ := κ) (α := α) (ρ := ρ) (omega := omega)
    p).mp hhelm
  have hβ2 : β ^ 2 = ρ * omega ^ 2 * α ^ 2 / κ := by
    have h1 : k ^ 2 - β ^ 2 = (β ^ 2 / α ^ 2) * (κ ^ 2 - α ^ 2) := by
      rw [hk_bc]; field_simp [hα]
    rw [h1] at hdisp
    have hmul := congrArg (α ^ 2 * ·) hdisp
    field_simp [hα, hκ.ne'] at hmul
    exact (eq_div_iff hκ.ne').mpr (by linarith)
  have hk2 : k ^ 2 = ρ * κ * omega ^ 2 := by
    rw [hk_bc, mul_pow, neg_sq, div_pow, hβ2]; field_simp [hα, hκ.ne']
  have hrt_sq : (Real.sqrt (ρ * κ) * omega) ^ 2 = ρ * κ * omega ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hρ hκ.le)]
  have hrt_nn : 0 ≤ Real.sqrt (ρ * κ) * omega := mul_nonneg (Real.sqrt_nonneg _) hω.le
  refine ⟨hk2, ?_⟩
  rcases lt_or_gt_of_ne hα with hαn | hαp
  · have hkp := ((elasticInterfaceMode_boundary_cond_iff hα).2 hκ hβ hal).2 hαn
    have hkeq : k = Real.sqrt (ρ * κ) * omega := by nlinarith [hk2, hrt_sq, hkp, hrt_nn]
    rw [realSign_of_neg hαn, hkeq]; ring
  · have hkn := ((elasticInterfaceMode_boundary_cond_iff hα).2 hκ hβ hal).1 hαp
    have hkeq : -k = Real.sqrt (ρ * κ) * omega := by nlinarith [hk2, hrt_sq, hkn, hrt_nn]
    rw [realSign_of_pos hαp]; linarith

/-- For $\alpha > 0$, $k = -\sqrt{\rho\kappa}\,\omega$ is independent of $\alpha$
(`eq:elastic_one_way_dispersion`). -/
theorem elasticInterfaceMode_one_way_dispersion_pos {κ α ρ omega k β : ℝ}
    (hκ : 0 < κ) (hω : 0 < omega) (hρ : 0 ≤ ρ) (hβ : 0 < β) (hα : 0 < α)
    (hka : κ ^ 2 - α ^ 2 ≠ 0) {p : Vec2R}
    (hbc : gyrotropicStress23 κ α (elasticInterfaceMode k β) p = 0)
    (hhelm : coordDeriv 0 (coordDeriv 0 (elasticInterfaceMode k β)) p +
      coordDeriv 1 (coordDeriv 1 (elasticInterfaceMode k β)) p +
      (((ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) : ℝ) : ℂ) * elasticInterfaceMode k β p = 0) :
    k = -Real.sqrt (ρ * κ) * omega := by
  have hk := (elasticInterfaceMode_one_way_dispersion hκ hω hρ hβ hα.ne' hka hbc hhelm).2
  rw [realSign_of_pos hα] at hk; linarith

/-- Non-vacuity witness: for $\kappa > 0, \omega > 0, \rho > 0, \alpha \neq 0,
\kappa^2 - \alpha^2 \neq 0$, there exist $k$ and $\beta > 0$ solving $\sigma_{23} = 0$ and
`eq:elastic_helmholtz` everywhere on $\mathbb{R}^2$. -/
theorem elasticInterfaceMode_exists_solution {κ α ρ omega : ℝ}
    (hκ : 0 < κ) (hω : 0 < omega) (hρ : 0 < ρ) (hα : α ≠ 0) (hka : κ ^ 2 - α ^ 2 ≠ 0) :
    ∃ k β : ℝ, 0 < β ∧
      (∀ p : Vec2R, gyrotropicStress23 κ α (elasticInterfaceMode k β) p = 0) ∧
      (∀ p : Vec2R, coordDeriv 0 (coordDeriv 0 (elasticInterfaceMode k β)) p +
        coordDeriv 1 (coordDeriv 1 (elasticInterfaceMode k β)) p +
        (((ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) : ℝ) : ℂ) * elasticInterfaceMode k β p = 0) := by
  let β : ℝ := |α| * omega * Real.sqrt (ρ / κ)
  let k : ℝ := -realSign α * Real.sqrt (ρ * κ) * omega
  have hβ : 0 < β := mul_pos (mul_pos (abs_pos.mpr hα) hω) (Real.sqrt_pos.mpr (div_pos hρ hκ))
  have hsqrt : κ * Real.sqrt (ρ / κ) = Real.sqrt (ρ * κ) := by
    calc κ * Real.sqrt (ρ / κ) = Real.sqrt (κ ^ 2) * Real.sqrt (ρ / κ) := by
          rw [Real.sqrt_sq hκ.le]
      _ = Real.sqrt (κ ^ 2 * (ρ / κ)) := (Real.sqrt_mul (sq_nonneg κ) _).symm
      _ = Real.sqrt (ρ * κ) := by congr 1; field_simp [hκ.ne']
  have hsign : α * realSign α = |α| := by
    rcases lt_or_gt_of_ne hα with h | h <;> [rw [realSign_of_neg h, abs_of_neg h];
      rw [realSign_of_pos h, abs_of_pos h]] <;> ring
  have hbc_alg : α * k + κ * β = 0 := by
    calc α * k + κ * β = -(α * realSign α) * Real.sqrt (ρ * κ) * omega +
            |α| * omega * (κ * Real.sqrt (ρ / κ)) := by dsimp [k, β]; ring
      _ = 0 := by rw [hsign, hsqrt]; ring
  have hdisp_alg : k ^ 2 - β ^ 2 = (ρ * omega ^ 2 / κ) * (κ ^ 2 - α ^ 2) := by
    have hsign2 : realSign α ^ 2 = 1 := by rcases lt_or_gt_of_ne hα with h | h <;> simp [h]
    have hk2 : k ^ 2 = ρ * κ * omega ^ 2 := by
      calc k ^ 2 = realSign α ^ 2 * Real.sqrt (ρ * κ) ^ 2 * omega ^ 2 := by dsimp [k]; ring
        _ = ρ * κ * omega ^ 2 := by rw [hsign2, Real.sq_sqrt (mul_pos hρ hκ).le]; ring
    have hβ2 : β ^ 2 = α ^ 2 * omega ^ 2 * (ρ / κ) := by
      calc β ^ 2 = |α| ^ 2 * omega ^ 2 * Real.sqrt (ρ / κ) ^ 2 := by dsimp [β]; ring
        _ = α ^ 2 * omega ^ 2 * (ρ / κ) := by rw [sq_abs, Real.sq_sqrt (div_pos hρ hκ).le]
    rw [hk2, hβ2]; field_simp [hκ.ne']
  exact ⟨k, β, hβ, fun p ↦ (gyrotropicStress23_elasticInterfaceMode_eq_zero_iff hka p).mpr hbc_alg,
    fun p ↦ (elasticInterfaceMode_helmholtz_iff p).mpr hdisp_alg⟩

/-- At $\alpha = \kappa \neq 0$ with $\alpha k + \kappa \beta = 0$ ($k = -\beta$),
`elasticInterfaceMode k β` equals $\exp(-i\beta(x + i y))$, satisfying `wirtingerDbar U₃ = 0`,
vanishing `TauCeti.dbarAt`, and global complex analyticity in $z = x + i y$. -/
theorem elasticInterfaceMode_zero_index_holomorphic {κ α k β : ℝ}
    (hκ : κ ≠ 0) (hακ : α = κ) (hbc : α * k + κ * β = 0) :
    (∀ p : Vec2R, elasticInterfaceMode k β p =
        Complex.exp (-Complex.I * (β : ℂ) * planarComplexEquiv p)) ∧
      wirtingerDbar (elasticInterfaceMode k β) = 0 ∧
      (∀ z : ℂ,
        TauCeti.dbarAt (fun w ↦ elasticInterfaceMode k β (planarComplexEquiv.symm w)) z = 0) ∧
      Differentiable ℂ (fun w ↦ elasticInterfaceMode k β (planarComplexEquiv.symm w)) ∧
      (∀ z : ℂ, AnalyticAt ℂ (fun w ↦ elasticInterfaceMode k β (planarComplexEquiv.symm w)) z) := by
  have hk : k = -β := by
    rw [hακ] at hbc
    have hsum : κ * (k + β) = 0 := by linarith
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsum).resolve_left hκ)
  have hmode : ∀ p : Vec2R, elasticInterfaceMode k β p =
      Complex.exp (-Complex.I * (β : ℂ) * planarComplexEquiv p) := fun p ↦ by
    rw [elasticInterfaceMode_apply, planarComplexEquiv_apply, hk]
    congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hdbar : wirtingerDbar (elasticInterfaceMode k β) = 0 := by
    ext p
    rw [Pi.zero_apply, wirtingerDbar_apply, coordDeriv_zero_elasticInterfaceMode,
      coordDeriv_one_elasticInterfaceMode, hk]
    push_cast; ring
  have hcomp_eq : (fun w : ℂ ↦ elasticInterfaceMode k β (planarComplexEquiv.symm w)) =
      fun w ↦ Complex.exp (-Complex.I * (β : ℂ) * w) := funext fun w ↦ by
    have hp := hmode (planarComplexEquiv.symm w); rwa [planarComplexEquiv.apply_symm_apply] at hp
  have hdiffC :
      Differentiable ℂ (fun w ↦ elasticInterfaceMode k β (planarComplexEquiv.symm w)) := by
    rw [hcomp_eq]; exact (differentiable_id.const_mul (-Complex.I * (β : ℂ))).cexp
  refine ⟨hmode, hdbar, fun z ↦ ?_, hdiffC,
    fun z ↦ hdiffC.differentiableOn.analyticAt Filter.univ_mem⟩
  have hpz : planarComplexEquiv (planarComplexEquiv.symm z) = z :=
    planarComplexEquiv.apply_symm_apply z
  rw [← hpz]
  exact (dbarAt_comp_planarComplexEquiv_symm_eq_zero_iff
    (hasFDerivAt_elasticInterfaceMode k β (planarComplexEquiv.symm z)).differentiableAt).mpr
    (congrFun hdbar _)

end Papers.arxiv_2202_08643
