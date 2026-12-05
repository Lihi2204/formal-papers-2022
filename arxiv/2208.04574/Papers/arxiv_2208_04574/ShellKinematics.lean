module

/- Source paper provenance: adapted from Ionel-Dumitrel Ghiba, Mircea Birsan, and Patrizio Neff,
"A linear isotropic Cosserat shell model including terms up to O(h^5). Existence and uniqueness",
arXiv:2208.04574 (https://arxiv.org/abs/2208.04574), dedicated to the public domain under
CC0 1.0 (http://creativecommons.org/publicdomain/zero/1.0/). -/

public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import Papers.arxiv_2208_04574.EnergyCoercivity
public import Papers.arxiv_2208_04574.ShellGeometry

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.2 Shell Kinematics and Canonical Sobolev / `L²` Spaces

Reference-shell parametrization `\eqref{defTheta}` and 8-parameter quadratic thickness ansatz
`\eqref{ansatz}`–`\eqref{final_rho}`, together with the canonical Hilbert admissible space
`\mathcal{A}_{\mathrm{lin}} = H^1_0(\omega; \mathbb{R}^3) \times H^1_0(\omega; \mathbb{R}^3)`
(`\eqref{21lin}`), `L²(\omega; \mathbb{R}^{3\times 3})` matrix spaces, bounded-`L^\infty`
multipliers, and continuous matrix algebraic projections (`sym`, `skew`, `tr`, `dev sym`) over
`TauCeti.W1p0 volume ω 2`
(`linear-models.tex`, Sections 2.2, 2.3, and 3.2–3.3).

## Main declarations

- **Section 2.2 shell kinematics**: `projPlaneL`, `shellRefMap`, `hasFDerivAt_shellRefMap_zero`,
  `rhoMemb`, `rhoBend`, `rhoMemb_ref`, `rhoBend_ref`, `quadraticAnsatz`, `quadraticAnsatz_zero`,
  `hasDerivAt_quadraticAnsatz_zero`, `rcondh5_implies_ch5in`.
- **Canonical admissible & `L²` spaces**: `ShellH10`, `AdmissibleSpace`, `ShellL2`, `ShellL2Mat`,
  `admissibleDispL`, `admissibleRotL`, `shellH10InclL`, `norm_shellH10InclL`, `shellValL`,
  `shellDerivL`, `norm_admissible_sq`, `norm_shellH10_sq`, `shellL2MatMkL`, `shellL2MatEval`,
  `inner_shellL2Mat_eq_integral`, `norm_shellL2Mat_sq_eq_integral`.
- **Bounded multipliers & `L²` projections**: `mulBoundedLpL`, `mulScalarMatL`, `mulMatLeftL`,
  `mulMatRightL`, `transposeL2MatL`, `symL2MatL`, `skewL2MatL`, `traceL2MatL`, `devSymL2MatL`,
  and their almost-everywhere evaluation lemmas.
- **Weighted `L²` bilinear builders**: `weightedMatInnerBilinL`, `weightedScalarInnerBilinL`,
  `weightedMatInnerBilinL_eq_integral`, `weightedScalarInnerBilinL_eq_integral`,
  `integrable_weightedMatInner`, `integrable_weightedScalarInner`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  - Section 2.2 (`lines 221–259`, `\eqref{defTheta}`, `\eqref{ansatz}`, `\eqref{final_rho}`).
  - Section 2.3 (`lines 369–371`, `\eqref{ch5in}`).
  - Sections 3.2–3.3 (`lines 799–841`, `\eqref{21lin}`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Section 2.2 Shell Kinematics (`\eqref{defTheta}`, `\eqref{ansatz}`,
`\eqref{final_rho}`) -/

section ShellKinematics

/-- Orthogonal coordinate projection from `\mathbb{R}^3` onto the midsurface plane
`\mathbb{R}^2`. -/
def projPlaneL : ℝ³ →L[ℝ] ℝ² :=
  (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 0).smulRight (EuclideanSpace.single 0 1) +
    (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 1).smulRight (EuclideanSpace.single 1 1)

@[simp]
theorem projPlaneL_apply (p : ℝ³) : projPlaneL p = WithLp.toLp 2 ![p 0, p 1] := by
  ext i; fin_cases i <;> simp [projPlaneL]

/-- Reference-shell parametrization `\Theta(x_1, x_2, x_3) = y_0(x_1, x_2) + x_3 n_0(x_1, x_2)`
(`\eqref{defTheta}`). -/
def shellRefMap (y₀ : ℝ² → ℝ³) (p : ℝ³) : ℝ³ :=
  y₀ (projPlaneL p) + p 2 • ParametricSurface.unitNormal y₀ (projPlaneL p)

theorem shellRefMap_def (y₀ : ℝ² → ℝ³) (p : ℝ³) :
    shellRefMap y₀ p =
      y₀ (WithLp.toLp 2 ![p 0, p 1]) +
        p 2 • ParametricSurface.unitNormal y₀ (WithLp.toLp 2 ![p 0, p 1]) := by
  simp [shellRefMap]

/-- At `x_3 = 0`, the Fréchet derivative of `\Theta` maps the standard basis vectors of
`\mathbb{R}^3` to the columns `(a_1 \mid a_2 \mid n_0)` of `gradTheta0 y₀ x` (`\eqref{defTheta}`).
-/
theorem hasFDerivAt_shellRefMap_zero {y₀ : ℝ² → ℝ³} {x : ℝ²}
    (hy₀ : ContDiffAt ℝ 2 y₀ x) (hnc : ParametricSurface.normalCross y₀ x ≠ 0) :
    let p₀ : ℝ³ := WithLp.toLp 2 ![x 0, x 1, 0]
    let L : ℝ³ →L[ℝ] ℝ³ :=
      (fderiv ℝ y₀ x).comp projPlaneL +
        (PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) 2).smulRight (ParametricSurface.unitNormal y₀ x)
    HasFDerivAt (shellRefMap y₀) L p₀ ∧
      ∀ i j : Fin 3, (L (EuclideanSpace.single j 1)) i = gradTheta0 y₀ x i j := by
  intro p₀ L
  have hp₀_proj : projPlaneL p₀ = x := by ext i; fin_cases i <;> simp [p₀]
  have hp₀_two : p₀ 2 = 0 := by simp [p₀]
  have hfn : shellRefMap y₀ =
      fun p : ℝ³ ↦ y₀ (projPlaneL p) +
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2 p) •
          ParametricSurface.unitNormal y₀ (projPlaneL p) :=
    rfl
  have hd_y₀ : HasFDerivAt (fun p ↦ y₀ (projPlaneL p)) ((fderiv ℝ y₀ x).comp projPlaneL) p₀ := by
    have hy_diff : HasFDerivAt y₀ (fderiv ℝ y₀ x) (projPlaneL p₀) := by
      rw [hp₀_proj]
      exact (hy₀.differentiableAt (by simp)).hasFDerivAt
    exact hy_diff.comp p₀ projPlaneL.hasFDerivAt
  have hd_n : HasFDerivAt (fun p ↦ ParametricSurface.unitNormal y₀ (projPlaneL p))
      ((fderiv ℝ (ParametricSurface.unitNormal y₀) x).comp projPlaneL) p₀ := by
    have hn_diff : HasFDerivAt (ParametricSurface.unitNormal y₀)
        (fderiv ℝ (ParametricSurface.unitNormal y₀) x) (projPlaneL p₀) := by
      rw [hp₀_proj]
      exact (differentiableAt_unitNormal hy₀ hnc).hasFDerivAt
    exact hn_diff.comp p₀ projPlaneL.hasFDerivAt
  have hd_p2 : HasFDerivAt
      (fun p : ℝ³ ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2 p)
      (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2) p₀ :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
  have hd_prod := hd_p2.smul hd_n
  rw [PiLp.proj_apply, hp₀_two, hp₀_proj, zero_smul, zero_add] at hd_prod
  refine ⟨hfn ▸ hd_y₀.add hd_prod, fun i j ↦ ?_⟩
  fin_cases j
  · have h1 : projPlaneL (EuclideanSpace.single (0 : Fin 3) 1) = EuclideanSpace.single 0 1 := by
      ext k; fin_cases k <;> simp
    simp [L, h1, appendCol_apply, gradSurfaceMat_apply, ParametricSurface.paramTangent_def]
  · have h1 : projPlaneL (EuclideanSpace.single (1 : Fin 3) 1) = EuclideanSpace.single 1 1 := by
      ext k; fin_cases k <;> simp
    simp [L, h1, appendCol_apply, gradSurfaceMat_apply, ParametricSurface.paramTangent_def]
  · have h1 : projPlaneL (EuclideanSpace.single (2 : Fin 3) 1) = 0 := by
      ext k; fin_cases k <;> simp
    simp [L, h1, appendCol_apply, unitNormalVec_apply]

/-- Symmetric through-thickness stretch `\varrho_m` (`\eqref{final_rho}`, line 257). -/
def rhoMemb (μ lam : ℝ) (Qbar : Matrix (Fin 3) (Fin 3) ℝ) (mGrad : Matrix (Fin 3) (Fin 2) ℝ)
    (gradThetaInv : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  1 - (lam / (lam + 2 * μ)) * ((Qbarᵀ * appendZero mGrad * gradThetaInv).trace - 2)

/-- Asymmetric through-thickness stretch `\varrho_b` (`\eqref{final_rho}`, line 258). -/
def rhoBend (μ lam : ℝ) (Qbar : Matrix (Fin 3) (Fin 3) ℝ)
    (qNormalGrad mGrad gradN0Mat : Matrix (Fin 3) (Fin 2) ℝ)
    (gradThetaInv : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  -(lam / (lam + 2 * μ)) * (Qbarᵀ * appendZero qNormalGrad * gradThetaInv).trace +
    (lam / (lam + 2 * μ)) *
      (Qbarᵀ * appendZero mGrad * gradThetaInv * (appendZero gradN0Mat * gradThetaInv)).trace

/-- At the undeformed reference state `(m = y_0, \overline{Q}_{e,s} = I_3)`, `\varrho_m = 1`. -/
theorem rhoMemb_ref {y₀ : ℝ² → ℝ³} {x : ℝ²} (hnc : ParametricSurface.normalCross y₀ x ≠ 0)
    (μ lam : ℝ) :
    rhoMemb μ lam 1 (gradSurfaceMat y₀ x) (gradTheta0 y₀ x)⁻¹ = 1 := by
  have hA : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * appendZero (gradSurfaceMat y₀ x) *
      (gradTheta0 y₀ x)⁻¹ = tensorA y₀ x := by
    rw [Matrix.transpose_one, Matrix.one_mul, tensorA_def]
  rw [rhoMemb, hA, trace_tensorA_eq_two hnc, sub_self, mul_zero, sub_zero]

/-- At the undeformed reference state `(m = y_0, \overline{Q}_{e,s} = I_3)`, `\varrho_b = 0`. -/
theorem rhoBend_ref {y₀ : ℝ² → ℝ³} {x : ℝ²} (hy₀ : ContDiffAt ℝ 2 y₀ x)
    (hnc : ParametricSurface.normalCross y₀ x ≠ 0) (μ lam : ℝ) :
    rhoBend μ lam 1 (gradN0 y₀ x) (gradSurfaceMat y₀ x) (gradN0 y₀ x) (gradTheta0 y₀ x)⁻¹ = 0 := by
  have h1 : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * appendZero (gradN0 y₀ x) *
      (gradTheta0 y₀ x)⁻¹ = -tensorB y₀ x := by
    rw [Matrix.transpose_one, Matrix.one_mul, tensorB_def, neg_neg]
  have h2 : (1 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * appendZero (gradSurfaceMat y₀ x) *
      (gradTheta0 y₀ x)⁻¹ * (appendZero (gradN0 y₀ x) * (gradTheta0 y₀ x)⁻¹) =
      tensorA y₀ x * (-tensorB y₀ x) := by
    rw [Matrix.transpose_one, Matrix.one_mul, ← tensorA_def, tensorB_def, neg_neg]
  rw [rhoBend, h1, h2, Matrix.mul_neg, tensorA_mul_tensorB hy₀ hnc]
  ring

/-- 8-parameter quadratic thickness ansatz `\varphi_s(x_1, x_2, x_3)` (`\eqref{ansatz}`). -/
def quadraticAnsatz (m vDir : Fin 3 → ℝ) (ϱm ϱb x₃ : ℝ) : Fin 3 → ℝ :=
  m + (x₃ * ϱm + (x₃ ^ 2 / 2) * ϱb) • vDir

@[simp]
theorem quadraticAnsatz_zero (m vDir : Fin 3 → ℝ) (ϱm ϱb : ℝ) :
    quadraticAnsatz m vDir ϱm ϱb 0 = m := by
  simp [quadraticAnsatz]

/-- Normal thickness derivative of `\varphi_s` at `x_3 = 0` equals `\varrho_m v` (`\eqref{ansatz}`).
-/
theorem hasDerivAt_quadraticAnsatz_zero (m vDir : Fin 3 → ℝ) (ϱm ϱb : ℝ) :
    HasDerivAt (fun x₃ ↦ quadraticAnsatz m vDir ϱm ϱb x₃) (ϱm • vDir) 0 := by
  have hpoly : HasDerivAt (fun x₃ : ℝ ↦ x₃ * ϱm + (x₃ ^ 2 / 2) * ϱb) ϱm 0 := by
    have h1 : HasDerivAt (fun x₃ : ℝ ↦ x₃ * ϱm) (1 * ϱm) 0 :=
      (hasDerivAt_id (0 : ℝ)).mul_const ϱm
    have h2 : HasDerivAt (fun x₃ : ℝ ↦ (x₃ ^ 2 / 2) * ϱb) ((2 * (0 : ℝ) ^ 1 / 2) * ϱb) 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).mul_const ϱb
    simpa [one_mul, zero_pow] using h1.fun_add h2
  have hsmul : HasDerivAt (fun x₃ : ℝ ↦ (x₃ * ϱm + (x₃ ^ 2 / 2) * ϱb) • vDir) (ϱm • vDir) 0 :=
    hpoly.smul_const vDir
  simpa [quadraticAnsatz] using (hasDerivAt_const (0 : ℝ) m).fun_add hsmul

/-- The $O(h^5)$ thickness condition `\eqref{rcondh5}` strictly implies `\eqref{ch5in}`
(`h max |\kappa_i| < 2`). -/
theorem rcondh5_implies_ch5in {h α κ₁ κ₂ : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < √(2 / 3 * (29 - √761))) (hκ : h * max |κ₁| |κ₂| < α) :
    h * max |κ₁| |κ₂| < 2 := by
  have h761_gt : (55 / 2 : ℝ) < √761 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hα_sq : α ^ 2 < 2 / 3 * (29 - √761) := by
    simpa [sq] using (Real.lt_sqrt hα₀.le).mp hα₁
  have hα_lt_one : α < 1 := by nlinarith
  linarith

end ShellKinematics

/-! ### 2. Canonical Sobolev Admissible Space `\mathcal{A}_{\mathrm{lin}}` and `L²` Carriers -/

section AdmissibleSpaceAndL2

/-- Vector-valued zero-boundary Sobolev space `H^1_0(\omega; \mathbb{R}^3)`. -/
abbrev ShellH10 (ω : Opens ℝ²) := PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p0 volume ω 2)

/-- Admissible displacement-rotation Hilbert space `\mathcal{A}_{\mathrm{lin}} =
H^1_0(\omega; \mathbb{R}^3) \times H^1_0(\omega; \mathbb{R}^3)` (`\eqref{21lin}`). -/
abbrev AdmissibleSpace (ω : Opens ℝ²) := WithLp 2 (ShellH10 ω × ShellH10 ω)

/-- Ambient scalar `L^2(\omega)` space. -/
abbrev ShellL2 (ω : Opens ℝ²) := Lp ℝ 2 (volume.restrict (ω : Set ℝ²))

/-- Ambient matrix-valued `L^2(\omega; \mathbb{R}^{3 \times 3})` Hilbert space. -/
abbrev ShellL2Mat (ω : Opens ℝ²) :=
  PiLp 2 (fun _ : Fin 3 ↦ PiLp 2 (fun _ : Fin 3 ↦ ShellL2 ω))

variable {ω : Opens ℝ²}

/-- Projection from `\mathcal{A}_{\mathrm{lin}}` onto the displacement `v \in H^1_0`. -/
def admissibleDispL : AdmissibleSpace ω →L[ℝ] ShellH10 ω :=
  WithLp.fstL 2 ℝ (ShellH10 ω) (ShellH10 ω)

/-- Projection from `\mathcal{A}_{\mathrm{lin}}` onto the microrotation `\vartheta \in H^1_0`. -/
def admissibleRotL : AdmissibleSpace ω →L[ℝ] ShellH10 ω :=
  WithLp.sndL 2 ℝ (ShellH10 ω) (ShellH10 ω)

@[simp]
theorem admissibleDispL_apply (u : AdmissibleSpace ω) : admissibleDispL u = u.fst := by rfl

@[simp]
theorem admissibleRotL_apply (u : AdmissibleSpace ω) : admissibleRotL u = u.snd := by rfl

private def piLpMapL_shell {d : ℕ} {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    PiLp 2 (fun _ : Fin d ↦ X) →L[ℝ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ T (u i))
      map_add' := fun _ _ ↦ PiLp.ext fun _ ↦ map_add T _ _
      map_smul' := fun c _ ↦ PiLp.ext fun _ ↦ map_smul T c _ }
    ‖T‖ fun u ↦ le_of_sq_le_sq (by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (u i)) 2).trans_eq (mul_pow _ _ 2))
      (mul_nonneg (norm_nonneg T) (norm_nonneg u))

/-- Canonical isometric embedding `H^1_0(\omega; \mathbb{R}^3) \to H^1(\omega; \mathbb{R}^3)`. -/
def shellH10InclL :
    ShellH10 ω →L[ℝ] PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p volume ω 2) :=
  piLpMapL_shell (TauCeti.w1p0Submodule volume ω 2).toSubmodule.subtypeL

@[simp]
theorem shellH10InclL_apply (w : ShellH10 ω) (i : Fin 3) :
    shellH10InclL w i = (w i : TauCeti.W1p volume ω 2) := by rfl

theorem norm_shellH10InclL (w : ShellH10 ω) : ‖shellH10InclL w‖ = ‖w‖ := by
  have hsq : ‖shellH10InclL w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg w))
    (le_of_sq_le_sq hsq.ge (norm_nonneg (shellH10InclL w)))

/-- Value component `w_i \in L^2(\omega)` of `w \in H^1_0(\omega; \mathbb{R}^3)`. -/
def shellValL (i : Fin 3) : ShellH10 ω →L[ℝ] ShellL2 ω :=
  TauCeti.W1p.valueL.comp
    ((PiLp.proj 2 (fun _ : Fin 3 ↦ TauCeti.W1p volume ω 2) i).comp shellH10InclL)

/-- Weak partial derivative `\partial_\alpha w_i \in L^2(\omega)` of
`w \in H^1_0(\omega; \mathbb{R}^3)`. -/
def shellDerivL (i : Fin 3) (α : Fin 2) : ShellH10 ω →L[ℝ] ShellL2 ω :=
  (TauCeti.PDE.w1pPartialDerivL α).comp
    ((PiLp.proj 2 (fun _ : Fin 3 ↦ TauCeti.W1p volume ω 2) i).comp shellH10InclL)

@[simp]
theorem shellValL_apply (w : ShellH10 ω) (i : Fin 3) :
    shellValL i w = TauCeti.W1p.value (w i : TauCeti.W1p volume ω 2) :=
  TauCeti.W1p.valueL_apply _

@[simp]
theorem shellDerivL_apply (w : ShellH10 ω) (i : Fin 3) (α : Fin 2) :
    shellDerivL i α w = TauCeti.PDE.w1pPartialDerivL α (w i : TauCeti.W1p volume ω 2) := by rfl

/-- Squared Hilbert norm decomposition on `\mathcal{A}_{\mathrm{lin}}`. -/
theorem norm_admissible_sq (u : AdmissibleSpace ω) :
    ‖u‖ ^ 2 = ‖u.fst‖ ^ 2 + ‖u.snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 u

private lemma w1p_norm_sq_eq_val_add_deriv (u : TauCeti.W1p volume ω 2) :
    ‖u‖ ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 + ∑ α : Fin 2, ‖TauCeti.PDE.w1pPartialDerivL α u‖ ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
    ← @TauCeti.PDE.sum_norm_sq_w1pPartialDerivL_eq 2 ω u]

private lemma norm_shellH10_sq_aux (w : ShellH10 ω) :
    ‖w‖ ^ 2 = ∑ i : Fin 3, ‖(w i : TauCeti.W1p volume ω 2)‖ ^ 2 := by
  rw [← norm_shellH10InclL w, PiLp.norm_sq_eq_of_L2 _ (shellH10InclL w)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [shellH10InclL_apply]

/-- Squared `H^1_0(\omega; \mathbb{R}^3)` norm decomposition into value and weak derivatives. -/
theorem norm_shellH10_sq (w : ShellH10 ω) :
    ‖w‖ ^ 2 = ∑ i : Fin 3, (‖shellValL i w‖ ^ 2 + ∑ α : Fin 2, ‖shellDerivL i α w‖ ^ 2) := by
  refine (norm_shellH10_sq_aux w).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simpa only [shellValL_apply, shellDerivL_apply] using
    w1p_norm_sq_eq_val_add_deriv (w i : TauCeti.W1p volume ω 2)

/-- Continuous linear assembly from `(Fin 3 → Fin 3 → ShellL2 ω)` to `ShellL2Mat ω`. -/
def shellL2MatMkL : (Fin 3 → Fin 3 → ShellL2 ω) →L[ℝ] ShellL2Mat ω :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (fun j ↦ F i j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    3
    fun F ↦ by
      refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (norm_nonneg F))
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [PiLp.norm_sq_eq_of_L2, mul_pow]
      have hbd : ∀ i j : Fin 3, ‖F i j‖ ^ 2 ≤ ‖F‖ ^ 2 := fun i j ↦ by
        have h1 : ‖F i j‖ ≤ ‖F i‖ := norm_le_pi_norm (F i) j
        have h2 : ‖F i‖ ≤ ‖F‖ := norm_le_pi_norm F i
        exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
      calc
        ∑ i : Fin 3, ‖WithLp.toLp 2 (fun j ↦ F i j)‖ ^ 2
            = ∑ i : Fin 3, ∑ j : Fin 3, ‖F i j‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ PiLp.norm_sq_eq_of_L2 _ _
        _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖F‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hbd i j
        _ = (3 : ℝ) ^ 2 * ‖F‖ ^ 2 := by simp; ring

@[simp]
theorem shellL2MatMkL_apply (F : Fin 3 → Fin 3 → ShellL2 ω) (i j : Fin 3) :
    shellL2MatMkL F i j = F i j := by rfl

/-- Continuous bilinear inner product map on a real inner product space `H`. -/
def realInnerBilinL {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
          map_smul' := fun c y ↦ by simp [inner_smul_right] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by simp [inner_smul_left] }
    1 fun x y ↦ by simpa [one_mul] using abs_real_inner_le_norm x y

@[simp]
theorem realInnerBilinL_apply {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) : realInnerBilinL x y = ⟪x, y⟫_ℝ := by rfl

/-- Pointwise matrix extracted a.e. from an element of `ShellL2Mat ω`. -/
def shellL2MatEval (A : ShellL2Mat ω) (x : ℝ²) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ A i j x

@[simp]
theorem shellL2MatEval_apply (A : ShellL2Mat ω) (x : ℝ²) (i j : Fin 3) :
    shellL2MatEval A x i j = A i j x := by rfl

private lemma lp_sum_univ_three_apply_ae (f : Fin 3 → ShellL2 ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), (∑ k : Fin 3, f k) x = ∑ k : Fin 3, f k x := by
  have h1 := Lp.coeFn_add (f 0 + f 1) (f 2)
  have h2 := Lp.coeFn_add (f 0) (f 1)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hx1, Pi.add_apply, hx2, Pi.add_apply]

/-- `L^2` inner product on `ShellL2Mat ω` expressed as a set integral of Frobenius inner
products. -/
theorem inner_shellL2Mat_eq_integral (A B : ShellL2Mat ω) :
    ⟪A, B⟫_ℝ = ∫ x in (ω : Set ℝ²), ⟪shellL2MatEval A x, shellL2MatEval B x⟫_ℝ := by
  have hint : ∀ i j : Fin 3,
      Integrable (fun x ↦ A i j x * B i j x) (volume.restrict (ω : Set ℝ²)) := fun i j ↦ by
    refine (L2.integrable_inner (𝕜 := ℝ) (A i j) (B i j)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hterm : ∀ i j : Fin 3,
      ⟪A i j, B i j⟫_ℝ = ∫ x in (ω : Set ℝ²), A i j x * B i j x := fun i j ↦ by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [PiLp.inner_apply]
  simp_rw [PiLp.inner_apply, hterm]
  have hsum : ∀ i : Fin 3,
      ∑ j : Fin 3, ∫ x in (ω : Set ℝ²), A i j x * B i j x =
        ∫ x in (ω : Set ℝ²), ∑ j : Fin 3, A i j x * B i j x := fun i ↦
    (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
  simp_rw [hsum]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    shellL2MatEval_apply]
  rw [Finset.sum_comm]

/-- Squared norm on `ShellL2Mat ω` expressed as the set integral of squared Frobenius norms. -/
theorem norm_shellL2Mat_sq_eq_integral (A : ShellL2Mat ω) :
    ‖A‖ ^ 2 = ∫ x in (ω : Set ℝ²), ‖shellL2MatEval A x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_shellL2Mat_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq]

end AdmissibleSpaceAndL2

/-! ### 3. Bounded `L^∞` Multipliers and Matrix Algebraic Operators on `ShellL2Mat` -/

section BoundedMultipliers

variable {ω : Opens ℝ²}

private lemma memLp_mul_bounded (g : ℝ² → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (ω : Set ℝ²)))
    (hg_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M) (u : ShellL2 ω) :
    MemLp (fun x ↦ g x * u x) 2 (volume.restrict (ω : Set ℝ²)) := by
  let M : ℝ := max (Classical.choose hg_bd) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M :=
    fun x hx ↦ (Classical.choose_spec hg_bd x hx).trans (le_max_left _ _)
  have hae : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      ‖g x * u x‖ ≤ ‖(M • u : ShellL2 ω) x‖ := by
    filter_upwards [ae_restrict_mem ω.isOpen.measurableSet, Lp.coeFn_smul M u] with x hx hs
    rw [hs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_eq_abs,
      Real.norm_of_nonneg hM_nn]
    exact mul_le_mul_of_nonneg_right (hM_bd x hx) (norm_nonneg _)
  have hsm : AEStronglyMeasurable (fun x ↦ g x * u x) (volume.restrict (ω : Set ℝ²)) :=
    hg_meas.mul (Lp.aestronglyMeasurable u)
  exact MemLp.of_le (Lp.memLp (M • u)) hsm hae

/-- Continuous linear multiplication by an `L^∞(\omega)` scalar function on `L^2(\omega)`. -/
def mulBoundedLpL (g : ℝ² → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (ω : Set ℝ²)))
    (hg_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M) :
    ShellL2 ω →L[ℝ] ShellL2 ω :=
  let M : ℝ := max (Classical.choose hg_bd) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hM_bd : ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M :=
    fun x hx ↦ (Classical.choose_spec hg_bd x hx).trans (le_max_left _ _)
  let hmem := memLp_mul_bounded g hg_meas hg_bd
  LinearMap.mkContinuous
    { toFun := fun u ↦ (hmem u).toLp (fun x ↦ g x * u x)
      map_add' := fun u₁ u₂ ↦ by
        apply Lp.ext
        filter_upwards [(hmem (u₁ + u₂)).coeFn_toLp, (hmem u₁).coeFn_toLp,
          (hmem u₂).coeFn_toLp, Lp.coeFn_add u₁ u₂,
          Lp.coeFn_add ((hmem u₁).toLp _) ((hmem u₂).toLp _)] with x h0 h1 h2 ha hb
        rw [h0, ha, Pi.add_apply, hb, Pi.add_apply, h1, h2, mul_add]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • u)).coeFn_toLp, (hmem u).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c ((hmem u).toLp _)] with x h0 h1 hs1 hs2
        rw [h0, hs1, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hs2, Pi.smul_apply,
          smul_eq_mul, h1]
        ring }
    M
    fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hae : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
          ‖((hmem u).toLp (fun x ↦ g x * u x) : ShellL2 ω) x‖ ≤ ‖(M • u : ShellL2 ω) x‖ := by
        filter_upwards [(hmem u).coeFn_toLp, ae_restrict_mem ω.isOpen.measurableSet,
          Lp.coeFn_smul M u] with x hx hmemx hs
        rw [hx, hs, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg hM_nn]
        exact mul_le_mul_of_nonneg_right (hM_bd x hmemx) (norm_nonneg _)
      have h1 : ‖(hmem u).toLp (fun x ↦ g x * u x)‖ ≤ ‖M • u‖ := Lp.norm_le_norm_of_ae_le hae
      exact h1.trans ((norm_smul_le M u).trans_eq (by rw [Real.norm_of_nonneg hM_nn]))

theorem mulBoundedLpL_apply_ae (g : ℝ² → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (ω : Set ℝ²)))
    (hg_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M) (u : ShellL2 ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), mulBoundedLpL g hg_meas hg_bd u x = g x * u x :=
  (memLp_mul_bounded g hg_meas hg_bd u).coeFn_toLp

/-- Continuous scalar weight multiplication on `ShellL2Mat ω`. -/
def mulScalarMatL (g : ℝ² → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (ω : Set ℝ²)))
    (hg_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M) :
    ShellL2Mat ω →L[ℝ] ShellL2Mat ω :=
  shellL2MatMkL.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      (mulBoundedLpL g hg_meas hg_bd).comp
        ((PiLp.proj 2 (fun _ : Fin 3 ↦ ShellL2 ω) j).comp
          (PiLp.proj 2 (fun _ : Fin 3 ↦ PiLp 2 (fun _ : Fin 3 ↦ ShellL2 ω)) i)))

private lemma mulScalarMatL_entry (g : ℝ² → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (ω : Set ℝ²)))
    (hg_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M) (A : ShellL2Mat ω) (i j : Fin 3) :
    mulScalarMatL g hg_meas hg_bd A i j = mulBoundedLpL g hg_meas hg_bd (A i j) := by
  simp only [mulScalarMatL, ContinuousLinearMap.comp_apply, shellL2MatMkL_apply,
    ContinuousLinearMap.pi_apply, PiLp.proj_apply]

theorem mulScalarMatL_apply_ae (g : ℝ² → ℝ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (ω : Set ℝ²)))
    (hg_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |g x| ≤ M) (A : ShellL2Mat ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (mulScalarMatL g hg_meas hg_bd A) x = g x • shellL2MatEval A x := by
  have h : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      mulBoundedLpL g hg_meas hg_bd (A i j) x = g x * A i j x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]
    exact fun j ↦ mulBoundedLpL_apply_ae g hg_meas hg_bd (A i j)
  filter_upwards [h] with x hx
  ext i j
  rw [shellL2MatEval_apply, mulScalarMatL_entry, hx i j]
  rfl

/-- Continuous left matrix multiplication `(M * A)` by a bounded measurable `3 \times 3` matrix
field `M` on `ShellL2Mat ω`. -/
def mulMatLeftL (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ M x i j) (volume.restrict (ω : Set ℝ²)))
    (hM_bd : ∃ C : ℝ, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |M x i j| ≤ C) :
    ShellL2Mat ω →L[ℝ] ShellL2Mat ω :=
  let entryL (i k : Fin 3) : ShellL2 ω →L[ℝ] ShellL2 ω :=
    mulBoundedLpL (fun x ↦ M x i k) (hM_meas i k)
      ⟨Classical.choose hM_bd, fun x hx ↦ Classical.choose_spec hM_bd x hx i k⟩
  let rowColL (i j : Fin 3) : ShellL2Mat ω →L[ℝ] ShellL2 ω :=
    ∑ k : Fin 3, (entryL i k).comp
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ShellL2 ω) j).comp
        (PiLp.proj 2 (fun _ : Fin 3 ↦ PiLp 2 (fun _ : Fin 3 ↦ ShellL2 ω)) k))
  shellL2MatMkL.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ rowColL i j)

private lemma mulMatLeftL_entry (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ M x i j) (volume.restrict (ω : Set ℝ²)))
    (hM_bd : ∃ C : ℝ, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |M x i j| ≤ C)
    (A : ShellL2Mat ω) (i j : Fin 3) :
    mulMatLeftL M hM_meas hM_bd A i j = ∑ k : Fin 3,
      mulBoundedLpL (fun x ↦ M x i k) (hM_meas i k)
        ⟨Classical.choose hM_bd, fun x hx ↦ Classical.choose_spec hM_bd x hx i k⟩ (A k j) := by
  simp only [mulMatLeftL, ContinuousLinearMap.comp_apply, shellL2MatMkL_apply,
    ContinuousLinearMap.pi_apply, sum_apply, PiLp.proj_apply]

theorem mulMatLeftL_apply_ae (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ M x i j) (volume.restrict (ω : Set ℝ²)))
    (hM_bd : ∃ C : ℝ, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |M x i j| ≤ C) (A : ShellL2Mat ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (mulMatLeftL M hM_meas hM_bd A) x = M x * shellL2MatEval A x := by
  let entryL (i k : Fin 3) : ShellL2 ω →L[ℝ] ShellL2 ω :=
    mulBoundedLpL (fun x ↦ M x i k) (hM_meas i k)
      ⟨Classical.choose hM_bd, fun x hx ↦ Classical.choose_spec hM_bd x hx i k⟩
  have hmul : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j k : Fin 3,
      entryL i k (A k j) x = M x i k * A k j x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]
    exact fun k ↦ mulBoundedLpL_apply_ae _ _ _ (A k j)
  have hsum : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      (∑ k : Fin 3, entryL i k (A k j)) x = ∑ k : Fin 3, entryL i k (A k j) x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]
    exact fun j ↦ lp_sum_univ_three_apply_ae _
  filter_upwards [hmul, hsum] with x hm hs
  ext i j
  rw [shellL2MatEval_apply, mulMatLeftL_entry]
  change (∑ k : Fin 3, entryL i k (A k j)) x = _
  rw [hs i j]
  simp only [Matrix.mul_apply, shellL2MatEval_apply]
  refine Finset.sum_congr rfl fun k _ ↦ hm i j k

/-- Continuous right matrix multiplication `(A * M)` by a bounded measurable `3 \times 3` matrix
field `M` on `ShellL2Mat ω`. -/
def mulMatRightL (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ M x i j) (volume.restrict (ω : Set ℝ²)))
    (hM_bd : ∃ C : ℝ, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |M x i j| ≤ C) :
    ShellL2Mat ω →L[ℝ] ShellL2Mat ω :=
  let entryL (k j : Fin 3) : ShellL2 ω →L[ℝ] ShellL2 ω :=
    mulBoundedLpL (fun x ↦ M x k j) (hM_meas k j)
      ⟨Classical.choose hM_bd, fun x hx ↦ Classical.choose_spec hM_bd x hx k j⟩
  let rowColL (i j : Fin 3) : ShellL2Mat ω →L[ℝ] ShellL2 ω :=
    ∑ k : Fin 3, (entryL k j).comp
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ ShellL2 ω) k).comp
        (PiLp.proj 2 (fun _ : Fin 3 ↦ PiLp 2 (fun _ : Fin 3 ↦ ShellL2 ω)) i))
  shellL2MatMkL.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦ rowColL i j)

private lemma mulMatRightL_entry (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ M x i j) (volume.restrict (ω : Set ℝ²)))
    (hM_bd : ∃ C : ℝ, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |M x i j| ≤ C)
    (A : ShellL2Mat ω) (i j : Fin 3) :
    mulMatRightL M hM_meas hM_bd A i j = ∑ k : Fin 3,
      mulBoundedLpL (fun x ↦ M x k j) (hM_meas k j)
        ⟨Classical.choose hM_bd, fun x hx ↦ Classical.choose_spec hM_bd x hx k j⟩ (A i k) := by
  simp only [mulMatRightL, ContinuousLinearMap.comp_apply, shellL2MatMkL_apply,
    ContinuousLinearMap.pi_apply, sum_apply, PiLp.proj_apply]

theorem mulMatRightL_apply_ae (M : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun x ↦ M x i j) (volume.restrict (ω : Set ℝ²)))
    (hM_bd : ∃ C : ℝ, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |M x i j| ≤ C) (A : ShellL2Mat ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (mulMatRightL M hM_meas hM_bd A) x = shellL2MatEval A x * M x := by
  let entryL (k j : Fin 3) : ShellL2 ω →L[ℝ] ShellL2 ω :=
    mulBoundedLpL (fun x ↦ M x k j) (hM_meas k j)
      ⟨Classical.choose hM_bd, fun x hx ↦ Classical.choose_spec hM_bd x hx k j⟩
  have hmul : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j k : Fin 3,
      entryL k j (A i k) x = M x k j * A i k x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]
    exact fun k ↦ mulBoundedLpL_apply_ae _ _ _ (A i k)
  have hsum : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      (∑ k : Fin 3, entryL k j (A i k)) x = ∑ k : Fin 3, entryL k j (A i k) x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]
    exact fun j ↦ lp_sum_univ_three_apply_ae _
  filter_upwards [hmul, hsum] with x hm hs
  ext i j
  rw [shellL2MatEval_apply, mulMatRightL_entry]
  change (∑ k : Fin 3, entryL k j (A i k)) x = _
  rw [hs i j]
  simp only [Matrix.mul_apply, shellL2MatEval_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [hm i j k, mul_comm]

/-- Matrix transpose on `ShellL2Mat ω`. -/
def transposeL2MatL : ShellL2Mat ω →L[ℝ] ShellL2Mat ω :=
  shellL2MatMkL.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      (PiLp.proj 2 (fun _ : Fin 3 ↦ ShellL2 ω) i).comp
        (PiLp.proj 2 (fun _ : Fin 3 ↦ PiLp 2 (fun _ : Fin 3 ↦ ShellL2 ω)) j))

/-- Symmetric part `\mathrm{sym}` on `ShellL2Mat ω`. -/
def symL2MatL : ShellL2Mat ω →L[ℝ] ShellL2Mat ω :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (ShellL2Mat ω) + transposeL2MatL)

/-- Skew-symmetric part `\mathrm{skew}` on `ShellL2Mat ω`. -/
def skewL2MatL : ShellL2Mat ω →L[ℝ] ShellL2Mat ω :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (ShellL2Mat ω) - transposeL2MatL)

/-- Matrix trace `\mathrm{tr}` on `ShellL2Mat ω`. -/
def traceL2MatL : ShellL2Mat ω →L[ℝ] ShellL2 ω :=
  ∑ i : Fin 3, (PiLp.proj 2 (fun _ : Fin 3 ↦ ShellL2 ω) i).comp
    (PiLp.proj 2 (fun _ : Fin 3 ↦ PiLp 2 (fun _ : Fin 3 ↦ ShellL2 ω)) i)

private def diagL2MatL : ShellL2 ω →L[ℝ] ShellL2Mat ω :=
  shellL2MatMkL.comp
    (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      if i = j then ContinuousLinearMap.id ℝ (ShellL2 ω) else 0)

/-- Deviatoric symmetric part `\mathrm{dev}\,\mathrm{sym}` on `ShellL2Mat ω`. -/
def devSymL2MatL : ShellL2Mat ω →L[ℝ] ShellL2Mat ω :=
  symL2MatL - (1 / 3 : ℝ) • (diagL2MatL.comp traceL2MatL)

private lemma symL2MatL_entry (A : ShellL2Mat ω) (i j : Fin 3) :
    symL2MatL A i j = (1 / 2 : ℝ) • (A i j + A j i) := by
  simp only [symL2MatL, transposeL2MatL, smul_apply, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, shellL2MatMkL_apply, ContinuousLinearMap.pi_apply,
    PiLp.proj_apply, PiLp.smul_apply, PiLp.add_apply]

private lemma skewL2MatL_entry (A : ShellL2Mat ω) (i j : Fin 3) :
    skewL2MatL A i j = (1 / 2 : ℝ) • (A i j - A j i) := by
  simp only [skewL2MatL, transposeL2MatL, smul_apply, sub_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, shellL2MatMkL_apply, ContinuousLinearMap.pi_apply,
    PiLp.proj_apply, PiLp.smul_apply, PiLp.sub_apply]

private lemma traceL2MatL_entry (A : ShellL2Mat ω) :
    traceL2MatL A = ∑ i : Fin 3, A i i := by
  simp only [traceL2MatL, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply]

private lemma devSymL2MatL_entry (A : ShellL2Mat ω) (i j : Fin 3) :
    devSymL2MatL A i j =
      symL2MatL A i j - (1 / 3 : ℝ) • (if i = j then traceL2MatL A else 0) := by
  simp only [devSymL2MatL, diagL2MatL, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    shellL2MatMkL_apply, ContinuousLinearMap.pi_apply, PiLp.sub_apply, PiLp.smul_apply]
  split_ifs <;> rfl

theorem symL2MatL_apply_ae (A : ShellL2Mat ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (symL2MatL A) x = Matrix.infinitesimalStrain (shellL2MatEval A x) := by
  have h : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      ((1 / 2 : ℝ) • (A i j + A j i)) x = (1 / 2 : ℝ) * (A i j + A j i) x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]
    exact fun j ↦ Lp.coeFn_smul (1 / 2 : ℝ) (A i j + A j i)
  have h2 : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      (A i j + A j i) x = A i j x + A j i x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]
    exact fun j ↦ Lp.coeFn_add (A i j) (A j i)
  filter_upwards [h, h2] with x hx1 hx2
  ext i j
  rw [shellL2MatEval_apply, symL2MatL_entry, hx1 i j, hx2 i j,
    Matrix.infinitesimalStrain_apply, shellL2MatEval_apply, shellL2MatEval_apply]

theorem skewL2MatL_apply_ae (A : ShellL2Mat ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (skewL2MatL A) x = Matrix.infinitesimalRotation (shellL2MatEval A x) := by
  have h : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      ((1 / 2 : ℝ) • (A i j - A j i)) x = (1 / 2 : ℝ) * (A i j - A j i) x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]
    exact fun j ↦ Lp.coeFn_smul (1 / 2 : ℝ) (A i j - A j i)
  have h2 : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      (A i j - A j i) x = A i j x - A j i x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]
    exact fun j ↦ Lp.coeFn_sub (A i j) (A j i)
  filter_upwards [h, h2] with x hx1 hx2
  ext i j
  rw [shellL2MatEval_apply, skewL2MatL_entry, hx1 i j, hx2 i j,
    Matrix.infinitesimalRotation_apply, shellL2MatEval_apply, shellL2MatEval_apply]

theorem traceL2MatL_apply_ae (A : ShellL2Mat ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      traceL2MatL A x = (shellL2MatEval A x).trace := by
  have h : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      (∑ i : Fin 3, A i i) x = ∑ i : Fin 3, A i i x := lp_sum_univ_three_apply_ae _
  filter_upwards [h] with x hx
  rw [traceL2MatL_entry, hx]
  rfl

theorem devSymL2MatL_apply_ae (A : ShellL2Mat ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (devSymL2MatL A) x =
        Elasticity.deviatoric (Matrix.infinitesimalStrain (shellL2MatEval A x)) := by
  have hsub : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      devSymL2MatL A i j x =
        symL2MatL A i j x - (1 / 3 : ℝ) * (if i = j then traceL2MatL A x else 0) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    have h1 := Lp.coeFn_sub (symL2MatL A i j)
      ((1 / 3 : ℝ) • (if i = j then traceL2MatL A else 0))
    have h2 := Lp.coeFn_smul (1 / 3 : ℝ) (traceL2MatL A)
    have h0 := Lp.coeFn_zero ℝ 2 (volume.restrict (ω : Set ℝ²))
    filter_upwards [h1, h2, h0] with x hx1 hx2 hx0
    rw [devSymL2MatL_entry, hx1, Pi.sub_apply]
    split_ifs with hij
    · rw [hx2, Pi.smul_apply, smul_eq_mul]
    · rw [smul_zero, hx0, Pi.zero_apply, mul_zero]
  filter_upwards [hsub, symL2MatL_apply_ae A, traceL2MatL_apply_ae A] with x h1 h2 h3
  ext i j
  rw [shellL2MatEval_apply, h1 i j]
  have h2' := congrFun (congrFun h2 i) j
  simp only [shellL2MatEval_apply] at h2'
  rw [h2', h3]
  simp only [Elasticity.deviatoric_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.trace_infinitesimalStrain, Fintype.card_fin]
  split_ifs with hij <;> norm_num [hij]

/-- Weighted matrix `L^2` bilinear composition `⟪w · T₁ X, T₂ Y⟫`. -/
def weightedMatInnerBilinL (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (T₁ T₂ : ShellL2Mat ω →L[ℝ] ShellL2Mat ω) :
    ShellL2Mat ω →L[ℝ] ShellL2Mat ω →L[ℝ] ℝ :=
  realInnerBilinL.bilinearComp ((mulScalarMatL w hw_meas hw_bd).comp T₁) T₂

/-- Weighted scalar `L^2` bilinear composition `⟪w · T₁ X, T₂ Y⟫`. -/
def weightedScalarInnerBilinL (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (T₁ T₂ : ShellL2Mat ω →L[ℝ] ShellL2 ω) :
    ShellL2Mat ω →L[ℝ] ShellL2Mat ω →L[ℝ] ℝ :=
  realInnerBilinL.bilinearComp ((mulBoundedLpL w hw_meas hw_bd).comp T₁) T₂

theorem integrable_weightedMatInner (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (T₁ T₂ : ShellL2Mat ω →L[ℝ] ShellL2Mat ω) (X Y : ShellL2Mat ω) :
    Integrable
      (fun x ↦ w x * ⟪shellL2MatEval (T₁ X) x, shellL2MatEval (T₂ Y) x⟫_ℝ)
      (volume.restrict (ω : Set ℝ²)) := by
  have hint : Integrable
      (fun x ↦ ⟪shellL2MatEval (mulScalarMatL w hw_meas hw_bd (T₁ X)) x,
        shellL2MatEval (T₂ Y) x⟫_ℝ)
      (volume.restrict (ω : Set ℝ²)) := by
    have hcomp : ∀ i j : Fin 3, Integrable
        (fun x ↦ shellL2MatEval (mulScalarMatL w hw_meas hw_bd (T₁ X)) x i j *
          shellL2MatEval (T₂ Y) x i j)
        (volume.restrict (ω : Set ℝ²)) := fun i j ↦ by
      refine (L2.integrable_inner (𝕜 := ℝ) ((mulScalarMatL w hw_meas hw_bd (T₁ X)) i j)
        ((T₂ Y) i j)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    have hsum : Integrable
        (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
          shellL2MatEval (mulScalarMatL w hw_meas hw_bd (T₁ X)) x i j *
            shellL2MatEval (T₂ Y) x i j)
        (volume.restrict (ω : Set ℝ²)) :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hcomp i j
    refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [frobenius_real_inner_eq_sum_mul]
  refine hint.congr ?_
  filter_upwards [mulScalarMatL_apply_ae w hw_meas hw_bd (T₁ X)] with x hx
  rw [hx, frobenius_inner_smul_left, RCLike.conj_to_real]

theorem integrable_weightedScalarInner (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (T₁ T₂ : ShellL2Mat ω →L[ℝ] ShellL2 ω) (X Y : ShellL2Mat ω) :
    Integrable (fun x ↦ w x * (T₁ X x * T₂ Y x)) (volume.restrict (ω : Set ℝ²)) := by
  have hint : Integrable
      (fun x ↦ (mulBoundedLpL w hw_meas hw_bd (T₁ X) x) * (T₂ Y x))
      (volume.restrict (ω : Set ℝ²)) := by
    refine (L2.integrable_inner (𝕜 := ℝ) (mulBoundedLpL w hw_meas hw_bd (T₁ X)) (T₂ Y)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
  refine hint.congr ?_
  filter_upwards [mulBoundedLpL_apply_ae w hw_meas hw_bd (T₁ X)] with x hx
  rw [hx, mul_assoc]

theorem weightedMatInnerBilinL_eq_integral (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (T₁ T₂ : ShellL2Mat ω →L[ℝ] ShellL2Mat ω) (X Y : ShellL2Mat ω) :
    weightedMatInnerBilinL w hw_meas hw_bd T₁ T₂ X Y =
      ∫ x in (ω : Set ℝ²), w x * ⟪shellL2MatEval (T₁ X) x, shellL2MatEval (T₂ Y) x⟫_ℝ := by
  change ⟪mulScalarMatL w hw_meas hw_bd (T₁ X), T₂ Y⟫_ℝ = _
  rw [inner_shellL2Mat_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [mulScalarMatL_apply_ae w hw_meas hw_bd (T₁ X)] with x hx
  rw [hx, frobenius_inner_smul_left, RCLike.conj_to_real]

theorem weightedScalarInnerBilinL_eq_integral (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (T₁ T₂ : ShellL2Mat ω →L[ℝ] ShellL2 ω) (X Y : ShellL2Mat ω) :
    weightedScalarInnerBilinL w hw_meas hw_bd T₁ T₂ X Y =
      ∫ x in (ω : Set ℝ²), w x * (T₁ X x * T₂ Y x) := by
  change ⟪mulBoundedLpL w hw_meas hw_bd (T₁ X), T₂ Y⟫_ℝ = _
  rw [L2.inner_def]
  have heq : (fun x ↦ ⟪mulBoundedLpL w hw_meas hw_bd (T₁ X) x, T₂ Y x⟫_ℝ) =ᵐ[
      volume.restrict (ω : Set ℝ²)] fun x ↦ w x * (T₁ X x * T₂ Y x) := by
    filter_upwards [mulBoundedLpL_apply_ae w hw_meas hw_bd (T₁ X)] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx]
    ring
  exact integral_congr_ae heq

end BoundedMultipliers

end Papers.arxiv_2208_04574

end
