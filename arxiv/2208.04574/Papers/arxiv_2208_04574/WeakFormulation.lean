module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Mircea Birsan,
   Patrizio Neff, "A linear isotropic Cosserat shell model including terms up to $O(h^5)$.
   Existence and uniqueness", arXiv:2208.04574, https://arxiv.org/abs/2208.04574. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_04574.SurfaceRegularity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak Strain/Curvature Operators and $O(h^5)$ Variational Bilinear Form

Weak linearized strain and bending-curvature operators `\eqref{operators}` on
`\mathcal{A}_{\mathrm{lin}} = H^1_0(\omega; \mathbb{R}^3) \times H^1_0(\omega; \mathbb{R}^3)`,
weighted `L^2` shell/curvature bilinear builders, and the continuous symmetric bilinear form
`\eqref{wfproblem}` and energy functional `\eqref{e89l}` of the $O(h^5)$ linear Cosserat shell
model (`linear-models.tex`, Sections 3.2 and 3.3.1).

## Main declarations

- **Weak differential operators (`\eqref{operators}`)**: `linStrainOp`, `linCurvOp`,
  `shellH10GradEval`, `shellH10ValEval`, `linStrainOp_apply_ae`, `linCurvOp_apply_ae`.
- **Weighted `L^2` bilinear builders**: `weightedShellBilinL`, `weightedMpBilinL`,
  `weightedCurvBilinL`, `integrable_weighted_shell`, `integrable_weighted_mp`,
  `integrable_weighted_curv`, `weightedShell_bilinearComp_eq`, `weightedMp_bilinearComp_eq`,
  `weightedCurv_bilinearComp_eq`, `sop_eval_ae`, `sbop_eval_ae`, `kbop_eval_ae`, `kb2op_eval_ae`.
- **Variational $O(h^5)$ form & functional (`\eqref{e89l}`, `\eqref{wfproblem}`)**:
  `shellBilinFormH5`, `shellBilinFormH5_eq_integral`, `shellBilinFormH5_self_eq_integral`,
  `integrable_shellEnergyH5`, `shellBilinFormH5_symm`, `shellEnergyFunctionalH5`,
  `shellEnergyFunctionalH5_def`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  - Section 3.2 (`lines 773–792`, `\eqref{e89l}`).
  - Section 3.3.1 (`lines 806–841`, `\eqref{operators}`, `\eqref{wfproblem}`).

## Formalization Notes

None for the $O(h^5)$ weak differential operators and variational bilinear form.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Weak Linearized Strain and Curvature Operators (`\eqref{operators}`) -/

section WeakOperators

variable {ω : Opens ℝ²} {y₀ : ℝ² → ℝ³}

private def grad2MatL (ω : Opens ℝ²) : ShellH10 ω →L[ℝ] ShellL2Mat ω :=
  shellL2MatMkL.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    if hj : j.val < 2 then shellDerivL i ⟨j.val, hj⟩ else 0)

private lemma grad2MatL_entry (w : ShellH10 ω) (i j : Fin 3) :
    grad2MatL ω w i j = if hj : j.val < 2 then shellDerivL i ⟨j.val, hj⟩ w else 0 := by
  simp only [grad2MatL, ContinuousLinearMap.comp_apply, shellL2MatMkL_apply,
    ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

private def negShellValL (ω : Opens ℝ²) (i : Fin 3) : ShellH10 ω →L[ℝ] ShellL2 ω :=
  -(shellValL i)

private def antiEntryL (ω : Opens ℝ²) (i j : Fin 3) : ShellH10 ω →L[ℝ] ShellL2 ω :=
  match i, j with
  | 0, 1 => negShellValL ω 2
  | 0, 2 => shellValL 1
  | 1, 0 => shellValL 2
  | 1, 2 => negShellValL ω 0
  | 2, 0 => negShellValL ω 1
  | 2, 1 => shellValL 0
  | _, _ => 0

private def antiValMatL (ω : Opens ℝ²) : ShellH10 ω →L[ℝ] ShellL2Mat ω :=
  shellL2MatMkL.comp (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    antiEntryL ω i j)

private lemma antiValMatL_entry (w : ShellH10 ω) (i j : Fin 3) :
    antiValMatL ω w i j = antiEntryL ω i j w := by
  simp only [antiValMatL, ContinuousLinearMap.comp_apply, shellL2MatMkL_apply,
    ContinuousLinearMap.pi_apply]

/-- Weak linearized shell strain operator `\mathcal{E}^{\mathrm{lin}} : \mathcal{A}_{\mathrm{lin}}
\to L^2(\omega; \mathbb{R}^{3\times 3})` (`\eqref{operators}`). -/
def linStrainOp (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det) :
    AdmissibleSpace ω →L[ℝ] ShellL2Mat ω :=
  let hg := gradSurfaceMat_ext_meas_bd hy₀ hΘ
  let hi := inv_gradTheta0_meas_bd hy₀ hΘ ha₀ hdet
  (mulMatRightL (fun x ↦ (gradTheta0 y₀ x)⁻¹) hi.1 hi.2).comp
    ((grad2MatL ω).comp admissibleDispL -
      ((mulMatRightL (fun x ↦ appendZero (gradSurfaceMat y₀ x)) hg.1 hg.2).comp
        ((antiValMatL ω).comp admissibleRotL)))

/-- Weak linearized shell bending-curvature operator `\mathcal{K}^{\mathrm{lin}} :
\mathcal{A}_{\mathrm{lin}} \to L^2(\omega; \mathbb{R}^{3\times 3})` (`\eqref{operators}`). -/
def linCurvOp (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det) :
    AdmissibleSpace ω →L[ℝ] ShellL2Mat ω :=
  let hi := inv_gradTheta0_meas_bd hy₀ hΘ ha₀ hdet
  (mulMatRightL (fun x ↦ (gradTheta0 y₀ x)⁻¹) hi.1 hi.2).comp ((grad2MatL ω).comp admissibleRotL)

/-- Pointwise displacement gradient matrix extracted a.e. from `w \in H^1_0(\omega; \mathbb{R}^3)`.
-/
def shellH10GradEval (w : ShellH10 ω) (x : ℝ²) : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i α ↦ shellDerivL i α w x

@[simp]
theorem shellH10GradEval_apply (w : ShellH10 ω) (x : ℝ²) (i : Fin 3) (α : Fin 2) :
    shellH10GradEval w x i α = shellDerivL i α w x := by rfl

/-- Pointwise value vector extracted a.e. from `w \in H^1_0(\omega; \mathbb{R}^3)`. -/
def shellH10ValEval (w : ShellH10 ω) (x : ℝ²) : Fin 3 → ℝ :=
  fun i ↦ shellValL i w x

@[simp]
theorem shellH10ValEval_apply (w : ShellH10 ω) (x : ℝ²) (i : Fin 3) :
    shellH10ValEval w x i = shellValL i w x := by rfl

private lemma grad2MatL_apply_ae (w : ShellH10 ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (grad2MatL ω w) x = appendZero (shellH10GradEval w x) := by
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (ω : Set ℝ²))] with x hz
  ext i j
  rw [shellL2MatEval_apply, grad2MatL_entry, appendZero_apply]
  split_ifs with hj
  · rfl
  · exact hz

private lemma antiEntryL_apply_ae (w : ShellH10 ω) (i j : Fin 3) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      antiEntryL ω i j w x = anti (shellH10ValEval w x) i j := by
  have h0 : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), (0 : ShellL2 ω) x = 0 :=
    Lp.coeFn_zero ℝ 2 (volume.restrict (ω : Set ℝ²))
  have hn : ∀ k : Fin 3, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      negShellValL ω k w x = -(shellValL k w x) := fun k ↦
    (Lp.coeFn_neg (shellValL k w)).mono fun _ hx ↦ hx
  fin_cases i <;> fin_cases j <;> simp only [antiEntryL, anti_apply, shellH10ValEval]
  · exact h0
  · exact hn 2
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · exact h0
  · exact hn 0
  · exact hn 1
  · exact Filter.Eventually.of_forall fun _ ↦ rfl
  · exact h0

private lemma antiValMatL_apply_ae (w : ShellH10 ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (antiValMatL ω w) x = anti (shellH10ValEval w x) := by
  have h : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      antiEntryL ω i j w x = anti (shellH10ValEval w x) i j := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    exact antiEntryL_apply_ae w i j
  filter_upwards [h] with x hx
  ext i j
  rw [shellL2MatEval_apply, antiValMatL_entry]
  exact hx i j

private lemma sub_eval_ae (X Y : ShellL2Mat ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (X - Y) x = shellL2MatEval X x - shellL2MatEval Y x := by
  have h : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      (X - Y) i j x = X i j x - Y i j x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    filter_upwards [Lp.coeFn_sub (X i j) (Y i j)] with x hx
    rw [PiLp.sub_apply, PiLp.sub_apply, hx]
    rfl
  filter_upwards [h] with x hx
  ext i j
  rw [shellL2MatEval_apply, Matrix.sub_apply, shellL2MatEval_apply, shellL2MatEval_apply]
  exact hx i j

private lemma add_eval_ae (X Y : ShellL2Mat ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (X + Y) x = shellL2MatEval X x + shellL2MatEval Y x := by
  have h : ∀ᵐ x ∂volume.restrict (ω : Set ℝ²), ∀ i j : Fin 3,
      (X + Y) i j x = X i j x + Y i j x := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    filter_upwards [Lp.coeFn_add (X i j) (Y i j)] with x hx
    rw [PiLp.add_apply, PiLp.add_apply, hx]
    rfl
  filter_upwards [h] with x hx
  ext i j
  rw [shellL2MatEval_apply, Matrix.add_apply, shellL2MatEval_apply, shellL2MatEval_apply]
  exact hx i j

/-- Almost-everywhere pointwise representation of `linStrainOp` via `linStrainMat`. -/
theorem linStrainOp_apply_ae (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (u : AdmissibleSpace ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x =
        linStrainMat (gradSurfaceMat y₀ x) (gradTheta0 y₀ x)⁻¹
          (shellH10GradEval u.fst x) (shellH10ValEval u.snd x) := by
  have hg := gradSurfaceMat_ext_meas_bd hy₀ hΘ
  have hi := inv_gradTheta0_meas_bd hy₀ hΘ ha₀ hdet
  let B0 := mulMatRightL (fun x ↦ appendZero (gradSurfaceMat y₀ x)) hg.1 hg.2
    (antiValMatL ω u.snd)
  have hmul_inv := mulMatRightL_apply_ae (fun x ↦ (gradTheta0 y₀ x)⁻¹) hi.1 hi.2
    (grad2MatL ω u.fst - B0)
  have hmul_g := mulMatRightL_apply_ae (fun x ↦ appendZero (gradSurfaceMat y₀ x)) hg.1 hg.2
    (antiValMatL ω u.snd)
  have hdiff := sub_eval_ae (grad2MatL ω u.fst) B0
  have hEq : linStrainOp hy₀ hΘ ha₀ hdet u =
      mulMatRightL (fun x ↦ (gradTheta0 y₀ x)⁻¹) hi.1 hi.2 (grad2MatL ω u.fst - B0) := by
    simp only [linStrainOp, ContinuousLinearMap.comp_apply, sub_apply,
      admissibleDispL_apply, admissibleRotL_apply, B0]
  filter_upwards [hmul_inv, hdiff, hmul_g, grad2MatL_apply_ae u.fst,
    antiValMatL_apply_ae u.snd] with x hinv hd hgx hgrad hanti
  rw [hEq, hinv, hd, hgrad, hgx, hanti, linStrainMat_def]
  congr 1
  ext i j
  simp only [Matrix.sub_apply, appendZero_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases j <;> simp

/-- Almost-everywhere pointwise representation of `linCurvOp` via `linCurvMat`. -/
theorem linCurvOp_apply_ae (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (u : AdmissibleSpace ω) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x =
        linCurvMat (gradTheta0 y₀ x)⁻¹ (shellH10GradEval u.snd x) := by
  have hi := inv_gradTheta0_meas_bd hy₀ hΘ ha₀ hdet
  have hEq : linCurvOp hy₀ hΘ ha₀ hdet u =
      mulMatRightL (fun x ↦ (gradTheta0 y₀ x)⁻¹) hi.1 hi.2 (grad2MatL ω u.snd) := by
    simp only [linCurvOp, ContinuousLinearMap.comp_apply, admissibleRotL_apply]
  have hmul := mulMatRightL_apply_ae (fun x ↦ (gradTheta0 y₀ x)⁻¹) hi.1 hi.2 (grad2MatL ω u.snd)
  filter_upwards [hmul, grad2MatL_apply_ae u.snd] with x hx hgrad
  rw [hEq, hx, hgrad, linCurvMat_def]

end WeakOperators

/-! ### 2. Weighted Shell / Curvature Bilinear Builders -/

section WeightedBuilders

variable {ω : Opens ℝ²}

/-- Continuous bilinear form on `ShellL2Mat ω` weighted by `w` implementing `W_{\mathrm{shell}}`.
-/
def weightedShellBilinL (μ lam μc : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M) :
    ShellL2Mat ω →L[ℝ] ShellL2Mat ω →L[ℝ] ℝ :=
  μ • weightedMatInnerBilinL w hw_meas hw_bd symL2MatL symL2MatL +
    μc • weightedMatInnerBilinL w hw_meas hw_bd skewL2MatL skewL2MatL +
    (lam * μ / (lam + 2 * μ)) •
      weightedScalarInnerBilinL w hw_meas hw_bd traceL2MatL traceL2MatL

/-- Continuous bilinear form on `ShellL2Mat ω` weighted by `w` implementing `W_{\mathrm{mp}}`. -/
def weightedMpBilinL (μ lam μc : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M) :
    ShellL2Mat ω →L[ℝ] ShellL2Mat ω →L[ℝ] ℝ :=
  μ • weightedMatInnerBilinL w hw_meas hw_bd symL2MatL symL2MatL +
    μc • weightedMatInnerBilinL w hw_meas hw_bd skewL2MatL skewL2MatL +
    (lam / 2) • weightedScalarInnerBilinL w hw_meas hw_bd traceL2MatL traceL2MatL

/-- Continuous bilinear form on `ShellL2Mat ω` weighted by `w` implementing `W_{\mathrm{curv}}`.
-/
def weightedCurvBilinL (μ Lc b₁ b₂ b₃ : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M) :
    ShellL2Mat ω →L[ℝ] ShellL2Mat ω →L[ℝ] ℝ :=
  (μ * Lc ^ 2) •
    (b₁ • weightedMatInnerBilinL w hw_meas hw_bd devSymL2MatL devSymL2MatL +
      b₂ • weightedMatInnerBilinL w hw_meas hw_bd skewL2MatL skewL2MatL +
      b₃ • weightedScalarInnerBilinL w hw_meas hw_bd traceL2MatL traceL2MatL)

/-- Integrability of `w * shellEnergyBilin` over `ω` for `X, Y ∈ ShellL2Mat ω`. -/
theorem integrable_weighted_shell (μ lam μc : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M) (X Y : ShellL2Mat ω) :
    Integrable
      (fun x ↦ w x * shellEnergyBilin μ lam μc (shellL2MatEval X x) (shellL2MatEval Y x))
      (volume.restrict (ω : Set ℝ²)) := by
  have h1 := (integrable_weightedMatInner w hw_meas hw_bd symL2MatL symL2MatL X Y).const_mul μ
  have h2 := (integrable_weightedMatInner w hw_meas hw_bd skewL2MatL skewL2MatL X Y).const_mul μc
  have h3 := (integrable_weightedScalarInner w hw_meas hw_bd traceL2MatL traceL2MatL X Y).const_mul
    (lam * μ / (lam + 2 * μ))
  refine ((h1.fun_add h2).fun_add h3).congr ?_
  filter_upwards [symL2MatL_apply_ae X, symL2MatL_apply_ae Y,
    skewL2MatL_apply_ae X, skewL2MatL_apply_ae Y,
    traceL2MatL_apply_ae X, traceL2MatL_apply_ae Y] with x hsX hsY hkX hkY htX htY
  rw [hsX, hsY, hkX, hkY, htX, htY, shellEnergyBilin_def]
  ring

/-- Integrability of `w * mpEnergyBilin` over `ω` for `X, Y ∈ ShellL2Mat ω`. -/
theorem integrable_weighted_mp (μ lam μc : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M) (X Y : ShellL2Mat ω) :
    Integrable
      (fun x ↦ w x * mpEnergyBilin μ lam μc (shellL2MatEval X x) (shellL2MatEval Y x))
      (volume.restrict (ω : Set ℝ²)) := by
  have h1 := (integrable_weightedMatInner w hw_meas hw_bd symL2MatL symL2MatL X Y).const_mul μ
  have h2 := (integrable_weightedMatInner w hw_meas hw_bd skewL2MatL skewL2MatL X Y).const_mul μc
  have h3 := (integrable_weightedScalarInner w hw_meas hw_bd traceL2MatL traceL2MatL X Y).const_mul
    (lam / 2)
  refine ((h1.fun_add h2).fun_add h3).congr ?_
  filter_upwards [symL2MatL_apply_ae X, symL2MatL_apply_ae Y,
    skewL2MatL_apply_ae X, skewL2MatL_apply_ae Y,
    traceL2MatL_apply_ae X, traceL2MatL_apply_ae Y] with x hsX hsY hkX hkY htX htY
  rw [hsX, hsY, hkX, hkY, htX, htY, mpEnergyBilin_def]
  ring

/-- Integrability of `w * curvEnergyBilin` over `ω` for `X, Y ∈ ShellL2Mat ω`. -/
theorem integrable_weighted_curv (μ Lc b₁ b₂ b₃ : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M) (X Y : ShellL2Mat ω) :
    Integrable
      (fun x ↦ w x * curvEnergyBilin μ Lc b₁ b₂ b₃ (shellL2MatEval X x) (shellL2MatEval Y x))
      (volume.restrict (ω : Set ℝ²)) := by
  have h1 :=
    (integrable_weightedMatInner w hw_meas hw_bd devSymL2MatL devSymL2MatL X Y).const_mul b₁
  have h2 :=
    (integrable_weightedMatInner w hw_meas hw_bd skewL2MatL skewL2MatL X Y).const_mul b₂
  have h3 :=
    (integrable_weightedScalarInner w hw_meas hw_bd traceL2MatL traceL2MatL X Y).const_mul b₃
  refine (((h1.fun_add h2).fun_add h3).const_mul (μ * Lc ^ 2)).congr ?_
  filter_upwards [devSymL2MatL_apply_ae X, devSymL2MatL_apply_ae Y,
    skewL2MatL_apply_ae X, skewL2MatL_apply_ae Y,
    traceL2MatL_apply_ae X, traceL2MatL_apply_ae Y] with x hdX hdY hkX hkY htX htY
  rw [hdX, hdY, hkX, hkY, htX, htY, curvEnergyBilin_def]
  ring

private lemma weighted_mul_mat (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (c : ℝ) (T : ShellL2Mat ω →L[ℝ] ShellL2Mat ω) (X Y : ShellL2Mat ω) :
    c * weightedMatInnerBilinL w hw_meas hw_bd T T X Y =
      ∫ x in (ω : Set ℝ²), c * (w x * ⟪shellL2MatEval (T X) x, shellL2MatEval (T Y) x⟫_ℝ) := by
  rw [weightedMatInnerBilinL_eq_integral w hw_meas hw_bd T T X Y, ← integral_const_mul]

private lemma weighted_mul_scalar (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (c : ℝ) (T : ShellL2Mat ω →L[ℝ] ShellL2 ω) (X Y : ShellL2Mat ω) :
    c * weightedScalarInnerBilinL w hw_meas hw_bd T T X Y =
      ∫ x in (ω : Set ℝ²), c * (w x * (T X x * T Y x)) := by
  rw [weightedScalarInnerBilinL_eq_integral w hw_meas hw_bd T T X Y, ← integral_const_mul]

private lemma integral_add_three {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) =
      ∫ x, (f₁ x + f₂ x + f₃ x) ∂μ := by
  have h12 := h₁.fun_add h₂
  rw [← integral_add h₁ h₂, ← integral_add h12 h₃]

private lemma weightedTripleBilin_eq_integral (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (c₁ c₂ c₃ : ℝ) (T₁ T₂ : ShellL2Mat ω →L[ℝ] ShellL2Mat ω)
    (T₃ : ShellL2Mat ω →L[ℝ] ShellL2 ω) (X Y : ShellL2Mat ω) :
    (c₁ • weightedMatInnerBilinL w hw_meas hw_bd T₁ T₁ +
      c₂ • weightedMatInnerBilinL w hw_meas hw_bd T₂ T₂ +
      c₃ • weightedScalarInnerBilinL w hw_meas hw_bd T₃ T₃) X Y =
      ∫ x in (ω : Set ℝ²), w x *
        (c₁ * ⟪shellL2MatEval (T₁ X) x, shellL2MatEval (T₁ Y) x⟫_ℝ +
          c₂ * ⟪shellL2MatEval (T₂ X) x, shellL2MatEval (T₂ Y) x⟫_ℝ +
          c₃ * (T₃ X x * T₃ Y x)) := by
  have hsum : (c₁ • weightedMatInnerBilinL w hw_meas hw_bd T₁ T₁ +
      c₂ • weightedMatInnerBilinL w hw_meas hw_bd T₂ T₂ +
      c₃ • weightedScalarInnerBilinL w hw_meas hw_bd T₃ T₃) X Y =
      c₁ * weightedMatInnerBilinL w hw_meas hw_bd T₁ T₁ X Y +
      c₂ * weightedMatInnerBilinL w hw_meas hw_bd T₂ T₂ X Y +
      c₃ * weightedScalarInnerBilinL w hw_meas hw_bd T₃ T₃ X Y := by
    simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hsum, weighted_mul_mat w hw_meas hw_bd c₁ T₁ X Y,
    weighted_mul_mat w hw_meas hw_bd c₂ T₂ X Y,
    weighted_mul_scalar w hw_meas hw_bd c₃ T₃ X Y,
    integral_add_three
      ((integrable_weightedMatInner w hw_meas hw_bd T₁ T₁ X Y).const_mul c₁)
      ((integrable_weightedMatInner w hw_meas hw_bd T₂ T₂ X Y).const_mul c₂)
      ((integrable_weightedScalarInner w hw_meas hw_bd T₃ T₃ X Y).const_mul c₃)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

private lemma weightedShellBilin_eq_integral (μ lam μc : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M) (X Y : ShellL2Mat ω) :
    weightedShellBilinL μ lam μc w hw_meas hw_bd X Y = ∫ x in (ω : Set ℝ²),
      w x * shellEnergyBilin μ lam μc (shellL2MatEval X x) (shellL2MatEval Y x) := by
  rw [weightedShellBilinL, weightedTripleBilin_eq_integral w hw_meas hw_bd]
  refine integral_congr_ae ?_
  filter_upwards [symL2MatL_apply_ae X, symL2MatL_apply_ae Y,
    skewL2MatL_apply_ae X, skewL2MatL_apply_ae Y,
    traceL2MatL_apply_ae X, traceL2MatL_apply_ae Y] with x hsX hsY hkX hkY htX htY
  rw [hsX, hsY, hkX, hkY, htX, htY, shellEnergyBilin_def]

private lemma weightedMpBilin_eq_integral (μ lam μc : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M) (X Y : ShellL2Mat ω) :
    weightedMpBilinL μ lam μc w hw_meas hw_bd X Y = ∫ x in (ω : Set ℝ²),
      w x * mpEnergyBilin μ lam μc (shellL2MatEval X x) (shellL2MatEval Y x) := by
  rw [weightedMpBilinL, weightedTripleBilin_eq_integral w hw_meas hw_bd]
  refine integral_congr_ae ?_
  filter_upwards [symL2MatL_apply_ae X, symL2MatL_apply_ae Y,
    skewL2MatL_apply_ae X, skewL2MatL_apply_ae Y,
    traceL2MatL_apply_ae X, traceL2MatL_apply_ae Y] with x hsX hsY hkX hkY htX htY
  rw [hsX, hsY, hkX, hkY, htX, htY, mpEnergyBilin_def]

private lemma weightedCurvBilin_eq_integral (μ Lc b₁ b₂ b₃ : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M) (X Y : ShellL2Mat ω) :
    weightedCurvBilinL μ Lc b₁ b₂ b₃ w hw_meas hw_bd X Y = ∫ x in (ω : Set ℝ²),
      w x * curvEnergyBilin μ Lc b₁ b₂ b₃ (shellL2MatEval X x) (shellL2MatEval Y x) := by
  have hsm : weightedCurvBilinL μ Lc b₁ b₂ b₃ w hw_meas hw_bd X Y = (μ * Lc ^ 2) *
      ((b₁ • weightedMatInnerBilinL w hw_meas hw_bd devSymL2MatL devSymL2MatL +
        b₂ • weightedMatInnerBilinL w hw_meas hw_bd skewL2MatL skewL2MatL +
        b₃ • weightedScalarInnerBilinL w hw_meas hw_bd traceL2MatL traceL2MatL) X Y) := by
    simp only [weightedCurvBilinL, smul_apply, smul_eq_mul]
  rw [hsm, weightedTripleBilin_eq_integral w hw_meas hw_bd, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [devSymL2MatL_apply_ae X, devSymL2MatL_apply_ae Y,
    skewL2MatL_apply_ae X, skewL2MatL_apply_ae Y,
    traceL2MatL_apply_ae X, traceL2MatL_apply_ae Y] with x hdX hdY hkX hkY htX htY
  rw [hdX, hdY, hkX, hkY, htX, htY, curvEnergyBilin_def]
  ring

/-- Integral evaluation of `(weightedShellBilinL ...).bilinearComp Aop Bop`. -/
theorem weightedShell_bilinearComp_eq {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (μ lam μc : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (Aop Bop : A →L[ℝ] ShellL2Mat ω) (u v : A) :
    (weightedShellBilinL μ lam μc w hw_meas hw_bd).bilinearComp Aop Bop u v =
      ∫ x in (ω : Set ℝ²),
        w x * shellEnergyBilin μ lam μc (shellL2MatEval (Aop u) x) (shellL2MatEval (Bop v) x) :=
  (ContinuousLinearMap.bilinearComp_apply (weightedShellBilinL μ lam μc w hw_meas hw_bd)
    Aop Bop u v).trans
    (weightedShellBilin_eq_integral μ lam μc w hw_meas hw_bd (Aop u) (Bop v))

/-- Integral evaluation of `(weightedMpBilinL ...).bilinearComp Aop Bop`. -/
theorem weightedMp_bilinearComp_eq {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (μ lam μc : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (Aop Bop : A →L[ℝ] ShellL2Mat ω) (u v : A) :
    (weightedMpBilinL μ lam μc w hw_meas hw_bd).bilinearComp Aop Bop u v =
      ∫ x in (ω : Set ℝ²),
        w x * mpEnergyBilin μ lam μc (shellL2MatEval (Aop u) x) (shellL2MatEval (Bop v) x) :=
  (ContinuousLinearMap.bilinearComp_apply (weightedMpBilinL μ lam μc w hw_meas hw_bd)
    Aop Bop u v).trans
    (weightedMpBilin_eq_integral μ lam μc w hw_meas hw_bd (Aop u) (Bop v))

/-- Integral evaluation of `(weightedCurvBilinL ...).bilinearComp Aop Bop`. -/
theorem weightedCurv_bilinearComp_eq {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (μ Lc b₁ b₂ b₃ : ℝ) (w : ℝ² → ℝ)
    (hw_meas : AEStronglyMeasurable w (volume.restrict (ω : Set ℝ²)))
    (hw_bd : ∃ M : ℝ, ∀ x ∈ (ω : Set ℝ²), |w x| ≤ M)
    (Aop Bop : A →L[ℝ] ShellL2Mat ω) (u v : A) :
    (weightedCurvBilinL μ Lc b₁ b₂ b₃ w hw_meas hw_bd).bilinearComp Aop Bop u v =
      ∫ x in (ω : Set ℝ²),
        w x * curvEnergyBilin μ Lc b₁ b₂ b₃ (shellL2MatEval (Aop u) x) (shellL2MatEval (Bop v) x) :=
  (ContinuousLinearMap.bilinearComp_apply (weightedCurvBilinL μ Lc b₁ b₂ b₃ w hw_meas hw_bd)
    Aop Bop u v).trans
    (weightedCurvBilin_eq_integral μ Lc b₁ b₂ b₃ w hw_meas hw_bd (Aop u) (Bop v))

/-- Almost-everywhere evaluation of `E * B + C * K`. -/
theorem sop_eval_ae {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (Bmat Cmat : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hBm : ∀ i j, AEStronglyMeasurable (fun x ↦ Bmat x i j) (volume.restrict (ω : Set ℝ²)))
    (hBb : ∃ C, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |Bmat x i j| ≤ C)
    (hCm : ∀ i j, AEStronglyMeasurable (fun x ↦ Cmat x i j) (volume.restrict (ω : Set ℝ²)))
    (hCb : ∃ C, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |Cmat x i j| ≤ C)
    (Eop Kop : A →L[ℝ] ShellL2Mat ω) (z : A) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (((mulMatRightL Bmat hBm hBb).comp Eop +
        (mulMatLeftL Cmat hCm hCb).comp Kop) z) x =
        shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x := by
  have hS : ((mulMatRightL Bmat hBm hBb).comp Eop +
      (mulMatLeftL Cmat hCm hCb).comp Kop) z =
      mulMatRightL Bmat hBm hBb (Eop z) + mulMatLeftL Cmat hCm hCb (Kop z) := by
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [add_eval_ae (mulMatRightL Bmat hBm hBb (Eop z))
      (mulMatLeftL Cmat hCm hCb (Kop z)),
    mulMatRightL_apply_ae Bmat hBm hBb (Eop z),
    mulMatLeftL_apply_ae Cmat hCm hCb (Kop z)] with x h1 h2 h3
  rw [hS, h1, h2, h3]

/-- Almost-everywhere evaluation of `(E * B + C * K) * B`. -/
theorem sbop_eval_ae {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (Bmat Cmat : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hBm : ∀ i j, AEStronglyMeasurable (fun x ↦ Bmat x i j) (volume.restrict (ω : Set ℝ²)))
    (hBb : ∃ C, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |Bmat x i j| ≤ C)
    (hCm : ∀ i j, AEStronglyMeasurable (fun x ↦ Cmat x i j) (volume.restrict (ω : Set ℝ²)))
    (hCb : ∃ C, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |Cmat x i j| ≤ C)
    (Eop Kop : A →L[ℝ] ShellL2Mat ω) (z : A) :
    let Sop := (mulMatRightL Bmat hBm hBb).comp Eop + (mulMatLeftL Cmat hCm hCb).comp Kop
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval ((mulMatRightL Bmat hBm hBb).comp Sop z) x =
        (shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x) * Bmat x := by
  intro Sop
  have hSB : ((mulMatRightL Bmat hBm hBb).comp Sop) z = mulMatRightL Bmat hBm hBb (Sop z) :=
    ContinuousLinearMap.comp_apply _ _ _
  filter_upwards [mulMatRightL_apply_ae Bmat hBm hBb (Sop z),
    sop_eval_ae Bmat Cmat hBm hBb hCm hCb Eop Kop z] with x h1 h2
  rw [hSB, h1, h2]

/-- Almost-everywhere evaluation of `K * B`. -/
theorem kbop_eval_ae {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (Bmat : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hBm : ∀ i j, AEStronglyMeasurable (fun x ↦ Bmat x i j) (volume.restrict (ω : Set ℝ²)))
    (hBb : ∃ C, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |Bmat x i j| ≤ C)
    (Kop : A →L[ℝ] ShellL2Mat ω) (z : A) :
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval ((mulMatRightL Bmat hBm hBb).comp Kop z) x =
        shellL2MatEval (Kop z) x * Bmat x :=
  mulMatRightL_apply_ae Bmat hBm hBb (Kop z)

/-- Almost-everywhere evaluation of `K * B ^ 2`. -/
theorem kb2op_eval_ae {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (Bmat : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    (hBm : ∀ i j, AEStronglyMeasurable (fun x ↦ Bmat x i j) (volume.restrict (ω : Set ℝ²)))
    (hBb : ∃ C, ∀ x ∈ (ω : Set ℝ²), ∀ i j, |Bmat x i j| ≤ C)
    (Kop : A →L[ℝ] ShellL2Mat ω) (z : A) :
    let KBop := (mulMatRightL Bmat hBm hBb).comp Kop
    ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval ((mulMatRightL Bmat hBm hBb).comp KBop z) x =
        shellL2MatEval (Kop z) x * Bmat x ^ 2 := by
  intro KBop
  have hKB : ((mulMatRightL Bmat hBm hBb).comp KBop) z = mulMatRightL Bmat hBm hBb (KBop z) :=
    ContinuousLinearMap.comp_apply _ _ _
  filter_upwards [mulMatRightL_apply_ae Bmat hBm hBb (KBop z),
    kbop_eval_ae Bmat hBm hBb Kop z] with x h1 h2
  rw [hKB, h1, h2, Matrix.mul_assoc, sq]

end WeightedBuilders

/-! ### 3. Variational $O(h^5)$ Form `\eqref{wfproblem}` and Functional `\eqref{e89l}` -/

section VariationalFormH5

variable {ω : Opens ℝ²} {y₀ : ℝ² → ℝ³}

private lemma integral_add_ten {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) (h₆ : Integrable f₆ μ)
    (h₇ : Integrable f₇ μ) (h₈ : Integrable f₈ μ) (h₉ : Integrable f₉ μ)
    (h₁₀ : Integrable f₁₀ μ) :
    (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) + (∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ) + (∫ x, f₅ x ∂μ) +
      (∫ x, f₆ x ∂μ) + (∫ x, f₇ x ∂μ) + (∫ x, f₈ x ∂μ) + (∫ x, f₉ x ∂μ) + (∫ x, f₁₀ x ∂μ) =
    ∫ x, (f₁ x + f₂ x + f₃ x + f₄ x + f₅ x + f₆ x + f₇ x + f₈ x + f₉ x + f₁₀ x) ∂μ := by
  have h12 := h₁.fun_add h₂
  have h13 := h12.fun_add h₃
  have h14 := h13.fun_add h₄
  have h15 := h14.fun_add h₅
  have h16 := h15.fun_add h₆
  have h17 := h16.fun_add h₇
  have h18 := h17.fun_add h₈
  have h19 := h18.fun_add h₉
  rw [← integral_add h₁ h₂, ← integral_add h12 h₃, ← integral_add h13 h₄, ← integral_add h14 h₅,
    ← integral_add h15 h₆, ← integral_add h16 h₇, ← integral_add h17 h₈, ← integral_add h18 h₉,
    ← integral_add h19 h₁₀]

private lemma h5_integrand_factor (h K H D t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : ℝ) :
    (h + K * (h ^ 3 / 12)) * D * t1 + (h ^ 3 / 12 + -(h ^ 5 / 80) * K) * D * t2 +
      -(h ^ 3 / 6) * H * D * t3 + -(h ^ 3 / 6) * H * D * t4 +
      (h ^ 3 / 12) * D * t5 + (h ^ 3 / 12) * D * t6 + (h ^ 5 / 80) * D * t7 +
      (h + -(h ^ 3 / 12) * K) * D * t8 + (h ^ 3 / 12 + -(h ^ 5 / 80) * K) * D * t9 +
      (h ^ 5 / 80) * D * t10 =
    ((h + K * h ^ 3 / 12) * t1 + (h ^ 3 / 12 - K * h ^ 5 / 80) * t2 -
      (h ^ 3 / 6) * H * t3 - (h ^ 3 / 6) * H * t4 +
      (h ^ 3 / 12) * t5 + (h ^ 3 / 12) * t6 + (h ^ 5 / 80) * t7 +
      (h - K * h ^ 3 / 12) * t8 + (h ^ 3 / 12 - K * h ^ 5 / 80) * t9 +
      (h ^ 5 / 80) * t10) * D := by
  ring

private lemma h5_pointwise_id (μ lam μc Lc b₁ b₂ b₃ h K H D : ℝ)
    (B C E₁ K₁ E₂ K₂ : Matrix (Fin 3) (Fin 3) ℝ)
    {wPlus wMinus wMid wH wSixth wH5 : ℝ}
    {S₁ S₂ SB₁ SB₂ KB₁ KB₂ KB2₁ KB2₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hwp : wPlus = (h + K * (h ^ 3 / 12)) * D)
    (hwm : wMinus = (h + -(h ^ 3 / 12) * K) * D)
    (hwmid : wMid = (h ^ 3 / 12 + -(h ^ 5 / 80) * K) * D)
    (hwh : wH = (-(h ^ 3 / 6) * H) * D)
    (hws : wSixth = (h ^ 3 / 12) * D)
    (hwh5 : wH5 = (h ^ 5 / 80) * D)
    (hS₁ : S₁ = E₁ * B + C * K₁) (hS₂ : S₂ = E₂ * B + C * K₂)
    (hSB₁ : SB₁ = (E₁ * B + C * K₁) * B) (hSB₂ : SB₂ = (E₂ * B + C * K₂) * B)
    (hKB₁ : KB₁ = K₁ * B) (hKB₂ : KB₂ = K₂ * B)
    (hKB2₁ : KB2₁ = K₁ * B ^ 2) (hKB2₂ : KB2₂ = K₂ * B ^ 2) :
    wPlus * shellEnergyBilin μ lam μc E₁ E₂ +
      wMid * shellEnergyBilin μ lam μc S₁ S₂ +
      wH * shellEnergyBilin μ lam μc E₁ S₂ +
      wH * shellEnergyBilin μ lam μc S₁ E₂ +
      wSixth * shellEnergyBilin μ lam μc E₁ SB₂ +
      wSixth * shellEnergyBilin μ lam μc SB₁ E₂ +
      wH5 * mpEnergyBilin μ lam μc SB₁ SB₂ +
      wMinus * curvEnergyBilin μ Lc b₁ b₂ b₃ K₁ K₂ +
      wMid * curvEnergyBilin μ Lc b₁ b₂ b₃ KB₁ KB₂ +
      wH5 * curvEnergyBilin μ Lc b₁ b₂ b₃ KB2₁ KB2₂ =
    shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h K H B C E₁ K₁ E₂ K₂ * D := by
  subst hwp hwm hwmid hwh hws hwh5 hS₁ hS₂ hSB₁ hSB₂ hKB₁ hKB₂ hKB2₁ hKB2₂
  rw [shellEnergyBilinH5_def]
  dsimp only
  rw [shellEnergyBilin_symm μ lam μc (E₁ * B + C * K₁) E₂,
    shellEnergyBilin_symm μ lam μc ((E₁ * B + C * K₁) * B) E₂]
  exact h5_integrand_factor h K H D _ _ _ _ _ _ _ _ _ _

private lemma add_ten_eq {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ : ℝ}
    (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) (h₃ : a₃ = b₃) (h₄ : a₄ = b₄) (h₅ : a₅ = b₅)
    (h₆ : a₆ = b₆) (h₇ : a₇ = b₇) (h₈ : a₈ = b₈) (h₉ : a₉ = b₉) (h₁₀ : a₁₀ = b₁₀) :
    a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉ + a₁₀ =
      b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇ + b₈ + b₉ + b₁₀ := by
  rw [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀]

private def shellBilinH5Raw {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (μ lam μc Lc b₁ b₂ b₃ : ℝ)
    {wPlus wMinus wMid wH wSixth wH5 : ℝ² → ℝ}
    (hwPlus_m : AEStronglyMeasurable wPlus (volume.restrict (ω : Set ℝ²)))
    (hwPlus_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wPlus x| ≤ M)
    (hwMinus_m : AEStronglyMeasurable wMinus (volume.restrict (ω : Set ℝ²)))
    (hwMinus_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wMinus x| ≤ M)
    (hwMid_m : AEStronglyMeasurable wMid (volume.restrict (ω : Set ℝ²)))
    (hwMid_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wMid x| ≤ M)
    (hwH_m : AEStronglyMeasurable wH (volume.restrict (ω : Set ℝ²)))
    (hwH_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wH x| ≤ M)
    (hwSixth_m : AEStronglyMeasurable wSixth (volume.restrict (ω : Set ℝ²)))
    (hwSixth_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wSixth x| ≤ M)
    (hwH5_m : AEStronglyMeasurable wH5 (volume.restrict (ω : Set ℝ²)))
    (hwH5_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wH5 x| ≤ M)
    (Eop Kop Sop SBop KBop KB2op : A →L[ℝ] ShellL2Mat ω) :
    A →L[ℝ] A →L[ℝ] ℝ :=
  (weightedShellBilinL μ lam μc wPlus hwPlus_m hwPlus_b).bilinearComp Eop Eop +
    (weightedShellBilinL μ lam μc wMid hwMid_m hwMid_b).bilinearComp Sop Sop +
    (weightedShellBilinL μ lam μc wH hwH_m hwH_b).bilinearComp Eop Sop +
    (weightedShellBilinL μ lam μc wH hwH_m hwH_b).bilinearComp Sop Eop +
    (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp Eop SBop +
    (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp SBop Eop +
    (weightedMpBilinL μ lam μc wH5 hwH5_m hwH5_b).bilinearComp SBop SBop +
    (weightedCurvBilinL μ Lc b₁ b₂ b₃ wMinus hwMinus_m hwMinus_b).bilinearComp Kop Kop +
    (weightedCurvBilinL μ Lc b₁ b₂ b₃ wMid hwMid_m hwMid_b).bilinearComp KBop KBop +
    (weightedCurvBilinL μ Lc b₁ b₂ b₃ wH5 hwH5_m hwH5_b).bilinearComp KB2op KB2op

private lemma h5_integrand_ae {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (Kfn Hfn Dfn : ℝ² → ℝ) (Bmat Cmat : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    {wPlus wMinus wMid wH wSixth wH5 : ℝ² → ℝ}
    (hwPlus_eq : ∀ x, wPlus x = (h + Kfn x * (h ^ 3 / 12)) * Dfn x)
    (hwMinus_eq : ∀ x, wMinus x = (h + -(h ^ 3 / 12) * Kfn x) * Dfn x)
    (hwMid_eq : ∀ x, wMid x = (h ^ 3 / 12 + -(h ^ 5 / 80) * Kfn x) * Dfn x)
    (hwH_eq : ∀ x, wH x = (-(h ^ 3 / 6) * Hfn x) * Dfn x)
    (hwSixth_eq : ∀ x, wSixth x = (h ^ 3 / 12) * Dfn x)
    (hwH5_eq : ∀ x, wH5 x = (h ^ 5 / 80) * Dfn x)
    (Eop Kop Sop SBop KBop KB2op : A →L[ℝ] ShellL2Mat ω)
    (hS_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (Sop z) x =
        shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x)
    (hSB_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (SBop z) x =
        (shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x) * Bmat x)
    (hKB_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (KBop z) x = shellL2MatEval (Kop z) x * Bmat x)
    (hKB2_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (KB2op z) x = shellL2MatEval (Kop z) x * Bmat x ^ 2)
    (u v : A) :
    (fun x ↦
      wPlus x * shellEnergyBilin μ lam μc (shellL2MatEval (Eop u) x) (shellL2MatEval (Eop v) x) +
      wMid x * shellEnergyBilin μ lam μc (shellL2MatEval (Sop u) x) (shellL2MatEval (Sop v) x) +
      wH x * shellEnergyBilin μ lam μc (shellL2MatEval (Eop u) x) (shellL2MatEval (Sop v) x) +
      wH x * shellEnergyBilin μ lam μc (shellL2MatEval (Sop u) x) (shellL2MatEval (Eop v) x) +
      wSixth x * shellEnergyBilin μ lam μc (shellL2MatEval (Eop u) x) (shellL2MatEval (SBop v) x) +
      wSixth x * shellEnergyBilin μ lam μc (shellL2MatEval (SBop u) x) (shellL2MatEval (Eop v) x) +
      wH5 x * mpEnergyBilin μ lam μc (shellL2MatEval (SBop u) x) (shellL2MatEval (SBop v) x) +
      wMinus x * curvEnergyBilin μ Lc b₁ b₂ b₃ (shellL2MatEval (Kop u) x)
        (shellL2MatEval (Kop v) x) +
      wMid x * curvEnergyBilin μ Lc b₁ b₂ b₃ (shellL2MatEval (KBop u) x)
        (shellL2MatEval (KBop v) x) +
      wH5 x * curvEnergyBilin μ Lc b₁ b₂ b₃ (shellL2MatEval (KB2op u) x)
        (shellL2MatEval (KB2op v) x)) =ᵐ[volume.restrict (ω : Set ℝ²)]
    fun x ↦
      shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h (Kfn x) (Hfn x) (Bmat x) (Cmat x)
        (shellL2MatEval (Eop u) x) (shellL2MatEval (Kop u) x)
        (shellL2MatEval (Eop v) x) (shellL2MatEval (Kop v) x) * Dfn x := by
  filter_upwards [hS_eval u, hS_eval v, hSB_eval u, hSB_eval v, hKB_eval u, hKB_eval v,
    hKB2_eval u, hKB2_eval v] with x hSu hSv hSBu hSBv hKBu hKBv hKB2u hKB2v
  exact h5_pointwise_id μ lam μc Lc b₁ b₂ b₃ h (Kfn x) (Hfn x) (Dfn x) (Bmat x) (Cmat x)
    (shellL2MatEval (Eop u) x) (shellL2MatEval (Kop u) x)
    (shellL2MatEval (Eop v) x) (shellL2MatEval (Kop v) x)
    (hwPlus_eq x) (hwMinus_eq x) (hwMid_eq x) (hwH_eq x) (hwSixth_eq x) (hwH5_eq x)
    hSu hSv hSBu hSBv hKBu hKBv hKB2u hKB2v

private lemma shellBilinH5Raw_eq_and_integrable
    {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ)
    (Kfn Hfn Dfn : ℝ² → ℝ) (Bmat Cmat : ℝ² → Matrix (Fin 3) (Fin 3) ℝ)
    {wPlus wMinus wMid wH wSixth wH5 : ℝ² → ℝ}
    (hwPlus_m : AEStronglyMeasurable wPlus (volume.restrict (ω : Set ℝ²)))
    (hwPlus_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wPlus x| ≤ M)
    (hwMinus_m : AEStronglyMeasurable wMinus (volume.restrict (ω : Set ℝ²)))
    (hwMinus_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wMinus x| ≤ M)
    (hwMid_m : AEStronglyMeasurable wMid (volume.restrict (ω : Set ℝ²)))
    (hwMid_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wMid x| ≤ M)
    (hwH_m : AEStronglyMeasurable wH (volume.restrict (ω : Set ℝ²)))
    (hwH_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wH x| ≤ M)
    (hwSixth_m : AEStronglyMeasurable wSixth (volume.restrict (ω : Set ℝ²)))
    (hwSixth_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wSixth x| ≤ M)
    (hwH5_m : AEStronglyMeasurable wH5 (volume.restrict (ω : Set ℝ²)))
    (hwH5_b : ∃ M, ∀ x ∈ (ω : Set ℝ²), |wH5 x| ≤ M)
    (hwPlus_eq : ∀ x, wPlus x = (h + Kfn x * (h ^ 3 / 12)) * Dfn x)
    (hwMinus_eq : ∀ x, wMinus x = (h + -(h ^ 3 / 12) * Kfn x) * Dfn x)
    (hwMid_eq : ∀ x, wMid x = (h ^ 3 / 12 + -(h ^ 5 / 80) * Kfn x) * Dfn x)
    (hwH_eq : ∀ x, wH x = (-(h ^ 3 / 6) * Hfn x) * Dfn x)
    (hwSixth_eq : ∀ x, wSixth x = (h ^ 3 / 12) * Dfn x)
    (hwH5_eq : ∀ x, wH5 x = (h ^ 5 / 80) * Dfn x)
    (Eop Kop Sop SBop KBop KB2op : A →L[ℝ] ShellL2Mat ω)
    (hS_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (Sop z) x =
        shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x)
    (hSB_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (SBop z) x =
        (shellL2MatEval (Eop z) x * Bmat x + Cmat x * shellL2MatEval (Kop z) x) * Bmat x)
    (hKB_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (KBop z) x = shellL2MatEval (Kop z) x * Bmat x)
    (hKB2_eval : ∀ z, ∀ᵐ x ∂volume.restrict (ω : Set ℝ²),
      shellL2MatEval (KB2op z) x = shellL2MatEval (Kop z) x * Bmat x ^ 2)
    (u v : A) :
    (shellBilinH5Raw μ lam μc Lc b₁ b₂ b₃ hwPlus_m hwPlus_b hwMinus_m hwMinus_b
      hwMid_m hwMid_b hwH_m hwH_b hwSixth_m hwSixth_b hwH5_m hwH5_b
      Eop Kop Sop SBop KBop KB2op u v =
      ∫ x in (ω : Set ℝ²),
        shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h (Kfn x) (Hfn x) (Bmat x) (Cmat x)
          (shellL2MatEval (Eop u) x) (shellL2MatEval (Kop u) x)
          (shellL2MatEval (Eop v) x) (shellL2MatEval (Kop v) x) * Dfn x) ∧
    Integrable (fun x ↦
      shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h (Kfn x) (Hfn x) (Bmat x) (Cmat x)
        (shellL2MatEval (Eop u) x) (shellL2MatEval (Kop u) x)
        (shellL2MatEval (Eop v) x) (shellL2MatEval (Kop v) x) * Dfn x)
      (volume.restrict (ω : Set ℝ²)) := by
  have i1 := integrable_weighted_shell μ lam μc wPlus hwPlus_m hwPlus_b (Eop u) (Eop v)
  have i2 := integrable_weighted_shell μ lam μc wMid hwMid_m hwMid_b (Sop u) (Sop v)
  have i3 := integrable_weighted_shell μ lam μc wH hwH_m hwH_b (Eop u) (Sop v)
  have i4 := integrable_weighted_shell μ lam μc wH hwH_m hwH_b (Sop u) (Eop v)
  have i5 := integrable_weighted_shell μ lam μc wSixth hwSixth_m hwSixth_b (Eop u) (SBop v)
  have i6 := integrable_weighted_shell μ lam μc wSixth hwSixth_m hwSixth_b (SBop u) (Eop v)
  have i7 := integrable_weighted_mp μ lam μc wH5 hwH5_m hwH5_b (SBop u) (SBop v)
  have i8 := integrable_weighted_curv μ Lc b₁ b₂ b₃ wMinus hwMinus_m hwMinus_b (Kop u) (Kop v)
  have i9 := integrable_weighted_curv μ Lc b₁ b₂ b₃ wMid hwMid_m hwMid_b (KBop u) (KBop v)
  have i10 := integrable_weighted_curv μ Lc b₁ b₂ b₃ wH5 hwH5_m hwH5_b (KB2op u) (KB2op v)
  have hae := h5_integrand_ae μ lam μc Lc b₁ b₂ b₃ h Kfn Hfn Dfn Bmat Cmat
    hwPlus_eq hwMinus_eq hwMid_eq hwH_eq hwSixth_eq hwH5_eq
    Eop Kop Sop SBop KBop KB2op hS_eval hSB_eval hKB_eval hKB2_eval u v
  have hexp :
      shellBilinH5Raw μ lam μc Lc b₁ b₂ b₃ hwPlus_m hwPlus_b hwMinus_m hwMinus_b
        hwMid_m hwMid_b hwH_m hwH_b hwSixth_m hwSixth_b hwH5_m hwH5_b
        Eop Kop Sop SBop KBop KB2op u v =
      (weightedShellBilinL μ lam μc wPlus hwPlus_m hwPlus_b).bilinearComp Eop Eop u v +
        (weightedShellBilinL μ lam μc wMid hwMid_m hwMid_b).bilinearComp Sop Sop u v +
        (weightedShellBilinL μ lam μc wH hwH_m hwH_b).bilinearComp Eop Sop u v +
        (weightedShellBilinL μ lam μc wH hwH_m hwH_b).bilinearComp Sop Eop u v +
        (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp Eop SBop u v +
        (weightedShellBilinL μ lam μc wSixth hwSixth_m hwSixth_b).bilinearComp SBop Eop u v +
        (weightedMpBilinL μ lam μc wH5 hwH5_m hwH5_b).bilinearComp SBop SBop u v +
        (weightedCurvBilinL μ Lc b₁ b₂ b₃ wMinus hwMinus_m hwMinus_b).bilinearComp Kop Kop u v +
        (weightedCurvBilinL μ Lc b₁ b₂ b₃ wMid hwMid_m hwMid_b).bilinearComp KBop KBop u v +
        (weightedCurvBilinL μ Lc b₁ b₂ b₃ wH5 hwH5_m hwH5_b).bilinearComp KB2op KB2op u v := by
    simp only [shellBilinH5Raw, add_apply]
  refine ⟨hexp.trans ((add_ten_eq
    (weightedShell_bilinearComp_eq μ lam μc wPlus hwPlus_m hwPlus_b Eop Eop u v)
    (weightedShell_bilinearComp_eq μ lam μc wMid hwMid_m hwMid_b Sop Sop u v)
    (weightedShell_bilinearComp_eq μ lam μc wH hwH_m hwH_b Eop Sop u v)
    (weightedShell_bilinearComp_eq μ lam μc wH hwH_m hwH_b Sop Eop u v)
    (weightedShell_bilinearComp_eq μ lam μc wSixth hwSixth_m hwSixth_b Eop SBop u v)
    (weightedShell_bilinearComp_eq μ lam μc wSixth hwSixth_m hwSixth_b SBop Eop u v)
    (weightedMp_bilinearComp_eq μ lam μc wH5 hwH5_m hwH5_b SBop SBop u v)
    (weightedCurv_bilinearComp_eq μ Lc b₁ b₂ b₃ wMinus hwMinus_m hwMinus_b Kop Kop u v)
    (weightedCurv_bilinearComp_eq μ Lc b₁ b₂ b₃ wMid hwMid_m hwMid_b KBop KBop u v)
    (weightedCurv_bilinearComp_eq μ Lc b₁ b₂ b₃ wH5 hwH5_m hwH5_b KB2op KB2op u v)).trans
    ((integral_add_ten i1 i2 i3 i4 i5 i6 i7 i8 i9 i10).trans (integral_congr_ae hae))), ?_⟩
  exact (((((((((i1.fun_add i2).fun_add i3).fun_add i4).fun_add i5).fun_add i6).fun_add
    i7).fun_add i8).fun_add i9).fun_add i10).congr hae

/-- Continuous bilinear form `\mathcal{B}^{\mathrm{lin}}` of the $O(h^5)$ linear Cosserat shell
model (`\eqref{wfproblem}`). -/
def shellBilinFormH5 (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) :
    AdmissibleSpace ω →L[ℝ] AdmissibleSpace ω →L[ℝ] ℝ :=
  let g := geom_tensors_meas_bd hy₀ hΘ ha₀ hdet hκ
  let hB := g.1; let hC := g.2.1; let hH := g.2.2.1; let hK := g.2.2.2.1; let hD := g.2.2.2.2
  let Eop := linStrainOp hy₀ hΘ ha₀ hdet
  let Kop := linCurvOp hy₀ hΘ ha₀ hdet
  let Bop := mulMatRightL (tensorB y₀) hB.1 hB.2
  let Cop := mulMatLeftL (tensorC y₀) hC.1 hC.2
  let Sop := Bop.comp Eop + Cop.comp Kop
  let SBop := Bop.comp Sop
  let KBop := Bop.comp Kop
  let KB2op := Bop.comp KBop
  let wPlus := prod_aesm_bd (add_aesm_bd (const_aesm_bd h)
    (prod_aesm_bd hK (const_aesm_bd (h ^ 3 / 12)))) hD
  let wMinus := prod_aesm_bd (add_aesm_bd (const_aesm_bd h)
    (prod_aesm_bd (const_aesm_bd (-(h ^ 3 / 12))) hK)) hD
  let wMid := prod_aesm_bd (add_aesm_bd (const_aesm_bd (h ^ 3 / 12))
    (prod_aesm_bd (const_aesm_bd (-(h ^ 5 / 80))) hK)) hD
  let wH := prod_aesm_bd (prod_aesm_bd (const_aesm_bd (-(h ^ 3 / 6))) hH) hD
  let wSixth := prod_aesm_bd (const_aesm_bd (h ^ 3 / 12)) hD
  let wH5 := prod_aesm_bd (const_aesm_bd (h ^ 5 / 80)) hD
  shellBilinH5Raw μ lam μc Lc b₁ b₂ b₃ wPlus.1 wPlus.2 wMinus.1 wMinus.2
    wMid.1 wMid.2 wH.1 wH.2 wSixth.1 wSixth.2 wH5.1 wH5.2 Eop Kop Sop SBop KBop KB2op

/-- Integral representation of `shellBilinFormH5` matching `\eqref{wfproblem}` (`lines 815–831`).
-/
theorem shellBilinFormH5_eq_integral (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (u v : AdmissibleSpace ω) :
    shellBilinFormH5 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u v =
      ∫ x in (ω : Set ℝ²),
        shellEnergyBilinH5 μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x)
          (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
          (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x)
          (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet v) x)
          (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet v) x) *
          (gradTheta0 y₀ x).det := by
  let g := geom_tensors_meas_bd hy₀ hΘ ha₀ hdet hκ
  let hB := g.1; let hC := g.2.1; let hH := g.2.2.1; let hK := g.2.2.2.1; let hD := g.2.2.2.2
  let Eop := linStrainOp hy₀ hΘ ha₀ hdet
  let Kop := linCurvOp hy₀ hΘ ha₀ hdet
  unfold shellBilinFormH5
  exact (shellBilinH5Raw_eq_and_integrable μ lam μc Lc b₁ b₂ b₃ h
    (gaussCurv y₀) (meanCurv y₀) (fun x ↦ (gradTheta0 y₀ x).det) (tensorB y₀) (tensorC y₀)
    _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    Eop Kop _ _ _ _
    (sop_eval_ae (tensorB y₀) (tensorC y₀) hB.1 hB.2 hC.1 hC.2 Eop Kop)
    (sbop_eval_ae (tensorB y₀) (tensorC y₀) hB.1 hB.2 hC.1 hC.2 Eop Kop)
    (kbop_eval_ae (tensorB y₀) hB.1 hB.2 Kop)
    (kb2op_eval_ae (tensorB y₀) hB.1 hB.2 Kop)
    u v).1

/-- Diagonal integral representation of `shellBilinFormH5` via `shellEnergyH5`. -/
theorem shellBilinFormH5_self_eq_integral (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (u : AdmissibleSpace ω) :
    shellBilinFormH5 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u =
      ∫ x in (ω : Set ℝ²),
        shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x)
          (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
          (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x) *
          (gradTheta0 y₀ x).det := by
  refine (shellBilinFormH5_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congrArg (· * (gradTheta0 y₀ x).det)
        (shellEnergyBilinH5_self μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x) _ _)))

/-- Integrability of the $O(h^5)$ weighted shell energy density over `\omega`. -/
theorem integrable_shellEnergyH5 (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (u : AdmissibleSpace ω) :
    Integrable
      (fun x ↦ shellEnergyH5 μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
        (tensorB y₀ x) (tensorC y₀ x)
        (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
        (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x) *
        (gradTheta0 y₀ x).det)
      (volume.restrict (ω : Set ℝ²)) := by
  let g := geom_tensors_meas_bd hy₀ hΘ ha₀ hdet hκ
  let hB := g.1; let hC := g.2.1; let hH := g.2.2.1; let hK := g.2.2.2.1; let hD := g.2.2.2.2
  let Eop := linStrainOp hy₀ hΘ ha₀ hdet
  let Kop := linCurvOp hy₀ hΘ ha₀ hdet
  let Bop := mulMatRightL (tensorB y₀) hB.1 hB.2
  let Cop := mulMatLeftL (tensorC y₀) hC.1 hC.2
  let Sop := Bop.comp Eop + Cop.comp Kop
  let SBop := Bop.comp Sop
  let KBop := Bop.comp Kop
  let KB2op := Bop.comp KBop
  let wPlus := prod_aesm_bd (add_aesm_bd (const_aesm_bd h)
    (prod_aesm_bd hK (const_aesm_bd (h ^ 3 / 12)))) hD
  let wMinus := prod_aesm_bd (add_aesm_bd (const_aesm_bd h)
    (prod_aesm_bd (const_aesm_bd (-(h ^ 3 / 12))) hK)) hD
  let wMid := prod_aesm_bd (add_aesm_bd (const_aesm_bd (h ^ 3 / 12))
    (prod_aesm_bd (const_aesm_bd (-(h ^ 5 / 80))) hK)) hD
  let wH := prod_aesm_bd (prod_aesm_bd (const_aesm_bd (-(h ^ 3 / 6))) hH) hD
  let wSixth := prod_aesm_bd (const_aesm_bd (h ^ 3 / 12)) hD
  let wH5 := prod_aesm_bd (const_aesm_bd (h ^ 5 / 80)) hD
  refine (shellBilinH5Raw_eq_and_integrable μ lam μc Lc b₁ b₂ b₃ h
    (gaussCurv y₀) (meanCurv y₀) (fun x ↦ (gradTheta0 y₀ x).det) (tensorB y₀) (tensorC y₀)
    wPlus.1 wPlus.2 wMinus.1 wMinus.2 wMid.1 wMid.2 wH.1 wH.2 wSixth.1 wSixth.2 wH5.1 wH5.2
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    Eop Kop Sop SBop KBop KB2op
    (sop_eval_ae (tensorB y₀) (tensorC y₀) hB.1 hB.2 hC.1 hC.2 Eop Kop)
    (sbop_eval_ae (tensorB y₀) (tensorC y₀) hB.1 hB.2 hC.1 hC.2 Eop Kop)
    (kbop_eval_ae (tensorB y₀) hB.1 hB.2 Kop)
    (kb2op_eval_ae (tensorB y₀) hB.1 hB.2 Kop)
    u u).2.congr (Filter.Eventually.of_forall fun x ↦
      congrArg (· * (gradTheta0 y₀ x).det)
        (shellEnergyBilinH5_self μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x) _ _))

/-- Symmetry of `shellBilinFormH5`. -/
theorem shellBilinFormH5_symm (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (u v : AdmissibleSpace ω) :
    shellBilinFormH5 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u v =
      shellBilinFormH5 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h v u :=
  (shellBilinFormH5_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u v).trans
    ((integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congrArg (· * (gradTheta0 y₀ x).det)
        (shellEnergyBilinH5_symm μ lam μc Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x) _ _ _ _))).trans
      (shellBilinFormH5_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h v u).symm)

/-- Linearized $O(h^5)$ variational energy functional `I(v, \vartheta)` (`\eqref{e89l}`). -/
def shellEnergyFunctionalH5 (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (PiLin : StrongDual ℝ (AdmissibleSpace ω))
    (u : AdmissibleSpace ω) : ℝ :=
  shellBilinFormH5 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u - PiLin u

theorem shellEnergyFunctionalH5_def (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (PiLin : StrongDual ℝ (AdmissibleSpace ω))
    (u : AdmissibleSpace ω) :
    shellEnergyFunctionalH5 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h PiLin u =
      shellBilinFormH5 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u - PiLin u := by
  rfl

end VariationalFormH5

end Papers.arxiv_2208_04574

end
