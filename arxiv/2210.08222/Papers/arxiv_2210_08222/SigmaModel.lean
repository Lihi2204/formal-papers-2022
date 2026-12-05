/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2210_08222.FrameVariational
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Shape-Gauge Yang-Mills Equations and Nonlinear Grassmannian $\sigma$-Model

This module formalizes the second half of Section 3.2 (*Rotating blade dynamics*, Eqs. (24)–(26))
of Zatloukal and Vedl (`arXiv:2210.08222`) on flat $d$-dimensional spacetime equipped with a
constant diagonal metric $\eta : \mathrm{Fin}\,d \to \mathbb{R}$, under standard Lean axioms.

* **Shape-gauge Yang-Mills equation (Eq. (24))**:
  Projecting the ambient adjoint covariant divergence of the ambient curvature gives
  $$P\,\mathcal{D}_\mu \Omega_{\mu\nu} = V (D_\mu F_{\mu\nu}) V^\dagger,$$
  so the shape-gauge Yang-Mills equation $P\,\mathcal{D}^\mu \Omega_{\mu\nu} = 0$ holds if and
  only if the standard Yang-Mills equation $D^\mu F_{\mu\nu} = 0$ holds for $A_\mu =
  -i V^\dagger \partial_\mu V$.
* **Nonlinear Grassmannian $\sigma$-model (Eqs. (25)–(26))**:
  For a general Hermitian involutive rotating blade $R : \mathbb{R}^d \to \mathbb{C}^{N \times N}$
  ($R^\dagger = R$, $R^2 = I_N$) as well as for the frame-induced blade $R = 2 V V^\dagger - I_N$,
  we define the blade shape operator $S_\mu[R] = -\tfrac{i}{2} R \partial_\mu R$, the $\sigma$-model
  Lagrangian density $\mathcal{L}_\sigma[R] = -\tfrac{1}{4} \mathrm{Tr}(\partial_\mu R\,
  \partial^\mu R) = -\mathrm{Tr}(S_\mu S^\mu)$, the equation-of-motion operator
  $\partial_\mu S^\mu$, and the action and action-difference integrals $\mathcal{S}_\sigma[R]$,
  $\mathcal{S}_\sigma[R'] - \mathcal{S}_\sigma[R]$. Under unitary conjugation deformations
  $R(\varepsilon) = e^{i \varepsilon B} R e^{-i \varepsilon B}$ (and the compatible frame
  deformation $V(\varepsilon) = e^{i \varepsilon B} V$), we prove the pointwise first variation
  $\delta R = i[B, R]$, joint $C^k$ smoothness, the Eq. (26) divergence identity, exact
  `HasDerivAt` of the action integral, and the bidirectional Euler-Lagrange characterization
  that the $\sigma$-model action is stationary for all compactly supported Hermitian $B$ if and
  only if $\partial_\mu S^\mu = 0$.

## Main declarations

* `Papers.arxiv_2210_08222.SigmaModel.shapeGaugeYMDiv`,
  `Papers.arxiv_2210_08222.SigmaModel.proj_ambientAdjCovDeriv_curvature_eq`,
  `Papers.arxiv_2210_08222.SigmaModel.shapeGaugeYMDiv_eq`,
  `Papers.arxiv_2210_08222.SigmaModel.shapeGauge_yangMills_iff`: Eq. (24).
* `Papers.arxiv_2210_08222.SigmaModel.shapeOpOfBlade`,
  `Papers.arxiv_2210_08222.SigmaModel.sigmaLagrangianOfBlade`,
  `Papers.arxiv_2210_08222.SigmaModel.sigmaLagrangian`,
  `Papers.arxiv_2210_08222.SigmaModel.sigmaEOMOfBlade`,
  `Papers.arxiv_2210_08222.SigmaModel.sigmaEOM`,
  `Papers.arxiv_2210_08222.SigmaModel.sigmaActionOfBlade`,
  `Papers.arxiv_2210_08222.SigmaModel.sigmaActionDiffOfBlade`: Eqs. (25)–(26) objects.
* `Papers.arxiv_2210_08222.SigmaModel.bladeConj`,
  `Papers.arxiv_2210_08222.SigmaModel.rotatingBlade_frameVariation_eq`,
  `Papers.arxiv_2210_08222.SigmaModel.hasDerivAt_bladeConj`,
  `Papers.arxiv_2210_08222.SigmaModel.hasDerivAt_sigmaLagrangian_ofBlade`: unitary conjugation
  variations and pointwise first variation.
* `Papers.arxiv_2210_08222.SigmaModel.sigma_euler_lagrange_identity_ofBlade`,
  `Papers.arxiv_2210_08222.SigmaModel.hasDerivAt_sigmaActionDiff_ofBlade`,
  `Papers.arxiv_2210_08222.SigmaModel.sigmaActionDiff_stationary_iff_ofBlade`,
  `Papers.arxiv_2210_08222.SigmaModel.sigma_action_stationary_iff_ofBlade`,
  `Papers.arxiv_2210_08222.SigmaModel.hasDerivAt_sigmaActionDiff_frameVariation`,
  `Papers.arxiv_2210_08222.SigmaModel.sigmaAction_frameVariation_stationary_iff`: Eq. (26)
  Euler-Lagrange theorems.

## Source correspondence

* `ShapeOp.tex` (Section 3.2, Eqs. `\label{YMshape}`).

## Formalization Notes

None.
-/

public section

open Matrix Complex MeasureTheory
open scoped Matrix ContDiff Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_08222.SigmaModel

open Papers.arxiv_2210_08222.YangMills
open Papers.arxiv_2210_08222.Dynamics

variable {d n N : ℕ}

/-! ### Shape-gauge Yang-Mills equation (Eq. 24) -/

section ShapeGaugeYM

/-- Shape-gauge Yang-Mills divergence `P 𝒟^μ Ω_{μν} = P ∑_μ η_μ 𝒟_μ Ω_{μν}` (Eq. 24). -/
noncomputable def shapeGaugeYMDiv (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (ν : Fin d) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  proj V x * ∑ μ : Fin d, (η μ : ℂ) • ambientAdjCovDeriv V μ (ambientCurvature V μ ν) x

/-- Definitional unfolding of `shapeGaugeYMDiv`. -/
theorem shapeGaugeYMDiv_def (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (ν : Fin d) (x : Fin d → ℝ) :
    shapeGaugeYMDiv η V ν x =
      proj V x * ∑ μ : Fin d, (η μ : ℂ) • ambientAdjCovDeriv V μ (ambientCurvature V μ ν) x := by
  rfl

/-- Lifting the adjoint covariant derivative into the ambient space:
`P 𝒟_μ Ω_{μν} = V (D_μ F_{μν}) V†`. -/
theorem proj_ambientAdjCovDeriv_curvature_eq {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {x : Fin d → ℝ} (hV : ContDiffAt ℝ 3 V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (μ ν : Fin d) :
    proj V x * ambientAdjCovDeriv V μ (ambientCurvature V μ ν) x =
      V x * adjCovDeriv (potOfFrame V) μ (fieldStrength (potOfFrame V) μ ν) x * (V x)ᴴ := by
  have hV2 : ContDiffAt ℝ 2 V x := hV.of_le (by norm_num)
  have hVd : DifferentiableAt ℝ V x := hV2.differentiableAt (by simp)
  have hIsox : (V x)ᴴ * V x = 1 := hIso.self_of_nhds
  have hdP_diff : ∀ α : Fin d, DifferentiableAt ℝ (partialDeriv α (proj V)) x := fun α ↦
    differentiableAt_partialDeriv (contDiffAt_proj hV2) α
  have hV2ev : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 V y := hV2.eventually (by simp)
  have hOm_ev : ∀ᶠ y in nhds x, ambientCurvature V μ ν y =
      (-I : ℂ) • matComm (partialDeriv μ (proj V) y) (partialDeriv ν (proj V) y) := by
    filter_upwards [hV2ev, eventually_eventually_nhds.mpr hIso] with y hyV hyIso
    exact ambientCurvature_eq_comm_proj hyV hyIso μ ν
  have hOm_diff : DifferentiableAt ℝ (ambientCurvature V μ ν) x := by
    have hc : DifferentiableAt ℝ (fun y ↦
        (-I : ℂ) • matComm (partialDeriv μ (proj V) y) (partialDeriv ν (proj V) y)) x := by
      simp_rw [matComm_def]
      exact ((differentiableAt_matrix_mul (hdP_diff μ) (hdP_diff ν)).sub
        (differentiableAt_matrix_mul (hdP_diff ν) (hdP_diff μ))).const_smul (-I : ℂ)
    exact hc.congr_of_eventuallyEq hOm_ev
  have hF_ev : ∀ᶠ y in nhds x,
      fieldStrength (potOfFrame V) μ ν y = (V y)ᴴ * ambientCurvature V μ ν y * V y := by
    filter_upwards [hV2ev, eventually_eventually_nhds.mpr hIso] with y hyV hyIso
    exact fieldStrength_eq_conj_ambientCurvature hyV hyIso μ ν
  have hF_diff : DifferentiableAt ℝ (fieldStrength (potOfFrame V) μ ν) x :=
    (differentiableAt_matrix_mul (differentiableAt_matrix_mul
      (differentiableAt_conjTranspose hVd) hOm_diff) hVd).congr_of_eventuallyEq hF_ev
  have hPcomm_ev : ∀ᶠ y in nhds x,
      proj V y * ambientCurvature V μ ν y = ambientCurvature V μ ν y * proj V y := by
    filter_upwards [hV2ev, eventually_eventually_nhds.mpr hIso] with y hyV hyIso
    have hyVd := hyV.differentiableAt (by simp)
    have hRcomm : rotatingBlade V y * ambientCurvature V μ ν y =
        ambientCurvature V μ ν y * rotatingBlade V y := by
      rw [ambientCurvature_eq_neg_I_comm_shapeOp hyV hyIso μ ν, matComm_def,
        Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      simp only [mul_sub, sub_mul, ← Matrix.mul_assoc]
      rw [rotatingBlade_mul_shapeOp hyVd hyIso μ, rotatingBlade_mul_shapeOp hyVd hyIso ν]
      simp only [Matrix.neg_mul, Matrix.mul_assoc]
      rw [rotatingBlade_mul_shapeOp hyVd hyIso ν, rotatingBlade_mul_shapeOp hyVd hyIso μ]
      simp only [Matrix.mul_neg, neg_neg]
    rw [proj_eq_of_rotatingBlade V y, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
      Matrix.one_mul, Matrix.mul_one, hRcomm]
  have hVFV_ev : ∀ᶠ y in nhds x,
      V y * fieldStrength (potOfFrame V) μ ν y * (V y)ᴴ =
        proj V y * ambientCurvature V μ ν y := by
    filter_upwards [hF_ev, hPcomm_ev, hIso] with y hyF hyP hyIso
    rw [hyF]
    calc V y * ((V y)ᴴ * ambientCurvature V μ ν y * V y) * (V y)ᴴ
        = proj V y * ambientCurvature V μ ν y * proj V y := by
            simp only [proj_def, Matrix.mul_assoc]
      _ = proj V y * proj V y * ambientCurvature V μ ν y := by
            rw [Matrix.mul_assoc, ← hyP, ← Matrix.mul_assoc]
      _ = proj V y * ambientCurvature V μ ν y := by rw [proj_idempotent hyIso]
  have hRHS :
      V x * adjCovDeriv (potOfFrame V) μ (fieldStrength (potOfFrame V) μ ν) x * (V x)ᴴ =
      proj V x * partialDeriv μ (fun y ↦ proj V y * ambientCurvature V μ ν y) x * proj V x := by
    rw [adjCovDeriv_eq_frame_lift hVd hF_diff hIso (I_smul_potOfFrame V μ x).symm,
      partialDeriv_congr_of_eventuallyEq hVFV_ev μ]
    simp only [proj_def, Matrix.mul_assoc]
  rw [hRHS, partialDeriv_matrix_mul (differentiableAt_proj hVd) hOm_diff μ]
  have hDP0 : partialDeriv μ (proj V) x = -(I : ℂ) • matComm (shapeOp V μ x) (proj V x) := by
    have h0 := ambientAdjCovDeriv_proj hVd hIso μ
    rw [ambientAdjCovDeriv_def, adjCovDeriv_def] at h0
    simpa only [neg_smul] using eq_neg_of_add_eq_zero_left h0
  have hPcommx := hPcomm_ev.self_of_nhds
  have hPid := proj_idempotent hIsox
  have hS_P : proj V x * shapeOp V μ x * proj V x = 0 := by
    have hRS := rotatingBlade_mul_shapeOp hVd hIso μ
    have hRsq : rotatingBlade V x * rotatingBlade V x = 1 := rotatingBlade_sq hIsox
    rw [proj_eq_of_rotatingBlade V x, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have h0 : (rotatingBlade V x + 1) * shapeOp V μ x * (rotatingBlade V x + 1) = 0 := by
      simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hRS, Matrix.neg_mul,
        Matrix.mul_assoc, hRsq]
      abel
    rw [h0, smul_zero]
  have h1 : proj V x * partialDeriv μ (proj V) x * ambientCurvature V μ ν x =
      (I : ℂ) • (proj V x * shapeOp V μ x * ambientCurvature V μ ν x) := by
    rw [hDP0, matComm_def, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul,
      ← Matrix.mul_assoc (proj V x) (shapeOp V μ x) (proj V x), hS_P, Matrix.zero_mul, zero_sub,
      ← Matrix.mul_assoc (proj V x) (proj V x) (shapeOp V μ x), hPid, neg_smul, smul_neg, neg_neg]
  have h2 : proj V x * ambientCurvature V μ ν x * partialDeriv μ (proj V) x =
      (I : ℂ) • (proj V x * ambientCurvature V μ ν x * shapeOp V μ x) := by
    have hA : proj V x * ambientCurvature V μ ν x * (shapeOp V μ x * proj V x) = 0 := by
      calc proj V x * ambientCurvature V μ ν x * (shapeOp V μ x * proj V x)
          = ambientCurvature V μ ν x * (proj V x * shapeOp V μ x * proj V x) := by
              rw [hPcommx]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hS_P, Matrix.mul_zero]
    have hB : proj V x * ambientCurvature V μ ν x * (proj V x * shapeOp V μ x) =
        proj V x * ambientCurvature V μ ν x * shapeOp V μ x := by
      rw [← Matrix.mul_assoc (proj V x * ambientCurvature V μ ν x) (proj V x),
        Matrix.mul_assoc (proj V x) (ambientCurvature V μ ν x) (proj V x),
        ← hPcommx, ← Matrix.mul_assoc (proj V x) (proj V x), hPid]
    rw [hDP0, matComm_def, Matrix.mul_smul, mul_sub, hA, hB, zero_sub, neg_smul, smul_neg, neg_neg]
  have hPdP_P : proj V x * partialDeriv μ (proj V) x * proj V x = 0 := by
    have h1' : partialDeriv μ (fun y ↦ proj V y * proj V y) x = partialDeriv μ (proj V) x :=
      partialDeriv_congr_of_eventuallyEq (hIso.mono fun y hy ↦ proj_idempotent hy) μ
    rw [partialDeriv_matrix_mul (differentiableAt_proj hVd) (differentiableAt_proj hVd) μ] at h1'
    have h2' := congrArg (fun M ↦ proj V x * M * proj V x) h1'
    simp only [mul_add, add_mul, Matrix.mul_assoc] at h2'
    rw [hPid, ← Matrix.mul_assoc (proj V x) (proj V x), hPid] at h2'
    simpa only [add_sub_cancel_right, Matrix.mul_assoc] using sub_eq_zero.mpr h2'
  have hPdP_Om_P :
      proj V x * (partialDeriv μ (proj V) x * ambientCurvature V μ ν x) * proj V x = 0 := by
    calc proj V x * (partialDeriv μ (proj V) x * ambientCurvature V μ ν x) * proj V x
        = proj V x * partialDeriv μ (proj V) x * (ambientCurvature V μ ν x * proj V x) := by
            simp only [Matrix.mul_assoc]
      _ = (proj V x * partialDeriv μ (proj V) x * proj V x) * ambientCurvature V μ ν x := by
            rw [← hPcommx]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hPdP_P, Matrix.zero_mul]
  have hdComm : partialDeriv μ (proj V) x * ambientCurvature V μ ν x +
      proj V x * partialDeriv μ (ambientCurvature V μ ν) x =
      partialDeriv μ (ambientCurvature V μ ν) x * proj V x +
      ambientCurvature V μ ν x * partialDeriv μ (proj V) x := by
    have h1' : partialDeriv μ (fun y ↦ proj V y * ambientCurvature V μ ν y) x =
        partialDeriv μ (fun y ↦ ambientCurvature V μ ν y * proj V y) x :=
      partialDeriv_congr_of_eventuallyEq hPcomm_ev μ
    rwa [partialDeriv_matrix_mul (differentiableAt_proj hVd) hOm_diff μ,
      partialDeriv_matrix_mul hOm_diff (differentiableAt_proj hVd) μ] at h1'
  have hP_hdComm := congrArg (fun M ↦ proj V x * M) hdComm
  simp only [mul_add, ← Matrix.mul_assoc, hPid, h1, h2] at hP_hdComm
  have hsub := congrArg
    (fun M ↦ M - (I : ℂ) • (proj V x * ambientCurvature V μ ν x * shapeOp V μ x)) hP_hdComm
  simp only [add_sub_cancel_right] at hsub
  rw [mul_add, add_mul, hPdP_Om_P, zero_add, ← Matrix.mul_assoc (proj V x) (proj V x), hPid,
    ambientAdjCovDeriv_def, adjCovDeriv_def, matComm_def, mul_add, Matrix.mul_smul, mul_sub,
    ← hsub, smul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  abel

/-- Eq. (24), formula version: `P 𝒟^μ Ω_{μν} = V (D^μ F_{μν}) V†`. -/
theorem shapeGaugeYMDiv_eq (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 3 V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (ν : Fin d) :
    shapeGaugeYMDiv η V ν x = V x * yangMillsDiv η (potOfFrame V) ν x * (V x)ᴴ := by
  simp only [shapeGaugeYMDiv_def, yangMillsDiv_def, Finset.mul_sum, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [proj_ambientAdjCovDeriv_curvature_eq hV hIso μ ν]

/-- Eq. (24), equivalence: the shape-gauge Yang-Mills equation
`P 𝒟^μ Ω_{μν} = 0` holds if and only if the Yang-Mills equation `D^μ F_{μν} = 0` holds. -/
theorem shapeGauge_yangMills_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 3 V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) (ν : Fin d) :
    shapeGaugeYMDiv η V ν x = 0 ↔ yangMillsDiv η (potOfFrame V) ν x = 0 := by
  rw [shapeGaugeYMDiv_eq η hV hIso ν]
  have hIsox : (V x)ᴴ * V x = 1 := hIso.self_of_nhds
  constructor
  · intro h0
    have hconj := congrArg (fun M ↦ (V x)ᴴ * M * V x) h0
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc] at hconj
    rwa [← Matrix.mul_assoc (V x)ᴴ (V x), hIsox, Matrix.one_mul, Matrix.mul_one] at hconj
  · intro h0; rw [h0, Matrix.mul_zero, Matrix.zero_mul]

/-- Eq. (24), full `IsYangMillsAt` equivalence across all indices `ν`. -/
theorem shapeGauge_isYangMillsAt_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 3 V x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) :
    (∀ ν : Fin d, shapeGaugeYMDiv η V ν x = 0) ↔ IsYangMillsAt η (potOfFrame V) x := by
  rw [isYangMillsAt_def]
  exact forall_congr' fun ν ↦ shapeGauge_yangMills_iff η hV hIso ν

end ShapeGaugeYM

/-! ### Nonlinear Grassmannian `σ`-model definitions and blade algebra (Eqs. 25–26) -/

section SigmaModelDefs

/-- Shape operator associated to a general Hermitian involutive blade `R`:
`S_μ[R] = -(i/2) R ∂_μ R`. -/
noncomputable def shapeOpOfBlade (R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin d) (x : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (-(I / 2) : ℂ) • (R x * partialDeriv μ R x)

/-- Grassmannian `σ`-model Lagrangian density for a blade `R` (Eq. 25):
`ℒ_σ[R] = -(1/4) ∑_μ η_μ Tr(∂_μ R ∂_μ R)`. -/
noncomputable def sigmaLagrangianOfBlade (η : Fin d → ℝ)
    (R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) : ℂ :=
  (-(1 / 4) : ℂ) * ∑ μ : Fin d, (η μ : ℂ) * (partialDeriv μ R x * partialDeriv μ R x).trace

/-- Grassmannian `σ`-model Lagrangian density for a frame `V` (Eq. 25):
`ℒ_σ[V] = ℒ_σ[2 V V† - I]`. -/
noncomputable def sigmaLagrangian (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (x : Fin d → ℝ) : ℂ :=
  sigmaLagrangianOfBlade η (rotatingBlade V) x

/-- Grassmannian `σ`-model Euler-Lagrange operator for a blade `R` (Eq. 26):
`∂_μ S^μ[R] = ∑_μ η_μ ∂_μ (S_μ[R])`. -/
noncomputable def sigmaEOMOfBlade (η : Fin d → ℝ)
    (R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ μ : Fin d, (η μ : ℂ) • partialDeriv μ (shapeOpOfBlade R μ) x

/-- Grassmannian `σ`-model Euler-Lagrange operator for a frame `V` (Eq. 26):
`∂_μ S^μ = ∑_μ η_μ ∂_μ S_μ`. -/
noncomputable def sigmaEOM (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (x : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  sigmaEOMOfBlade η (rotatingBlade V) x

/-- Grassmannian `σ`-model action functional `𝒮_σ[R] = ∫ ℒ_σ[R](x) d^d x` (Eq. 25). -/
noncomputable def sigmaActionOfBlade (η : Fin d → ℝ)
    (R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ x, sigmaLagrangianOfBlade η R x

/-- Relative Grassmannian `σ`-model action `∫ (ℒ_σ[R'](x) - ℒ_σ[R](x)) d^d x` (well-defined
under compactly supported deformations even when `ℒ_σ[R]` is not globally integrable). -/
noncomputable def sigmaActionDiffOfBlade (η : Fin d → ℝ)
    (R' R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  ∫ x, (sigmaLagrangianOfBlade η R' x - sigmaLagrangianOfBlade η R x)

/-- Grassmannian `σ`-model action functional `𝒮_σ[V] = 𝒮_σ[2 V V† - I]` (Eq. 25). -/
noncomputable def sigmaAction (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) : ℂ :=
  sigmaActionOfBlade η (rotatingBlade V)

/-- Relative Grassmannian `σ`-model action for a deformed frame `V'` relative to `V`. -/
noncomputable def sigmaActionDiff (η : Fin d → ℝ)
    (V' V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) : ℂ :=
  sigmaActionDiffOfBlade η (rotatingBlade V') (rotatingBlade V)

theorem shapeOpOfBlade_def (R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (μ : Fin d) (x : Fin d → ℝ) :
    shapeOpOfBlade R μ x = (-(I / 2) : ℂ) • (R x * partialDeriv μ R x) := by
  rfl

theorem shapeOpOfBlade_rotatingBlade (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ)
    (μ : Fin d) (x : Fin d → ℝ) :
    shapeOpOfBlade (rotatingBlade V) μ x = shapeOp V μ x := by
  rw [shapeOpOfBlade_def, shapeOp_def]

theorem sigmaLagrangianOfBlade_def (η : Fin d → ℝ)
    (R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) :
    sigmaLagrangianOfBlade η R x = (-(1 / 4) : ℂ) *
      ∑ μ : Fin d, (η μ : ℂ) * (partialDeriv μ R x * partialDeriv μ R x).trace := by
  rfl

theorem sigmaLagrangian_def (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (x : Fin d → ℝ) :
    sigmaLagrangian η V x = sigmaLagrangianOfBlade η (rotatingBlade V) x := by
  rfl

theorem sigmaEOMOfBlade_def (η : Fin d → ℝ)
    (R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) :
    sigmaEOMOfBlade η R x = ∑ μ : Fin d, (η μ : ℂ) • partialDeriv μ (shapeOpOfBlade R μ) x := by
  rfl

theorem sigmaEOM_def (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) (x : Fin d → ℝ) :
    sigmaEOM η V x = sigmaEOMOfBlade η (rotatingBlade V) x := by
  rfl

theorem sigmaActionOfBlade_def (η : Fin d → ℝ)
    (R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) :
    sigmaActionOfBlade η R = ∫ x, sigmaLagrangianOfBlade η R x := by
  rfl

theorem sigmaActionDiffOfBlade_def (η : Fin d → ℝ)
    (R' R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) :
    sigmaActionDiffOfBlade η R' R =
      ∫ x, (sigmaLagrangianOfBlade η R' x - sigmaLagrangianOfBlade η R x) := by
  rfl

theorem sigmaAction_def (η : Fin d → ℝ) (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) :
    sigmaAction η V = sigmaActionOfBlade η (rotatingBlade V) := by
  rfl

theorem sigmaActionDiff_def (η : Fin d → ℝ)
    (V' V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) :
    sigmaActionDiff η V' V = sigmaActionDiffOfBlade η (rotatingBlade V') (rotatingBlade V) := by
  rfl

theorem sigmaAction_eq_integral (η : Fin d → ℝ)
    (V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) :
    sigmaAction η V = ∫ x, sigmaLagrangian η V x := by
  rw [sigmaAction_def, sigmaActionOfBlade_def]; simp_rw [sigmaLagrangian_def]

theorem sigmaActionDiff_eq_integral (η : Fin d → ℝ)
    (V' V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ) :
    sigmaActionDiff η V' V = ∫ x, (sigmaLagrangian η V' x - sigmaLagrangian η V x) := by
  rw [sigmaActionDiff_def, sigmaActionDiffOfBlade_def]; simp_rw [sigmaLagrangian_def]

end SigmaModelDefs

section BladeAlgebra

/-- Differentiating `R^2 = I` gives `(∂_μ R) R + R (∂_μ R) = 0`. -/
theorem partialDeriv_blade_anticomm {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR_diff : DifferentiableAt ℝ R x)
    (hRsq : ∀ᶠ y in nhds x, R y * R y = 1) (μ : Fin d) :
    partialDeriv μ R x * R x + R x * partialDeriv μ R x = 0 := by
  have h1 : partialDeriv μ (fun y ↦ R y * R y) x = 0 := by
    rw [partialDeriv_congr_of_eventuallyEq hRsq μ, partialDeriv_const]
  rwa [partialDeriv_matrix_mul hR_diff hR_diff μ] at h1

/-- For a differentiable Hermitian involutive blade `R`, `shapeOpOfBlade R μ x` is Hermitian. -/
theorem shapeOpOfBlade_hermitian {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR_diff : DifferentiableAt ℝ R x)
    (hRherm : ∀ᶠ y in nhds x, (R y)ᴴ = R y)
    (hRsq : ∀ᶠ y in nhds x, R y * R y = 1) (μ : Fin d) :
    (shapeOpOfBlade R μ x)ᴴ = shapeOpOfBlade R μ x := by
  have hdRherm : (partialDeriv μ R x)ᴴ = partialDeriv μ R x := by
    rw [← partialDeriv_conjTranspose hR_diff μ, partialDeriv_congr_of_eventuallyEq hRherm μ]
  have hanti : partialDeriv μ R x * R x = -(R x * partialDeriv μ R x) :=
    eq_neg_of_add_eq_zero_left (partialDeriv_blade_anticomm hR_diff hRsq μ)
  rw [shapeOpOfBlade_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hdRherm,
    hRherm.self_of_nhds, hanti, star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat,
    neg_div, neg_neg, smul_neg, neg_smul]

/-- Regularity helper: for a `C^k` blade `R` with `m + 1 ≤ k`, `shapeOpOfBlade R μ` is `C^m`
at `x`. -/
theorem contDiffAt_shapeOpOfBlade {k m : ℕ∞ω}
    {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR : ContDiffAt ℝ k R x) (hkm : m + 1 ≤ k) (μ : Fin d) :
    ContDiffAt ℝ m (shapeOpOfBlade R μ) x := by
  have hRm : ContDiffAt ℝ m R x := hR.of_le (le_trans (le_add_of_nonneg_right zero_le_one) hkm)
  have hfn : shapeOpOfBlade R μ = fun y ↦ (-(I / 2) : ℂ) • (R y * partialDeriv μ R y) :=
    funext fun y ↦ shapeOpOfBlade_def R μ y
  rw [hfn]
  exact (contDiffAt_matrix_mul hRm (contDiffAt_partialDeriv hR hkm μ)).const_smul (-(I / 2) : ℂ)

/-- Regularity helper: for a `C^k` blade `R` with `m + 1 ≤ k`, `sigmaLagrangianOfBlade η R` is
`C^m` at `x`. -/
theorem contDiffAt_sigmaLagrangianOfBlade (η : Fin d → ℝ) {k m : ℕ∞ω}
    {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR : ContDiffAt ℝ k R x) (hkm : m + 1 ≤ k) :
    ContDiffAt ℝ m (sigmaLagrangianOfBlade η R) x := by
  have hfn : sigmaLagrangianOfBlade η R =
      fun y ↦ (-(1 / 4) : ℂ) * ∑ μ : Fin d,
        (η μ : ℂ) * (partialDeriv μ R y * partialDeriv μ R y).trace :=
    funext fun y ↦ sigmaLagrangianOfBlade_def η R y
  rw [hfn]
  refine ContDiffAt.const_smul (-(1 / 4) : ℂ) (ContDiffAt.sum fun μ _ ↦ ?_)
  have hdRm := contDiffAt_partialDeriv hR hkm μ
  exact (contDiffAt_trace (contDiffAt_matrix_mul hdRm hdRm)).const_smul (η μ : ℂ)

/-- Regularity helper: for a `C^k` blade `R` with `m + 2 ≤ k`, `sigmaEOMOfBlade η R` is `C^m`
at `x`. -/
theorem contDiffAt_sigmaEOMOfBlade (η : Fin d → ℝ) {k m : ℕ∞ω}
    {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR : ContDiffAt ℝ k R x) (hkm : m + 2 ≤ k) :
    ContDiffAt ℝ m (sigmaEOMOfBlade η R) x := by
  have hm1 : (m + 1) + 1 ≤ k := by
    calc (m + 1) + 1 = m + 2 := by ring
      _ ≤ k := hkm
  have hfn : sigmaEOMOfBlade η R =
      fun y ↦ ∑ μ : Fin d, (η μ : ℂ) • partialDeriv μ (shapeOpOfBlade R μ) y :=
    funext fun y ↦ sigmaEOMOfBlade_def η R y
  rw [hfn]
  refine ContDiffAt.sum fun μ _ ↦ ?_
  exact (contDiffAt_partialDeriv (contDiffAt_shapeOpOfBlade hR hm1 μ) (le_refl _) μ).const_smul _

/-- Continuity of `sigmaEOMOfBlade η R` for a globally `C^2` blade `R`. -/
theorem continuous_sigmaEOMOfBlade (η : Fin d → ℝ)
    {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hR : ContDiff ℝ 2 R) :
    Continuous (sigmaEOMOfBlade η R) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (contDiffAt_sigmaEOMOfBlade η (m := 0) (hR.contDiffAt (x := x)) (by norm_num)).continuousAt

/-- For a `C^2` Hermitian involutive blade `R`, `sigmaEOMOfBlade η R x` is Hermitian. -/
theorem sigmaEOMOfBlade_hermitian (η : Fin d → ℝ)
    {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR : ContDiffAt ℝ 2 R x)
    (hRherm : ∀ᶠ y in nhds x, (R y)ᴴ = R y)
    (hRsq : ∀ᶠ y in nhds x, R y * R y = 1) :
    (sigmaEOMOfBlade η R x)ᴴ = sigmaEOMOfBlade η R x := by
  have hRd_ev : ∀ᶠ y in nhds x, DifferentiableAt ℝ R y :=
    (hR.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hSherm : ∀ μ : Fin d, ∀ᶠ y in nhds x,
      (shapeOpOfBlade R μ y)ᴴ = shapeOpOfBlade R μ y := fun μ ↦ by
    filter_upwards [hRd_ev, eventually_eventually_nhds.mpr hRherm,
      eventually_eventually_nhds.mpr hRsq] with y hyR hyH hySq
    exact shapeOpOfBlade_hermitian hyR hyH hySq μ
  rw [sigmaEOMOfBlade_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hS_diff : DifferentiableAt ℝ (shapeOpOfBlade R μ) x :=
    (contDiffAt_shapeOpOfBlade hR (m := 1) (by norm_num) μ).differentiableAt (by simp)
  rw [Matrix.conjTranspose_smul, star_def, Complex.conj_ofReal,
    ← partialDeriv_conjTranspose hS_diff μ, partialDeriv_congr_of_eventuallyEq (hSherm μ) μ]

/-- For a `C^2` isometric frame `V`, `sigmaEOM η V x` is Hermitian. -/
theorem sigmaEOM_hermitian (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x) (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) :
    (sigmaEOM η V x)ᴴ = sigmaEOM η V x := by
  rw [sigmaEOM_def]
  exact sigmaEOMOfBlade_hermitian η (contDiffAt_rotatingBlade hV)
    (Filter.Eventually.of_forall (rotatingBlade_conjTranspose V))
    (hIso.mono fun y hy ↦ rotatingBlade_sq hy)

/-- Eq. (25), general blade version:
`ℒ_σ[R] = -(1/4) Tr(∂_μ R ∂^μ R) = -Tr(S_μ[R] S^μ[R])`. -/
theorem sigmaLagrangian_eq_neg_trace_shapeOp_sq_ofBlade (η : Fin d → ℝ)
    {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR : DifferentiableAt ℝ R x) (hRsq : ∀ᶠ y in nhds x, R y * R y = 1) :
    sigmaLagrangianOfBlade η R x =
      -(∑ μ : Fin d, (η μ : ℂ) * (shapeOpOfBlade R μ x * shapeOpOfBlade R μ x).trace) := by
  have hRxsq : R x * R x = 1 := hRsq.self_of_nhds
  have hsq : ∀ μ : Fin d, shapeOpOfBlade R μ x * shapeOpOfBlade R μ x =
      (1 / 4 : ℂ) • (partialDeriv μ R x * partialDeriv μ R x) := fun μ ↦ by
    have hanti : R x * partialDeriv μ R x = -(partialDeriv μ R x * R x) :=
      eq_neg_of_add_eq_zero_right (partialDeriv_blade_anticomm hR hRsq μ)
    simp only [shapeOpOfBlade_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hprod : R x * partialDeriv μ R x * (R x * partialDeriv μ R x) =
        -(partialDeriv μ R x * partialDeriv μ R x) := by
      calc R x * partialDeriv μ R x * (R x * partialDeriv μ R x)
          = -(partialDeriv μ R x * R x) * (R x * partialDeriv μ R x) := by rw [hanti]
        _ = -(partialDeriv μ R x * (R x * R x) * partialDeriv μ R x) := by
              simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(partialDeriv μ R x * partialDeriv μ R x) := by rw [hRxsq, Matrix.mul_one]
    have hc : -((-(I / 2) : ℂ) * -(I / 2)) = (1 / 4 : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hprod, smul_neg, ← neg_smul, hc]
  rw [sigmaLagrangianOfBlade_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hsq μ, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Eq. (25), frame version:
`ℒ_σ[V] = -(1/4) Tr(∂_μ R ∂^μ R) = -Tr(S_μ S^μ)`. -/
theorem sigmaLagrangian_eq_neg_trace_shapeOp_sq (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x) (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) :
    sigmaLagrangian η V x =
      -(∑ μ : Fin d, (η μ : ℂ) * (shapeOp V μ x * shapeOp V μ x).trace) := by
  rw [sigmaLagrangian_def,
    sigmaLagrangian_eq_neg_trace_shapeOp_sq_ofBlade η (differentiableAt_rotatingBlade hV)
      (hIso.mono fun y hy ↦ rotatingBlade_sq hy)]
  simp_rw [shapeOpOfBlade_rotatingBlade]

/-- For a differentiable Hermitian blade `R`, `ℒ_σ[R]` is real-valued (`Im ℒ_σ = 0`). -/
theorem sigmaLagrangianOfBlade_im_eq_zero (η : Fin d → ℝ)
    {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR : DifferentiableAt ℝ R x) (hRherm : ∀ᶠ y in nhds x, (R y)ᴴ = R y) :
    (sigmaLagrangianOfBlade η R x).im = 0 := by
  have hdRherm : ∀ μ : Fin d, (partialDeriv μ R x)ᴴ = partialDeriv μ R x := fun μ ↦ by
    rw [← partialDeriv_conjTranspose hR μ, partialDeriv_congr_of_eventuallyEq hRherm μ]
  have him : ∀ μ : Fin d,
      ((η μ : ℂ) * (partialDeriv μ R x * partialDeriv μ R x).trace).im = 0 := fun μ ↦ by
    simp [Complex.mul_im, hermitian_trace_mul_self_im_eq_zero (hdRherm μ)]
  have hsum_im : (∑ μ : Fin d,
      (η μ : ℂ) * (partialDeriv μ R x * partialDeriv μ R x).trace).im = 0 := by
    simp only [Complex.im_sum, him, Finset.sum_const_zero]
  rw [sigmaLagrangianOfBlade_def, Complex.mul_im, hsum_im]
  have hc_im : (-(1 / 4) : ℂ).im = 0 := by norm_num
  rw [hc_im]; ring

/-- For a differentiable frame `V`, `ℒ_σ[V]` is real-valued (`Im ℒ_σ = 0`). -/
theorem sigmaLagrangian_im_eq_zero (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x) :
    (sigmaLagrangian η V x).im = 0 := by
  rw [sigmaLagrangian_def]
  exact sigmaLagrangianOfBlade_im_eq_zero η (differentiableAt_rotatingBlade hV)
    (Filter.Eventually.of_forall (rotatingBlade_conjTranspose V))

/-- Infinitesimal unitary conjugation `R → e^{i δB} R e^{-i δB}` induces `δR = i [B, R]`,
which anticommutes with an involutive blade `R`: `R (i [B, R]) + (i [B, R]) R = 0`. -/
theorem blade_variation_anticomm {R : Matrix (Fin N) (Fin N) ℂ}
    (B : Matrix (Fin N) (Fin N) ℂ) (hRsq : R * R = 1) :
    R * ((I : ℂ) • matComm B R) + ((I : ℂ) • matComm B R) * R = 0 := by
  simp only [matComm_def, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, ← smul_add,
    Matrix.mul_assoc, hRsq, Matrix.mul_one]
  rw [← Matrix.mul_assoc R R, hRsq, Matrix.one_mul]
  have h0 : R * (B * R) - B + (B - R * (B * R)) = 0 := by abel
  rw [h0, smul_zero]

/-- Specialization of `blade_variation_anticomm` to `rotatingBlade V x` (`R^2 = I`). -/
theorem rotatingBlade_variation_anticomm
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (B : Matrix (Fin N) (Fin N) ℂ) (hIso : (V x)ᴴ * V x = 1) :
    rotatingBlade V x * ((I : ℂ) • matComm B (rotatingBlade V x)) +
      ((I : ℂ) • matComm B (rotatingBlade V x)) * rotatingBlade V x = 0 :=
  blade_variation_anticomm B (rotatingBlade_sq hIso)

end BladeAlgebra

/-! ### Unitary conjugation variation `bladeConj` and pointwise first variation -/

section BladeConjVariation

/-- Unitary conjugation deformation `R(ε)(x) = exp((i ε) B(x)) R(x) exp(-(i ε) B(x))`
preserving Hermiticity and `R^2 = I`. -/
noncomputable def bladeConj (R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (ε : ℝ) (x : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  open scoped Matrix.Norms.L2Operator in
  NormedSpace.exp (((I * ε : ℂ)) • B x) * R x * NormedSpace.exp (-(((I * ε : ℂ)) • B x))

/-- Definitional unfolding of `bladeConj`. -/
theorem bladeConj_def (R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ)
    (ε : ℝ) (x : Fin d → ℝ) :
    bladeConj R B ε x =
      (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (((I * ε : ℂ)) • B x)) * R x *
        (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (-(((I * ε : ℂ)) • B x))) := by
  rfl

/-- At `ε = 0`, `bladeConj R B 0 x = R x`. -/
@[simp]
theorem bladeConj_zero (R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) :
    bladeConj R B 0 x = R x := by
  open scoped Matrix.Norms.L2Operator in simp [bladeConj_def, NormedSpace.exp_zero]

/-- If `B x = 0`, then `bladeConj R B ε x = R x` for every `ε`. -/
theorem bladeConj_eq_of_eq_zero {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {x : Fin d → ℝ} (hB0 : B x = 0) (ε : ℝ) :
    bladeConj R B ε x = R x := by
  open scoped Matrix.Norms.L2Operator in simp [bladeConj_def, hB0, NormedSpace.exp_zero]

/-- If `R x` and `B x` are Hermitian, then `bladeConj R B ε x` is Hermitian. -/
theorem bladeConj_hermitian {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {x : Fin d → ℝ} (hR : (R x)ᴴ = R x) (hB : (B x)ᴴ = B x) (ε : ℝ) :
    (bladeConj R B ε x)ᴴ = bladeConj R B ε x := by
  open scoped Matrix.Norms.L2Operator in
  have hexp1 : (NormedSpace.exp (((I * ε : ℂ)) • B x))ᴴ =
      NormedSpace.exp (-(((I * ε : ℂ)) • B x)) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hB]; congr 1; simp [mul_comm]
  open scoped Matrix.Norms.L2Operator in
  have hexp2 : (NormedSpace.exp (-(((I * ε : ℂ)) • B x)))ᴴ =
      NormedSpace.exp (((I * ε : ℂ)) • B x) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, hB]
    congr 1; simp [mul_comm]
  rw [bladeConj_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hexp1, hexp2, hR,
    Matrix.mul_assoc]

/-- `bladeConj` preserves the involution constraint `R^2 = I`. -/
theorem bladeConj_sq {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {x : Fin d → ℝ} (hRsq : R x * R x = 1) (ε : ℝ) :
    bladeConj R B ε x * bladeConj R B ε x = 1 := by
  open scoped Matrix.Norms.L2Operator in
  let E1 : Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp (((I * ε : ℂ)) • B x)
  open scoped Matrix.Norms.L2Operator in
  let E2 : Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp (-(((I * ε : ℂ)) • B x))
  open scoped Matrix.Norms.L2Operator in
  have h1 : E2 * E1 = 1 := by
    let X : Matrix (Fin N) (Fin N) ℂ := ((I * ε : ℂ)) • B x
    change NormedSpace.exp (-X) * NormedSpace.exp X = 1
    rw [← Matrix.exp_add_of_commute (-X) X (Commute.neg_left (Commute.refl X)),
      neg_add_cancel, NormedSpace.exp_zero]
  open scoped Matrix.Norms.L2Operator in
  have h2 : E1 * E2 = 1 := by
    let X : Matrix (Fin N) (Fin N) ℂ := ((I * ε : ℂ)) • B x
    change NormedSpace.exp X * NormedSpace.exp (-X) = 1
    rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right (Commute.refl X)),
      add_neg_cancel, NormedSpace.exp_zero]
  rw [bladeConj_def]
  change (E1 * R x * E2) * (E1 * R x * E2) = 1
  calc (E1 * R x * E2) * (E1 * R x * E2)
      = E1 * R x * (E2 * E1) * R x * E2 := by simp only [Matrix.mul_assoc]
    _ = E1 * (R x * R x) * E2 := by rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hRsq, Matrix.mul_one, h2]

/-- Exponential frame variation `V(ε) = e^{i ε B} V` induces unitary blade conjugation
`R(ε) = e^{i ε B} R e^{-i ε B}` whenever `B` is Hermitian. -/
theorem rotatingBlade_frameVariation_eq
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hB : (B x)ᴴ = B x) (ε : ℝ) :
    rotatingBlade (frameVariation V B ε) x = bladeConj (rotatingBlade V) B ε x := by
  open scoped Matrix.Norms.L2Operator in
  let U : Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp (((I * ε : ℂ)) • B x)
  open scoped Matrix.Norms.L2Operator in
  let Uinv : Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp (-(((I * ε : ℂ)) • B x))
  open scoped Matrix.Norms.L2Operator in
  have hUH : Uᴴ = Uinv := by
    dsimp only [U, Uinv]
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hB]; congr 1; simp [mul_comm]
  open scoped Matrix.Norms.L2Operator in
  have hUinv : U * Uinv = 1 := by
    let X : Matrix (Fin N) (Fin N) ℂ := ((I * ε : ℂ)) • B x
    change NormedSpace.exp X * NormedSpace.exp (-X) = 1
    rw [← Matrix.exp_add_of_commute X (-X) (Commute.neg_right (Commute.refl X)),
      add_neg_cancel, NormedSpace.exp_zero]
  rw [rotatingBlade_def, proj_def, frameVariation_def, bladeConj_def, rotatingBlade_def, proj_def]
  change (2 : ℂ) • ((U * V x) * (U * V x)ᴴ) - 1 = U * ((2 : ℂ) • (V x * (V x)ᴴ) - 1) * Uinv
  rw [Matrix.conjTranspose_mul, hUH, mul_sub, sub_mul, Matrix.mul_one, hUinv,
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- Exact derivative `d/dε |_{ε = 0} bladeConj R B ε x = i [B x, R x]`. -/
theorem hasDerivAt_bladeConj (R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ bladeConj R B ε x) ((I : ℂ) • matComm (B x) (R x)) 0 := by
  have hE : HasDerivAt
      (fun ε : ℝ ↦ open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp (((I * ε : ℂ)) • B x)) ((I : ℂ) • B x) 0 :=
    hasDerivAt_matrix_iff.mpr (hasDerivAt_exp_I_smul_entries (B x))
  have hE_neg : HasDerivAt
      (fun ε : ℝ ↦ open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp (-(((I * ε : ℂ)) • B x))) (-((I : ℂ) • B x)) 0 := by
    have h0 := hasDerivAt_matrix_iff.mpr (hasDerivAt_exp_I_smul_entries (-B x))
    have hfn : (fun ε : ℝ ↦ open scoped Matrix.Norms.L2Operator in
          NormedSpace.exp (((I * ε : ℂ)) • (-B x))) =
        fun ε : ℝ ↦ open scoped Matrix.Norms.L2Operator in
          NormedSpace.exp (-(((I * ε : ℂ)) • B x)) := funext fun ε ↦ by simp only [smul_neg]
    rw [hfn, smul_neg] at h0; exact h0
  have hfull := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hE (hasDerivAt_const (0 : ℝ) (R x)))
    hE_neg
  have hexp0 : (open scoped Matrix.Norms.L2Operator in
      NormedSpace.exp (((I * (0 : ℝ) : ℂ)) • B x)) = 1 := by
    open scoped Matrix.Norms.L2Operator in simp [NormedSpace.exp_zero]
  have hexp0' : (open scoped Matrix.Norms.L2Operator in
      NormedSpace.exp (-(((I * (0 : ℝ) : ℂ)) • B x))) = 1 := by
    open scoped Matrix.Norms.L2Operator in simp [NormedSpace.exp_zero]
  have hderiv : (((I : ℂ) • B x * R x + 1 * 0) * 1 + (1 * R x) * -((I : ℂ) • B x)) =
      (I : ℂ) • matComm (B x) (R x) := by
    rw [matComm_def]
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
      Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_neg, sub_eq_add_neg]
  have hfn : (fun ε : ℝ ↦ bladeConj R B ε x) = fun ε : ℝ ↦
      (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (((I * ε : ℂ)) • B x)) * R x *
        (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (-(((I * ε : ℂ)) • B x))) :=
    funext fun ε ↦ bladeConj_def R B ε x
  rw [hfn]
  simpa only [hexp0, hexp0', hderiv] using hfull

/-- Joint `C^k` smoothness of `(ε, x) ↦ bladeConj R B ε x` in the elementwise norm. -/
theorem contDiffAt_uncurry_bladeConj {k : ℕ∞ω}
    {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hR : ContDiffAt ℝ k R x) (hB : ContDiffAt ℝ k B x) :
    ContDiffAt ℝ k (Function.uncurry (bladeConj R B)) (ε₀, x) := by
  have hRe : ∀ i j, ContDiffAt ℝ k (fun y ↦ R y i j) x := contDiffAt_matrix_iff.mp hR
  have hBe : ∀ i j, ContDiffAt ℝ k (fun y ↦ B y i j) x := contDiffAt_matrix_iff.mp hB
  have hE1 : ∀ i j, ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      (open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp (((I * p.1 : ℂ)) • B p.2)) i j) (ε₀, x) :=
    contDiffAt_exp_I_smul_entries hBe
  have hE2 : ∀ i j, ContDiffAt ℝ k (fun p : ℝ × (Fin d → ℝ) ↦
      (open scoped Matrix.Norms.L2Operator in
        NormedSpace.exp (-(((I * p.1 : ℂ)) • B p.2))) i j) (ε₀, x) := by
    have h0 := contDiffAt_exp_I_smul_entries (B := fun y ↦ -B y) (ε₀ := ε₀)
      fun i j ↦ (hBe i j).neg
    exact fun i j ↦ (h0 i j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp only [smul_neg])
  let ER : ℝ × (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ := fun p ↦
    (open scoped Matrix.Norms.L2Operator in NormedSpace.exp (((I * p.1 : ℂ)) • B p.2)) * R p.2
  have hER : ContDiffAt ℝ k ER (ε₀, x) := by
    refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
    simp only [ER, Matrix.mul_apply]
    exact ContDiffAt.sum fun r _ ↦ (hE1 i r).mul ((hRe r j).comp (ε₀, x) contDiff_snd.contDiffAt)
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  have hmul : (fun p : ℝ × (Fin d → ℝ) ↦ Function.uncurry (bladeConj R B) p i j) =
      fun p ↦ ∑ r : Fin N, ER p i r *
        (open scoped Matrix.Norms.L2Operator in
          NormedSpace.exp (-(((I * p.1 : ℂ)) • B p.2))) r j := by
    funext p
    dsimp only [Function.uncurry, ER]
    rw [bladeConj_def, Matrix.mul_apply]
  rw [hmul]
  exact ContDiffAt.sum fun r _ ↦
    ((contDiffAt_pi.mp ((contDiffAt_pi.mp hER) i)) r).mul (hE2 r j)

/-- Joint `C^m` smoothness of `(ε, x) ↦ partialDeriv μ (Φ ε) x` when `(ε, x) ↦ Φ ε x` is
`C^k` with `m + 1 ≤ k`. -/
private theorem contDiffAt_uncurry_partialDeriv {k m : ℕ∞ω}
    {Φ : ℝ → (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hΦ : ContDiffAt ℝ k (Function.uncurry Φ) (ε₀, x)) (hkm : m + 1 ≤ k) (μ : Fin d) :
    ContDiffAt ℝ m (fun p : ℝ × (Fin d → ℝ) ↦ partialDeriv μ (Φ p.1) p.2) (ε₀, x) := by
  have hΦ_entries : ∀ i j, ContDiffAt ℝ k
      (fun p : ℝ × (Fin d → ℝ) ↦ Φ p.1 p.2 i j) (ε₀, x) := fun i j ↦
    (contDiffAt_pi.mp ((contDiffAt_pi.mp hΦ) i)) j
  have h1k : (1 : ℕ∞ω) ≤ k := le_trans (le_add_of_nonneg_left bot_le) hkm
  have hΦ_diff_ev : ∀ᶠ p in nhds (ε₀, x),
      ∀ a b, DifferentiableAt ℝ (fun q : ℝ × (Fin d → ℝ) ↦ Φ q.1 q.2 a b) p := by
    rw [Filter.eventually_all]; intro a; rw [Filter.eventually_all]; intro b
    exact ((hΦ_entries a b).of_le h1k).eventually (by simp) |>.mono fun p hp ↦
      hp.differentiableAt (by simp)
  refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
  let uij : ℝ × (Fin d → ℝ) → ℂ := fun p ↦ Φ p.1 p.2 i j
  have hu_ev : (fun p : ℝ × (Fin d → ℝ) ↦ partialDeriv μ (Φ p.1) p.2 i j) =ᶠ[nhds (ε₀, x)]
      fun p ↦ fderiv ℝ uij p (0, Pi.single μ 1) := by
    filter_upwards [hΦ_diff_ev] with p hp
    have hMatDiff : DifferentiableAt ℝ (Φ p.1) p.2 := by
      rw [differentiableAt_matrix_iff]; intro a b
      exact DifferentiableAt.comp (g := fun q : ℝ × (Fin d → ℝ) ↦ Φ q.1 q.2 a b)
        p.2 (hp a b) ((differentiableAt_const p.1).prodMk (differentiableAt_id :
          DifferentiableAt ℝ id p.2))
    let inrCLM : (Fin d → ℝ) →L[ℝ] ℝ × (Fin d → ℝ) := ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)
    have hy : HasFDerivAt (fun y : Fin d → ℝ ↦ uij (p.1, y))
        ((fderiv ℝ uij p).comp inrCLM) p.2 :=
      HasFDerivAt.comp (g := uij) p.2 (hp i j).hasFDerivAt
        ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
    rw [partialDeriv_matrix_apply hMatDiff μ i j, partialDeriv_def]
    change fderiv ℝ (fun y ↦ uij (p.1, y)) p.2 (Pi.single μ 1) = _
    rw [hy.fderiv]; rfl
  let applyCLM : (ℝ × (Fin d → ℝ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), Pi.single μ (1 : ℝ))
  have happ : ContDiffAt ℝ m (fun p : ℝ × (Fin d → ℝ) ↦
      fderiv ℝ uij p (0, Pi.single μ 1)) (ε₀, x) := by
    change ContDiffAt ℝ m (fun p ↦ applyCLM (fderiv ℝ uij p)) (ε₀, x)
    exact applyCLM.contDiff.contDiffAt.comp (ε₀, x) ((hΦ_entries i j).fderiv_right hkm)
  exact happ.congr_of_eventuallyEq hu_ev

/-- Joint `C^m` smoothness of `(ε, x) ↦ sigmaLagrangianOfBlade η (bladeConj R B ε) x` when `R`
and `B` are `C^k` with `m + 1 ≤ k`. -/
theorem contDiffAt_uncurry_sigmaLagrangian_bladeConj (η : Fin d → ℝ) {k m : ℕ∞ω}
    {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {ε₀ : ℝ} {x : Fin d → ℝ}
    (hR : ContDiffAt ℝ k R x) (hB : ContDiffAt ℝ k B x) (hkm : m + 1 ≤ k) :
    ContDiffAt ℝ m
      (fun p : ℝ × (Fin d → ℝ) ↦ sigmaLagrangianOfBlade η (bladeConj R B p.1) p.2) (ε₀, x) := by
  have hΦ : ContDiffAt ℝ k (Function.uncurry (bladeConj R B)) (ε₀, x) :=
    contDiffAt_uncurry_bladeConj hR hB
  have hfn : (fun p : ℝ × (Fin d → ℝ) ↦
        sigmaLagrangianOfBlade η (bladeConj R B p.1) p.2) =
      fun p ↦ (-(1 / 4) : ℂ) * ∑ μ : Fin d, (η μ : ℂ) *
        (partialDeriv μ (bladeConj R B p.1) p.2 *
          partialDeriv μ (bladeConj R B p.1) p.2).trace :=
    funext fun p ↦ sigmaLagrangianOfBlade_def η (bladeConj R B p.1) p.2
  rw [hfn]
  refine ContDiffAt.const_smul (-(1 / 4) : ℂ) (ContDiffAt.sum fun μ _ ↦ ?_)
  have hpd := contDiffAt_uncurry_partialDeriv hΦ hkm μ
  have hsq : ContDiffAt ℝ m (fun p : ℝ × (Fin d → ℝ) ↦
      partialDeriv μ (bladeConj R B p.1) p.2 *
        partialDeriv μ (bladeConj R B p.1) p.2) (ε₀, x) := by
    refine contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply]
    exact ContDiffAt.sum fun r _ ↦ ((contDiffAt_pi.mp ((contDiffAt_pi.mp hpd) i)) r).mul
      ((contDiffAt_pi.mp ((contDiffAt_pi.mp hpd) r)) j)
  have htr : ContDiffAt ℝ m (fun p : ℝ × (Fin d → ℝ) ↦
      (partialDeriv μ (bladeConj R B p.1) p.2 *
        partialDeriv μ (bladeConj R B p.1) p.2).trace) (ε₀, x) := by
    simp only [Matrix.trace, Matrix.diag]
    exact ContDiffAt.sum fun i _ ↦ (contDiffAt_pi.mp ((contDiffAt_pi.mp hsq) i)) i
  exact htr.const_smul (η μ : ℂ)

/-- Exact pointwise first variation of `sigmaLagrangianOfBlade` under `bladeConj`:
`d/dε |_{ε = 0} ℒ_σ[bladeConj R B ε](x) = -(1/2) ∑_μ η_μ Tr(∂_μ R ∂_μ (i [B, R]))`. -/
theorem hasDerivAt_sigmaLagrangian_ofBlade (η : Fin d → ℝ)
    {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR : ContDiffAt ℝ 2 R x) (hB : ContDiffAt ℝ 2 B x) :
    HasDerivAt (fun ε : ℝ ↦ sigmaLagrangianOfBlade η (bladeConj R B ε) x)
      (-(1 / 2 : ℂ) * ∑ μ : Fin d, (η μ : ℂ) *
        (partialDeriv μ R x *
          partialDeriv μ (fun y ↦ (I : ℂ) • matComm (B y) (R y)) x).trace) 0 := by
  have hΦ_entries : ∀ i j, ContDiffAt ℝ 2
      (fun q : ℝ × (Fin d → ℝ) ↦ bladeConj R B q.1 q.2 i j) (0, x) := fun i j ↦
    (contDiffAt_pi.mp ((contDiffAt_pi.mp (contDiffAt_uncurry_bladeConj (ε₀ := 0) hR hB)) i)) j
  have hRd : DifferentiableAt ℝ R x := hR.differentiableAt (by simp)
  have hBd : DifferentiableAt ℝ B x := hB.differentiableAt (by simp)
  have hδ_diff : DifferentiableAt ℝ (fun y ↦ (I : ℂ) • matComm (B y) (R y)) x := by
    simp_rw [matComm_def]
    exact ((differentiableAt_matrix_mul hBd hRd).sub
      (differentiableAt_matrix_mul hRd hBd)).const_smul (I : ℂ)
  have hpd_deriv : ∀ μ : Fin d,
      HasDerivAt (fun ε : ℝ ↦ partialDeriv μ (bladeConj R B ε) x)
        (partialDeriv μ (fun y ↦ (I : ℂ) • matComm (B y) (R y)) x) 0 := fun μ ↦
    hasDerivAt_partialDeriv_matrix hΦ_entries
      (Filter.Eventually.of_forall fun y ↦ hasDerivAt_bladeConj R B y) hδ_diff μ
  have hterm : ∀ μ : Fin d,
      HasDerivAt (fun ε : ℝ ↦ (partialDeriv μ (bladeConj R B ε) x *
          partialDeriv μ (bladeConj R B ε) x).trace)
        ((2 : ℂ) * (partialDeriv μ R x *
          partialDeriv μ (fun y ↦ (I : ℂ) • matComm (B y) (R y)) x).trace) 0 := fun μ ↦ by
    have hsq := hasDerivAt_trace (hasDerivAt_matrix_mul (hpd_deriv μ) (hpd_deriv μ))
    have h0 : bladeConj R B 0 = R := funext fun y ↦ bladeConj_zero R B y
    rw [h0, Matrix.trace_add, Matrix.trace_mul_comm _ (partialDeriv μ R x)] at hsq
    refine hsq.congr_deriv ?_; ring
  have hfn : (fun ε : ℝ ↦ sigmaLagrangianOfBlade η (bladeConj R B ε) x) =
      fun ε ↦ (-(1 / 4) : ℂ) * ∑ μ : Fin d, (η μ : ℂ) *
        (partialDeriv μ (bladeConj R B ε) x * partialDeriv μ (bladeConj R B ε) x).trace :=
    funext fun ε ↦ sigmaLagrangianOfBlade_def η (bladeConj R B ε) x
  have hsum := (HasDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦
    (hterm μ).const_mul (η μ : ℂ)).const_mul (-(1 / 4) : ℂ)
  rw [hfn]
  refine hsum.congr_deriv ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; ring

/-- Exact pointwise first variation of `sigmaLagrangian` under `bladeConj` on `rotatingBlade V`. -/
theorem hasDerivAt_sigmaLagrangian (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x) (hB : ContDiffAt ℝ 2 B x) :
    HasDerivAt (fun ε : ℝ ↦ sigmaLagrangianOfBlade η (bladeConj (rotatingBlade V) B ε) x)
      (-(1 / 2 : ℂ) * ∑ μ : Fin d, (η μ : ℂ) *
        (partialDeriv μ (rotatingBlade V) x *
          partialDeriv μ (fun y ↦ (I : ℂ) • matComm (B y) (rotatingBlade V y)) x).trace) 0 :=
  hasDerivAt_sigmaLagrangian_ofBlade η (contDiffAt_rotatingBlade hV) hB

/-- Exact pointwise first variation of `sigmaLagrangian` under exponential frame deformation
`V(ε) = exp(i ε B) V` when `B` is Hermitian near `x`. -/
theorem hasDerivAt_sigmaLagrangian_frameVariation (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x) (hB : ContDiffAt ℝ 2 B x)
    (hBherm : ∀ᶠ y in nhds x, (B y)ᴴ = B y) :
    HasDerivAt (fun ε : ℝ ↦ sigmaLagrangian η (frameVariation V B ε) x)
      (-(1 / 2 : ℂ) * ∑ μ : Fin d, (η μ : ℂ) *
        (partialDeriv μ (rotatingBlade V) x *
          partialDeriv μ (fun y ↦ (I : ℂ) • matComm (B y) (rotatingBlade V y)) x).trace) 0 := by
  have hfn : (fun ε : ℝ ↦ sigmaLagrangian η (frameVariation V B ε) x) =
      fun ε : ℝ ↦ sigmaLagrangianOfBlade η (bladeConj (rotatingBlade V) B ε) x := funext fun ε ↦ by
    rw [sigmaLagrangian_def, sigmaLagrangianOfBlade_def, sigmaLagrangianOfBlade_def]
    have hev : rotatingBlade (frameVariation V B ε) =ᶠ[nhds x]
        bladeConj (rotatingBlade V) B ε :=
      hBherm.mono fun y hy ↦ rotatingBlade_frameVariation_eq hy ε
    congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [partialDeriv_congr_of_eventuallyEq hev μ]
  rw [hfn]
  exact hasDerivAt_sigmaLagrangian η hV hB

end BladeConjVariation

/-! ### Pointwise Euler-Lagrange identity and action-integral theorems (Eq. 26) -/

section SigmaEulerLagrange

/-- Eq. (26), general blade version: first-variation divergence
identity for `ℒ_σ[R] = -(1/4) Tr(∂_μ R ∂^μ R)` under `δR = i [B, R]`:
`-(1/2) ∑_μ η_μ Tr(∂_μ R ∂_μ(i [B, R])) = -(1/2) ∑_μ η_μ ∂_μ Tr(∂_μ R · i [B, R])
  - 2 Tr((∂_μ S^μ[R]) B)`. -/
theorem sigma_euler_lagrange_identity_ofBlade (η : Fin d → ℝ)
    {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hR : ContDiffAt ℝ 2 R x) (hB : DifferentiableAt ℝ B x)
    (hRsq : ∀ᶠ y in nhds x, R y * R y = 1) :
    (-(1 / 2) : ℂ) * ∑ μ : Fin d, (η μ : ℂ) *
        (partialDeriv μ R x *
          partialDeriv μ (fun y ↦ (I : ℂ) • matComm (B y) (R y)) x).trace =
      (-(1 / 2) : ℂ) * ∑ μ : Fin d, (η μ : ℂ) *
        partialDeriv μ (fun y ↦
          (partialDeriv μ R y * ((I : ℂ) • matComm (B y) (R y))).trace) x -
      (2 : ℂ) * (sigmaEOMOfBlade η R x * B x).trace := by
  have hRd : DifferentiableAt ℝ R x := hR.differentiableAt (by simp)
  have hdR : ∀ μ : Fin d, DifferentiableAt ℝ (partialDeriv μ R) x := fun μ ↦
    differentiableAt_partialDeriv hR μ
  have hδR : DifferentiableAt ℝ (fun y ↦ (I : ℂ) • matComm (B y) (R y)) x := by
    simp_rw [matComm_def]
    exact ((differentiableAt_matrix_mul hB hRd).sub
      (differentiableAt_matrix_mul hRd hB)).const_smul (I : ℂ)
  have hterm : ∀ μ : Fin d,
      (-(1 / 2) : ℂ) * (partialDeriv μ (partialDeriv μ R) x *
        ((I : ℂ) • matComm (B x) (R x))).trace =
      (2 : ℂ) * (partialDeriv μ (shapeOpOfBlade R μ) x * B x).trace := fun μ ↦ by
    have hdS : partialDeriv μ (shapeOpOfBlade R μ) x = (-(I / 2) : ℂ) •
        (partialDeriv μ R x * partialDeriv μ R x +
          R x * partialDeriv μ (partialDeriv μ R) x) := by
      have hfn : shapeOpOfBlade R μ =
          fun y ↦ (-(I / 2) : ℂ) • (R y * partialDeriv μ R y) :=
        funext fun y ↦ shapeOpOfBlade_def R μ y
      rw [hfn, partialDeriv_const_smul (-(I / 2) : ℂ) (differentiableAt_matrix_mul hRd (hdR μ)) μ,
        partialDeriv_matrix_mul hRd (hdR μ) μ]
    have h2R : partialDeriv μ (partialDeriv μ R) x * R x +
        R x * partialDeriv μ (partialDeriv μ R) x =
        (-2 : ℂ) • (partialDeriv μ R x * partialDeriv μ R x) := by
      have hev : ∀ᶠ y in nhds x, partialDeriv μ R y * R y + R y * partialDeriv μ R y = 0 := by
        have hRev : ∀ᶠ y in nhds x, DifferentiableAt ℝ R y :=
          (hR.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
        filter_upwards [hRev, eventually_eventually_nhds.mpr hRsq] with y hyR hySq
        exact partialDeriv_blade_anticomm hyR hySq μ
      have h0 : partialDeriv μ (fun y ↦
          partialDeriv μ R y * R y + R y * partialDeriv μ R y) x = 0 := by
        rw [partialDeriv_congr_of_eventuallyEq hev μ, partialDeriv_const]
      rw [partialDeriv_add (differentiableAt_matrix_mul (hdR μ) hRd)
            (differentiableAt_matrix_mul hRd (hdR μ)) μ,
        partialDeriv_matrix_mul (hdR μ) hRd μ,
        partialDeriv_matrix_mul hRd (hdR μ) μ] at h0
      ext i j
      have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) h0
      simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      linear_combination hij
    have hdS_comm : partialDeriv μ (shapeOpOfBlade R μ) x =
        (-(I / 4) : ℂ) • matComm (R x) (partialDeriv μ (partialDeriv μ R) x) := by
      rw [hdS, matComm_def]
      ext i j
      have hij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) h2R
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hij ⊢
      linear_combination (-(I / 4) : ℂ) * hij
    rw [hdS_comm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, matComm_def, matComm_def, mul_sub, sub_mul,
      Matrix.trace_sub, Matrix.trace_sub]
    have hcyc1 : (partialDeriv μ (partialDeriv μ R) x * (B x * R x)).trace =
        (R x * partialDeriv μ (partialDeriv μ R) x * B x).trace := by
      rw [← Matrix.mul_assoc,
        Matrix.trace_mul_comm (partialDeriv μ (partialDeriv μ R) x * B x) (R x), Matrix.mul_assoc]
    have hcyc2 : (partialDeriv μ (partialDeriv μ R) x * (R x * B x)).trace =
        (partialDeriv μ (partialDeriv μ R) x * R x * B x).trace := by rw [Matrix.mul_assoc]
    rw [hcyc1, hcyc2]; ring
  simp only [sigmaEOMOfBlade_def, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [partialDeriv_trace (differentiableAt_matrix_mul (hdR μ) hδR) μ,
    partialDeriv_matrix_mul (hdR μ) hδR μ, Matrix.trace_add]
  have h1 := hterm μ
  linear_combination -(η μ : ℂ) * h1

/-- Eq. (26), frame version: first-variation divergence identity
for `ℒ_σ[V]` under `δR = i [B, R]`. -/
theorem sigma_euler_lagrange_identity (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x) (hB : DifferentiableAt ℝ B x)
    (hIso : ∀ᶠ y in nhds x, (V y)ᴴ * V y = 1) :
    (-(1 / 2) : ℂ) * ∑ μ : Fin d, (η μ : ℂ) *
        (partialDeriv μ (rotatingBlade V) x *
          partialDeriv μ (fun y ↦ (I : ℂ) • matComm (B y) (rotatingBlade V y)) x).trace =
      (-(1 / 2) : ℂ) * ∑ μ : Fin d, (η μ : ℂ) *
        partialDeriv μ (fun y ↦
          (partialDeriv μ (rotatingBlade V) y *
            ((I : ℂ) • matComm (B y) (rotatingBlade V y))).trace) x -
      (2 : ℂ) * (sigmaEOM η V x * B x).trace := by
  rw [sigmaEOM_def]
  exact sigma_euler_lagrange_identity_ofBlade η (contDiffAt_rotatingBlade hV) hB
    (hIso.mono fun y hy ↦ rotatingBlade_sq hy)

private theorem sigmaLagrangian_bladeConj_sub_eq_zero_of_notMem (η : Fin d → ℝ)
    {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} (ε : ℝ) {x : Fin d → ℝ}
    (hx : x ∉ tsupport B) :
    sigmaLagrangianOfBlade η (bladeConj R B ε) x - sigmaLagrangianOfBlade η R x = 0 := by
  have hopen : (tsupport B)ᶜ ∈ nhds x := (isClosed_tsupport B).isOpen_compl.mem_nhds hx
  have hev : bladeConj R B ε =ᶠ[nhds x] R := Filter.eventually_of_mem hopen fun y hy ↦
    bladeConj_eq_of_eq_zero (image_eq_zero_of_notMem_tsupport hy) ε
  refine sub_eq_zero.mpr ?_
  rw [sigmaLagrangianOfBlade_def, sigmaLagrangianOfBlade_def]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [partialDeriv_congr_of_eventuallyEq hev μ]

private theorem integrable_sigmaLagrangian_bladeConj_sub (η : Fin d → ℝ)
    {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hR : ContDiff ℝ 2 R) (hB : ContDiff ℝ 2 B) (hB_supp : HasCompactSupport B) (ε : ℝ) :
    Integrable (fun x ↦
      sigmaLagrangianOfBlade η (bladeConj R B ε) x - sigmaLagrangianOfBlade η R x) := by
  have hcont1 : Continuous (fun x ↦ sigmaLagrangianOfBlade η (bladeConj R B ε) x) :=
    continuous_iff_continuousAt.mpr fun x ↦
      ((contDiffAt_uncurry_sigmaLagrangian_bladeConj η (m := 0) (ε₀ := ε)
        (hR.contDiffAt (x := x)) (hB.contDiffAt (x := x)) (by norm_num)).continuousAt).comp
        (continuousAt_const.prodMk continuousAt_id)
  have hcont2 : Continuous (sigmaLagrangianOfBlade η R) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (contDiffAt_sigmaLagrangianOfBlade η (m := 0) (hR.contDiffAt (x := x))
        (by norm_num)).continuousAt
  have hsupp : HasCompactSupport (fun x ↦
      sigmaLagrangianOfBlade η (bladeConj R B ε) x - sigmaLagrangianOfBlade η R x) :=
    HasCompactSupport.of_support_subset_isCompact hB_supp fun x hx ↦ by
      by_contra hnot
      exact hx (sigmaLagrangian_bladeConj_sub_eq_zero_of_notMem η ε hnot)
  exact (hcont1.sub hcont2).integrable_of_hasCompactSupport hsupp

private theorem rotatingBlade_frameVariation_fun_eq
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hB : ∀ x, (B x)ᴴ = B x) (ε : ℝ) :
    rotatingBlade (frameVariation V B ε) = bladeConj (rotatingBlade V) B ε :=
  funext fun x ↦ rotatingBlade_frameVariation_eq (hB x) ε

private theorem continuous_fderiv_slice {f : ℝ → (Fin d → ℝ) → ℂ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (ε₀ : ℝ) :
    Continuous (fun x ↦ fderiv ℝ (fun ε : ℝ ↦ f ε x) ε₀) := by
  let inlCLM : ℝ →L[ℝ] ℝ × (Fin d → ℝ) := ContinuousLinearMap.inl ℝ ℝ (Fin d → ℝ)
  have hfd : Continuous (fun x : Fin d → ℝ ↦ fderiv ℝ (Function.uncurry f) (ε₀, x)) :=
    (hf.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)
  refine (Continuous.clm_comp hfd (continuous_const (y := inlCLM))).congr fun x ↦ ?_
  have hdiff : DifferentiableAt ℝ (Function.uncurry f) (ε₀, x) :=
    (hf.differentiable one_ne_zero).differentiableAt
  have hc : HasFDerivAt (fun ε : ℝ ↦ f ε x)
      ((fderiv ℝ (Function.uncurry f) (ε₀, x)).comp inlCLM) ε₀ :=
    HasFDerivAt.comp (g := Function.uncurry f) ε₀ hdiff.hasFDerivAt
      ((hasFDerivAt_id (𝕜 := ℝ) ε₀).prodMk (hasFDerivAt_const x ε₀))
  exact hc.fderiv.symm

/-- Exact first variation of the relative Grassmannian `σ`-model action under unitary blade
conjugation `R(ε) = exp(i ε B) R exp(-i ε B)` (Eq. 26):
`d/dε |_{ε = 0} ∫ (ℒ_σ[R(ε)] - ℒ_σ[R]) = -2 ∫ Tr((∂_μ S^μ[R]) B)`. -/
theorem hasDerivAt_sigmaActionDiff_ofBlade (η : Fin d → ℝ)
    {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hR : ContDiff ℝ 2 R) (hRsq : ∀ x, R x * R x = 1)
    (hB : ContDiff ℝ 2 B) (hB_supp : HasCompactSupport B) :
    HasDerivAt (fun ε : ℝ ↦ sigmaActionDiffOfBlade η (bladeConj R B ε) R)
      (-(2 : ℂ) * ∫ x, (sigmaEOMOfBlade η R x * B x).trace) 0 := by
  let f : ℝ → (Fin d → ℝ) → ℂ := fun ε x ↦
    sigmaLagrangianOfBlade η (bladeConj R B ε) x - sigmaLagrangianOfBlade η R x
  let φ : Fin d → (Fin d → ℝ) → ℂ := fun μ y ↦
    (partialDeriv μ R y * ((I : ℂ) • matComm (B y) (R y))).trace
  let g : (Fin d → ℝ) → ℂ := fun x ↦
    (-(1 / 2) : ℂ) * ∑ μ : Fin d, (η μ : ℂ) * partialDeriv μ (φ μ) x -
    (2 : ℂ) * (sigmaEOMOfBlade η R x * B x).trace
  have hF_smooth : ContDiff ℝ 1 (Function.uncurry f) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨ε₀, x⟩
    have h1 := contDiffAt_uncurry_sigmaLagrangian_bladeConj η (m := 1) (ε₀ := ε₀)
      (hR.contDiffAt (x := x)) (hB.contDiffAt (x := x)) (by norm_num)
    have h2 : ContDiffAt ℝ 1 (sigmaLagrangianOfBlade η R ∘ Prod.snd) (ε₀, x) :=
      (contDiffAt_sigmaLagrangianOfBlade η (m := 1) (hR.contDiffAt (x := x))
        (by norm_num)).comp (ε₀, x) contDiff_snd.contDiffAt
    change ContDiffAt ℝ 1
      ((fun p : ℝ × (Fin d → ℝ) ↦ sigmaLagrangianOfBlade η (bladeConj R B p.1) p.2) -
        (sigmaLagrangianOfBlade η R ∘ Prod.snd)) (ε₀, x)
    exact h1.sub h2
  have hparam_deriv := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := f) (x₀ := (0 : ℝ))
    (u := Set.univ) Filter.univ_mem hB_supp hB_supp.measure_lt_top.ne Set.Subset.rfl
    hF_smooth.contDiffOn).hasDerivAt
  have hint_fn : (fun ε : ℝ ↦ ∫ x in tsupport B, f ε x) =
      fun ε : ℝ ↦ sigmaActionDiffOfBlade η (bladeConj R B ε) R := funext fun ε ↦ by
    rw [sigmaActionDiffOfBlade_def]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      sigmaLagrangian_bladeConj_sub_eq_zero_of_notMem η ε hx
  rw [hint_fn] at hparam_deriv
  have hpt_deriv : ∀ x : Fin d → ℝ, HasDerivAt (fun ε : ℝ ↦ f ε x) (g x) 0 := fun x ↦ by
    have h1 := hasDerivAt_sigmaLagrangian_ofBlade η (hR.contDiffAt (x := x))
      (hB.contDiffAt (x := x))
    have hEL := sigma_euler_lagrange_identity_ofBlade η (hR.contDiffAt (x := x))
      ((hB.contDiffAt (x := x)).differentiableAt (by simp)) (Filter.Eventually.of_forall hRsq)
    refine (h1.sub_const (sigmaLagrangianOfBlade η R x)).congr_deriv ?_
    dsimp only [g, φ]; rw [← hEL]
  have hfderiv_int : IntegrableOn (fun x ↦ fderiv ℝ (fun ε : ℝ ↦ f ε x) 0) (tsupport B) :=
    (continuous_fderiv_slice hF_smooth 0).continuousOn.integrableOn_compact hB_supp
  have hrhs_eq : (∫ x in tsupport B, fderiv ℝ (fun ε ↦ f ε x) 0) 1 = ∫ x, g x := by
    have hclm := ContinuousLinearMap.integral_apply hfderiv_int (1 : ℝ)
    have heq_in : ∀ x : Fin d → ℝ, fderiv ℝ (fun ε ↦ f ε x) 0 1 = g x := fun x ↦ by
      rw [(hpt_deriv x).hasFDerivAt.fderiv]; simp
    have hg0 : ∀ x ∉ tsupport B, g x = 0 := fun x hx ↦ by
      rw [← heq_in x]
      have hf0 : (fun ε : ℝ ↦ f ε x) = fun _ ↦ (0 : ℂ) :=
        funext fun ε ↦ sigmaLagrangian_bladeConj_sub_eq_zero_of_notMem η ε hx
      simp [hf0]
    rw [hclm]; simp_rw [heq_in]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero hg0
  rw [hrhs_eq] at hparam_deriv
  have hφ1 : ∀ μ : Fin d, ContDiff ℝ 1 (φ μ) := fun μ ↦ by
    have hR1 : ContDiff ℝ 1 R := hR.of_le (by norm_num)
    have hB1 : ContDiff ℝ 1 B := hB.of_le (by norm_num)
    rw [contDiff_iff_contDiffAt]; intro y
    have hdR1 := contDiffAt_partialDeriv (m := 1) (hR.contDiffAt (x := y)) (by norm_num) μ
    have hδ1 : ContDiffAt ℝ 1 (fun z ↦ (I : ℂ) • matComm (B z) (R z)) y := by
      simp_rw [matComm_def]
      exact ((contDiffAt_matrix_mul (hB1.contDiffAt (x := y)) (hR1.contDiffAt (x := y))).sub
        (contDiffAt_matrix_mul (hR1.contDiffAt (x := y))
          (hB1.contDiffAt (x := y)))).const_smul (I : ℂ)
    exact contDiffAt_trace (contDiffAt_matrix_mul hdR1 hδ1)
  have hφ_supp : ∀ μ : Fin d, HasCompactSupport (φ μ) := fun μ ↦
    hB_supp.mono fun y hy ↦ by
      simp only [Function.mem_support] at hy ⊢; intro h0; exact hy (by simp [φ, h0])
  have hflux_zero : ∀ μ : Fin d, ∫ x, partialDeriv μ (φ μ) x = 0 := fun μ ↦
    integral_partialDeriv_eq_zero_of_hasCompactSupport (hφ1 μ) (hφ_supp μ) μ
  have hint_flux : ∀ μ : Fin d, Integrable (partialDeriv μ (φ μ)) := fun μ ↦ by
    have hcont : Continuous (partialDeriv μ (φ μ)) := continuous_iff_continuousAt.mpr fun y ↦
      (contDiffAt_partialDeriv ((hφ1 μ).contDiffAt (x := y)) (m := 0) (by norm_num) μ).continuousAt
    have hsupp : HasCompactSupport (partialDeriv μ (φ μ)) :=
      HasCompactSupport.of_support_subset_isCompact hB_supp fun y hy ↦ by
        by_contra hnot
        have hopen : (tsupport B)ᶜ ∈ nhds y := (isClosed_tsupport B).isOpen_compl.mem_nhds hnot
        have hev0 : φ μ =ᶠ[nhds y] fun _ ↦ (0 : ℂ) := Filter.eventually_of_mem hopen fun z hz ↦ by
          simp [φ, image_eq_zero_of_notMem_tsupport hz]
        have hpd0 : partialDeriv μ (φ μ) y = 0 := by
          rw [partialDeriv_congr_of_eventuallyEq hev0 μ, partialDeriv_const]
        exact hy hpd0
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hint_sum : Integrable (fun x ↦ (-(1 / 2) : ℂ) *
      ∑ μ : Fin d, (η μ : ℂ) * partialDeriv μ (φ μ) x) :=
    (integrable_finsetSum Finset.univ fun μ _ ↦ (hint_flux μ).const_mul (η μ : ℂ)).const_mul _
  have hint_eom : Integrable (fun x ↦ (2 : ℂ) * (sigmaEOMOfBlade η R x * B x).trace) :=
    ((continuous_matrix_trace (continuous_matrix_mul
      (continuous_sigmaEOMOfBlade η hR) hB.continuous)).integrable_of_hasCompactSupport
      (hasCompactSupport_trace_mul_right hB_supp)).const_mul _
  have hint_g : ∫ x, g x = -(2 : ℂ) * ∫ x, (sigmaEOMOfBlade η R x * B x).trace := by
    have hsum0 : ∫ x, (-(1 / 2) : ℂ) * ∑ μ : Fin d, (η μ : ℂ) * partialDeriv μ (φ μ) x = 0 := by
      rw [integral_const_mul,
        integral_finsetSum Finset.univ fun μ _ ↦ (hint_flux μ).const_mul (η μ : ℂ)]
      simp only [integral_const_mul, hflux_zero, mul_zero, Finset.sum_const_zero]
    rw [integral_sub hint_sum hint_eom, hsum0, zero_sub, integral_const_mul]
    ring
  rwa [hint_g] at hparam_deriv

/-- Exact first variation of the total Grassmannian `σ`-model action `𝒮_σ[R] = ∫ ℒ_σ[R]`
under unitary blade conjugation `R(ε) = exp(i ε B) R exp(-i ε B)` whenever `ℒ_σ[R]` is
integrable (Eq. 26). -/
theorem hasDerivAt_sigmaAction_ofBlade (η : Fin d → ℝ)
    {R B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hR : ContDiff ℝ 2 R) (hRsq : ∀ x, R x * R x = 1)
    (hInt : Integrable (sigmaLagrangianOfBlade η R))
    (hB : ContDiff ℝ 2 B) (hB_supp : HasCompactSupport B) :
    HasDerivAt (fun ε : ℝ ↦ sigmaActionOfBlade η (bladeConj R B ε))
      (-(2 : ℂ) * ∫ x, (sigmaEOMOfBlade η R x * B x).trace) 0 := by
  have heq : (fun ε : ℝ ↦ sigmaActionOfBlade η (bladeConj R B ε)) =
      fun ε : ℝ ↦ sigmaActionDiffOfBlade η (bladeConj R B ε) R + sigmaActionOfBlade η R :=
    funext fun ε ↦ by
      have hsub := integrable_sigmaLagrangian_bladeConj_sub η hR hB hB_supp ε
      have hInt' : Integrable (sigmaLagrangianOfBlade η (bladeConj R B ε)) :=
        (hsub.add hInt).congr (Filter.Eventually.of_forall fun x ↦ by
          simp only [Pi.add_apply, sub_add_cancel])
      rw [sigmaActionDiffOfBlade_def, integral_sub hInt' hInt, sigmaActionOfBlade_def,
        sigmaActionOfBlade_def, sub_add_cancel]
  rw [heq]
  simpa only [add_zero] using
    (hasDerivAt_sigmaActionDiff_ofBlade η hR hRsq hB hB_supp).add_const (sigmaActionOfBlade η R)

/-- Stationary-action theorem (Eq. 26), relative action & general Hermitian involutive blade:
the relative `σ`-model action is stationary at `R` under all smooth compactly supported
unitary conjugation variations `R(ε) = e^{i ε B} R e^{-i ε B}` (`B† = B`) if and only if the
Euler-Lagrange equation `∂_μ S^μ[R] = 0` holds everywhere. -/
theorem sigmaActionDiff_stationary_iff_ofBlade (η : Fin d → ℝ)
    {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hR : ContDiff ℝ 2 R)
    (hRherm : ∀ x, (R x)ᴴ = R x) (hRsq : ∀ x, R x * R x = 1) :
    (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
      HasDerivAt (fun ε : ℝ ↦ sigmaActionDiffOfBlade η (bladeConj R B ε) R) 0 0) ↔
    (∀ x, sigmaEOMOfBlade η R x = 0) := by
  constructor
  · intro hStat
    refine eq_zero_of_integral_trace_mul_eq_zero (continuous_sigmaEOMOfBlade η hR)
      (fun x ↦ sigmaEOMOfBlade_hermitian η (hR.contDiffAt (x := x))
        (Filter.Eventually.of_forall hRherm) (Filter.Eventually.of_forall hRsq))
      fun B hB_smooth hB_supp hB_herm ↦ ?_
    have heq := (hasDerivAt_sigmaActionDiff_ofBlade η hR hRsq (hB_smooth.of_le (by norm_num))
      hB_supp).unique (hStat B hB_smooth hB_supp hB_herm)
    exact (mul_eq_zero.mp heq).resolve_left (by norm_num)
  · intro hEOM B hB_smooth hB_supp _
    have hd := hasDerivAt_sigmaActionDiff_ofBlade η hR hRsq (hB_smooth.of_le (by norm_num)) hB_supp
    have h0 : (-(2 : ℂ) * ∫ x, (sigmaEOMOfBlade η R x * B x).trace) = 0 := by simp [hEOM]
    rwa [h0] at hd

/-- Stationary-action theorem (Eq. 26), total action & general Hermitian involutive blade:
when `ℒ_σ[R]` is integrable, `𝒮_σ[R]` is stationary under all smooth compactly supported
unitary conjugation variations `R(ε) = e^{i ε B} R e^{-i ε B}` (`B† = B`) if and only if
`∂_μ S^μ[R] = 0` everywhere. -/
theorem sigma_action_stationary_iff_ofBlade (η : Fin d → ℝ)
    {R : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hR : ContDiff ℝ 2 R)
    (hRherm : ∀ x, (R x)ᴴ = R x) (hRsq : ∀ x, R x * R x = 1)
    (hInt : Integrable (sigmaLagrangianOfBlade η R)) :
    (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
      HasDerivAt (fun ε : ℝ ↦ sigmaActionOfBlade η (bladeConj R B ε)) 0 0) ↔
    (∀ x, sigmaEOMOfBlade η R x = 0) := by
  constructor
  · intro hStat
    refine (sigmaActionDiff_stationary_iff_ofBlade η hR hRherm hRsq).mp
      fun B hB_smooth hB_supp hB_herm ↦ ?_
    have heq : (fun ε : ℝ ↦ sigmaActionDiffOfBlade η (bladeConj R B ε) R) =
        fun ε : ℝ ↦ sigmaActionOfBlade η (bladeConj R B ε) - sigmaActionOfBlade η R :=
      funext fun ε ↦ by
        have hsub := integrable_sigmaLagrangian_bladeConj_sub η hR (hB_smooth.of_le (by norm_num))
          hB_supp ε
        have hInt' : Integrable (sigmaLagrangianOfBlade η (bladeConj R B ε)) :=
          (hsub.add hInt).congr (Filter.Eventually.of_forall fun x ↦ by
            simp only [Pi.add_apply, sub_add_cancel])
        rw [sigmaActionDiffOfBlade_def, integral_sub hInt' hInt, sigmaActionOfBlade_def,
          sigmaActionOfBlade_def]
    rw [heq]
    simpa only [sub_zero] using
      (hStat B hB_smooth hB_supp hB_herm).sub_const (sigmaActionOfBlade η R)
  · intro hEOM B hB_smooth hB_supp _
    have hd := hasDerivAt_sigmaAction_ofBlade η hR hRsq hInt (hB_smooth.of_le (by norm_num)) hB_supp
    have h0 : (-(2 : ℂ) * ∫ x, (sigmaEOMOfBlade η R x * B x).trace) = 0 := by simp [hEOM]
    rwa [h0] at hd

/-- Exact first variation of the relative Grassmannian `σ`-model action under exponential frame
variation `V(ε) = exp(i ε B) V` (Eq. 26). -/
theorem hasDerivAt_sigmaActionDiff_frameVariation (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hV : ContDiff ℝ 2 V) (hIso : ∀ x, (V x)ᴴ * V x = 1)
    (hB : ContDiff ℝ 2 B) (hB_supp : HasCompactSupport B) (hB_herm : ∀ x, (B x)ᴴ = B x) :
    HasDerivAt (fun ε : ℝ ↦ sigmaActionDiff η (frameVariation V B ε) V)
      (-(2 : ℂ) * ∫ x, (sigmaEOM η V x * B x).trace) 0 := by
  have hR : ContDiff ℝ 2 (rotatingBlade V) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_rotatingBlade (hV.contDiffAt (x := x))
  have heq : (fun ε : ℝ ↦ sigmaActionDiff η (frameVariation V B ε) V) =
      fun ε : ℝ ↦ sigmaActionDiffOfBlade η (bladeConj (rotatingBlade V) B ε) (rotatingBlade V) :=
    funext fun ε ↦ by rw [sigmaActionDiff_def, rotatingBlade_frameVariation_fun_eq hB_herm ε]
  rw [heq]; simp_rw [sigmaEOM_def]
  exact hasDerivAt_sigmaActionDiff_ofBlade η hR (fun x ↦ rotatingBlade_sq (hIso x)) hB hB_supp

/-- Exact first variation of the total Grassmannian `σ`-model action under exponential frame
variation `V(ε) = exp(i ε B) V` when `ℒ_σ[V]` is integrable (Eq. 26). -/
theorem hasDerivAt_sigmaAction_frameVariation (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    (hV : ContDiff ℝ 2 V) (hIso : ∀ x, (V x)ᴴ * V x = 1)
    (hInt : Integrable (sigmaLagrangian η V))
    (hB : ContDiff ℝ 2 B) (hB_supp : HasCompactSupport B) (hB_herm : ∀ x, (B x)ᴴ = B x) :
    HasDerivAt (fun ε : ℝ ↦ sigmaAction η (frameVariation V B ε))
      (-(2 : ℂ) * ∫ x, (sigmaEOM η V x * B x).trace) 0 := by
  have hR : ContDiff ℝ 2 (rotatingBlade V) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_rotatingBlade (hV.contDiffAt (x := x))
  have heq : (fun ε : ℝ ↦ sigmaAction η (frameVariation V B ε)) =
      fun ε : ℝ ↦ sigmaActionOfBlade η (bladeConj (rotatingBlade V) B ε) :=
    funext fun ε ↦ by rw [sigmaAction_def, rotatingBlade_frameVariation_fun_eq hB_herm ε]
  have hfn : sigmaLagrangian η V = sigmaLagrangianOfBlade η (rotatingBlade V) :=
    funext fun x ↦ sigmaLagrangian_def η V x
  rw [heq]; simp_rw [sigmaEOM_def]
  exact hasDerivAt_sigmaAction_ofBlade η hR (fun x ↦ rotatingBlade_sq (hIso x))
    (hfn ▸ hInt) hB hB_supp

/-- Stationary-action theorem (Eq. 26), relative action & frame variation:
the relative `σ`-model action is stationary at `V` under all smooth compactly supported
exponential frame variations `V(ε) = e^{i ε B} V` (`B† = B`) if and only if
`∂_μ S^μ = 0` everywhere. -/
theorem sigmaActionDiff_frameVariation_stationary_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    (hV : ContDiff ℝ 2 V) (hIso : ∀ x, (V x)ᴴ * V x = 1) :
    (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
      HasDerivAt (fun ε : ℝ ↦ sigmaActionDiff η (frameVariation V B ε) V) 0 0) ↔
    (∀ x, sigmaEOM η V x = 0) := by
  have hR : ContDiff ℝ 2 (rotatingBlade V) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_rotatingBlade (hV.contDiffAt (x := x))
  have hiff : (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
        ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
        HasDerivAt (fun ε : ℝ ↦ sigmaActionDiff η (frameVariation V B ε) V) 0 0) ↔
      (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
        ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
        HasDerivAt (fun ε : ℝ ↦
          sigmaActionDiffOfBlade η (bladeConj (rotatingBlade V) B ε) (rotatingBlade V)) 0 0) :=
    forall₄_congr fun B _ _ hB ↦ by
      have heq : (fun ε : ℝ ↦ sigmaActionDiff η (frameVariation V B ε) V) =
          fun ε : ℝ ↦ sigmaActionDiffOfBlade η (bladeConj (rotatingBlade V) B ε)
            (rotatingBlade V) :=
        funext fun ε ↦ by rw [sigmaActionDiff_def, rotatingBlade_frameVariation_fun_eq hB ε]
      rw [heq]
  rw [hiff]; simp_rw [sigmaEOM_def]
  exact sigmaActionDiff_stationary_iff_ofBlade η hR (rotatingBlade_conjTranspose V)
    fun x ↦ rotatingBlade_sq (hIso x)

/-- Stationary-action theorem (Eq. 26), total action & frame variation:
when `ℒ_σ[V]` is integrable, `𝒮_σ[V]` is stationary under all smooth compactly supported
exponential frame variations `V(ε) = e^{i ε B} V` (`B† = B`) if and only if
`∂_μ S^μ = 0` everywhere. -/
theorem sigmaAction_frameVariation_stationary_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    (hV : ContDiff ℝ 2 V) (hIso : ∀ x, (V x)ᴴ * V x = 1)
    (hInt : Integrable (sigmaLagrangian η V)) :
    (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
      ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
      HasDerivAt (fun ε : ℝ ↦ sigmaAction η (frameVariation V B ε)) 0 0) ↔
    (∀ x, sigmaEOM η V x = 0) := by
  have hR : ContDiff ℝ 2 (rotatingBlade V) :=
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_rotatingBlade (hV.contDiffAt (x := x))
  have hiff : (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
        ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
        HasDerivAt (fun ε : ℝ ↦ sigmaAction η (frameVariation V B ε)) 0 0) ↔
      (∀ B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ,
        ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
        HasDerivAt (fun ε : ℝ ↦
          sigmaActionOfBlade η (bladeConj (rotatingBlade V) B ε)) 0 0) :=
    forall₄_congr fun B _ _ hB ↦ by
      have heq : (fun ε : ℝ ↦ sigmaAction η (frameVariation V B ε)) =
          fun ε : ℝ ↦ sigmaActionOfBlade η (bladeConj (rotatingBlade V) B ε) :=
        funext fun ε ↦ by rw [sigmaAction_def, rotatingBlade_frameVariation_fun_eq hB ε]
      rw [heq]
  have hfn : sigmaLagrangian η V = sigmaLagrangianOfBlade η (rotatingBlade V) :=
    funext fun x ↦ sigmaLagrangian_def η V x
  rw [hiff]; simp_rw [sigmaEOM_def]
  exact sigma_action_stationary_iff_ofBlade η hR (rotatingBlade_conjTranspose V)
    (fun x ↦ rotatingBlade_sq (hIso x)) (hfn ▸ hInt)

end SigmaEulerLagrange

end Papers.arxiv_2210_08222.SigmaModel
