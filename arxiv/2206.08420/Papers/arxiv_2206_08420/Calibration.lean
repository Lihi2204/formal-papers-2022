module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuo Matsubara, Jeremias Knoblauch,
   François-Xavier Briol, Chris. J. Oates, "Generalised Bayesian Inference for Discrete
   Intractable Likelihood", arXiv:2206.08420 (v2), https://arxiv.org/abs/2206.08420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Score-Matching Calibration of Generalised Bayesian Posteriors

Formalizes the generalised Bayesian posterior (`eq: beta in gen bayes`), score-matching
calibration objective (`eq: beta star main text` and the `1 / B`-normalized form in Appendix B.3),
normalizing-constant independence of the posterior score and Hessian trace, quadratic expansion in
`β`, and Theorem 2 (`thm:beta_choice`, `eq:beta_optimal`) for `arXiv:2206.08420v2` under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2206_08420

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Topology

/-! ### Generalised Bayesian posterior (`eq: beta in gen bayes`) -/

section GeneralisedPosterior

variable {Θ : Type*} [MeasurableSpace Θ]

/-- The generalised Bayesian posterior measure $\pi_{n,\beta}^D$ (`eq: beta in gen bayes`). -/
noncomputable def generalisedPosterior (ψ₀ : Measure Θ) (D_n : Θ → ℝ) (β : ℝ) : Measure Θ :=
  gibbsPosterior ψ₀ (fun θ ↦ β * D_n θ)

/-- Unfolding equation for `generalisedPosterior`. -/
theorem generalisedPosterior_def (ψ₀ : Measure Θ) (D_n : Θ → ℝ) :
    generalisedPosterior ψ₀ D_n = fun β ↦ gibbsPosterior ψ₀ (fun θ ↦ β * D_n θ) := by rfl

/-- Density of `generalisedPosterior` with respect to `ψ₀`. -/
noncomputable def generalisedPosteriorDensity (ψ₀ : Measure Θ) (D_n : Θ → ℝ) (β : ℝ)
    (θ : Θ) : ℝ := gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ

/-- Unfolding equation for `generalisedPosteriorDensity`. -/
theorem generalisedPosteriorDensity_def (ψ₀ : Measure Θ) (D_n : Θ → ℝ) (β : ℝ) :
    generalisedPosteriorDensity ψ₀ D_n β = gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) := by rfl

/-- Pointwise evaluation of `generalisedPosteriorDensity`. -/
@[simp, grind =]
theorem generalisedPosteriorDensity_apply (ψ₀ : Measure Θ) (D_n : Θ → ℝ) (β : ℝ) (θ : Θ) :
    generalisedPosteriorDensity ψ₀ D_n β θ =
      (gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))⁻¹ * Real.exp (-(β * D_n θ)) :=
  gibbsDensity_apply ψ₀ (fun ϑ ↦ β * D_n ϑ) θ

/-- Evaluation of `generalisedPosterior` on a measurable set `s`. -/
theorem generalisedPosterior_apply (ψ₀ : Measure Θ) (D_n : Θ → ℝ) (β : ℝ) {s : Set Θ}
    (hs : MeasurableSet s) : generalisedPosterior ψ₀ D_n β s =
      ∫⁻ θ in s, ENNReal.ofReal (generalisedPosteriorDensity ψ₀ D_n β θ) ∂ψ₀ :=
  gibbsPosterior_apply ψ₀ (fun ϑ ↦ β * D_n ϑ) hs

/-- Under integrability and `ψ₀ ≠ 0`, `generalisedPosterior` is a probability measure. -/
theorem isProbabilityMeasure_generalisedPosterior {ψ₀ : Measure Θ} [NeZero ψ₀]
    {D_n : Θ → ℝ} {β : ℝ} (hL : Integrable (fun θ ↦ Real.exp (-(β * D_n θ))) ψ₀) :
    IsProbabilityMeasure (generalisedPosterior ψ₀ D_n β) :=
  isProbabilityMeasure_gibbsPosterior hL

end GeneralisedPosterior

/-! ### Gradient vector and Hessian trace on `EuclideanSpace ℝ ι` -/

section GradCore

variable {ι : Type*} [DecidableEq ι]

/-- Euclidean coordinate gradient $\nabla_\theta f(\theta)$ in `EuclideanSpace ℝ ι`. -/
noncomputable def gradVec (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ fderiv ℝ f θ (EuclideanSpace.single i 1)

/-- Unfolding equation for `gradVec`. -/
theorem gradVec_def (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    gradVec f θ = WithLp.toLp 2 fun i ↦ fderiv ℝ f θ (EuclideanSpace.single i 1) := by rfl

/-- Coordinatewise evaluation of `gradVec`. -/
@[simp, grind =]
theorem gradVec_apply (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) (i : ι) :
    gradVec f θ i = fderiv ℝ f θ (EuclideanSpace.single i 1) := by rfl

/-- `gradVec` depends only on the local germ of `f` at `θ`. -/
theorem gradVec_congr_nhds {f g : EuclideanSpace ℝ ι → ℝ} {θ : EuclideanSpace ℝ ι}
    (h : f =ᶠ[𝓝 θ] g) : gradVec f θ = gradVec g θ := by
  ext i; simp only [gradVec_apply]; rw [h.fderiv_eq]

/-- Adding a constant leaves `gradVec` unchanged. -/
theorem gradVec_add_const [Finite ι] (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ)
    (θ : EuclideanSpace ℝ ι) : gradVec (fun x ↦ f x + c) θ = gradVec f θ := by
  let _ := Fintype.ofFinite ι; ext i; rw [gradVec_apply, gradVec_apply, fderiv_add_const]

/-- Linearity of `gradVec` under subtraction and scalar multiplication. -/
theorem gradVec_sub_const_mul [Finite ι] {f g : EuclideanSpace ℝ ι → ℝ} {θ : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) (β : ℝ) :
    gradVec (fun x ↦ f x - β * g x) θ = gradVec f θ - β • gradVec g θ := by
  let _ := Fintype.ofFinite ι
  ext i; simp only [gradVec_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [fderiv_fun_sub hf (hg.const_mul β), fderiv_const_mul hg β]; simp [smul_eq_mul]

end GradCore

section HessianCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Squared Euclidean norm of `gradVec`. -/
theorem gradVec_norm_sq (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    ‖gradVec f θ‖ ^ 2 = ∑ i : ι, (fderiv ℝ f θ (EuclideanSpace.single i 1)) ^ 2 := by
  rw [gradVec_def, EuclideanSpace.real_norm_sq_eq]

/-- Inner product of two `gradVec` vectors. -/
theorem inner_gradVec (f g : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    ⟪gradVec f θ, gradVec g θ⟫_ℝ = ∑ i : ι,
      fderiv ℝ f θ (EuclideanSpace.single i 1) * fderiv ℝ g θ (EuclideanSpace.single i 1) := by
  rw [gradVec_def, gradVec_def, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  change RCLike.re (fderiv ℝ g θ (EuclideanSpace.single i 1) *
    star (fderiv ℝ f θ (EuclideanSpace.single i 1))) = _; simp [mul_comm]

/-- Trace of the Hessian $\mathrm{Tr}(\nabla_\theta^2 f(\theta))$ in `EuclideanSpace ℝ ι`. -/
noncomputable def laplacianTrace (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i : ι,
    fderiv ℝ (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) θ (EuclideanSpace.single i 1)

/-- Unfolding equation for `laplacianTrace`. -/
theorem laplacianTrace_def (f : EuclideanSpace ℝ ι → ℝ) (θ : EuclideanSpace ℝ ι) :
    laplacianTrace f θ = ∑ i : ι, fderiv ℝ
      (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) θ (EuclideanSpace.single i 1) := by rfl

/-- `laplacianTrace` depends only on the local germ of `f` at `θ`. -/
theorem laplacianTrace_congr_nhds {f g : EuclideanSpace ℝ ι → ℝ} {θ : EuclideanSpace ℝ ι}
    (h : f =ᶠ[𝓝 θ] g) : laplacianTrace f θ = laplacianTrace g θ := by
  rw [laplacianTrace_def, laplacianTrace_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfd : (fun z ↦ fderiv ℝ f z (EuclideanSpace.single i 1)) =ᶠ[𝓝 θ]
      fun z ↦ fderiv ℝ g z (EuclideanSpace.single i 1) :=
    (h.fderiv (𝕜 := ℝ)).mono fun z hz ↦ by dsimp; rw [hz]
  rw [hfd.fderiv_eq]

/-- Adding a constant leaves `laplacianTrace` unchanged. -/
theorem laplacianTrace_add_const (f : EuclideanSpace ℝ ι → ℝ) (c : ℝ) (θ : EuclideanSpace ℝ ι) :
    laplacianTrace (fun x ↦ f x + c) θ = laplacianTrace f θ := by
  rw [laplacianTrace_def, laplacianTrace_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [fderiv_add_const]

/-- Linearity of `laplacianTrace` under subtraction and scalar multiplication for $C^2$ maps. -/
theorem laplacianTrace_sub_const_mul {f g : EuclideanSpace ℝ ι → ℝ} {θ : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f θ) (hg : ContDiffAt ℝ 2 g θ) (β : ℝ) :
    laplacianTrace (fun x ↦ f x - β * g x) θ = laplacianTrace f θ - β * laplacianTrace g θ := by
  have hf_nhds := (hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
  have hg_nhds := (hg.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by simp)
  have hle : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have hf2 := (hf.fderiv_right hle).differentiableAt (by simp)
  have hg2 := (hg.fderiv_right hle).differentiableAt (by simp)
  rw [laplacianTrace_def, laplacianTrace_def, laplacianTrace_def, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have hfg_nhds : (fun z ↦ fderiv ℝ (fun x ↦ f x - β * g x) z e) =ᶠ[𝓝 θ]
      fun z ↦ fderiv ℝ f z e - β * fderiv ℝ g z e := by
    filter_upwards [hf_nhds, hg_nhds] with z hfz hgz
    rw [fderiv_fun_sub hfz (hgz.const_mul β), fderiv_const_mul hgz β]; simp [smul_eq_mul]
  rw [hfg_nhds.fderiv_eq,
    fderiv_fun_sub (hf2.clm_apply (differentiableAt_const e))
      ((hg2.clm_apply (differentiableAt_const e)).const_mul β),
    fderiv_const_mul (hg2.clm_apply (differentiableAt_const e)) β]
  simp [smul_eq_mul]

end HessianCore

/-! ### Score-matching calibration objective and normalizing-constant independence -/

section CalibrationObjectives

/-- Locally near `θ₀` where `π` is positive and continuous and `0 < gibbsPartition`, the posterior
log-density agrees with `Real.log (π θ) - β * D_n θ` up to `Real.log Z⁻¹`. -/
theorem log_gibbsDensity_mul_eventuallyEq {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ]
    {ψ₀ : Measure Θ} {π D_n : Θ → ℝ} {β : ℝ} {θ₀ : Θ}
    (hZ : 0 < gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))
    (hπ_pos : 0 < π θ₀) (hπ_cont : ContinuousAt π θ₀) :
    (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ)) =ᶠ[𝓝 θ₀]
      fun θ ↦ (Real.log (π θ) - β * D_n θ) +
        Real.log (gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))⁻¹ := by
  filter_upwards [hπ_cont.eventually (isOpen_Ioi.mem_nhds hπ_pos)] with θ hπθ
  rw [gibbsDensity_apply]
  have hZ_ne : (gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))⁻¹ ≠ 0 := (inv_pos.mpr hZ).ne'
  rw [Real.log_mul (mul_ne_zero hZ_ne (Real.exp_ne_zero _)) hπθ.ne',
    Real.log_mul hZ_ne (Real.exp_ne_zero _), Real.log_exp]; ring

/-- The posterior score $\nabla_\theta \log \pi_{n,\beta}^D(\theta_0)$ is independent of $Z$. -/
theorem gradVec_log_gibbsDensity_mul {ι : Type*} [Finite ι] [DecidableEq ι]
    {ψ₀ : Measure (EuclideanSpace ℝ ι)} {π D_n : EuclideanSpace ℝ ι → ℝ} {β : ℝ}
    {θ₀ : EuclideanSpace ℝ ι} (hZ : 0 < gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))
    (hπ_pos : 0 < π θ₀) (hπ_cont : ContinuousAt π θ₀) :
    gradVec (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ)) θ₀ =
      gradVec (fun θ ↦ Real.log (π θ) - β * D_n θ) θ₀ := by
  rw [gradVec_congr_nhds (log_gibbsDensity_mul_eventuallyEq hZ hπ_pos hπ_cont), gradVec_add_const]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Score-matching calibration objective (`eq: beta star main text`, with $1/n$ scaling). -/
noncomputable def calibrationScoreObj (n B : ℕ) (π D_n : EuclideanSpace ℝ ι → ℝ)
    (θ_boot : Fin B → EuclideanSpace ℝ ι) (β : ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ b : Fin B,
  (‖gradVec (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)‖ ^ 2 +
    2 * laplacianTrace (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b))

/-- Unfolding equation for `calibrationScoreObj`. -/
theorem calibrationScoreObj_def (n B : ℕ) (π D_n : EuclideanSpace ℝ ι → ℝ)
    (θ_boot : Fin B → EuclideanSpace ℝ ι) (β : ℝ) :
    calibrationScoreObj n B π D_n θ_boot β = (n : ℝ)⁻¹ * ∑ b : Fin B,
      (‖gradVec (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)‖ ^ 2 +
        2 * laplacianTrace (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)) := by rfl

/-- Bootstrap-normalized Fisher divergence objective (`supplement_text.tex:474`, $1/B$ scaling). -/
noncomputable def calibrationScoreObjNormalized (B : ℕ) (π D_n : EuclideanSpace ℝ ι → ℝ)
    (θ_boot : Fin B → EuclideanSpace ℝ ι) (β : ℝ) : ℝ := (B : ℝ)⁻¹ * ∑ b : Fin B,
  (‖gradVec (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)‖ ^ 2 +
    2 * laplacianTrace (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b))

/-- Unfolding equation for `calibrationScoreObjNormalized`. -/
theorem calibrationScoreObjNormalized_def (B : ℕ) (π D_n : EuclideanSpace ℝ ι → ℝ)
    (θ_boot : Fin B → EuclideanSpace ℝ ι) (β : ℝ) :
    calibrationScoreObjNormalized B π D_n θ_boot β = (B : ℝ)⁻¹ * ∑ b : Fin B,
      (‖gradVec (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)‖ ^ 2 +
        2 * laplacianTrace (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)) := by rfl

/-- Scaling identity connecting the $1/n$ and $1/B$ calibration objectives. -/
theorem mul_calibrationScoreObj_eq_mul_normalized {n B : ℕ} (hn : n ≠ 0) (hB : B ≠ 0)
    (π D_n : EuclideanSpace ℝ ι → ℝ) (θ_boot : Fin B → EuclideanSpace ℝ ι) (β : ℝ) :
    (n : ℝ) * calibrationScoreObj n B π D_n θ_boot β =
      (B : ℝ) * calibrationScoreObjNormalized B π D_n θ_boot β := by
  rw [calibrationScoreObj_def, calibrationScoreObjNormalized_def,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn),
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hB)]

/-- Score-matching objective evaluated on the normalized posterior density (`1/n` scale). -/
noncomputable def posteriorScoreObj (n B : ℕ) (ψ₀ : Measure (EuclideanSpace ℝ ι))
    (π D_n : EuclideanSpace ℝ ι → ℝ) (θ_boot : Fin B → EuclideanSpace ℝ ι) (β : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ b : Fin B,
    (‖gradVec (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ)) (θ_boot b)‖ ^ 2 +
      2 * laplacianTrace
        (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ)) (θ_boot b))

/-- Unfolding equation for `posteriorScoreObj`. -/
theorem posteriorScoreObj_def (n B : ℕ) (ψ₀ : Measure (EuclideanSpace ℝ ι))
    (π D_n : EuclideanSpace ℝ ι → ℝ) (θ_boot : Fin B → EuclideanSpace ℝ ι) (β : ℝ) :
    posteriorScoreObj n B ψ₀ π D_n θ_boot β = (n : ℝ)⁻¹ * ∑ b : Fin B,
      (‖gradVec (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ))
          (θ_boot b)‖ ^ 2 +
        2 * laplacianTrace (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ))
          (θ_boot b)) := by rfl

/-- Bootstrap-normalized Fisher divergence objective on the posterior density (`1/B` scale). -/
noncomputable def posteriorScoreObjNormalized (B : ℕ) (ψ₀ : Measure (EuclideanSpace ℝ ι))
    (π D_n : EuclideanSpace ℝ ι → ℝ) (θ_boot : Fin B → EuclideanSpace ℝ ι) (β : ℝ) : ℝ :=
  (B : ℝ)⁻¹ * ∑ b : Fin B,
    (‖gradVec (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ)) (θ_boot b)‖ ^ 2 +
      2 * laplacianTrace
        (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ)) (θ_boot b))

/-- Unfolding equation for `posteriorScoreObjNormalized`. -/
theorem posteriorScoreObjNormalized_def (B : ℕ) (ψ₀ : Measure (EuclideanSpace ℝ ι))
    (π D_n : EuclideanSpace ℝ ι → ℝ) (θ_boot : Fin B → EuclideanSpace ℝ ι) (β : ℝ) :
    posteriorScoreObjNormalized B ψ₀ π D_n θ_boot β = (B : ℝ)⁻¹ * ∑ b : Fin B,
      (‖gradVec (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ))
          (θ_boot b)‖ ^ 2 +
        2 * laplacianTrace (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ))
          (θ_boot b)) := by rfl

/-- Under $C^2$ regularity, $\nabla_\theta \log \pi_{n,\beta}^D(\theta_0) =
-\beta \nabla_\theta D_n(\theta_0) + \nabla_\theta \log \pi(\theta_0)$. -/
theorem gradVec_log_gibbsDensity_mul_eq {ψ₀ : Measure (EuclideanSpace ℝ ι)}
    {π D_n : EuclideanSpace ℝ ι → ℝ} {β : ℝ} {θ₀ : EuclideanSpace ℝ ι}
    (hZ : 0 < gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))
    (hπ_pos : 0 < π θ₀) (hπ : ContDiffAt ℝ 2 π θ₀) (hD : ContDiffAt ℝ 2 D_n θ₀) :
    gradVec (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ)) θ₀ =
      -β • gradVec D_n θ₀ + gradVec (fun θ ↦ Real.log (π θ)) θ₀ := by
  rw [gradVec_log_gibbsDensity_mul hZ hπ_pos hπ.continuousAt,
    gradVec_sub_const_mul ((hπ.log hπ_pos.ne').differentiableAt (by simp))
      (hD.differentiableAt (by simp)) β]
  module

/-- The posterior Hessian trace is independent of the normalizing constant $Z$. -/
theorem laplacianTrace_log_gibbsDensity_mul {ψ₀ : Measure (EuclideanSpace ℝ ι)}
    {π D_n : EuclideanSpace ℝ ι → ℝ} {β : ℝ} {θ₀ : EuclideanSpace ℝ ι}
    (hZ : 0 < gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))
    (hπ_pos : 0 < π θ₀) (hπ_cont : ContinuousAt π θ₀) :
    laplacianTrace (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ)) θ₀ =
      laplacianTrace (fun θ ↦ Real.log (π θ) - β * D_n θ) θ₀ := by
  rw [laplacianTrace_congr_nhds (log_gibbsDensity_mul_eventuallyEq hZ hπ_pos hπ_cont),
    laplacianTrace_add_const]

/-- Under $C^2$ regularity, $\mathrm{Tr}(\nabla_\theta^2 \log \pi_{n,\beta}^D(\theta_0)) =
\mathrm{Tr}(\nabla_\theta^2 \log \pi(\theta_0)) -
\beta \mathrm{Tr}(\nabla_\theta^2 D_n(\theta_0))$. -/
theorem laplacianTrace_log_gibbsDensity_mul_eq {ψ₀ : Measure (EuclideanSpace ℝ ι)}
    {π D_n : EuclideanSpace ℝ ι → ℝ} {β : ℝ} {θ₀ : EuclideanSpace ℝ ι}
    (hZ : 0 < gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))
    (hπ_pos : 0 < π θ₀) (hπ : ContDiffAt ℝ 2 π θ₀) (hD : ContDiffAt ℝ 2 D_n θ₀) :
    laplacianTrace (fun θ ↦ Real.log (gibbsDensity ψ₀ (fun ϑ ↦ β * D_n ϑ) θ * π θ)) θ₀ =
      laplacianTrace (fun θ ↦ Real.log (π θ)) θ₀ - β * laplacianTrace D_n θ₀ := by
  rw [laplacianTrace_log_gibbsDensity_mul hZ hπ_pos hπ.continuousAt,
    laplacianTrace_sub_const_mul (hπ.log hπ_pos.ne') hD β]

/-- `posteriorScoreObj` equals `calibrationScoreObj` (normalizing-constant independence). -/
theorem posteriorScoreObj_eq_calibrationScoreObj {n B : ℕ} {ψ₀ : Measure (EuclideanSpace ℝ ι)}
    {π D_n : EuclideanSpace ℝ ι → ℝ} {θ_boot : Fin B → EuclideanSpace ℝ ι} {β : ℝ}
    (hZ : 0 < gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))
    (hπ_pos : ∀ b : Fin B, 0 < π (θ_boot b)) (hπ_cont : ∀ b : Fin B, ContinuousAt π (θ_boot b)) :
    posteriorScoreObj n B ψ₀ π D_n θ_boot β = calibrationScoreObj n B π D_n θ_boot β := by
  rw [posteriorScoreObj_def, calibrationScoreObj_def]; congr 1; refine Finset.sum_congr rfl ?_
  intro b _; rw [gradVec_log_gibbsDensity_mul hZ (hπ_pos b) (hπ_cont b),
    laplacianTrace_log_gibbsDensity_mul hZ (hπ_pos b) (hπ_cont b)]

/-- `posteriorScoreObjNormalized` equals `calibrationScoreObjNormalized`. -/
theorem posteriorScoreObjNormalized_eq_calibrationScoreObjNormalized {B : ℕ}
    {ψ₀ : Measure (EuclideanSpace ℝ ι)} {π D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} {β : ℝ}
    (hZ : 0 < gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))
    (hπ_pos : ∀ b : Fin B, 0 < π (θ_boot b)) (hπ_cont : ∀ b : Fin B, ContinuousAt π (θ_boot b)) :
    posteriorScoreObjNormalized B ψ₀ π D_n θ_boot β =
      calibrationScoreObjNormalized B π D_n θ_boot β := by
  rw [posteriorScoreObjNormalized_def, calibrationScoreObjNormalized_def]; congr 1
  refine Finset.sum_congr rfl ?_; intro b _
  rw [gradVec_log_gibbsDensity_mul hZ (hπ_pos b) (hπ_cont b),
    laplacianTrace_log_gibbsDensity_mul hZ (hπ_pos b) (hπ_cont b)]

end CalibrationObjectives

/-! ### Quadratic expansion, optimal scale `optimalBeta`, and Theorem 2 (`thm:beta_choice`) -/

section OptimalBetaTheorem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed-form score-matching optimal scale parameter $\beta_*$ (`eq:beta_optimal`). -/
noncomputable def optimalBeta {B : ℕ} (π D_n : EuclideanSpace ℝ ι → ℝ)
    (θ_boot : Fin B → EuclideanSpace ℝ ι) : ℝ :=
  (∑ b : Fin B, (⟪gradVec D_n (θ_boot b), gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ +
      laplacianTrace D_n (θ_boot b))) / (∑ b : Fin B, ‖gradVec D_n (θ_boot b)‖ ^ 2)

/-- Unfolding equation for `optimalBeta`. -/
theorem optimalBeta_def {B : ℕ} (π D_n : EuclideanSpace ℝ ι → ℝ) :
    optimalBeta π D_n = fun θ_boot : Fin B → EuclideanSpace ℝ ι ↦
      (∑ b : Fin B, (⟪gradVec D_n (θ_boot b), gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ +
          laplacianTrace D_n (θ_boot b))) / (∑ b : Fin B, ‖gradVec D_n (θ_boot b)‖ ^ 2) := by rfl

/-- Pointwise evaluation of `optimalBeta`. -/
@[simp, grind =]
theorem optimalBeta_apply {B : ℕ} (π D_n : EuclideanSpace ℝ ι → ℝ)
    (θ_boot : Fin B → EuclideanSpace ℝ ι) : optimalBeta π D_n θ_boot =
      (∑ b : Fin B, (⟪gradVec D_n (θ_boot b), gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ +
          laplacianTrace D_n (θ_boot b))) / (∑ b : Fin B, ‖gradVec D_n (θ_boot b)‖ ^ 2) := by rfl

private lemma sum_grad_sq_pos_of_exists_ne_zero {B : ℕ} {D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0) :
    0 < ∑ b : Fin B, ‖gradVec D_n (θ_boot b)‖ ^ 2 :=
  have ⟨b₀, hb₀⟩ := hgrad
  (sq_pos_of_pos (norm_pos_iff.mpr hb₀)).trans_le
    (Finset.single_le_sum (fun b _ ↦ sq_nonneg ‖gradVec D_n (θ_boot b)‖) (Finset.mem_univ b₀))

private lemma scoreSum_eq_quadratic_aux {B : ℕ} {π D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} (hD : ∀ b : Fin B, ContDiffAt ℝ 2 D_n (θ_boot b))
    (hlogπ : ∀ b : Fin B, ContDiffAt ℝ 2 (fun θ ↦ Real.log (π θ)) (θ_boot b))
    (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0) (β : ℝ) :
    let a := ∑ b : Fin B, ‖gradVec D_n (θ_boot b)‖ ^ 2
    let b₀ := ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b))
    ∑ b : Fin B, (‖gradVec (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)‖ ^ 2 +
        2 * laplacianTrace (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)) =
      a * (β - b₀ / a) ^ 2 - b₀ ^ 2 / a + ∑ b : Fin B,
        (‖gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)‖ ^ 2 +
          2 * laplacianTrace (fun θ ↦ Real.log (π θ)) (θ_boot b)) := by
  intro a b₀
  set C := ∑ b : Fin B, (‖gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)‖ ^ 2 +
    2 * laplacianTrace (fun θ ↦ Real.log (π θ)) (θ_boot b))
  have hterm : ∀ b : Fin B,
      ‖gradVec (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)‖ ^ 2 +
          2 * laplacianTrace (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b) =
        ‖gradVec D_n (θ_boot b)‖ ^ 2 * β ^ 2 - 2 * (⟪gradVec D_n (θ_boot b),
            gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b)) * β +
          (‖gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)‖ ^ 2 +
            2 * laplacianTrace (fun θ ↦ Real.log (π θ)) (θ_boot b)) := fun b ↦ by
    rw [gradVec_sub_const_mul ((hlogπ b).differentiableAt (by simp))
        ((hD b).differentiableAt (by simp)) β,
      laplacianTrace_sub_const_mul (hlogπ b) (hD b) β, norm_sub_sq_real, inner_smul_right,
      real_inner_comm (gradVec (fun θ ↦ Real.log (π θ)) _), norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]; ring
  have hpoly : ∑ b : Fin B, (‖gradVec (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)‖ ^ 2 +
        2 * laplacianTrace (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)) =
      a * β ^ 2 - 2 * b₀ * β + C := by
    dsimp [a, b₀, C]; simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum]
  have ha_ne : a ≠ 0 := (sum_grad_sq_pos_of_exists_ne_zero hgrad).ne'
  rw [hpoly]; field_simp [ha_ne]; ring

/-- Quadratic expansion of `calibrationScoreObj` in `β` (`supplement_text.tex:494-497`, with the
exact completed-square constant `- b₀ ^ 2 / a`). -/
theorem calibrationScoreObj_eq_quadratic {n B : ℕ} {π D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} (hD : ∀ b : Fin B, ContDiffAt ℝ 2 D_n (θ_boot b))
    (hlogπ : ∀ b : Fin B, ContDiffAt ℝ 2 (fun θ ↦ Real.log (π θ)) (θ_boot b))
    (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0) (β : ℝ) :
    let a := ∑ b : Fin B, ‖gradVec D_n (θ_boot b)‖ ^ 2
    let b₀ := ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b))
    let C := ∑ b : Fin B, (‖gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)‖ ^ 2 +
      2 * laplacianTrace (fun θ ↦ Real.log (π θ)) (θ_boot b))
    calibrationScoreObj n B π D_n θ_boot β =
      (n : ℝ)⁻¹ * (a * (β - b₀ / a) ^ 2 - b₀ ^ 2 / a + C) := by
  rw [calibrationScoreObj_def, scoreSum_eq_quadratic_aux hD hlogπ hgrad β]

/-- Quadratic expansion of `calibrationScoreObjNormalized` in `β`
(`supplement_text.tex:494-497`). -/
theorem calibrationScoreObjNormalized_eq_quadratic {B : ℕ} {π D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} (hD : ∀ b : Fin B, ContDiffAt ℝ 2 D_n (θ_boot b))
    (hlogπ : ∀ b : Fin B, ContDiffAt ℝ 2 (fun θ ↦ Real.log (π θ)) (θ_boot b))
    (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0) (β : ℝ) :
    let a := ∑ b : Fin B, ‖gradVec D_n (θ_boot b)‖ ^ 2
    let b₀ := ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b))
    let C := ∑ b : Fin B, (‖gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)‖ ^ 2 +
      2 * laplacianTrace (fun θ ↦ Real.log (π θ)) (θ_boot b))
    calibrationScoreObjNormalized B π D_n θ_boot β =
      (B : ℝ)⁻¹ * (a * (β - b₀ / a) ^ 2 - b₀ ^ 2 / a + C) := by
  rw [calibrationScoreObjNormalized_def, scoreSum_eq_quadratic_aux hD hlogπ hgrad β]

/-- Positivity of `optimalBeta` (`eq:beta_optimal`). -/
theorem optimalBeta_pos {B : ℕ} {π D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0)
    (hnum : 0 < ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b))) :
    0 < optimalBeta π D_n θ_boot := by
  rw [optimalBeta_apply]; exact div_pos hnum (sum_grad_sq_pos_of_exists_ne_zero hgrad)

private lemma min_of_scoreSum_scale {B : ℕ} {π D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} {c : ℝ} (hc : 0 < c)
    (hD : ∀ b : Fin B, ContDiffAt ℝ 2 D_n (θ_boot b))
    (hlogπ : ∀ b : Fin B, ContDiffAt ℝ 2 (fun θ ↦ Real.log (π θ)) (θ_boot b))
    (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0)
    (hnum : 0 < ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b)))
    (obj : ℝ → ℝ) (hobj : ∀ β : ℝ, obj β = c * ∑ b : Fin B,
      (‖gradVec (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b)‖ ^ 2 +
        2 * laplacianTrace (fun θ ↦ Real.log (π θ) - β * D_n θ) (θ_boot b))) :
    let β_star := optimalBeta π D_n θ_boot
    0 < β_star ∧ (∀ β : ℝ, obj β_star ≤ obj β) ∧ (∀ β : ℝ, obj β = obj β_star ↔ β = β_star) ∧
      (∀ β ∈ {β : ℝ | 0 < β}, obj β_star ≤ obj β) ∧
      (∀ β ∈ {β : ℝ | 0 < β}, obj β = obj β_star → β = β_star) := by
  intro β_star
  have ha := sum_grad_sq_pos_of_exists_ne_zero hgrad
  have hdiff : ∀ β : ℝ, obj β - obj β_star =
      (c * ∑ b : Fin B, ‖gradVec D_n (θ_boot b)‖ ^ 2) * (β - β_star) ^ 2 := fun β ↦ by
    rw [hobj β, hobj β_star, scoreSum_eq_quadratic_aux hD hlogπ hgrad β,
      scoreSum_eq_quadratic_aux hD hlogπ hgrad β_star]
    dsimp [β_star]; rw [optimalBeta_apply]; ring
  have hmin : ∀ β : ℝ, obj β_star ≤ obj β := fun β ↦ by
    linarith [hdiff β, mul_nonneg (mul_pos hc ha).le (sq_nonneg (β - β_star))]
  have huniq : ∀ β : ℝ, obj β = obj β_star ↔ β = β_star := fun β ↦ by
    rw [← sub_eq_zero, hdiff β, mul_eq_zero, or_iff_right (mul_pos hc ha).ne', sq_eq_zero_iff,
      sub_eq_zero]
  exact ⟨optimalBeta_pos hgrad hnum, hmin, huniq, fun β _ ↦ hmin β, fun β _ h ↦ (huniq β).mp h⟩

/-- **Theorem 2 (`thm:beta_choice`, log-prior $C^2$ form)**: `optimalBeta π D_n θ_boot` is
strictly positive and is the unique global minimizer of `calibrationScoreObj` on `ℝ`. -/
theorem thm_beta_choice_of_log {n B : ℕ} {π D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} (hn : 0 < n)
    (hD : ∀ b : Fin B, ContDiffAt ℝ 2 D_n (θ_boot b))
    (hlogπ : ∀ b : Fin B, ContDiffAt ℝ 2 (fun θ ↦ Real.log (π θ)) (θ_boot b))
    (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0)
    (hnum : 0 < ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b))) :
    let β_star := optimalBeta π D_n θ_boot
    0 < β_star ∧
      (∀ β : ℝ, calibrationScoreObj n B π D_n θ_boot β_star ≤
        calibrationScoreObj n B π D_n θ_boot β) ∧
      (∀ β : ℝ, calibrationScoreObj n B π D_n θ_boot β =
        calibrationScoreObj n B π D_n θ_boot β_star ↔ β = β_star) :=
  let h := min_of_scoreSum_scale (inv_pos.mpr (Nat.cast_pos.mpr hn)) hD hlogπ hgrad hnum
    (calibrationScoreObj n B π D_n θ_boot) (calibrationScoreObj_def n B π D_n θ_boot)
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Theorem 2 (`thm:beta_choice`)**: `optimalBeta π D_n θ_boot` is strictly positive and is
the unique global minimizer of `calibrationScoreObj` on `ℝ` and `{β | 0 < β}`. -/
theorem thm_beta_choice {n B : ℕ} {π D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} (hn : 0 < n)
    (hD : ∀ b : Fin B, ContDiffAt ℝ 2 D_n (θ_boot b))
    (hπ_pos : ∀ b : Fin B, 0 < π (θ_boot b)) (hπ : ∀ b : Fin B, ContDiffAt ℝ 2 π (θ_boot b))
    (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0)
    (hnum : 0 < ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b))) :
    let β_star := optimalBeta π D_n θ_boot
    0 < β_star ∧
      (∀ β : ℝ, calibrationScoreObj n B π D_n θ_boot β_star ≤
        calibrationScoreObj n B π D_n θ_boot β) ∧
      (∀ β : ℝ, calibrationScoreObj n B π D_n θ_boot β =
        calibrationScoreObj n B π D_n θ_boot β_star ↔ β = β_star) ∧
      (∀ β ∈ {β : ℝ | 0 < β}, calibrationScoreObj n B π D_n θ_boot β_star ≤
        calibrationScoreObj n B π D_n θ_boot β) ∧
      (∀ β ∈ {β : ℝ | 0 < β}, calibrationScoreObj n B π D_n θ_boot β =
        calibrationScoreObj n B π D_n θ_boot β_star → β = β_star) :=
  min_of_scoreSum_scale (inv_pos.mpr (Nat.cast_pos.mpr hn)) hD
    (fun b ↦ (hπ b).log (hπ_pos b).ne') hgrad hnum
    (calibrationScoreObj n B π D_n θ_boot) (calibrationScoreObj_def n B π D_n θ_boot)

/-- **Theorem 2 (`thm:beta_choice`) for the $1/B$-normalized objective**
(`supplement_text.tex:474`). -/
theorem thm_beta_choice_normalized {B : ℕ} {π D_n : EuclideanSpace ℝ ι → ℝ}
    {θ_boot : Fin B → EuclideanSpace ℝ ι} (hD : ∀ b : Fin B, ContDiffAt ℝ 2 D_n (θ_boot b))
    (hπ_pos : ∀ b : Fin B, 0 < π (θ_boot b)) (hπ : ∀ b : Fin B, ContDiffAt ℝ 2 π (θ_boot b))
    (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0)
    (hnum : 0 < ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b))) :
    let β_star := optimalBeta π D_n θ_boot
    0 < β_star ∧
      (∀ β : ℝ, calibrationScoreObjNormalized B π D_n θ_boot β_star ≤
        calibrationScoreObjNormalized B π D_n θ_boot β) ∧
      (∀ β : ℝ, calibrationScoreObjNormalized B π D_n θ_boot β =
        calibrationScoreObjNormalized B π D_n θ_boot β_star ↔ β = β_star) ∧
      (∀ β ∈ {β : ℝ | 0 < β}, calibrationScoreObjNormalized B π D_n θ_boot β_star ≤
        calibrationScoreObjNormalized B π D_n θ_boot β) ∧
      (∀ β ∈ {β : ℝ | 0 < β}, calibrationScoreObjNormalized B π D_n θ_boot β =
        calibrationScoreObjNormalized B π D_n θ_boot β_star → β = β_star) :=
  let ⟨b₀, _⟩ := hgrad; min_of_scoreSum_scale (inv_pos.mpr (Nat.cast_pos.mpr (Fin.pos b₀))) hD
    (fun b ↦ (hπ b).log (hπ_pos b).ne') hgrad hnum
    (calibrationScoreObjNormalized B π D_n θ_boot)
    (calibrationScoreObjNormalized_def B π D_n θ_boot)

/-- **Theorem 2 (`thm:beta_choice`) directly on `posteriorScoreObj`**: when `gibbsPartition > 0`
for all `β > 0`, `optimalBeta π D_n θ_boot` is the unique minimizer over `{β : ℝ | 0 < β}`. -/
theorem thm_beta_choice_posterior {n B : ℕ} {ψ₀ : Measure (EuclideanSpace ℝ ι)}
    {π D_n : EuclideanSpace ℝ ι → ℝ} {θ_boot : Fin B → EuclideanSpace ℝ ι} (hn : 0 < n)
    (hZ : ∀ β : ℝ, 0 < β → 0 < gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))
    (hD : ∀ b : Fin B, ContDiffAt ℝ 2 D_n (θ_boot b))
    (hπ_pos : ∀ b : Fin B, 0 < π (θ_boot b)) (hπ : ∀ b : Fin B, ContDiffAt ℝ 2 π (θ_boot b))
    (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0)
    (hnum : 0 < ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b))) :
    let β_star := optimalBeta π D_n θ_boot
    0 < β_star ∧
      (∀ β ∈ {β : ℝ | 0 < β}, posteriorScoreObj n B ψ₀ π D_n θ_boot β_star ≤
        posteriorScoreObj n B ψ₀ π D_n θ_boot β) ∧
      (∀ β ∈ {β : ℝ | 0 < β}, posteriorScoreObj n B ψ₀ π D_n θ_boot β =
        posteriorScoreObj n B ψ₀ π D_n θ_boot β_star ↔ β = β_star) := by
  intro β_star
  obtain ⟨hpos, _, _, hmin_pos, huniq_pos⟩ := thm_beta_choice hn hD hπ_pos hπ hgrad hnum
  have h_eq : ∀ {β : ℝ}, 0 < β →
      posteriorScoreObj n B ψ₀ π D_n θ_boot β = calibrationScoreObj n B π D_n θ_boot β :=
    fun hβ ↦ posteriorScoreObj_eq_calibrationScoreObj (hZ _ hβ) hπ_pos fun b ↦ (hπ b).continuousAt
  refine ⟨hpos, fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [h_eq hpos, h_eq hβ]; exact hmin_pos β hβ
  · rw [h_eq hβ, h_eq hpos]; exact ⟨fun h ↦ huniq_pos β hβ h, fun h ↦ by subst h; rfl⟩

/-- **Theorem 2 (`thm:beta_choice`) on `posteriorScoreObjNormalized`**
(`supplement_text.tex:474`). -/
theorem thm_beta_choice_posterior_normalized {B : ℕ} {ψ₀ : Measure (EuclideanSpace ℝ ι)}
    {π D_n : EuclideanSpace ℝ ι → ℝ} {θ_boot : Fin B → EuclideanSpace ℝ ι}
    (hZ : ∀ β : ℝ, 0 < β → 0 < gibbsPartition ψ₀ (fun ϑ ↦ β * D_n ϑ))
    (hD : ∀ b : Fin B, ContDiffAt ℝ 2 D_n (θ_boot b))
    (hπ_pos : ∀ b : Fin B, 0 < π (θ_boot b)) (hπ : ∀ b : Fin B, ContDiffAt ℝ 2 π (θ_boot b))
    (hgrad : ∃ b : Fin B, gradVec D_n (θ_boot b) ≠ 0)
    (hnum : 0 < ∑ b : Fin B, (⟪gradVec D_n (θ_boot b),
      gradVec (fun θ ↦ Real.log (π θ)) (θ_boot b)⟫_ℝ + laplacianTrace D_n (θ_boot b))) :
    let β_star := optimalBeta π D_n θ_boot
    0 < β_star ∧
      (∀ β ∈ {β : ℝ | 0 < β}, posteriorScoreObjNormalized B ψ₀ π D_n θ_boot β_star ≤
        posteriorScoreObjNormalized B ψ₀ π D_n θ_boot β) ∧
      (∀ β ∈ {β : ℝ | 0 < β}, posteriorScoreObjNormalized B ψ₀ π D_n θ_boot β =
        posteriorScoreObjNormalized B ψ₀ π D_n θ_boot β_star ↔ β = β_star) := by
  intro β_star
  obtain ⟨hpos, _, _, hmin_pos, huniq_pos⟩ := thm_beta_choice_normalized hD hπ_pos hπ hgrad hnum
  have h_eq : ∀ {β : ℝ}, 0 < β → posteriorScoreObjNormalized B ψ₀ π D_n θ_boot β =
      calibrationScoreObjNormalized B π D_n θ_boot β := fun hβ ↦
    posteriorScoreObjNormalized_eq_calibrationScoreObjNormalized
      (hZ _ hβ) hπ_pos fun b ↦ (hπ b).continuousAt
  refine ⟨hpos, fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [h_eq hpos, h_eq hβ]; exact hmin_pos β hβ
  · rw [h_eq hβ, h_eq hpos]; exact ⟨fun h ↦ huniq_pos β hβ h, fun h ↦ by subst h; rfl⟩

end OptimalBetaTheorem

end Papers.arxiv_2206_08420
