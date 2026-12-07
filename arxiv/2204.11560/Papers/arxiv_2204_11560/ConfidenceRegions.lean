module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narayanaswamy Balakrishnan, Elena Castilla,
   María Jaenada, Leandro Pardo, "Robust inference for non-destructive one-shot device testing
   under step-stress model with exponential lifetimes", arXiv:2204.11560 (v1),
   https://arxiv.org/abs/2204.11560v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.SalicruTest
public import PaperLib.Statistics.Asymptotic.WaldWilks.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2204_11560.Defs
public import Papers.arxiv_2204_11560.EstimatingEquationsAndInformation
public import Papers.arxiv_2204_11560.MultinomialCLT

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Statistics.Asymptotic.WaldWilks.Perturbation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Parameter Confidence Intervals, Ellipsoidal Regions, ARE, and Empirical MSE

Formalizes Section 3 Remark 4 (`remark:4`, `eq:CI`, $\chi_2^2$ quadratic form, ellipsoidal
confidence region $C_{N,\beta}^\alpha$, Lebesgue area, and Cramér–Rao ARE, repairing source
formula discrepancies at L277 and L280) and Section 6.3 (`eq:choicebeta`, empirical asymptotic
MSE for data-driven tuning-parameter selection) of `arXiv:2204.11560v1`
(`ssalt_exponential_paper.tex`; see `README.md#formalization-notes`).

## Main declarations

- `paramStdDev`, `paramCI`, `tendsto_coverage_paramCI`:
  Plug-in componentwise asymptotic standard error, $(1 - \alpha)$ Wald-type confidence interval
  `eq:CI`, and asymptotic coverage probability $1 - \alpha$.
- `tendstoInDistribution_mahalanobisForm_oracle`,
  `tendstoInDistribution_mahalanobisForm_plugin`, `ellipsoidConfidenceRegion`,
  `tendsto_coverage_ellipsoidConfidenceRegion_oracle`,
  `tendsto_coverage_ellipsoidConfidenceRegion_plugin`:
  Oracle and plug-in $\chi^2_2$ weak limits and $(1 - \alpha)$ ellipsoidal coverage.
- `volumeReal_ellipsoidConfidenceRegion`, `asympRelEfficiency`,
  `tendsto_det_fisherInfo_simpleStepStressPlan`,
  `counterexample_volume_formula_simpleStepStressPlan`,
  `counterexample_are_formula_simpleStepStressPlan`:
  Exact Lebesgue area $(c \pi / N) \sqrt{\det S}$, Cramér–Rao ARE $\le 1$ equal to the MLE/MDPDE
  ellipsoid area ratio, and compiling counterexamples refuting source L277 and L280.
- `empiricalAsympMSE`, `tendsto_measureReal_empiricalAsympMSE_ge`,
  `tendsto_measureReal_mul_empiricalAsympMSE_ge`,
  `tendstoInDistribution_mul_empiricalAsympMSE`:
  Empirical asymptotic MSE (`eq:choicebeta`), consistency, normalized trace limit, and weak limit.

## Source correspondence

Formalizes Remark 4 (`remark:4`, `eq:CI`, ellipsoidal confidence regions, volume, and ARE) and
Section 6.3 (`sec:choicebeta`, `eq:choicebeta`) of `arXiv:2204.11560v1`
(`ssalt_exponential_paper.tex`).

## Formalization Notes

In `remark:4` (`ssalt_exponential_paper.tex`, L264–L280), `eq:CI` uses standard errors
$\widehat{\sigma}$ and the upper quantile $z_{1-\alpha/2}$ (L264/L269 prose discrepancy), the
ellipsoid area at L277 omits $1/N$ and inverts $\det(\boldsymbol{\Sigma}_\beta)$
(`counterexample_volume_formula_simpleStepStressPlan`), and the ARE at L280 places
$\boldsymbol{I}_F$ instead of $\boldsymbol{I}_F^{-1}$ in the numerator
(`counterexample_are_formula_simpleStepStressPlan`). See `README.md#formalization-notes`.
-/

open ContinuousLinearMap Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2204_11560

section PrivateHelpers

private lemma measurable_asympCov {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) :
    Measurable (fun θ ↦ asympCov plan β θ) := by
  have hp (i : Fin (L + 1)) (γ : ℝ) : Measurable (fun θ ↦ cellProb plan θ i ^ γ) :=
    ((continuous_apply i).comp (continuous_cellProb plan)).measurable.pow_const γ
  have hW : Measurable (fun θ ↦ jacobianW plan θ) := (continuous_jacobianW plan).measurable
  have hWT : Measurable (fun θ ↦ (jacobianW plan θ)ᵀ) :=
    Measurable.of_eval_matrix _ fun r j ↦ (Matrix.measurable_apply (i := j) (j := r)).comp hW
  have hdiag (γ : ℝ) : Measurable (fun θ ↦ diagProbPow plan γ θ) :=
    Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [diagProbPow_def, Matrix.diagonal_apply]
      split_ifs <;> [exact hp i γ; exact measurable_const]
  have hJ : Measurable (fun θ ↦ infoJ plan β θ) := by
    rw [funext (infoJ_def plan β)]; exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hWT.prodMk (hdiag (β - 1)))).prodMk hW)
  have hmid : Measurable (fun θ ↦ diagProbPow plan (2 * β - 1) θ -
      Matrix.vecMulVec (fun j ↦ cellProb plan θ j ^ β) (fun j ↦ cellProb plan θ j ^ β)) :=
    Measurable.of_eval_matrix _ fun i j ↦ (Matrix.measurable_apply.comp (hdiag (2 * β - 1))).sub
      ((hp i β).mul (hp j β))
  have hK : Measurable (fun θ ↦ infoK plan β θ) := by
    rw [funext (infoK_def plan β)]; exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hWT.prodMk hmid)).prodMk hW)
  rw [funext (asympCov_def plan β)]; exact ((hJ.inv).mul hK).mul hJ.inv

private lemma continuousAt_inv_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A₀ : Matrix ι ι ℝ} (hA₀ : A₀.PosDef) : ContinuousAt Inv.inv A₀ := by
  apply continuousAt_matrix_inv A₀
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hA₀.det_pos.ne'

private lemma tendsto_measureReal_abs_sub_comp_of_continuousAt
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsFiniteMeasure (P N)] {Y : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    {θ₀ : EuclideanSpace ℝ (Fin 2)}
    (hY : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖Y N ω - θ₀‖}) atTop (𝓝 0))
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContinuousAt f θ₀) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ |f (Y N ω) - f θ₀|}) atTop (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω hω ↦ ?_)
    (hY δ hδ_pos)
  by_contra hge; have hf_lt := hδ (by simpa [dist_eq_norm] using not_le.mp hge)
  rw [Real.dist_eq] at hf_lt; exact not_le_of_gt hf_lt hω

private lemma tendsto_measureReal_of_eq_on_compl
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsFiniteMeasure (P N)] {A B E : (N : ℕ) → Set (Ω N)} {l : ℝ}
    (hB : Tendsto (fun N ↦ (P N).real (B N)) atTop (𝓝 l))
    (hE : Tendsto (fun N ↦ (P N).real (E N)) atTop (𝓝 0))
    (hAB : ∀ᶠ N in atTop, A N ∩ (E N)ᶜ = B N ∩ (E N)ᶜ) :
    Tendsto (fun N ↦ (P N).real (A N)) atTop (𝓝 l) := by
  have hdiff : Tendsto (fun N ↦ |(P N).real (A N) - (P N).real (B N)|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ hE
    filter_upwards [hAB] with N hEq
    have hA_le : (P N).real (A N) ≤ (P N).real (B N) + (P N).real (E N) := by
      have h1 : (P N).real (A N) ≤ (P N).real ((A N ∩ (E N)ᶜ) ∪ E N) :=
        measureReal_mono fun ω hω ↦ by
          by_cases h : ω ∈ E N
          · exact Or.inr h
          · exact Or.inl ⟨hω, h⟩
      have h2 : (P N).real ((A N ∩ (E N)ᶜ) ∪ E N) ≤
          (P N).real (A N ∩ (E N)ᶜ) + (P N).real (E N) := measureReal_union_le _ _
      have h2' : (P N).real ((A N ∩ (E N)ᶜ) ∪ E N) ≤
          (P N).real (B N ∩ (E N)ᶜ) + (P N).real (E N) := hEq ▸ h2
      have h3 : (P N).real (B N ∩ (E N)ᶜ) ≤ (P N).real (B N) :=
        measureReal_mono Set.inter_subset_left
      exact (h1.trans h2').trans (add_le_add h3 le_rfl)
    have hB_le : (P N).real (B N) ≤ (P N).real (A N) + (P N).real (E N) := by
      have h1 : (P N).real (B N) ≤ (P N).real ((B N ∩ (E N)ᶜ) ∪ E N) :=
        measureReal_mono fun ω hω ↦ by
          by_cases h : ω ∈ E N
          · exact Or.inr h
          · exact Or.inl ⟨hω, h⟩
      have h2 : (P N).real ((B N ∩ (E N)ᶜ) ∪ E N) ≤
          (P N).real (B N ∩ (E N)ᶜ) + (P N).real (E N) := measureReal_union_le _ _
      have h2' : (P N).real ((B N ∩ (E N)ᶜ) ∪ E N) ≤
          (P N).real (A N ∩ (E N)ᶜ) + (P N).real (E N) := hEq.symm ▸ h2
      have h3 : (P N).real (A N ∩ (E N)ᶜ) ≤ (P N).real (A N) :=
        measureReal_mono Set.inter_subset_left
      exact (h1.trans h2').trans (add_le_add h3 le_rfl)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hsub : Tendsto (fun N ↦ (P N).real (A N) - (P N).real (B N)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using hdiff)
  simpa only [add_sub_cancel, add_zero] using hB.add hsub

private lemma asympCov_diag_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (r : Fin 2) :
    0 < asympCov plan β θ r r := by
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single r (1 : ℝ))
  have he : e ≠ 0 := fun h0 ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x r) h0; simp [e] at this
  have hquad : quadVar plan β θ e = asympCov plan β θ r r := by
    simp only [quadVar_def, e, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  exact hquad ▸ quadVar_pos plan hk β hθ he

private lemma tendsto_measureReal_norm_sub_ge_of_sqrt_clt {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ₀ : EuclideanSpace ℝ (Fin 2)} {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖}) atTop (𝓝 0) :=
  tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hCLT hδ

private lemma tendsto_measureReal_abs_mahalanobisForm_sub_ge
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤
      |(N : ℝ) * ProbabilityTheory.mahalanobisForm (asympCov plan β (θ_hat N ω))
          (θ_hat N ω - θ₀) -
        (N : ℝ) * ProbabilityTheory.mahalanobisForm (asympCov plan β θ₀)
          (θ_hat N ω - θ₀)|}) atTop (𝓝 0) := by
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖})
      atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_sqrt_clt hCLT hδ
  have hS_prob : ∀ i j : Fin 2, ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real
      {ω | δ ≤ |asympCov plan β (θ_hat N ω) i j - asympCov plan β θ₀ i j|}) atTop (𝓝 0) :=
    fun i j _ hδ ↦ tendsto_measureReal_abs_sub_comp_of_continuousAt hcons
      ((continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp
        (continuousAt_asympCov plan hk β hθ₀))) hδ
  have hinv_prob : ∀ i j : Fin 2, ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real
      {ω | δ ≤ |(asympCov plan β (θ_hat N ω))⁻¹ i j - (asympCov plan β θ₀)⁻¹ i j|})
      atTop (𝓝 0) := fun i j _ hδ ↦
    tendsto_measureReal_abs_sub_ge_of_continuousAt
      (continuousAt_inv_of_posDef (asympCov_posDef plan hk β hθ₀)) hS_prob i j hδ
  have hdiff := tendsto_measureReal_abs_inner_matrix_diff_ge hCLT hinv_prob hε
  have hquad (N : ℕ) (ω : Ω N) (S : Matrix (Fin 2) (Fin 2) ℝ) :
      ⟪√(N : ℝ) • (θ_hat N ω - θ₀), (S⁻¹.toEuclideanLin) (√(N : ℝ) • (θ_hat N ω - θ₀))⟫ =
        (N : ℝ) * ProbabilityTheory.mahalanobisForm S (θ_hat N ω - θ₀) := by
    rw [← ProbabilityTheory.mahalanobisForm_def, ProbabilityTheory.mahalanobisForm_smul,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  refine hdiff.congr fun N ↦ ?_; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, hquad N ω (asympCov plan β (θ_hat N ω)),
    hquad N ω (asympCov plan β θ₀)]

end PrivateHelpers

public section

/-! ### 1. Plug-in Asymptotic Standard Error and Componentwise Confidence Intervals (`eq:CI`) -/

/-- Plug-in asymptotic standard error $\widehat{\sigma}(\theta_r^\beta) =
\sqrt{\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta})_{rr}}$ for coordinate $r \in \{0, 1\}$. -/
noncomputable def paramStdDev {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) : ℝ :=
  √(asympCov plan β θ r r)

/-- Defining identity for `paramStdDev`. -/
lemma paramStdDev_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) :
    paramStdDev plan β θ r = √(asympCov plan β θ r r) := by rfl

/-- Strict positivity of `paramStdDev` for $k \ge 2$ and $\theta_0 > 0$. -/
theorem paramStdDev_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (r : Fin 2) :
    0 < paramStdDev plan β θ r :=
  Real.sqrt_pos.mpr (asympCov_diag_pos plan hk β hθ r)

/-- Continuity of $\boldsymbol{\theta}' \mapsto \widehat{\sigma}(\theta_r^\beta)$ at interior
parameters $\theta_0 > 0$ when $k \ge 2$. -/
theorem continuousAt_paramStdDev {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) (r : Fin 2) :
    ContinuousAt (fun θ' ↦ paramStdDev plan β θ' r) θ :=
  ((continuous_apply r).continuousAt.comp
    ((continuous_apply r).continuousAt.comp (continuousAt_asympCov plan hk β hθ))).sqrt

/-- Measurability of $\boldsymbol{\theta}' \mapsto \widehat{\sigma}(\theta_r^\beta)$. -/
theorem measurable_paramStdDev {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) (r : Fin 2) :
    Measurable (fun θ' ↦ paramStdDev plan β θ' r) :=
  Real.continuous_sqrt.measurable.comp
    (Matrix.measurable_apply.comp (measurable_asympCov plan β))

/-- Two-sided $(1 - \alpha)$ Wald-type confidence interval (`eq:CI`) for parameter
coordinate $\theta_r$:
$\widehat{\theta}_r^\beta \pm z_{1 - \alpha/2} \widehat{\sigma}(\widehat{\theta}_r^\beta) /
\sqrt{N}$. -/
noncomputable def paramCI {k L : ℕ} (plan : StepStressPlan k L) (β α : ℝ) (N : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) : Set ℝ :=
  Set.Icc
    (θ_hat r - stdNormQuantile (1 - α / 2) * paramStdDev plan β θ_hat r / √(N : ℝ))
    (θ_hat r + stdNormQuantile (1 - α / 2) * paramStdDev plan β θ_hat r / √(N : ℝ))

/-- Defining identity for `paramCI`. -/
lemma paramCI_def {k L : ℕ} (plan : StepStressPlan k L) (β α : ℝ) (N : ℕ)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) (r : Fin 2) :
    paramCI plan β α N θ_hat r = Set.Icc
      (θ_hat r - stdNormQuantile (1 - α / 2) * paramStdDev plan β θ_hat r / √(N : ℝ))
      (θ_hat r + stdNormQuantile (1 - α / 2) * paramStdDev plan β θ_hat r / √(N : ℝ)) := by rfl

/-- **Asymptotic coverage probability of `paramCI`** (`eq:CI`): whenever
$\sqrt{N}(\widehat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}_0) \xrightarrow{d}
\mathcal{N}(\boldsymbol{0}, \boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}_0))$ ($k \ge 2$,
$\theta_{0,0} > 0$) and $\alpha \in (0, 1)$,
$\mathbb{P}_N(\theta_{0,r} \in \mathrm{CI}_{N,\beta,\alpha,r}(\widehat{\boldsymbol{\theta}}_N))
\to 1 - \alpha$. -/
theorem tendsto_coverage_paramCI {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (r : Fin 2) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    Tendsto (fun N ↦ (P N).real {ω | θ₀ r ∈ paramCI plan β α N (θ_hat N ω) r}) atTop
      (𝓝 (1 - α)) := by
  let σ₀ : ℝ := paramStdDev plan β θ₀ r
  have hσ₀_pos : 0 < σ₀ := paramStdDev_pos plan hk β hθ₀ r
  let proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) r
  have hnum : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) * (θ_hat N ω r - θ₀ r))
      atTop (fun ω' ↦ Z ω' r) P P' := by
    have heq : (fun (N : ℕ) ω ↦ √(N : ℝ) * (θ_hat N ω r - θ₀ r)) =
        fun (N : ℕ) ω ↦ proj (√(N : ℝ) • (θ_hat N ω - θ₀)) := by
      ext N ω; simp [proj, smul_eq_mul]
    rw [heq]; exact hCLT.continuous_comp proj.continuous
  let e : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single r (1 : ℝ))
  have hZ_proj : HasLaw (fun ω' ↦ Z ω' r) (gaussianReal 0 ⟨σ₀ ^ 2, sq_nonneg σ₀⟩) P' := by
    have hinner : (fun ω' ↦ ⟪Z ω', e⟫) = fun ω' ↦ Z ω' r := by
      ext ω'; simp [e, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hvar : (⟨e.ofLp ⬝ᵥ (asympCov plan β θ₀).mulVec e.ofLp,
        (asympCov_posDef plan hk β hθ₀).posSemidef.dotProduct_mulVec_nonneg e.ofLp⟩ : ℝ≥0) =
        ⟨σ₀ ^ 2, sq_nonneg σ₀⟩ := by
      apply NNReal.eq
      simp only [e, dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
        Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', σ₀,
        paramStdDev_def, Real.sq_sqrt (asympCov_diag_pos plan hk β hθ₀ r).le]
    have hlaw := hasLaw_inner_right_multivariateGaussian
      (asympCov_posDef plan hk β hθ₀).posSemidef hZ e
    rwa [hinner, inner_zero_left, hvar] at hlaw
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖})
      atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_sqrt_clt hCLT hδ
  have hσ_aem : ∀ N, AEMeasurable (fun ω ↦ paramStdDev plan β (θ_hat N ω) r) (P N) :=
    fun N ↦ (measurable_paramStdDev plan β r).comp_aemeasurable (hθ_meas N)
  have hσ_prob : ∀ ε : ℝ, 0 < ε → Tendsto (fun N ↦ (P N).real
      {ω | ε ≤ |paramStdDev plan β (θ_hat N ω) r - σ₀|}) atTop (𝓝 0) :=
    fun _ hε ↦ tendsto_measureReal_abs_sub_comp_of_continuousAt hcons
      (continuousAt_paramStdDev plan hk β hθ₀ r) hε
  have hT := tendstoInDistribution_div_gaussianReal_std (P'' := gaussianReal 0 1) hσ₀_pos hnum
    hZ_proj HasLaw.id hσ_aem hσ_prob
  have hq : 0 ≤ stdNormQuantile (1 - α / 2) :=
    (stdNormQuantile_pos (by linarith [hα.2]) (by linarith [hα.1])).le
  have hcov_lim :=
    tendsto_measureReal_abs_le_of_tendstoInDistribution_gaussianReal hq hT HasLaw.id
  rw [sub_zero, add_zero, stdNormCdf_stdNormQuantile ⟨by linarith [hα.2], by linarith [hα.1]⟩,
    show (1 - α / 2) + (1 - α / 2) - 1 = 1 - α by ring] at hcov_lim
  have hzero_tend : Tendsto (fun N ↦ (P N).real {ω | paramStdDev plan β (θ_hat N ω) r ≤ 0})
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ measureReal_mono fun ω h0 ↦ by
      simp only [Set.mem_ofPred_eq] at h0 ⊢
      have h0' : paramStdDev plan β (θ_hat N ω) r = 0 :=
        le_antisymm h0 (Real.sqrt_nonneg _)
      rw [h0', zero_sub, abs_neg, abs_of_pos hσ₀_pos]; linarith)
      (hσ_prob (σ₀ / 2) (half_pos hσ₀_pos))
  refine tendsto_measureReal_of_eq_on_compl hcov_lim hzero_tend ?_
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN1)
  ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le,
    paramCI_def, Set.mem_Icc]
  refine and_congr_left fun hpos ↦ ?_
  constructor
  · intro hmem
    have h1 : |θ_hat N ω r - θ₀ r| ≤
        stdNormQuantile (1 - α / 2) * paramStdDev plan β (θ_hat N ω) r / √(N : ℝ) :=
      abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    rw [abs_div, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos hpos, div_le_iff₀ hpos]
    have h2 := (le_div_iff₀ hsqrt_pos).mp h1
    linarith
  · intro hmem
    have h1 : √(N : ℝ) * |θ_hat N ω r - θ₀ r| ≤
        stdNormQuantile (1 - α / 2) * paramStdDev plan β (θ_hat N ω) r := by
      rwa [abs_div, abs_mul, abs_of_pos hsqrt_pos, abs_of_pos hpos, div_le_iff₀ hpos] at hmem
    have h2 := abs_le.mp ((le_div_iff₀' hsqrt_pos).mpr h1)
    exact ⟨by linarith [h2.2], by linarith [h2.1]⟩

/-! ### 2. Chi-Squared Quadratic Forms and Ellipsoidal Confidence Regions (`remark:4`) -/

section ChiSquaredAndEllipsoids

variable {k L : ℕ} (plan : StepStressPlan k L) {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
  {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
  {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
  [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']

/-- **Oracle $\chi^2_2$ weak limit of the centered Mahalanobis quadratic form** (`remark:4`,
L270–271):
$N (\widehat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}_0)^T
\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}_0)^{-1}
(\widehat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}_0) \xrightarrow{d} \chi^2_2$. -/
theorem tendstoInDistribution_mahalanobisForm_oracle (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    {W : Ω'' → ℝ}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 2) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (N : ℝ) * ProbabilityTheory.mahalanobisForm (asympCov plan β θ₀) (θ_hat N ω - θ₀))
      atTop W P P'' := by
  have hS : (asympCov plan β θ₀).PosDef := asympCov_posDef plan hk β hθ₀
  have hcont : Continuous (ProbabilityTheory.mahalanobisForm (asympCov plan β θ₀)) := by
    rw [funext (ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS)]; fun_prop
  have hQ := hCLT.continuous_comp hcont
  have hZ_law := ProbabilityTheory.hasLaw_mahalanobisForm_multivariateGaussian_zero hS hZ
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) = 2 := by norm_num
  rw [hcard] at hZ_law
  have hQ' := (ProbabilityTheory.tendstoInDistribution_congr_target_law hZ_law.aemeasurable
    hW.aemeasurable (hZ_law.map_eq.trans hW.map_eq.symm)).mp hQ
  have heq : (fun (N : ℕ) ω ↦
      (N : ℝ) * ProbabilityTheory.mahalanobisForm (asympCov plan β θ₀) (θ_hat N ω - θ₀)) =
      fun (N : ℕ) ω ↦
        ProbabilityTheory.mahalanobisForm (asympCov plan β θ₀) (√(N : ℝ) • (θ_hat N ω - θ₀)) := by
    ext N ω
    simp [ProbabilityTheory.mahalanobisForm_smul, Real.sq_sqrt (Nat.cast_nonneg N)]
  rwa [heq]

/-- **Plug-in $\chi^2_2$ weak limit of the studentized Mahalanobis quadratic form** (`remark:4`):
$N (\widehat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}_0)^T
\boldsymbol{\Sigma}_\beta(\widehat{\boldsymbol{\theta}}_N)^{-1}
(\widehat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}_0) \xrightarrow{d} \chi^2_2$. -/
theorem tendstoInDistribution_mahalanobisForm_plugin (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0)
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    {W : Ω'' → ℝ}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P')
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure 2) P'') :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (N : ℝ) * ProbabilityTheory.mahalanobisForm (asympCov plan β (θ_hat N ω))
        (θ_hat N ω - θ₀)) atTop W P P'' := by
  have hOracle := tendstoInDistribution_mahalanobisForm_oracle plan hk β hθ₀ hCLT hZ hW
  have hmeas_q (N : ℕ) : AEMeasurable (fun ω ↦
      (N : ℝ) * ProbabilityTheory.mahalanobisForm (asympCov plan β (θ_hat N ω))
        (θ_hat N ω - θ₀)) (P N) := by
    have hinv : Measurable (fun θ ↦ (asympCov plan β θ)⁻¹) :=
      TauCeti.measurable_matrix_inv.comp (measurable_asympCov plan β)
    have hinner : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ ↦
        ⟪p.1, (Matrix.toEuclideanCLM (𝕜 := ℝ) p.2) p.1⟫) :=
      (continuous_fst.inner
        ((Matrix.continuous_toEuclideanCLM (ι := Fin 2) (𝕜 := ℝ)).comp
          continuous_snd |>.clm_apply continuous_fst)).measurable
    have hpair : AEMeasurable (fun ω ↦
        (θ_hat N ω - θ₀, (asympCov plan β (θ_hat N ω))⁻¹)) (P N) :=
      ((hθ_meas N).sub_const θ₀).prodMk (hinv.comp_aemeasurable (hθ_meas N))
    exact ((hinner.comp_aemeasurable hpair).const_mul (N : ℝ)).congr
      (Eventually.of_forall fun ω ↦ by simp [ProbabilityTheory.mahalanobisForm_def])
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hOracle hmeas_q fun ε hε ↦ ?_
  simpa only [Real.dist_eq] using
    tendsto_measureReal_abs_mahalanobisForm_sub_ge plan hk β hθ₀ hCLT hε

/-- Ellipsoidal confidence region (`remark:4`, L273):
$C_{N,\beta}(c, \boldsymbol{S}) = \{\boldsymbol{\theta} \mid N (\widehat{\boldsymbol{\theta}} -
\boldsymbol{\theta})^T \boldsymbol{S}^{-1} (\widehat{\boldsymbol{\theta}} - \boldsymbol{\theta})
\le c\}$. -/
def ellipsoidConfidenceRegion (c : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {θ | (N : ℝ) * ProbabilityTheory.mahalanobisForm S (θ_hat - θ) ≤ c}

/-- Defining identity for `ellipsoidConfidenceRegion`. -/
lemma ellipsoidConfidenceRegion_def (c : ℝ) (N : ℕ) (θ_hat : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    ellipsoidConfidenceRegion c N θ_hat S =
      {θ | (N : ℝ) * ProbabilityTheory.mahalanobisForm S (θ_hat - θ) ≤ c} := by rfl

/-- Membership characterization for `ellipsoidConfidenceRegion`. -/
@[simp]
lemma mem_ellipsoidConfidenceRegion_iff (c : ℝ) (N : ℕ) (θ_hat θ : EuclideanSpace ℝ (Fin 2))
    (S : Matrix (Fin 2) (Fin 2) ℝ) :
    θ ∈ ellipsoidConfidenceRegion c N θ_hat S ↔
      (N : ℝ) * ProbabilityTheory.mahalanobisForm S (θ_hat - θ) ≤ c := Iff.rfl

/-- **Asymptotic $(1 - \alpha)$ coverage of the oracle ellipsoidal confidence region**
(`remark:4`, L273–276) at $c = \chi^2_{2, 1-\alpha}$. -/
theorem tendsto_coverage_ellipsoidConfidenceRegion_oracle (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)} {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    Tendsto (fun N ↦ (P N).real {ω | θ₀ ∈ ellipsoidConfidenceRegion
      ((TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - α)) N (θ_hat N ω)
      (asympCov plan β θ₀)}) atTop (𝓝 (1 - α)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 2) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_two
  exact ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile (k := 2) zero_lt_two hα.1 hα.2
    (tendstoInDistribution_mahalanobisForm_oracle plan hk β hθ₀ hCLT hZ
      (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure 2)))
    (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure 2))

/-- **Asymptotic $(1 - \alpha)$ coverage of the plug-in ellipsoidal confidence region**
(`remark:4`, L277) at $c = \chi^2_{2, 1-\alpha}$ and $\boldsymbol{S} =
\boldsymbol{\Sigma}_\beta(\widehat{\boldsymbol{\theta}}_N)$. -/
theorem tendsto_coverage_ellipsoidConfidenceRegion_plugin (hk : 2 ≤ k) (β : ℝ)
    {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (asympCov plan β θ₀)) P') :
    Tendsto (fun N ↦ (P N).real {ω | θ₀ ∈ ellipsoidConfidenceRegion
      ((TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - α)) N (θ_hat N ω)
      (asympCov plan β (θ_hat N ω))}) atTop (𝓝 (1 - α)) := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 2) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_two
  exact ProbabilityTheory.tendsto_measureReal_le_chiSquaredQuantile (k := 2) zero_lt_two hα.1 hα.2
    (tendstoInDistribution_mahalanobisForm_plugin plan hk β hθ₀ hθ_meas hCLT hZ
      (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure 2)))
    (HasLaw.id (μ := TauCeti.Probability.chiSquaredMeasure 2))

end ChiSquaredAndEllipsoids

/-! ### 3. Exact Ellipsoid Lebesgue Area, Cramér–Rao ARE, and Counterexamples (L277, L280) -/

section VolumeAndARE

/-- **Exact two-dimensional Lebesgue area of the ellipsoidal confidence region**: for any
symmetric positive definite $2 \times 2$ covariance matrix $\boldsymbol{S}$, sample size
$N \ge 1$, threshold $c \ge 0$, and center $\widehat{\boldsymbol{\theta}} \in \mathbb{R}^2$,
$$\mathrm{vol}\!\left(C_{N,\beta}(c, \boldsymbol{S})\right) = \frac{c \pi}{N}
\sqrt{\det(\boldsymbol{S})}.$$
This repairs the missing $1/N$ scaling and inverted determinant $\det(\boldsymbol{S}^{-1})$ in
`arXiv:2204.11560v1` (`remark:4`, L277). -/
theorem volumeReal_ellipsoidConfidenceRegion {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 0 < N)
    (θ_hat : EuclideanSpace ℝ (Fin 2)) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    MeasureTheory.volume.real (ellipsoidConfidenceRegion c N θ_hat S) =
      (c * Real.pi / (N : ℝ)) * √S.det := by
  let R : ℝ := √(c / (N : ℝ))
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (CFC.sqrt S).toEuclideanLin
  have hlinv : ((CFC.sqrt S)⁻¹).toEuclideanLin ∘ₗ T = LinearMap.id := by
    ext u i
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, T,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.PosDef.inv_cfc_sqrt_mul_cfc_sqrt hS, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hrinv : T ∘ₗ ((CFC.sqrt S)⁻¹).toEuclideanLin = LinearMap.id := by
    ext u i
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, T,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.PosDef.cfc_sqrt_mul_inv_cfc_sqrt hS, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have himage : ellipsoidConfidenceRegion c N θ_hat S =
      (fun y ↦ (-θ_hat) + y) ⁻¹' (T '' Metric.closedBall 0 R) := by
    ext θ; simp only [mem_ellipsoidConfidenceRegion_iff, Set.mem_preimage, Set.mem_image]
    constructor
    · intro hθ
      rw [← ProbabilityTheory.mahalanobisForm_neg, neg_sub,
        ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS] at hθ
      let u : EuclideanSpace ℝ (Fin 2) := ((CFC.sqrt S)⁻¹).toEuclideanLin (θ - θ_hat)
      have hu_norm : ‖u‖ ^ 2 ≤ R ^ 2 := by
        rw [Real.sq_sqrt (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hN), mul_comm]; exact hθ
      have hu_ball : u ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (abs_le_of_sq_le_sq' hu_norm (Real.sqrt_nonneg _)).2
      refine ⟨u, hu_ball, ?_⟩
      simpa [T, u, neg_add_eq_sub] using LinearMap.congr_fun hrinv (θ - θ_hat)
    · rintro ⟨u, hu, hTu⟩
      have hsub : θ_hat - θ = -(T u) := by rw [hTu]; abel
      rw [hsub, ProbabilityTheory.mahalanobisForm_neg,
        ProbabilityTheory.mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS,
        show ((CFC.sqrt S)⁻¹).toEuclideanLin (T u) = u from by
          simpa [T] using LinearMap.congr_fun hlinv u]
      have hu_le : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) hu_le
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hN), mul_comm] at hsq
      exact hsq
  have hdet_T : LinearMap.det T = √S.det := by
    change ((CFC.sqrt S).toLpLin 2 2).det = √S.det
    rw [LinearMap.det_toLpLin, hS.posSemidef.det_sqrt, RCLike.sqrt_real]
  have hvol : MeasureTheory.volume (ellipsoidConfidenceRegion c N θ_hat S) =
      ENNReal.ofReal (√S.det) * (ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi) := by
    rw [himage, MeasureTheory.measure_preimage_add,
      MeasureTheory.Measure.addHaar_image_linearMap, hdet_T,
      abs_of_nonneg (Real.sqrt_nonneg _), EuclideanSpace.volume_closedBall_fin_two]
  rw [MeasureTheory.measureReal_def, hvol, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal Real.pi_pos.le,
    Real.sq_sqrt (by positivity)]
  ring

/-- **Asymptotic relative efficiency** (`remark:4`, L280 repaired) of the MDPDE at $\beta$
relative to the MLE ($\beta = 0$) at parameter $\boldsymbol{\theta}$, defined as the square root
of the inverse generalized-variance ratio
$\sqrt{\det(\boldsymbol{I}_F(\boldsymbol{\theta})^{-1}) /
\det(\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}))}$ (equivalently the MLE-to-MDPDE
confidence-ellipsoid area ratio). -/
noncomputable def asympRelEfficiency {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  √(((fisherInfo plan θ)⁻¹).det / (asympCov plan β θ).det)

/-- Defining identity for `asympRelEfficiency`. -/
lemma asympRelEfficiency_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ)
    (θ : EuclideanSpace ℝ (Fin 2)) :
    asympRelEfficiency plan β θ =
      √(((fisherInfo plan θ)⁻¹).det / (asympCov plan β θ).det) := by rfl

/-- Strict positivity of `asympRelEfficiency` for $k \ge 2$ and $\theta_0 > 0$. -/
theorem asympRelEfficiency_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    0 < asympRelEfficiency plan β θ :=
  Real.sqrt_pos.mpr (div_pos (fisherInfo_posDef plan hk hθ).inv.det_pos
    (asympCov_posDef plan hk β hθ).det_pos)

/-- **Cramér–Rao efficiency bound**: `asympRelEfficiency plan β θ ≤ 1` for $k \ge 2$ and
$\theta_0 > 0$. -/
theorem asympRelEfficiency_le_one {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    asympRelEfficiency plan β θ ≤ 1 := by
  rw [asympRelEfficiency_def, Real.sqrt_le_one]
  exact div_le_one_of_le₀ (det_inv_fisherInfo_le_det_asympCov plan hk β hθ)
    (asympCov_posDef plan hk β hθ).det_pos.le

/-- At $\beta = 0$, the asymptotic relative efficiency of the MLE relative to itself is $1$. -/
theorem asympRelEfficiency_zero {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k)
    {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) :
    asympRelEfficiency plan 0 θ = 1 := by
  rw [asympRelEfficiency_def, asympCov_zero_eq_inv_fisherInfo plan hk hθ,
    div_self (fisherInfo_posDef plan hk hθ).inv.det_pos.ne', Real.sqrt_one]

/-- **Exact confidence-ellipsoid area ratio identity**: for every $k \ge 2$, $\theta_0 > 0$,
$N \ge 1$, $c > 0$, and $\widehat{\boldsymbol{\theta}}_1, \widehat{\boldsymbol{\theta}}_2$,
`asympRelEfficiency plan β θ` equals the exact Lebesgue area of the MLE ($\beta = 0$) ellipsoid
divided by the area of the MDPDE ($\beta$) ellipsoid. -/
theorem asympRelEfficiency_eq_volumeReal_ratio {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ 0) {c : ℝ} (hc : 0 < c)
    {N : ℕ} (hN : 0 < N) (θ_hat₁ θ_hat₂ : EuclideanSpace ℝ (Fin 2)) :
    asympRelEfficiency plan β θ =
      MeasureTheory.volume.real (ellipsoidConfidenceRegion c N θ_hat₁ (asympCov plan 0 θ)) /
        MeasureTheory.volume.real (ellipsoidConfidenceRegion c N θ_hat₂ (asympCov plan β θ)) := by
  rw [volumeReal_ellipsoidConfidenceRegion hc.le hN θ_hat₁ (asympCov_posDef plan hk 0 hθ),
    volumeReal_ellipsoidConfidenceRegion hc.le hN θ_hat₂ (asympCov_posDef plan hk β hθ),
    asympCov_zero_eq_inv_fisherInfo plan hk hθ, asympRelEfficiency_def, Real.sqrt_div
      (fisherInfo_posDef plan hk hθ).inv.det_pos.le]
  have hpiN : c * Real.pi / (N : ℝ) ≠ 0 := by positivity
  field_simp [hpiN]

private lemma cumHazard_scale_zero {k L : ℕ} (plan : StepStressPlan k L) (s t : ℝ) :
    cumHazard plan (WithLp.toLp 2 ![s, 0]) t = s * cumHazard plan (WithLp.toLp 2 ![1, 0]) t := by
  simp only [cumHazard_def, stageRate_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, Real.exp_zero, mul_one, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For every SSALT plan `plan` with $k > 0$, as $\theta_0 = s \to +\infty$ with $\theta_1 = 0$,
the Fisher information determinant $\det(\boldsymbol{I}_F(s, 0))$ converges to $0$. -/
theorem tendsto_det_fisherInfo_atTop {k L : ℕ} (plan : StepStressPlan k L) (hk : 0 < k) :
    Tendsto (fun s : ℝ ↦ (fisherInfo plan (WithLp.toLp 2 ![s, 0])).det) atTop (𝓝 0) := by
  let θ_s (s : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
  let h1 (j : Fin (L + 1)) : ℝ := cumHazard plan (WithLp.toLp 2 ![1, 0]) (plan.inspect j)
  have hh1_strict : StrictMono h1 :=
    cumHazard_inspect_strictMono plan hk (show (0 : ℝ) < (WithLp.toLp 2 ![1, 0] :
      EuclideanSpace ℝ (Fin 2)) 0 by norm_num)
  have hh1_zero : h1 0 = 0 := by simp [h1, plan.inspect_zero]
  have hp_lt : ∀ m : Fin L, h1 m.castSucc < h1 m.succ := fun m ↦ hh1_strict Fin.castSucc_lt_succ
  have hh1_succ_pos : ∀ m : Fin L, 0 < h1 m.succ := fun m ↦ by
    simpa [hh1_zero] using hh1_strict (Fin.succ_pos m)
  have hexp_decay (A B c : ℝ) (hc : 0 < c) :
      Tendsto (fun s : ℝ ↦ (A * s + B) ^ 2 * Real.exp (-(c * s))) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun u : ℝ ↦ (A / c * u + B) ^ 2 * Real.exp (-u)) atTop (𝓝 0) := by
      have h0 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
      have h1' := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
      have hsum : Tendsto (fun u : ℝ ↦
          (A / c) ^ 2 * (u ^ 2 * Real.exp (-u)) +
            2 * (A / c) * B * (u ^ 1 * Real.exp (-u)) +
            B ^ 2 * (u ^ 0 * Real.exp (-u))) atTop (𝓝 0) := by
        simpa using ((h2.const_mul ((A / c) ^ 2)).add
          (h1'.const_mul (2 * (A / c) * B))).add (h0.const_mul (B ^ 2))
      exact hsum.congr fun u ↦ by ring
    refine (hpoly.comp (tendsto_id.const_mul_atTop hc)).congr fun s ↦ ?_
    dsimp [Function.comp_apply]; rw [show A / c * (c * s) = A * s by field_simp [hc.ne']]
  have hz_bound (j : Fin (L + 1)) (r : Fin 2) :
      ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ s : ℝ, 0 ≤ s →
        |zVec plan (θ_s s) j r| ≤ (C₁ * s + C₂) * Real.exp (-(h1 j * s)) := by
    let C₀ : ℝ := ∑ i : Fin k, stageExposure plan i (plan.inspect j)
    let C₁ : ℝ := ∑ i : Fin k, stageExposure plan i (plan.inspect j) * |plan.stress i|
    fin_cases r
    · refine ⟨0, C₀, le_rfl, Finset.sum_nonneg fun i _ ↦ stageExposure_nonneg _ _ _,
        fun s _ ↦ ?_⟩
      change |zVec plan (θ_s s) j 0| ≤ _; rw [zVec_apply_zero, cumHazard_scale_zero]
      simp only [θ_s, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, Real.exp_zero,
        mul_one, abs_mul, abs_of_pos (Real.exp_pos _), zero_mul, zero_add]
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ stageExposure_nonneg _ _ _),
        mul_comm, mul_comm (h1 j) s]
    · refine ⟨C₁, 0, Finset.sum_nonneg fun i _ ↦
          mul_nonneg (stageExposure_nonneg _ _ _) (abs_nonneg _), le_rfl, fun s hs ↦ ?_⟩
      change |zVec plan (θ_s s) j 1| ≤ _; rw [zVec_apply_one, cumHazard_scale_zero]
      simp only [θ_s, stageRate_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, Real.exp_zero, mul_one, add_zero]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _), mul_comm s (h1 j)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      calc |∑ i : Fin k, stageExposure plan i (plan.inspect j) * s * plan.stress i|
          ≤ ∑ i : Fin k, |stageExposure plan i (plan.inspect j) * s * plan.stress i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = C₁ * s := by
            simp only [C₁, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (stageExposure_nonneg _ _ _), abs_of_nonneg hs]
            ring
  have h1m_tend (c : ℝ) (hc : 0 < c) :
      Tendsto (fun s : ℝ ↦ 1 - Real.exp (-(c * s))) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, id_eq, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)))
  have hz_pair (j : Fin (L + 1)) (r c : Fin 2) :
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ (a : Fin 2) (s : ℝ), (a = r ∨ a = c) → 0 ≤ s →
        |zVec plan (θ_s s) j a| ≤ (A * s + B) * Real.exp (-(h1 j * s)) := by
    obtain ⟨A₁, B₁, hA₁, hB₁, hz₁⟩ := hz_bound j r
    obtain ⟨A₂, B₂, hA₂, hB₂, hz₂⟩ := hz_bound j c
    refine ⟨max A₁ A₂, max B₁ B₂, le_max_of_le_left hA₁, le_max_of_le_left hB₁,
      fun a s ha hs ↦ ?_⟩
    rcases ha with rfl | rfl
    · exact (hz₁ s hs).trans (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hs) (le_max_left _ _)) (Real.exp_pos _).le)
    · exact (hz₂ s hs).trans (mul_le_mul_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hs) (le_max_right _ _))
        (Real.exp_pos _).le)
  have hterm_tend (j : Fin (L + 1)) (r c : Fin 2) : Tendsto (fun s : ℝ ↦
      cellGrad plan (θ_s s) j r * (cellProb plan (θ_s s) j)⁻¹ * cellGrad plan (θ_s s) j c)
      atTop (𝓝 0) := by
    refine Fin.lastCases ?_ (fun m ↦ ?_) j
    · obtain ⟨A, B, _, _, hz⟩ := hz_pair (Fin.last L) r c
      have hL_pos : 0 < h1 (Fin.last L) := by
        have hpos_L : 0 < L := plan.pos_inspect_of_pos hk
        rw [← hh1_zero]; exact hh1_strict (Fin.pos_iff_ne_zero.mpr fun h0 ↦
          absurd (congrArg Fin.val h0) (by simp [hpos_L.ne']))
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (hexp_decay A B (h1 (Fin.last L)) hL_pos))
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have hp_last : cellProb plan (θ_s s) (Fin.last L) = Real.exp (-(h1 (Fin.last L) * s)) := by
        rw [cellProb_last, cumExpCdf_def, cumHazard_scale_zero, sub_sub_cancel, mul_comm s]
      rw [cellGrad_last, PiLp.neg_apply, PiLp.neg_apply, hp_last, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_inv, abs_of_pos (Real.exp_pos _), abs_neg, abs_neg, Real.exp_neg, inv_inv]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (hz r s (Or.inl rfl) hs)
        (Real.exp_pos _).le) (hz c s (Or.inr rfl) hs) (abs_nonneg _) (by positivity)).trans_eq ?_
      rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    · by_cases hm0 : m.castSucc = 0
      · obtain ⟨A, B, _, _, hz⟩ := hz_pair m.succ r c
        have hm_pos : 0 < h1 m.succ := hh1_succ_pos m
        have hnum : Tendsto (fun s : ℝ ↦
            cellGrad plan (θ_s s) m.castSucc r * cellGrad plan (θ_s s) m.castSucc c)
            atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            (hexp_decay A B (2 * h1 m.succ) (by positivity)))
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          rw [cellGrad_castSucc, hm0, zVec_zero, sub_zero, Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul (hz r s (Or.inl rfl) hs) (hz c s (Or.inr rfl) hs)
            (abs_nonneg _) (by positivity)).trans_eq ?_
          rw [show -(2 * h1 m.succ * s) = -(h1 m.succ * s) + -(h1 m.succ * s) by ring,
            Real.exp_add]; ring
        have hdiv := hnum.div (h1m_tend (h1 m.succ) hm_pos) one_ne_zero; rw [zero_div] at hdiv
        refine hdiv.congr fun s ↦ ?_; dsimp
        rw [cellProb_castSucc, hm0, plan.inspect_zero, cumExpCdf_zero, sub_zero, cumExpCdf_def,
          cumHazard_scale_zero, mul_comm s]; ring
      · obtain ⟨A₁, B₁, _, _, hz₁⟩ := hz_pair m.castSucc r c
        obtain ⟨A₂, B₂, _, _, hz₂⟩ := hz_pair m.succ r c
        let A := max A₁ A₂; let B := max B₁ B₂; let δ := h1 m.succ - h1 m.castSucc
        have hmc_pos : 0 < h1 m.castSucc := by
          rw [← hh1_zero]; exact hh1_strict (Fin.pos_iff_ne_zero.mpr hm0)
        have hnum : Tendsto (fun s : ℝ ↦
            (cellGrad plan (θ_s s) m.castSucc r * cellGrad plan (θ_s s) m.castSucc c) /
              Real.exp (-(h1 m.castSucc * s))) atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
            (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
            (hexp_decay (2 * A) (2 * B) (h1 m.castSucc) hmc_pos))
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
          rw [cellGrad_castSucc, PiLp.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, abs_div,
            abs_mul, abs_of_pos (Real.exp_pos _)]
          have hg (a : Fin 2) (ha : a = r ∨ a = c) :
              |zVec plan (θ_s s) m.succ a - zVec plan (θ_s s) m.castSucc a| ≤
                (2 * A * s + 2 * B) * Real.exp (-(h1 m.castSucc * s)) := by
            have h1b : |zVec plan (θ_s s) m.succ a| ≤
                (A * s + B) * Real.exp (-(h1 m.castSucc * s)) :=
              (hz₂ a s ha hs).trans (mul_le_mul (add_le_add (mul_le_mul_of_nonneg_right
                (le_max_right _ _) hs) (le_max_right _ _)) (Real.exp_le_exp.mpr
                (neg_le_neg (mul_le_mul_of_nonneg_right (hp_lt m).le hs)))
                (Real.exp_pos _).le (by positivity))
            have h2b : |zVec plan (θ_s s) m.castSucc a| ≤
                (A * s + B) * Real.exp (-(h1 m.castSucc * s)) :=
              (hz₁ a s ha hs).trans (mul_le_mul_of_nonneg_right (add_le_add
                (mul_le_mul_of_nonneg_right (le_max_left _ _) hs) (le_max_left _ _))
                (Real.exp_pos _).le)
            calc |zVec plan (θ_s s) m.succ a - zVec plan (θ_s s) m.castSucc a|
                ≤ |zVec plan (θ_s s) m.succ a| + |zVec plan (θ_s s) m.castSucc a| := abs_sub _ _
              _ ≤ (A * s + B) * Real.exp (-(h1 m.castSucc * s)) +
                    (A * s + B) * Real.exp (-(h1 m.castSucc * s)) := add_le_add h1b h2b
              _ = (2 * A * s + 2 * B) * Real.exp (-(h1 m.castSucc * s)) := by ring
          refine (div_le_div_of_nonneg_right (mul_le_mul (hg r (Or.inl rfl)) (hg c (Or.inr rfl))
            (abs_nonneg _) (by positivity)) (Real.exp_pos _).le).trans_eq ?_
          field_simp [(Real.exp_pos _).ne']
        have hdiv := hnum.div (h1m_tend δ (sub_pos.mpr (hp_lt m))) one_ne_zero
        rw [zero_div] at hdiv
        refine hdiv.congr fun s ↦ ?_; dsimp
        have hp_eq : cellProb plan (θ_s s) m.castSucc =
            Real.exp (-(h1 m.castSucc * s)) * (1 - Real.exp (-(δ * s))) := by
          have hmc_eq : cumHazard plan (θ_s s) (plan.inspect m.castSucc) = h1 m.castSucc * s := by
            rw [cumHazard_scale_zero, mul_comm s]
          have hms_eq : cumHazard plan (θ_s s) (plan.inspect m.succ) =
              h1 m.castSucc * s + δ * s := by rw [cumHazard_scale_zero]; dsimp only [δ, h1]; ring
          rw [cellProb_castSucc, cumExpCdf_def, cumExpCdf_def, hmc_eq, hms_eq, neg_add,
            Real.exp_add]
          ring
        rw [hp_eq]; field_simp [(Real.exp_pos _).ne']
  have hentry (r c : Fin 2) :
      Tendsto (fun s : ℝ ↦ fisherInfo plan (θ_s s) r c) atTop (𝓝 0) := by
    have hsum : Tendsto (fun s : ℝ ↦ ∑ j : Fin (L + 1),
        cellGrad plan (θ_s s) j r * (cellProb plan (θ_s s) j)⁻¹ * cellGrad plan (θ_s s) j c)
        atTop (𝓝 0) := by
      simpa only [Finset.sum_const, nsmul_zero] using
        tendsto_finsetSum Finset.univ fun j _ ↦ hterm_tend j r c
    refine hsum.congr fun s ↦ ?_
    simp only [fisherInfo_def, Matrix.mul_apply, Matrix.transpose_apply, jacobianW_apply,
      diagProbPow_def, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Real.rpow_neg_one]
  simpa only [Matrix.det_fin_two, mul_zero, sub_self] using
    ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))

/-- As $\theta_0 = s \to +\infty$ with $\theta_1 = 0$, the Fisher information determinant
$\det(\boldsymbol{I}_F(s, 0))$ vanishes on `simpleStepStressPlan`. -/
theorem tendsto_det_fisherInfo_simpleStepStressPlan :
    Tendsto (fun s : ℝ ↦ (fisherInfo simpleStepStressPlan (WithLp.toLp 2 ![s, 0])).det)
      atTop (𝓝 0) :=
  tendsto_det_fisherInfo_atTop simpleStepStressPlan (by decide)

/-- **Concrete counterexample refuting the ellipsoid area formula in `arXiv:2204.11560v1`
(`remark:4`, L277)** on `simpleStepStressPlan`: for every sample size $N \ge 1$ and
$\alpha = 1/20$, there exists $\boldsymbol{\theta}$ ($\theta_0 > 0$) where the paper's
expression
$\chi^2_{2, 1-\alpha} \pi \det(\boldsymbol{\Sigma}_0(\boldsymbol{\theta})^{-1})^{1/2}$
strictly underestimates $(c \pi / N) \sqrt{\det(\boldsymbol{\Sigma}_0)}$. -/
theorem counterexample_volume_formula_simpleStepStressPlan {N : ℕ} (hN : 1 ≤ N) :
    let c : ℝ := (TauCeti.Probability.chiSquaredMeasure 2).quantile (1 - 1 / 20)
    ∃ θ : EuclideanSpace ℝ (Fin 2), 0 < θ 0 ∧
      c * Real.pi * √(((asympCov simpleStepStressPlan 0 θ)⁻¹).det) <
        MeasureTheory.volume.real
          (ellipsoidConfidenceRegion c N θ (asympCov simpleStepStressPlan 0 θ)) := by
  intro c
  have hc_pos : 0 < c :=
    ProbabilityTheory.chiSquaredMeasure_quantile_pos zero_lt_two (by norm_num) (by norm_num)
  have hlt : 0 < ((N : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hN)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (tendsto_det_fisherInfo_simpleStepStressPlan.eventually (gt_mem_nhds hlt))
  let s : ℝ := max S 1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right S 1)
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
  have hθ : 0 < θ 0 := hs_pos
  have hdet_lt : (fisherInfo simpleStepStressPlan θ).det < ((N : ℝ))⁻¹ :=
    hS s (le_max_left S 1)
  have hdet_pos : 0 < (fisherInfo simpleStepStressPlan θ).det :=
    (fisherInfo_posDef simpleStepStressPlan le_rfl hθ).det_pos
  have hcov : asympCov simpleStepStressPlan 0 θ = (fisherInfo simpleStepStressPlan θ)⁻¹ :=
    asympCov_zero_eq_inv_fisherInfo simpleStepStressPlan le_rfl hθ
  have hinv_inv : ((fisherInfo simpleStepStressPlan θ)⁻¹)⁻¹ = fisherInfo simpleStepStressPlan θ :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (fisherInfo_posDef simpleStepStressPlan le_rfl hθ).isUnit)
  refine ⟨θ, hθ, ?_⟩
  rw [volumeReal_ellipsoidConfidenceRegion hc_pos.le hN θ
    (asympCov_posDef simpleStepStressPlan le_rfl 0 hθ), hcov, hinv_inv, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv']
  have hsqrt_lt : √(fisherInfo simpleStepStressPlan θ).det <
      ((N : ℝ))⁻¹ * √((fisherInfo simpleStepStressPlan θ).det)⁻¹ := by
    rw [Real.sqrt_inv, lt_mul_inv_iff₀ (Real.sqrt_pos.mpr hdet_pos), ← sq,
      Real.sq_sqrt hdet_pos.le]
    have hmul : (N : ℝ) * (fisherInfo simpleStepStressPlan θ).det < 1 := by
      rwa [← lt_div_iff₀' (Nat.cast_pos.mpr hN), one_div]
    nlinarith
  have hpi : 0 < c * Real.pi := mul_pos hc_pos Real.pi_pos
  calc c * Real.pi * √(fisherInfo simpleStepStressPlan θ).det
      < c * Real.pi * (((N : ℝ))⁻¹ * √((fisherInfo simpleStepStressPlan θ).det)⁻¹) :=
        mul_lt_mul_of_pos_left hsqrt_lt hpi
    _ = c * Real.pi / (N : ℝ) * √((fisherInfo simpleStepStressPlan θ).det)⁻¹ := by ring

/-- **Concrete counterexample refuting the ARE formula in `arXiv:2204.11560v1` (`remark:4`,
L280)** on `simpleStepStressPlan`: at $\beta = 0$, the source's expression evaluates to
$\det(\boldsymbol{I}_F(\boldsymbol{\theta})) < 1$ for large $\theta_0$, whereas the true MLE
asymptotic relative efficiency relative to itself equals $1$. -/
theorem counterexample_are_formula_simpleStepStressPlan :
    ∃ θ : EuclideanSpace ℝ (Fin 2), 0 < θ 0 ∧
      √((fisherInfo simpleStepStressPlan θ).det / (asympCov simpleStepStressPlan 0 θ).det) < 1 ∧
      asympRelEfficiency simpleStepStressPlan 0 θ = 1 := by
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (tendsto_det_fisherInfo_simpleStepStressPlan.eventually (gt_mem_nhds zero_lt_one))
  let s : ℝ := max S 1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right S 1)
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
  have hθ : 0 < θ 0 := hs_pos
  have hdet_lt : (fisherInfo simpleStepStressPlan θ).det < 1 := hS s (le_max_left S 1)
  have hdet_pos : 0 < (fisherInfo simpleStepStressPlan θ).det :=
    (fisherInfo_posDef simpleStepStressPlan le_rfl hθ).det_pos
  have heq : √((fisherInfo simpleStepStressPlan θ).det /
      (asympCov simpleStepStressPlan 0 θ).det) = (fisherInfo simpleStepStressPlan θ).det := by
    rw [asympCov_zero_eq_inv_fisherInfo simpleStepStressPlan le_rfl hθ, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv', div_inv_eq_mul, ← sq, Real.sqrt_sq hdet_pos.le]
  exact ⟨θ, hθ, by rw [heq]; exact hdet_lt,
    asympRelEfficiency_zero simpleStepStressPlan le_rfl hθ⟩

/-- **Refutation of Remark 4 (L277 & L280) for every $\beta > 0$**: for every $\beta > 0$,
threshold $c > 0$, and sample size $N \ge 1$, there exists $\boldsymbol{\theta}$ ($\theta_0 > 0$)
on `simpleStepStressPlan` where both the L277 ellipsoid area formula and the L280 ARE formula
strictly underestimate the exact values. -/
theorem counterexample_remark4_pos_beta_simpleStepStressPlan (β : ℝ) (_hβ : 0 < β)
    {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 1 ≤ N) :
    ∃ θ : EuclideanSpace ℝ (Fin 2), 0 < θ 0 ∧
      √((fisherInfo simpleStepStressPlan θ).det / (asympCov simpleStepStressPlan β θ).det) <
        asympRelEfficiency simpleStepStressPlan β θ ∧
      c * Real.pi * √((asympCov simpleStepStressPlan β θ)⁻¹.det) <
        MeasureTheory.volume.real
          (ellipsoidConfidenceRegion c N θ (asympCov simpleStepStressPlan β θ)) := by
  have h1 : ∀ᶠ s : ℝ in atTop,
      (fisherInfo simpleStepStressPlan (WithLp.toLp 2 ![s, 0])).det < (1 : ℝ) / (N : ℝ) :=
    tendsto_det_fisherInfo_simpleStepStressPlan.eventually (gt_mem_nhds (by positivity))
  obtain ⟨s, hs_pos, hs_lt⟩ := ((eventually_gt_atTop (0 : ℝ)).and h1).exists
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s, 0]
  have hθ : 0 < θ 0 := by simp [θ, hs_pos]
  have hF_pd := fisherInfo_posDef simpleStepStressPlan le_rfl hθ
  have hS_pd := asympCov_posDef simpleStepStressPlan le_rfl β hθ
  have hF_det_pos : 0 < (fisherInfo simpleStepStressPlan θ).det := hF_pd.det_pos
  have hS_det_pos : 0 < (asympCov simpleStepStressPlan β θ).det := hS_pd.det_pos
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hF_lt_one : (fisherInfo simpleStepStressPlan θ).det < 1 :=
    lt_of_lt_of_le hs_lt (div_le_one_of_le₀ hN_ge (by positivity))
  have h_inv_le : (fisherInfo simpleStepStressPlan θ)⁻¹.det ≤
      (asympCov simpleStepStressPlan β θ).det :=
    det_inv_fisherInfo_le_det_asympCov simpleStepStressPlan le_rfl β hθ
  have h_inv_det : (fisherInfo simpleStepStressPlan θ)⁻¹.det =
      ((fisherInfo simpleStepStressPlan θ).det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have h_S_inv_det : (asympCov simpleStepStressPlan β θ)⁻¹.det =
      ((asympCov simpleStepStressPlan β θ).det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  refine ⟨θ, hθ, ?_, ?_⟩
  · rw [asympRelEfficiency_def]
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [h_inv_det]
    apply div_lt_div_of_pos_right _ hS_det_pos
    exact hF_lt_one.trans ((one_lt_inv₀ hF_det_pos).mpr hF_lt_one)
  · rw [volumeReal_ellipsoidConfidenceRegion hc.le hN θ hS_pd, h_S_inv_det]
    have hc_pos : 0 < c * Real.pi := mul_pos hc Real.pi_pos
    have h_S_gt_N : (N : ℝ) < (asympCov simpleStepStressPlan β θ).det := by
      have h1' : (N : ℝ) < ((fisherInfo simpleStepStressPlan θ).det)⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hF_det_pos]
        simpa [one_div] using hs_lt
      exact h1'.trans_le (h_inv_det ▸ h_inv_le)
    have h_ratio : √((asympCov simpleStepStressPlan β θ).det)⁻¹ <
        √((asympCov simpleStepStressPlan β θ).det) / (N : ℝ) := by
      rw [lt_div_iff₀ (by positivity), Real.sqrt_inv, inv_mul_eq_div,
        div_lt_iff₀ (Real.sqrt_pos.mpr hS_det_pos), Real.mul_self_sqrt hS_det_pos.le]
      exact h_S_gt_N
    calc c * Real.pi * √((asympCov simpleStepStressPlan β θ).det)⁻¹
        < c * Real.pi * (√((asympCov simpleStepStressPlan β θ).det) / (N : ℝ)) :=
          mul_lt_mul_of_pos_left h_ratio hc_pos
      _ = c * Real.pi / (N : ℝ) * √(asympCov simpleStepStressPlan β θ).det := by ring

end VolumeAndARE

/-! ### 4. Empirical Asymptotic Mean Squared Error (`eq:choicebeta`, Section 6.3) -/

section EmpiricalMSE

/-- **Empirical asymptotic mean squared error** (`eq:choicebeta`):
$\widehat{\mathrm{MSE}}(\beta) = (\widehat{\boldsymbol{\theta}}^\beta -
\boldsymbol{\theta}_P)^T (\widehat{\boldsymbol{\theta}}^\beta - \boldsymbol{\theta}_P) +
N^{-1} \mathrm{Tr}(\boldsymbol{\Sigma}_\beta(\widehat{\boldsymbol{\theta}}^\beta))$. -/
noncomputable def empiricalAsympMSE {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) (N : ℕ)
    (θ_hat θ_P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖θ_hat - θ_P‖ ^ 2 + (asympCov plan β θ_hat).trace / (N : ℝ)

/-- Defining identity for `empiricalAsympMSE`. -/
lemma empiricalAsympMSE_def {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) (N : ℕ)
    (θ_hat θ_P : EuclideanSpace ℝ (Fin 2)) :
    empiricalAsympMSE plan β N θ_hat θ_P =
      ‖θ_hat - θ_P‖ ^ 2 + (asympCov plan β θ_hat).trace / (N : ℝ) := by rfl

/-- Inner-product / dot-product equivalence matching Eq. (`eq:choicebeta`). -/
theorem empiricalAsympMSE_eq_dotProduct {k L : ℕ} (plan : StepStressPlan k L) (β : ℝ) (N : ℕ)
    (θ_hat θ_P : EuclideanSpace ℝ (Fin 2)) :
    empiricalAsympMSE plan β N θ_hat θ_P =
      (θ_hat - θ_P).ofLp ⬝ᵥ (θ_hat - θ_P).ofLp + (asympCov plan β θ_hat).trace / (N : ℝ) := by
  rw [empiricalAsympMSE_def plan, EuclideanSpace.norm_sq_eq]
  congr 1
  simp only [Real.norm_eq_abs, dotProduct, Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply,
    ← sq, sq_abs]

/-- Nonnegativity of `empiricalAsympMSE` when $k \ge 2$ and $\widehat{\theta}_0 > 0$. -/
theorem empiricalAsympMSE_nonneg {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    (N : ℕ) {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ_hat 0)
    (θ_P : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ empiricalAsympMSE plan β N θ_hat θ_P := by
  rw [empiricalAsympMSE_def]
  have htr : 0 < (asympCov plan β θ_hat).trace :=
    (asympCov_posDef plan hk β hθ).trace_pos
  positivity

/-- Strict positivity of `empiricalAsympMSE` when $k \ge 2$, $\widehat{\theta}_0 > 0$, and
$N \ge 1$. -/
theorem empiricalAsympMSE_pos {k L : ℕ} (plan : StepStressPlan k L) (hk : 2 ≤ k) (β : ℝ)
    {N : ℕ} (hN : 1 ≤ N) {θ_hat : EuclideanSpace ℝ (Fin 2)} (hθ : 0 < θ_hat 0)
    (θ_P : EuclideanSpace ℝ (Fin 2)) :
    0 < empiricalAsympMSE plan β N θ_hat θ_P := by
  rw [empiricalAsympMSE_def]
  have htr : 0 < (asympCov plan β θ_hat).trace :=
    (asympCov_posDef plan hk β hθ).trace_pos
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (div_pos htr hNpos)

/-- **Consistency of `empiricalAsympMSE`**: if $\widehat{\boldsymbol{\theta}}_N \to^p
\boldsymbol{\theta}_0$ and $\boldsymbol{\theta}_{P,N} \to^p \boldsymbol{\theta}_0$ ($k \ge 2$,
$\theta_{0,0} > 0$), then $\widehat{\mathrm{MSE}}(\beta) \to^p 0$. -/
theorem tendsto_measureReal_empiricalAsympMSE_ge {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {θ_hat θ_P : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hhat : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖})
      atTop (𝓝 0))
    (hP : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_P N ω - θ₀‖})
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤ |empiricalAsympMSE plan β N (θ_hat N ω) (θ_P N ω)|})
      atTop (𝓝 0) := by
  let tr₀ : ℝ := (asympCov plan β θ₀).trace
  have htr_cont : ContinuousAt (fun θ ↦ (asympCov plan β θ).trace) θ₀ :=
    continuous_id.matrix_trace.continuousAt.comp (continuousAt_asympCov plan hk β hθ₀)
  obtain ⟨δ_t, hδt_pos, hδt⟩ := Metric.continuousAt_iff.mp htr_cont 1 zero_lt_one
  have hN_ev : ∀ᶠ N : ℕ in atTop, (|tr₀| + 1) / (N : ℝ) < ε / 2 ∧ 1 ≤ N := by
    have hinv : Tendsto (fun N : ℕ ↦ (|tr₀| + 1) / (N : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_const_nhds (x := |tr₀| + 1)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    exact (hinv.eventually (gt_mem_nhds (half_pos hε))).and (eventually_ge_atTop 1)
  let δ : ℝ := min δ_t (√(ε / 8))
  have hδ_pos : 0 < δ := lt_min hδt_pos (Real.sqrt_pos.mpr (by positivity))
  have hsum : Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖} +
      (P N).real {ω | δ ≤ ‖θ_P N ω - θ₀‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hhat δ hδ_pos).add (hP δ hδ_pos)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hN_ev] with N ⟨hN_eps, hN1⟩
  have hsub : {ω | ε ≤ |empiricalAsympMSE plan β N (θ_hat N ω) (θ_P N ω)|} ⊆
      {ω | δ ≤ ‖θ_hat N ω - θ₀‖} ∪ {ω | δ ≤ ‖θ_P N ω - θ₀‖} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have hhat_lt : ‖θ_hat N ω - θ₀‖ < δ := hlt.1
    have hP_lt : ‖θ_P N ω - θ₀‖ < δ := hlt.2
    have hnorm_diff : ‖θ_hat N ω - θ_P N ω‖ < 2 * √(ε / 8) := by
      have htri := norm_sub_le (θ_hat N ω - θ₀) (θ_P N ω - θ₀)
      rw [sub_sub_sub_cancel_right] at htri
      linarith [hhat_lt.trans_le (min_le_right _ _), hP_lt.trans_le (min_le_right _ _)]
    have hsq_lt : ‖θ_hat N ω - θ_P N ω‖ ^ 2 < ε / 2 := by
      have h1 : ‖θ_hat N ω - θ_P N ω‖ ^ 2 < (2 * √(ε / 8)) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (θ_hat N ω - θ_P N ω)]) hnorm_diff
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith
    have htr_diff : |(asympCov plan β (θ_hat N ω)).trace - tr₀| < 1 := by
      simpa only [Real.dist_eq] using hδt (by
        rw [dist_eq_norm]; exact hhat_lt.trans_le (min_le_left _ _))
    have htr_abs : |(asympCov plan β (θ_hat N ω)).trace| ≤ |tr₀| + 1 := by
      have h := abs_add_le ((asympCov plan β (θ_hat N ω)).trace - tr₀) tr₀
      rw [sub_add_cancel] at h; linarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hdiv_lt : |(asympCov plan β (θ_hat N ω)).trace / (N : ℝ)| < ε / 2 := by
      rw [abs_div, abs_of_pos hN_pos]
      exact (div_le_div_of_nonneg_right htr_abs hN_pos.le).trans_lt hN_eps
    have hmse_lt : |empiricalAsympMSE plan β N (θ_hat N ω) (θ_P N ω)| < ε := by
      rw [empiricalAsympMSE_def]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      linarith
    exact not_le_of_gt hmse_lt hω
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Normalized trace limit of `empiricalAsympMSE`**: if $\widehat{\boldsymbol{\theta}}_N
\to^p \boldsymbol{\theta}_0$ and $\sqrt{N}(\widehat{\boldsymbol{\theta}}_N -
\boldsymbol{\theta}_{P,N}) \to^p \boldsymbol{0}$, then
$N \cdot \widehat{\mathrm{MSE}}(\beta) \to^p
\mathrm{Tr}(\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}_0))$. -/
theorem tendsto_measureReal_mul_empiricalAsympMSE_ge {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsFiniteMeasure (P N)]
    {θ_hat θ_P : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hhat : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖})
      atTop (𝓝 0))
    (hdiff : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖√(N : ℝ) • (θ_hat N ω - θ_P N ω)‖}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N ↦ (P N).real {ω | ε ≤
      |(N : ℝ) * empiricalAsympMSE plan β N (θ_hat N ω) (θ_P N ω) -
        (asympCov plan β θ₀).trace|}) atTop (𝓝 0) := by
  have htr_cont : ContinuousAt (fun θ ↦ (asympCov plan β θ).trace) θ₀ :=
    continuous_id.matrix_trace.continuousAt.comp (continuousAt_asympCov plan hk β hθ₀)
  have htr_prob := tendsto_measureReal_abs_sub_comp_of_continuousAt hhat htr_cont (half_pos hε)
  have hsq_prob := hdiff (√(ε / 2)) (Real.sqrt_pos.mpr (half_pos hε))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (by
    simpa only [add_zero] using hsq_prob.add htr_prob)
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN1).ne'
  have hsub : {ω | ε ≤ |(N : ℝ) * empiricalAsympMSE plan β N (θ_hat N ω) (θ_P N ω) -
      (asympCov plan β θ₀).trace|} ⊆
      {ω | √(ε / 2) ≤ ‖√(N : ℝ) • (θ_hat N ω - θ_P N ω)‖} ∪
      {ω | ε / 2 ≤ |(asympCov plan β (θ_hat N ω)).trace - (asympCov plan β θ₀).trace|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hlt
    have h1 : ‖√(N : ℝ) • (θ_hat N ω - θ_P N ω)‖ ^ 2 < ε / 2 := by
      have hsq := sq_lt_sq' (by linarith [norm_nonneg (√(N : ℝ) • (θ_hat N ω - θ_P N ω))]) hlt.1
      rwa [Real.sq_sqrt (half_pos hε).le] at hsq
    have hnorm_eq : (N : ℝ) * ‖θ_hat N ω - θ_P N ω‖ ^ 2 =
        ‖√(N : ℝ) • (θ_hat N ω - θ_P N ω)‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg N)]
    have heq : (N : ℝ) * empiricalAsympMSE plan β N (θ_hat N ω) (θ_P N ω) -
        (asympCov plan β θ₀).trace =
        (N : ℝ) * ‖θ_hat N ω - θ_P N ω‖ ^ 2 +
          ((asympCov plan β (θ_hat N ω)).trace - (asympCov plan β θ₀).trace) := by
      rw [empiricalAsympMSE_def, mul_add, mul_div_cancel₀ _ hN_ne]; ring
    have hlt_eps : |(N : ℝ) * empiricalAsympMSE plan β N (θ_hat N ω) (θ_P N ω) -
        (asympCov plan β θ₀).trace| < ε := by
      rw [heq]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_of_nonneg (by positivity), hnorm_eq]
      linarith [hlt.2]
    exact not_le_of_gt hlt_eps hω
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Asymptotic distribution at true pilot $\boldsymbol{\theta}_P = \boldsymbol{\theta}_0$**:
when $\sqrt{N}(\widehat{\boldsymbol{\theta}}_N - \boldsymbol{\theta}_0) \xrightarrow{d}
\boldsymbol{Z}$, we have $N \cdot \widehat{\mathrm{MSE}}(\beta) \xrightarrow{d}
\|\boldsymbol{Z}\|^2 + \mathrm{Tr}(\boldsymbol{\Sigma}_\beta(\boldsymbol{\theta}_0))$. -/
theorem tendstoInDistribution_mul_empiricalAsympMSE {k L : ℕ} (plan : StepStressPlan k L)
    (hk : 2 ≤ k) (β : ℝ) {θ₀ : EuclideanSpace ℝ (Fin 2)} (hθ₀ : 0 < θ₀ 0) {Ω : ℕ → Type*}
    [∀ N, MeasurableSpace (Ω N)] {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {θ_hat : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin 2)}
    (hθ_meas : ∀ N, AEMeasurable (θ_hat N) (P N)) {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hCLT : TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) • (θ_hat N ω - θ₀)) atTop Z P P') :
    TendstoInDistribution (fun (N : ℕ) ω ↦
      (N : ℝ) * empiricalAsympMSE plan β N (θ_hat N ω) θ₀)
      atTop (fun ω' ↦ ‖Z ω'‖ ^ 2 + (asympCov plan β θ₀).trace) P P' := by
  let tr₀ : ℝ := (asympCov plan β θ₀).trace
  have hsq : TendstoInDistribution (fun (N : ℕ) ω ↦ ‖√(N : ℝ) • (θ_hat N ω - θ₀)‖ ^ 2)
      atTop (fun ω' ↦ ‖Z ω'‖ ^ 2) P P' :=
    hCLT.continuous_comp (continuous_norm.pow 2)
  have hshift : TendstoInDistribution
      (fun (N : ℕ) ω ↦ ‖√(N : ℝ) • (θ_hat N ω - θ₀)‖ ^ 2 + tr₀)
      atTop (fun ω' ↦ ‖Z ω'‖ ^ 2 + tr₀) P P' :=
    hsq.continuous_comp (continuous_id.add continuous_const)
  have htr_meas : Measurable (fun θ ↦ (asympCov plan β θ).trace) :=
    Finset.measurable_sum _ fun r _ ↦ Matrix.measurable_apply.comp (measurable_asympCov plan β)
  have hmeas (N : ℕ) : AEMeasurable
      (fun ω ↦ (N : ℝ) * empiricalAsympMSE plan β N (θ_hat N ω) θ₀) (P N) := by
    have h1 : AEMeasurable (fun ω ↦ ‖θ_hat N ω - θ₀‖ ^ 2 +
        (asympCov plan β (θ_hat N ω)).trace / (N : ℝ)) (P N) :=
      (((hθ_meas N).sub_const θ₀).norm.pow_const 2).add
        ((htr_meas.comp_aemeasurable (hθ_meas N)).div_const (N : ℝ))
    exact (h1.const_mul (N : ℝ)).congr (Eventually.of_forall fun ω ↦ by
      simp [empiricalAsympMSE_def])
  have hcons : ∀ δ : ℝ, 0 < δ → Tendsto (fun N ↦ (P N).real {ω | δ ≤ ‖θ_hat N ω - θ₀‖})
      atTop (𝓝 0) :=
    fun _ hδ ↦ tendsto_measureReal_norm_sub_ge_of_sqrt_clt hCLT hδ
  have htr_cont : ContinuousAt (fun θ ↦ (asympCov plan β θ).trace) θ₀ :=
    continuous_id.matrix_trace.continuousAt.comp (continuousAt_asympCov plan hk β hθ₀)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hshift hmeas fun ε hε ↦ ?_
  have htr_prob := tendsto_measureReal_abs_sub_comp_of_continuousAt hcons htr_cont hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ htr_prob
  filter_upwards [eventually_ge_atTop 1] with N hN1
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN1).ne'
  refine measureReal_mono fun ω hω ↦ ?_
  have heq : (N : ℝ) * empiricalAsympMSE plan β N (θ_hat N ω) θ₀ =
      ‖√(N : ℝ) • (θ_hat N ω - θ₀)‖ ^ 2 + (asympCov plan β (θ_hat N ω)).trace := by
    rw [empiricalAsympMSE_def, mul_add, mul_div_cancel₀ _ hN_ne, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  simpa only [Set.mem_ofPred_eq, heq, Real.dist_eq, add_sub_add_left_eq_sub] using hω

end EmpiricalMSE

end

end Papers.arxiv_2204_11560
