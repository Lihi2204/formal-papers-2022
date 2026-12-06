module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary M. Pisano, "Conjugate Bayesian
   analysis of compound-symmetric Gaussian models", arXiv:2212.13612 (v1),
   https://arxiv.org/abs/2212.13612. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13612.MatrixPrelims
public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Random-Intercept Hypothesis Test and EM Algorithm for Compound-Symmetric Models

Formalizes Section 5 and Appendix D of `arXiv:2212.13612v1`: the conditional versus marginal
parameterizations of the two-level random-intercept model, the positive-definiteness cone domain
for $\sigma_\mu$, the hypothesis test $H_0 : \sigma_\mu \le 0$ versus $H_a : \sigma_\mu > 0$,
block-diagonal half-precision entries, complete-data augmentation to length $d_{\max}$, the
repaired conditional Gaussian distribution $\mathbf{Y}_{\cdot j} \mid \mathbf{X}_{\cdot j} =
\mathbf{x}_{\cdot j}$, the E-step conditional moments, and the repaired M-step maximum
likelihood updates.

## Main declarations

* **Parameterization & hypothesis test (Section 5)**: `randomInterceptCorr`,
  `randomInterceptToCsCov`, `csCovToRandomIntercept`, `randomIntercept_mem_csCone_iff`,
  `riNullHypothesis`, `riAltHypothesis`, `riNullHypothesis_iff_snd_nonpos`, `riBlockCov`,
  `riMarginalCov`, `riMarginalCov_posDef`, `csCovToHalfPrec_block_entries`,
  `csCovToHalfPrec_equal_blocks`.
* **Complete-data augmentation & conditional law (Section 5 & Appendix D)**: `completeGroupMean`,
  `completeGroupCov`, `completeGroupCov_posDef`, `map_inl_multivariateGaussian_completeGroup`,
  `latentObsMean`, `latentObsCov`, `riCondMeanScalar`, `riCondCovMat`,
  `gaussianCondMean_completeGroup_eq`, `gaussianCondCov_completeGroup_eq`,
  `condDistrib_latent_given_obs`.
* **EM algorithm E-step & M-step (Appendix D)**: `completeSuffStatMu`, `completeSuffStatSigma`,
  `riEStepMean`, `riEStepSecondMomentDiag`, `riEStepSecondMomentOffDiag`,
  `riEStep_secondMoment_eq_condCov_add_mean_sq`, `riEStep_expectation_eq`, `riMStepMu`,
  `riMStepSigma1`, `riMStepSigma2`, `riExpectedLogLik`, `riExpectedLogLik_eq_sum_log_pdf`,
  `riMStep_mem_csCone`, `riMStep_stationary`, `riMStep_logLik_maximizer`.

## Source correspondence

* `main.tex` (`arXiv:2212.13612v1`):
  * Section 5 (lines 493--531):
    `randomInterceptCorr`, `randomInterceptToCsCov`, `randomIntercept_mem_csCone_iff`,
    `riNullHypothesis`, `riAltHypothesis`, `riBlockCov`, `riMarginalCov`,
    `csCovToHalfPrec_block_entries`, `csCovToHalfPrec_equal_blocks`.
  * Section 5 & Appendix D (Eq. (D.1),
    lines 533--550 and 1106--1130): `completeGroupMean`, `completeGroupCov`,
    `riCondMeanScalar`, `riCondCovMat`, `gaussianCondMean_completeGroup_eq`,
    `gaussianCondCov_completeGroup_eq`, `condDistrib_latent_given_obs`.
  * Appendix D (lines 1114--1149): `completeSuffStatMu`,
    `completeSuffStatSigma`, `riEStepMean`, `riEStepSecondMomentDiag`,
    `riEStepSecondMomentOffDiag`, `riMStepMu`, `riMStepSigma1`, `riMStepSigma2`,
    `riExpectedLogLik`, `riMStep_stationary`, `riMStep_logLik_maximizer`.

## Formalization Notes

* Line 515 states that the marginal model allows $\sigma_\mu \in (-\sigma_\epsilon / d_{\max}, 0]$
  when contrasting with the conditional regime $\sigma_\mu > 0$; across both hypotheses
  $H_0 \cup H_a$, positive definiteness on $\mathcal{C}_{d_{\max}}$ holds on the entire half-line
  $\sigma_\mu > -\sigma_\epsilon / d_{\max}$.
* Lines 549 and 1129 state incorrect off-diagonal coefficients for $\boldsymbol\Sigma_j^*$
  (respectively $\sigma_2 (\sigma_1^2 - 2\sigma_1\sigma_2 - \sigma_2^2(d_j - 1)) /
  ((\sigma_1 - \sigma_2)(\sigma_1 + (d_j - 1)\sigma_2))$ and $\sigma_2 / (\sigma_1 +
  (d_j - 1)\sigma_2)$), and lines 1139--1140 propagate this to $(Y_j^2)^*$ and $(Y_j Y_j')^*$.
  The exact Schur complement `riCondCovMat` has off-diagonal coefficient
  $\sigma_2^*(\sigma_1^* - \sigma_2^*) / (\sigma_1^* + (d_j - 1)\sigma_2^*)$.
* Lines 1146--1147 divide by $J - 1$ instead of $J$ in $\hat\sigma_1$ and $\hat\sigma_2$; the
  true Gaussian M-step maximizers `riMStepSigma1` and `riMStepSigma2` divide by $J$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2212_13612

/-! ### 1. Random-Intercept Parameterization and Hypothesis Test -/

section RandomInterceptParameterization

/-- Common pairwise intraclass correlation $\rho = \frac{\sigma_\mu}{\sigma_\mu + \sigma_\epsilon}$
within each group of a two-level random-intercept model (`main.tex` line 501). -/
def randomInterceptCorr (σ_ε σ_μ : ℝ) : ℝ :=
  σ_μ / (σ_μ + σ_ε)

/-- Definitional unfolding of `randomInterceptCorr`. -/
theorem randomInterceptCorr_def (σ_ε σ_μ : ℝ) :
    randomInterceptCorr σ_ε σ_μ = σ_μ / (σ_μ + σ_ε) := by rfl

/-- Evaluation of `randomInterceptCorr`. -/
@[simp, grind =]
theorem randomInterceptCorr_apply (σ_ε σ_μ : ℝ) :
    randomInterceptCorr σ_ε σ_μ = σ_μ / (σ_μ + σ_ε) := by rfl

/-- Under positive variance components `0 < σ_ε` and `0 < σ_μ`, the intraclass correlation lies
strictly in `(0, 1)`. -/
theorem randomInterceptCorr_mem_Ioo {σ_ε σ_μ : ℝ} (hε : 0 < σ_ε) (hμ : 0 < σ_μ) :
    randomInterceptCorr σ_ε σ_μ ∈ Ioo (0 : ℝ) 1 := by
  rw [mem_Ioo, randomInterceptCorr_apply]
  exact ⟨div_pos hμ (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- Mapping $(\sigma_\epsilon, \sigma_\mu) \mapsto (\sigma_1, \sigma_2) =
(\sigma_\epsilon + \sigma_\mu, \sigma_\mu)$ from random-intercept variance components to
compound-symmetric covariance entries (`main.tex` line 522). -/
def randomInterceptToCsCov (σ_ε σ_μ : ℝ) : ℝ × ℝ :=
  (σ_ε + σ_μ, σ_μ)

/-- Definitional unfolding of `randomInterceptToCsCov`. -/
theorem randomInterceptToCsCov_def (σ_ε σ_μ : ℝ) :
    randomInterceptToCsCov σ_ε σ_μ = (σ_ε + σ_μ, σ_μ) := by rfl

/-- Evaluation of `randomInterceptToCsCov`. -/
@[simp, grind =]
theorem randomInterceptToCsCov_apply (σ_ε σ_μ : ℝ) :
    randomInterceptToCsCov σ_ε σ_μ = (σ_ε + σ_μ, σ_μ) := by rfl

/-- Inverse map $(\sigma_1, \sigma_2) \mapsto (\sigma_\epsilon, \sigma_\mu) =
(\sigma_1 - \sigma_2, \sigma_2)$ recovering the random-intercept variance parameters. -/
def csCovToRandomIntercept (σ₁ σ₂ : ℝ) : ℝ × ℝ :=
  (σ₁ - σ₂, σ₂)

/-- Definitional unfolding of `csCovToRandomIntercept`. -/
theorem csCovToRandomIntercept_def (σ₁ σ₂ : ℝ) :
    csCovToRandomIntercept σ₁ σ₂ = (σ₁ - σ₂, σ₂) := by rfl

/-- Evaluation of `csCovToRandomIntercept`. -/
@[simp, grind =]
theorem csCovToRandomIntercept_apply (σ₁ σ₂ : ℝ) :
    csCovToRandomIntercept σ₁ σ₂ = (σ₁ - σ₂, σ₂) := by rfl

/-- Left inverse identity `csCovToRandomIntercept (randomInterceptToCsCov σ_ε σ_μ) = (σ_ε, σ_μ)`. -/
theorem csCovToRandomIntercept_randomInterceptToCsCov (σ_ε σ_μ : ℝ) :
    csCovToRandomIntercept (randomInterceptToCsCov σ_ε σ_μ).1 (randomInterceptToCsCov σ_ε σ_μ).2 =
      (σ_ε, σ_μ) := by
  ext <;> simp

/-- Right inverse identity `randomInterceptToCsCov (csCovToRandomIntercept σ₁ σ₂) = (σ₁, σ₂)`. -/
theorem randomInterceptToCsCov_csCovToRandomIntercept (σ₁ σ₂ : ℝ) :
    randomInterceptToCsCov (csCovToRandomIntercept σ₁ σ₂).1 (csCovToRandomIntercept σ₁ σ₂).2 =
      (σ₁, σ₂) := by
  ext <;> simp

/-- The rectangle second coordinate `σ₂ / σ₁` under `randomInterceptToCsCov σ_ε σ_μ` equals the
intraclass correlation `randomInterceptCorr σ_ε σ_μ`. -/
theorem csConeToRect_snd_randomInterceptToCsCov (σ_ε σ_μ : ℝ) :
    (csConeToRect (randomInterceptToCsCov σ_ε σ_μ)).2 = randomInterceptCorr σ_ε σ_μ := by
  simp [add_comm]

/-- Monotonicity of compound-symmetric cones: if `2 ≤ d₁ ≤ d₂`, then
`csCone d₂ ⊆ csCone d₁`. -/
theorem csCone_anti {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hle : d₁ ≤ d₂) {p : ℝ × ℝ}
    (hp : p ∈ csCone d₂) : p ∈ csCone d₁ := by
  have hd₂ : 2 ≤ d₂ := le_trans hd₁ hle
  obtain ⟨hsub, hsum₂⟩ := (mem_csCone_iff_sub_pos hd₂ p).mp hp
  rw [mem_csCone_iff_sub_pos hd₁]
  refine ⟨hsub, ?_⟩
  have hcast : (d₁ : ℝ) ≤ (d₂ : ℝ) := Nat.cast_le.mpr hle
  have hba : p.2 ≤ p.1 := (sub_pos.mp hsub).le
  have h1 : (0 : ℝ) < (d₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₁ : ℝ) := Nat.ofNat_le_cast.mpr hd₁
    linarith
  have h2 : (0 : ℝ) < (d₂ : ℝ) - 1 := by linarith
  by_cases hp2 : 0 ≤ p.2
  · nlinarith
  · push Not at hp2
    have hmul : ((d₂ : ℝ) - 1) * p.2 ≤ ((d₁ : ℝ) - 1) * p.2 :=
      mul_le_mul_of_nonpos_right (by linarith) hp2.le
    linarith

/-- For `1 ≤ d_j ≤ d_max` and `(σ₁, σ₂) ∈ csCone d_max`, the eigenvalue `σ₁ + (d_j - 1) * σ₂`
is strictly positive (covering both `d_j = 1` and `2 ≤ d_j`). -/
theorem csCone_sum_sub_one_pos {d_j d_max : ℕ} (_hd : 2 ≤ d_max) (hdj1 : 1 ≤ d_j)
    (hdj : d_j ≤ d_max) {σ₁ σ₂ : ℝ} (hσ : (σ₁, σ₂) ∈ csCone d_max) :
    0 < σ₁ + ((d_j : ℝ) - 1) * σ₂ := by
  rcases eq_or_lt_of_le hdj1 with rfl | hgt
  · obtain ⟨h1, _, _⟩ := (mem_csCone_iff d_max (σ₁, σ₂)).mp hσ
    simpa using h1
  · have hdj2 : 2 ≤ d_j := hgt
    exact ((mem_csCone_iff_sub_pos hdj2 (σ₁, σ₂)).mp (csCone_anti hdj2 hdj hσ)).2

/-- **Cone membership criterion for random-intercept variance components** (`main.tex` line 515):
for `2 ≤ d_max` and `0 < σ_ε`, `(σ_ε + σ_μ, σ_μ) ∈ csCone d_max ↔ -σ_ε / d_max < σ_μ`. -/
theorem randomIntercept_mem_csCone_iff {d_max : ℕ} (hd : 2 ≤ d_max) {σ_ε : ℝ} (hε : 0 < σ_ε)
    (σ_μ : ℝ) :
    randomInterceptToCsCov σ_ε σ_μ ∈ csCone d_max ↔ -σ_ε / (d_max : ℝ) < σ_μ := by
  have hd0 : (0 : ℝ) < (d_max : ℝ) := by positivity
  rw [mem_csCone_iff_sub_pos hd, randomInterceptToCsCov_apply]
  have hsub : (σ_ε + σ_μ) - σ_μ = σ_ε := by ring
  have hsum : (σ_ε + σ_μ) + ((d_max : ℝ) - 1) * σ_μ = σ_ε + (d_max : ℝ) * σ_μ := by ring
  rw [hsub, hsum, and_iff_right hε, div_lt_iff₀ hd0]
  constructor <;> intro h <;> linarith

/-- Under `0 < σ_ε` and `0 < σ_μ` (the conditional random-intercept regime),
`randomInterceptToCsCov σ_ε σ_μ ∈ csCone d_max` for all `2 ≤ d_max`. -/
theorem randomIntercept_mem_csCone_of_pos {d_max : ℕ} (hd : 2 ≤ d_max) {σ_ε σ_μ : ℝ}
    (hε : 0 < σ_ε) (hμ : 0 < σ_μ) :
    randomInterceptToCsCov σ_ε σ_μ ∈ csCone d_max := by
  rw [randomIntercept_mem_csCone_iff hd hε]
  have hd0 : (0 : ℝ) < (d_max : ℝ) := by positivity
  have hneg : -σ_ε / (d_max : ℝ) < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hε) hd0
  linarith

/-- Comparison of lower endpoints: when `2 ≤ d_max` and `0 < σ_ε`,
`-σ_ε / (d_max - 1) < -σ_ε / d_max`, so `-σ_ε / d_max < σ_μ` implies
`-σ_ε / (d_max - 1) < σ_μ`. -/
theorem neg_div_sub_one_lt_neg_div {d_max : ℕ} (hd : 2 ≤ d_max) {σ_ε : ℝ} (hε : 0 < σ_ε) :
    -σ_ε / ((d_max : ℝ) - 1) < -σ_ε / (d_max : ℝ) := by
  have hd2 : (2 : ℝ) ≤ (d_max : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd1 : (0 : ℝ) < (d_max : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) < (d_max : ℝ) := by linarith
  rw [div_lt_div_iff₀ hd1 hd0]
  nlinarith

/-- On the half-open interval `(-σ_ε / d_max, 0]` (`main.tex` line 515), the marginal model
covariance lies in `csCone d_max`. -/
theorem randomIntercept_mem_csCone_of_mem_Ioc {d_max : ℕ} (hd : 2 ≤ d_max) {σ_ε σ_μ : ℝ}
    (hε : 0 < σ_ε) (hμ : σ_μ ∈ Ioc (-σ_ε / (d_max : ℝ)) 0) :
    randomInterceptToCsCov σ_ε σ_μ ∈ csCone d_max :=
  (randomIntercept_mem_csCone_iff hd hε σ_μ).mpr hμ.1

/-- Null hypothesis $H_0 : \sigma_\mu \le 0$ testing whether the random-intercept variance
component is non-positive (`main.tex` line 517). -/
def riNullHypothesis (σ_μ : ℝ) : Prop :=
  σ_μ ≤ 0

/-- Definitional unfolding of `riNullHypothesis`. -/
theorem riNullHypothesis_def (σ_μ : ℝ) : riNullHypothesis σ_μ ↔ σ_μ ≤ 0 := by rfl

/-- Characterization of `riNullHypothesis`. -/
@[simp, grind =]
theorem riNullHypothesis_iff (σ_μ : ℝ) : riNullHypothesis σ_μ ↔ σ_μ ≤ 0 := by rfl

/-- Alternative hypothesis $H_a : \sigma_\mu > 0$ testing positivity of the common within-group
correlation (`main.tex` line 518). -/
def riAltHypothesis (σ_μ : ℝ) : Prop :=
  0 < σ_μ

/-- Definitional unfolding of `riAltHypothesis`. -/
theorem riAltHypothesis_def (σ_μ : ℝ) : riAltHypothesis σ_μ ↔ 0 < σ_μ := by rfl

/-- Characterization of `riAltHypothesis`. -/
@[simp, grind =]
theorem riAltHypothesis_iff (σ_μ : ℝ) : riAltHypothesis σ_μ ↔ 0 < σ_μ := by rfl

/-- Dichotomy between `riNullHypothesis` and `riAltHypothesis`. -/
theorem riNullHypothesis_iff_not_riAltHypothesis (σ_μ : ℝ) :
    riNullHypothesis σ_μ ↔ ¬ riAltHypothesis σ_μ :=
  not_lt.symm

/-- In the marginal parameterization `(σ₁, σ₂) = randomInterceptToCsCov σ_ε σ_μ`,
$H_0 : \sigma_\mu \le 0 \iff \sigma_2 \le 0$ and $H_a : \sigma_\mu > 0 \iff \sigma_2 > 0$. -/
theorem riNullHypothesis_iff_snd_nonpos (σ_ε σ_μ : ℝ) :
    (riNullHypothesis σ_μ ↔ (randomInterceptToCsCov σ_ε σ_μ).2 ≤ 0) ∧
      (riAltHypothesis σ_μ ↔ 0 < (randomInterceptToCsCov σ_ε σ_μ).2) := by
  simp

/-- Single-group marginal covariance block
$\sigma_\epsilon \mathbf{I}_{d_j} + \sigma_\mu \mathbf{1}_{d_j}\mathbf{1}_{d_j}^\top =
\mathrm{csMatrix}(d_j, \sigma_\epsilon + \sigma_\mu, \sigma_\mu)$ (`main.tex` line 513). -/
def riBlockCov (d_j : ℕ) (σ_ε σ_μ : ℝ) : Matrix (Fin d_j) (Fin d_j) ℝ :=
  csMatrix d_j (σ_ε + σ_μ) σ_μ

/-- Definitional unfolding of `riBlockCov`. -/
theorem riBlockCov_def (d_j : ℕ) (σ_ε σ_μ : ℝ) :
    riBlockCov d_j σ_ε σ_μ = csMatrix d_j (σ_ε + σ_μ) σ_μ := by rfl

/-- Entry evaluation of `riBlockCov`. -/
@[simp, grind =]
theorem riBlockCov_apply (d_j : ℕ) (σ_ε σ_μ : ℝ) (i k : Fin d_j) :
    riBlockCov d_j σ_ε σ_μ i k = if i = k then σ_ε + σ_μ else σ_μ := by
  rw [riBlockCov_def, csMatrix_apply]

/-- Decomposition $\sigma_\epsilon \mathbf{I}_{d_j} + \sigma_\mu \mathbf{1}_{d_j}
\mathbf{1}_{d_j}^\top$ of `riBlockCov`. -/
theorem riBlockCov_eq_sub_add_allOnes (d_j : ℕ) (σ_ε σ_μ : ℝ) :
    riBlockCov d_j σ_ε σ_μ =
      σ_ε • (1 : Matrix (Fin d_j) (Fin d_j) ℝ) + σ_μ • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  rw [riBlockCov_def, csMatrix_eq_sub_add_allOnes]
  ring_nf

/-- Block-diagonal marginal covariance matrix $\boldsymbol\Sigma^* = \bigoplus_{j=1}^J
(\sigma_\epsilon \mathbf{I}_{d_j} + \sigma_\mu \mathbf{1}_{d_j}\mathbf{1}_{d_j}^\top)$
(`main.tex` line 513). -/
def riMarginalCov {J : ℕ} (d : Fin J → ℕ) (σ_ε σ_μ : ℝ) :
    Matrix (Σ j : Fin J, Fin (d j)) (Σ j : Fin J, Fin (d j)) ℝ :=
  Matrix.of fun a b ↦ if h : a.1 = b.1 then riBlockCov (d a.1) σ_ε σ_μ a.2 (h ▸ b.2) else 0

/-- Definitional unfolding of `riMarginalCov`. -/
theorem riMarginalCov_def {J : ℕ} (d : Fin J → ℕ) (σ_ε σ_μ : ℝ) :
    riMarginalCov d σ_ε σ_μ =
      Matrix.of fun a b : Σ j : Fin J, Fin (d j) ↦
        if h : a.1 = b.1 then riBlockCov (d a.1) σ_ε σ_μ a.2 (h ▸ b.2) else 0 := by rfl

/-- Entry evaluation of `riMarginalCov`. -/
@[simp, grind =]
theorem riMarginalCov_apply {J : ℕ} (d : Fin J → ℕ) (σ_ε σ_μ : ℝ)
    (a b : Σ j : Fin J, Fin (d j)) :
    riMarginalCov d σ_ε σ_μ a b =
      if h : a.1 = b.1 then riBlockCov (d a.1) σ_ε σ_μ a.2 (h ▸ b.2) else 0 := by rfl

/-- Positive definiteness of each block `riBlockCov d_j σ_ε σ_μ` when `1 ≤ d_j ≤ d_max`,
`0 < σ_ε`, and `-σ_ε / d_max < σ_μ`. -/
theorem riBlockCov_posDef {d_j d_max : ℕ} (hdj : 1 ≤ d_j) (hle : d_j ≤ d_max)
    {σ_ε σ_μ : ℝ} (hε : 0 < σ_ε) (hμ : -σ_ε / (d_max : ℝ) < σ_μ) :
    (riBlockCov d_j σ_ε σ_μ).PosDef := by
  by_cases h2 : 2 ≤ d_j
  · have hd : 2 ≤ d_max := le_trans h2 hle
    have hcone_max : randomInterceptToCsCov σ_ε σ_μ ∈ csCone d_max :=
      (randomIntercept_mem_csCone_iff hd hε σ_μ).mpr hμ
    have hcone_j : (σ_ε + σ_μ, σ_μ) ∈ csCone d_j :=
      csCone_anti h2 hle hcone_max
    rw [riBlockCov_def]
    exact (csMatrix_posDef_iff h2 (σ_ε + σ_μ) σ_μ).mpr hcone_j
  · have hd1 : d_j = 1 := by omega
    subst hd1
    have hdmax1 : (1 : ℝ) ≤ (d_max : ℝ) := by exact_mod_cast hle
    have hdiv_le : σ_ε / (d_max : ℝ) ≤ σ_ε := div_le_self hε.le hdmax1
    have hneg_div : -σ_ε / (d_max : ℝ) = -(σ_ε / (d_max : ℝ)) := neg_div _ _
    have hpos : 0 < σ_ε + σ_μ := by linarith
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i k
      simp [riBlockCov_apply, eq_comm]
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (funext fun i ↦ by fin_cases i; exact h)
      have hquad : x ⬝ᵥ (riBlockCov 1 σ_ε σ_μ *ᵥ x) = (σ_ε + σ_μ) * x 0 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, riBlockCov_apply]
        ring
      simp only [star_trivial]
      rw [hquad]
      exact mul_pos hpos (sq_pos_of_ne_zero hx0)

/-- Positive definiteness of the block-diagonal marginal covariance `riMarginalCov d σ_ε σ_μ`
when every block size satisfies `1 ≤ d j ≤ d_max`, `0 < σ_ε`, and `-σ_ε / d_max < σ_μ`. -/
theorem riMarginalCov_posDef {J d_max : ℕ} {d : Fin J → ℕ}
    (hdj : ∀ j : Fin J, 1 ≤ d j) (hle : ∀ j : Fin J, d j ≤ d_max)
    {σ_ε σ_μ : ℝ} (hε : 0 < σ_ε) (hμ : -σ_ε / (d_max : ℝ) < σ_μ) :
    (riMarginalCov d σ_ε σ_μ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext ⟨j₁, i₁⟩ ⟨j₂, i₂⟩
    simp only [Matrix.conjTranspose_apply, riMarginalCov_apply, star_trivial]
    by_cases h : j₁ = j₂
    · subst h
      simp only [↓reduceDIte, riBlockCov_apply, eq_comm]
    · have h' : ¬ j₂ = j₁ := fun h2 ↦ h h2.symm
      simp [h, h']
  · simp only [star_trivial]
    have hquad : x ⬝ᵥ (riMarginalCov d σ_ε σ_μ *ᵥ x) =
        ∑ j : Fin J, (fun i : Fin (d j) ↦ x ⟨j, i⟩) ⬝ᵥ
          (riBlockCov (d j) σ_ε σ_μ *ᵥ fun i : Fin (d j) ↦ x ⟨j, i⟩) := by
      simp only [dotProduct, Matrix.mulVec, riMarginalCov_apply]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      rw [Fintype.sum_sigma, Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        have hne : ¬ j = j' := fun h ↦ hj' h.symm
        simp [hne]
      · intro hj_mem
        exact absurd (Finset.mem_univ j) hj_mem
    rw [hquad]
    obtain ⟨⟨j₀, i₀⟩, hne0⟩ := Function.ne_iff.mp hx
    have hslice_ne : (fun i : Fin (d j₀) ↦ x ⟨j₀, i⟩) ≠ 0 := fun h0 ↦
      hne0 (congrFun h0 i₀)
    refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    · have hposj := (riBlockCov_posDef (hdj j) (hle j) hε hμ).posSemidef
      simpa using hposj.dotProduct_mulVec_nonneg (fun i : Fin (d j) ↦ x ⟨j, i⟩)
    · have hpos0 := riBlockCov_posDef (hdj j₀) (hle j₀) hε hμ
      simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hpos0).2 hslice_ne

/-- Block half-precision entries (Eq. (5.1), `main.tex` lines 522--530):
for block size `d_j`, `(η_{1j}, η_{2j}) = csCovToHalfPrec d_j σ₁ σ₂` satisfies
`2 * η_{1j} = (σ₁ + (d_j - 2) * σ₂) / ((σ₁ - σ₂) * (σ₁ + (d_j - 1) * σ₂))` and
`2 * η_{2j} = -σ₂ / ((σ₁ - σ₂) * (σ₁ + (d_j - 1) * σ₂))`. -/
theorem csCovToHalfPrec_block_entries (d_j : ℕ) (σ₁ σ₂ : ℝ) :
    2 * (csCovToHalfPrec d_j σ₁ σ₂).1 =
        (σ₁ + ((d_j : ℝ) - 2) * σ₂) / ((σ₁ - σ₂) * (σ₁ + ((d_j : ℝ) - 1) * σ₂)) ∧
      2 * (csCovToHalfPrec d_j σ₁ σ₂).2 =
        -σ₂ / ((σ₁ - σ₂) * (σ₁ + ((d_j : ℝ) - 1) * σ₂)) := by
  simp only [csCovToHalfPrec_apply]
  have htwo : (2 : ℝ) ≠ 0 := two_ne_zero
  constructor
  · rw [← mul_div_assoc, show 2 * (σ₁ - σ₂) * (σ₁ + ((d_j : ℝ) - 1) * σ₂) =
        2 * ((σ₁ - σ₂) * (σ₁ + ((d_j : ℝ) - 1) * σ₂)) by ring,
      mul_div_mul_left _ _ htwo]
  · rw [← mul_div_assoc, show 2 * (σ₁ - σ₂) * (σ₁ + ((d_j : ℝ) - 1) * σ₂) =
        2 * ((σ₁ - σ₂) * (σ₁ + ((d_j : ℝ) - 1) * σ₂)) by ring,
      mul_div_mul_left _ _ htwo]

/-- Each block of the half-precision matrix $\boldsymbol{\mathcal{H}}^*$ satisfies
`csMatrix d_j (csCovToHalfPrec d_j σ₁ σ₂).1 (csCovToHalfPrec d_j σ₁ σ₂).2 =
(2 : ℝ)⁻¹ • (csMatrix d_j σ₁ σ₂)⁻¹` when `2 ≤ d_j` and `(σ₁, σ₂) ∈ csCone d_j`. -/
theorem csMatrix_csCovToHalfPrec_block_eq_half_inv {d_j : ℕ} (hdj : 2 ≤ d_j)
    {σ₁ σ₂ : ℝ} (hσ : (σ₁, σ₂) ∈ csCone d_j) :
    csMatrix d_j (csCovToHalfPrec d_j σ₁ σ₂).1 (csCovToHalfPrec d_j σ₁ σ₂).2 =
      (2 : ℝ)⁻¹ • (csMatrix d_j σ₁ σ₂)⁻¹ :=
  csMatrix_csCovToHalfPrec_eq_half_inv hdj hσ

/-- When all groups share a common size `d j = d₀` (`main.tex` line 531), all blocks share the
same half-precision pair `csCovToHalfPrec d₀ σ₁ σ₂`. -/
theorem csCovToHalfPrec_equal_blocks {J d₀ : ℕ} {d : Fin J → ℕ}
    (heq : ∀ j : Fin J, d j = d₀) (σ₁ σ₂ : ℝ) (j : Fin J) :
    csCovToHalfPrec (d j) σ₁ σ₂ = csCovToHalfPrec d₀ σ₁ σ₂ := by
  rw [heq j]

end RandomInterceptParameterization

/-! ### 2. Complete-Data Augmentation and Conditional Gaussian Distribution -/

section CompleteDataAndConditional

/-- Complete-data group mean vector $\mu \mathbf{1}_{d_{\max}}$ indexed by
`Fin d_j ⊕ Fin (d_max - d_j)` (`main.tex` lines 539 and 1112). -/
def completeGroupMean (d_j d_max : ℕ) (μ : ℝ) :
    EuclideanSpace ℝ (Fin d_j ⊕ Fin (d_max - d_j)) :=
  WithLp.toLp 2 fun _ ↦ μ

/-- Definitional unfolding of `completeGroupMean`. -/
theorem completeGroupMean_def (d_j d_max : ℕ) (μ : ℝ) :
    completeGroupMean d_j d_max μ = WithLp.toLp 2 fun _ ↦ μ := by rfl

/-- Coordinate evaluation of `completeGroupMean`. -/
@[simp, grind =]
theorem completeGroupMean_apply (d_j d_max : ℕ) (μ : ℝ)
    (i : Fin d_j ⊕ Fin (d_max - d_j)) :
    completeGroupMean d_j d_max μ i = μ := by rfl

/-- Complete-data group covariance matrix $(\sigma_1 - \sigma_2)\mathbf{I}_{d_{\max}} +
\sigma_2 \mathbf{1}_{d_{\max}}\mathbf{1}_{d_{\max}}^\top = \mathrm{compoundSymmetric}(\sigma_1,
\sigma_2)$ indexed by `Fin d_j ⊕ Fin (d_max - d_j)` (`main.tex` lines 539 and 1114). -/
def completeGroupCov (d_j d_max : ℕ) (σ₁ σ₂ : ℝ) :
    Matrix (Fin d_j ⊕ Fin (d_max - d_j)) (Fin d_j ⊕ Fin (d_max - d_j)) ℝ :=
  Matrix.compoundSymmetric σ₁ σ₂

/-- Definitional unfolding of `completeGroupCov`. -/
theorem completeGroupCov_def (d_j d_max : ℕ) (σ₁ σ₂ : ℝ) :
    completeGroupCov d_j d_max σ₁ σ₂ = Matrix.compoundSymmetric σ₁ σ₂ := by rfl

/-- Entry evaluation of `completeGroupCov`. -/
@[simp, grind =]
theorem completeGroupCov_apply (d_j d_max : ℕ) (σ₁ σ₂ : ℝ)
    (i k : Fin d_j ⊕ Fin (d_max - d_j)) :
    completeGroupCov d_j d_max σ₁ σ₂ i k = if i = k then σ₁ else σ₂ :=
  Matrix.compoundSymmetric_apply σ₁ σ₂ i k

/-- Positive definiteness of `completeGroupCov d_j d_max σ₁ σ₂` when `2 ≤ d_max`, `d_j ≤ d_max`,
and `(σ₁, σ₂) ∈ csCone d_max`. -/
theorem completeGroupCov_posDef {d_j d_max : ℕ} (hd : 2 ≤ d_max) (hle : d_j ≤ d_max)
    {σ₁ σ₂ : ℝ} (hσ : (σ₁, σ₂) ∈ csCone d_max) :
    (completeGroupCov d_j d_max σ₁ σ₂).PosDef := by
  have hcard : Fintype.card (Fin d_j ⊕ Fin (d_max - d_j)) = d_max := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [completeGroupCov_def, Matrix.posDef_compoundSymmetric_iff (by omega), hcard]
  exact (mem_csCone_iff d_max (σ₁, σ₂)).mp hσ

/-- Marginalizing `multivariateGaussian (completeGroupMean d_j d_max μ)
(completeGroupCov d_j d_max σ₁ σ₂)` onto the observed coordinates `Fin d_j` recovers
$\mathcal{N}(\mu \mathbf{1}_{d_j}, \boldsymbol\Sigma_j)$. -/
theorem map_inl_multivariateGaussian_completeGroup {d_j d_max : ℕ} (hd : 2 ≤ d_max)
    (hle : d_j ≤ d_max) (μ : ℝ) {σ₁ σ₂ : ℝ} (hσ : (σ₁, σ₂) ∈ csCone d_max) :
    (multivariateGaussian (completeGroupMean d_j d_max μ)
        (completeGroupCov d_j d_max σ₁ σ₂)).map
        (fun z ↦ WithLp.toLp 2 fun i : Fin d_j ↦ z (Sum.inl i)) =
      multivariateGaussian (WithLp.toLp 2 fun _ : Fin d_j ↦ μ)
        (csMatrix d_j σ₁ σ₂) := by
  have hS : (completeGroupCov d_j d_max σ₁ σ₂).PosSemidef :=
    (completeGroupCov_posDef hd hle hσ).posSemidef
  rw [TauCeti.Probability.map_comp_multivariateGaussian _ hS Sum.inl]
  congr 1
  ext i k
  simp [completeGroupCov_apply, csMatrix_apply]

/-- Complete-data group mean ordered as latent (`Fin (d_max - d_j)`) then observed
(`Fin d_j`), matching `TauCeti.Probability.condDistrib_multivariateGaussian`. -/
def latentObsMean (d_j d_max : ℕ) (μ : ℝ) :
    EuclideanSpace ℝ (Fin (d_max - d_j) ⊕ Fin d_j) :=
  WithLp.toLp 2 fun _ ↦ μ

/-- Definitional unfolding of `latentObsMean`. -/
theorem latentObsMean_def (d_j d_max : ℕ) (μ : ℝ) :
    latentObsMean d_j d_max μ = WithLp.toLp 2 fun _ ↦ μ := by rfl

/-- Coordinate evaluation of `latentObsMean`. -/
@[simp, grind =]
theorem latentObsMean_apply (d_j d_max : ℕ) (μ : ℝ)
    (i : Fin (d_max - d_j) ⊕ Fin d_j) :
    latentObsMean d_j d_max μ i = μ := by rfl

/-- Complete-data group covariance ordered as latent (`Fin (d_max - d_j)`) then observed
(`Fin d_j`). -/
def latentObsCov (d_j d_max : ℕ) (σ₁ σ₂ : ℝ) :
    Matrix (Fin (d_max - d_j) ⊕ Fin d_j) (Fin (d_max - d_j) ⊕ Fin d_j) ℝ :=
  Matrix.compoundSymmetric σ₁ σ₂

/-- Definitional unfolding of `latentObsCov`. -/
theorem latentObsCov_def (d_j d_max : ℕ) (σ₁ σ₂ : ℝ) :
    latentObsCov d_j d_max σ₁ σ₂ = Matrix.compoundSymmetric σ₁ σ₂ := by rfl

/-- Entry evaluation of `latentObsCov`. -/
@[simp, grind =]
theorem latentObsCov_apply (d_j d_max : ℕ) (σ₁ σ₂ : ℝ)
    (i k : Fin (d_max - d_j) ⊕ Fin d_j) :
    latentObsCov d_j d_max σ₁ σ₂ i k = if i = k then σ₁ else σ₂ :=
  Matrix.compoundSymmetric_apply σ₁ σ₂ i k

/-- Positive definiteness of `latentObsCov d_j d_max σ₁ σ₂` when `2 ≤ d_max`, `d_j ≤ d_max`,
and `(σ₁, σ₂) ∈ csCone d_max`. -/
theorem latentObsCov_posDef {d_j d_max : ℕ} (hd : 2 ≤ d_max) (hle : d_j ≤ d_max)
    {σ₁ σ₂ : ℝ} (hσ : (σ₁, σ₂) ∈ csCone d_max) :
    (latentObsCov d_j d_max σ₁ σ₂).PosDef := by
  have hcard : Fintype.card (Fin (d_max - d_j) ⊕ Fin d_j) = d_max := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [latentObsCov_def, Matrix.posDef_compoundSymmetric_iff (by omega), hcard]
  exact (mem_csCone_iff d_max (σ₁, σ₂)).mp hσ

/-- Conditional mean scalar $\mu_j^* = \frac{\mu^*(\sigma_1^* - \sigma_2^*) + \sigma_2^*
\sum_{i=1}^{d_j} x_{ij}}{\sigma_1^* + (d_j - 1)\sigma_2^*}$ for the latent block
$\mathbf{Y}_{\cdot j} \mid \mathbf{X}_{\cdot j} = \mathbf{x}_{\cdot j}$
(Eq. (D.2), `main.tex` lines 548 and 1128). -/
def riCondMeanScalar (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) : ℝ :=
  (μ_s * (σ₁_s - σ₂_s) + σ₂_s * ∑ i : Fin d_j, x_j i) /
    (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)

/-- Definitional unfolding of `riCondMeanScalar`. -/
theorem riCondMeanScalar_def (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) :
    riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j =
      (μ_s * (σ₁_s - σ₂_s) + σ₂_s * ∑ i : Fin d_j, x_j i) /
        (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) := by rfl

/-- Evaluation of `riCondMeanScalar`. -/
@[simp, grind =]
theorem riCondMeanScalar_apply (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) :
    riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j =
      (μ_s * (σ₁_s - σ₂_s) + σ₂_s * ∑ i : Fin d_j, x_j i) /
        (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) := by rfl

/-- Repaired conditional covariance matrix
$\boldsymbol\Sigma_j^* = (\sigma_1^* - \sigma_2^*)\mathbf{I}_{m_{\mathrm{rem}}} +
\frac{\sigma_2^*(\sigma_1^* - \sigma_2^*)}{\sigma_1^* + (d_j - 1)\sigma_2^*}
\mathbf{1}_{m_{\mathrm{rem}}}\mathbf{1}_{m_{\mathrm{rem}}}^\top$
(Eq. (D.2), repairing `main.tex` lines 549 and 1129). -/
def riCondCovMat (d_j m_rem : ℕ) (σ₁_s σ₂_s : ℝ) : Matrix (Fin m_rem) (Fin m_rem) ℝ :=
  let off := σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)
  Matrix.compoundSymmetric ((σ₁_s - σ₂_s) + off) off

/-- Definitional unfolding of `riCondCovMat`. -/
theorem riCondCovMat_def (d_j m_rem : ℕ) (σ₁_s σ₂_s : ℝ) :
    riCondCovMat d_j m_rem σ₁_s σ₂_s =
      let off := σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)
      Matrix.compoundSymmetric ((σ₁_s - σ₂_s) + off) off := by rfl

/-- Entry evaluation of `riCondCovMat`. -/
@[simp, grind =]
theorem riCondCovMat_apply (d_j m_rem : ℕ) (σ₁_s σ₂_s : ℝ) (i k : Fin m_rem) :
    riCondCovMat d_j m_rem σ₁_s σ₂_s i k =
      if i = k then
        (σ₁_s - σ₂_s) + σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)
      else
        σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) := by
  rw [riCondCovMat_def]
  exact Matrix.compoundSymmetric_apply _ _ i k

/-- Matrix expansion $(\sigma_1^* - \sigma_2^*)\mathbf{I}_{m_{\mathrm{rem}}} +
\frac{\sigma_2^*(\sigma_1^* - \sigma_2^*)}{\sigma_1^* + (d_j - 1)\sigma_2^*}
\mathbf{1}\mathbf{1}^\top$ of `riCondCovMat`. -/
theorem riCondCovMat_eq_sub_add_allOnes (d_j m_rem : ℕ) (σ₁_s σ₂_s : ℝ) :
    riCondCovMat d_j m_rem σ₁_s σ₂_s =
      (σ₁_s - σ₂_s) • (1 : Matrix (Fin m_rem) (Fin m_rem) ℝ) +
        (σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)) •
          Matrix.of fun _ _ ↦ (1 : ℝ) := by
  rw [riCondCovMat_def, Matrix.compoundSymmetric_def]
  ring_nf

private def riObsBlockInv (d_j : ℕ) (σ₁_s σ₂_s : ℝ) : Matrix (Fin d_j) (Fin d_j) ℝ :=
  Matrix.compoundSymmetric
    ((σ₁_s + ((d_j : ℝ) - 2) * σ₂_s) /
      ((σ₁_s - σ₂_s) * (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)))
    (-σ₂_s / ((σ₁_s - σ₂_s) * (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)))

private lemma submatrix_inr_latentObsCov_inv {d_j d_max : ℕ} {σ₁_s σ₂_s : ℝ}
    (hsub : σ₁_s - σ₂_s ≠ 0) (hsum : σ₁_s + ((d_j : ℝ) - 1) * σ₂_s ≠ 0) :
    ((latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inr Sum.inr)⁻¹ =
      riObsBlockInv d_j σ₁_s σ₂_s := by
  have hsubm : (latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inr Sum.inr =
      Matrix.compoundSymmetric (ι := Fin d_j) σ₁_s σ₂_s := by
    ext i k; simp [latentObsCov_apply]
  rw [hsubm, riObsBlockInv]
  simpa using Matrix.inv_compoundSymmetric (ι := Fin d_j) hsub (by simpa using hsum)

/-- **Exact conditional Gaussian mean** (Eq. (D.2), `main.tex` lines 548 and
1128): for `2 ≤ d_max`, `1 ≤ d_j ≤ d_max`, and `(σ₁_s, σ₂_s) ∈ csCone d_max`,
`EuclideanSpace.gaussianCondMean (latentObsMean d_j d_max μ_s) (latentObsCov d_j d_max σ₁_s σ₂_s)
x_j` is the constant vector `riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j`. -/
theorem gaussianCondMean_completeGroup_eq {d_j d_max : ℕ} (hd : 2 ≤ d_max)
    (hdj1 : 1 ≤ d_j) (hdj : d_j ≤ d_max) (μ_s : ℝ) {σ₁_s σ₂_s : ℝ}
    (hσ : (σ₁_s, σ₂_s) ∈ csCone d_max) (x_j : EuclideanSpace ℝ (Fin d_j)) :
    EuclideanSpace.gaussianCondMean (latentObsMean d_j d_max μ_s)
        (latentObsCov d_j d_max σ₁_s σ₂_s) x_j =
      WithLp.toLp 2 fun _ : Fin (d_max - d_j) ↦ riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j := by
  have hS : (latentObsCov d_j d_max σ₁_s σ₂_s).PosDef := latentObsCov_posDef hd hdj hσ
  have hS₂₂ : ((latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inr Sum.inr).PosDef :=
    hS.submatrix Sum.inr_injective
  have hsub : 0 < σ₁_s - σ₂_s := ((mem_csCone_iff_sub_pos hd (σ₁_s, σ₂_s)).mp hσ).1
  have hsum : 0 < σ₁_s + ((d_j : ℝ) - 1) * σ₂_s :=
    csCone_sum_sub_one_pos hd hdj1 hdj hσ
  rw [EuclideanSpace.gaussianCondMean_of_posDef _ hS₂₂,
    submatrix_inr_latentObsCov_inv (d_max := d_max) hsub.ne' hsum.ne']
  ext k
  have happly : (((latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inl Sum.inr *
      riObsBlockInv d_j σ₁_s σ₂_s).toEuclideanLin
      (x_j - (EuclideanSpace.sumEquivProd (latentObsMean d_j d_max μ_s)).2)).ofLp =
      Matrix.mulVec ((latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inl Sum.inr *
        riObsBlockInv d_j σ₁_s σ₂_s)
        (x_j - (EuclideanSpace.sumEquivProd (latentObsMean d_j d_max μ_s)).2).ofLp := by
    simpa only [Matrix.toLin'_apply] using
      Matrix.ofLp_toLpLin (p := 2) (q := 2)
        ((latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inl Sum.inr *
          riObsBlockInv d_j σ₁_s σ₂_s)
        (x_j - (EuclideanSpace.sumEquivProd (latentObsMean d_j d_max μ_s)).2)
  change ((EuclideanSpace.sumEquivProd (latentObsMean d_j d_max μ_s)).1).ofLp k +
    (((latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inl Sum.inr *
      riObsBlockInv d_j σ₁_s σ₂_s).toEuclideanLin
      (x_j - (EuclideanSpace.sumEquivProd (latentObsMean d_j d_max μ_s)).2)).ofLp k = _
  rw [happly, ← Matrix.mulVec_mulVec]
  have hrow : ∀ r : Fin d_j,
      (riObsBlockInv d_j σ₁_s σ₂_s *ᵥ
        (x_j - (EuclideanSpace.sumEquivProd (latentObsMean d_j d_max μ_s)).2).ofLp) r =
      ((σ₁_s + ((d_j : ℝ) - 2) * σ₂_s) /
          ((σ₁_s - σ₂_s) * (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)) -
        (-σ₂_s / ((σ₁_s - σ₂_s) * (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)))) * (x_j r - μ_s) +
      (-σ₂_s / ((σ₁_s - σ₂_s) * (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s))) *
        ∑ i : Fin d_j, (x_j i - μ_s) := by
    intro r
    rw [riObsBlockInv, Matrix.mulVec_compoundSymmetric]
    rfl
  have hS₁₂ : ∀ r : Fin d_j,
      (latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inl Sum.inr k r = σ₂_s := fun r ↦ by
    simp [latentObsCov_apply]
  have houter : (((latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inl Sum.inr) *ᵥ
      (riObsBlockInv d_j σ₁_s σ₂_s *ᵥ
        (x_j - (EuclideanSpace.sumEquivProd (latentObsMean d_j d_max μ_s)).2).ofLp)) k =
      ∑ r : Fin d_j, σ₂_s *
        (riObsBlockInv d_j σ₁_s σ₂_s *ᵥ
          (x_j - (EuclideanSpace.sumEquivProd (latentObsMean d_j d_max μ_s)).2).ofLp) r := by
    simp only [Matrix.mulVec, dotProduct, hS₁₂]
  rw [houter]
  simp_rw [hrow]
  rw [← Finset.mul_sum]
  have hcol : ∑ r : Fin d_j,
      (((σ₁_s + ((d_j : ℝ) - 2) * σ₂_s) /
          ((σ₁_s - σ₂_s) * (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)) -
        (-σ₂_s / ((σ₁_s - σ₂_s) * (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)))) * (x_j r - μ_s) +
      (-σ₂_s / ((σ₁_s - σ₂_s) * (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s))) *
        ∑ i : Fin d_j, (x_j i - μ_s)) =
      (∑ i : Fin d_j, (x_j i - μ_s)) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hsub.ne', hsum.ne']
    ring
  rw [hcol]
  have hm1 : ((EuclideanSpace.sumEquivProd (latentObsMean d_j d_max μ_s)).1).ofLp k = μ_s := rfl
  rw [hm1, riCondMeanScalar_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  apply mul_right_cancel₀ hsum.ne'
  rw [add_mul, mul_assoc σ₂_s, div_mul_cancel₀ _ hsum.ne', div_mul_cancel₀ _ hsum.ne']
  ring

/-- **Exact conditional Gaussian covariance (Schur complement)** (Eq. (D.2),
repairing `main.tex` lines 549 and 1129): for `2 ≤ d_max`, `1 ≤ d_j ≤ d_max`, and
`(σ₁_s, σ₂_s) ∈ csCone d_max`, `Matrix.gaussianCondCov (latentObsCov d_j d_max σ₁_s σ₂_s)`
equals `riCondCovMat d_j (d_max - d_j) σ₁_s σ₂_s`. -/
theorem gaussianCondCov_completeGroup_eq {d_j d_max : ℕ} (hd : 2 ≤ d_max)
    (hdj1 : 1 ≤ d_j) (hdj : d_j ≤ d_max) {σ₁_s σ₂_s : ℝ}
    (hσ : (σ₁_s, σ₂_s) ∈ csCone d_max) :
    Matrix.gaussianCondCov (latentObsCov d_j d_max σ₁_s σ₂_s) =
      riCondCovMat d_j (d_max - d_j) σ₁_s σ₂_s := by
  have hS : (latentObsCov d_j d_max σ₁_s σ₂_s).PosDef := latentObsCov_posDef hd hdj hσ
  have hS₂₂ : ((latentObsCov d_j d_max σ₁_s σ₂_s).submatrix Sum.inr Sum.inr).PosDef :=
    hS.submatrix Sum.inr_injective
  have hsub : 0 < σ₁_s - σ₂_s := ((mem_csCone_iff_sub_pos hd (σ₁_s, σ₂_s)).mp hσ).1
  have hsum : 0 < σ₁_s + ((d_j : ℝ) - 1) * σ₂_s :=
    csCone_sum_sub_one_pos hd hdj1 hdj hσ
  rw [Matrix.gaussianCondCov_of_posDef hS₂₂,
    submatrix_inr_latentObsCov_inv (d_max := d_max) hsub.ne' hsum.ne']
  ext i k
  simp only [Matrix.sub_apply, Matrix.mul_apply, latentObsCov_apply, Matrix.submatrix_apply,
    riCondCovMat_apply]
  have hsum_inv : ∑ a : Fin d_j, ∑ b : Fin d_j, riObsBlockInv d_j σ₁_s σ₂_s a b =
      (d_j : ℝ) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) := by
    rw [riObsBlockInv, Matrix.sum_compoundSymmetric, Fintype.card_fin]
    field_simp [hsub.ne', hsum.ne']
    ring
  have hquad : ∑ a : Fin d_j, ∑ b : Fin d_j, σ₂_s * riObsBlockInv d_j σ₁_s σ₂_s b a * σ₂_s =
      σ₂_s ^ 2 * ((d_j : ℝ) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s)) := by
    have hcomm : ∑ a : Fin d_j, ∑ b : Fin d_j, σ₂_s * riObsBlockInv d_j σ₁_s σ₂_s b a * σ₂_s =
        σ₂_s ^ 2 * ∑ a : Fin d_j, ∑ b : Fin d_j, riObsBlockInv d_j σ₁_s σ₂_s a b := by
      calc ∑ a : Fin d_j, ∑ b : Fin d_j, σ₂_s * riObsBlockInv d_j σ₁_s σ₂_s b a * σ₂_s
          = ∑ b : Fin d_j, ∑ a : Fin d_j, σ₂_s ^ 2 * riObsBlockInv d_j σ₁_s σ₂_s a b := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
              rw [riObsBlockInv, Matrix.compoundSymmetric_apply, Matrix.compoundSymmetric_apply]
              simp_rw [eq_comm (a := a) (b := b)]
              ring
        _ = σ₂_s ^ 2 * ∑ b : Fin d_j, ∑ a : Fin d_j, riObsBlockInv d_j σ₁_s σ₂_s a b := by
              simp_rw [← Finset.mul_sum]
        _ = σ₂_s ^ 2 * ∑ a : Fin d_j, ∑ b : Fin d_j, riObsBlockInv d_j σ₁_s σ₂_s a b :=
              congrArg (σ₂_s ^ 2 * ·) Finset.sum_comm
    rw [hcomm, hsum_inv]
  have hsim1 : (if Sum.inl i = (Sum.inl k : Fin (d_max - d_j) ⊕ Fin d_j) then σ₁_s else σ₂_s) =
      if i = k then σ₁_s else σ₂_s := by simp
  have hsim2 : ∀ a : Fin d_j,
      (if (Sum.inr a : Fin (d_max - d_j) ⊕ Fin d_j) = Sum.inl k then σ₁_s else σ₂_s) = σ₂_s :=
    fun _ ↦ rfl
  have hsim3 : ∀ x_1 : Fin d_j,
      (if (Sum.inl i : Fin (d_max - d_j) ⊕ Fin d_j) = Sum.inr x_1 then σ₁_s else σ₂_s) = σ₂_s :=
    fun _ ↦ rfl
  simp_rw [hsim1, hsim2, hsim3, Finset.sum_mul]
  rw [hquad]
  split_ifs with hik
  · apply mul_right_cancel₀ hsum.ne'
    rw [sub_mul, add_mul, mul_assoc (σ₂_s ^ 2), div_mul_cancel₀ _ hsum.ne',
      div_mul_cancel₀ _ hsum.ne']
    ring
  · apply mul_right_cancel₀ hsum.ne'
    rw [sub_mul, mul_assoc (σ₂_s ^ 2), div_mul_cancel₀ _ hsum.ne', div_mul_cancel₀ _ hsum.ne']
    ring

/-- **Regular conditional distribution of the latent coordinates** (Eq. (D.2),
`main.tex` lines 544 and 1124): if $Z = (\mathbf{Y}_{\cdot j}, \mathbf{X}_{\cdot j})$ has
joint law $\mathcal{N}(\mu^* \mathbf{1}_{d_{\max}}, \boldsymbol\Sigma^*)$, then
$\mathbf{Y}_{\cdot j} \mid \mathbf{X}_{\cdot j} = \mathbf{x}_{\cdot j} \sim
\mathcal{N}(\mu_j^* \mathbf{1}_{d_{\max} - d_j}, \boldsymbol\Sigma_j^*)$ almost surely. -/
theorem condDistrib_latent_given_obs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {d_j d_max : ℕ} (hd : 2 ≤ d_max) (hdj1 : 1 ≤ d_j) (hdj : d_j ≤ d_max)
    (μ_s : ℝ) {σ₁_s σ₂_s : ℝ} (hσ : (σ₁_s, σ₂_s) ∈ csCone d_max)
    (Z : Ω → EuclideanSpace ℝ (Fin (d_max - d_j) ⊕ Fin d_j))
    (hZ : HasLaw Z (multivariateGaussian
      (latentObsMean d_j d_max μ_s) (latentObsCov d_j d_max σ₁_s σ₂_s)) P) :
    ProbabilityTheory.condDistrib (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).1)
        (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2) P =ᵐ[
      P.map (fun ω ↦ (EuclideanSpace.sumEquivProd (Z ω)).2)]
      fun x_j ↦ multivariateGaussian
        (WithLp.toLp 2 fun _ : Fin (d_max - d_j) ↦ riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j)
        (riCondCovMat d_j (d_max - d_j) σ₁_s σ₂_s) := by
  have hS : (latentObsCov d_j d_max σ₁_s σ₂_s).PosSemidef :=
    (latentObsCov_posDef hd hdj hσ).posSemidef
  filter_upwards [TauCeti.Probability.condDistrib_multivariateGaussian Z
    (latentObsMean d_j d_max μ_s) hZ hS] with x_j hx
  rw [hx, EuclideanSpace.gaussianCondKernel_apply,
    gaussianCondMean_completeGroup_eq hd hdj1 hdj μ_s hσ x_j,
    gaussianCondCov_completeGroup_eq hd hdj1 hdj hσ]

end CompleteDataAndConditional

/-! ### 3. EM Algorithm Complete-Data Sufficient Statistics and E-Step -/

section EMAlgorithmEStep

/-- Complete-data sufficient statistic $T_\mu(\mathbf{X}, \mathbf{Y}) = \sum_{j=1}^J
\sum_{i=1}^{d_{\max}} Z_{ij}$ (Appendix D, `main.tex` line 1116). -/
def completeSuffStatMu (J d_max : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d_max)) : ℝ :=
  ∑ j : Fin J, ∑ i : Fin d_max, z j i

/-- Definitional unfolding of `completeSuffStatMu`. -/
theorem completeSuffStatMu_def (J d_max : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d_max)) :
    completeSuffStatMu J d_max z = ∑ j : Fin J, ∑ i : Fin d_max, z j i := by rfl

/-- Evaluation of `completeSuffStatMu`. -/
@[simp, grind =]
theorem completeSuffStatMu_apply (J d_max : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d_max)) :
    completeSuffStatMu J d_max z = ∑ j : Fin J, ∑ i : Fin d_max, z j i := by rfl

/-- Complete-data matrix sufficient statistic $\mathbf{T}_{\boldsymbol\sigma}(\mathbf{X},
\mathbf{Y}) = \sum_{j=1}^J \mathbf{Z}_{\cdot j} \mathbf{Z}_{\cdot j}^\top$
(Appendix D, `main.tex` line 1117). -/
def completeSuffStatSigma (J d_max : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d_max)) :
    Matrix (Fin d_max) (Fin d_max) ℝ :=
  ∑ j : Fin J, Matrix.vecMulVec (z j).ofLp (z j).ofLp

/-- Definitional unfolding of `completeSuffStatSigma`. -/
theorem completeSuffStatSigma_def (J d_max : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d_max)) :
    completeSuffStatSigma J d_max z =
      ∑ j : Fin J, Matrix.vecMulVec (z j).ofLp (z j).ofLp := by rfl

/-- Entry evaluation of `completeSuffStatSigma`. -/
@[simp, grind =]
theorem completeSuffStatSigma_apply (J d_max : ℕ) (z : Fin J → EuclideanSpace ℝ (Fin d_max))
    (i k : Fin d_max) :
    completeSuffStatSigma J d_max z i k = ∑ j : Fin J, z j i * z j k := by
  simp [completeSuffStatSigma_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- `completeSuffStatSigma` coincides with the uncentered sample scatter matrix
`sampleScatter z`. -/
theorem completeSuffStatSigma_eq_sampleScatter (J d_max : ℕ)
    (z : Fin J → EuclideanSpace ℝ (Fin d_max)) :
    completeSuffStatSigma J d_max z = sampleScatter z := by
  ext i k
  simp

/-- E-step conditional first moment $Y_j^* = \mathbb{E}_{\boldsymbol\theta^*}[Y_{ij} \mid
\mathbf{X}_{\cdot j} = \mathbf{x}_{\cdot j}] = \mu_j^*$ (`main.tex` line 1138). -/
def riEStepMean (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ) (x_j : EuclideanSpace ℝ (Fin d_j)) : ℝ :=
  riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j

/-- Definitional unfolding of `riEStepMean`. -/
theorem riEStepMean_def (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ) (x_j : EuclideanSpace ℝ (Fin d_j)) :
    riEStepMean d_j μ_s σ₁_s σ₂_s x_j = riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j := by rfl

/-- Evaluation of `riEStepMean`. -/
@[simp, grind =]
theorem riEStepMean_apply (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ) (x_j : EuclideanSpace ℝ (Fin d_j)) :
    riEStepMean d_j μ_s σ₁_s σ₂_s x_j = riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j := by rfl

/-- Repaired E-step conditional second diagonal moment $(Y_j^2)^* =
\mathbb{E}_{\boldsymbol\theta^*}[Y_{ij}^2 \mid \mathbf{X}_{\cdot j} = \mathbf{x}_{\cdot j}] =
(\sigma_1^* - \sigma_2^*) + \frac{\sigma_2^*(\sigma_1^* - \sigma_2^*)}{\sigma_1^* +
(d_j - 1)\sigma_2^*} + (\mu_j^*)^2$ (repairing `main.tex` line 1139). -/
def riEStepSecondMomentDiag (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) : ℝ :=
  (σ₁_s - σ₂_s) + σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) +
    (riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j) ^ 2

/-- Definitional unfolding of `riEStepSecondMomentDiag`. -/
theorem riEStepSecondMomentDiag_def (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) :
    riEStepSecondMomentDiag d_j μ_s σ₁_s σ₂_s x_j =
      (σ₁_s - σ₂_s) + σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) +
        (riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j) ^ 2 := by rfl

/-- Evaluation of `riEStepSecondMomentDiag`. -/
@[simp, grind =]
theorem riEStepSecondMomentDiag_apply (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) :
    riEStepSecondMomentDiag d_j μ_s σ₁_s σ₂_s x_j =
      (σ₁_s - σ₂_s) + σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) +
        (riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j) ^ 2 := by rfl

/-- Repaired E-step conditional second off-diagonal moment $(Y_j Y_j')^* =
\mathbb{E}_{\boldsymbol\theta^*}[Y_{ij} Y_{kj} \mid \mathbf{X}_{\cdot j} = \mathbf{x}_{\cdot j}] =
\frac{\sigma_2^*(\sigma_1^* - \sigma_2^*)}{\sigma_1^* + (d_j - 1)\sigma_2^*} + (\mu_j^*)^2$
for $i \neq k$ (repairing `main.tex` line 1140). -/
def riEStepSecondMomentOffDiag (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) : ℝ :=
  σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) +
    (riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j) ^ 2

/-- Definitional unfolding of `riEStepSecondMomentOffDiag`. -/
theorem riEStepSecondMomentOffDiag_def (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) :
    riEStepSecondMomentOffDiag d_j μ_s σ₁_s σ₂_s x_j =
      σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) +
        (riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j) ^ 2 := by rfl

/-- Evaluation of `riEStepSecondMomentOffDiag`. -/
@[simp, grind =]
theorem riEStepSecondMomentOffDiag_apply (d_j : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) :
    riEStepSecondMomentOffDiag d_j μ_s σ₁_s σ₂_s x_j =
      σ₂_s * (σ₁_s - σ₂_s) / (σ₁_s + ((d_j : ℝ) - 1) * σ₂_s) +
        (riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j) ^ 2 := by rfl

/-- Matrix-entry identity $\boldsymbol\Sigma_j^* + (\mu_j^* \mathbf{1})(\mu_j^* \mathbf{1})^\top$
connecting `riCondCovMat` to `riEStepSecondMomentDiag` and `riEStepSecondMomentOffDiag`. -/
theorem riEStep_secondMoment_eq_condCov_add_mean_sq (d_j m_rem : ℕ) (μ_s σ₁_s σ₂_s : ℝ)
    (x_j : EuclideanSpace ℝ (Fin d_j)) (i k : Fin m_rem) :
    (riCondCovMat d_j m_rem σ₁_s σ₂_s +
        Matrix.vecMulVec (fun _ : Fin m_rem ↦ riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j)
          (fun _ : Fin m_rem ↦ riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j)) i k =
      if i = k then riEStepSecondMomentDiag d_j μ_s σ₁_s σ₂_s x_j
      else riEStepSecondMomentOffDiag d_j μ_s σ₁_s σ₂_s x_j := by
  simp only [Matrix.add_apply, riCondCovMat_apply, Matrix.vecMulVec_apply,
    riEStepSecondMomentDiag_apply, riEStepSecondMomentOffDiag_apply, sq]
  split_ifs <;> rfl

/-- **Exact E-step Bochner expectations** (`main.tex` lines 1138--1140): under the conditional
Gaussian law $\mathcal{N}(\mu_j^* \mathbf{1}_{d_{\max} - d_j}, \boldsymbol\Sigma_j^*)$, the
expectations of $Y_{ij}$, $Y_{ij}^2$, and $Y_{ij} Y_{kj}$ ($i \neq k$) equal
`riEStepMean`, `riEStepSecondMomentDiag`, and `riEStepSecondMomentOffDiag`. -/
theorem riEStep_expectation_eq {d_j d_max : ℕ} (hd : 2 ≤ d_max) (hdj1 : 1 ≤ d_j)
    (hdj : d_j ≤ d_max) (μ_s : ℝ) {σ₁_s σ₂_s : ℝ} (hσ : (σ₁_s, σ₂_s) ∈ csCone d_max)
    (x_j : EuclideanSpace ℝ (Fin d_j)) :
    let m_cond : EuclideanSpace ℝ (Fin (d_max - d_j)) :=
      WithLp.toLp 2 fun _ ↦ riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j
    let ν := multivariateGaussian m_cond
      (riCondCovMat d_j (d_max - d_j) σ₁_s σ₂_s)
    (∀ i : Fin (d_max - d_j), ∫ y : EuclideanSpace ℝ (Fin (d_max - d_j)),
        y i ∂ν = riEStepMean d_j μ_s σ₁_s σ₂_s x_j) ∧
      (∀ i : Fin (d_max - d_j), ∫ y : EuclideanSpace ℝ (Fin (d_max - d_j)),
        y i ^ 2 ∂ν = riEStepSecondMomentDiag d_j μ_s σ₁_s σ₂_s x_j) ∧
      (∀ i k : Fin (d_max - d_j), i ≠ k → ∫ y : EuclideanSpace ℝ (Fin (d_max - d_j)),
        y i * y k ∂ν = riEStepSecondMomentOffDiag d_j μ_s σ₁_s σ₂_s x_j) := by
  intro m_cond ν
  have hS : (latentObsCov d_j d_max σ₁_s σ₂_s).PosDef := latentObsCov_posDef hd hdj hσ
  have hS_cond : (riCondCovMat d_j (d_max - d_j) σ₁_s σ₂_s).PosSemidef := by
    rw [← gaussianCondCov_completeGroup_eq hd hdj1 hdj hσ]
    exact hS.posSemidef.gaussianCondCov
  have hint : ∀ i : Fin (d_max - d_j),
      ∫ y : EuclideanSpace ℝ (Fin (d_max - d_j)), y i ∂ν =
        riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j := fun i ↦
    TauCeti.Probability.integral_eval_multivariateGaussian m_cond
      (riCondCovMat d_j (d_max - d_j) σ₁_s σ₂_s) i
  have hcov : ∀ i k : Fin (d_max - d_j),
      ∫ y : EuclideanSpace ℝ (Fin (d_max - d_j)), y i * y k ∂ν =
        riCondCovMat d_j (d_max - d_j) σ₁_s σ₂_s i k +
          (riCondMeanScalar d_j μ_s σ₁_s σ₂_s x_j) ^ 2 := by
    intro i k
    have hentry := ProbabilityTheory.covariance_eval_multivariateGaussian
      (μ := m_cond) hS_cond i k
    have hmem : ∀ r : Fin (d_max - d_j),
        MemLp (fun y : EuclideanSpace ℝ (Fin (d_max - d_j)) ↦ y r) 2 ν := by
      intro r
      have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := m_cond) hS_cond (i := r)
      have hsq : Integrable (fun x : ℝ ↦ x ^ 2)
          (ProbabilityTheory.gaussianReal (m_cond r)
            (riCondCovMat d_j (d_max - d_j) σ₁_s σ₂_s r r).toNNReal) :=
        (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp
          (ProbabilityTheory.memLp_id_gaussianReal 2)
      exact (memLp_two_iff_integrable_sq
        (EuclideanSpace.proj r).continuous.aemeasurable.aestronglyMeasurable).mpr
        (hmp.integrable_comp_of_integrable hsq)
    rw [covariance_eq_sub (hmem i) (hmem k), hint i, hint k] at hentry
    simp only [Pi.mul_apply, ← sq] at hentry
    linarith
  refine ⟨hint, fun i ↦ ?_, fun i k hik ↦ ?_⟩
  · simp_rw [sq]
    rw [hcov i i, riCondCovMat_apply]
    simp
  · rw [hcov i k, riCondCovMat_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
    rfl

end EMAlgorithmEStep

/-! ### 4. EM Algorithm M-Step Maximum Likelihood Updates and Global Optimality -/

section EMAlgorithmMStep

/-- M-step mean update $\hat\mu = \frac{T_\mu^*}{J d_{\max}}$ (Appendix D,
`main.tex` line 1145). -/
def riMStepMu (J d_max : ℕ) (TMu : ℝ) : ℝ :=
  TMu / ((J : ℝ) * (d_max : ℝ))

/-- Definitional unfolding of `riMStepMu`. -/
theorem riMStepMu_def (J d_max : ℕ) (TMu : ℝ) :
    riMStepMu J d_max TMu = TMu / ((J : ℝ) * (d_max : ℝ)) := by rfl

/-- Evaluation of `riMStepMu`. -/
@[simp, grind =]
theorem riMStepMu_apply (J d_max : ℕ) (TMu : ℝ) :
    riMStepMu J d_max TMu = TMu / ((J : ℝ) * (d_max : ℝ)) := by rfl

/-- Repaired M-step diagonal variance update
$\hat\sigma_1 = \frac{\mathrm{tr}(\mathbf{T}_{\boldsymbol\sigma}^*) - J d_{\max} \hat\mu^2}
{d_{\max} J}$ (repairing `main.tex` line 1146 from $J - 1$ to $J$). -/
def riMStepSigma1 (J d_max : ℕ) (TMu : ℝ) (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) : ℝ :=
  (TSigma.trace - (J : ℝ) * (d_max : ℝ) * (riMStepMu J d_max TMu) ^ 2) /
    ((d_max : ℝ) * (J : ℝ))

/-- Definitional unfolding of `riMStepSigma1`. -/
theorem riMStepSigma1_def (J d_max : ℕ) (TMu : ℝ) (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) :
    riMStepSigma1 J d_max TMu TSigma =
      (TSigma.trace - (J : ℝ) * (d_max : ℝ) * (riMStepMu J d_max TMu) ^ 2) /
        ((d_max : ℝ) * (J : ℝ)) := by rfl

/-- Evaluation of `riMStepSigma1`. -/
@[simp, grind =]
theorem riMStepSigma1_apply (J d_max : ℕ) (TMu : ℝ) (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) :
    riMStepSigma1 J d_max TMu TSigma =
      (TSigma.trace - (J : ℝ) * (d_max : ℝ) * (riMStepMu J d_max TMu) ^ 2) /
        ((d_max : ℝ) * (J : ℝ)) := by rfl

/-- Repaired M-step off-diagonal covariance update
$\hat\sigma_2 = \frac{\mathbf{1}_{d_{\max}}^\top \mathbf{T}_{\boldsymbol\sigma}^*
\mathbf{1}_{d_{\max}} - \mathrm{tr}(\mathbf{T}_{\boldsymbol\sigma}^*) -
d_{\max}(d_{\max} - 1) J \hat\mu^2}{d_{\max}(d_{\max} - 1) J}$
(repairing `main.tex` line 1147 from $J - 1$ to $J$). -/
def riMStepSigma2 (J d_max : ℕ) (TMu : ℝ) (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) : ℝ :=
  (onesDotMulVecOne TSigma - TSigma.trace -
      (d_max : ℝ) * ((d_max : ℝ) - 1) * (J : ℝ) * (riMStepMu J d_max TMu) ^ 2) /
    ((d_max : ℝ) * ((d_max : ℝ) - 1) * (J : ℝ))

/-- Definitional unfolding of `riMStepSigma2`. -/
theorem riMStepSigma2_def (J d_max : ℕ) (TMu : ℝ) (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) :
    riMStepSigma2 J d_max TMu TSigma =
      (onesDotMulVecOne TSigma - TSigma.trace -
          (d_max : ℝ) * ((d_max : ℝ) - 1) * (J : ℝ) * (riMStepMu J d_max TMu) ^ 2) /
        ((d_max : ℝ) * ((d_max : ℝ) - 1) * (J : ℝ)) := by rfl

/-- Evaluation of `riMStepSigma2`. -/
@[simp, grind =]
theorem riMStepSigma2_apply (J d_max : ℕ) (TMu : ℝ) (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) :
    riMStepSigma2 J d_max TMu TSigma =
      (onesDotMulVecOne TSigma - TSigma.trace -
          (d_max : ℝ) * ((d_max : ℝ) - 1) * (J : ℝ) * (riMStepMu J d_max TMu) ^ 2) /
        ((d_max : ℝ) * ((d_max : ℝ) - 1) * (J : ℝ)) := by rfl

/-- Complete-data expected Gaussian log-likelihood $Q(\mu, \sigma_1, \sigma_2 \mid T_\mu^*,
\mathbf{T}_{\boldsymbol\sigma}^*)$ for $J$ complete groups of dimension $d_{\max}$
(Appendix D, `main.tex` lines 1112--1121). -/
def riExpectedLogLik (J d_max : ℕ) (TMu : ℝ) (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ)
    (μ σ₁ σ₂ : ℝ) : ℝ :=
  -((J * d_max : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi) -
    ((J * (d_max - 1) : ℕ) : ℝ) / 2 * Real.log (σ₁ - σ₂) -
    (J : ℝ) / 2 * Real.log (σ₁ + ((d_max : ℝ) - 1) * σ₂) -
    (1 / 2 : ℝ) *
      ((TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) / (σ₁ - σ₂) +
        (onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ * TMu +
            (J : ℝ) * (d_max : ℝ) * μ ^ 2) /
          (σ₁ + ((d_max : ℝ) - 1) * σ₂))

/-- Definitional unfolding of `riExpectedLogLik`. -/
theorem riExpectedLogLik_def (J d_max : ℕ) (TMu : ℝ)
    (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) (μ σ₁ σ₂ : ℝ) :
    riExpectedLogLik J d_max TMu TSigma μ σ₁ σ₂ =
      -((J * d_max : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi) -
        ((J * (d_max - 1) : ℕ) : ℝ) / 2 * Real.log (σ₁ - σ₂) -
        (J : ℝ) / 2 * Real.log (σ₁ + ((d_max : ℝ) - 1) * σ₂) -
        (1 / 2 : ℝ) *
          ((TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) / (σ₁ - σ₂) +
            (onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ * TMu +
                (J : ℝ) * (d_max : ℝ) * μ ^ 2) /
              (σ₁ + ((d_max : ℝ) - 1) * σ₂)) := by rfl

/-- Evaluation of `riExpectedLogLik`. -/
@[simp, grind =]
theorem riExpectedLogLik_apply (J d_max : ℕ) (TMu : ℝ)
    (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) (μ σ₁ σ₂ : ℝ) :
    riExpectedLogLik J d_max TMu TSigma μ σ₁ σ₂ =
      -((J * d_max : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi) -
        ((J * (d_max - 1) : ℕ) : ℝ) / 2 * Real.log (σ₁ - σ₂) -
        (J : ℝ) / 2 * Real.log (σ₁ + ((d_max : ℝ) - 1) * σ₂) -
        (1 / 2 : ℝ) *
          ((TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) / (σ₁ - σ₂) +
            (onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ * TMu +
                (J : ℝ) * (d_max : ℝ) * μ ^ 2) /
              (σ₁ + ((d_max : ℝ) - 1) * σ₂)) := by rfl

/-- On any complete sample `z : Fin J → EuclideanSpace ℝ (Fin d_max)` with `2 ≤ d_max` and
`(σ₁, σ₂) ∈ csCone d_max`, `riExpectedLogLik` equals the exact sum of log multivariate Gaussian
densities `∑ j : Fin J, Real.log (multivariateGaussianPDFReal (μ • 1) (csMatrix d_max σ₁ σ₂)
(z j))`. -/
theorem riExpectedLogLik_eq_sum_log_pdf {J d_max : ℕ} (hd : 2 ≤ d_max)
    (z : Fin J → EuclideanSpace ℝ (Fin d_max)) (μ : ℝ) {σ₁ σ₂ : ℝ}
    (hσ : (σ₁, σ₂) ∈ csCone d_max) :
    riExpectedLogLik J d_max (completeSuffStatMu J d_max z)
        (completeSuffStatSigma J d_max z) μ σ₁ σ₂ =
      ∑ j : Fin J, Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 fun _ : Fin d_max ↦ μ) (csMatrix d_max σ₁ σ₂) (z j)) := by
  obtain ⟨hsub, hsum⟩ := (mem_csCone_iff_sub_pos hd (σ₁, σ₂)).mp hσ
  have hd2 : (2 : ℝ) ≤ (d_max : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (d_max : ℝ) ≠ 0 := by linarith
  have hdet : (csMatrix d_max σ₁ σ₂).det =
      (σ₁ - σ₂) ^ (d_max - 1) * (σ₁ + ((d_max : ℝ) - 1) * σ₂) :=
    mat_det_lem (by omega) σ₁ σ₂
  have hinv : (csMatrix d_max σ₁ σ₂)⁻¹ =
      Matrix.compoundSymmetric (ι := Fin d_max)
        ((σ₁ + ((d_max : ℝ) - 2) * σ₂) / ((σ₁ - σ₂) * (σ₁ + ((d_max : ℝ) - 1) * σ₂)))
        (-σ₂ / ((σ₁ - σ₂) * (σ₁ + ((d_max : ℝ) - 1) * σ₂))) := by
    simpa only [csMatrix_def] using (cs_inverse_entries hd hσ).1
  let Sinv : Matrix (Fin d_max) (Fin d_max) ℝ :=
    Matrix.compoundSymmetric (ι := Fin d_max)
      ((σ₁ + ((d_max : ℝ) - 2) * σ₂) / ((σ₁ - σ₂) * (σ₁ + ((d_max : ℝ) - 1) * σ₂)))
      (-σ₂ / ((σ₁ - σ₂) * (σ₁ + ((d_max : ℝ) - 1) * σ₂)))
  have hquad_j : ∀ j : Fin J,
      ⟪z j - (WithLp.toLp 2 fun _ : Fin d_max ↦ μ),
        (csMatrix d_max σ₁ σ₂)⁻¹.toEuclideanLin (z j - (WithLp.toLp 2 fun _ : Fin d_max ↦ μ))⟫ =
      ((∑ i : Fin d_max, z j i ^ 2) - (∑ i : Fin d_max, z j i) ^ 2 / (d_max : ℝ)) / (σ₁ - σ₂) +
        ((∑ i : Fin d_max, z j i) ^ 2 / (d_max : ℝ) -
          2 * μ * (∑ i : Fin d_max, z j i) + (d_max : ℝ) * μ ^ 2) /
          (σ₁ + ((d_max : ℝ) - 1) * σ₂) := by
    intro j
    rw [hinv, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have happly : (Sinv.toEuclideanLin (z j - (WithLp.toLp 2 fun _ : Fin d_max ↦ μ))).ofLp =
        Matrix.mulVec Sinv (z j - (WithLp.toLp 2 fun _ : Fin d_max ↦ μ)).ofLp := by
      simpa only [Matrix.toLin'_apply] using
        Matrix.ofLp_toLpLin (p := 2) (q := 2) Sinv (z j - (WithLp.toLp 2 fun _ : Fin d_max ↦ μ))
    change ∑ i : Fin d_max,
      (Sinv.toEuclideanLin (z j - (WithLp.toLp 2 fun _ : Fin d_max ↦ μ))).ofLp i *
        (z j i - μ) = _
    rw [happly]
    have hmul_row : ∀ i : Fin d_max,
        (Matrix.mulVec Sinv (z j - (WithLp.toLp 2 fun _ : Fin d_max ↦ μ)).ofLp) i =
        (σ₁ - σ₂)⁻¹ * (z j i - μ) +
          (((σ₁ + ((d_max : ℝ) - 1) * σ₂)⁻¹ - (σ₁ - σ₂)⁻¹) / (d_max : ℝ)) *
            ∑ k : Fin d_max, (z j k - μ) := by
      intro i
      dsimp only [Sinv]
      rw [Matrix.mulVec_compoundSymmetric]
      have hsum0 : σ₁ + ((d_max : ℝ) - 1) * σ₂ ≠ 0 := hsum.ne'
      have hc1 : (σ₁ + ((d_max : ℝ) - 2) * σ₂) /
            ((σ₁ - σ₂) * (σ₁ + ((d_max : ℝ) - 1) * σ₂)) -
          (-σ₂ / ((σ₁ - σ₂) * (σ₁ + ((d_max : ℝ) - 1) * σ₂))) = (σ₁ - σ₂)⁻¹ := by
        have hmul1 : (σ₁ - σ₂) * (σ₁ - σ₂)⁻¹ = 1 := mul_inv_cancel₀ hsub.ne'
        apply mul_right_cancel₀ (mul_ne_zero hsub.ne' hsum0)
        rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero hsub.ne' hsum0),
          div_mul_cancel₀ _ (mul_ne_zero hsub.ne' hsum0)]
        calc (σ₁ + ((d_max : ℝ) - 2) * σ₂) - (-σ₂)
            = 1 * (σ₁ + ((d_max : ℝ) - 1) * σ₂) := by ring
          _ = ((σ₁ - σ₂) * (σ₁ - σ₂)⁻¹) * (σ₁ + ((d_max : ℝ) - 1) * σ₂) := by rw [hmul1]
          _ = (σ₁ - σ₂)⁻¹ * ((σ₁ - σ₂) * (σ₁ + ((d_max : ℝ) - 1) * σ₂)) := by ring
      have hc2 : -σ₂ / ((σ₁ - σ₂) * (σ₁ + ((d_max : ℝ) - 1) * σ₂)) =
          ((σ₁ + ((d_max : ℝ) - 1) * σ₂)⁻¹ - (σ₁ - σ₂)⁻¹) / (d_max : ℝ) := by
        rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hsum0 hsub.ne', div_div,
          div_eq_div_iff (mul_ne_zero hsub.ne' hsum0)
            (mul_ne_zero (mul_ne_zero hsum0 hsub.ne') hd0)]
        ring
      rw [hc1, hc2]
      rfl
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hmul_row i]]
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_diff : ∑ i : Fin d_max, (z j i - μ) = (∑ i : Fin d_max, z j i) - (d_max : ℝ) * μ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hsum_sq : ∑ i : Fin d_max, (z j i - μ) * (z j i - μ) =
        (∑ i : Fin d_max, z j i ^ 2) - 2 * μ * (∑ i : Fin d_max, z j i) +
          (d_max : ℝ) * μ ^ 2 := by
      have hterm : ∀ i : Fin d_max, (z j i - μ) * (z j i - μ) =
          z j i ^ 2 - 2 * μ * z j i + μ ^ 2 := fun i ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp_rw [mul_assoc ((σ₁ - σ₂)⁻¹), ← Finset.mul_sum]
    rw [hsum_sq, hsum_diff]
    field_simp [hd0]
    ring
  have hlog_j : ∀ j : Fin J,
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal
        (WithLp.toLp 2 fun _ : Fin d_max ↦ μ) (csMatrix d_max σ₁ σ₂) (z j)) =
      -(d_max : ℝ) / 2 * Real.log (2 * Real.pi) -
        ((d_max - 1 : ℕ) : ℝ) / 2 * Real.log (σ₁ - σ₂) -
        (1 / 2 : ℝ) * Real.log (σ₁ + ((d_max : ℝ) - 1) * σ₂) -
        (1 / 2 : ℝ) *
          (((∑ i : Fin d_max, z j i ^ 2) - (∑ i : Fin d_max, z j i) ^ 2 / (d_max : ℝ)) /
              (σ₁ - σ₂) +
            ((∑ i : Fin d_max, z j i) ^ 2 / (d_max : ℝ) -
                2 * μ * (∑ i : Fin d_max, z j i) + (d_max : ℝ) * μ ^ 2) /
              (σ₁ + ((d_max : ℝ) - 1) * σ₂)) := by
    intro j
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin]
    have hpos1 : 0 < (2 * Real.pi) ^ (-(d_max : ℝ) / 2) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpos2 : 0 < (csMatrix d_max σ₁ σ₂).det ^ (-(1 : ℝ) / 2) := by
      rw [hdet]
      exact Real.rpow_pos_of_pos (mul_pos (pow_pos hsub _) hsum) _
    rw [Real.log_mul (mul_pos hpos1 hpos2).ne' (Real.exp_pos _).ne',
      Real.log_mul hpos1.ne' hpos2.ne', Real.log_rpow (by positivity),
      Real.log_rpow (by rw [hdet]; exact mul_pos (pow_pos hsub _) hsum),
      Real.log_exp, hdet, Real.log_mul (pow_pos hsub _).ne' hsum.ne',
      Real.log_pow, hquad_j j]
    ring
  simp_rw [hlog_j, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [riExpectedLogLik_apply]
  have htr : (completeSuffStatSigma J d_max z).trace =
      ∑ j : Fin J, ∑ i : Fin d_max, z j i ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, completeSuffStatSigma_apply, sq]
    exact Finset.sum_comm
  have hones : onesDotMulVecOne (completeSuffStatSigma J d_max z) =
      ∑ j : Fin J, (∑ i : Fin d_max, z j i) ^ 2 := by
    simp only [onesDotMulVecOne_apply, completeSuffStatSigma_apply]
    calc ∑ i : Fin d_max, ∑ k : Fin d_max, ∑ j : Fin J, z j i * z j k
        = ∑ i : Fin d_max, ∑ j : Fin J, ∑ k : Fin d_max, z j i * z j k :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ j : Fin J, ∑ i : Fin d_max, ∑ k : Fin d_max, z j i * z j k := Finset.sum_comm
      _ = ∑ j : Fin J, (∑ i : Fin d_max, z j i) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [htr, hones, completeSuffStatMu_apply]
  simp only [add_div, sub_div, sub_mul, ← Finset.mul_sum]
  have hcast1 : ((J * d_max : ℕ) : ℝ) = (J : ℝ) * (d_max : ℝ) := Nat.cast_mul J d_max
  have hcast2 : ((J * (d_max - 1) : ℕ) : ℝ) = (J : ℝ) * ((d_max - 1 : ℕ) : ℝ) :=
    Nat.cast_mul J (d_max - 1)
  rw [hcast1, hcast2]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum]
  ring

private lemma riMStep_sub_eq {J d_max : ℕ} (hJ : 1 ≤ J) (hd : 2 ≤ d_max) (TMu : ℝ)
    (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) :
    riMStepSigma1 J d_max TMu TSigma - riMStepSigma2 J d_max TMu TSigma =
      (TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) /
        ((J : ℝ) * ((d_max : ℝ) - 1)) := by
  have hJ0 : (J : ℝ) ≠ 0 := by positivity
  have hd2 : (2 : ℝ) ≤ (d_max : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (d_max : ℝ) ≠ 0 := by linarith
  have hd1 : (d_max : ℝ) - 1 ≠ 0 := by linarith
  simp only [riMStepSigma1_apply, riMStepSigma2_apply]
  field_simp [hJ0, hd0, hd1]
  ring

private lemma riMStep_sum_eq {J d_max : ℕ} (hJ : 1 ≤ J) (hd : 2 ≤ d_max) (TMu : ℝ)
    (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ) :
    riMStepSigma1 J d_max TMu TSigma + ((d_max : ℝ) - 1) * riMStepSigma2 J d_max TMu TSigma =
      (onesDotMulVecOne TSigma / (d_max : ℝ) -
          (J : ℝ) * (d_max : ℝ) * (riMStepMu J d_max TMu) ^ 2) / (J : ℝ) := by
  have hJ0 : (J : ℝ) ≠ 0 := by positivity
  have hd2 : (2 : ℝ) ≤ (d_max : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (d_max : ℝ) ≠ 0 := by linarith
  have hd1 : (d_max : ℝ) - 1 ≠ 0 := by linarith
  simp only [riMStepSigma1_apply, riMStepSigma2_apply]
  field_simp [hJ0, hd0, hd1]
  ring

/-- **Cone membership of M-step updates**: whenever the within-group and between-group centered
scatter components are strictly positive (`0 < tr(T_Σ) - 1ᵀ T_Σ 1 / d_max` and
`0 < 1ᵀ T_Σ 1 / d_max - J d_max μ̂²`), `(riMStepSigma1 J d_max TMu TSigma, riMStepSigma2 J d_max TMu
TSigma) ∈ csCone d_max`. -/
theorem riMStep_mem_csCone {J d_max : ℕ} (hJ : 1 ≤ J) (hd : 2 ≤ d_max) (TMu : ℝ)
    (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ)
    (hwithin : 0 < TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ))
    (hbetween : 0 < onesDotMulVecOne TSigma / (d_max : ℝ) -
      (J : ℝ) * (d_max : ℝ) * (riMStepMu J d_max TMu) ^ 2) :
    (riMStepSigma1 J d_max TMu TSigma, riMStepSigma2 J d_max TMu TSigma) ∈ csCone d_max := by
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have hd2 : (2 : ℝ) ≤ (d_max : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd1pos : (0 : ℝ) < (d_max : ℝ) - 1 := by linarith
  rw [mem_csCone_iff_sub_pos hd, riMStep_sub_eq hJ hd, riMStep_sum_eq hJ hd]
  exact ⟨div_pos hwithin (mul_pos hJpos hd1pos), div_pos hbetween hJpos⟩

/-- **First-order stationarity of the M-step updates** (Appendix D, `main.tex`
lines 1145--1147): at `(μ̂, σ̂₁, σ̂₂) = (riMStepMu, riMStepSigma1, riMStepSigma2)`, all three
partial derivatives of `riExpectedLogLik` with respect to `μ`, `σ₁`, and `σ₂` vanish. -/
theorem riMStep_stationary {J d_max : ℕ} (hJ : 1 ≤ J) (hd : 2 ≤ d_max) (TMu : ℝ)
    (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ)
    (hwithin : 0 < TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ))
    (hbetween : 0 < onesDotMulVecOne TSigma / (d_max : ℝ) -
      (J : ℝ) * (d_max : ℝ) * (riMStepMu J d_max TMu) ^ 2) :
    let μ_hat := riMStepMu J d_max TMu
    let σ₁_hat := riMStepSigma1 J d_max TMu TSigma
    let σ₂_hat := riMStepSigma2 J d_max TMu TSigma
    HasDerivAt (fun μ ↦ riExpectedLogLik J d_max TMu TSigma μ σ₁_hat σ₂_hat) 0 μ_hat ∧
      HasDerivAt (fun σ₁ ↦ riExpectedLogLik J d_max TMu TSigma μ_hat σ₁ σ₂_hat) 0 σ₁_hat ∧
      HasDerivAt (fun σ₂ ↦ riExpectedLogLik J d_max TMu TSigma μ_hat σ₁_hat σ₂) 0 σ₂_hat := by
  intro μ_hat σ₁_hat σ₂_hat
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have hd2 : (2 : ℝ) ≤ (d_max : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (d_max : ℝ) ≠ 0 := by linarith
  have hd1 : (d_max : ℝ) - 1 ≠ 0 := by linarith
  have hsub : σ₁_hat - σ₂_hat =
      (TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) / ((J : ℝ) * ((d_max : ℝ) - 1)) :=
    riMStep_sub_eq hJ hd TMu TSigma
  have hsum : σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat =
      (onesDotMulVecOne TSigma / (d_max : ℝ) - (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) / (J : ℝ) :=
    riMStep_sum_eq hJ hd TMu TSigma
  have hsub_pos : 0 < σ₁_hat - σ₂_hat := by
    rw [hsub]; exact div_pos hwithin (mul_pos hJpos (by linarith))
  have hsum_pos : 0 < σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat := by
    rw [hsum]; exact div_pos hbetween hJpos
  have hquad_hat : onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
      (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2 =
      onesDotMulVecOne TSigma / (d_max : ℝ) - (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2 := by
    have hTμ : TMu = (J : ℝ) * (d_max : ℝ) * μ_hat := by
      simp only [μ_hat, riMStepMu_apply]
      field_simp [hJpos.ne', hd0]
    rw [hTμ]; ring
  have hcast : ((J * (d_max - 1) : ℕ) : ℝ) = (J : ℝ) * ((d_max : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  refine ⟨?_, ?_, ?_⟩
  · -- Partial derivative with respect to `μ`
    have hquad : HasDerivAt
        (fun μ : ℝ ↦ onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ * TMu +
          (J : ℝ) * (d_max : ℝ) * μ ^ 2)
        (-2 * TMu + (J : ℝ) * (d_max : ℝ) * (2 * μ_hat)) μ_hat := by
      have h1 : HasDerivAt (fun μ : ℝ ↦ onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ * TMu)
          (-2 * TMu) μ_hat := by
        simpa using ((hasDerivAt_id μ_hat).const_mul 2 |>.mul_const TMu).const_sub
          (onesDotMulVecOne TSigma / (d_max : ℝ))
      have h2 : HasDerivAt (fun μ : ℝ ↦ (J : ℝ) * (d_max : ℝ) * μ ^ 2)
          ((J : ℝ) * (d_max : ℝ) * (2 * μ_hat)) μ_hat := by
        simpa using (hasDerivAt_pow 2 μ_hat).const_mul ((J : ℝ) * (d_max : ℝ))
      exact h1.add h2
    have hfull : HasDerivAt (fun μ ↦ riExpectedLogLik J d_max TMu TSigma μ σ₁_hat σ₂_hat)
        (0 - (1 / 2 : ℝ) * (0 + (-2 * TMu + (J : ℝ) * (d_max : ℝ) * (2 * μ_hat)) /
          (σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat))) μ_hat := by
      simp_rw [riExpectedLogLik_apply]
      exact (hasDerivAt_const μ_hat _).sub
        (((hasDerivAt_const μ_hat _).add (hquad.div_const _)).const_mul (1 / 2 : ℝ))
    convert hfull using 1
    have hTμ : TMu = (J : ℝ) * (d_max : ℝ) * μ_hat := by
      simp only [μ_hat, riMStepMu_apply]; field_simp [hJpos.ne', hd0]
    rw [hTμ]; ring
  · -- Partial derivative with respect to `σ₁`
    have h1 : HasDerivAt (fun σ₁ : ℝ ↦ σ₁ - σ₂_hat) 1 σ₁_hat :=
      (hasDerivAt_id σ₁_hat).sub_const σ₂_hat
    have h2 : HasDerivAt (fun σ₁ : ℝ ↦ σ₁ + ((d_max : ℝ) - 1) * σ₂_hat) 1 σ₁_hat :=
      (hasDerivAt_id σ₁_hat).add_const _
    have hlog1 : HasDerivAt (fun σ₁ : ℝ ↦ Real.log (σ₁ - σ₂_hat))
        ((σ₁_hat - σ₂_hat)⁻¹ * 1) σ₁_hat :=
      HasDerivAt.comp σ₁_hat (Real.hasDerivAt_log hsub_pos.ne') h1
    have hlog2 : HasDerivAt (fun σ₁ : ℝ ↦ Real.log (σ₁ + ((d_max : ℝ) - 1) * σ₂_hat))
        ((σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat)⁻¹ * 1) σ₁_hat :=
      HasDerivAt.comp σ₁_hat (Real.hasDerivAt_log hsum_pos.ne') h2
    have hinv1 : HasDerivAt (fun σ₁ : ℝ ↦
        (TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) / (σ₁ - σ₂_hat))
        (-(TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) * 1 /
          (σ₁_hat - σ₂_hat) ^ 2) σ₁_hat := by
      convert (h1.inv hsub_pos.ne').const_mul
        (TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) using 1
      · ext x; simp only [div_eq_mul_inv]; rfl
      · ring
    have hinv2 : HasDerivAt (fun σ₁ : ℝ ↦
        (onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
            (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) /
          (σ₁ + ((d_max : ℝ) - 1) * σ₂_hat))
        (-(onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
            (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) * 1 /
          (σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat) ^ 2) σ₁_hat := by
      convert (h2.inv hsum_pos.ne').const_mul
        (onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
          (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) using 1
      · ext x; simp only [div_eq_mul_inv]; rfl
      · ring
    have hfull := (((hasDerivAt_const σ₁_hat
      (-((J * d_max : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi))).sub
      (hlog1.const_mul (((J * (d_max - 1) : ℕ) : ℝ) / 2))).sub
      (hlog2.const_mul ((J : ℝ) / 2))).sub
      ((hinv1.add hinv2).const_mul (1 / 2 : ℝ))
    convert hfull using 1
    · ext σ₁; simp only [riExpectedLogLik_apply, Pi.sub_apply, Pi.add_apply, hquad_hat, hcast]
    · rw [hquad_hat, hcast, hsub, hsum]
      field_simp [hJpos.ne', hd1, hwithin.ne', hbetween.ne']
      ring
  · -- Partial derivative with respect to `σ₂`
    have h1 : HasDerivAt (fun σ₂ : ℝ ↦ σ₁_hat - σ₂) (-1) σ₂_hat := by
      simpa using (hasDerivAt_id σ₂_hat).const_sub σ₁_hat
    have h2 : HasDerivAt (fun σ₂ : ℝ ↦ σ₁_hat + ((d_max : ℝ) - 1) * σ₂)
        ((d_max : ℝ) - 1) σ₂_hat := by
      simpa using ((hasDerivAt_id σ₂_hat).const_mul ((d_max : ℝ) - 1)).const_add σ₁_hat
    have hlog1 : HasDerivAt (fun σ₂ : ℝ ↦ Real.log (σ₁_hat - σ₂))
        ((σ₁_hat - σ₂_hat)⁻¹ * (-1)) σ₂_hat :=
      HasDerivAt.comp σ₂_hat (Real.hasDerivAt_log hsub_pos.ne') h1
    have hlog2 : HasDerivAt (fun σ₂ : ℝ ↦ Real.log (σ₁_hat + ((d_max : ℝ) - 1) * σ₂))
        ((σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat)⁻¹ * ((d_max : ℝ) - 1)) σ₂_hat :=
      HasDerivAt.comp σ₂_hat (Real.hasDerivAt_log hsum_pos.ne') h2
    have hinv1 : HasDerivAt (fun σ₂ : ℝ ↦
        (TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) / (σ₁_hat - σ₂))
        (-(TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) * (-1) /
          (σ₁_hat - σ₂_hat) ^ 2) σ₂_hat := by
      convert (h1.inv hsub_pos.ne').const_mul
        (TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) using 1
      · ext x; simp only [div_eq_mul_inv]; rfl
      · ring
    have hinv2 : HasDerivAt (fun σ₂ : ℝ ↦
        (onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
            (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) /
          (σ₁_hat + ((d_max : ℝ) - 1) * σ₂))
        (-(onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
            (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) * ((d_max : ℝ) - 1) /
          (σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat) ^ 2) σ₂_hat := by
      convert (h2.inv hsum_pos.ne').const_mul
        (onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
          (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) using 1
      · ext x; simp only [div_eq_mul_inv]; rfl
      · ring
    have hfull := (((hasDerivAt_const σ₂_hat
      (-((J * d_max : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi))).sub
      (hlog1.const_mul (((J * (d_max - 1) : ℕ) : ℝ) / 2))).sub
      (hlog2.const_mul ((J : ℝ) / 2))).sub
      ((hinv1.add hinv2).const_mul (1 / 2 : ℝ))
    convert hfull using 1
    · ext σ₂; simp only [riExpectedLogLik_apply, Pi.sub_apply, Pi.add_apply, hquad_hat, hcast]
    · rw [hquad_hat, hcast, hsub, hsum]
      field_simp [hJpos.ne', hd1, hwithin.ne', hbetween.ne']
      ring

private lemma neg_half_mul_log_sub_div_le {a u u_hat : ℝ} (ha : 0 < a) (hu : 0 < u)
    (hu_hat : 0 < u_hat) :
    -(a / 2) * Real.log u - (1 / 2 : ℝ) * ((a * u_hat) / u) ≤
      -(a / 2) * Real.log u_hat - (1 / 2 : ℝ) * ((a * u_hat) / u_hat) := by
  have hratio : 0 < u_hat / u := div_pos hu_hat hu
  have hlog : Real.log (u_hat / u) ≤ u_hat / u - 1 := Real.log_le_sub_one_of_pos hratio
  rw [Real.log_div hu_hat.ne' hu.ne'] at hlog
  have hmul : (a / 2) * (Real.log u_hat - Real.log u) ≤ (a / 2) * (u_hat / u - 1) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hdiv : (a * u_hat) / u_hat = a := mul_div_cancel_right₀ a hu_hat.ne'
  rw [hdiv]
  have hrew : (a * u_hat) / u = a * (u_hat / u) := mul_div_assoc a u_hat u
  rw [hrew]
  linarith

/-- **Global M-step log-likelihood maximization** (Appendix D, `main.tex`
lines 1143--1147): for every `μ ∈ ℝ` and `(σ₁, σ₂) ∈ csCone d_max`,
`riExpectedLogLik J d_max TMu TSigma μ σ₁ σ₂ ≤ riExpectedLogLik J d_max TMu TSigma μ̂ σ̂₁ σ̂₂`. -/
theorem riMStep_logLik_maximizer {J d_max : ℕ} (hJ : 1 ≤ J) (hd : 2 ≤ d_max) (TMu : ℝ)
    (TSigma : Matrix (Fin d_max) (Fin d_max) ℝ)
    (hwithin : 0 < TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ))
    (hbetween : 0 < onesDotMulVecOne TSigma / (d_max : ℝ) -
      (J : ℝ) * (d_max : ℝ) * (riMStepMu J d_max TMu) ^ 2)
    (μ : ℝ) {σ₁ σ₂ : ℝ} (hσ : (σ₁, σ₂) ∈ csCone d_max) :
    riExpectedLogLik J d_max TMu TSigma μ σ₁ σ₂ ≤
      riExpectedLogLik J d_max TMu TSigma
        (riMStepMu J d_max TMu)
        (riMStepSigma1 J d_max TMu TSigma)
        (riMStepSigma2 J d_max TMu TSigma) := by
  set μ_hat := riMStepMu J d_max TMu
  set σ₁_hat := riMStepSigma1 J d_max TMu TSigma
  set σ₂_hat := riMStepSigma2 J d_max TMu TSigma
  obtain ⟨u₁_pos, u₂_pos⟩ := (mem_csCone_iff_sub_pos hd (σ₁, σ₂)).mp hσ
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have hd2 : (2 : ℝ) ≤ (d_max : ℝ) := Nat.ofNat_le_cast.mpr hd
  have hd0 : (d_max : ℝ) ≠ 0 := by linarith
  have hd1pos : (0 : ℝ) < (d_max : ℝ) - 1 := by linarith
  have hu₁_hat : σ₁_hat - σ₂_hat =
      (TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ)) / ((J : ℝ) * ((d_max : ℝ) - 1)) :=
    riMStep_sub_eq hJ hd TMu TSigma
  have hu₂_hat : σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat =
      (onesDotMulVecOne TSigma / (d_max : ℝ) - (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) / (J : ℝ) :=
    riMStep_sum_eq hJ hd TMu TSigma
  have hu₁_hat_pos : 0 < σ₁_hat - σ₂_hat := by
    rw [hu₁_hat]; exact div_pos hwithin (mul_pos hJpos hd1pos)
  have hu₂_hat_pos : 0 < σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat := by
    rw [hu₂_hat]; exact div_pos hbetween hJpos
  have hcast : ((J * (d_max - 1) : ℕ) : ℝ) = (J : ℝ) * ((d_max : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  -- Step 1: Optimizing `μ` at fixed `(σ₁, σ₂)`
  have hμ_step : riExpectedLogLik J d_max TMu TSigma μ σ₁ σ₂ ≤
      riExpectedLogLik J d_max TMu TSigma μ_hat σ₁ σ₂ := by
    simp only [riExpectedLogLik_apply]
    have hTμ : TMu = (J : ℝ) * (d_max : ℝ) * μ_hat := by
      simp only [μ_hat, riMStepMu_apply]; field_simp [hJpos.ne', hd0]
    have hsq : onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
        (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2 ≤
        onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ * TMu +
          (J : ℝ) * (d_max : ℝ) * μ ^ 2 := by
      rw [hTμ]
      have hdiff : (onesDotMulVecOne TSigma / (d_max : ℝ) -
          2 * μ * ((J : ℝ) * (d_max : ℝ) * μ_hat) + (J : ℝ) * (d_max : ℝ) * μ ^ 2) -
          (onesDotMulVecOne TSigma / (d_max : ℝ) -
            2 * μ_hat * ((J : ℝ) * (d_max : ℝ) * μ_hat) + (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) =
          (J : ℝ) * (d_max : ℝ) * (μ - μ_hat) ^ 2 := by ring
      have hnonneg : 0 ≤ (J : ℝ) * (d_max : ℝ) * (μ - μ_hat) ^ 2 := by positivity
      linarith
    have hdiv_le : (onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
          (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2) / (σ₁ + ((d_max : ℝ) - 1) * σ₂) ≤
        (onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ * TMu +
          (J : ℝ) * (d_max : ℝ) * μ ^ 2) / (σ₁ + ((d_max : ℝ) - 1) * σ₂) :=
      div_le_div_of_nonneg_right hsq u₂_pos.le
    linarith
  -- Step 2: Optimizing `(σ₁, σ₂)` via `(u₁, u₂) = (σ₁ - σ₂, σ₁ + (d_max - 1) σ₂)`
  have hσ_step : riExpectedLogLik J d_max TMu TSigma μ_hat σ₁ σ₂ ≤
      riExpectedLogLik J d_max TMu TSigma μ_hat σ₁_hat σ₂_hat := by
    simp only [riExpectedLogLik_apply, hcast]
    have ha₁ : 0 < (J : ℝ) * ((d_max : ℝ) - 1) := mul_pos hJpos hd1pos
    have hS₁ : TSigma.trace - onesDotMulVecOne TSigma / (d_max : ℝ) =
        ((J : ℝ) * ((d_max : ℝ) - 1)) * (σ₁_hat - σ₂_hat) := by
      rw [hu₁_hat]; field_simp [ha₁.ne']
    have hTμ : TMu = (J : ℝ) * (d_max : ℝ) * μ_hat := by
      simp only [μ_hat, riMStepMu_apply]; field_simp [hJpos.ne', hd0]
    have hS₂ : onesDotMulVecOne TSigma / (d_max : ℝ) - 2 * μ_hat * TMu +
        (J : ℝ) * (d_max : ℝ) * μ_hat ^ 2 =
        (J : ℝ) * (σ₁_hat + ((d_max : ℝ) - 1) * σ₂_hat) := by
      rw [hu₂_hat, hTμ]
      field_simp [hJpos.ne']
      ring
    rw [hS₁, hS₂]
    have hineq1 := neg_half_mul_log_sub_div_le ha₁ u₁_pos hu₁_hat_pos
    have hineq2 := neg_half_mul_log_sub_div_le hJpos u₂_pos hu₂_hat_pos
    linarith
  exact le_trans hμ_step hσ_step

end EMAlgorithmMStep

section NonVacuity

example : (riMarginalCov ![1, 2] 1 0).PosDef :=
  riMarginalCov_posDef (J := 2) (d_max := 2) (d := ![1, 2])
    (fun j ↦ by fin_cases j <;> simp) (fun j ↦ by fin_cases j <;> simp)
    (by norm_num) (by norm_num)

end NonVacuity

end Papers.arxiv_2212_13612

end
