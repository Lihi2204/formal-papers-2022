module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pearce, Elena A. Erosheva, "On the
   validity of bootstrap uncertainty estimates in the Mallows-Binomial model", arXiv:2206.12365,
   https://arxiv.org/abs/2206.12365. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.BootstrapCLT
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_12365.Consistency

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.AEMeasurable
import TauCeti.Probability.Independence.InfinitePi

/-!
# Coordinate-Wise Local Asymptotic Normality of the Dispersion MLE

Formalizes Section 3.2 of Pearce and Erosheva (2022), *On the validity of bootstrap uncertainty
estimates in the Mallows-Binomial model*, `arXiv:2206.12365`, under standard Lean axioms.

## Main declarations

- `hasDerivAt_fixedOrderLogLikCriterion_snd`, `hasDerivAt_logLikCriterion_snd`,
  `deriv_logLikCriterion_snd_eq_zero_iff`,
  `deriv_logLikCriterion_snd_eq_zero_iff_eq_mallowsKappaInv`,
  `mallowsKappa_closedForm_of_pos`: partial derivative in $\theta$, score equation
  $\bar{D}(\pi, \pi_p) = \kappa_J(\theta)$, inverse characterization
  $\theta = \kappa_J^{-1}(\bar{D}(\pi, \pi_p))$, and Fligner--Verducci closed forms.
- `eq_mallowsKappaInv_of_isEmpiricalMaximizerOn_logLikCriterion`,
  `ae_eventually_canonicalMLE_snd_eq_mallowsKappaInv`: characterization of interior empirical
  maximizers and almost-sure eventual closed-form identity for `(canonicalMLE ...).2`.
- `dispersionAsympVar`, `dispersionAsympVar_eq_inv`, `dispersionAsympVar_pos`,
  `tendstoInDistribution_avgKendallDist`, `tendstoInDistribution_mallowsKappaInv_avgKendallDist`,
  `tendstoInDistribution_canonicalMLE_snd`: Fligner--Verducci CLT for $\bar{D}(\pi, \pi_{p_0})$
  and $C^1$ delta-method local asymptotic normality
  $\sqrt{I}(\hat{\theta} - \theta_0) \xrightarrow{d} \mathcal{N}(0, v_J(\theta_0)^{-1})$.
- `dispersionLAN_fin3_witness`: concrete non-vacuity witness on `Fin 3`, `M = 2`,
  `p₀ = ![0.1, 0.4, 0.8]`, `θ₀ = 1`.

## Source correspondence

- `ms.tex`, §3.2 (lines 135--149): score equation and inverse
  mean equation $\hat{\theta} = \kappa^{-1}(\bar{D}(\pi, \pi_p))$.
- `ms.tex`, §3.2 (lines 150--164): Fligner--Verducci closed forms
  for $\kappa(\theta_0)$ and $\sigma^2_{\theta_0}$ and CLT for $\bar{D}(\pi, \pi_{p_0})$.
- `ms.tex`, §3.2 (lines 165--171): delta-method asymptotic normality
  of $\hat{\theta}$ with positive finite asymptotic variance.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_12365

/-! ### 1. Score Equation and Closed-Form Estimating Equation for $\theta$ -/

section ScoreEquation

/-- Algebraic identification $-\bar{D}(s, I, \sigma) - \psi_J'(\theta) / \psi_J(\theta) =
\kappa_J(\theta) - \bar{D}(s, I, \sigma)$. -/
theorem neg_avgKendallDist_sub_mallowsPsiDeriv_div {J : ℕ}
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J)) (θ : ℝ) :
    -avgKendallDist s I σ - mallowsPsiDeriv J θ / mallowsPsi J θ =
      mallowsKappa J θ - avgKendallDist s I σ := by
  rw [mallowsKappa_eq_neg_mallowsPsiDeriv_div]
  ring

/-- Partial derivative of `fixedOrderLogLikCriterion M s I σ p` with respect to $\theta$:
$\frac{\partial}{\partial \theta} f_{(X,\Pi)_I}(p, \theta) = \kappa_J(\theta) -
\bar{D}(\pi, \sigma)$. -/
theorem hasDerivAt_fixedOrderLogLikCriterion_snd {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (σ : Equiv.Perm (Fin J))
    (p : Fin J → ℝ) (θ : ℝ) :
    HasDerivAt (fun t ↦ fixedOrderLogLikCriterion M s I σ p t)
      (mallowsKappa J θ - avgKendallDist s I σ) θ := by
  have hfun : (fun t ↦ fixedOrderLogLikCriterion M s I σ p t) =
      fun t ↦ -t * avgKendallDist s I σ - Real.log (mallowsPsi J t) +
        ∑ j : Fin J, (avgRating s I j * Real.log (p j) +
          ((M : ℝ) - avgRating s I j) * Real.log (1 - p j)) :=
    funext fun t ↦ fixedOrderLogLikCriterion_def M s I σ p t
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ -t * avgKendallDist s I σ) (-avgKendallDist s I σ) θ := by
    simpa using (hasDerivAt_id θ).neg.mul_const (avgKendallDist s I σ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (mallowsPsi J t))
      (mallowsPsiDeriv J θ / mallowsPsi J θ) θ :=
    (hasDerivAt_mallowsPsi J θ).log (mallowsPsi_ne_zero J θ)
  have h3 : HasDerivAt (fun _ : ℝ ↦ ∑ j : Fin J, (avgRating s I j * Real.log (p j) +
      ((M : ℝ) - avgRating s I j) * Real.log (1 - p j))) 0 θ :=
    hasDerivAt_const θ _
  refine ((h1.sub h2).add h3).congr_deriv ?_
  rw [add_zero, neg_avgKendallDist_sub_mallowsPsiDeriv_div]

/-- Partial derivative of `logLikCriterion M s I p` with respect to $\theta$:
$\frac{\partial}{\partial \theta} f_{(X,\Pi)_I}(p, \theta) = \kappa_J(\theta) -
\bar{D}(\pi, \pi_p)$. -/
theorem hasDerivAt_logLikCriterion_snd {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (p : Fin J → ℝ) (θ : ℝ) :
    HasDerivAt (fun t ↦ logLikCriterion M s I p t)
      (mallowsKappa J θ - avgKendallDist s I (consensusRanking p)) θ := by
  simpa only [logLikCriterion_def] using
    hasDerivAt_fixedOrderLogLikCriterion_snd M s I (consensusRanking p) p θ

/-- Score equation for $\theta$: $\frac{\partial}{\partial \theta} f_{(X,\Pi)_I}(p, \theta) = 0$
if and only if $\bar{D}(\pi, \pi_p) = \kappa_J(\theta)$. -/
theorem deriv_logLikCriterion_snd_eq_zero_iff {J : ℕ} (M : ℕ)
    (s : ℕ → MallowsBinomialSample J) (I : ℕ) (p : Fin J → ℝ) (θ : ℝ) :
    deriv (fun t ↦ logLikCriterion M s I p t) θ = 0 ↔
      avgKendallDist s I (consensusRanking p) = mallowsKappa J θ := by
  rw [(hasDerivAt_logLikCriterion_snd M s I p θ).deriv, sub_eq_zero, eq_comm]

/-- Inverse-mean solution of the score equation for $2 \le J$ and
$\bar{D}(\pi, \pi_p) \in (0, \binom{J}{2})$:
$\frac{\partial}{\partial \theta} f_{(X,\Pi)_I}(p, \theta) = 0$ if and only if
$\theta = \kappa_J^{-1}(\bar{D}(\pi, \pi_p))$. -/
theorem deriv_logLikCriterion_snd_eq_zero_iff_eq_mallowsKappaInv {J : ℕ} (hJ : 2 ≤ J)
    (M : ℕ) (s : ℕ → MallowsBinomialSample J) (I : ℕ) (p : Fin J → ℝ)
    (hd : avgKendallDist s I (consensusRanking p) ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ))
    (θ : ℝ) :
    deriv (fun t ↦ logLikCriterion M s I p t) θ = 0 ↔
      θ = mallowsKappaInv J (avgKendallDist s I (consensusRanking p)) := by
  rw [deriv_logLikCriterion_snd_eq_zero_iff]
  constructor
  · intro h
    rw [h, mallowsKappaInv_mallowsKappa hJ]
  · rintro rfl
    exact (mallowsKappa_mallowsKappaInv hJ hd).symm

/-- Fligner--Verducci closed-form expressions for $\kappa_J(\theta)$ and $v_J(\theta)$ when
$\theta > 0$, together with smoothness, positivity, strict anti-monotonicity of $\kappa_J$, and
strict positivity of $v_J$ for $2 \le J$. -/
theorem mallowsKappa_closedForm_of_pos {J : ℕ} (hJ : 2 ≤ J) {θ : ℝ} (hθ : 0 < θ) :
    mallowsKappa J θ =
      (J : ℝ) * Real.exp (-θ) / (1 - Real.exp (-θ)) -
        ∑ j ∈ Finset.Icc 1 J,
          (j : ℝ) * Real.exp (-(j : ℝ) * θ) / (1 - Real.exp (-(j : ℝ) * θ)) ∧
    mallowsVar J θ =
      (J : ℝ) * Real.exp (-θ) / (1 - Real.exp (-θ)) ^ 2 -
        ∑ j ∈ Finset.Icc 1 J,
          (j : ℝ) ^ 2 * Real.exp (-(j : ℝ) * θ) / (1 - Real.exp (-(j : ℝ) * θ)) ^ 2 ∧
    ContDiff ℝ ⊤ (mallowsPsi J) ∧
    ContDiff ℝ ⊤ (mallowsKappa J) ∧
    StrictAnti (mallowsKappa J) ∧
    0 < mallowsPsi J θ ∧
    mallowsPsiDeriv J θ < 0 ∧
    0 < mallowsPsiDeriv2 J θ ∧
    0 < mallowsKappa J θ ∧
    0 < mallowsVar J θ :=
  ⟨mallowsKappa_eq_sub_sum J hθ.ne', mallowsVar_eq_sub_sum J hθ.ne', contDiff_mallowsPsi J,
    contDiff_mallowsKappa J, strictAnti_mallowsKappa hJ, mallowsPsi_pos J θ,
    mallowsPsiDeriv_lt_zero hJ θ, mallowsPsiDeriv2_pos hJ θ, mallowsKappa_pos hJ θ,
    mallowsVar_pos hJ θ⟩

end ScoreEquation

/-! ### 2. Characterization of the Dispersion MLE $\hat{\theta}$ -/

section DispersionMLECharacterization

/-- Any empirical maximizer $x^* = (p^*, \theta^*)$ of `logLikCriterion M s I` on
$\{x \in [a, b]^J \times [c, d] \mid \forall j, x.1\ j \in (0, 1)\}$ with $2 \le J$ and
$\theta^* \in (c, d)$ satisfies $\bar{D}(s, I, \pi_{p^*}) = \kappa_J(\theta^*) \in
(0, \binom{J}{2})$ and $\theta^* = \kappa_J^{-1}(\bar{D}(s, I, \pi_{p^*}))$. -/
theorem eq_mallowsKappaInv_of_isEmpiricalMaximizerOn_logLikCriterion {J M : ℕ} (hJ : 2 ≤ J)
    {a b c d : ℝ} {s : ℕ → MallowsBinomialSample J} {I : ℕ} {xStar : (Fin J → ℝ) × ℝ}
    (hmax : IsEmpiricalMaximizerOn {x ∈ paramBox J a b c d | ∀ j, x.1 j ∈ Set.Ioo 0 1}
      (fun x ↦ logLikCriterion M s I x.1 x.2) xStar)
    (hθ : xStar.2 ∈ Set.Ioo c d) :
    avgKendallDist s I (consensusRanking xStar.1) = mallowsKappa J xStar.2 ∧
      avgKendallDist s I (consensusRanking xStar.1) ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) ∧
      xStar.2 = mallowsKappaInv J (avgKendallDist s I (consensusRanking xStar.1)) := by
  have hloc : IsLocalMax (fun t ↦ logLikCriterion M s I xStar.1 t) xStar.2 := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hθ) fun t ht ↦ ?_
    have hmem : (xStar.1, t) ∈ {x ∈ paramBox J a b c d | ∀ j, x.1 j ∈ Set.Ioo 0 1} :=
      ⟨mem_paramBox_iff.mpr ⟨(mem_paramBox_iff.mp hmax.1.1).1, ⟨ht.1.le, ht.2.le⟩⟩, hmax.1.2⟩
    exact hmax.2 (xStar.1, t) hmem
  have hderiv0 : mallowsKappa J xStar.2 - avgKendallDist s I (consensusRanking xStar.1) = 0 :=
    hloc.hasDerivAt_eq_zero (hasDerivAt_logLikCriterion_snd M s I xStar.1 xStar.2)
  have hkap_eq : avgKendallDist s I (consensusRanking xStar.1) = mallowsKappa J xStar.2 := by
    linarith
  have hd_mem :
      avgKendallDist s I (consensusRanking xStar.1) ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) := by
    rw [hkap_eq]
    exact ⟨mallowsKappa_pos hJ xStar.2, mallowsKappa_lt_choose_two hJ xStar.2⟩
  refine ⟨hkap_eq, hd_mem, ?_⟩
  rw [hkap_eq, mallowsKappaInv_mallowsKappa hJ xStar.2]

/-- Almost surely for all sufficiently large sample sizes $I$, the dispersion component
`(canonicalMLE J M a b c d I ω).2` lies in $(c, d)$, the sample-average Kendall's $\tau$ distance
$\bar{D}(\omega, I, \pi_{p_0})$ lies in $(0, \binom{J}{2})$, and
$(\mathrm{canonicalMLE}\ J\ M\ a\ b\ c\ d\ I\ \omega).2 =
\kappa_J^{-1}(\bar{D}(\omega, I, \pi_{p_0}))$. -/
theorem ae_eventually_canonicalMLE_snd_eq_mallowsKappaInv {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) :
    ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ I in atTop,
      (canonicalMLE J M a b c d I ω).2 ∈ Set.Ioo c d ∧
      avgKendallDist ω I (consensusRanking p₀) ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) ∧
      (canonicalMLE J M a b c d I ω).2 =
        mallowsKappaInv J (avgKendallDist ω I (consensusRanking p₀)) := by
  filter_upwards [ae_tendsto_canonicalMLE hJ hM ha hb hc hp₀ hθ₀,
    ae_eventually_distinct_and_isEmpiricalMaximizerOn_canonicalMLE hJ hM ha hb hc hp₀ hθ₀
      hp₀_pw] with ω htendω hmaxω
  have htend_snd : Tendsto (fun I ↦ (canonicalMLE J M a b c d I ω).2) atTop (𝓝 θ₀) :=
    continuous_snd.continuousAt.tendsto.comp htendω
  filter_upwards [htend_snd.eventually (isOpen_Ioo.mem_nhds hθ₀), hmaxω] with I hθI hmaxI
  obtain ⟨_, hd_mem, hθ_eq⟩ := eq_mallowsKappaInv_of_isEmpiricalMaximizerOn_logLikCriterion hJ
    hmaxI.2.2.2.2 hθI
  rw [hmaxI.2.1] at hd_mem hθ_eq
  exact ⟨hθI, hd_mem, hθ_eq⟩

end DispersionMLECharacterization

/-! ### 3. CLT for $\bar{D}(\pi, \pi_{p_0})$ and Delta-Method LAN for $\hat{\theta}$ -/

section DispersionLAN

/-- Asymptotic variance
$\sigma^2_{\theta_0} \big[(\kappa_J^{-1})'(\kappa_J(\theta_0))\big]^2 =
v_J(\theta_0) \cdot (-v_J(\theta_0)^{-1})^2$ of $\sqrt{I}(\hat{\theta} - \theta_0)$. -/
noncomputable def dispersionAsympVar (J : ℕ) (θ₀ : ℝ) : ℝ :=
  mallowsVar J θ₀ * (-(mallowsVar J θ₀)⁻¹) ^ 2

/-- Definitional unfolding of `dispersionAsympVar`. -/
theorem dispersionAsympVar_def (J : ℕ) (θ₀ : ℝ) :
    dispersionAsympVar J θ₀ = mallowsVar J θ₀ * (-(mallowsVar J θ₀)⁻¹) ^ 2 := by
  rw [dispersionAsympVar]

/-- Simplification `dispersionAsympVar J θ₀ = (mallowsVar J θ₀)⁻¹`. -/
theorem dispersionAsympVar_eq_inv (J : ℕ) (θ₀ : ℝ) :
    dispersionAsympVar J θ₀ = (mallowsVar J θ₀)⁻¹ := by
  rw [dispersionAsympVar_def, neg_sq, sq]
  rcases eq_or_ne (mallowsVar J θ₀) 0 with h0 | hne
  · simp [h0]
  · field_simp [hne]

/-- Strict positivity `0 < dispersionAsympVar J θ₀` for `2 ≤ J`. -/
theorem dispersionAsympVar_pos {J : ℕ} (hJ : 2 ≤ J) (θ₀ : ℝ) :
    0 < dispersionAsympVar J θ₀ := by
  rw [dispersionAsympVar_eq_inv]
  exact inv_pos.mpr (mallowsVar_pos hJ θ₀)

private lemma iIndepFun_ranking_mallowsBinomialInfiniteMeasure {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] (p₀ : Fin J → ℝ) (θ₀ : ℝ) :
    iIndepFun (fun (i : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦ (ω i).2)
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀) := by
  rw [mallowsBinomialInfiniteMeasure_def]
  exact (TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ mallowsBinomialMeasure J M p₀ θ₀)).comp
    (fun _ z ↦ z.2) (fun _ ↦ measurable_snd)

private lemma hasLaw_ranking_mallowsBinomialInfiniteMeasure {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] (p₀ : Fin J → ℝ) (θ₀ : ℝ) (i : ℕ) :
    HasLaw (fun ω : ℕ → MallowsBinomialSample J ↦ (ω i).2)
      (mallowsMeasure J (consensusRanking p₀) θ₀)
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀) := by
  rw [mallowsBinomialInfiniteMeasure_def]
  have hmp1 := measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ mallowsBinomialMeasure J M p₀ θ₀) i
  have hmp2 : MeasurePreserving Prod.snd (mallowsBinomialMeasure J M p₀ θ₀)
      (mallowsMeasure J (consensusRanking p₀) θ₀) := by
    rw [mallowsBinomialMeasure_def]
    exact MeasureTheory.measurePreserving_snd
  exact (hmp2.comp hmp1).hasLaw

/-- Central limit theorem for the sample-average Kendall's $\tau$ distance around $\pi_{p_0}$:
$\sqrt{I}\big(\bar{D}(\pi, \pi_{p_0}) - \kappa_J(\theta_0)\big) \xrightarrow{d}
\mathcal{N}(0, v_J(\theta_0))$. -/
theorem tendstoInDistribution_avgKendallDist {J M : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (⟨mallowsVar J θ₀, mallowsVar_nonneg J θ₀⟩ : ℝ≥0)) P') :
    TendstoInDistribution
      (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
        √(I : ℝ) * (avgKendallDist ω I (consensusRanking p₀) - mallowsKappa J θ₀))
      atTop Z (fun _ ↦ mallowsBinomialInfiniteMeasure J M p₀ θ₀) P' := by
  simpa only [avgKendallDist_def] using
    tendstoInDistribution_sampleMean_kendallTauDist_mallowsMeasure J (consensusRanking p₀) θ₀
      (iIndepFun_ranking_mallowsBinomialInfiniteMeasure p₀ θ₀)
      (hasLaw_ranking_mallowsBinomialInfiniteMeasure p₀ θ₀) hZ

private lemma measurable_avgKendallDist {J : ℕ} [MeasurableSpace (Equiv.Perm (Fin J))]
    [MeasurableSingletonClass (Equiv.Perm (Fin J))] (I : ℕ) (σ : Equiv.Perm (Fin J)) :
    Measurable (fun ω : ℕ → MallowsBinomialSample J ↦ avgKendallDist ω I σ) := by
  have hdist : Measurable (fun τ : Equiv.Perm (Fin J) ↦ (kendallTauDist τ σ : ℝ)) :=
    Measurable.of_discrete
  have hterm : ∀ i : ℕ,
      Measurable (fun ω : ℕ → MallowsBinomialSample J ↦ (kendallTauDist (ω i).2 σ : ℝ)) :=
    fun i ↦ hdist.comp (measurable_snd.comp (measurable_pi_apply i))
  have hfun : (fun ω : ℕ → MallowsBinomialSample J ↦ avgKendallDist ω I σ) =
      fun ω ↦ (I : ℝ)⁻¹ * ∑ i ∈ Finset.range I, (kendallTauDist (ω i).2 σ : ℝ) :=
    funext fun ω ↦ avgKendallDist_def ω I σ
  rw [hfun]
  exact measurable_const.mul (Finset.measurable_sum (Finset.range I) fun i _ ↦ hterm i)

private lemma measurable_mallowsKappaInv {J : ℕ} (hJ : 2 ≤ J) :
    Measurable (mallowsKappaInv J) := by
  classical
  have hpiece : mallowsKappaInv J =
      (Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)).piecewise (mallowsKappaInv J) 0 := by
    ext u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ)
    · simp [hu]
    · simp [mallowsKappaInv_def, hu]
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise
    (continuousOn_mallowsKappaInv hJ) continuousOn_const measurableSet_Ioo

private lemma continuous_mallowsVar (J : ℕ) : Continuous (mallowsVar J) := by
  have hfun : mallowsVar J =
      fun θ ↦ mallowsPsiDeriv2 J θ / mallowsPsi J θ - mallowsKappa J θ ^ 2 :=
    funext (mallowsVar_eq_secondMoment_sub_sq J)
  rw [hfun]
  have hd2_eq : mallowsPsiDeriv2 J =
      fun θ ↦ ∑ σ : Equiv.Perm (Fin J),
        (PaperLib.Equiv.Perm.invCount σ : ℝ) ^ 2 *
          Real.exp (-θ * (PaperLib.Equiv.Perm.invCount σ : ℝ)) :=
    funext (mallowsPsiDeriv2_def J)
  have hd2 : Continuous (mallowsPsiDeriv2 J) := by
    rw [hd2_eq]
    exact continuous_finsetSum Finset.univ fun σ _ ↦
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.mul continuous_const))
  exact (hd2.div (contDiff_mallowsPsi J).continuous (mallowsPsi_ne_zero J)).sub
    ((continuous_mallowsKappa J).pow 2)

/-- $C^1$ delta-method central limit theorem for the oracle inverse-mean estimator
$\kappa_J^{-1}(\bar{D}(\pi, \pi_{p_0}))$: for `2 ≤ J`,
$\sqrt{I}\big(\kappa_J^{-1}(\bar{D}(\pi, \pi_{p_0})) - \theta_0\big) \xrightarrow{d}
\mathcal{N}\big(0, \mathrm{dispersionAsympVar}\ J\ \theta_0\big)$. -/
theorem tendstoInDistribution_mallowsKappaInv_avgKendallDist {J M : ℕ} (hJ : 2 ≤ J)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    (p₀ : Fin J → ℝ) (θ₀ : ℝ) {Z : Ω' → ℝ} {W : Ω'' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (⟨mallowsVar J θ₀, mallowsVar_nonneg J θ₀⟩ : ℝ≥0)) P')
    (hW : HasLaw W (gaussianReal 0
      (⟨dispersionAsympVar J θ₀, (dispersionAsympVar_pos hJ θ₀).le⟩ : ℝ≥0)) P'') :
    TendstoInDistribution
      (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
        √(I : ℝ) * (mallowsKappaInv J (avgKendallDist ω I (consensusRanking p₀)) - θ₀))
      atTop W (fun _ ↦ mallowsBinomialInfiniteMeasure J M p₀ θ₀) P'' := by
  let μ : ℝ := mallowsKappa J θ₀
  let g' : ℝ → ℝ := fun u ↦ -(mallowsVar J (mallowsKappaInv J u))⁻¹
  have hμ_mem : μ ∈ Set.Ioo (0 : ℝ) (J.choose 2 : ℝ) :=
    ⟨mallowsKappa_pos hJ θ₀, mallowsKappa_lt_choose_two hJ θ₀⟩
  have hg'_at_μ : g' μ = -(mallowsVar J θ₀)⁻¹ := by
    simp [g', μ, mallowsKappaInv_mallowsKappa hJ θ₀]
  have hg'_cont : ContinuousAt g' μ := by
    have hinv_cont := continuousAt_mallowsKappaInv hJ hμ_mem
    have hvar_cont : ContinuousAt (fun u ↦ mallowsVar J (mallowsKappaInv J u)) μ :=
      (continuous_mallowsVar J).continuousAt.comp hinv_cont
    have hne : mallowsVar J (mallowsKappaInv J μ) ≠ 0 :=
      (mallowsVar_pos hJ _).ne'
    exact (hvar_cont.inv₀ hne).neg
  have hv_eq : (g' μ ^ 2 * ((⟨mallowsVar J θ₀, mallowsVar_nonneg J θ₀⟩ : ℝ≥0) : ℝ)).toNNReal =
      (⟨dispersionAsympVar J θ₀, (dispersionAsympVar_pos hJ θ₀).le⟩ : ℝ≥0) := by
    ext
    simp only [hg'_at_μ, dispersionAsympVar_def, mul_comm (mallowsVar J θ₀), Real.coe_toNNReal']
    exact max_eq_left (mul_nonneg (sq_nonneg _) (mallowsVar_nonneg J θ₀))
  have hdelta := tendstoInDistribution_mul_sub_gaussianReal_of_hasDerivAt
    (r := fun I : ℕ ↦ √(I : ℝ))
    (T := fun I ω ↦ avgKendallDist ω I (consensusRanking p₀))
    (μ_seq := fun _ : ℕ ↦ μ)
    (g := mallowsKappaInv J) (g' := g')
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    tendsto_const_nhds
    (tendstoInDistribution_avgKendallDist (M := M) p₀ θ₀ hZ)
    hZ
    (fun I ↦ ((measurable_mallowsKappaInv hJ).comp
      (measurable_avgKendallDist I (consensusRanking p₀))).aemeasurable)
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hμ_mem) fun u hu ↦
      hasDerivAt_mallowsKappaInv hJ hu)
    hg'_cont
    (hv_eq ▸ hW)
  dsimp only [μ] at hdelta
  simpa only [mallowsKappaInv_mallowsKappa hJ θ₀] using hdelta

private lemma tendstoInDistribution_congr_of_ae_eventuallyEq {Ω Ω' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X Y : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    (hY : ∀ I, AEMeasurable (Y I) P)
    (heq : ∀ᵐ ω ∂P, ∀ᶠ I in atTop, Y I ω = X I ω) :
    TendstoInDistribution Y atTop Z (fun _ ↦ P) P' := by
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hXZ hY fun ε _ ↦ ?_
  let E : ℕ → Set Ω := fun I ↦ {ω | ∃ k ≥ I, Y k ω ≠ X k ω}
  have hE_anti : Antitone E := fun I₁ I₂ hle ω ⟨k, hk, hne⟩ ↦ ⟨k, hle.trans hk, hne⟩
  have hE_meas : ∀ I : ℕ, NullMeasurableSet (E I) P := fun I ↦ by
    have hE_eq : E I = ⋃ (k : ℕ) (_ : I ≤ k), {ω | Y k ω ≠ X k ω} := by
      ext ω
      simp [E]
    rw [hE_eq]
    exact NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦
      (nullMeasurableSet_eq_fun (hY k) (hXZ.forall_aemeasurable k)).compl
  have hE_inter : (⋂ I, E I) ⊆ {ω | ∀ᶠ I in atTop, Y I ω = X I ω}ᶜ := by
    intro ω hω hev
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨k, hk, hne⟩ := Set.mem_iInter.mp hω N
    exact hne (hN k hk)
  have hE_lim : Tendsto (fun I ↦ P.real (E I)) atTop (𝓝 0) := by
    have hP0 : P (⋂ I, E I) = 0 := measure_mono_null hE_inter heq
    have htend_enn : Tendsto (fun I ↦ P (E I)) atTop (𝓝 0) := by
      rw [← hP0]
      exact tendsto_measure_iInter_atTop hE_meas hE_anti ⟨0, measure_ne_top P (E 0)⟩
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_enn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE_lim
    (fun _ ↦ measureReal_nonneg) fun I ↦ measureReal_mono fun ω hω ↦ ?_
  refine ⟨I, le_rfl, fun hYX ↦ ?_⟩
  change ε ≤ dist (Y I ω) (X I ω) at hω
  rw [hYX, dist_self] at hω
  linarith

/-- **Coordinate-wise local asymptotic normality of the dispersion MLE $\hat{\theta}$**:
under `mallowsBinomialInfiniteMeasure J M p₀ θ₀` with $2 \le J$, $1 \le M$,
$p_{0j} \in (a, b) \subseteq [0, 1]$ pairwise distinct, and
$\theta_0 \in (c, d) \subset [0, \infty)$,
$$\sqrt{I}\big((\mathrm{canonicalMLE}\ J\ M\ a\ b\ c\ d\ I\ \omega).2 - \theta_0\big)
\xrightarrow{d} \mathcal{N}\big(0, \mathrm{dispersionAsympVar}\ J\ \theta_0\big).$$ -/
theorem tendstoInDistribution_canonicalMLE_snd {J M : ℕ}
    (hJ : 2 ≤ J) (hM : 1 ≤ M)
    [MeasurableSpace (Equiv.Perm (Fin J))] [MeasurableSingletonClass (Equiv.Perm (Fin J))]
    {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hc : 0 ≤ c)
    {p₀ : Fin J → ℝ} {θ₀ : ℝ} (hp₀ : ∀ j, p₀ j ∈ Set.Ioo a b) (hθ₀ : θ₀ ∈ Set.Ioo c d)
    (hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k) {Z : Ω' → ℝ} {W : Ω'' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (⟨mallowsVar J θ₀, mallowsVar_nonneg J θ₀⟩ : ℝ≥0)) P')
    (hW : HasLaw W (gaussianReal 0
      (⟨dispersionAsympVar J θ₀, (dispersionAsympVar_pos hJ θ₀).le⟩ : ℝ≥0)) P'') :
    TendstoInDistribution
      (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample J) ↦
        √(I : ℝ) * ((canonicalMLE J M a b c d I ω).2 - θ₀))
      atTop W (fun _ ↦ mallowsBinomialInfiniteMeasure J M p₀ θ₀) P'' := by
  have heq : ∀ᵐ ω ∂mallowsBinomialInfiniteMeasure J M p₀ θ₀, ∀ᶠ k : ℕ in atTop,
      √(k : ℝ) * ((canonicalMLE J M a b c d k ω).2 - θ₀) =
        √(k : ℝ) * (mallowsKappaInv J (avgKendallDist ω k (consensusRanking p₀)) - θ₀) := by
    filter_upwards [ae_eventually_canonicalMLE_snd_eq_mallowsKappaInv hJ hM ha hb hc hp₀ hθ₀
      hp₀_pw] with ω hω
    filter_upwards [hω] with k hk
    rw [hk.2.2]
  have hmeas : ∀ k : ℕ, AEMeasurable
      (fun ω : ℕ → MallowsBinomialSample J ↦
        √(k : ℝ) * ((canonicalMLE J M a b c d k ω).2 - θ₀))
      (mallowsBinomialInfiniteMeasure J M p₀ θ₀) := fun k ↦
    (measurable_const.mul
      ((measurable_snd.comp
        (measurable_canonicalMLE J M a b c d k)).sub measurable_const)).aemeasurable
  exact tendstoInDistribution_congr_of_ae_eventuallyEq
    (tendstoInDistribution_mallowsKappaInv_avgKendallDist hJ p₀ θ₀ hZ hW) hmeas heq

end DispersionLAN

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain witness on `Fin 3`, `M = 2`, `p₀ = ![0.1, 0.4, 0.8]`, `θ₀ = 1`
verifying strict positivity of `dispersionAsympVar 3 1`, the Fligner--Verducci closed form for
`mallowsKappa 3 1`, almost-sure eventual closed-form representation of `(canonicalMLE ...).2`,
and weak convergence $\sqrt{I}(\hat{\theta} - 1) \xrightarrow{d} \mathcal{N}(0, v_3(1)^{-1})$. -/
theorem dispersionLAN_fin3_witness :
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
    let p₀ : Fin 3 → ℝ := ![0.1, 0.4, 0.8]
    let θ₀ : ℝ := 1
    0 < dispersionAsympVar 3 θ₀ ∧
      dispersionAsympVar 3 θ₀ = (mallowsVar 3 θ₀)⁻¹ ∧
      mallowsKappa 3 θ₀ =
        (3 : ℝ) * Real.exp (-θ₀) / (1 - Real.exp (-θ₀)) -
          ∑ j ∈ (Finset.Icc 1 3 : Finset ℕ),
            (j : ℝ) * Real.exp (-(j : ℝ) * θ₀) / (1 - Real.exp (-(j : ℝ) * θ₀)) ∧
      (∀ᵐ ω ∂mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀, ∀ᶠ I in atTop,
        (canonicalMLE 3 2 0 1 0 5 I ω).2 =
          mallowsKappaInv 3 (avgKendallDist ω I (consensusRanking p₀))) ∧
      ∀ {Ω' Ω'' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
        {Z : Ω' → ℝ} {W : Ω'' → ℝ},
        HasLaw Z (gaussianReal 0 (⟨mallowsVar 3 θ₀, mallowsVar_nonneg 3 θ₀⟩ : ℝ≥0)) P' →
        HasLaw W (gaussianReal 0
          (⟨dispersionAsympVar 3 θ₀, (dispersionAsympVar_pos (by decide) θ₀).le⟩ : ℝ≥0)) P'' →
        TendstoInDistribution
          (fun (I : ℕ) (ω : ℕ → MallowsBinomialSample 3) ↦
            √(I : ℝ) * ((canonicalMLE 3 2 0 1 0 5 I ω).2 - θ₀))
          atTop W (fun _ ↦ mallowsBinomialInfiniteMeasure 3 2 p₀ θ₀) P'' := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  let p₀ : Fin 3 → ℝ := ![0.1, 0.4, 0.8]
  let θ₀ : ℝ := 1
  have hp₀ : ∀ j : Fin 3, p₀ j ∈ Set.Ioo (0 : ℝ) 1 := by
    intro j
    fin_cases j <;> norm_num [p₀]
  have hθ₀ : θ₀ ∈ Set.Ioo (0 : ℝ) 5 := by norm_num [θ₀]
  have hp₀_pw : Pairwise fun j k ↦ p₀ j ≠ p₀ k := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> norm_num [p₀]
  have hae := ae_eventually_canonicalMLE_snd_eq_mallowsKappaInv
    (J := 3) (M := 2) (by decide) (by decide) le_rfl le_rfl le_rfl hp₀ hθ₀ hp₀_pw
  refine ⟨dispersionAsympVar_pos (by decide) θ₀, dispersionAsympVar_eq_inv 3 θ₀,
    mallowsKappa_eq_sub_sum 3 one_ne_zero, ?_, fun hZ hW ↦
    tendstoInDistribution_canonicalMLE_snd
      (J := 3) (M := 2) (by decide) (by decide) le_rfl le_rfl le_rfl hp₀ hθ₀ hp₀_pw hZ hW⟩
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with I hI
  exact hI.2.2

end Witness

end Papers.arxiv_2206_12365
