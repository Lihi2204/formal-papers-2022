module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GaussianLinearForm
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Papers.arxiv_2205_00336.Defs

import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Oracle Estimator Calculus, Stein Risk Decompositions, and High-Probability Class Bounds

Formalizes Tweedie's formula, Stein's lemma for locally absolutely continuous functions, the risk
decompositions `\eqref{risk-sum}` and `\eqref{risk-integral}`, James–Stein linear ERM optimality,
Proposition `\ref{prop-abscont}` and the sawtooth counterexample, Proposition
`\ref{prop-optimalproperties}`, and Lemma `\ref{lemma-prob}` (plus `classD0` and `classC0`
counterparts) from `arXiv:2205.00336` under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

section Helpers

private lemma fin_univ_nonempty {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩

private lemma le_sampleMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {a : ℝ} (h : ∀ i, a ≤ x i) :
    a ≤ sampleMin hn x := Finset.le_inf' _ x fun i _ ↦ h i

private lemma sampleMax_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) {a : ℝ} (h : ∀ i, x i ≤ a) :
    sampleMax hn x ≤ a := Finset.sup'_le _ x fun i _ ↦ h i

private lemma exists_eq_sampleMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMin hn x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x; ⟨i, hi.symm⟩

private lemma exists_eq_sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMax hn x :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x; ⟨i, hi.symm⟩

private lemma sampleMean_eq {n : ℕ} (x : Fin n → ℝ) : sampleMean x = (n : ℝ)⁻¹ * ∑ i, x i := rfl
private lemma sampleSS_eq {n : ℕ} (x : Fin n → ℝ) :
    sampleSS x = ∑ i, (x i - sampleMean x) ^ 2 := rfl
private lemma jamesSteinB_eq (σ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    jamesSteinB σ x = 1 - (n : ℝ) * σ ^ 2 / sampleSS x := rfl
private lemma jamesSteinA_eq (σ : ℝ) {n : ℕ} (x : Fin n → ℝ) :
    jamesSteinA σ x = (1 - jamesSteinB σ x) * sampleMean x := rfl
private lemma jamesSteinHat_eq (σ : ℝ) {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    jamesSteinHat σ x t = jamesSteinA σ x + jamesSteinB σ x * t := rfl

private lemma ae_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) {p : ℝ → Prop}
    (hp : ∀ᵐ z ∂μ, p z) : ∀ᵐ ω ∂P, p (X ω) := by
  let N := toMeasurable μ {z | ¬ p z}
  have hPN : P (X ⁻¹' N) = 0 := by
    have hmap : Measure.map X P N = μ N := by rw [hX.map_eq]
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable (measurableSet_toMeasurable _ _),
      measure_toMeasurable, ae_iff.mp hp] at hmap
    exact hmap
  exact ae_iff.mpr (measure_mono_null (fun _ (hω : ¬ p (X _)) ↦
    subset_toMeasurable μ {z | ¬ p z} hω) hPN)

end Helpers

/-! ### 1. Tweedie's Formula, Mixture Calculus, and Oracle Tail Limits -/

section TweedieAndLimits

/-- Derivative of the Gaussian density $\phi_\sigma$ at `x`:
$\phi_\sigma'(x) = -(x / \sigma^2) \phi_\sigma(x)$. -/
theorem hasDerivAt_phiSigma (σ x : ℝ) :
    HasDerivAt (phiSigma σ) (-x / σ ^ 2 * phiSigma σ x) x := by
  rw [funext (phiSigma_def σ)]
  simpa [coe_sigmaSq, sub_zero, phiSigma_def] using
    TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 (sigmaSq σ) x

/-- Pointwise derivative value of $\phi_\sigma$ at `x`. -/
theorem deriv_phiSigma (σ x : ℝ) :
    deriv (phiSigma σ) x = -x / σ ^ 2 * phiSigma σ x :=
  (hasDerivAt_phiSigma σ x).deriv

/-- Derivative of the empirical Gaussian mixture density $f_\theta$ at `x`. -/
theorem hasDerivAt_mixtureDensity (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (mixtureDensity σ θ)
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - x) / σ ^ 2 * phiSigma σ (x - θ i)) x := by
  rw [funext (mixtureDensity_def σ θ)]
  have hterm : ∀ i : Fin n, HasDerivAt (fun y ↦ phiSigma σ (y - θ i))
      ((θ i - x) / σ ^ 2 * phiSigma σ (x - θ i)) x := fun i ↦ by
    simpa [Function.comp_def, neg_sub, mul_one] using
      (hasDerivAt_phiSigma σ (x - θ i)).comp x ((hasDerivAt_id x).sub_const (θ i))
  simpa using (HasDerivAt.sum fun i _ ↦ hterm i).const_mul ((n : ℝ)⁻¹)

/-- Pointwise derivative value of the empirical Gaussian mixture density $f_\theta$ at `x`. -/
theorem deriv_mixtureDensity (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) (x : ℝ) :
    deriv (mixtureDensity σ θ) x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - x) / σ ^ 2 * phiSigma σ (x - θ i) :=
  (hasDerivAt_mixtureDensity σ θ x).deriv

/-- Tweedie's formula \eqref{Tweedie} for the finite-mixture oracle estimator $d^*(x)$:
$d^*(x) = x + \sigma^2 f_\theta'(x) / f_\theta(x)$. -/
theorem oracleEst_eq_tweedie {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) (x : ℝ) :
    oracleEst σ θ x = x + σ ^ 2 * (deriv (mixtureDensity σ θ) x / mixtureDensity σ θ x) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hden : ∑ i : Fin n, phiSigma σ (x - θ i) ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ phiSigma_pos hσ _) (fin_univ_nonempty hn)).ne'
  have hsym : ∀ i : Fin n, phiSigma σ (θ i - x) = phiSigma σ (x - θ i) := fun i ↦ by
    rw [← neg_sub x (θ i), phiSigma_neg]
  rw [deriv_mixtureDensity, mixtureDensity_apply, oracleEst_apply]
  simp_rw [hsym, mul_div_mul_left _ _ (inv_ne_zero hn_ne)]
  have hnum : ∑ i : Fin n, (θ i - x) / σ ^ 2 * phiSigma σ (x - θ i) =
      ((∑ i : Fin n, θ i * phiSigma σ (x - θ i)) - x * ∑ i : Fin n, phiSigma σ (x - θ i)) /
        σ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hnum, div_div, mul_comm (σ ^ 2) (∑ i, _), ← div_div,
    mul_div_cancel₀ _ (pow_ne_zero 2 hσ.ne'), sub_div, mul_div_cancel_right₀ _ hden]
  ring

private lemma phiSigma_div_phiSigma_eq {σ : ℝ} (hσ : 0 < σ) (a b x : ℝ) :
    phiSigma σ (x - a) / phiSigma σ (x - b) =
      Real.exp ((a - b) * (2 * x - (a + b)) / (2 * σ ^ 2)) := by
  have hc : (√(2 * π * σ ^ 2))⁻¹ ≠ 0 := (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  rw [phiSigma_eq, phiSigma_eq, mul_div_mul_left _ _ hc, ← Real.exp_sub]
  congr 1; have hσ_ne : σ ≠ 0 := hσ.ne'; field_simp [hσ_ne]; ring

private lemma oracleEst_sub_eq_ratio {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (c x : ℝ) :
    oracleEst σ θ x - c =
      (∑ i : Fin n, (θ i - c) * (phiSigma σ (x - θ i) / phiSigma σ (x - c))) /
        ∑ i : Fin n, phiSigma σ (x - θ i) / phiSigma σ (x - c) := by
  have hpc : phiSigma σ (x - c) ≠ 0 := (phiSigma_pos hσ _).ne'
  have hc : c = ∑ i : Fin n, oracleWeight σ θ x i * c := by
    rw [← Finset.sum_mul, sum_oracleWeight_eq_one hσ hn θ x, one_mul]
  calc oracleEst σ θ x - c
      = ∑ i : Fin n, oracleWeight σ θ x i * (θ i - c) := by
        rw [oracleEst_eq_sum_oracleWeight]
        conv_lhs => rhs; rw [hc]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : Fin n, phiSigma σ (x - θ i) * (θ i - c)) /
          ∑ i : Fin n, phiSigma σ (x - θ i) := by
        simp_rw [oracleWeight_def, div_mul_eq_mul_div, ← Finset.sum_div]
    _ = ((∑ i : Fin n, phiSigma σ (x - θ i) * (θ i - c)) / phiSigma σ (x - c)) /
          ((∑ i : Fin n, phiSigma σ (x - θ i)) / phiSigma σ (x - c)) :=
        (div_div_div_cancel_right₀ hpc _ _).symm
    _ = _ := by
        congr 1
        · rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        · rw [Finset.sum_div]

private lemma oracleEst_tendsto_extremum {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) (c : ℝ) (F : Filter ℝ) (hc_mem : ∃ i₀ : Fin n, θ i₀ = c)
    (hlim : ∀ i : Fin n, θ i ≠ c →
      Tendsto (fun x ↦ phiSigma σ (x - θ i) / phiSigma σ (x - c)) F (𝓝 0)) :
    Tendsto (oracleEst σ θ) F (𝓝 c) := by
  obtain ⟨i₀, hi₀⟩ := hc_mem
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ θ i = c
  have hS_pos : (0 : ℝ) < S.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩)
  let r : Fin n → ℝ → ℝ := fun i x ↦ phiSigma σ (x - θ i) / phiSigma σ (x - c)
  have hr_lim : ∀ i : Fin n, Tendsto (fun x ↦ (θ i - c) * r i x) F (𝓝 0) := fun i ↦ by
    by_cases heq : θ i = c
    · simp [heq, tendsto_const_nhds]
    · simpa using (hlim i heq).const_mul (θ i - c)
  have hden_lim : Tendsto (fun x ↦ ∑ i : Fin n, r i x) F (𝓝 (S.card : ℝ)) := by
    rw [show (S.card : ℝ) = ∑ i : Fin n, (if θ i = c then (1 : ℝ) else 0) by simp [S]]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    split_ifs with heq
    · refine tendsto_const_nhds.congr fun x ↦ ?_
      simp [r, heq, div_self (phiSigma_pos hσ _).ne']
    · exact hlim i heq
  have hnum_lim : Tendsto (fun x ↦ ∑ i : Fin n, (θ i - c) * r i x) F (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hr_lim i
  have hquot := hnum_lim.div hden_lim hS_pos.ne'
  rw [zero_div] at hquot
  simpa only [sub_add_cancel, zero_add] using
    (hquot.congr (fun x ↦ (oracleEst_sub_eq_ratio hσ hn θ c x).symm)).add_const c

/-- As $x \to -\infty$, the oracle estimator $d^*(x)$ converges to $\min_i \theta_i$. -/
theorem oracleEst_tendsto_min {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    Tendsto (oracleEst σ θ) atBot (𝓝 (sampleMin hn θ)) := by
  refine oracleEst_tendsto_extremum hσ hn θ (sampleMin hn θ) atBot
    (exists_eq_sampleMin hn θ) fun i hne ↦ ?_
  have hdiff : 0 < θ i - sampleMin hn θ :=
    sub_pos.mpr (lt_of_le_of_ne (sampleMin_le hn θ i) hne.symm)
  have hexp : Tendsto (fun x ↦ (θ i - sampleMin hn θ) * (2 * x - (θ i + sampleMin hn θ)) /
      (2 * σ ^ 2)) atBot atBot :=
    (((tendsto_id.const_mul_atBot two_pos).atBot_add tendsto_const_nhds).const_mul_atBot
      hdiff).atBot_mul_const (inv_pos.mpr (by positivity)) |>.congr
      fun x ↦ (div_eq_mul_inv _ _).symm
  exact (Real.tendsto_exp_atBot.comp hexp).congr
    fun x ↦ (phiSigma_div_phiSigma_eq hσ (θ i) (sampleMin hn θ) x).symm

/-- As $x \to +\infty$, the oracle estimator $d^*(x)$ converges to $\max_i \theta_i$. -/
theorem oracleEst_tendsto_max {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    Tendsto (oracleEst σ θ) atTop (𝓝 (sampleMax hn θ)) := by
  refine oracleEst_tendsto_extremum hσ hn θ (sampleMax hn θ) atTop
    (exists_eq_sampleMax hn θ) fun i hne ↦ ?_
  have hdiff : θ i - sampleMax hn θ < 0 :=
    sub_neg.mpr (lt_of_le_of_ne (le_sampleMax hn θ i) hne)
  have hexp : Tendsto (fun x ↦ (θ i - sampleMax hn θ) * (2 * x - (θ i + sampleMax hn θ)) /
      (2 * σ ^ 2)) atTop atBot :=
    (((tendsto_id.const_mul_atTop two_pos).atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
      hdiff).atBot_mul_const (inv_pos.mpr (by positivity)) |>.congr
      fun x ↦ (div_eq_mul_inv _ _).symm
  exact (Real.tendsto_exp_atBot.comp hexp).congr
    fun x ↦ (phiSigma_div_phiSigma_eq hσ (θ i) (sampleMax hn θ) x).symm

end TweedieAndLimits

/-! ### 2. Stein's Lemma for Locally AC Functions and Risk Decomposition -/

section SteinAndRisk

private lemma continuous_of_forall_absCont {d : ℝ → ℝ}
    (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) : Continuous d :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    have hx : x ∈ Ioo (-(k : ℝ)) k :=
      ⟨neg_lt.mp ((neg_le_abs x).trans_lt (by simpa using hk) |>.trans_le (by simp)),
        (le_abs_self x).trans_lt hk⟩
    have hc : ContinuousOn d (Icc (-(k : ℝ)) k) := by
      simpa [uIcc_of_le (by linarith [hx.1, hx.2] : -(k : ℝ) ≤ k)] using
        (hd (-(k : ℝ)) k).continuousOn
    exact hc.continuousAt (Icc_mem_nhds hx.1 hx.2)

/-- Every locally absolutely continuous function $d : \mathbb{R} \to \mathbb{R}$ is
differentiable Lebesgue-almost everywhere. -/
theorem ae_differentiableAt_of_absCont {d : ℝ → ℝ}
    (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) :
    ∀ᵐ x ∂volume, DifferentiableAt ℝ d x := by
  filter_upwards [ae_all_iff.mpr fun k : ℕ ↦ (hd (-(k : ℝ)) (k : ℝ)).ae_differentiableAt]
    with x hx
  obtain ⟨k, hk⟩ := exists_nat_ge |x|
  exact hx k (by rw [uIcc_of_le (by linarith [abs_nonneg x]), mem_Icc]; exact abs_le.mp hk)

/-- For every locally absolutely continuous function $d : \mathbb{R} \to \mathbb{R}$,
`rightDeriv d =ᵐ[volume] deriv d`. -/
theorem rightDeriv_ae_eq_deriv {d : ℝ → ℝ}
    (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) : rightDeriv d =ᵐ[volume] deriv d :=
  (ae_differentiableAt_of_absCont hd).mono fun _ hx ↦ rightDeriv_eq_deriv_of_differentiableAt hx

/-- Under any nondegenerate Gaussian law $N(\mu, \sigma^2)$ ($\sigma \neq 0$), a locally
absolutely continuous function satisfies `rightDeriv d =ᵐ deriv d`. -/
theorem rightDeriv_ae_eq_deriv_gaussianReal (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {d : ℝ → ℝ}
    (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) :
    rightDeriv d =ᵐ[gaussianReal μ (sigmaSq σ)] deriv d := by
  have hac : gaussianReal μ (sigmaSq σ) ≪ volume := by
    rw [gaussianReal_of_var_ne_zero μ (sigmaSq_ne_zero_iff.mpr hσ)]
    exact withDensity_absolutelyContinuous _ _
  exact hac.ae_eq (rightDeriv_ae_eq_deriv hd)

/-- Stein's identity for everywhere differentiable test functions via `TauCeti`'s Gaussian
integration by parts. -/
theorem stein_identity_of_differentiable (μ σ : ℝ) {d : ℝ → ℝ} (hd : Differentiable ℝ d)
    (hxd : Integrable (fun z ↦ (z - μ) * d z) (gaussianReal μ (sigmaSq σ)))
    (hdd : Integrable (deriv d) (gaussianReal μ (sigmaSq σ))) :
    ∫ z, (z - μ) * d z ∂gaussianReal μ (sigmaSq σ) =
      σ ^ 2 * ∫ z, deriv d z ∂gaussianReal μ (sigmaSq σ) := by
  simpa [coe_sigmaSq] using
    TauCeti.Probability.integral_sub_mul_eq_mul_integral_deriv_gaussianReal
      μ (sigmaSq σ) d hd hxd hdd

private lemma tendsto_neg_natCast_atBot : Tendsto (fun R : ℕ ↦ -(R : ℝ)) atTop atBot :=
  ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)).congr
    fun R ↦ neg_one_mul (R : ℝ)

private lemma tendsto_gaussianPDFReal_of_sq_atTop (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (s : ℕ → ℝ)
    (hs : Tendsto (fun R : ℕ ↦ (s R - μ) ^ 2) atTop atTop) :
    Tendsto (fun R : ℕ ↦ gaussianPDFReal μ (sigmaSq σ) (s R)) atTop (𝓝 0) := by
  have hneg : -(2 * σ ^ 2)⁻¹ < 0 := neg_neg_iff_pos.mpr (inv_pos.mpr (by positivity))
  have hq : Tendsto (fun R : ℕ ↦ -(s R - μ) ^ 2 / (2 * σ ^ 2)) atTop atBot :=
    (hs.const_mul_atTop_of_neg hneg).congr fun R ↦ by ring
  rw [show gaussianPDFReal μ (sigmaSq σ) =
      fun z ↦ (√(2 * π * σ ^ 2))⁻¹ * Real.exp (-(z - μ) ^ 2 / (2 * σ ^ 2)) from
    funext fun z ↦ by simp [gaussianPDFReal_def, coe_sigmaSq]]
  simpa using (Real.tendsto_exp_atBot.comp hq).const_mul (√(2 * π * σ ^ 2))⁻¹

private lemma integrable_sub_mul_absCont_bounded (μ : ℝ) (v : ℝ≥0) {d : ℝ → ℝ}
    (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) {M : ℝ} (hM : ∀ z, |d z| ≤ M) :
    Integrable (fun z ↦ (z - μ) * d z) (gaussianReal μ v) := by
  have hbound : Integrable (fun z ↦ M * |z - μ|) (gaussianReal μ v) :=
    (((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).sub
      (integrable_const μ)).abs.const_mul M
  have hmeas : AEStronglyMeasurable (fun z ↦ (z - μ) * d z) (gaussianReal μ v) :=
    ((continuous_id.sub continuous_const).mul
      (continuous_of_forall_absCont hd)).aestronglyMeasurable
  refine hbound.mono' hmeas (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm M |z - μ|]
  exact mul_le_mul_of_nonneg_left (hM z) (abs_nonneg _)

/-- **Stein's lemma for bounded locally absolutely continuous functions** under
$N(\mu, \sigma^2)$ ($\sigma > 0$), proved by interval integration by parts on $[-R, R]$ and
dominated convergence as $R \to \infty$. -/
theorem stein_identity_of_absCont_bounded (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {d : ℝ → ℝ}
    (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) {M : ℝ} (hM : ∀ z, |d z| ≤ M)
    (hdd : Integrable (deriv d) (gaussianReal μ (sigmaSq σ))) :
    ∫ z, (z - μ) * d z ∂gaussianReal μ (sigmaSq σ) =
      σ ^ 2 * ∫ z, deriv d z ∂gaussianReal μ (sigmaSq σ) := by
  have hv : sigmaSq σ ≠ 0 := sigmaSq_ne_zero_iff.mpr hσ.ne'
  let p : ℝ → ℝ := gaussianPDFReal μ (sigmaSq σ)
  have hp_deriv : ∀ z, HasDerivAt p (-(z - μ) / σ ^ 2 * p z) z := fun z ↦ by
    simpa [coe_sigmaSq] using TauCeti.Probability.hasDerivAt_gaussianPDFReal μ (sigmaSq σ) z
  have hp_deriv_eq : deriv p = fun z ↦ -(z - μ) / σ ^ 2 * p z := funext fun z ↦ (hp_deriv z).deriv
  have hp_cont_deriv : Continuous (deriv p) := by
    rw [hp_deriv_eq]
    have : Continuous p := continuous_iff_continuousAt.mpr fun z ↦ (hp_deriv z).continuousAt
    fun_prop
  have hp_ac : ∀ R : ℕ, AbsolutelyContinuousOnInterval p (-(R : ℝ)) (R : ℝ) := fun R ↦
    (contDiff_one_iff_deriv.mpr ⟨fun z ↦ (hp_deriv z).differentiableAt,
      hp_cont_deriv⟩).contDiffOn.absolutelyContinuousOnInterval
  have hp_xd_int : Integrable (fun z ↦ p z * ((z - μ) * d z)) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
      (integrable_sub_mul_absCont_bounded μ (sigmaSq σ) hd hM)
  have hp_dd_int : Integrable (fun z ↦ p z * deriv d z) volume :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp hdd
  have hibp : ∀ R : ℕ,
      ∫ z in -(R : ℝ)..(R : ℝ), p z * ((z - μ) * d z) =
        σ ^ 2 * (∫ z in -(R : ℝ)..(R : ℝ), p z * deriv d z) -
          σ ^ 2 * (p R * d R - p (-R) * d (-R)) := fun R ↦ by
    have hpart := (hp_ac R).integral_mul_deriv_eq_deriv_mul (hd (-(R : ℝ)) (R : ℝ))
    have hrew : ∫ z in -(R : ℝ)..(R : ℝ), deriv p z * d z =
        -(σ ^ 2)⁻¹ * ∫ z in -(R : ℝ)..(R : ℝ), p z * ((z - μ) * d z) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ ↦ by rw [hp_deriv_eq]; ring
    rw [hrew] at hpart
    have hmul := congrArg (σ ^ 2 * ·) hpart
    have hcancel : σ ^ 2 * (-(σ ^ 2)⁻¹ * ∫ z in -(R : ℝ)..(R : ℝ), p z * ((z - μ) * d z)) =
        -(∫ z in -(R : ℝ)..(R : ℝ), p z * ((z - μ) * d z)) := by
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), neg_one_mul]
    rw [mul_sub] at hmul; linarith [hmul, hcancel]
  have hp_pos_lim : Tendsto (fun R : ℕ ↦ p R) atTop (𝓝 0) :=
    tendsto_gaussianPDFReal_of_sq_atTop μ hσ (fun R ↦ (R : ℝ))
      ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := -μ))))
  have hp_neg_lim : Tendsto (fun R : ℕ ↦ p (-R)) atTop (𝓝 0) :=
    tendsto_gaussianPDFReal_of_sq_atTop μ hσ (fun R ↦ -(R : ℝ))
      (((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := μ)))).congr
        fun R ↦ by simp only [Function.comp_def]; ring)
  have hbd : ∀ {s : ℕ → ℝ}, Tendsto (fun R ↦ p (s R)) atTop (𝓝 0) →
      Tendsto (fun R ↦ p (s R) * d (s R)) atTop (𝓝 0) := fun hs_lim ↦ by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_)
      (by simpa using hs_lim.mul_const M))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (hM _) (gaussianPDFReal_nonneg _ _ _)
  have hLHS := intervalIntegral_tendsto_integral hp_xd_int
    tendsto_neg_natCast_atBot tendsto_natCast_atTop_atTop
  have hRHS_int := intervalIntegral_tendsto_integral hp_dd_int
    tendsto_neg_natCast_atBot tendsto_natCast_atTop_atTop
  have hRHS : Tendsto (fun R : ℕ ↦ σ ^ 2 * (∫ z in -(R : ℝ)..(R : ℝ), p z * deriv d z) -
      σ ^ 2 * (p R * d R - p (-R) * d (-R))) atTop (𝓝 (σ ^ 2 * ∫ z, p z * deriv d z)) := by
    simpa using (hRHS_int.const_mul (σ ^ 2)).sub
      (((hbd hp_pos_lim).sub (hbd hp_neg_lim)).const_mul (σ ^ 2))
  simpa [p, integral_gaussianReal_eq_integral_smul hv] using
    tendsto_nhds_unique hLHS (hRHS.congr fun R ↦ (hibp R).symm)

/-- `HasLaw` form of Stein's lemma for bounded locally absolutely continuous functions. -/
theorem hasLaw_stein_identity_of_absCont_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ) (hZ : HasLaw Z (gaussianReal μ (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) {M : ℝ} (hM : ∀ z, |d z| ≤ M)
    (hdd : Integrable (deriv d) (gaussianReal μ (sigmaSq σ))) :
    ∫ ω, (Z ω - μ) * d (Z ω) ∂P = σ ^ 2 * ∫ ω, deriv d (Z ω) ∂P := by
  have hL := hZ.integral_comp ((continuous_id.sub (continuous_const (y := μ))).mul
    (continuous_of_forall_absCont hd)).aestronglyMeasurable
  have hR := hZ.integral_comp hdd.aestronglyMeasurable
  change ∫ ω, (Z ω - μ) * d (Z ω) ∂P = _ at hL
  change ∫ ω, deriv d (Z ω) ∂P = _ at hR
  rw [hL, hR]; exact stein_identity_of_absCont_bounded μ hσ hd hM hdd

/-- Right-derivative version of Stein's lemma for bounded locally AC functions. -/
theorem stein_identity_of_absCont_bounded_rightDeriv (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {d : ℝ → ℝ}
    (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) {M : ℝ} (hM : ∀ z, |d z| ≤ M)
    (hdd : Integrable (deriv d) (gaussianReal μ (sigmaSq σ))) :
    ∫ z, (z - μ) * d z ∂gaussianReal μ (sigmaSq σ) =
      σ ^ 2 * ∫ z, rightDeriv d z ∂gaussianReal μ (sigmaSq σ) := by
  rw [stein_identity_of_absCont_bounded μ hσ hd hM hdd]
  congr 1; exact integral_congr_ae (rightDeriv_ae_eq_deriv_gaussianReal μ hσ.ne' hd).symm

private lemma integrable_sub_self_absCont_sq (μ : ℝ) (v : ℝ≥0) {d : ℝ → ℝ}
    (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) {M : ℝ} (hM : ∀ z, |d z| ≤ M) :
    Integrable (fun z ↦ (z - d z) ^ 2) (gaussianReal μ v) := by
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal μ v) :=
    (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have hmeas : AEStronglyMeasurable (fun z ↦ (z - d z) ^ 2) (gaussianReal μ v) :=
    ((continuous_id.sub (continuous_of_forall_absCont hd)).pow 2).aestronglyMeasurable
  refine ((hz2.const_mul 2).add (integrable_const (2 * M ^ 2))).mono' hmeas (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hdm : (d z) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs (d z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hM z) 2
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (z + d z)]

private lemma integral_sureLoss_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (σ : ℝ) {n : ℕ} (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) {M : ℝ} (hM : ∀ z, |d z| ≤ M)
    (hdd : ∀ i, Integrable (deriv d) (gaussianReal (θ i) (sigmaSq σ))) :
    ∫ ω, sureLoss σ d (fun i ↦ X i ω) ∂P =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (X i ω - d (X i ω)) ^ 2 ∂P +
        2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, deriv d (X i ω) ∂P - σ ^ 2 := by
  have hint_xd : ∀ i, Integrable (fun ω ↦ (X i ω - d (X i ω)) ^ 2) P := fun i ↦
    (hlaw i).integrable_comp (integrable_sub_self_absCont_sq (θ i) (sigmaSq σ) hd hM)
  have hint_deriv : ∀ i, Integrable (fun ω ↦ deriv d (X i ω)) P := fun i ↦
    (hlaw i).integrable_comp (hdd i)
  have hs1 : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - d (X i ω)) ^ 2) P :=
    (integrable_finsetSum _ fun i _ ↦ hint_xd i).const_mul _
  have hs2 : Integrable (fun ω ↦ 2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, deriv d (X i ω)) P :=
    (integrable_finsetSum _ fun i _ ↦ hint_deriv i).const_mul _
  have hs12 : Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (X i ω - d (X i ω)) ^ 2 +
      2 * σ ^ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n, deriv d (X i ω)) P := hs1.add hs2
  simp_rw [sureLoss_def]
  rw [integral_sub hs12 (integrable_const _), integral_add hs1 hs2, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_xd i,
    integral_finsetSum _ fun i _ ↦ hint_deriv i]
  simp

/-- Stein's unbiased risk identity \eqref{risk-sum}: for $X_i \sim N(\theta_i, \sigma^2)$ and any
bounded locally absolutely continuous rule $d$ with $E[|d'(X_i)|] < \infty$, the compound risk
equals the expected SURE loss $\mathbb{E}[\hat{R}_1(d)]$. -/
theorem steinRiskDecomp_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) {M : ℝ} (hM : ∀ z, |d z| ≤ M)
    (hdd : ∀ i, Integrable (deriv d) (gaussianReal (θ i) (sigmaSq σ))) :
    seqRiskFixed P θ X d = ∫ ω, sureLoss σ d (fun i ↦ X i ω) ∂P := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hd_cont : Continuous d := continuous_of_forall_absCont hd
  have hint_oracle : ∀ i, Integrable (fun ω ↦ (θ i - d (X i ω)) ^ 2) P := fun i ↦ by
    have hc : Continuous (fun z ↦ (θ i - d z) ^ 2) := (continuous_const.sub hd_cont).pow 2
    exact (hlaw i).integrable_comp ((integrable_const ((|θ i| + M) ^ 2)).mono'
      hc.aestronglyMeasurable (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (θ i - d z)]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub (θ i) (d z)).trans (add_le_add le_rfl (hM z))) 2))
  have hint_xd : ∀ i, Integrable (fun ω ↦ (X i ω - d (X i ω)) ^ 2) P := fun i ↦
    (hlaw i).integrable_comp (integrable_sub_self_absCont_sq (θ i) (sigmaSq σ) hd hM)
  have hint_stein : ∀ i, Integrable (fun ω ↦ (X i ω - θ i) * d (X i ω)) P := fun i ↦
    (hlaw i).integrable_comp (integrable_sub_mul_absCont_bounded (θ i) (sigmaSq σ) hd hM)
  have hint_diff : ∀ i, Integrable (fun ω ↦ X i ω - θ i) P := fun i ↦
    (hlaw i).integrable_comp (((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).sub
      (integrable_const _))
  have hint_diff_sq : ∀ i, Integrable (fun ω ↦ (X i ω - θ i) ^ 2) P := fun i ↦
    (hlaw i).integrable_comp (((memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).sub
      (memLp_const (θ i))).integrable_sq)
  have hterm : ∀ i : Fin n, ∫ ω, (θ i - d (X i ω)) ^ 2 ∂P =
      ∫ ω, (X i ω - d (X i ω)) ^ 2 ∂P + 2 * σ ^ 2 * ∫ ω, deriv d (X i ω) ∂P - σ ^ 2 := fun i ↦ by
    have hpt : (fun ω ↦ (θ i - d (X i ω)) ^ 2) = fun ω ↦
        (X i ω - d (X i ω)) ^ 2 + 2 * ((X i ω - θ i) * d (X i ω)) -
          2 * θ i * (X i ω - θ i) - (X i ω - θ i) ^ 2 := by ext ω; ring
    have h0 : ∫ ω, (X i ω - θ i) ∂P = 0 := by
      have hc := (hlaw i).integral_comp
        (by fun_prop : Continuous fun z ↦ z - θ i).aestronglyMeasurable
      change ∫ ω, X i ω - θ i ∂P = _ at hc
      have hid : Integrable (fun z : ℝ ↦ z) (gaussianReal (θ i) (sigmaSq σ)) :=
        (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
      rw [hc, integral_sub hid (integrable_const (θ i)), integral_id_gaussianReal, integral_const]
      simp
    have h2 : ∫ ω, (X i ω - θ i) ^ 2 ∂P = σ ^ 2 := by
      have hc := (hlaw i).integral_comp
        (by fun_prop : Continuous fun z ↦ (z - θ i) ^ 2).aestronglyMeasurable
      change ∫ ω, (X i ω - θ i) ^ 2 ∂P = _ at hc
      rw [hc]
      simpa [coe_sigmaSq] using
        TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal (θ i) (sigmaSq σ) 1
    rw [hpt, integral_sub, integral_sub, integral_add, integral_const_mul, integral_const_mul,
      h0, h2, hasLaw_stein_identity_of_absCont_bounded hσ (hlaw i) hd hM (hdd i)]
    · ring
    · exact hint_xd i
    · exact (hint_stein i).const_mul 2
    · exact (hint_xd i).add ((hint_stein i).const_mul 2)
    · exact (hint_diff i).const_mul (2 * θ i)
    · exact ((hint_xd i).add ((hint_stein i).const_mul 2)).sub ((hint_diff i).const_mul (2 * θ i))
    · exact hint_diff_sq i
  rw [seqRiskFixed_def]; simp_rw [oracleLoss_apply]
  rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_oracle i,
    integral_sureLoss_eq σ θ hlaw hd hM hdd]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hn_ne]

/-- Right-derivative version of Stein's unbiased risk identity \eqref{risk-sum}. -/
theorem steinRiskDecomp_sum_rightDeriv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) {M : ℝ} (hM : ∀ z, |d z| ≤ M)
    (hdd : ∀ i, Integrable (deriv d) (gaussianReal (θ i) (sigmaSq σ))) :
    seqRiskFixed P θ X d = ∫ ω, sureLossRight σ d (fun i ↦ X i ω) ∂P := by
  rw [steinRiskDecomp_sum hσ hn θ hlaw hd hM hdd]
  refine integral_congr_ae ?_
  have hae : ∀ i : Fin n, ∀ᵐ ω ∂P, rightDeriv d (X i ω) = deriv d (X i ω) := fun i ↦
    ae_comp_of_hasLaw (hlaw i) (rightDeriv_ae_eq_deriv_gaussianReal (θ i) hσ.ne' hd)
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  simp only [sureLoss_def, sureLossRight_def]
  congr 3; exact Finset.sum_congr rfl fun i _ ↦ (hω i).symm

/-- Mixture-integral risk decomposition \eqref{risk-integral}:
$R(d; \theta) = n^{-1}\sum_i E[(X_i - d(X_i))^2] +
2\sigma^2 \int d'(t) f_\theta(t)\,dt - \sigma^2$. -/
theorem steinRiskDecomp_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {d : ℝ → ℝ} (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c) {M : ℝ} (hM : ∀ z, |d z| ≤ M)
    (hdd : ∀ i, Integrable (deriv d) (gaussianReal (θ i) (sigmaSq σ))) :
    seqRiskFixed P θ X d =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, (X i ω - d (X i ω)) ^ 2 ∂P +
        2 * σ ^ 2 * (∫ t, deriv d t * mixtureDensity σ θ t) - σ ^ 2 := by
  have hv : sigmaSq σ ≠ 0 := sigmaSq_ne_zero_iff.mpr hσ.ne'
  rw [steinRiskDecomp_sum hσ hn θ hlaw hd hM hdd, integral_sureLoss_eq σ θ hlaw hd hM hdd]
  have hpdf_eq : ∀ (i : Fin n) (t : ℝ), gaussianPDFReal (θ i) (sigmaSq σ) t =
      phiSigma σ (t - θ i) := fun i t ↦ by rw [phiSigma_eq, gaussianPDFReal_def, coe_sigmaSq]
  have hint_term : ∀ i : Fin n, Integrable (fun t ↦ deriv d t * phiSigma σ (t - θ i)) volume :=
    fun i ↦ ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      hv).mp (hdd i)).congr (ae_of_all _ fun t ↦ by simp [hpdf_eq, mul_comm])
  have hint_mix : (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, deriv d (X i ω) ∂P =
      ∫ t, deriv d t * mixtureDensity σ θ t := by
    have hstep : ∀ i : Fin n, ∫ ω, deriv d (X i ω) ∂P =
        ∫ t, deriv d t * phiSigma σ (t - θ i) := fun i ↦ by
      have hc := (hlaw i).integral_comp (hdd i).aestronglyMeasurable
      change ∫ ω, deriv d (X i ω) ∂P = _ at hc
      rw [hc, integral_gaussianReal_eq_integral_smul hv]
      exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [hpdf_eq, mul_comm])
    simp_rw [hstep, ← integral_finsetSum _ fun i _ ↦ hint_term i, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only; rw [mixtureDensity_apply, ← Finset.mul_sum]; ring)
  rw [mul_assoc (2 * σ ^ 2), hint_mix]

end SteinAndRisk

/-! ### 3. James–Stein Linear Empirical Risk Minimization -/

section JamesSteinERM

/-- Value of SURE $\hat{R}_1$ on an affine estimator $d_{a,b}(t) = a + b t$ for $n > 0$. -/
theorem sureLoss_affine (σ : ℝ) {n : ℕ} (hn : 0 < n) (a b : ℝ) (x : Fin n → ℝ) :
    sureLoss σ (fun t ↦ a + b * t) x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - (a + b * x i)) ^ 2 + 2 * σ ^ 2 * b - σ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hderiv : ∀ t : ℝ, deriv (fun s ↦ a + b * s) t = b := fun t ↦
    (by simpa using ((hasDerivAt_id t).const_mul b).const_add a :
      HasDerivAt (fun s ↦ a + b * s) b t).deriv
  rw [sureLoss_def]
  simp_rw [hderiv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show 2 * σ ^ 2 * (n : ℝ)⁻¹ * ((n : ℝ) * b) = 2 * σ ^ 2 * b by field_simp [hn_ne]]

/-- Right-derivative SURE value on an affine estimator $d_{a,b}(t) = a + b t$ for $n > 0$. -/
theorem sureLossRight_affine (σ : ℝ) {n : ℕ} (hn : 0 < n) (a b : ℝ) (x : Fin n → ℝ) :
    sureLossRight σ (fun t ↦ a + b * t) x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - (a + b * x i)) ^ 2 + 2 * σ ^ 2 * b - σ ^ 2 := by
  rw [sureLossRight_eq_sureLoss_of_differentiable fun i ↦ by fun_prop]
  exact sureLoss_affine σ hn a b x

private lemma sum_sub_sampleMean {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∑ i : Fin n, (x i - sampleMean x) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sampleMean_eq]
  field_simp [hn_ne]; ring

/-- Completing-the-square decomposition for SURE on the affine family $d_{a,b}(t) = a + b t$. -/
theorem sureLoss_affine_eq_sq_add (σ : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : 0 < sampleSS x) (a b : ℝ) :
    sureLoss σ (fun t ↦ a + b * t) x =
      sureLoss σ (jamesSteinHat σ x) x + (a - (1 - b) * sampleMean x) ^ 2 +
        (n : ℝ)⁻¹ * sampleSS x * (b - jamesSteinB σ x) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hmean0 := sum_sub_sampleMean hn x
  have hquad : ∀ α β : ℝ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - (α + β * x i)) ^ 2 =
        (n : ℝ)⁻¹ * sampleSS x * (1 - β) ^ 2 + (α - (1 - β) * sampleMean x) ^ 2 := by
    intro α β
    let c : ℝ := (1 - β) * sampleMean x - α
    have hpt : ∀ i : Fin n, (x i - (α + β * x i)) ^ 2 =
        (1 - β) ^ 2 * (x i - sampleMean x) ^ 2 +
          2 * (1 - β) * c * (x i - sampleMean x) + c ^ 2 := fun i ↦ by
      dsimp only [c]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hmean0, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sampleSS_eq]
    rw [mul_add, show c ^ 2 = (α - (1 - β) * sampleMean x) ^ 2 by dsimp only [c]; ring,
      inv_mul_cancel_left₀ hn_ne]
    ring
  rw [sureLoss_affine σ hn a b x, funext (jamesSteinHat_eq σ x),
    sureLoss_affine σ hn (jamesSteinA σ x) (jamesSteinB σ x) x, hquad a b,
    hquad (jamesSteinA σ x) (jamesSteinB σ x), jamesSteinA_eq, sub_self, zero_pow two_ne_zero,
    add_zero]
  have hsig : 2 * σ ^ 2 = 2 * ((n : ℝ)⁻¹ * sampleSS x) * (1 - jamesSteinB σ x) := by
    rw [show 1 - jamesSteinB σ x = (n : ℝ) * σ ^ 2 / sampleSS x by rw [jamesSteinB_eq]; ring]
    field_simp [hn_ne, hx.ne']
  rw [hsig]; ring

/-- The James–Stein linear estimator \eqref{JamesStein} minimizes $\hat{R}_1(d_{a,b})$ over all
affine rules $d_{a,b}(t) = a + b t$ whenever $S^2 > 0$. -/
theorem jamesSteinHat_minimizes_sureLoss (σ : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : 0 < sampleSS x) (a b : ℝ) :
    sureLoss σ (jamesSteinHat σ x) x ≤ sureLoss σ (fun t ↦ a + b * t) x := by
  rw [sureLoss_affine_eq_sq_add σ hn hx a b]
  have : 0 ≤ (n : ℝ)⁻¹ * sampleSS x * (b - jamesSteinB σ x) ^ 2 := by positivity
  linarith [sq_nonneg (a - (1 - b) * sampleMean x)]

/-- Uniqueness of the James–Stein linear SURE minimizer when $S^2 > 0$. -/
theorem jamesSteinHat_unique_minimizer (σ : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : 0 < sampleSS x) (a b : ℝ) :
    sureLoss σ (fun t ↦ a + b * t) x ≤ sureLoss σ (jamesSteinHat σ x) x ↔
      a = jamesSteinA σ x ∧ b = jamesSteinB σ x := by
  constructor
  · intro hle
    rw [sureLoss_affine_eq_sq_add σ hn hx a b] at hle
    have hc_pos : 0 < (n : ℝ)⁻¹ * sampleSS x := mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hx
    have h1 := sq_nonneg (a - (1 - b) * sampleMean x)
    have h2 : 0 ≤ (n : ℝ)⁻¹ * sampleSS x * (b - jamesSteinB σ x) ^ 2 := by positivity
    have hb : b = jamesSteinB σ x := by
      have hz : (n : ℝ)⁻¹ * sampleSS x * (b - jamesSteinB σ x) ^ 2 = 0 := by linarith
      rw [mul_eq_zero, sq_eq_zero_iff, sub_eq_zero] at hz
      exact hz.resolve_left hc_pos.ne'
    have ha : a = jamesSteinA σ x := by
      have hz : (a - (1 - b) * sampleMean x) ^ 2 = 0 := by linarith
      rw [sq_eq_zero_iff, sub_eq_zero] at hz
      rw [hz, hb, jamesSteinA_eq]
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩; rw [(funext (jamesSteinHat_eq σ x)).symm]

/-- Right-derivative SURE optimality of the James–Stein linear estimator. -/
theorem jamesSteinHat_minimizes_sureLossRight (σ : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : 0 < sampleSS x) (a b : ℝ) :
    sureLossRight σ (jamesSteinHat σ x) x ≤ sureLossRight σ (fun t ↦ a + b * t) x := by
  have hd_hat : ∀ i, DifferentiableAt ℝ (jamesSteinHat σ x) (x i) := fun i ↦ by
    rw [funext (jamesSteinHat_eq σ x)]; fun_prop
  rw [sureLossRight_eq_sureLoss_of_differentiable hd_hat,
    sureLossRight_eq_sureLoss_of_differentiable fun i ↦ by fun_prop]
  exact jamesSteinHat_minimizes_sureLoss σ hn hx a b

end JamesSteinERM

/-! ### 4. Overfitting Lower Bound (`prop-abscont`) and Sawtooth Counterexample -/

section OverfittingAndSawtooth

private lemma eVariationOn_ge_of_absCont_fixed {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : StrictMono x) {d g : ℝ → ℝ} (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c)
    (hg : g =ᵐ[volume] deriv d) (hd_eq : ∀ i, d (x i) = x i) (hg_le : ∀ i, g (x i) ≤ 0) :
    ENNReal.ofReal (2 * ((n : ℝ) - 1)) ≤ eVariationOn g Set.univ := by
  rcases Nat.eq_or_lt_of_le hn with rfl | _
  · simp
  have hmid : ∀ j : Fin (n - 1),
      ∃ t ∈ Ioo (x ⟨j.1, by omega⟩) (x ⟨j.1 + 1, by omega⟩), 1 ≤ g t := by
    intro j
    let j0 : Fin n := ⟨j.1, by omega⟩
    let j1 : Fin n := ⟨j.1 + 1, by omega⟩
    have hj_lt : x j0 < x j1 := hx (show j0 < j1 by simp [j0, j1])
    by_contra! hlt
    have hint_g : IntervalIntegrable g volume (x j0) (x j1) :=
      (hd (x j0) (x j1)).intervalIntegrable_deriv.congr_ae (ae_restrict_of_ae hg.symm)
    have hint_eq : ∫ t in x j0..x j1, (1 - g t) = 0 := by
      have hg_int : ∫ t in x j0..x j1, g t = x j1 - x j0 := by
        rw [intervalIntegral.integral_congr_ae (hg.mono fun _ ht _ ↦ ht),
          (hd (x j0) (x j1)).integral_deriv_eq_sub, hd_eq j1, hd_eq j0]
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_g,
        intervalIntegral.integral_const, smul_eq_mul, mul_one, hg_int, sub_self]
    have hnonneg : ∀ t ∈ Ioc (x j0) (x j1), 0 ≤ 1 - g t := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | hlt_r
      · linarith [hg_le j1]
      · linarith [hlt t ⟨ht.1, hlt_r⟩]
    rw [intervalIntegral.integral_of_le hj_lt.le] at hint_eq
    have hae_zero : (fun t ↦ 1 - g t) =ᵐ[volume.restrict (Ioc (x j0) (x j1))] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)
        (intervalIntegrable_const.sub hint_g).1).mp hint_eq
    have hvol_zero : volume (Ioc (x j0) (x j1)) = 0 := by
      have hae := (ae_restrict_iff' measurableSet_Ioc).mp hae_zero
      have hnull : ∀ᵐ t ∂volume, t ∉ Ioc (x j0) (x j1) := hae.mono fun t ht ht_mem ↦ by
        have h0 : 1 - g t = 0 := ht ht_mem
        rcases eq_or_lt_of_le ht_mem.2 with rfl | hlt_r
        · linarith [hg_le j1]
        · linarith [hlt t ⟨ht_mem.1, hlt_r⟩]
      simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hnull
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol_zero; linarith
  choose t ht_mem ht_ge using hmid
  let u : ℕ → ℝ := fun k ↦
    if hk : k < 2 * (n - 1) then
      if k % 2 = 0 then x ⟨k / 2, by omega⟩ else t ⟨k / 2, by omega⟩
    else x ⟨n - 1, by omega⟩
  have hu_mono : Monotone u := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    by_cases hk : k < 2 * (n - 1)
    · by_cases hev : k % 2 = 0
      · simp only [u, hk, show k + 1 < 2 * (n - 1) by omega, hev,
          show (k + 1) % 2 ≠ 0 by omega, show (k + 1) / 2 = k / 2 by omega,
          dite_true, ite_true, ite_false]
        exact (ht_mem ⟨k / 2, by omega⟩).1.le
      · by_cases hk1 : k + 1 < 2 * (n - 1)
        · simp only [u, hk, hk1, hev, show (k + 1) % 2 = 0 by omega,
            show (k + 1) / 2 = k / 2 + 1 by omega, dite_true, ite_false, ite_true]
          exact (ht_mem ⟨k / 2, by omega⟩).2.le
        · simp only [u, hk, hk1, hev, dite_true, dite_false, ite_false]
          simpa [show k / 2 + 1 = n - 1 by omega] using (ht_mem ⟨k / 2, by omega⟩).2.le
    · simp only [u, hk, show ¬ (k + 1 < 2 * (n - 1)) by omega, dite_false, le_rfl]
  have hsum_le : ∑ k ∈ Finset.range (2 * (n - 1)), edist (g (u (k + 1))) (g (u k)) ≤
      eVariationOn g Set.univ := eVariationOn.sum_le hu_mono fun _ ↦ Set.mem_univ _
  have hpair : ∀ j : ℕ, j < n - 1 →
      2 ≤ edist (g (u (2 * j + 1))) (g (u (2 * j))) +
        edist (g (u (2 * j + 2))) (g (u (2 * j + 1))) := fun j hj ↦ by
    have hu0 : u (2 * j) = x ⟨j, by omega⟩ := by
      simp [u, show 2 * j < 2 * (n - 1) by omega, show (2 * j) % 2 = 0 by omega]
    have hu1 : u (2 * j + 1) = t ⟨j, hj⟩ := by
      simp [u, show 2 * j + 1 < 2 * (n - 1) by omega, show (2 * j + 1) / 2 = j by omega]
    have hu2 : u (2 * j + 2) = x ⟨j + 1, by omega⟩ := by
      by_cases hlast : 2 * j + 2 < 2 * (n - 1)
      · simp [u, hlast, show (2 * j + 2) % 2 = 0 by omega, show (2 * j + 2) / 2 = j + 1 by omega]
      · simp [u, hlast, show j + 1 = n - 1 by omega]
    rw [hu0, hu1, hu2]
    have hge1 : (1 : ℝ≥0∞) ≤ edist (g (t ⟨j, hj⟩)) (g (x ⟨j, by omega⟩)) := by
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((by linarith [ht_ge ⟨j, hj⟩, hg_le ⟨j, by omega⟩] :
        1 ≤ g (t ⟨j, hj⟩) - g (x ⟨j, by omega⟩)).trans (le_abs_self _))
    have hge2 : (1 : ℝ≥0∞) ≤ edist (g (x ⟨j + 1, by omega⟩)) (g (t ⟨j, hj⟩)) := by
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((by linarith [ht_ge ⟨j, hj⟩, hg_le ⟨j + 1, by omega⟩] :
        1 ≤ g (t ⟨j, hj⟩) - g (x ⟨j + 1, by omega⟩)).trans
        ((le_abs_self _).trans_eq (abs_sub_comm _ _)))
    calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
      _ ≤ _ := add_le_add hge1 hge2
  have hsum_even : ∀ m : ℕ, m ≤ n - 1 →
      ((2 * m : ℕ) : ℝ≥0∞) ≤ ∑ k ∈ Finset.range (2 * m), edist (g (u (k + 1))) (g (u k)) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        show 2 * m + (1 + 1) = 2 * m + 2 by ring]
      calc ((2 * (m + 1) : ℕ) : ℝ≥0∞) = ((2 * m : ℕ) : ℝ≥0∞) + 2 := by push_cast; ring
        _ ≤ ∑ k ∈ Finset.range (2 * m), edist (g (u (k + 1))) (g (u k)) +
              (edist (g (u (2 * m + 1))) (g (u (2 * m))) +
                edist (g (u (2 * m + 2))) (g (u (2 * m + 1)))) :=
            add_le_add (ih (by omega)) (hpair m (by omega))
        _ = _ := (add_assoc _ _ _).symm
  have hcast : ENNReal.ofReal (2 * ((n : ℝ) - 1)) = ((2 * (n - 1) : ℕ) : ℝ≥0∞) := by
    rw [show 2 * ((n : ℝ) - 1) = ((2 * (n - 1) : ℕ) : ℝ) by
      push_cast [Nat.cast_sub (hn : 1 ≤ n)]; ring]
    exact ENNReal.ofReal_natCast _
  rw [hcast]; exact (hsum_even (n - 1) le_rfl).trans hsum_le

/-- Proposition `prop-abscont` (`paper.tex`, `deriv` version): if $x_1 < \dots < x_n$, $d$ is
locally absolutely continuous, and $TV(d') < 2(n - 1)$, then some $i$ satisfies $d(x_i) \neq x_i$
or $d'(x_i) \ge 0$. -/
theorem prop_abscont_deriv {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x) {d : ℝ → ℝ}
    (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c)
    (htv : eVariationOn (deriv d) Set.univ < ENNReal.ofReal (2 * ((n : ℝ) - 1))) :
    ∃ i : Fin n, d (x i) ≠ x i ∨ 0 ≤ deriv d (x i) := by
  by_contra! hbad
  exact not_lt_of_ge (eVariationOn_ge_of_absCont_fixed hn hx hd ae_eq_rfl
    (fun i ↦ (hbad i).1) (fun i ↦ (hbad i).2.le)) htv

/-- Proposition `prop-abscont` (`rightDeriv` version): if $x_1 < \dots < x_n$, $d$ is locally
absolutely continuous, and $TV(d'_+) < 2(n - 1)$, then some $i$ satisfies $d(x_i) \neq x_i$ or
$d'_+(x_i) \ge 0$. -/
theorem prop_abscont_rightDeriv {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x)
    {d : ℝ → ℝ} (hd : ∀ a c, AbsolutelyContinuousOnInterval d a c)
    (htv : eVariationOn (rightDeriv d) Set.univ < ENNReal.ofReal (2 * ((n : ℝ) - 1))) :
    ∃ i : Fin n, d (x i) ≠ x i ∨ 0 ≤ rightDeriv d (x i) := by
  by_contra! hbad
  exact not_lt_of_ge (eVariationOn_ge_of_absCont_fixed hn hx hd (rightDeriv_ae_eq_deriv hd)
    (fun i ↦ (hbad i).1) (fun i ↦ (hbad i).2.le)) htv

private def sawtoothRamp (u v t : ℝ) : ℝ := max 0 (min 1 ((t - u) / (v - u)))

private def sawLo {n : ℕ} (x : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  x ⟨j.1, by omega⟩ + (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) / 3

private def sawHi {n : ℕ} (x : Fin n → ℝ) (j : Fin (n - 1)) : ℝ :=
  x ⟨j.1, by omega⟩ + 2 * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) / 3

private lemma sawLo_lt_sawHi {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) (j : Fin (n - 1)) :
    sawLo x j < sawHi x j := by
  have hgap : x ⟨j.1, by omega⟩ < x ⟨j.1 + 1, by omega⟩ :=
    hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
  rw [sawLo, sawHi]; linarith

private lemma sawtoothRamp_eq_zero {u v t : ℝ} (huv : u < v) (ht : t ≤ u) :
    sawtoothRamp u v t = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr huv).le))

private lemma sawtoothRamp_eq_one {u v t : ℝ} (huv : u < v) (ht : v ≤ t) :
    sawtoothRamp u v t = 1 := by
  rw [sawtoothRamp, min_eq_left ((le_div_iff₀ (sub_pos.mpr huv)).mpr (by linarith)),
    max_eq_right zero_le_one]

private lemma sawtoothRamp_monotone {u v : ℝ} (huv : u < v) : Monotone (sawtoothRamp u v) :=
  fun _ _ hle ↦ max_le_max_left 0 (min_le_min_left 1
    (div_le_div_of_nonneg_right (sub_le_sub_right hle u) (sub_pos.mpr huv).le))

private lemma sawtoothRamp_lipschitzWith {u v : ℝ} (huv : u < v) :
    LipschitzWith ⟨(v - u)⁻¹, (inv_pos.mpr (sub_pos.mpr huv)).le⟩ (sawtoothRamp u v) := by
  have h01_le : ∀ {a b : ℝ}, a ≤ b → |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
    intro a b hab
    rw [abs_of_nonpos (sub_nonpos.mpr hab),
      abs_of_nonpos (sub_nonpos.mpr (max_le_max_left 0 (min_le_min_left 1 hab)))]
    simp only [max_def, min_def]; split_ifs <;> linarith
  have h01 : ∀ a b : ℝ, |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := fun a b ↦ by
    rcases le_total a b with hab | hba
    · exact h01_le hab
    · rw [abs_sub_comm, abs_sub_comm a b]; exact h01_le hba
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  refine (h01 _ _).trans_eq ?_
  rw [show (t₁ - u) / (v - u) - (t₂ - u) / (v - u) = (v - u)⁻¹ * (t₁ - t₂) by ring, abs_mul,
    abs_of_nonneg (inv_pos.mpr (sub_pos.mpr huv)).le]; rfl

/-- Explicit continuous piecewise-linear sawtooth overfitting function $d_{\text{sawtooth},a}$
from Figure `\ref{fig-riskminimizers}`, with two evenly spaced knots between consecutive
$x_j < x_{j+1}$, satisfying $d(x_i) = x_i$ and $d'(x_i) = a$. -/
def sawtoothOverfit {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (a t : ℝ) : ℝ :=
  x ⟨0, hn⟩ + a * (t - x ⟨0, hn⟩) +
    ∑ j : Fin (n - 1), (1 - a) * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) *
      max 0 (min 1 ((t - (x ⟨j.1, by omega⟩ + (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) / 3)) /
        (x ⟨j.1, by omega⟩ + 2 * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) / 3 -
          (x ⟨j.1, by omega⟩ + (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) / 3))))

private lemma sawtoothOverfit_eq_ramp {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (a t : ℝ) :
    sawtoothOverfit hn x a t = x ⟨0, hn⟩ + a * (t - x ⟨0, hn⟩) +
      ∑ j : Fin (n - 1), (1 - a) * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) *
        sawtoothRamp (sawLo x j) (sawHi x j) t := rfl

private lemma sum_diff_filter_lt {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∀ k (hk : k < n),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k),
        (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) = x ⟨k, hk⟩ - x ⟨0, hn⟩ := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hfilt : Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k + 1) =
        insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin (n - 1) ↦ j.1 < k) := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.mk.injEq]
      omega
    have hnot : (⟨k, by omega⟩ : Fin (n - 1)) ∉
        Finset.univ.filter (fun j : Fin (n - 1) ↦ j.1 < k) := by simp
    rw [hfilt, Finset.sum_insert hnot, ih (by omega)]; ring

/-- Interpolation property of `sawtoothOverfit`: $d_{\text{sawtooth},a}(x_i) = x_i$ for all
$i$. -/
theorem sawtoothOverfit_apply_eq {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x)
    (a : ℝ) (i : Fin n) : sawtoothOverfit hn x a (x i) = x i := by
  rw [sawtoothOverfit_eq_ramp]
  have hterm : ∀ j : Fin (n - 1),
      sawtoothRamp (sawLo x j) (sawHi x j) (x i) = if j.1 < i.1 then 1 else 0 := fun j ↦ by
    have huv := sawLo_lt_sawHi hx j
    have hgap : x ⟨j.1, by omega⟩ < x ⟨j.1 + 1, by omega⟩ :=
      hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
    split_ifs with hij
    · have hle : x ⟨j.1 + 1, by omega⟩ ≤ x i :=
        hx.monotone (show (⟨j.1 + 1, by omega⟩ : Fin n) ≤ i from hij)
      exact sawtoothRamp_eq_one huv (by rw [sawHi]; linarith)
    · have hle : x i ≤ x ⟨j.1, by omega⟩ :=
        hx.monotone (show i ≤ (⟨j.1, by omega⟩ : Fin n) from Nat.le_of_not_lt hij)
      exact sawtoothRamp_eq_zero huv (by rw [sawLo]; linarith)
  simp_rw [hterm, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.mul_sum, sum_diff_filter_lt hn x i.1 i.isLt, Fin.eta]; ring

/-- `sawtoothOverfit` has derivative $a$ at every data point $x_i$. -/
theorem sawtoothOverfit_hasDerivAt {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x)
    (a : ℝ) (i : Fin n) : HasDerivAt (sawtoothOverfit hn x a) a (x i) := by
  have hev : ∀ j : Fin (n - 1), ∀ᶠ t in 𝓝 (x i),
      sawtoothRamp (sawLo x j) (sawHi x j) t = if j.1 < i.1 then 1 else 0 := fun j ↦ by
    have huv := sawLo_lt_sawHi hx j
    have hgap : x ⟨j.1, by omega⟩ < x ⟨j.1 + 1, by omega⟩ :=
      hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
    split_ifs with hij
    · have hle : x ⟨j.1 + 1, by omega⟩ ≤ x i :=
        hx.monotone (show (⟨j.1 + 1, by omega⟩ : Fin n) ≤ i from hij)
      filter_upwards [Ioi_mem_nhds (by rw [sawHi]; linarith : sawHi x j < x i)] with t ht
      exact sawtoothRamp_eq_one huv ht.le
    · have hle : x i ≤ x ⟨j.1, by omega⟩ :=
        hx.monotone (show i ≤ (⟨j.1, by omega⟩ : Fin n) from Nat.le_of_not_lt hij)
      filter_upwards [Iio_mem_nhds (by rw [sawLo]; linarith : x i < sawLo x j)] with t ht
      exact sawtoothRamp_eq_zero huv ht.le
  have hall : ∀ᶠ t in 𝓝 (x i), sawtoothOverfit hn x a t =
      x ⟨0, hn⟩ + a * (t - x ⟨0, hn⟩) +
        ∑ j : Fin (n - 1), (1 - a) * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) *
          (if j.1 < i.1 then 1 else 0) := by
    filter_upwards [eventually_all.mpr hev] with t ht
    rw [sawtoothOverfit_eq_ramp]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [ht j]
  have h1 : HasDerivAt (fun t ↦ x ⟨0, hn⟩ + a * (t - x ⟨0, hn⟩)) a (x i) := by
    simpa using (((hasDerivAt_id (x i)).sub_const (x ⟨0, hn⟩)).const_mul a).const_add (x ⟨0, hn⟩)
  refine HasDerivAt.congr_of_eventuallyEq ?_ hall
  simpa using h1.add_const (∑ j : Fin (n - 1),
    (1 - a) * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) * (if j.1 < i.1 then 1 else 0))

/-- At every data point $x_i$, `rightDeriv (sawtoothOverfit hn x a) (x i) = a`. -/
theorem sawtoothOverfit_rightDeriv {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x)
    (a : ℝ) (i : Fin n) : rightDeriv (sawtoothOverfit hn x a) (x i) = a := by
  have hd := sawtoothOverfit_hasDerivAt hn hx a i
  rw [rightDeriv_eq_deriv_of_differentiableAt hd.differentiableAt, hd.deriv]

/-- `sawtoothOverfit` is globally Lipschitz, hence locally absolutely continuous on every
interval. -/
theorem sawtoothOverfit_absCont {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x)
    (a c₁ c₂ : ℝ) : AbsolutelyContinuousOnInterval (sawtoothOverfit hn x a) c₁ c₂ := by
  have hmul_lip : ∀ {K : ℝ≥0} {f : ℝ → ℝ} (c : ℝ),
      LipschitzWith K f → LipschitzWith (‖c‖₊ * K) (fun t ↦ c * f t) := fun c hf ↦
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul t₁ t₂)
        (abs_nonneg c)
  have hlip_sum : ∃ K : ℝ≥0, LipschitzWith K (fun t ↦ ∑ j : Fin (n - 1),
      (1 - a) * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) *
        sawtoothRamp (sawLo x j) (sawHi x j) t) := by
    induction (Finset.univ : Finset (Fin (n - 1))) using Finset.induction with
    | empty => exact ⟨0, by simp⟩
    | insert j s hj ih =>
      obtain ⟨Ks, hKs⟩ := ih
      have hj_lip := hmul_lip ((1 - a) * (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩))
        (sawtoothRamp_lipschitzWith (sawLo_lt_sawHi hx j))
      exact ⟨_, by simpa [Finset.sum_insert hj] using hj_lip.add hKs⟩
  obtain ⟨K, hK⟩ := hlip_sum
  have hlin : LipschitzWith ‖a‖₊ (fun t ↦ x ⟨0, hn⟩ + a * (t - x ⟨0, hn⟩)) :=
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, show x ⟨0, hn⟩ + a * (t₁ - x ⟨0, hn⟩) -
        (x ⟨0, hn⟩ + a * (t₂ - x ⟨0, hn⟩)) = a * (t₁ - t₂) by ring, abs_mul, coe_nnNorm,
        Real.norm_eq_abs]
  have hfull : LipschitzWith (‖a‖₊ + K) (sawtoothOverfit hn x a) := by
    rw [funext (sawtoothOverfit_eq_ramp hn x a)]; exact hlin.add hK
  exact hfull.lipschitzOnWith.absolutelyContinuousOnInterval

/-- When $a = 0$, `sawtoothOverfit` is monotone non-decreasing (dashed curve in
Figure `\ref{fig-riskminimizers}`). -/
theorem sawtoothOverfit_monotone_zero {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : StrictMono x) :
    Monotone (sawtoothOverfit hn x 0) := by
  intro t₁ t₂ hle
  rw [sawtoothOverfit_eq_ramp, sawtoothOverfit_eq_ramp]
  simp only [zero_mul, add_zero, sub_zero, one_mul]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
  exact mul_le_mul_of_nonneg_left (sawtoothRamp_monotone (sawLo_lt_sawHi hx j) hle)
    (sub_nonneg.mpr (hx (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))).le)

/-- Right-derivative SURE loss of `sawtoothOverfit hn x a` is $2\sigma^2 a - \sigma^2$, which
can be driven arbitrarily negative as $a \to -\infty$. -/
theorem sawtoothOverfit_sureLossRight (σ : ℝ) {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : StrictMono x) (a : ℝ) :
    sureLossRight σ (sawtoothOverfit hn x a) x = 2 * σ ^ 2 * a - σ ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [sureLossRight_def]
  simp_rw [sawtoothOverfit_apply_eq hn hx a, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero,
    mul_zero, zero_add, sawtoothOverfit_rightDeriv hn hx a, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn_ne]

end OverfittingAndSawtooth

/-! ### 5. Oracle Estimator Properties (`prop-optimalproperties`) -/

section OptimalProperties

/-- Derivative of the posterior weight $w_i(x)$:
$w_i'(x) = \sigma^{-2} w_i(x)(\theta_i - d^*(x))$. -/
theorem hasDerivAt_oracleWeight {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (x : ℝ) (i : Fin n) :
    HasDerivAt (fun y ↦ oracleWeight σ θ y i)
      (σ⁻¹ ^ 2 * oracleWeight σ θ x i * (θ i - oracleEst σ θ x)) x := by
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hD_ne : ∑ j : Fin n, phiSigma σ (x - θ j) ≠ 0 :=
    (Finset.sum_pos (fun j _ ↦ phiSigma_pos hσ _) (fin_univ_nonempty hn)).ne'
  have hp : ∀ j : Fin n, HasDerivAt (fun y ↦ phiSigma σ (y - θ j))
      ((θ j - x) / σ ^ 2 * phiSigma σ (x - θ j)) x := fun j ↦ by
    simpa [Function.comp_def, neg_sub, mul_one] using
      (hasDerivAt_phiSigma σ (x - θ j)).comp x ((hasDerivAt_id x).sub_const (θ j))
  have hq := ((hp i).div (HasDerivAt.fun_sum fun j _ ↦ hp j) hD_ne).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ oracleWeight_def σ θ y i)
  convert hq using 1
  rw [oracleEst_eq_sum_oracleWeight, oracleWeight_def]
  have hsum_num : ∑ j : Fin n, (θ j - x) / σ ^ 2 * phiSigma σ (x - θ j) =
      (∑ j : Fin n, phiSigma σ (x - θ j)) *
        ((∑ j : Fin n, oracleWeight σ θ x j * θ j) - x) / σ ^ 2 := by
    have hmul_D : (∑ j : Fin n, phiSigma σ (x - θ j)) *
        ((∑ j : Fin n, oracleWeight σ θ x j * θ j) - x) =
        ∑ j : Fin n, (θ j - x) * phiSigma σ (x - θ j) := by
      simp_rw [oracleWeight_def, div_mul_eq_mul_div, ← Finset.sum_div, mul_sub,
        mul_div_cancel₀ _ hD_ne, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul_D, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_num]; field_simp [hσ_ne, hD_ne]; ring

private lemma sum_oracleWeight_sub_oracleEst {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) (x : ℝ) :
    ∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_oracleWeight_eq_one hσ hn θ x, one_mul, ← oracleEst_eq_sum_oracleWeight σ θ x, sub_self]

/-- Derivative of the oracle estimator $d^*(x)$:
$d^{*\prime}(x) = \sigma^{-2} \sum_i w_i(x) (\theta_i - d^*(x))^2$. -/
theorem hasDerivAt_oracleEst {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (x : ℝ) :
    HasDerivAt (oracleEst σ θ)
      (σ⁻¹ ^ 2 * ∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) ^ 2) x := by
  have hsum := (HasDerivAt.fun_sum fun i _ ↦
      (hasDerivAt_oracleWeight hσ hn θ x i).mul_const (θ i)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ oracleEst_eq_sum_oracleWeight σ θ y)
  convert hsum using 1
  calc σ⁻¹ ^ 2 * ∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) ^ 2
      = σ⁻¹ ^ 2 * (∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) * θ i -
          oracleEst σ θ x * ∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x)) := by
        congr 1; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ i : Fin n, σ⁻¹ ^ 2 * oracleWeight σ θ x i * (θ i - oracleEst σ θ x) * θ i := by
        rw [sum_oracleWeight_sub_oracleEst hσ hn θ x, mul_zero, sub_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise first derivative of $d^*(x)$. -/
theorem deriv_oracleEst {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) (x : ℝ) :
    deriv (oracleEst σ θ) x =
      σ⁻¹ ^ 2 * ∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) ^ 2 :=
  (hasDerivAt_oracleEst hσ hn θ x).deriv

/-- Second derivative of the oracle estimator $d^*(x)$:
$d^{*\prime\prime}(x) = \sigma^{-4} \sum_i w_i(x) (\theta_i - d^*(x))^3$. -/
theorem hasDerivAt_deriv_oracleEst {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (x : ℝ) :
    HasDerivAt (deriv (oracleEst σ θ))
      (σ⁻¹ ^ 4 * ∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) ^ 3) x := by
  have hd_est := hasDerivAt_oracleEst hσ hn θ x
  have hterm : ∀ i : Fin n, HasDerivAt
      (fun y ↦ oracleWeight σ θ y i * (θ i - oracleEst σ θ y) ^ 2)
      ((σ⁻¹ ^ 2 * oracleWeight σ θ x i * (θ i - oracleEst σ θ x)) *
          (θ i - oracleEst σ θ x) ^ 2 +
        oracleWeight σ θ x i *
          (2 * (θ i - oracleEst σ θ x) * -deriv (oracleEst σ θ) x)) x := fun i ↦ by
    have hpow := ((hasDerivAt_const x (θ i)).sub hd_est).fun_pow 2
    rw [← deriv_oracleEst hσ hn θ x] at hpow
    exact (hasDerivAt_oracleWeight hσ hn θ x i).mul
      (by simpa [Nat.cast_ofNat, pow_one, mul_assoc] using hpow)
  have hsum := ((HasDerivAt.fun_sum fun i _ ↦ hterm i).const_mul (σ⁻¹ ^ 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ deriv_oracleEst hσ hn θ y)
  convert hsum using 1
  have hcross : ∑ i : Fin n, oracleWeight σ θ x i *
      (2 * (θ i - oracleEst σ θ x) * -deriv (oracleEst σ θ) x) = 0 := by
    rw [show ∑ i : Fin n, oracleWeight σ θ x i *
        (2 * (θ i - oracleEst σ θ x) * -deriv (oracleEst σ θ) x) =
        (-2 * deriv (oracleEst σ θ) x) *
          ∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring]
    rw [sum_oracleWeight_sub_oracleEst hσ hn θ x, mul_zero]
  rw [Finset.sum_add_distrib, hcross, add_zero, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Pointwise second derivative of $d^*(x)$. -/
theorem deriv_deriv_oracleEst {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (x : ℝ) :
    deriv (deriv (oracleEst σ θ)) x =
      σ⁻¹ ^ 4 * ∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) ^ 3 :=
  (hasDerivAt_deriv_oracleEst hσ hn θ x).deriv

/-- Proposition `prop-optimalproperties` (1): $\min_i \theta_i \le d^*(x) \le \max_i \theta_i$. -/
theorem oracleEst_mem_Icc {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) (x : ℝ) :
    sampleMin hn θ ≤ oracleEst σ θ x ∧ oracleEst σ θ x ≤ sampleMax hn θ := by
  rw [oracleEst_eq_sum_oracleWeight]
  have hw1 := sum_oracleWeight_eq_one hσ hn θ x
  refine ⟨?_, ?_⟩
  · calc sampleMin hn θ = ∑ i : Fin n, oracleWeight σ θ x i * sampleMin hn θ := by
          rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ i : Fin n, oracleWeight σ θ x i * θ i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (sampleMin_le hn θ i) (oracleWeight_nonneg _ _ _ _)
  · calc ∑ i : Fin n, oracleWeight σ θ x i * θ i
        ≤ ∑ i : Fin n, oracleWeight σ θ x i * sampleMax hn θ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (le_sampleMax hn θ i) (oracleWeight_nonneg _ _ _ _)
      _ = sampleMax hn θ := by rw [← Finset.sum_mul, hw1, one_mul]

private lemma abs_sub_oracleEst_le_range {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) (x : ℝ) (i : Fin n) :
    |θ i - oracleEst σ θ x| ≤ sampleMax hn θ - sampleMin hn θ := by
  have hmem := oracleEst_mem_Icc hσ hn θ x
  rw [abs_sub_le_iff]; constructor <;> linarith [sampleMin_le hn θ i, le_sampleMax hn θ i]

/-- Proposition `prop-optimalproperties` (2):
$0 \le d^{*\prime}(x) \le \sigma^{-2} (\max_i \theta_i - \min_i \theta_i)^2$. -/
theorem deriv_oracleEst_nonneg_and_le {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) (x : ℝ) :
    0 ≤ deriv (oracleEst σ θ) x ∧
      deriv (oracleEst σ θ) x ≤ σ⁻¹ ^ 2 * (sampleMax hn θ - sampleMin hn θ) ^ 2 := by
  rw [deriv_oracleEst hσ hn θ x]
  refine ⟨mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (oracleWeight_nonneg _ _ _ _) (sq_nonneg _)), mul_le_mul_of_nonneg_left ?_
    (sq_nonneg _)⟩
  calc ∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) ^ 2
      ≤ ∑ i : Fin n, oracleWeight σ θ x i * (sampleMax hn θ - sampleMin hn θ) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
          rw [← sq_abs (θ i - oracleEst σ θ x)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_oracleEst_le_range hσ hn θ x i) 2)
          (oracleWeight_nonneg _ _ _ _)
    _ = (sampleMax hn θ - sampleMin hn θ) ^ 2 := by
        rw [← Finset.sum_mul, sum_oracleWeight_eq_one hσ hn θ x, one_mul]

/-- The oracle estimator $d^*(x)$ is monotone non-decreasing on $\mathbb{R}$. -/
theorem monotone_oracleEst {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    Monotone (oracleEst σ θ) :=
  monotone_of_deriv_nonneg (fun x ↦ (hasDerivAt_oracleEst hσ hn θ x).differentiableAt)
    fun x ↦ (deriv_oracleEst_nonneg_and_le hσ hn θ x).1

/-- The oracle estimator $d^*(x)$ is Lipschitz continuous with constant
$\sigma^{-2}(\max_i \theta_i - \min_i \theta_i)^2$. -/
theorem lipschitzWith_oracleEst {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    LipschitzWith ⟨σ⁻¹ ^ 2 * (sampleMax hn θ - sampleMin hn θ) ^ 2, by positivity⟩
      (oracleEst σ θ) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_oracleEst hσ hn θ x).differentiableAt) fun x ↦ ?_
  have hbd := deriv_oracleEst_nonneg_and_le hσ hn θ x
  change ‖deriv (oracleEst σ θ) x‖ ≤ σ⁻¹ ^ 2 * (sampleMax hn θ - sampleMin hn θ) ^ 2
  rw [Real.norm_of_nonneg hbd.1]; exact hbd.2

/-- The oracle estimator $d^*(x)$ is locally absolutely continuous on every interval. -/
theorem oracleEst_absCont {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (a c : ℝ) : AbsolutelyContinuousOnInterval (oracleEst σ θ) a c :=
  (lipschitzWith_oracleEst hσ hn θ).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Proposition `prop-optimalproperties` (4):
$|d^{*\prime\prime}(x)| \le \sigma^{-4} (\max_i \theta_i - \min_i \theta_i)^3$. -/
theorem abs_deriv_deriv_oracleEst_le {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ)
    (x : ℝ) :
    |deriv (deriv (oracleEst σ θ)) x| ≤ σ⁻¹ ^ 4 * (sampleMax hn θ - sampleMin hn θ) ^ 3 := by
  rw [deriv_deriv_oracleEst hσ hn θ x, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hσ.le) 4)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hσ.le) 4)
  calc |∑ i : Fin n, oracleWeight σ θ x i * (θ i - oracleEst σ θ x) ^ 3|
      ≤ ∑ i : Fin n, oracleWeight σ θ x i * |θ i - oracleEst σ θ x| ^ 3 :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
          rw [abs_mul, abs_of_nonneg (oracleWeight_nonneg _ _ _ _), abs_pow])
    _ ≤ ∑ i : Fin n, oracleWeight σ θ x i * (sampleMax hn θ - sampleMin hn θ) ^ 3 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_oracleEst_le_range hσ hn θ x i) 3)
          (oracleWeight_nonneg _ _ _ _)
    _ = (sampleMax hn θ - sampleMin hn θ) ^ 3 := by
        rw [← Finset.sum_mul, sum_oracleWeight_eq_one hσ hn θ x, one_mul]

/-- The derivative $d^{*\prime}(x)$ is Lipschitz continuous with constant
$\sigma^{-4}(\max_i \theta_i - \min_i \theta_i)^3$. -/
theorem lipschitzWith_deriv_oracleEst {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (θ : Fin n → ℝ) :
    LipschitzWith
      ⟨σ⁻¹ ^ 4 * (sampleMax hn θ - sampleMin hn θ) ^ 3,
        mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr (sampleMin_le_sampleMax hn θ)) 3)⟩
      (deriv (oracleEst σ θ)) :=
  lipschitzWith_of_nnNorm_deriv_le
    (fun x ↦ (hasDerivAt_deriv_oracleEst hσ hn θ x).differentiableAt)
    fun x ↦ abs_deriv_deriv_oracleEst_le hσ hn θ x

/-- Proposition `prop-optimalproperties` (3):
$TV(d^{*\prime}) \le \sigma^{-2} (\max_i \theta_i - \min_i \theta_i)^2$. -/
theorem eVariationOn_deriv_oracleEst_le {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) :
    eVariationOn (deriv (oracleEst σ θ)) Set.univ ≤
      ENNReal.ofReal (σ⁻¹ ^ 2 * (sampleMax hn θ - sampleMin hn θ) ^ 2) := by
  let r : ℝ := sampleMax hn θ - sampleMin hn θ
  have hr_nn : 0 ≤ r := sub_nonneg.mpr (sampleMin_le_sampleMax hn θ)
  have hf_cont : Continuous (deriv (oracleEst σ θ)) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_deriv_oracleEst hσ hn θ x).continuousAt
  have hff_cont : Continuous (deriv (deriv (oracleEst σ θ))) := by
    rw [funext (deriv_deriv_oracleEst hσ hn θ)]
    have hw_cont : ∀ i, Continuous (fun x ↦ oracleWeight σ θ x i) := fun i ↦
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_oracleWeight hσ hn θ x i).continuousAt
    have hd_cont : Continuous (oracleEst σ θ) := (lipschitzWith_oracleEst hσ hn θ).continuous
    fun_prop
  have hpt : ∀ t : ℝ, |deriv (deriv (oracleEst σ θ)) t| ≤
      σ⁻¹ ^ 2 * r * deriv (oracleEst σ θ) t := fun t ↦ by
    rw [deriv_deriv_oracleEst hσ hn θ t, deriv_oracleEst hσ hn θ t, abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hσ.le) 4)]
    have htri : |∑ i : Fin n, oracleWeight σ θ t i * (θ i - oracleEst σ θ t) ^ 3| ≤
        ∑ i : Fin n, oracleWeight σ θ t i * |θ i - oracleEst σ θ t| ^ 3 :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (oracleWeight_nonneg σ θ t i), abs_pow])
    have hle : ∑ i : Fin n, oracleWeight σ θ t i * |θ i - oracleEst σ θ t| ^ 3 ≤
        r * ∑ i : Fin n, oracleWeight σ θ t i * (θ i - oracleEst σ θ t) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc oracleWeight σ θ t i * |θ i - oracleEst σ θ t| ^ 3
          = oracleWeight σ θ t i * |θ i - oracleEst σ θ t| * (θ i - oracleEst σ θ t) ^ 2 := by
            rw [pow_succ', sq_abs, mul_assoc]
        _ ≤ oracleWeight σ θ t i * r * (θ i - oracleEst σ θ t) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (abs_sub_oracleEst_le_range hσ hn θ t i) (oracleWeight_nonneg _ _ _ _)) (sq_nonneg _)
        _ = r * (oracleWeight σ θ t i * (θ i - oracleEst σ θ t) ^ 2) := by ring
    calc σ⁻¹ ^ 4 * |∑ i : Fin n, oracleWeight σ θ t i * (θ i - oracleEst σ θ t) ^ 3|
        ≤ σ⁻¹ ^ 4 * (r * ∑ i : Fin n, oracleWeight σ θ t i * (θ i - oracleEst σ θ t) ^ 2) :=
          mul_le_mul_of_nonneg_left (htri.trans hle) (pow_nonneg (inv_nonneg.mpr hσ.le) 4)
      _ = σ⁻¹ ^ 2 * r *
            (σ⁻¹ ^ 2 * ∑ i : Fin n, oracleWeight σ θ t i * (θ i - oracleEst σ θ t) ^ 2) := by
          ring
  refine iSup_le fun ⟨p, u, hu, _⟩ ↦ ?_
  have hseg : ∀ k ∈ Finset.range p,
      edist (deriv (oracleEst σ θ) (u (k + 1))) (deriv (oracleEst σ θ) (u k)) ≤
        ENNReal.ofReal (σ⁻¹ ^ 2 * r * (oracleEst σ θ (u (k + 1)) - oracleEst σ θ (u k))) := by
    intro k _
    have huk : u k ≤ u (k + 1) := hu (Nat.le_succ k)
    have hint_le : |deriv (oracleEst σ θ) (u (k + 1)) - deriv (oracleEst σ θ) (u k)| ≤
        σ⁻¹ ^ 2 * r * (oracleEst σ θ (u (k + 1)) - oracleEst σ θ (u k)) := by
      calc |deriv (oracleEst σ θ) (u (k + 1)) - deriv (oracleEst σ θ) (u k)|
          = |∫ t in u k..u (k + 1), deriv (deriv (oracleEst σ θ)) t| := by
            rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _ ↦ (hasDerivAt_deriv_oracleEst hσ hn θ t).congr_deriv
                (deriv_deriv_oracleEst hσ hn θ t).symm)
              (hff_cont.intervalIntegrable (u k) (u (k + 1)))]
        _ ≤ ∫ t in u k..u (k + 1), |deriv (deriv (oracleEst σ θ)) t| :=
            intervalIntegral.abs_integral_le_integral_abs huk
        _ ≤ ∫ t in u k..u (k + 1), σ⁻¹ ^ 2 * r * deriv (oracleEst σ θ) t :=
            intervalIntegral.integral_mono_on huk
              (hff_cont.abs.intervalIntegrable (u k) (u (k + 1)))
              ((hf_cont.const_mul _).intervalIntegrable (u k) (u (k + 1))) (fun t _ ↦ hpt t)
        _ = σ⁻¹ ^ 2 * r * ∫ t in u k..u (k + 1), deriv (oracleEst σ θ) t :=
            intervalIntegral.integral_const_mul _ _
        _ = σ⁻¹ ^ 2 * r * (oracleEst σ θ (u (k + 1)) - oracleEst σ θ (u k)) := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun t _ ↦ (hasDerivAt_oracleEst hσ hn θ t).congr_deriv
                (deriv_oracleEst hσ hn θ t).symm)
              (hf_cont.intervalIntegrable (u k) (u (k + 1)))]
    rw [edist_dist, Real.dist_eq]; exact ENNReal.ofReal_le_ofReal hint_le
  have hnonneg : ∀ k ∈ Finset.range p,
      0 ≤ σ⁻¹ ^ 2 * r * (oracleEst σ θ (u (k + 1)) - oracleEst σ θ (u k)) := fun k _ ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) hr_nn)
      (sub_nonneg.mpr (monotone_oracleEst hσ hn θ (hu (Nat.le_succ k))))
  calc ∑ k ∈ Finset.range p, edist (deriv (oracleEst σ θ) (u (k + 1))) (deriv (oracleEst σ θ) (u k))
      ≤ ∑ k ∈ Finset.range p,
          ENNReal.ofReal (σ⁻¹ ^ 2 * r * (oracleEst σ θ (u (k + 1)) - oracleEst σ θ (u k))) :=
        Finset.sum_le_sum hseg
    _ = ENNReal.ofReal (σ⁻¹ ^ 2 * r * (oracleEst σ θ (u p) - oracleEst σ θ (u 0))) := by
        rw [← ENNReal.ofReal_sum_of_nonneg hnonneg, ← Finset.mul_sum,
          Finset.sum_range_sub (fun k ↦ oracleEst σ θ (u k)) p]
    _ ≤ ENNReal.ofReal (σ⁻¹ ^ 2 * r ^ 2) := ENNReal.ofReal_le_ofReal (by
        rw [sq r, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (by
          linarith [(oracleEst_mem_Icc hσ hn θ (u 0)).1, (oracleEst_mem_Icc hσ hn θ (u p)).2])
          (mul_nonneg (sq_nonneg _) hr_nn))

/-- Right-derivative total variation bound for $d^*$ matching `classD1`. -/
theorem eVariationOn_rightDeriv_oracleEst_le {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) :
    eVariationOn (rightDeriv (oracleEst σ θ)) Set.univ ≤
      ENNReal.ofReal (σ⁻¹ ^ 2 * (sampleMax hn θ - sampleMin hn θ) ^ 2) := by
  have hfun : rightDeriv (oracleEst σ θ) = deriv (oracleEst σ θ) := funext fun x ↦
    rightDeriv_eq_deriv_of_differentiableAt (hasDerivAt_oracleEst hσ hn θ x).differentiableAt
  rw [hfun]; exact eVariationOn_deriv_oracleEst_le hσ hn θ

end OptimalProperties

/-! ### 6. High-Probability Membership (`lemma-prob`) and Deterministic Class Bounds -/

section ClassMembershipAndProb

/-- Deterministic membership criterion for $d^* \in \mathcal{D}_{1,n}$: whenever
$[\min_i \theta_i, \max_i \theta_i] \subseteq [\min_i x_i - b, \max_i x_i + b]$, we have
$d^* \in \mathcal{D}_{1,n}(x)$. -/
theorem oracleEst_mem_classD1_of_bounds {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b : ℝ}
    {θ x : Fin n → ℝ} (hmin : sampleMin hn x - b ≤ sampleMin hn θ)
    (hmax : sampleMax hn θ ≤ sampleMax hn x + b) :
    oracleEst σ θ ∈ classD1 σ hn b x := by
  rw [mem_classD1_iff]
  refine ⟨fun t ↦ ⟨hmin.trans (oracleEst_mem_Icc hσ hn θ t).1,
      (oracleEst_mem_Icc hσ hn θ t).2.trans hmax⟩,
    monotone_oracleEst hσ hn θ, oracleEst_absCont hσ hn θ, ?_⟩
  have hr_nn : 0 ≤ sampleMax hn θ - sampleMin hn θ :=
    sub_nonneg.mpr (sampleMin_le_sampleMax hn θ)
  have htau : σ⁻¹ ^ 2 * (sampleMax hn θ - sampleMin hn θ) ^ 2 ≤ tauBound σ hn b x := by
    rw [tauBound_def]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_nn (by linarith) 2) (sq_nonneg _)
  exact (eVariationOn_rightDeriv_oracleEst_le hσ hn θ).trans (ENNReal.ofReal_le_ofReal htau)

/-- Deterministic membership criterion for $d^* \in \mathcal{D}_{0,n}$. -/
theorem oracleEst_mem_classD0_of_bounds {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b : ℝ}
    {θ x : Fin n → ℝ} (hmin : sampleMin hn x - b ≤ sampleMin hn θ)
    (hmax : sampleMax hn θ ≤ sampleMax hn x + b) :
    oracleEst σ θ ∈ classD0 hn b x :=
  classD1_subset_classD0 σ hn b x (oracleEst_mem_classD1_of_bounds hσ hn hmin hmax)

/-- Deterministic membership criterion for $d^* \in \mathcal{C}_{0,n}$. -/
theorem oracleEst_mem_classC0_of_bounds {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b : ℝ}
    {θ x : Fin n → ℝ} (hmin : sampleMin hn x - b ≤ sampleMin hn θ)
    (hmax : sampleMax hn θ ≤ sampleMax hn x + b) :
    oracleEst σ θ ∈ classC0 hn b x :=
  classD0_subset_classC0 hn b x (oracleEst_mem_classD0_of_bounds hσ hn hmin hmax)

private lemma range_bounds_of_oracleEst_mem_Icc {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    {b : ℝ} {θ x : Fin n → ℝ}
    (h : ∀ t, oracleEst σ θ t ∈ Icc (sampleMin hn x - b) (sampleMax hn x + b)) :
    sampleMin hn x - b ≤ sampleMin hn θ ∧ sampleMax hn θ ≤ sampleMax hn x + b :=
  ⟨ge_of_tendsto (oracleEst_tendsto_min hσ hn θ) (Eventually.of_forall fun t ↦ (h t).1),
    le_of_tendsto (oracleEst_tendsto_max hσ hn θ) (Eventually.of_forall fun t ↦ (h t).2)⟩

/-- Exact characterization of $d^* \in \mathcal{D}_{1,n}(x)$ via sample range containment. -/
theorem oracleEst_mem_classD1_iff {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b : ℝ}
    {θ x : Fin n → ℝ} :
    oracleEst σ θ ∈ classD1 σ hn b x ↔
      sampleMin hn x - b ≤ sampleMin hn θ ∧ sampleMax hn θ ≤ sampleMax hn x + b :=
  ⟨fun hmem ↦ range_bounds_of_oracleEst_mem_Icc hσ hn (mem_classD1_iff.mp hmem).1,
    fun ⟨hmin, hmax⟩ ↦ oracleEst_mem_classD1_of_bounds hσ hn hmin hmax⟩

/-- Exact characterization of $d^* \in \mathcal{D}_{0,n}(x)$ via sample range containment. -/
theorem oracleEst_mem_classD0_iff {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b : ℝ}
    {θ x : Fin n → ℝ} :
    oracleEst σ θ ∈ classD0 hn b x ↔
      sampleMin hn x - b ≤ sampleMin hn θ ∧ sampleMax hn θ ≤ sampleMax hn x + b :=
  ⟨fun hmem ↦ range_bounds_of_oracleEst_mem_Icc hσ hn (mem_classD0_iff.mp hmem).1,
    fun ⟨hmin, hmax⟩ ↦ oracleEst_mem_classD0_of_bounds hσ hn hmin hmax⟩

/-- Exact characterization of $d^* \in \mathcal{C}_{0,n}(x)$ via sample range containment. -/
theorem oracleEst_mem_classC0_iff {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) {b : ℝ}
    {θ x : Fin n → ℝ} :
    oracleEst σ θ ∈ classC0 hn b x ↔
      sampleMin hn x - b ≤ sampleMin hn θ ∧ sampleMax hn θ ≤ sampleMax hn x + b :=
  ⟨fun hmem ↦ range_bounds_of_oracleEst_mem_Icc hσ hn (mem_classC0_iff.mp hmem).1,
    fun ⟨hmin, hmax⟩ ↦ oracleEst_mem_classC0_of_bounds hσ hn hmin hmax⟩

/-- Failure event containment: $\{d^* \notin \mathcal{D}_{1,n}\} \subseteq
\bigcup_i \{|X_i - \theta_i| \ge b\}$. -/
theorem oracleEst_notMem_classD1_subset {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (b : ℝ) (θ : Fin n → ℝ) (X : Fin n → Ω → ℝ) :
    {ω | oracleEst σ θ ∉ classD1 σ hn b (fun i ↦ X i ω)} ⊆
      ⋃ i : Fin n, {ω | b ≤ |X i ω - θ i|} := by
  intro ω hω; rw [Set.mem_iUnion]; by_contra! hlt
  have hb : ∀ i, |X i ω - θ i| ≤ b := fun i ↦ (not_le.mp (by simpa using hlt i)).le
  exact hω (oracleEst_mem_classD1_of_bounds hσ hn
    (le_sampleMin hn θ fun i ↦
      by linarith [(abs_sub_le_iff.mp (hb i)).1, sampleMin_le hn (fun i ↦ X i ω) i])
    (sampleMax_le hn θ fun i ↦
      by linarith [(abs_sub_le_iff.mp (hb i)).2, le_sampleMax hn (fun i ↦ X i ω) i]))

private lemma oracleEst_mem_classD1_set_eq {Ω : Type*} {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (b : ℝ) (θ : Fin n → ℝ) (X : Fin n → Ω → ℝ) :
    {ω | oracleEst σ θ ∈ classD1 σ hn b (fun i ↦ X i ω)} =
      {ω | sampleMin hn (fun i ↦ X i ω) - b ≤ sampleMin hn θ} ∩
        {ω | sampleMax hn θ ≤ sampleMax hn (fun i ↦ X i ω) + b} := by
  ext ω; simp [oracleEst_mem_classD1_iff hσ hn]

/-- Measurability of the oracle membership event $\{d^* \in \mathcal{D}_{1,n}\}$ when the
observations $X_i$ are measurable. -/
theorem measurableSet_oracleEst_mem_classD1 {Ω : Type*} [MeasurableSpace Ω] {σ : ℝ} (hσ : 0 < σ)
    {n : ℕ} (hn : 0 < n) (b : ℝ) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) :
    MeasurableSet {ω | oracleEst σ θ ∈ classD1 σ hn b (fun i ↦ X i ω)} := by
  rw [oracleEst_mem_classD1_set_eq hσ hn b θ X]
  have hX_vec : Measurable (fun ω (i : Fin n) ↦ X i ω) := Measurable.of_eval hX
  exact (((measurable_sampleMin hn).comp hX_vec).sub_const b measurableSet_Iic).inter
    (((measurable_sampleMax hn).comp hX_vec).add_const b measurableSet_Ici)

/-- Null-measurability of $\{d^* \in \mathcal{D}_{1,n}\}$ under `HasLaw` alone. -/
theorem nullMeasurableSet_oracleEst_mem_classD1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n) (b : ℝ) (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) P) :
    NullMeasurableSet {ω | oracleEst σ θ ∈ classD1 σ hn b (fun i ↦ X i ω)} P := by
  rw [oracleEst_mem_classD1_set_eq hσ hn b θ X]
  have hX_vec : AEMeasurable (fun ω (i : Fin n) ↦ X i ω) P := AEMeasurable.of_eval hX
  exact (((measurable_sampleMin hn).comp_aemeasurable hX_vec).sub_const b |>.nullMeasurable
    measurableSet_Iic).inter
    (((measurable_sampleMax hn).comp_aemeasurable hX_vec).add_const b |>.nullMeasurable
      measurableSet_Ici)

private lemma measureReal_iUnion_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P)
    {b : ℝ} (hb : 0 ≤ b) :
    P.real (⋃ i : Fin n, {ω | b ≤ |X i ω - θ i|}) ≤
      2 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) := by
  have hsub : ∀ i : Fin n, P.real {ω | b ≤ |X i ω - θ i|} ≤
      2 * Real.exp (-b ^ 2 / (2 * σ ^ 2)) := fun i ↦ by
    have hlaw_diff : HasLaw (fun ω ↦ X i ω - θ i) (gaussianReal 0 (sigmaSq σ)) P := by
      simpa only [sub_self] using gaussianReal_sub_const (hlaw i) (θ i)
    simpa [coe_sigmaSq] using
      hlaw_diff.hasSubgaussianMGF_gaussianReal_zero.measure_abs_ge_le
        (sigmaSq_pos_iff.mpr hσ.ne') hb
  calc P.real (⋃ i : Fin n, {ω | b ≤ |X i ω - θ i|})
      ≤ ∑ i : Fin n, P.real {ω | b ≤ |X i ω - θ i|} := by
        simpa using measureReal_biUnion_finset_le Finset.univ
          (fun i ↦ {ω | b ≤ |X i ω - θ i|})
    _ ≤ ∑ _i : Fin n, 2 * Real.exp (-b ^ 2 / (2 * σ ^ 2)) := Finset.sum_le_sum fun i _ ↦ hsub i
    _ = 2 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Sharp two-factor form of Lemma `lemma-prob`:
$P(d^* \notin \mathcal{D}_{1,n}) \le 2n \exp(-b_n^2 / (2\sigma^2))$. -/
theorem measureReal_oracleEst_notMem_classD1_le_two {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | oracleEst σ θ ∉ classD1 σ hn b (fun i ↦ X i ω)} ≤
      2 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) :=
  (measureReal_mono (oracleEst_notMem_classD1_subset hσ hn b θ X) (measure_ne_top P _)).trans
    (measureReal_iUnion_abs_sub_le hσ θ hlaw hb)

/-- Lemma `lemma-prob` (`paper.tex`, `supplement.tex`):
$P(d^* \notin \mathcal{D}_{1,n}) \le 6n \exp(-b_n^2 / (2\sigma^2))$. -/
theorem measureReal_oracleEst_notMem_classD1_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | oracleEst σ θ ∉ classD1 σ hn b (fun i ↦ X i ω)} ≤
      6 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) := by
  refine (measureReal_oracleEst_notMem_classD1_le_two hσ hn θ hlaw hb).trans ?_
  rw [mul_assoc 2, mul_assoc 6]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Polynomial-rate specialization of Lemma `lemma-prob` (`paper.tex`, `supplement.tex`): when
$b_n = \sqrt{K \sigma^2 \log n}$ with $K \ge 0$ and $n \ge 1$,
$P(d^* \notin \mathcal{D}_{1,n}) \le 6 n^{1 - K / 2}$. -/
theorem measureReal_oracleEst_notMem_classD1_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n)
    (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) {K : ℝ} (hK : 0 ≤ K) :
    P.real {ω | oracleEst σ θ ∉ classD1 σ hn (√(K * σ ^ 2 * Real.log n)) (fun i ↦ X i ω)} ≤
      6 * (n : ℝ) ^ (1 - K / 2) := by
  have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hrad_nn : 0 ≤ K * σ ^ 2 * Real.log n :=
    mul_nonneg (mul_nonneg hK (sq_nonneg σ)) (Real.log_nonneg (Nat.one_le_cast.mpr hn))
  have hbd := measureReal_oracleEst_notMem_classD1_le hσ hn θ hlaw
    (b := √(K * σ ^ 2 * Real.log n)) (Real.sqrt_nonneg _)
  have hexp_eq : (n : ℝ) * Real.exp (-(√(K * σ ^ 2 * Real.log n)) ^ 2 / (2 * σ ^ 2)) =
      (n : ℝ) ^ (1 - K / 2) := by
    rw [Real.sq_sqrt hrad_nn]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    rw [show -(K * σ ^ 2 * Real.log n) / (2 * σ ^ 2) = (-K / 2) * Real.log n by field_simp [hσ_ne],
      mul_comm (-K / 2) (Real.log n), Real.exp_mul, Real.exp_log hnr_pos]
    conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hnr_pos]; congr 1; ring
  exact hbd.trans_eq ((mul_assoc _ _ _).trans (congrArg (6 * ·) hexp_eq))

/-- High-probability membership bound for $\mathcal{D}_{0,n}$:
$P(d^* \notin \mathcal{D}_{0,n}) \le 4n \exp(-b_n^2 / (2\sigma^2))$. -/
theorem measureReal_oracleEst_notMem_classD0_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | oracleEst σ θ ∉ classD0 hn b (fun i ↦ X i ω)} ≤
      4 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) := by
  have hsub : {ω | oracleEst σ θ ∉ classD0 hn b (fun i ↦ X i ω)} ⊆
      {ω | oracleEst σ θ ∉ classD1 σ hn b (fun i ↦ X i ω)} := fun _ hω h1 ↦
    hω (classD1_subset_classD0 σ hn b _ h1)
  refine ((measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_oracleEst_notMem_classD1_le_two hσ hn θ hlaw hb)).trans ?_
  rw [mul_assoc 2, mul_assoc 4]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- High-probability membership bound for $\mathcal{C}_{0,n}$:
$P(d^* \notin \mathcal{C}_{0,n}) \le 6n \exp(-b_n^2 / (2\sigma^2))$. -/
theorem measureReal_oracleEst_notMem_classC0_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (X i) (gaussianReal (θ i) (sigmaSq σ)) P) {b : ℝ} (hb : 0 ≤ b) :
    P.real {ω | oracleEst σ θ ∉ classC0 hn b (fun i ↦ X i ω)} ≤
      6 * (n : ℝ) * Real.exp (-b ^ 2 / (2 * σ ^ 2)) := by
  have hsub : {ω | oracleEst σ θ ∉ classC0 hn b (fun i ↦ X i ω)} ⊆
      {ω | oracleEst σ θ ∉ classD1 σ hn b (fun i ↦ X i ω)} := fun _ hω h1 ↦
    hω (classD0_subset_classC0 hn b _ (classD1_subset_classD0 σ hn b _ h1))
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (measureReal_oracleEst_notMem_classD1_le hσ hn θ hlaw hb)

end ClassMembershipAndProb

end Papers.arxiv_2205_00336
