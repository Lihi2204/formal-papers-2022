module


/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Pilosov, Carlos
   del-Castillo-Negrete, Tian Yu Yen, Troy Butler, Clint Dawson, "Parameter Estimation with
   Maximal Updated Densities", arXiv:2212.04587, https://arxiv.org/abs/2212.04587, DOI:
   https://doi.org/10.1016/j.cma.2023.115906. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2212_04587.DataConsistent

/-!
# Quintic 1D Bayesian vs. Data-Consistent Comparison Example

Formalization of Section 2.2 of M. Pilosov,
C. del-Castillo-Negrete, T. Yu Yen, T. Butler, and C. Dawson, *Parameter Estimation with Maximal
Updated Densities* (`arXiv:2212.04587 (v1)`, `arXiv:2212.04587`), proved in standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

For the parameter space $\Lambda = [-1, 1]$, quality-of-interest map $Q(\lambda) = \lambda^5$,
and observed distribution $N(0.25, 0.1^2)$, we define the exact pushforward Radon–Nikodym density
equal to $(1/10)|q|^{-4/5}$ on $[-1, 1] \setminus \{0\}$ and $\top$ at $q = 0$, prove that the
updated density $\pi_{\mathrm{update}}$ is invariant a.e. under arbitrary a.e. positive finite
initial densities $\pi_{\mathrm{init}}$, establish pointwise equality on $\mathbb{R}$ for the
truncated observation density (including at $\lambda = 0$), and verify predictability and
data-consistent pullback for the truncated Gaussian observation density on $[-1, 1]$. The
mode-shift optimization proofs (`quinticUpdatedDensityReal_quarter_lt` through
`isUniqueMudPointReal_quinticUpdatedDensityReal_Icc`, establishing the unique MUD point
$q_\star^{1/5}$ where $q_\star = (5 + \sqrt{189/5}) / 40$) live in `ComparisonModeShift.lean`.

## Main declarations

- `Papers.arxiv_2212_04587.uniformUnitIntervalNegOneOne`,
  `Papers.arxiv_2212_04587.isProbabilityMeasure_uniformUnitIntervalNegOneOne`: uniform density on
  $[-1, 1]$ with respect to Lebesgue measure.
- `Papers.arxiv_2212_04587.quinticPushforwardDensity`,
  `Papers.arxiv_2212_04587.dciPredictedMeasure_quintic_uniform`: exact pushforward Radon–Nikodym
  density of $\mathcal{U}([-1, 1])$ under $Q(\lambda) = \lambda^5$ ($(1/10)|q|^{-4/5}$ on
  $[-1, 1] \setminus \{0\}$ and $\top$ at $q = 0$).
- `Papers.arxiv_2212_04587.quinticUpdatedDensityReal`,
  `Papers.arxiv_2212_04587.dciUpdatedDensity_quintic_ae_eq_ofReal`,
  `Papers.arxiv_2212_04587.dciUpdatedDensity_quintic_restrict_ae_eq_ofReal`,
  `Papers.arxiv_2212_04587.dciUpdatedDensity_quintic_uniform_ae_eq_ofReal`,
  `Papers.arxiv_2212_04587.dciUpdatedDensity_quintic_uniform_eq_ofReal`: a.e. initial-density
  invariance and pointwise equality on $\mathbb{R}$ for the truncated observation density.
- `Papers.arxiv_2212_04587.isPredictable_gaussian_quinticPushforwardDensity`,
  `Papers.arxiv_2212_04587.isDataConsistentPullback_quintic_truncated`: predictability and
  data-consistent pullback for the Gaussian observed density truncated to $[-1, 1]$.

## Source correspondence

* `main.tex`, Section 2.2:
  quintic pushforward density, initial-density invariance (line 634), predictability, and
  data-consistency (lines 592–593, 631–636).

## Formalization notes

Two formalization notes apply to `\label{sec:comparison_example}` of `main.tex`:

1. Lines 592–593 set $\mathcal{D} = Q([-1, 1]) = [-1, 1]$ while prescribing
   $\mathbb{P}_{\mathrm{obs}} \sim N(0.25, 0.1^2)$, whose density is strictly positive outside
   $[-1, 1]$ where the predicted density vanishes; predictability and data-consistency on
   $\mathbb{R}$ therefore require restricting or truncating $\pi_{\mathrm{obs}}$ to $[-1, 1]$
   (`Papers.arxiv_2212_04587.isPredictable_gaussian_quinticPushforwardDensity`,
   `Papers.arxiv_2212_04587.isDataConsistentPullback_quintic_truncated`), and assigning
   $\pi_{\mathrm{pred}}(0) = \top$ yields pointwise equality everywhere including $\lambda = 0$
   (`Papers.arxiv_2212_04587.dciUpdatedDensity_quintic_uniform_eq_ofReal`).
2. Lines 631–636 state that for $Q(\lambda) = \lambda^5$ on $[-1, 1]$ with
   $\pi_{\mathrm{obs}} = N(0.25, 0.1^2)$, the exact MUD point is $0.25^{1/5}$ independently of
   $\pi_{\mathrm{init}}$. While $\pi_{\mathrm{update}}$ is indeed invariant to any a.e. positive
   finite measurable $\pi_{\mathrm{init}}$
   (`Papers.arxiv_2212_04587.dciUpdatedDensity_quintic_ae_eq_ofReal`), the Jacobian factor
   $|Q'(\lambda)| = 5 \lambda^4$ in
   $\pi_{\mathrm{update}}(\lambda) = 5 \lambda^4 \pi_{\mathrm{obs}}(\lambda^5)$ shifts the mode
   away from $0.25^{1/5}$ to the unique maximizer $q_\star^{1/5}$ where
   $q_\star = (5 + \sqrt{189/5}) / 40 \approx 0.2787$; see `ComparisonModeShift.lean`.
-/

public section

namespace Papers.arxiv_2212_04587

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal Real

noncomputable section

section QuinticComparisonExample

/-- Uniform density `1 / 2` supported on `[-1, 1]` with respect to Lebesgue measure. -/
@[expose] def uniformUnitIntervalNegOneOne : ℝ → ℝ≥0∞ :=
  Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ≥0∞))

lemma uniformUnitIntervalNegOneOne_def :
    uniformUnitIntervalNegOneOne =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ≥0∞)) :=
  rfl

@[simp, grind =]
lemma uniformUnitIntervalNegOneOne_apply (x : ℝ) :
    uniformUnitIntervalNegOneOne x =
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 / 2 : ℝ≥0∞)) x :=
  rfl

@[fun_prop]
lemma measurable_uniformUnitIntervalNegOneOne : Measurable uniformUnitIntervalNegOneOne :=
  measurable_const.indicator measurableSet_Icc

/-- `volume.withDensity uniformUnitIntervalNegOneOne` is a probability measure. -/
theorem isProbabilityMeasure_uniformUnitIntervalNegOneOne :
    IsProbabilityMeasure (volume.withDensity uniformUnitIntervalNegOneOne) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, uniformUnitIntervalNegOneOne_def,
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc]
  have htwo : (1 : ℝ) - -1 = 2 := by norm_num
  rw [htwo, ENNReal.ofReal_ofNat, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Exact pushforward Radon–Nikodym density of the uniform measure on `[-1, 1]` under
`Q(λ) = λ ^ 5`, equal to `(1 / 10) * |q| ^ (-4 / 5)` on `[-1, 1] \ {0}`, `⊤` at `q = 0`, and
`0` outside `[-1, 1]`. -/
@[expose] def quinticPushforwardDensity (q : ℝ) : ℝ≥0∞ :=
  if q ∈ Set.Icc (-1 : ℝ) 1 then
    if q = 0 then ⊤ else ENNReal.ofReal ((1 / 10 : ℝ) * |q| ^ (-(4 : ℝ) / 5))
  else 0

lemma quinticPushforwardDensity_def :
    quinticPushforwardDensity = fun q : ℝ ↦
      if q ∈ Set.Icc (-1 : ℝ) 1 then
        if q = 0 then ⊤ else ENNReal.ofReal ((1 / 10 : ℝ) * |q| ^ (-(4 : ℝ) / 5))
      else 0 :=
  rfl

@[simp, grind =]
lemma quinticPushforwardDensity_apply (q : ℝ) :
    quinticPushforwardDensity q =
      if q ∈ Set.Icc (-1 : ℝ) 1 then
        if q = 0 then ⊤ else ENNReal.ofReal ((1 / 10 : ℝ) * |q| ^ (-(4 : ℝ) / 5))
      else 0 :=
  rfl

@[fun_prop]
lemma measurable_quinticPushforwardDensity : Measurable quinticPushforwardDensity := by
  rw [quinticPushforwardDensity_def]
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  refine Measurable.ite (measurableSet_singleton (0 : ℝ)) measurable_const ?_
  fun_prop

private def signedFifthRoot (q : ℝ) : ℝ :=
  if 0 ≤ q then q ^ (1 / 5 : ℝ) else -((-q) ^ (1 / 5 : ℝ))

private lemma measurable_signedFifthRoot : Measurable signedFifthRoot :=
  Measurable.ite (measurableSet_Ici) (measurable_id.pow_const _)
    ((measurable_id.neg.pow_const _).neg)

private lemma signedFifthRoot_pow_five (q : ℝ) : (signedFifthRoot q) ^ 5 = q := by
  unfold signedFifthRoot
  split_ifs with hq
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    norm_num
  · have hq' : 0 ≤ -q := by linarith
    have hodd : Odd 5 := by decide
    rw [hodd.neg_pow, ← Real.rpow_natCast, ← Real.rpow_mul hq']
    norm_num

private lemma pow_five_strictMono : StrictMono (fun x : ℝ ↦ x ^ 5) :=
  (by decide : Odd 5).strictMono_pow

private lemma signedFifthRoot_pow_five_left (x : ℝ) : signedFifthRoot (x ^ 5) = x :=
  pow_five_strictMono.injective (signedFifthRoot_pow_five (x ^ 5))

private lemma pow_five_mem_Icc_iff {x : ℝ} :
    x ^ 5 ∈ Set.Icc (-1 : ℝ) 1 ↔ x ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [Set.mem_Icc]
  have hm1 : (-1 : ℝ) ^ 5 = -1 := by norm_num
  have h1 : (1 : ℝ) ^ 5 = 1 := by norm_num
  simpa only [hm1, h1] using
    and_congr (pow_five_strictMono.le_iff_le (a := -1) (b := x))
      (pow_five_strictMono.le_iff_le (a := x) (b := 1))

private lemma signedFifthRoot_pow_four (q : ℝ) :
    (signedFifthRoot q) ^ 4 = |q| ^ (4 / 5 : ℝ) := by
  unfold signedFifthRoot
  split_ifs with hq
  · rw [abs_of_nonneg hq, ← Real.rpow_natCast, ← Real.rpow_mul hq]
    norm_num
  · have hq' : 0 ≤ -q := by linarith
    rw [abs_of_neg (not_le.1 hq), (by decide : Even 4).neg_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hq']
    norm_num

private def quinticPushforwardDensityOf (π_init : ℝ → ℝ≥0∞) (q : ℝ) : ℝ≥0∞ :=
  if q ∈ Set.Icc (-1 : ℝ) 1 ∧ q ≠ 0 then
    π_init (signedFifthRoot q) / ENNReal.ofReal (5 * (signedFifthRoot q) ^ 4)
  else 0

private lemma measurable_quinticPushforwardDensityOf {π_init : ℝ → ℝ≥0∞}
    (hπ : Measurable π_init) : Measurable (quinticPushforwardDensityOf π_init) := by
  unfold quinticPushforwardDensityOf
  refine Measurable.ite (measurableSet_Icc.inter (measurableSet_singleton (0 : ℝ)).compl) ?_
    measurable_const
  exact (hπ.comp measurable_signedFifthRoot).div
    (Measurable.ennreal_ofReal (measurable_const.mul (measurable_signedFifthRoot.pow_const 4)))

private lemma dciPredictedMeasure_quintic_general (π_init : ℝ → ℝ≥0∞) :
    dciPredictedMeasure (fun x : ℝ ↦ x ^ 5)
      (volume.withDensity (Set.indicator (Set.Icc (-1 : ℝ) 1) π_init)) =
      volume.withDensity (quinticPushforwardDensityOf π_init) := by
  ext E hE
  rw [dciPredictedMeasure_apply _ _ (by fun_prop) hE,
    withDensity_apply _ ((continuous_pow 5).measurable hE),
    withDensity_apply _ hE, ← lintegral_indicator hE]
  have himg : (fun x : ℝ ↦ x ^ 5) '' Set.univ = Set.univ := by
    ext q
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨signedFifthRoot q, signedFifthRoot_pow_five q⟩
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 5) (5 * x ^ 4) Set.univ x := fun x _ ↦ by
    convert (hasDerivAt_pow 5 x).hasDerivWithinAt using 2
  have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
    hderiv (pow_five_strictMono.monotone.monotoneOn _)
    (E.indicator (quinticPushforwardDensityOf π_init))
  rw [himg, Measure.restrict_univ] at hcov
  rw [hcov, ← lintegral_indicator ((continuous_pow 5).measurable hE)]
  refine lintegral_congr_ae ?_
  have hne0 : ∀ᵐ (x : ℝ) ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne0] with x hx0
  have hx5_ne0 : x ^ 5 ≠ 0 := pow_ne_zero 5 hx0
  have h5x4_pos : 0 < 5 * x ^ 4 := by positivity
  by_cases hxE : x ^ 5 ∈ E
  · by_cases hxIcc : x ∈ Set.Icc (-1 : ℝ) 1
    · have hx5_Icc : x ^ 5 ∈ Set.Icc (-1 : ℝ) 1 := pow_five_mem_Icc_iff.2 hxIcc
      simp only [Set.mem_preimage, hxE, Set.indicator_of_mem, hxIcc,
        quinticPushforwardDensityOf, signedFifthRoot_pow_five_left]
      rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨hx5_Icc, hx5_ne0⟩ h]
      exact (ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 h5x4_pos).ne'
        ENNReal.ofReal_ne_top).symm
    · have hx5_nIcc : x ^ 5 ∉ Set.Icc (-1 : ℝ) 1 := mt pow_five_mem_Icc_iff.1 hxIcc
      simp [hxE, hxIcc, quinticPushforwardDensityOf, hx5_nIcc]
  · simp [hxE]

/-- Exact pushforward density of the uniform initial distribution on `[-1, 1]` under
`Q(λ) = λ ^ 5`. -/
theorem dciPredictedMeasure_quintic_uniform :
    dciPredictedMeasure (fun x : ℝ ↦ x ^ 5) (volume.withDensity uniformUnitIntervalNegOneOne) =
      volume.withDensity quinticPushforwardDensity := by
  rw [uniformUnitIntervalNegOneOne_def, dciPredictedMeasure_quintic_general]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ q ∂volume, q ≠ (0 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hne0] with q hq0
  simp only [quinticPushforwardDensityOf, quinticPushforwardDensity_apply]
  by_cases hqIcc : q ∈ Set.Icc (-1 : ℝ) 1
  · rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨hqIcc, hq0⟩ h, ite_eq_left_iff.2 (fun h ↦ absurd hqIcc h),
      ite_eq_right_iff.2 (fun h ↦ absurd h hq0), signedFifthRoot_pow_four q]
    have hq_abs : 0 < |q| := abs_pos.2 hq0
    have hden_pos : 0 < 5 * |q| ^ (4 / 5 : ℝ) := by positivity
    rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_div_of_pos hden_pos]
    congr 1
    rw [show (-(4 : ℝ) / 5) = -(4 / 5) by ring, Real.rpow_neg (abs_nonneg q)]
    ring_nf
  · simp [hqIcc]

/-- Exact real-valued updated density `π_update(λ) = 5 * λ ^ 4 * π_obs(λ ^ 5)` for the quintic
model `Q(λ) = λ ^ 5` on `[-1, 1]`. -/
@[expose] def quinticUpdatedDensityReal (π_obs : ℝ → ℝ) (lam : ℝ) : ℝ :=
  5 * lam ^ 4 * π_obs (lam ^ 5)

lemma quinticUpdatedDensityReal_def (π_obs : ℝ → ℝ) :
    quinticUpdatedDensityReal π_obs = fun lam ↦ 5 * lam ^ 4 * π_obs (lam ^ 5) :=
  rfl

@[simp, grind =]
lemma quinticUpdatedDensityReal_apply (π_obs : ℝ → ℝ) (lam : ℝ) :
    quinticUpdatedDensityReal π_obs lam = 5 * lam ^ 4 * π_obs (lam ^ 5) :=
  rfl

@[fun_prop]
lemma measurable_quinticUpdatedDensityReal {π_obs : ℝ → ℝ} (hobs : Measurable π_obs) :
    Measurable (quinticUpdatedDensityReal π_obs) :=
  (measurable_const.mul (measurable_id.pow_const 4)).mul (hobs.comp (measurable_id.pow_const 5))

private lemma quasiMeasurePreserving_pow_five :
    QuasiMeasurePreserving (fun x : ℝ ↦ x ^ 5) volume volume := by
  refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ ?_⟩
  rw [Measure.map_apply (continuous_pow 5).measurable hN]
  have hderiv : ∀ x ∈ ((fun x : ℝ ↦ x ^ 5) ⁻¹' N),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 5) (5 * x ^ 4) ((fun x : ℝ ↦ x ^ 5) ⁻¹' N) x :=
    fun x _ ↦ (hasDerivAt_pow 5 x).hasDerivWithinAt
  have himg : (fun x : ℝ ↦ x ^ 5) '' ((fun x : ℝ ↦ x ^ 5) ⁻¹' N) = N :=
    Set.image_preimage_eq _ fun q ↦ ⟨signedFifthRoot q, signedFifthRoot_pow_five q⟩
  have hpre : MeasurableSet ((fun x : ℝ ↦ x ^ 5) ⁻¹' N) := (continuous_pow 5).measurable hN
  have hlint : ∫⁻ x in (fun x : ℝ ↦ x ^ 5) ⁻¹' N, ENNReal.ofReal (5 * x ^ 4) ∂volume = 0 := by
    rw [lintegral_deriv_eq_volume_image_of_monotoneOn hpre
      hderiv (pow_five_strictMono.monotone.monotoneOn _), himg, hN0]
  have hae : ∀ᵐ x ∂volume.restrict ((fun x : ℝ ↦ x ^ 5) ⁻¹' N),
      ENNReal.ofReal (5 * x ^ 4) = 0 :=
    (lintegral_eq_zero_iff (Measurable.ennreal_ofReal
      (measurable_const.mul (measurable_id.pow_const 4)))).1 hlint
  have hae0 : ∀ᵐ x ∂volume.restrict ((fun x : ℝ ↦ x ^ 5) ⁻¹' N), x = 0 := by
    filter_upwards [hae] with x hx
    rw [ENNReal.ofReal_eq_zero] at hx
    have h4 : x ^ 4 ≤ 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.1
      (le_antisymm h4 ((by decide : Even 4).pow_nonneg x))
  have hdiff : volume (((fun x : ℝ ↦ x ^ 5) ⁻¹' N) \ {0}) = 0 := by
    have hcompl : volume.restrict ((fun x : ℝ ↦ x ^ 5) ⁻¹' N) ({0} : Set ℝ)ᶜ = 0 :=
      ae_iff.1 hae0
    rw [Measure.restrict_apply' hpre, Set.compl_eq_univ_sdiff] at hcompl
    have hset : (Set.univ \ ({0} : Set ℝ)) ∩ ((fun x : ℝ ↦ x ^ 5) ⁻¹' N) =
        ((fun x : ℝ ↦ x ^ 5) ⁻¹' N) \ {0} := by
      ext x
      simp [and_comm]
    rwa [hset] at hcompl
  have hle : volume ((fun x : ℝ ↦ x ^ 5) ⁻¹' N) ≤
      volume (((fun x : ℝ ↦ x ^ 5) ⁻¹' N) \ {0}) + volume ({0} : Set ℝ) :=
    (measure_mono fun x hx ↦ by
      by_cases hx0 : x = 0 <;> simp [hx, hx0]).trans (measure_union_le _ _)
  rw [hdiff, measure_singleton, zero_add] at hle
  exact le_antisymm hle (by positivity)

/-- **Initial-density invariance (`\label{sec:comparison_example}`, line 634)**: for ANY
measurable initial density `π_init` that is `a.e.` strictly positive and finite on `[-1, 1]`,
with matching pushforward density `π_pred`, the data-consistent updated density agrees `a.e.` on
`[-1, 1]` with `ENNReal.ofReal (5 * λ ^ 4 * π_obs(λ ^ 5))`, independently of `π_init`. -/
theorem dciUpdatedDensity_quintic_ae_eq_ofReal
    {π_init π_pred : ℝ → ℝ≥0∞} {π_obs : ℝ → ℝ}
    (hπ_init_meas : Measurable π_init)
    (hπ_init_pos : ∀ᵐ lam ∂volume.restrict (Set.Icc (-1 : ℝ) 1), 0 < π_init lam)
    (hπ_init_lt_top : ∀ᵐ lam ∂volume.restrict (Set.Icc (-1 : ℝ) 1), π_init lam < ⊤)
    (hπ_pred_meas : Measurable π_pred)
    (hpred : dciPredictedMeasure (fun x : ℝ ↦ x ^ 5)
      (volume.withDensity (Set.indicator (Set.Icc (-1 : ℝ) 1) π_init)) =
        volume.withDensity π_pred) :
    dciUpdatedDensity (fun x : ℝ ↦ x ^ 5) (Set.indicator (Set.Icc (-1 : ℝ) 1) π_init)
      (fun q ↦ ENNReal.ofReal (π_obs q)) π_pred =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun lam ↦ ENNReal.ofReal (quinticUpdatedDensityReal π_obs lam) := by
  have hpred_eq : volume.withDensity π_pred =
      volume.withDensity (quinticPushforwardDensityOf π_init) := by
    rw [← hpred, dciPredictedMeasure_quintic_general π_init]
  have hae_q : π_pred =ᵐ[volume] quinticPushforwardDensityOf π_init :=
    (withDensity_eq_iff_of_sigmaFinite hπ_pred_meas.aemeasurable
      (measurable_quinticPushforwardDensityOf hπ_init_meas).aemeasurable).1 hpred_eq
  have hae_comp : (fun lam ↦ π_pred (lam ^ 5)) =ᵐ[volume]
      (fun lam ↦ quinticPushforwardDensityOf π_init (lam ^ 5)) :=
    quasiMeasurePreserving_pow_five.ae_eq_comp hae_q
  have hae_ne0 : ∀ᵐ lam ∂volume.restrict (Set.Icc (-1 : ℝ) 1), lam ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne0, hπ_init_pos, hπ_init_lt_top,
    ae_restrict_of_ae hae_comp] with lam hlam_Icc hlam0 hlam_pos hlam_top hlam_pred
  have h5_Icc : lam ^ 5 ∈ Set.Icc (-1 : ℝ) 1 := pow_five_mem_Icc_iff.2 hlam_Icc
  have h5_ne0 : lam ^ 5 ≠ 0 := pow_ne_zero 5 hlam0
  have h5lam4_pos : 0 < 5 * lam ^ 4 := by positivity
  simp only [dciUpdatedDensity_apply, dciDensityRatio_apply, quinticUpdatedDensityReal_apply,
    Set.indicator_of_mem hlam_Icc, hlam_pred, quinticPushforwardDensityOf,
    signedFifthRoot_pow_five_left]
  rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨h5_Icc, h5_ne0⟩ h]
  set a := π_init lam
  set b := ENNReal.ofReal (5 * lam ^ 4)
  have ha0 : a ≠ 0 := hlam_pos.ne'
  have hat : a ≠ ⊤ := hlam_top.ne
  have hb0 : b ≠ 0 := (ENNReal.ofReal_pos.2 h5lam4_pos).ne'
  have hbt : b ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [div_eq_mul_inv (ENNReal.ofReal (π_obs (lam ^ 5))),
    ENNReal.inv_div (Or.inl hbt) (Or.inr ha0),
    ← mul_assoc, mul_comm a (ENNReal.ofReal (π_obs (lam ^ 5))), mul_assoc,
    ENNReal.mul_div_cancel ha0 hat]
  by_cases hobs_le : π_obs (lam ^ 5) ≤ 0
  · have hprod_le : 5 * lam ^ 4 * π_obs (lam ^ 5) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h5lam4_pos.le hobs_le
    simp [ENNReal.ofReal_eq_zero.2 hobs_le, ENNReal.ofReal_eq_zero.2 hprod_le]
  · have hobs_nn : 0 ≤ π_obs (lam ^ 5) := (not_le.1 hobs_le).le
    rw [← ENNReal.ofReal_mul hobs_nn, mul_comm (π_obs (lam ^ 5)) (5 * lam ^ 4)]

/-- Restricted-measure formulation of `dciUpdatedDensity_quintic_ae_eq_ofReal` showing
invariance directly for `dciUpdatedDensity _ π_init`. -/
theorem dciUpdatedDensity_quintic_restrict_ae_eq_ofReal
    {π_init π_pred : ℝ → ℝ≥0∞} {π_obs : ℝ → ℝ}
    (hπ_init_meas : Measurable π_init)
    (hπ_init_pos : ∀ᵐ lam ∂volume.restrict (Set.Icc (-1 : ℝ) 1), 0 < π_init lam)
    (hπ_init_lt_top : ∀ᵐ lam ∂volume.restrict (Set.Icc (-1 : ℝ) 1), π_init lam < ⊤)
    (hπ_pred_meas : Measurable π_pred)
    (hpred : dciPredictedMeasure (fun x : ℝ ↦ x ^ 5)
      ((volume.restrict (Set.Icc (-1 : ℝ) 1)).withDensity π_init) = volume.withDensity π_pred) :
    dciUpdatedDensity (fun x : ℝ ↦ x ^ 5) π_init
      (fun q ↦ ENNReal.ofReal (π_obs q)) π_pred =ᵐ[volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun lam ↦ ENNReal.ofReal (quinticUpdatedDensityReal π_obs lam) := by
  rw [← withDensity_indicator measurableSet_Icc] at hpred
  have hae := dciUpdatedDensity_quintic_ae_eq_ofReal (π_obs := π_obs) hπ_init_meas hπ_init_pos
    hπ_init_lt_top hπ_pred_meas hpred
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with lam hlam_Icc hlam_eq
  simpa only [dciUpdatedDensity_apply, Set.indicator_of_mem hlam_Icc] using hlam_eq

/-- Specialization of `dciUpdatedDensity_quintic_ae_eq_ofReal` to the uniform initial density
on `[-1, 1]` and `quinticPushforwardDensity`. -/
theorem dciUpdatedDensity_quintic_uniform_ae_eq_ofReal (π_obs : ℝ → ℝ) :
    dciUpdatedDensity (fun x : ℝ ↦ x ^ 5) uniformUnitIntervalNegOneOne
      (fun q ↦ ENNReal.ofReal (π_obs q)) quinticPushforwardDensity =ᵐ[
        volume.restrict (Set.Icc (-1 : ℝ) 1)]
      fun lam ↦ ENNReal.ofReal (quinticUpdatedDensityReal π_obs lam) := by
  rw [uniformUnitIntervalNegOneOne_def]
  refine dciUpdatedDensity_quintic_ae_eq_ofReal measurable_const
    (ae_of_all _ fun _ ↦ by norm_num) (ae_of_all _ fun _ ↦ by finiteness)
    measurable_quinticPushforwardDensity ?_
  rw [← uniformUnitIntervalNegOneOne_def]
  exact dciPredictedMeasure_quintic_uniform

private lemma dciUpdatedDensity_quintic_uniform_eq_ofReal_of_mem_Icc (π_obs : ℝ → ℝ)
    {lam : ℝ} (hlam : lam ∈ Set.Icc (-1 : ℝ) 1) :
    dciUpdatedDensity (fun x : ℝ ↦ x ^ 5) uniformUnitIntervalNegOneOne
      (fun q ↦ ENNReal.ofReal (π_obs q)) quinticPushforwardDensity lam =
      ENNReal.ofReal (quinticUpdatedDensityReal π_obs lam) := by
  rw [dciUpdatedDensity_apply, dciDensityRatio_apply, uniformUnitIntervalNegOneOne_apply,
    Set.indicator_of_mem hlam, quinticUpdatedDensityReal_apply]
  by_cases hlam0 : lam = 0
  · subst hlam0
    have h0 : (0 : ℝ) ^ 5 = 0 := by norm_num
    have h0Icc : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
    rw [h0, quinticPushforwardDensity_apply, ite_eq_left_iff.2 (fun h ↦ absurd h0Icc h),
      ite_eq_left_iff.2 (fun h ↦ absurd rfl h), ENNReal.div_top, mul_zero]
    norm_num
  · have h5Icc : lam ^ 5 ∈ Set.Icc (-1 : ℝ) 1 := pow_five_mem_Icc_iff.2 hlam
    have h5ne0 : lam ^ 5 ≠ 0 := pow_ne_zero 5 hlam0
    rw [quinticPushforwardDensity_apply, ite_eq_left_iff.2 (fun h ↦ absurd h5Icc h),
      ite_eq_right_iff.2 (fun h ↦ absurd h h5ne0)]
    have habs_pos : 0 < |lam ^ 5| := abs_pos.2 h5ne0
    have hc_pos : 0 < (1 / 10 : ℝ) * |lam ^ 5| ^ (-(4 : ℝ) / 5) := by positivity
    have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [hhalf]
    by_cases hobs : π_obs (lam ^ 5) ≤ 0
    · have hprod : 5 * lam ^ 4 * π_obs (lam ^ 5) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hobs
      rw [ENNReal.ofReal_eq_zero.2 hobs, ENNReal.zero_div, mul_zero,
        ENNReal.ofReal_eq_zero.2 hprod]
    · have hobs_nn : 0 ≤ π_obs (lam ^ 5) := (not_le.1 hobs).le
      rw [← ENNReal.ofReal_div_of_pos hc_pos, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      have hrpow : |lam ^ 5| ^ (-(4 : ℝ) / 5) = (lam ^ 4)⁻¹ := by
        rw [abs_pow, ← Real.rpow_natCast |lam| 5, ← Real.rpow_mul (abs_nonneg lam),
          show ((5 : ℕ) : ℝ) * (-(4 : ℝ) / 5) = -((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (abs_nonneg lam), Real.rpow_natCast, (by decide : Even 4).pow_abs]
      rw [hrpow]
      have hlam4 : lam ^ 4 ≠ 0 := pow_ne_zero 4 hlam0
      field_simp
      ring

/-- Pointwise equality between the data-consistent updated density for
`uniformUnitIntervalNegOneOne` and `ENNReal.ofReal (quinticUpdatedDensityReal ...)` on all of
`ℝ` when `π_obs` is truncated to `[-1, 1]`, including at `λ = 0` where
`quinticPushforwardDensity 0 = ⊤`. -/
theorem dciUpdatedDensity_quintic_uniform_eq_ofReal (π_obs : ℝ → ℝ) (lam : ℝ) :
    dciUpdatedDensity (fun x : ℝ ↦ x ^ 5) uniformUnitIntervalNegOneOne
      (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1) π_obs q))
      quinticPushforwardDensity lam =
      ENNReal.ofReal
        (quinticUpdatedDensityReal (Set.indicator (Set.Icc (-1 : ℝ) 1) π_obs) lam) := by
  by_cases hlam : lam ∈ Set.Icc (-1 : ℝ) 1
  · exact dciUpdatedDensity_quintic_uniform_eq_ofReal_of_mem_Icc
      (Set.indicator (Set.Icc (-1 : ℝ) 1) π_obs) hlam
  · have h5 : lam ^ 5 ∉ Set.Icc (-1 : ℝ) 1 := mt pow_five_mem_Icc_iff.1 hlam
    simp [dciUpdatedDensity_apply, uniformUnitIntervalNegOneOne_apply, hlam,
      quinticUpdatedDensityReal_apply, h5]

/-- The Gaussian observed density truncated to `[-1, 1]` satisfies `IsPredictable` with respect
to `quinticPushforwardDensity` and Lebesgue measure. -/
theorem isPredictable_gaussian_quinticPushforwardDensity :
    IsPredictable
      (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
        (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q))
      quinticPushforwardDensity volume := by
  refine (isPredictable_iff _ _ _).2 ⟨100, by norm_num, ae_of_all _ fun q ↦ ?_⟩
  by_cases hqIcc : q ∈ Set.Icc (-1 : ℝ) 1
  · by_cases hq0 : q = 0
    · rw [quinticPushforwardDensity_apply, ite_eq_left_iff.2 (fun h ↦ absurd hqIcc h),
        ite_eq_left_iff.2 (fun h ↦ absurd hq0 h), ENNReal.mul_top (by norm_num)]
      exact le_top
    · have hq_abs_le : |q| ≤ 1 := abs_le.2 hqIcc
      have hq_abs_pos : 0 < |q| := abs_pos.2 hq0
      have hrpow_ge : 1 ≤ |q| ^ (-(4 : ℝ) / 5) := by
        rw [show (-(4 : ℝ) / 5) = -(4 / 5) by ring, Real.rpow_neg hq_abs_pos.le]
        have h1 : |q| ^ (4 / 5 : ℝ) ≤ 1 := Real.rpow_le_one hq_abs_pos.le hq_abs_le (by norm_num)
        exact one_le_inv₀ (Real.rpow_pos_of_pos hq_abs_pos _) |>.2 h1
      have hpred_ge : (1 / 10 : ℝ≥0∞) ≤ quinticPushforwardDensity q := by
        rw [quinticPushforwardDensity_apply, ite_eq_left_iff.2 (fun h ↦ absurd hqIcc h),
          ite_eq_right_iff.2 (fun h ↦ absurd h hq0),
          show (1 / 10 : ℝ≥0∞) = ENNReal.ofReal (1 / 10) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hgauss_le : gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0) q ≤ 10 := by
        rw [gaussianPDFReal_def]
        have hv : ((0.01 : ℝ≥0) : ℝ) = 1 / 100 := by norm_num
        have hexp_le : rexp (-(q - 0.25) ^ 2 / (2 * (1 / 100 : ℝ))) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by norm_num)
        have hsqrt_ge : (1 / 10 : ℝ) ≤ √(2 * Real.pi * (1 / 100 : ℝ)) := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]
          exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi])
        have hinv_le : (√(2 * Real.pi * (1 / 100 : ℝ)))⁻¹ ≤ 10 := by
          rw [show (10 : ℝ) = (1 / 10 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (by norm_num) hsqrt_ge
        rw [hv]
        nlinarith [Real.exp_pos (-(q - 0.25) ^ 2 / (2 * (1 / 100 : ℝ)))]
      have hobs_le : ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
          (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q) ≤ 10 := by
        rw [Set.indicator_of_mem hqIcc, show (10 : ℝ≥0∞) = ENNReal.ofReal 10 by norm_num]
        exact ENNReal.ofReal_le_ofReal hgauss_le
      have hmul10 : (100 : ℝ≥0∞) * (1 / 10 : ℝ≥0∞) = 10 := by
        have h10 : (1 / 10 : ℝ≥0∞) = (((10⁻¹ : ℝ≥0) : ℝ≥0∞)) := by
          rw [one_div, ENNReal.coe_inv (by norm_num)]; rfl
        rw [h10, show (100 : ℝ≥0∞) = (((100 : ℝ≥0) : ℝ≥0∞)) by rfl,
          show (10 : ℝ≥0∞) = (((10 : ℝ≥0) : ℝ≥0∞)) by rfl, ← ENNReal.coe_mul, ENNReal.coe_inj]
        norm_num
      calc
        ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
            (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q)
          ≤ 10 := hobs_le
        _ = (100 : ℝ≥0∞) * (1 / 10 : ℝ≥0∞) := hmul10.symm
        _ ≤ ((100 : ℝ≥0) : ℝ≥0∞) * quinticPushforwardDensity q :=
            mul_le_mul_of_nonneg_left hpred_ge zero_le
  · simp [hqIcc]

/-- Data-consistency of the updated measure for the quintic model `Q(λ) = λ ^ 5` with uniform
initial density on `[-1, 1]` and truncated Gaussian observed density `N(0.25, 0.1 ^ 2)` on
`[-1, 1]`. -/
theorem isDataConsistentPullback_quintic_truncated :
    IsDataConsistentPullback (fun x : ℝ ↦ x ^ 5)
      (volume.withDensity (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
        (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q)))
      (dciUpdatedMeasure volume (fun x : ℝ ↦ x ^ 5) uniformUnitIntervalNegOneOne
        (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
          (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q))
        quinticPushforwardDensity) := by
  have hprob : IsProbabilityMeasure (volume.withDensity uniformUnitIntervalNegOneOne) :=
    isProbabilityMeasure_uniformUnitIntervalNegOneOne
  have hobs_meas : Measurable (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
      (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q)) :=
    Measurable.ennreal_ofReal ((measurable_gaussianPDFReal _ _).indicator measurableSet_Icc)
  exact dciUpdatedMeasure_map_eq_of_isPredictable volume volume (fun x : ℝ ↦ x ^ 5)
    uniformUnitIntervalNegOneOne
    (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
      (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q))
    quinticPushforwardDensity
    (volume.withDensity (fun q ↦ ENNReal.ofReal (Set.indicator (Set.Icc (-1 : ℝ) 1)
      (gaussianPDFReal (0.25 : ℝ) (0.01 : ℝ≥0)) q)))
    (by fun_prop) measurable_uniformUnitIntervalNegOneOne hobs_meas
    measurable_quinticPushforwardDensity dciPredictedMeasure_quintic_uniform rfl
    isPredictable_gaussian_quinticPushforwardDensity

end QuinticComparisonExample

end

end Papers.arxiv_2212_04587
