module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pongpisit Thanasutives, Takashi Morita,
   Masayuki Numao, Ken-ichi Fukui, "Noise-aware Physics-informed Machine Learning for Robust PDE
   Discovery", arXiv:2206.12901v2, https://arxiv.org/abs/2206.12901, DOI:
   https://doi.org/10.1088/2632-2153/acb1f0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Papers.arxiv_2206_12901.CanonicalPDEs

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian Noise Scaling and Percentage Coefficient Error (`%CE`) Metrics

Formalizes the biased (no Bessel correction) Gaussian noise standard-deviation scaling,
spatiotemporal coordinate noise split (`s / √2`), per-coefficient `%CE`, mean and standard
deviation `%CE` metrics, and concrete Burgers table and high-noise comparison witnesses from
`arXiv:2206.12901` (`result.tex` lines 60–70, 99, 203; `tables/noise.tex`;
`tables/tolerance.tex`).
-/

public section

namespace Papers.arxiv_2206_12901

section NoiseAndPercentCE

/-- Noise standard-deviation multiplier `p * std(z) / 100` using the biased (no Bessel correction)
sample standard deviation `ProbabilityTheory.sampleStdDev z` (`result.tex` lines 60–63). -/
noncomputable def gaussianNoiseStdScale {ι : Type*} [Fintype ι] (z : ι → ℝ) (p : ℝ) : ℝ :=
  p * ProbabilityTheory.sampleStdDev z / 100

/-- Unfolding lemma for `gaussianNoiseStdScale`. -/
lemma gaussianNoiseStdScale_def {ι : Type*} [Fintype ι] (z : ι → ℝ) (p : ℝ) :
    gaussianNoiseStdScale z p = p * ProbabilityTheory.sampleStdDev z / 100 := by rfl

/-- `gaussianNoiseStdScale` is nonnegative whenever `0 ≤ p`. -/
theorem gaussianNoiseStdScale_nonneg {ι : Type*} [Fintype ι] (z : ι → ℝ) {p : ℝ}
    (hp : 0 ≤ p) : 0 ≤ gaussianNoiseStdScale z p :=
  div_nonneg (mul_nonneg hp (ProbabilityTheory.sampleStdDev_nonneg z)) (by norm_num)

/-- Zero-percent noise scaling vanishes identically. -/
@[simp, grind =]
theorem gaussianNoiseStdScale_zero_percent {ι : Type*} [Fintype ι] (z : ι → ℝ) :
    gaussianNoiseStdScale z 0 = 0 := by
  rw [gaussianNoiseStdScale_def, zero_mul, zero_div]

/-- Constant data vectors have zero noise scale. -/
@[simp]
theorem gaussianNoiseStdScale_const {ι : Type*} [Fintype ι] (c p : ℝ) :
    gaussianNoiseStdScale (fun _ : ι ↦ c) p = 0 := by
  rw [gaussianNoiseStdScale_def, ProbabilityTheory.sampleStdDev_const, mul_zero, zero_div]

/-- Positive homogeneity: scaling `z` by `c` scales `gaussianNoiseStdScale` by `|c|`. -/
theorem gaussianNoiseStdScale_const_mul {ι : Type*} [Fintype ι] (c : ℝ) (z : ι → ℝ)
    (p : ℝ) :
    gaussianNoiseStdScale (fun i ↦ c * z i) p = |c| * gaussianNoiseStdScale z p := by
  rw [gaussianNoiseStdScale_def, ProbabilityTheory.sampleStdDev_const_mul,
    gaussianNoiseStdScale_def]
  ring

/-- Spatiotemporal coordinate noise split `s / √2` (`result.tex` line 64). -/
noncomputable def spatiotemporalNoiseSplit (s : ℝ) : ℝ := s / Real.sqrt 2

/-- Unfolding lemma for `spatiotemporalNoiseSplit`. -/
lemma spatiotemporalNoiseSplit_def (s : ℝ) : spatiotemporalNoiseSplit s = s / Real.sqrt 2 := by
  rfl

/-- `spatiotemporalNoiseSplit` preserves nonnegativity. -/
theorem spatiotemporalNoiseSplit_nonneg {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ spatiotemporalNoiseSplit s :=
  div_nonneg hs (Real.sqrt_nonneg 2)

/-- Pythagorean conservation of variance under `spatiotemporalNoiseSplit`:
`(s / √2)^2 + (s / √2)^2 = s^2`. -/
theorem spatiotemporalNoiseSplit_sq_add_sq (s : ℝ) :
    spatiotemporalNoiseSplit s ^ 2 + spatiotemporalNoiseSplit s ^ 2 = s ^ 2 := by
  rw [spatiotemporalNoiseSplit_def, div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- Per-coefficient percentage error `%CE` (`result.tex` eq. `eq:percent_ce`):
`δ_j = ‖ξEst j - ξTrue j‖ / ‖ξTrue j‖ * 100`. Because Lean's real division totalizes `x / 0 = 0`,
meaningful error measurement requires `ξTrue j ≠ 0`. -/
noncomputable def percentCoeffError {ι : Type*} (ξEst ξTrue : ι → ℂ) (j : ι) : ℝ :=
  ‖ξEst j - ξTrue j‖ / ‖ξTrue j‖ * 100

/-- Unfolding lemma for `percentCoeffError`. -/
lemma percentCoeffError_def {ι : Type*} (ξEst ξTrue : ι → ℂ) (j : ι) :
    percentCoeffError ξEst ξTrue j = ‖ξEst j - ξTrue j‖ / ‖ξTrue j‖ * 100 := by rfl

/-- `percentCoeffError` is always nonnegative. -/
theorem percentCoeffError_nonneg {ι : Type*} (ξEst ξTrue : ι → ℂ) (j : ι) :
    0 ≤ percentCoeffError ξEst ξTrue j := by
  rw [percentCoeffError_def]
  positivity

/-- Exact recovery yields zero `%CE`. -/
@[simp, grind =]
theorem percentCoeffError_self {ι : Type*} (ξ : ι → ℂ) (j : ι) :
    percentCoeffError ξ ξ j = 0 := by
  rw [percentCoeffError_def, sub_self, norm_zero, zero_div, zero_mul]

/-- Totalized-division guard for `percentCoeffError`: when `ξTrue j = 0`, `percentCoeffError`
evaluates to `0` regardless of `ξEst j`. -/
theorem percentCoeffError_zero_true_guard {ι : Type*} (ξEst ξTrue : ι → ℂ) {j : ι}
    (hj : ξTrue j = 0) : percentCoeffError ξEst ξTrue j = 0 := by
  rw [percentCoeffError_def, hj, norm_zero, div_zero, zero_mul]

/-- Under `ξTrue j ≠ 0`, `percentCoeffError` vanishes if and only if `ξEst j = ξTrue j`. -/
theorem percentCoeffError_eq_zero_iff {ι : Type*} (ξEst ξTrue : ι → ℂ) {j : ι}
    (hj : ξTrue j ≠ 0) : percentCoeffError ξEst ξTrue j = 0 ↔ ξEst j = ξTrue j := by
  rw [percentCoeffError_def, mul_eq_zero, or_iff_left (by norm_num),
    div_eq_zero_iff, or_iff_left (norm_ne_zero_iff.mpr hj), norm_eq_zero, sub_eq_zero]

/-- Real-valued specialization of `percentCoeffError`. -/
theorem percentCoeffError_ofReal {ι : Type*} (a b : ι → ℝ) (j : ι) :
    percentCoeffError (fun i ↦ (a i : ℂ)) (fun i ↦ (b i : ℂ)) j =
      |a j - b j| / |b j| * 100 := by
  rw [percentCoeffError_def, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- Mean percentage coefficient error `mean(δ)` across all indexed coefficients (`result.tex`
line 66). -/
noncomputable def meanPercentCoeffError {ι : Type*} [Fintype ι] (ξEst ξTrue : ι → ℂ) : ℝ :=
  ProbabilityTheory.sampleMean (percentCoeffError ξEst ξTrue)

/-- Unfolding lemma for `meanPercentCoeffError`. -/
lemma meanPercentCoeffError_def {ι : Type*} [Fintype ι] (ξEst ξTrue : ι → ℂ) :
    meanPercentCoeffError ξEst ξTrue =
      ProbabilityTheory.sampleMean (percentCoeffError ξEst ξTrue) := by rfl

/-- `meanPercentCoeffError` is always nonnegative. -/
theorem meanPercentCoeffError_nonneg {ι : Type*} [Fintype ι] (ξEst ξTrue : ι → ℂ) :
    0 ≤ meanPercentCoeffError ξEst ξTrue := by
  rw [meanPercentCoeffError_def, ProbabilityTheory.sampleMean_apply]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ percentCoeffError_nonneg ξEst ξTrue j)
    (Nat.cast_nonneg _)

/-- Exact recovery has zero `meanPercentCoeffError`. -/
@[simp, grind =]
theorem meanPercentCoeffError_self {ι : Type*} [Fintype ι] (ξ : ι → ℂ) :
    meanPercentCoeffError ξ ξ = 0 := by
  rw [meanPercentCoeffError_def, ProbabilityTheory.sampleMean_apply]
  simp

/-- Standard deviation `std(δ)` of percentage coefficient errors across all indexed coefficients
(`result.tex` line 66). -/
noncomputable def stdPercentCoeffError {ι : Type*} [Fintype ι] (ξEst ξTrue : ι → ℂ) : ℝ :=
  ProbabilityTheory.sampleStdDev (percentCoeffError ξEst ξTrue)

/-- Unfolding lemma for `stdPercentCoeffError`. -/
lemma stdPercentCoeffError_def {ι : Type*} [Fintype ι] (ξEst ξTrue : ι → ℂ) :
    stdPercentCoeffError ξEst ξTrue =
      ProbabilityTheory.sampleStdDev (percentCoeffError ξEst ξTrue) := by rfl

/-- `stdPercentCoeffError` is always nonnegative. -/
theorem stdPercentCoeffError_nonneg {ι : Type*} [Fintype ι] (ξEst ξTrue : ι → ℂ) :
    0 ≤ stdPercentCoeffError ξEst ξTrue :=
  ProbabilityTheory.sampleStdDev_nonneg _

/-- Exact recovery has zero `stdPercentCoeffError`. -/
@[simp, grind =]
theorem stdPercentCoeffError_self {ι : Type*} [Fintype ι] (ξ : ι → ℂ) :
    stdPercentCoeffError ξ ξ = 0 := by
  rw [stdPercentCoeffError_def]
  have hzero : percentCoeffError ξ ξ = fun _ ↦ 0 := funext (percentCoeffError_self ξ)
  rw [hzero, ProbabilityTheory.sampleStdDev_const]

private lemma sampleStdDev_finTwo (a b : ℝ) :
    ProbabilityTheory.sampleStdDev (![a, b] : Fin 2 → ℝ) = |a - b| / 2 := by
  have hmean : ProbabilityTheory.sampleMean (![a, b] : Fin 2 → ℝ) = (a + b) / 2 := by
    rw [ProbabilityTheory.sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]
    norm_num
  have hvar : ProbabilityTheory.sampleVariance (![a, b] : Fin 2 → ℝ) = ((a - b) / 2) ^ 2 := by
    rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def, hmean,
      Fin.sum_univ_two, Fintype.card_fin]
    norm_num
    ring
  rw [ProbabilityTheory.sampleStdDev_def, hvar, Real.sqrt_sq_eq_abs, abs_div]
  norm_num

private lemma burgers_nu_bounds : (0.00318309 : ℝ) < burgersNu ∧ burgersNu < 0.00318310 := by
  rw [burgersNu_def]
  constructor
  · rw [lt_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_d6]
  · rw [div_lt_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_d6]

private lemma burgers_coeff_errors (a b : ℝ) :
    let ξTrue : Fin 2 → ℂ := ![(burgersNu : ℂ), (-1 : ℂ)]
    let ξEst : Fin 2 → ℂ := ![(a : ℂ), (b : ℂ)]
    percentCoeffError ξEst ξTrue 0 = |a - burgersNu| / burgersNu * 100 ∧
      percentCoeffError ξEst ξTrue 1 = |b + 1| * 100 ∧
      meanPercentCoeffError ξEst ξTrue =
        (|a - burgersNu| / burgersNu * 100 + |b + 1| * 100) / 2 ∧
      stdPercentCoeffError ξEst ξTrue =
        |(|a - burgersNu| / burgersNu * 100 - |b + 1| * 100)| / 2 := by
  intro ξTrue ξEst
  have hreal_est : ξEst = fun i ↦ (![a, b] i : ℂ) := by
    ext i
    fin_cases i <;> rfl
  have hreal_true : ξTrue = fun i ↦ (![burgersNu, -1] i : ℂ) := by
    ext i
    fin_cases i <;> simp [ξTrue]
  have hd0 : percentCoeffError ξEst ξTrue 0 = |a - burgersNu| / burgersNu * 100 := by
    rw [hreal_est, hreal_true, percentCoeffError_ofReal]
    simp [abs_of_pos burgersNu_pos]
  have hd1 : percentCoeffError ξEst ξTrue 1 = |b + 1| * 100 := by
    rw [hreal_est, hreal_true, percentCoeffError_ofReal]
    simp [sub_neg_eq_add]
  have hmean : meanPercentCoeffError ξEst ξTrue =
      (|a - burgersNu| / burgersNu * 100 + |b + 1| * 100) / 2 := by
    rw [meanPercentCoeffError_def, ProbabilityTheory.sampleMean_apply, Fin.sum_univ_two,
      Fintype.card_fin, hd0, hd1]
    norm_num
  have hstd : stdPercentCoeffError ξEst ξTrue =
      |(|a - burgersNu| / burgersNu * 100 - |b + 1| * 100)| / 2 := by
    have hvec : percentCoeffError ξEst ξTrue =
        ![|a - burgersNu| / burgersNu * 100, |b + 1| * 100] := by
      ext i
      fin_cases i <;> [exact hd0; exact hd1]
    rw [stdPercentCoeffError_def, hvec, sampleStdDev_finTwo]
  exact ⟨hd0, hd1, hmean, hstd⟩

/-- Concrete Burgers initial-guess witness (`result.tex` line 99 & `tables/tolerance.tex` line 10):
for the compiled initial discovered Burgers coefficients `(0.003063, -0.986174)` against the exact
ground truth `(burgersNu, -1)`, both `meanPercentCoeffError` and `stdPercentCoeffError` are
strictly positive and tightly bounded (`2.57 < mean < 2.59`, `1.19 < std < 1.21`). -/
theorem burgersIPI_percentCoeffError_bounds :
    let ξTrue : Fin 2 → ℂ := ![(burgersNu : ℂ), (-1 : ℂ)]
    let ξIPI : Fin 2 → ℂ := ![(0.003063 : ℂ), (-0.986174 : ℂ)]
    2.57 < meanPercentCoeffError ξIPI ξTrue ∧ meanPercentCoeffError ξIPI ξTrue < 2.59 ∧
      1.19 < stdPercentCoeffError ξIPI ξTrue ∧ stdPercentCoeffError ξIPI ξTrue < 1.21 := by
  have ⟨_, _, hmean, hstd⟩ := burgers_coeff_errors 0.003063 (-0.986174)
  obtain ⟨hnu_lo, hnu_hi⟩ := burgers_nu_bounds
  have hnu_pos : 0 < burgersNu := burgersNu_pos
  have hd0 : |(0.003063 : ℝ) - burgersNu| / burgersNu * 100 =
      (burgersNu - 0.003063) / burgersNu * 100 := by
    rw [abs_of_neg (by linarith), neg_sub]
  have hd0_lo : 3.77 < (burgersNu - 0.003063) / burgersNu * 100 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hnu_pos]
    nlinarith
  have hd0_hi : (burgersNu - 0.003063) / burgersNu * 100 < 3.78 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hnu_pos]
    nlinarith
  have hd1 : |(-0.986174 : ℝ) + 1| * 100 = 1.3826 := by norm_num
  have hmean' : meanPercentCoeffError ![(0.003063 : ℂ), (-0.986174 : ℂ)]
      ![(burgersNu : ℂ), (-1 : ℂ)] = ((burgersNu - 0.003063) / burgersNu * 100 + 1.3826) / 2 := by
    convert hmean using 2 <;> [norm_num; rw [hd0, hd1]]
  have hstd' : stdPercentCoeffError ![(0.003063 : ℂ), (-0.986174 : ℂ)]
      ![(burgersNu : ℂ), (-1 : ℂ)] = ((burgersNu - 0.003063) / burgersNu * 100 - 1.3826) / 2 := by
    convert hstd using 2
    · norm_num
    · rw [hd0, hd1, abs_of_pos (by linarith)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Concrete Burgers comparison witness (`result.tex` line 99): the selected `λ₁ > 0` initial
discovered PDE `(0.003063, -0.986174)` strictly lowers `meanPercentCoeffError` relative to the
`λ₁ = 0` supplement PDE `(0.003063, -0.985882)`. -/
theorem burgersIPI_selected_meanPercentCoeffError_lt_lambda1_zero :
    let ξTrue : Fin 2 → ℂ := ![(burgersNu : ℂ), (-1 : ℂ)]
    let ξSelected : Fin 2 → ℂ := ![(0.003063 : ℂ), (-0.986174 : ℂ)]
    let ξZero : Fin 2 → ℂ := ![(0.003063 : ℂ), (-0.985882 : ℂ)]
    meanPercentCoeffError ξSelected ξTrue < meanPercentCoeffError ξZero ξTrue := by
  intro ξTrue ξSelected ξZero
  have ⟨_, _, hsel, _⟩ := burgers_coeff_errors 0.003063 (-0.986174)
  have ⟨_, _, hzero, _⟩ := burgers_coeff_errors 0.003063 (-0.985882)
  have hsel' : meanPercentCoeffError ξSelected ξTrue =
      (|(0.003063 : ℝ) - burgersNu| / burgersNu * 100 + 1.3826) / 2 := by
    convert hsel using 2
    · norm_num [ξSelected]
    · norm_num
  have hzero' : meanPercentCoeffError ξZero ξTrue =
      (|(0.003063 : ℝ) - burgersNu| / burgersNu * 100 + 1.4118) / 2 := by
    convert hzero using 2
    · norm_num [ξZero]
    · norm_num
  linarith

/-- Concrete 5%-noise Burgers denoising comparison witness (`result.tex` line 203): enabling the
dPINNs denoising mechanism (`(0.008550, -0.972390)`) strictly lowers `meanPercentCoeffError`
relative to ablating denoising (`(0.012378, -0.948156)`). -/
theorem burgersHighNoiseDenoised_meanPercentCoeffError_lt_ablated :
    let ξTrue : Fin 2 → ℂ := ![(burgersNu : ℂ), (-1 : ℂ)]
    let ξDenoised : Fin 2 → ℂ := ![(0.008550 : ℂ), (-0.972390 : ℂ)]
    let ξAblated : Fin 2 → ℂ := ![(0.012378 : ℂ), (-0.948156 : ℂ)]
    meanPercentCoeffError ξDenoised ξTrue < meanPercentCoeffError ξAblated ξTrue := by
  intro ξTrue ξDenoised ξAblated
  have hnu_pos : 0 < burgersNu := burgersNu_pos
  have ⟨hnu_lo, hnu_hi⟩ := burgers_nu_bounds
  have ⟨_, _, hden_mean, _⟩ := burgers_coeff_errors 0.008550 (-0.972390)
  have ⟨_, _, habl_mean, _⟩ := burgers_coeff_errors 0.012378 (-0.948156)
  have hd_den0 : |(0.008550 : ℝ) - burgersNu| / burgersNu * 100 < 245 := by
    rw [abs_of_pos (by linarith), div_mul_eq_mul_div, div_lt_iff₀ hnu_pos]
    nlinarith
  have hd_abl0 : 270 < |(0.012378 : ℝ) - burgersNu| / burgersNu * 100 := by
    rw [abs_of_pos (by linarith), div_mul_eq_mul_div, lt_div_iff₀ hnu_pos]
    nlinarith
  have hd_den1 : |(-0.972390 : ℝ) + 1| * 100 = 2.761 := by norm_num
  have hd_abl1 : |(-0.948156 : ℝ) + 1| * 100 = 5.1844 := by norm_num
  have hden' : meanPercentCoeffError ξDenoised ξTrue =
      (|(0.008550 : ℝ) - burgersNu| / burgersNu * 100 + 2.761) / 2 := by
    convert hden_mean using 2
    · norm_num [ξDenoised]
    · rw [hd_den1]
  have habl' : meanPercentCoeffError ξAblated ξTrue =
      (|(0.012378 : ℝ) - burgersNu| / burgersNu * 100 + 5.1844) / 2 := by
    convert habl_mean using 2
    · norm_num [ξAblated]
    · rw [hd_abl1]
  linarith

end NoiseAndPercentCE

end Papers.arxiv_2206_12901
