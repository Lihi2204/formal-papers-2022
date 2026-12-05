module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Livia A. Stone, Doron Zeilberger, "The
   Average AMS fellow who died before Aug. 2022 lived 83.36 years, published 98.53 papers, and
   was cited 2473.23 times", arXiv:2209.15083 (v1), https://arxiv.org/abs/2209.15083. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2209_15083.Moments

/-!
# Main Statistical Theorem for Deceased AMS Fellows

Proves the Main Theorem of Livia A. Stone and Doron Zeilberger (`arXiv:2209.15083v1`,
lines 145--162), establishing the exact identities connecting the scaled generating-function
moments $\alpha_{r,s,t}$ to standard deviation, skewness, kurtosis, and Pearson correlation,
and certifying tight rational interval bounds matching all fifteen decimal figures reported in
the theorem:

- Age at death: mean $83.3655$, standard deviation $9.343$, skewness $-1.079$, kurtosis $4.3277$.
- Publications: mean $98.531$, standard deviation $73.942$, skewness $1.757$, kurtosis $7.1779$.
- Citations: mean $2473.234$, standard deviation $3455.194$, skewness $3.97$, kurtosis $23.993$.
- Correlations: age--publications $0.003$, age--citations $0.011$, publications--citations
  $0.57973$.

## Main declarations

- `Papers.«arxiv-2209.15083».sdAge`, `Papers.«arxiv-2209.15083».sdPub`,
  `Papers.«arxiv-2209.15083».sdCit`: standard deviations $\sqrt{M_{2,0,0}}$,
  $\sqrt{M_{0,2,0}}$, and $\sqrt{M_{0,0,2}}$.
- `Papers.«arxiv-2209.15083».age_statistics_bounds`,
  `Papers.«arxiv-2209.15083».publications_statistics_bounds`,
  `Papers.«arxiv-2209.15083».citations_statistics_bounds`,
  `Papers.«arxiv-2209.15083».correlation_statistics_bounds`: certified decimal bounds for each
  bullet point of the Theorem.
- `Papers.«arxiv-2209.15083».amsFellows_statistics_theorem`: complete formalization of the
  Theorem (`arXiv:2209.15083v1`, lines 145--162).

## Source correspondence

From `main.tex` (`arXiv:2209.15083v1`):

- Theorem, Bullet 1 (lines 147--148): `sdAge`, `age_statistics_bounds`.
- Theorem, Bullet 2 (lines 150--152): `sdPub`, `publications_statistics_bounds`.
- Theorem, Bullet 3 (lines 155--158): `sdCit`, `citations_statistics_bounds`.
- Theorem, Bullet 4 (lines 160--162): `correlation_statistics_bounds`.
- Theorem, complete statement (lines 145--162): `amsFellows_statistics_theorem`.
-/

public section

namespace Papers.arxiv_2209_15083

open ProbabilityTheory

/-- Standard deviation of age at death $\sigma_{age} = \sqrt{M_{2,0,0}}$. -/
noncomputable def sdAge : ℝ := √(momentAboutMean 2 0 0)

/-- Standard deviation of publications $\sigma_{pub} = \sqrt{M_{0,2,0}}$. -/
noncomputable def sdPub : ℝ := √(momentAboutMean 0 2 0)

/-- Standard deviation of citations $\sigma_{cit} = \sqrt{M_{0,0,2}}$. -/
noncomputable def sdCit : ℝ := √(momentAboutMean 0 0 2)

/-- $\sigma_{age}$ equals `ProbabilityTheory.sampleStdDev fellowAgeReal`. -/
theorem sdAge_eq_sampleStdDev : sdAge = sampleStdDev fellowAgeReal := by
  rw [sdAge, momentAboutMean_eq_trivariateMixedCentralMoment,
    sqrt_trivariateMixedCentralMoment_two_zero_zero_eq_sampleStdDev]

/-- $\sigma_{pub}$ equals `ProbabilityTheory.sampleStdDev fellowPublicationsReal`. -/
theorem sdPub_eq_sampleStdDev : sdPub = sampleStdDev fellowPublicationsReal := by
  rw [sdPub, momentAboutMean_eq_trivariateMixedCentralMoment,
    trivariateMixedCentralMoment_mid_eq_sampleCentralMoment, ← sampleVariance_def,
    sampleStdDev_def]

/-- $\sigma_{cit}$ equals `ProbabilityTheory.sampleStdDev fellowCitationsReal`. -/
theorem sdCit_eq_sampleStdDev : sdCit = sampleStdDev fellowCitationsReal := by
  rw [sdCit, momentAboutMean_eq_trivariateMixedCentralMoment,
    trivariateMixedCentralMoment_right_eq_sampleCentralMoment, ← sampleVariance_def,
    sampleStdDev_def]

private lemma rpow_three_halves_eq_cube_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = (√x) ^ 3 := by
  rw [show ((3 : ℝ) / 2) = (1 / 2 : ℝ) * (3 : ℕ) by norm_num, Real.rpow_mul hx,
    ← Real.sqrt_eq_rpow, Real.rpow_natCast]

private lemma rpow_four_halves_eq_sq (x : ℝ) : x ^ ((4 : ℝ) / 2) = x ^ 2 := by
  rw [show ((4 : ℝ) / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]

private lemma rpow_inv_two_eq_sqrt (x : ℝ) : x ^ (2 : ℝ)⁻¹ = √x := by
  rw [← one_div, Real.sqrt_eq_rpow]

private lemma scaledMoment_300_eq :
    scaledMoment 3 0 0 = momentAboutMean 3 0 0 / sdAge ^ 3 := by
  have h200 : 0 ≤ momentAboutMean 2 0 0 := by rw [momentAboutMean_200_eq]; norm_num
  simp [scaledMoment_apply, sdAge, rpow_three_halves_eq_cube_sqrt h200]

private lemma scaledMoment_400_eq :
    scaledMoment 4 0 0 = momentAboutMean 4 0 0 / momentAboutMean 2 0 0 ^ 2 := by
  simp [scaledMoment_apply, rpow_four_halves_eq_sq]

private lemma scaledMoment_030_eq :
    scaledMoment 0 3 0 = momentAboutMean 0 3 0 / sdPub ^ 3 := by
  have h020 : 0 ≤ momentAboutMean 0 2 0 := by rw [momentAboutMean_020_eq]; norm_num
  simp [scaledMoment_apply, sdPub, rpow_three_halves_eq_cube_sqrt h020]

private lemma scaledMoment_040_eq :
    scaledMoment 0 4 0 = momentAboutMean 0 4 0 / momentAboutMean 0 2 0 ^ 2 := by
  simp [scaledMoment_apply, rpow_four_halves_eq_sq]

private lemma scaledMoment_003_eq :
    scaledMoment 0 0 3 = momentAboutMean 0 0 3 / sdCit ^ 3 := by
  have h002 : 0 ≤ momentAboutMean 0 0 2 := by rw [momentAboutMean_002_eq]; norm_num
  simp [scaledMoment_apply, sdCit, rpow_three_halves_eq_cube_sqrt h002]

private lemma scaledMoment_004_eq :
    scaledMoment 0 0 4 = momentAboutMean 0 0 4 / momentAboutMean 0 0 2 ^ 2 := by
  simp [scaledMoment_apply, rpow_four_halves_eq_sq]

private lemma scaledMoment_110_eq :
    scaledMoment 1 1 0 = momentAboutMean 1 1 0 / (sdAge * sdPub) := by
  simp [scaledMoment_apply, sdAge, sdPub, rpow_inv_two_eq_sqrt]

private lemma scaledMoment_101_eq :
    scaledMoment 1 0 1 = momentAboutMean 1 0 1 / (sdAge * sdCit) := by
  simp [scaledMoment_apply, sdAge, sdCit, rpow_inv_two_eq_sqrt]

private lemma scaledMoment_011_eq :
    scaledMoment 0 1 1 = momentAboutMean 0 1 1 / (sdPub * sdCit) := by
  simp [scaledMoment_apply, sdPub, sdCit, rpow_inv_two_eq_sqrt]

/-- $\alpha_{3,0,0}$ equals `ProbabilityTheory.sampleSkewness fellowAgeReal`. -/
theorem scaledMoment_300_eq_sampleSkewness : scaledMoment 3 0 0 = sampleSkewness fellowAgeReal := by
  rw [scaledMoment_300_eq, sdAge, momentAboutMean_eq_trivariateMixedCentralMoment,
    momentAboutMean_eq_trivariateMixedCentralMoment,
    trivariateMixedCentralMoment_three_zero_zero_div_eq_sampleSkewness]

/-- $\alpha_{4,0,0}$ equals `ProbabilityTheory.sampleExcessKurtosis fellowAgeReal + 3`. -/
theorem scaledMoment_400_eq_sampleExcessKurtosis_add_three :
    scaledMoment 4 0 0 = sampleExcessKurtosis fellowAgeReal + 3 := by
  rw [scaledMoment_400_eq, momentAboutMean_eq_trivariateMixedCentralMoment,
    momentAboutMean_eq_trivariateMixedCentralMoment,
    trivariateMixedCentralMoment_four_zero_zero_div_eq_sampleExcessKurtosis_add_three]

/-- $\alpha_{1,1,0}$ equals `ProbabilityTheory.empiricalCorrelation` between age and
publications. -/
theorem scaledMoment_110_eq_empiricalCorrelation :
    scaledMoment 1 1 0 = empiricalCorrelation fellowAgeReal fellowPublicationsReal := by
  rw [scaledMoment_110_eq, sdAge, sdPub, momentAboutMean_eq_trivariateMixedCentralMoment,
    momentAboutMean_eq_trivariateMixedCentralMoment,
    momentAboutMean_eq_trivariateMixedCentralMoment,
    trivariateMixedCentralMoment_one_one_zero_div_eq_empiricalCorrelation]

private lemma sqrt_bounds {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hlo : a ^ 2 < x)
    (hhi : x < b ^ 2) :
    a < √x ∧ √x < b := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq ha]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) hlo
  · rw [← Real.sqrt_sq hb]
    exact Real.sqrt_lt_sqrt ((sq_nonneg a).trans hlo.le) hhi

private lemma pos_ratio_cube_sqrt_bounds {num den a b : ℝ} (hnum : 0 < num) (hden : 0 < den)
    (hb : 0 ≤ b) (hlo : a ^ 2 * den ^ 3 < num ^ 2)
    (hhi : num ^ 2 < b ^ 2 * den ^ 3) :
    a < num / (√den) ^ 3 ∧ num / (√den) ^ 3 < b := by
  have hsd : 0 < (√den) ^ 3 := pow_pos (Real.sqrt_pos.mpr hden) 3
  have hsq : ((√den) ^ 3) ^ 2 = den ^ 3 := by
    calc
      ((√den) ^ 3) ^ 2 = (√den ^ 2) ^ 3 := by ring
      _ = den ^ 3 := by rw [Real.sq_sqrt hden.le]
  refine ⟨(lt_div_iff₀ hsd).mpr ?_, (div_lt_iff₀ hsd).mpr ?_⟩
  · nlinarith
  · nlinarith [mul_nonneg hb hsd.le]

private lemma neg_ratio_cube_sqrt_bounds {num den a b : ℝ} (hnum : num < 0) (hden : 0 < den)
    (ha : a ≤ 0) (hlo : (-b) ^ 2 * den ^ 3 < (-num) ^ 2)
    (hhi : (-num) ^ 2 < (-a) ^ 2 * den ^ 3) :
    a < num / (√den) ^ 3 ∧ num / (√den) ^ 3 < b := by
  have hpos := pos_ratio_cube_sqrt_bounds (neg_pos.mpr hnum) hden (neg_nonneg.mpr ha) hlo hhi
  constructor <;> linarith [show -num / (√den) ^ 3 = -(num / (√den) ^ 3) by ring]

private lemma pos_ratio_prod_sqrt_bounds {num d₁ d₂ a b : ℝ} (hnum : 0 < num) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) (hb : 0 ≤ b) (hlo : a ^ 2 * (d₁ * d₂) < num ^ 2)
    (hhi : num ^ 2 < b ^ 2 * (d₁ * d₂)) :
    a < num / (√d₁ * √d₂) ∧ num / (√d₁ * √d₂) < b := by
  have hsd : 0 < √d₁ * √d₂ := mul_pos (Real.sqrt_pos.mpr hd₁) (Real.sqrt_pos.mpr hd₂)
  have hsq : (√d₁ * √d₂) ^ 2 = d₁ * d₂ := by
    rw [mul_pow, Real.sq_sqrt hd₁.le, Real.sq_sqrt hd₂.le]
  refine ⟨(lt_div_iff₀ hsd).mpr ?_, (div_lt_iff₀ hsd).mpr ?_⟩
  · nlinarith
  · nlinarith [mul_nonneg hb hsd.le]

/-- **Theorem, Bullet 1 (`arXiv:2209.15083v1`, lines 147--148)**: age at death has mean
$83.3655$, standard deviation $9.343$, skewness $-1.079$, and kurtosis $4.3277$. -/
theorem age_statistics_bounds :
    ((833655 / 10000 : ℝ) < muAge ∧ muAge < 833656 / 10000) ∧
      ((9343 / 1000 : ℝ) < sdAge ∧ sdAge < 9344 / 1000) ∧
      ((-1080 / 1000 : ℝ) < scaledMoment 3 0 0 ∧ scaledMoment 3 0 0 < -1079 / 1000) ∧
      ((43277 / 10000 : ℝ) < scaledMoment 4 0 0 ∧ scaledMoment 4 0 0 < 43278 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [muAge_eq]; constructor <;> norm_num
  · rw [sdAge, momentAboutMean_200_eq]
    exact sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [scaledMoment_300_eq, sdAge, momentAboutMean_300_eq, momentAboutMean_200_eq]
    exact neg_ratio_cube_sqrt_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [scaledMoment_400_eq, momentAboutMean_400_eq, momentAboutMean_200_eq]
    constructor <;> norm_num

/-- **Theorem, Bullet 2 (`arXiv:2209.15083v1`, lines 150--152)**: number of publications has mean
$98.531$, standard deviation $73.942$, skewness $1.757$, and kurtosis $7.1779$. -/
theorem publications_statistics_bounds :
    ((98531 / 1000 : ℝ) < muPub ∧ muPub < 98532 / 1000) ∧
      ((73942 / 1000 : ℝ) < sdPub ∧ sdPub < 73943 / 1000) ∧
      ((1757 / 1000 : ℝ) < scaledMoment 0 3 0 ∧ scaledMoment 0 3 0 < 1758 / 1000) ∧
      ((71779 / 10000 : ℝ) < scaledMoment 0 4 0 ∧ scaledMoment 0 4 0 < 71780 / 10000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [muPub_eq]; constructor <;> norm_num
  · rw [sdPub, momentAboutMean_020_eq]
    exact sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [scaledMoment_030_eq, sdPub, momentAboutMean_030_eq, momentAboutMean_020_eq]
    exact pos_ratio_cube_sqrt_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [scaledMoment_040_eq, momentAboutMean_040_eq, momentAboutMean_020_eq]
    constructor <;> norm_num

/-- **Theorem, Bullet 3 (`arXiv:2209.15083v1`, lines 155--158)**: number of citations has mean
$2473.234$, standard deviation $3455.194$, skewness $3.97$, and kurtosis $23.993$. -/
theorem citations_statistics_bounds :
    ((2473234 / 1000 : ℝ) < muCit ∧ muCit < 2473235 / 1000) ∧
      ((3455194 / 1000 : ℝ) < sdCit ∧ sdCit < 3455195 / 1000) ∧
      ((397 / 100 : ℝ) < scaledMoment 0 0 3 ∧ scaledMoment 0 0 3 < 398 / 100) ∧
      ((23993 / 1000 : ℝ) < scaledMoment 0 0 4 ∧ scaledMoment 0 0 4 < 23994 / 1000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [muCit_eq]; constructor <;> norm_num
  · rw [sdCit, momentAboutMean_002_eq]
    exact sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · rw [scaledMoment_003_eq, sdCit, momentAboutMean_003_eq, momentAboutMean_002_eq]
    exact pos_ratio_cube_sqrt_bounds (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [scaledMoment_004_eq, momentAboutMean_004_eq, momentAboutMean_002_eq]
    constructor <;> norm_num

/-- **Theorem, Bullet 4 (`arXiv:2209.15083v1`, lines 160--162)**: pairwise Pearson correlations
are $0.003$ (age vs. publications), $0.011$ (age vs. citations), and $0.57973$ (publications vs.
citations). -/
theorem correlation_statistics_bounds :
    ((3 / 1000 : ℝ) < scaledMoment 1 1 0 ∧ scaledMoment 1 1 0 < 4 / 1000) ∧
      ((11 / 1000 : ℝ) < scaledMoment 1 0 1 ∧ scaledMoment 1 0 1 < 12 / 1000) ∧
      ((57973 / 100000 : ℝ) < scaledMoment 0 1 1 ∧ scaledMoment 0 1 1 < 57974 / 100000) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [scaledMoment_110_eq, sdAge, sdPub, momentAboutMean_110_eq, momentAboutMean_200_eq,
      momentAboutMean_020_eq]
    exact pos_ratio_prod_sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [scaledMoment_101_eq, sdAge, sdCit, momentAboutMean_101_eq, momentAboutMean_200_eq,
      momentAboutMean_002_eq]
    exact pos_ratio_prod_sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · rw [scaledMoment_011_eq, sdPub, sdCit, momentAboutMean_011_eq, momentAboutMean_020_eq,
      momentAboutMean_002_eq]
    exact pos_ratio_prod_sqrt_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

/-- **Complete Theorem (`arXiv:2209.15083v1`, lines 145--162)**: combines all four statistical
summaries for the $145$ AMS Fellows who died before August 2022. -/
theorem amsFellows_statistics_theorem :
    (((833655 / 10000 : ℝ) < muAge ∧ muAge < 833656 / 10000) ∧
      ((9343 / 1000 : ℝ) < sdAge ∧ sdAge < 9344 / 1000) ∧
      ((-1080 / 1000 : ℝ) < scaledMoment 3 0 0 ∧ scaledMoment 3 0 0 < -1079 / 1000) ∧
      ((43277 / 10000 : ℝ) < scaledMoment 4 0 0 ∧ scaledMoment 4 0 0 < 43278 / 10000)) ∧
    (((98531 / 1000 : ℝ) < muPub ∧ muPub < 98532 / 1000) ∧
      ((73942 / 1000 : ℝ) < sdPub ∧ sdPub < 73943 / 1000) ∧
      ((1757 / 1000 : ℝ) < scaledMoment 0 3 0 ∧ scaledMoment 0 3 0 < 1758 / 1000) ∧
      ((71779 / 10000 : ℝ) < scaledMoment 0 4 0 ∧ scaledMoment 0 4 0 < 71780 / 10000)) ∧
    (((2473234 / 1000 : ℝ) < muCit ∧ muCit < 2473235 / 1000) ∧
      ((3455194 / 1000 : ℝ) < sdCit ∧ sdCit < 3455195 / 1000) ∧
      ((397 / 100 : ℝ) < scaledMoment 0 0 3 ∧ scaledMoment 0 0 3 < 398 / 100) ∧
      ((23993 / 1000 : ℝ) < scaledMoment 0 0 4 ∧ scaledMoment 0 0 4 < 23994 / 1000)) ∧
    (((3 / 1000 : ℝ) < scaledMoment 1 1 0 ∧ scaledMoment 1 1 0 < 4 / 1000) ∧
      ((11 / 1000 : ℝ) < scaledMoment 1 0 1 ∧ scaledMoment 1 0 1 < 12 / 1000) ∧
      ((57973 / 100000 : ℝ) < scaledMoment 0 1 1 ∧ scaledMoment 0 1 1 < 57974 / 100000)) :=
  ⟨age_statistics_bounds, publications_statistics_bounds, citations_statistics_bounds,
    correlation_statistics_bounds⟩

end Papers.arxiv_2209_15083
