module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harrison H. Li, Art B. Owen, "A general
   characterization of optimal tie-breaker designs", arXiv:2202.12511 (v1),
   https://arxiv.org/abs/2202.12511. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_12511.TradeOff
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Moments
public import TauCeti.Probability.Distributions.Affine

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 5 Examples and Joint Non-Vacuity Witnesses

Formalization of Section 5 of Li & Owen (`rev2.tex:1824-2002`), together with joint non-vacuity
witnesses on `gaussianReal 0 1` and a centered asymmetric finite empirical measure, all under
standard Lean axioms.

## Source correspondence (`rev2.tex`)

- §5.1 Uniform(`-1`, `1`) (`1824-1958`):
  `unifCentered_isCenteredFiniteVar`, `unifCentered_isSymmetricPositiveDensity`,
  `cdf_uniform_neg_one_one`, `quantile_uniform_neg_one_one`, `unif_exzMax`.
- Table 1 (`\label{table:param_list}`, `1827-1852`):
  `table1_pMaxAll`, `table1_pMinAll`, `table1_pMaxMon`, `table1_pMinMon` (using repaired
  `1 + zBar` for `rev2.tex:1848` typo `1 + z`), `table1_threeLevel_delta_repaired`,
  `table1_delta_counterexample` (refuting literal `2 * √(1 - zBar^2 - 2 * xzBar)` at
  `rev2.tex:1835`).
- Table 2 & §5.1 numeric values (`1897-1958`):
  `unif_table2_exzMax`, `unif_table2_rdd`, `unif_table2_threeLevel`, `unif_table2_monotone`,
  `unif_table2_unconstrained`, `unif_half_rct`, `unif_half_monotone_beats_rct`,
  `unif_half_unconstrained_zero`.
- §5.2 Centered Weibull (`\label{eq:weibull}`, `1990-2002`):
  `centeredWeibull`, `centeredWeibull_def`, `cdf_centeredWeibull`,
  `centeredWeibull_isCenteredFiniteVar`, `centeredWeibull_noAtoms`,
  `hasDerivAt_cdf_centeredWeibull`, `centeredWeibull_inadmissible_zBar_neg`,
  `centeredWeibull_rct_admissible_zBar_pos`.
- Joint non-vacuity witnesses:
  `gaussian_nonvacuity_witness`, `discrete_empirical_witness`.
-/

public section

namespace Papers.arxiv_2202_12511

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

/-! ### 1. Section 5.1: Uniform(-1, 1) Running Variable -/

section UniformExample

private lemma unifCentered_noAtoms : NullSingletonClass (uniformMeasure (-1) 1) :=
  ⟨fun _ ↦ by
    rw [uniformMeasure_apply, measure_mono_null Set.inter_subset_left Real.volume_singleton,
      mul_zero]⟩

/-- The centered uniform distribution `uniformMeasure (-1) 1` satisfies Assumption 1
(`IsCenteredFiniteVar`) with mean `0`, second moment `1 / 3`, and variance `1 / 3`. -/
theorem unifCentered_isCenteredFiniteVar :
    IsCenteredFiniteVar (uniformMeasure (-1) 1) ∧
      (∫ x : ℝ, x ∂uniformMeasure (-1) 1 = 0) ∧
      (∫ x : ℝ, x ^ 2 ∂uniformMeasure (-1) 1 = 1 / 3) ∧
      variance id (uniformMeasure (-1) 1) = 1 / 3 := by
  have hprob : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
    isProbabilityMeasure_uniformMeasure (by norm_num)
  have hmemLp : MemLp id 2 (uniformMeasure (-1) 1) :=
    MemLp.of_bound measurable_id.aestronglyMeasurable 1
      (ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ by
        simpa [Real.norm_eq_abs, abs_le] using ⟨hx.1.le, hx.2⟩)
  have hid0 : ∫ x : ℝ, x ∂uniformMeasure (-1) 1 = 0 := by
    rw [integral_id_uniformMeasure (by norm_num)]; norm_num
  have hvar : variance id (uniformMeasure (-1) 1) = 1 / 3 := by
    rw [variance_id_uniformMeasure (by norm_num)]; norm_num
  have hcfv : IsCenteredFiniteVar (uniformMeasure (-1) 1) :=
    isCenteredFiniteVar_iff.mpr ⟨hprob, hmemLp, hid0, by rw [hvar]; norm_num⟩
  have hsq : ∫ x : ℝ, x ^ 2 ∂uniformMeasure (-1) 1 = 1 / 3 := by
    rw [hcfv.integral_sq_eq_variance, hvar]
  exact ⟨hcfv, hid0, hsq, hvar⟩

/-- Closed-form CDF of `uniformMeasure (-1) 1`. -/
theorem cdf_uniform_neg_one_one (x : ℝ) :
    cdf (uniformMeasure (-1) 1) x =
      if x ≤ -1 then 0 else if 1 ≤ x then 1 else (x + 1) / 2 := by
  rw [cdf_uniformMeasure (by norm_num)]
  split_ifs <;> try rfl
  ring

/-- `uniformMeasure (-1) 1` satisfies `IsSymmetricPositiveDensity` with density `1 / 2` on
`Ioo (-1) 1`. -/
theorem unifCentered_isSymmetricPositiveDensity :
    IsSymmetricPositiveDensity (uniformMeasure (-1) 1) (fun _ ↦ (1 / 2 : ℝ)) (Ioo (-1) 1) := by
  refine isSymmetricPositiveDensity_iff.mpr
    ⟨unifCentered_isCenteredFiniteVar.1, isOpen_Ioo, convex_Ioo (-1) 1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨by norm_num, ?_⟩
    have hd : HasDerivAt (fun y : ℝ ↦ (y + 1) / 2) (1 / 2) x := by
      simpa using ((hasDerivAt_id x).add_const (1 : ℝ)).div_const 2
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [cdf_uniform_neg_one_one, ite_eq_right (not_le.mpr hy.1), ite_eq_right (not_le.mpr hy.2)]
  · exact integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  · rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num),
      smul_eq_mul]
    norm_num
  · intro x hx
    have hnx : -x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [cdf_uniform_neg_one_one, cdf_uniform_neg_one_one,
      ite_eq_right (not_le.mpr hx.1), ite_eq_right (not_le.mpr hx.2),
      ite_eq_right (not_le.mpr hnx.1), ite_eq_right (not_le.mpr hnx.2)]
    ring

/-- Closed-form quantile function of `uniformMeasure (-1) 1` on `(0, 1)`. -/
theorem quantile_uniform_neg_one_one {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    (uniformMeasure (-1) 1).quantile u = 2 * u - 1 := by
  have _ := isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hsym := unifCentered_isSymmetricPositiveDensity
  refine (Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn (uniformMeasure (-1) 1)
    ordConnected_Ioo hsym.ae_mem hsym.continuous_cdf hsym.strictMonoOn_cdf hu).mpr ⟨?_, ?_⟩
  · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rw [cdf_uniform_neg_one_one,
      ite_eq_right (not_le.mpr (by linarith [hu.1] : (-1 : ℝ) < 2 * u - 1)),
      ite_eq_right (not_le.mpr (by linarith [hu.2] : 2 * u - 1 < 1))]
    ring

private lemma unif_integral_Ioc (g : ℝ → ℝ) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Ioc a b, g x ∂uniformMeasure (-1) 1 = (1 / 2 : ℝ) * ∫ x in a..b, g x := by
  have hsub : Ioc a b ∩ Ioc (-1) 1 = Ioc a b :=
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb)
  have hres : (uniformMeasure (-1) 1).restrict (Ioc a b) =
      (ENNReal.ofReal 2)⁻¹ • volume.restrict (Ioc a b) := by
    rw [uniformMeasure_eq_smul, show (1 : ℝ) - -1 = 2 by norm_num, Measure.restrict_smul,
      Measure.restrict_restrict measurableSet_Ioc, hsub]
  change ∫ x, g x ∂((uniformMeasure (-1) 1).restrict (Ioc a b)) = _
  rw [hres, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num),
    smul_eq_mul, intervalIntegral.integral_of_le hab]
  ring

private lemma unif_integral_Ioo (g : ℝ → ℝ) {a b : ℝ}
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, g x ∂uniformMeasure (-1) 1 = (1 / 2 : ℝ) * ∫ x in a..b, g x := by
  have _ := unifCentered_noAtoms
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, unif_integral_Ioc g ha hab hb]

private lemma unif_ae_mem_Ioo :
    ∀ᵐ x ∂uniformMeasure (-1) 1, x ∈ Ioo (-1 : ℝ) 1 := by
  have _ := unifCentered_noAtoms
  have hne : ∀ᵐ x ∂uniformMeasure (-1) 1, x ≠ (1 : ℝ) := by
    rw [ae_iff]; simp [measure_singleton]
  filter_upwards [ae_mem_Ioc_uniformMeasure, hne] with x hx h1
  exact ⟨hx.1, lt_of_le_of_ne hx.2 h1⟩

private lemma unif_integral_Iio (g : ℝ → ℝ) {a : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    ∫ x in Iio a, g x ∂uniformMeasure (-1) 1 = (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..a, g x := by
  have _ := unifCentered_noAtoms
  have hne : ∀ᵐ x ∂uniformMeasure (-1) 1, x ≠ a := by
    rw [ae_iff]; simp [measure_singleton]
  have hset : Iio a =ᵐ[uniformMeasure (-1) 1] Ioc (-1) a := by
    filter_upwards [ae_mem_Ioc_uniformMeasure, hne] with x hx hxa
    exact ⟨fun h ↦ ⟨hx.1, h.le⟩, fun h ↦ lt_of_le_of_ne h.2 hxa⟩
  rw [setIntegral_congr_set hset, unif_integral_Ioc g le_rfl ha1 ha2]

private lemma unif_integral_Ioi (g : ℝ → ℝ) {a : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    ∫ x in Ioi a, g x ∂uniformMeasure (-1) 1 = (1 / 2 : ℝ) * ∫ x in a..1, g x := by
  have hset : Ioi a =ᵐ[uniformMeasure (-1) 1] Ioc a 1 := by
    filter_upwards [ae_mem_Ioc_uniformMeasure] with x hx
    exact ⟨fun h ↦ ⟨h, hx.2⟩, fun h ↦ h.1⟩
  rw [setIntegral_congr_set hset, unif_integral_Ioc g ha1 ha2 le_rfl]

private lemma unif_integral_Ioo_one {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ _ in Ioo a b, (1 : ℝ) ∂uniformMeasure (-1) 1 = (b - a) / 2 := by
  rw [unif_integral_Ioo _ ha hab hb, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma unif_integral_Ioo_id {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, x ∂uniformMeasure (-1) 1 = (b ^ 2 - a ^ 2) / 4 := by
  rw [unif_integral_Ioo _ ha hab hb, integral_id]; ring

private lemma unif_integral_Ioo_sq {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x in Ioo a b, x ^ 2 ∂uniformMeasure (-1) 1 = (b ^ 3 - a ^ 3) / 6 := by
  rw [unif_integral_Ioo _ ha hab hb, integral_pow]; norm_num; ring

private lemma unif_integral_Iio_one {a : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    ∫ _ in Iio a, (1 : ℝ) ∂uniformMeasure (-1) 1 = (a + 1) / 2 := by
  rw [unif_integral_Iio _ ha1 ha2, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma unif_integral_Iio_id {a : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    ∫ x in Iio a, x ∂uniformMeasure (-1) 1 = (a ^ 2 - 1) / 4 := by
  rw [unif_integral_Iio _ ha1 ha2, integral_id]; ring

private lemma unif_integral_Iio_sq {a : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    ∫ x in Iio a, x ^ 2 ∂uniformMeasure (-1) 1 = (a ^ 3 + 1) / 6 := by
  rw [unif_integral_Iio _ ha1 ha2, integral_pow]; norm_num; ring

private lemma unif_integral_Ioi_one {a : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    ∫ _ in Ioi a, (1 : ℝ) ∂uniformMeasure (-1) 1 = (1 - a) / 2 := by
  rw [unif_integral_Ioi _ ha1 ha2, intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma unif_integral_Ioi_id {a : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    ∫ x in Ioi a, x ∂uniformMeasure (-1) 1 = (1 - a ^ 2) / 4 := by
  rw [unif_integral_Ioi _ ha1 ha2, integral_id]; ring

private lemma unif_integral_Ioi_sq {a : ℝ} (ha1 : -1 ≤ a) (ha2 : a ≤ 1) :
    ∫ x in Ioi a, x ^ 2 ∂uniformMeasure (-1) 1 = (1 - a ^ 3) / 6 := by
  rw [unif_integral_Ioi _ ha1 ha2, integral_pow]; norm_num; ring

private lemma unif_moments_Ioo_indicator {b₁ b₂ : ℝ} (hb1 : -1 ≤ b₁) (hb12 : b₁ ≤ b₂)
    (hb2 : b₂ ≤ 1) :
    let μ := uniformMeasure (-1) 1
    let q := (Ioo b₁ b₂).indicator (fun _ ↦ (1 : ℝ))
    ez μ q = b₂ - b₁ - 1 ∧ exz μ q = (b₂ ^ 2 - b₁ ^ 2) / 2 ∧
      ex2z μ q = (b₂ ^ 3 - b₁ ^ 3 - 1) / 3 := by
  intro μ q
  have hμ := unifCentered_isCenteredFiniteVar.1
  have hez : ez μ q = b₂ - b₁ - 1 := by
    rw [ez_def, integral_indicator measurableSet_Ioo]
    simpa only [q] using by rw [unif_integral_Ioo_one hb1 hb12 hb2]; ring
  have hexz : exz μ q = (b₂ ^ 2 - b₁ ^ 2) / 2 := by
    rw [exz_eq_two_mul_integral hμ,
      show (fun x : ℝ ↦ x * q x) = (Ioo b₁ b₂).indicator (fun x ↦ x) by
        ext x; simp [q, Set.indicator_apply],
      integral_indicator measurableSet_Ioo, unif_integral_Ioo_id hb1 hb12 hb2]; ring
  have hex2z : ex2z μ q = (b₂ ^ 3 - b₁ ^ 3 - 1) / 3 := by
    rw [ex2z_def, unifCentered_isCenteredFiniteVar.2.2.1,
      show (fun x : ℝ ↦ x ^ 2 * q x) = (Ioo b₁ b₂).indicator (fun x ↦ x ^ 2) by
        ext x; simp [q, Set.indicator_apply],
      integral_indicator measurableSet_Ioo, unif_integral_Ioo_sq hb1 hb12 hb2]; ring
  exact ⟨hez, hexz, hex2z⟩

private lemma unif_moments_compl_Ioo {a₁ a₂ : ℝ} (ha1 : -1 ≤ a₁) (ha12 : a₁ ≤ a₂)
    (ha2 : a₂ ≤ 1) :
    let μ := uniformMeasure (-1) 1
    let p := fun x : ℝ ↦ 1 - (Ioo a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) x
    ez μ p = 1 - (a₂ - a₁) ∧ exz μ p = (a₁ ^ 2 - a₂ ^ 2) / 2 ∧
      ex2z μ p = (1 - (a₂ ^ 3 - a₁ ^ 3)) / 3 := by
  intro μ p
  have hμ := unifCentered_isCenteredFiniteVar.1
  have _ := hμ.isProbabilityMeasure
  have hqR : IsRandomizedTest ((Ioo a₁ a₂).indicator (fun _ ↦ (1 : ℝ))) :=
    isRandomizedTest_indicator_one measurableSet_Ioo
  obtain ⟨hqz, hqxz, hqx2z⟩ := unif_moments_Ioo_indicator ha1 ha12 ha2
  have hex2z_one_sub : ex2z μ p = -ex2z μ ((Ioo a₁ a₂).indicator (fun _ ↦ (1 : ℝ))) := by
    rw [ex2z_def, ex2z_def,
      show (fun x : ℝ ↦ x ^ 2 * p x) =
          fun x ↦ x ^ 2 - x ^ 2 * (Ioo a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) x by
        ext x; dsimp [p]; ring,
      integral_sub hμ.integrable_sq (ex2z_integrable hμ hqR)]; ring
  rw [show p = fun x ↦ 1 - (Ioo a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) x from rfl,
    ez_one_sub hqR, hqz, exz_one_sub hμ hqR, hqxz, hex2z_one_sub, hqx2z]
  exact ⟨by ring, by ring, by ring⟩

private lemma unif_moments_upperTwoLevel {ℓ t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    let μ := uniformMeasure (-1) 1
    let p := twoLevelDesign ℓ 1 (t : EReal)
    ez μ p = 1 - (1 - ℓ) * (1 + t) ∧ exz μ p = (1 - ℓ) * (1 - t ^ 2) / 2 ∧
      ex2z μ p = (ℓ - (1 - ℓ) * t ^ 3) / 3 := by
  intro μ p
  have hμ := unifCentered_isCenteredFiniteVar.1
  have _ := hμ.isProbabilityMeasure
  have _ := unifCentered_noAtoms
  have hne : ∀ᵐ x ∂μ, x ≠ t := by rw [ae_iff]; simp [measure_singleton]
  have hae : p =ᵐ[μ] fun x ↦ 1 - (1 - ℓ) * (Iio t).indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [hne] with x hxt
    dsimp [p]; simp only [twoLevelDesign_coe, Set.indicator_apply, mem_Iio]
    split_ifs <;> ring
  have hez : ez μ p = 1 - (1 - ℓ) * (1 + t) := by
    rw [ez_ae_eq hae, ez_def,
      integral_sub (integrable_const 1)
        (((integrable_const (1 : ℝ)).indicator measurableSet_Iio).const_mul (1 - ℓ)),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul,
      integral_indicator measurableSet_Iio, unif_integral_Iio_one ht1 ht2]; ring
  have hexz : exz μ p = (1 - ℓ) * (1 - t ^ 2) / 2 := by
    have hi_id : Integrable (fun y : ℝ ↦ y) μ := hμ.integrable_id
    rw [exz_ae_eq hae, exz_eq_two_mul_integral hμ,
      show (fun x : ℝ ↦ x * (1 - (1 - ℓ) * (Iio t).indicator (fun _ ↦ (1 : ℝ)) x)) =
          fun x ↦ x - (1 - ℓ) * (Iio t).indicator (fun y ↦ y) x by
        ext x; simp [Set.indicator_apply]; split_ifs <;> ring,
      integral_sub hi_id ((hi_id.indicator measurableSet_Iio).const_mul _),
      unifCentered_isCenteredFiniteVar.2.1, integral_const_mul,
      integral_indicator measurableSet_Iio, unif_integral_Iio_id ht1 ht2]; ring
  have hex2z : ex2z μ p = (ℓ - (1 - ℓ) * t ^ 3) / 3 := by
    rw [ex2z_ae_eq hae, ex2z_def,
      show (fun x : ℝ ↦ x ^ 2 * (1 - (1 - ℓ) * (Iio t).indicator (fun _ ↦ (1 : ℝ)) x)) =
          fun x ↦ x ^ 2 - (1 - ℓ) * (Iio t).indicator (fun y ↦ y ^ 2) x by
        ext x; simp [Set.indicator_apply]; split_ifs <;> ring,
      integral_sub hμ.integrable_sq ((hμ.integrable_sq.indicator measurableSet_Iio).const_mul _),
      unifCentered_isCenteredFiniteVar.2.2.1, integral_const_mul,
      integral_indicator measurableSet_Iio, unif_integral_Iio_sq ht1 ht2]; ring
  exact ⟨hez, hexz, hex2z⟩

private lemma unif_moments_lowerTwoLevel {u s : ℝ} (hs1 : -1 ≤ s) (hs2 : s ≤ 1) :
    let μ := uniformMeasure (-1) 1
    let p := twoLevelDesign 0 u (s : EReal)
    ez μ p = u * (1 - s) - 1 ∧ exz μ p = u * (1 - s ^ 2) / 2 ∧
      ex2z μ p = (u * (1 - s ^ 3) - 1) / 3 := by
  intro μ p
  have hμ := unifCentered_isCenteredFiniteVar.1
  have _ := hμ.isProbabilityMeasure
  have _ := unifCentered_noAtoms
  have hne : ∀ᵐ x ∂μ, x ≠ s := by rw [ae_iff]; simp [measure_singleton]
  have hae : p =ᵐ[μ] fun x ↦ u * (Ioi s).indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [hne] with x hxs
    dsimp [p]; simp only [twoLevelDesign_coe, Set.indicator_apply, mem_Ioi]
    rcases lt_or_gt_of_ne hxs with hlt | hgt
    · simp [hlt, hlt.not_gt]
    · simp [hgt, hgt.not_gt]
  have hez : ez μ p = u * (1 - s) - 1 := by
    rw [ez_ae_eq hae, ez_def, integral_const_mul, integral_indicator measurableSet_Ioi,
      unif_integral_Ioi_one hs1 hs2]; ring
  have hexz : exz μ p = u * (1 - s ^ 2) / 2 := by
    rw [exz_ae_eq hae, exz_eq_two_mul_integral hμ,
      show (fun x : ℝ ↦ x * (u * (Ioi s).indicator (fun _ ↦ (1 : ℝ)) x)) =
          fun x ↦ u * (Ioi s).indicator (fun y ↦ y) x by
        ext x; simp [Set.indicator_apply]; split_ifs <;> ring,
      integral_const_mul, integral_indicator measurableSet_Ioi, unif_integral_Ioi_id hs1 hs2]
    ring
  have hex2z : ex2z μ p = (u * (1 - s ^ 3) - 1) / 3 := by
    rw [ex2z_ae_eq hae, ex2z_def,
      show (fun x : ℝ ↦ x ^ 2 * (u * (Ioi s).indicator (fun _ ↦ (1 : ℝ)) x)) =
          fun x ↦ u * (Ioi s).indicator (fun y ↦ y ^ 2) x by
        ext x; simp [Set.indicator_apply]; split_ifs <;> ring,
      integral_const_mul, integral_indicator measurableSet_Ioi, unif_integral_Ioi_sq hs1 hs2,
      unifCentered_isCenteredFiniteVar.2.2.1]; ring
  exact ⟨hez, hexz, hex2z⟩

private lemma unif_moments_threeLevelCutoffs {a b : ℝ}
    (ha : -1 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let μ := uniformMeasure (-1) 1
    let p : ℝ → ℝ := fun x ↦ if b ≤ x then 1 else if a < x then (1 / 2 : ℝ) else 0
    ez μ p = -(a + b) / 2 ∧ exz μ p = (2 - a ^ 2 - b ^ 2) / 4 ∧
      ex2z μ p = -(a ^ 3 + b ^ 3) / 6 := by
  intro μ p
  have hμ := unifCentered_isCenteredFiniteVar.1
  have _ := hμ.isProbabilityMeasure
  have _ := unifCentered_noAtoms
  have hne : ∀ᵐ x ∂μ, x ≠ b := by rw [ae_iff]; simp [measure_singleton]
  have hae : p =ᵐ[μ] fun x ↦
      (1 / 2 : ℝ) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x +
        (Ioi b).indicator (fun _ ↦ (1 : ℝ)) x := by
    filter_upwards [hne] with x hxb
    dsimp only [p]; simp only [Set.indicator_apply, mem_Ioo, mem_Ioi]
    rcases lt_or_gt_of_ne hxb with hlt | hgt
    · rw [ite_eq_right hlt.not_ge, ite_eq_right hlt.not_gt]
      by_cases hax : a < x <;> simp [hax, hlt]
    · rw [ite_eq_left hgt.le, ite_eq_left hgt, ite_eq_right (fun h ↦ h.2.not_ge hgt.le)]; norm_num
  have hez : ez μ p = -(a + b) / 2 := by
    rw [ez_ae_eq hae, ez_def,
      integral_add (((integrable_const (1 : ℝ)).indicator measurableSet_Ioo).const_mul _)
        ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi),
      integral_const_mul, integral_indicator measurableSet_Ioo,
      integral_indicator measurableSet_Ioi, unif_integral_Ioo_one ha hab hb,
      unif_integral_Ioi_one (ha.trans hab) hb]; ring
  have hexz : exz μ p = (2 - a ^ 2 - b ^ 2) / 4 := by
    have hi_id : Integrable (fun y : ℝ ↦ y) μ := hμ.integrable_id
    rw [exz_ae_eq hae, exz_eq_two_mul_integral hμ,
      show (fun x : ℝ ↦ x * ((1 / 2 : ℝ) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x +
            (Ioi b).indicator (fun _ ↦ (1 : ℝ)) x)) =
          fun x ↦ (1 / 2 : ℝ) * (Ioo a b).indicator (fun y ↦ y) x +
            (Ioi b).indicator (fun y ↦ y) x by
        ext x; simp [Set.indicator_apply]; split_ifs <;> ring,
      integral_add ((hi_id.indicator measurableSet_Ioo).const_mul _)
        (hi_id.indicator measurableSet_Ioi),
      integral_const_mul, integral_indicator measurableSet_Ioo,
      integral_indicator measurableSet_Ioi, unif_integral_Ioo_id ha hab hb,
      unif_integral_Ioi_id (ha.trans hab) hb]; ring
  have hex2z : ex2z μ p = -(a ^ 3 + b ^ 3) / 6 := by
    rw [ex2z_ae_eq hae, ex2z_def,
      show (fun x : ℝ ↦ x ^ 2 * ((1 / 2 : ℝ) * (Ioo a b).indicator (fun _ ↦ (1 : ℝ)) x +
            (Ioi b).indicator (fun _ ↦ (1 : ℝ)) x)) =
          fun x ↦ (1 / 2 : ℝ) * (Ioo a b).indicator (fun y ↦ y ^ 2) x +
            (Ioi b).indicator (fun y ↦ y ^ 2) x by
        ext x; simp [Set.indicator_apply]; split_ifs <;> ring,
      integral_add ((hμ.integrable_sq.indicator measurableSet_Ioo).const_mul _)
        (hμ.integrable_sq.indicator measurableSet_Ioi),
      integral_const_mul, integral_indicator measurableSet_Ioo,
      integral_indicator measurableSet_Ioi, unif_integral_Ioo_sq ha hab hb,
      unif_integral_Ioi_sq (ha.trans hab) hb, unifCentered_isCenteredFiniteVar.2.2.1]; ring
  exact ⟨hez, hexz, hex2z⟩

/-- Maximum attainable short-term gain `exzMax (uniformMeasure (-1) 1) zBar = (1 - zBar^2) / 2`
for `zBar ∈ (-1, 1)`. -/
theorem unif_exzMax {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 1) :
    exzMax (uniformMeasure (-1) 1) zBar = (1 - zBar ^ 2) / 2 := by
  have _ := unifCentered_noAtoms
  have hu : (1 - zBar) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hae := genRdd_ae_eq_twoLevelDesign_of_noAtoms (μ := uniformMeasure (-1) 1) hz
  rw [quantile_uniform_neg_one_one hu] at hae
  have ht_eq : 2 * ((1 - zBar) / 2) - 1 = -zBar := by ring
  rw [ht_eq] at hae
  rw [exzMax_def, exz_ae_eq hae,
    (unif_moments_upperTwoLevel (by linarith [hz.2]) (by linarith [hz.1])).2.1]
  ring

/-! ### 2. Section 5.1 Table 1 Verification and Counterexample -/

/-- **Table 1 (`\label{table:param_list}`, `rev2.tex:1837-1838`)**: closed-form parameters
`(a₁, a₂)` for `pMaxAll` under `uniformMeasure (-1) 1`. -/
theorem table1_pMaxAll {zBar xzBar : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace (uniformMeasure (-1) 1)) :
    let μ := uniformMeasure (-1) 1
    let a₁ := -xzBar / (1 - zBar) - (1 - zBar) / 2
    let a₂ := -xzBar / (1 - zBar) + (1 - zBar) / 2
    let p : ℝ → ℝ := fun x ↦ if x < a₁ ∨ a₂ < x then 1 else 0;
    -1 ≤ a₁ ∧ a₁ ≤ a₂ ∧ a₂ ≤ 1 ∧ IsFeasibleFor μ allDesigns zBar xzBar p ∧
      ex2z μ p = (1 - (a₂ ^ 3 - a₁ ^ 3)) / 3 ∧ p =ᵐ[μ] pMaxAll μ zBar xzBar := by
  obtain ⟨hz1, hz2, hxz0, hxz_max⟩ := mem_feasibleInputSpace_iff.mp hq
  rw [unif_exzMax ⟨hz1, hz2⟩] at hxz_max
  set μ := uniformMeasure (-1) 1
  set a₁ := -xzBar / (1 - zBar) - (1 - zBar) / 2
  set a₂ := -xzBar / (1 - zBar) + (1 - zBar) / 2
  set p : ℝ → ℝ := fun x ↦ if x < a₁ ∨ a₂ < x then 1 else 0
  have h1z_pos : 0 < 1 - zBar := by linarith
  have ha1_ge : -1 ≤ a₁ := by
    have hdiff : a₁ + 1 = (1 - zBar ^ 2 - 2 * xzBar) / (2 * (1 - zBar)) := by
      dsimp [a₁]; field_simp [h1z_pos.ne']; ring
    linarith [div_nonneg (show 0 ≤ 1 - zBar ^ 2 - 2 * xzBar by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * (1 - zBar))]
  have ha12 : a₁ ≤ a₂ := by dsimp [a₁, a₂]; linarith
  have ha2_le : a₂ ≤ 1 := by
    have hdiff : 1 - a₂ = (1 + zBar) / 2 + xzBar / (1 - zBar) := by dsimp [a₂]; ring
    linarith [div_nonneg hxz0 h1z_pos.le, half_pos (show 0 < 1 + zBar by linarith)]
  have hp_mem : p ∈ allDesigns := by
    classical
    refine mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr ⟨?_, fun x ↦ by
      dsimp [p]; split_ifs <;> norm_num⟩)
    rw [show p = fun x ↦ if x ∈ {x : ℝ | x < a₁ ∨ a₂ < x} then 1 else 0 from rfl]
    exact measurable_const.ite ((measurableSet_lt measurable_id measurable_const).union
      (measurableSet_lt measurable_const measurable_id)) measurable_const
  have hp_ae : p =ᵐ[μ] fun x ↦ 1 - (Ioo a₁ a₂).indicator (fun _ ↦ (1 : ℝ)) x := by
    have _ := unifCentered_noAtoms
    have h1 : ∀ᵐ x ∂μ, x ≠ a₁ := by rw [ae_iff]; simp [measure_singleton]
    have h2 : ∀ᵐ x ∂μ, x ≠ a₂ := by rw [ae_iff]; simp [measure_singleton]
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp [p]; simp only [Set.indicator_apply, mem_Ioo]
    rcases lt_or_gt_of_ne hx1 with hlt1 | hgt1
    · rw [ite_eq_left (Or.inl hlt1), ite_eq_right (fun h ↦ hlt1.not_gt h.1), sub_zero]
    · rcases lt_or_gt_of_ne hx2 with hlt2 | hgt2
      · rw [ite_eq_right (fun h ↦ h.elim (fun ha ↦ hgt1.not_gt ha) (fun hb ↦ hlt2.not_gt hb)),
          ite_eq_left ⟨hgt1, hlt2⟩, sub_self]
      · rw [ite_eq_left (Or.inr hgt2), ite_eq_right (fun h ↦ hgt2.not_gt h.2), sub_zero]
  obtain ⟨hmz, hmxz, hmx2z⟩ := unif_moments_compl_Ioo ha1_ge ha12 ha2_le
  have hp_feas : IsFeasibleFor μ allDesigns zBar xzBar p :=
    isFeasibleFor_iff.mpr ⟨hp_mem, by rw [ez_ae_eq hp_ae, hmz]; dsimp [a₁, a₂]; ring,
      by rw [exz_ae_eq hp_ae, hmxz]; dsimp [a₁, a₂]; field_simp [h1z_pos.ne']; ring⟩
  have hp_form : IsTwoRootComplForm μ p := by
    refine isTwoRootComplForm_iff.mpr ⟨(a₁ : EReal), (a₂ : EReal),
      EReal.coe_le_coe_iff.mpr ha12, ae_of_all μ fun x ↦ ?_⟩
    simp only [EReal.coe_lt_coe_iff, p]
    exact ⟨fun hx ↦ by rw [ite_eq_left hx],
      fun hx ↦ ite_eq_right (fun h ↦ h.elim (fun h1 ↦ hx.1.not_gt h1) (fun h2 ↦ hx.2.not_gt h2))⟩
  exact ⟨ha1_ge, ha12, ha2_le, hp_feas, by rw [ex2z_ae_eq hp_ae, hmx2z],
    pMaxAll_unique_ae_of_isTwoRootComplForm unifCentered_isCenteredFiniteVar.1 hq hp_feas hp_form⟩

/-- **Table 1 (`\label{table:param_list}`, `rev2.tex:1842-1843`)**: closed-form parameters
`(b₁, b₂)` for `pMinAll` under `uniformMeasure (-1) 1`. -/
theorem table1_pMinAll {zBar xzBar : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace (uniformMeasure (-1) 1)) :
    let μ := uniformMeasure (-1) 1
    let b₁ := xzBar / (1 + zBar) - (1 + zBar) / 2
    let b₂ := xzBar / (1 + zBar) + (1 + zBar) / 2
    let p : ℝ → ℝ := fun x ↦ if b₁ < x ∧ x < b₂ then 1 else 0;
    -1 ≤ b₁ ∧ b₁ ≤ b₂ ∧ b₂ ≤ 1 ∧ IsFeasibleFor μ allDesigns zBar xzBar p ∧
      ex2z μ p = (b₂ ^ 3 - b₁ ^ 3 - 1) / 3 ∧ p =ᵐ[μ] pMinAll μ zBar xzBar := by
  obtain ⟨hz1, hz2, hxz0, hxz_max⟩ := mem_feasibleInputSpace_iff.mp hq
  rw [unif_exzMax ⟨hz1, hz2⟩] at hxz_max
  set μ := uniformMeasure (-1) 1
  set b₁ := xzBar / (1 + zBar) - (1 + zBar) / 2
  set b₂ := xzBar / (1 + zBar) + (1 + zBar) / 2
  set p : ℝ → ℝ := fun x ↦ if b₁ < x ∧ x < b₂ then 1 else 0
  have h1pz_pos : 0 < 1 + zBar := by linarith
  have hb1_ge : -1 ≤ b₁ := by
    have hdiff : b₁ + 1 = (1 - zBar) / 2 + xzBar / (1 + zBar) := by dsimp [b₁]; ring
    linarith [div_nonneg hxz0 h1pz_pos.le, half_pos (show 0 < 1 - zBar by linarith)]
  have hb12 : b₁ ≤ b₂ := by dsimp [b₁, b₂]; linarith
  have hb2_le : b₂ ≤ 1 := by
    have hdiff : 1 - b₂ = (1 - zBar ^ 2 - 2 * xzBar) / (2 * (1 + zBar)) := by
      dsimp [b₂]; field_simp [h1pz_pos.ne']; ring
    linarith [div_nonneg (show 0 ≤ 1 - zBar ^ 2 - 2 * xzBar by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * (1 + zBar))]
  have hp_eq : p = (Ioo b₁ b₂).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; simp [p, Set.indicator_apply]
  have hp_mem : p ∈ allDesigns := by
    classical
    refine mem_allDesigns_iff.mpr (isRandomizedTest_iff.mpr ⟨?_, fun x ↦ by
      dsimp [p]; split_ifs <;> norm_num⟩)
    rw [hp_eq]; exact measurable_const.indicator measurableSet_Ioo
  obtain ⟨hmz, hmxz, hmx2z⟩ := unif_moments_Ioo_indicator hb1_ge hb12 hb2_le
  have hp_feas : IsFeasibleFor μ allDesigns zBar xzBar p :=
    isFeasibleFor_iff.mpr ⟨hp_mem, by rw [hp_eq, hmz]; dsimp [b₁, b₂]; ring,
      by rw [hp_eq, hmxz]; dsimp [b₁, b₂]; field_simp [h1pz_pos.ne']; ring⟩
  have hp_form : IsIntervalForm μ p := by
    refine isIntervalForm_iff.mpr ⟨(b₁ : EReal), (b₂ : EReal),
      EReal.coe_le_coe_iff.mpr hb12, ae_of_all μ fun x ↦ ?_⟩
    simp only [EReal.coe_lt_coe_iff, p]
    exact ⟨fun hx ↦ by rw [ite_eq_left hx],
      fun hx ↦ ite_eq_right (fun h ↦ hx.elim (fun h1 ↦ h1.not_gt h.1) (fun h2 ↦ h2.not_gt h.2))⟩
  exact ⟨hb1_ge, hb12, hb2_le, hp_feas, by change ex2z μ p = _; rw [hp_eq, hmx2z],
    pMinAll_unique_ae_of_isIntervalForm unifCentered_isCenteredFiniteVar.1 hq hp_feas hp_form⟩

/-- **Table 1 (`\label{table:param_list}`, `rev2.tex:1845-1846`)**: closed-form parameters
`(ℓ, t)` for `pMaxMon` under `uniformMeasure (-1) 1`. -/
theorem table1_pMaxMon {zBar xzBar : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace (uniformMeasure (-1) 1)) :
    let μ := uniformMeasure (-1) 1
    let ℓ := (1 / 2 : ℝ) * (1 - zBar ^ 2 - 2 * xzBar) / (1 - zBar - xzBar)
    let t := 1 - 2 * xzBar / (1 - zBar)
    let p := twoLevelDesign ℓ 1 (t : EReal)
    ℓ ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (-1 : ℝ) 1 ∧ IsFeasibleFor μ monotoneDesigns zBar xzBar p ∧
      ex2z μ p = (ℓ - (1 - ℓ) * t ^ 3) / 3 ∧ p =ᵐ[μ] pMaxMon μ zBar xzBar := by
  obtain ⟨hz1, hz2, hxz0, hxz_max⟩ := mem_feasibleInputSpace_iff.mp hq
  rw [unif_exzMax ⟨hz1, hz2⟩] at hxz_max
  set μ := uniformMeasure (-1) 1
  set ℓ := (1 / 2 : ℝ) * (1 - zBar ^ 2 - 2 * xzBar) / (1 - zBar - xzBar)
  set t := 1 - 2 * xzBar / (1 - zBar)
  set p := twoLevelDesign ℓ 1 (t : EReal)
  have h1z_pos : 0 < 1 - zBar := by linarith
  have hden_pos : 0 < 1 - zBar - xzBar := by
    have hsub : (1 - zBar) ^ 2 / 2 ≤ 1 - zBar - xzBar := by nlinarith
    nlinarith [sq_pos_of_pos h1z_pos]
  have hℓ_mem : ℓ ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (by linarith)) hden_pos.le, ?_⟩
    rw [div_le_one hden_pos]; nlinarith [sq_nonneg (1 - zBar)]
  have ht_mem : t ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨?_, by
      dsimp [t]
      linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hxz0) h1z_pos.le]⟩
    have ht1 : t + 1 = 2 * (1 - zBar - xzBar) / (1 - zBar) := by
      dsimp [t]; field_simp [h1z_pos.ne']; ring
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos.le) h1z_pos.le]
  have hp_mem : p ∈ monotoneDesigns := mem_monotoneDesigns_iff.mpr
    (isMonotoneRandomizedTest_twoLevelDesign hℓ_mem ⟨zero_le_one, le_rfl⟩ hℓ_mem.2 _)
  obtain ⟨hmz, hmxz, hmx2z⟩ := unif_moments_upperTwoLevel ht_mem.1 ht_mem.2
  have hp_feas : IsFeasibleFor μ monotoneDesigns zBar xzBar p := isFeasibleFor_iff.mpr ⟨hp_mem,
    by rw [hmz]; dsimp [ℓ, t]; field_simp [hden_pos.ne', h1z_pos.ne']; ring,
    by rw [hmxz]; dsimp [ℓ, t]; field_simp [hden_pos.ne', h1z_pos.ne']; ring⟩
  have hp_form : IsMonotoneUpperForm μ p := by
    refine isMonotoneUpperForm_iff.mpr ⟨ℓ, hℓ_mem, (t : EReal), ae_of_all μ fun x ↦ ?_⟩
    dsimp [p]; rw [twoLevelDesign_coe]; simp only [EReal.coe_lt_coe_iff]
    exact ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h.not_gt⟩
  exact ⟨hℓ_mem, ht_mem, hp_feas, hmx2z,
    pMaxMon_unique_ae unifCentered_isCenteredFiniteVar.1 hq hp_feas hp_form⟩

/-- **Table 1 repaired (`\label{table:param_list}`, `rev2.tex:1848-1849`)**: closed-form
parameters `(u, s)` for `pMinMon` under `uniformMeasure (-1) 1`, repairing the source typo
`1 + z` at `rev2.tex:1848` to `1 + zBar`. -/
theorem table1_pMinMon {zBar xzBar : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace (uniformMeasure (-1) 1)) :
    let μ := uniformMeasure (-1) 1
    let u := (1 / 2 : ℝ) * (1 + zBar) ^ 2 / (1 + zBar - xzBar)
    let s := 2 * xzBar / (1 + zBar) - 1
    let p := twoLevelDesign 0 u (s : EReal)
    u ∈ Icc (0 : ℝ) 1 ∧ s ∈ Icc (-1 : ℝ) 1 ∧ IsFeasibleFor μ monotoneDesigns zBar xzBar p ∧
      ex2z μ p = (u * (1 - s ^ 3) - 1) / 3 ∧ p =ᵐ[μ] pMinMon μ zBar xzBar := by
  obtain ⟨hz1, hz2, hxz0, hxz_max⟩ := mem_feasibleInputSpace_iff.mp hq
  rw [unif_exzMax ⟨hz1, hz2⟩] at hxz_max
  set μ := uniformMeasure (-1) 1
  set u := (1 / 2 : ℝ) * (1 + zBar) ^ 2 / (1 + zBar - xzBar)
  set s := 2 * xzBar / (1 + zBar) - 1
  set p := twoLevelDesign 0 u (s : EReal)
  have h1pz_pos : 0 < 1 + zBar := by linarith
  have hden_pos : 0 < 1 + zBar - xzBar := by
    have hsub : (1 + zBar) ^ 2 / 2 ≤ 1 + zBar - xzBar := by nlinarith
    nlinarith [sq_pos_of_pos h1pz_pos]
  have hu_mem : u ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by positivity) hden_pos.le, ?_⟩; rw [div_le_one hden_pos]; nlinarith
  have hs_mem : s ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨by
      dsimp [s]
      linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hxz0) h1pz_pos.le], ?_⟩
    have hs1 : 1 - s = 2 * (1 + zBar - xzBar) / (1 + zBar) := by
      dsimp [s]; field_simp [h1pz_pos.ne']; ring
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos.le) h1pz_pos.le]
  have hp_mem : p ∈ monotoneDesigns := mem_monotoneDesigns_iff.mpr
    (isMonotoneRandomizedTest_twoLevelDesign ⟨le_rfl, zero_le_one⟩ hu_mem hu_mem.1 _)
  obtain ⟨hmz, hmxz, hmx2z⟩ := unif_moments_lowerTwoLevel hs_mem.1 hs_mem.2
  have hp_feas : IsFeasibleFor μ monotoneDesigns zBar xzBar p := isFeasibleFor_iff.mpr ⟨hp_mem,
    by rw [hmz]; dsimp [u, s]; field_simp [hden_pos.ne', h1pz_pos.ne']; ring,
    by rw [hmxz]; dsimp [u, s]; field_simp [hden_pos.ne', h1pz_pos.ne']; ring⟩
  have hp_form : IsMonotoneLowerForm μ p := by
    refine isMonotoneLowerForm_iff.mpr ⟨u, hu_mem, (s : EReal), ae_of_all μ fun x ↦ ?_⟩
    dsimp [p]; rw [twoLevelDesign_coe]; simp only [EReal.coe_lt_coe_iff]
    exact ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h.not_gt⟩
  exact ⟨hu_mem, hs_mem, hp_feas, hmx2z,
    pMinMon_unique_ae unifCentered_isCenteredFiniteVar.1 hq hp_feas hp_form⟩

/-- **Table 1 repaired (`\label{table:param_list}`, `rev2.tex:1835`)**: the repaired formula
`Δ = (1 / 2) * √(1 - zBar ^ 2 - 2 * xzBar)` lies in `[0, min ((1 - zBar) / 2) ((1 + zBar) / 2)]`
whenever `|zBar| * (1 - |zBar|) ≤ xzBar`, yields a monotone three-level tie-breaker design with
`(ez, exz) = (zBar, xzBar)` on `uniformMeasure (-1) 1`, and equals `threeLevelQuantileTieBreaker`
whenever `0 < (1 - zBar) / 2 - Δ` (in particular whenever `|zBar| * (1 - |zBar|) < xzBar` or
`zBar < 0`). -/
theorem table1_threeLevel_delta_repaired {zBar xzBar : ℝ}
    (hq : (zBar, xzBar) ∈ feasibleInputSpace (uniformMeasure (-1) 1))
    (hrange : |zBar| * (1 - |zBar|) ≤ xzBar) :
    let μ := uniformMeasure (-1) 1
    let Δ := (1 / 2 : ℝ) * √(1 - zBar ^ 2 - 2 * xzBar)
    let a := -zBar - 2 * Δ
    let b := -zBar + 2 * Δ
    let p : ℝ → ℝ := fun x ↦ if b ≤ x then 1 else if a < x then (1 / 2 : ℝ) else 0;
    Δ ∈ Icc (0 : ℝ) (min ((1 - zBar) / 2) ((1 + zBar) / 2)) ∧
      p ∈ monotoneDesigns ∧ ez μ p = zBar ∧ exz μ p = xzBar ∧
      (0 < (1 - zBar) / 2 - Δ → threeLevelQuantileTieBreaker μ zBar Δ = p) := by
  obtain ⟨hz1, hz2, hxz0, hxz_max⟩ := mem_feasibleInputSpace_iff.mp hq
  rw [unif_exzMax ⟨hz1, hz2⟩] at hxz_max
  set μ := uniformMeasure (-1) 1
  set Δ := (1 / 2 : ℝ) * √(1 - zBar ^ 2 - 2 * xzBar)
  set a := -zBar - 2 * Δ
  set b := -zBar + 2 * Δ
  set p : ℝ → ℝ := fun x ↦ if b ≤ x then 1 else if a < x then (1 / 2 : ℝ) else 0
  have hrad_nn : 0 ≤ 1 - zBar ^ 2 - 2 * xzBar := by linarith
  have hmin_eq : min ((1 - zBar) / 2) ((1 + zBar) / 2) = (1 - |zBar|) / 2 := by
    rcases le_or_gt 0 zBar with hz0 | hz0
    · rw [abs_of_nonneg hz0, min_eq_left (by linarith)]
    · rw [abs_of_neg hz0, min_eq_right (by linarith)]; ring
  have h1az_nn : 0 ≤ 1 - |zBar| := by linarith [(abs_lt.mpr ⟨hz1, hz2⟩).le]
  have hΔ_bd : Δ ≤ (1 - |zBar|) / 2 := by
    have hsq : 1 - zBar ^ 2 - 2 * xzBar ≤ (1 - |zBar|) ^ 2 := by
      have h1 : (1 - |zBar|) ^ 2 = 1 - 2 * |zBar| + zBar ^ 2 := by rw [sub_sq, sq_abs]; ring
      linarith
    have hsqrt : √(1 - zBar ^ 2 - 2 * xzBar) ≤ 1 - |zBar| :=
      (Real.sqrt_le_iff).mpr ⟨h1az_nn, hsq⟩
    dsimp [Δ]; linarith
  have hΔ_mem : Δ ∈ Icc (0 : ℝ) (min ((1 - zBar) / 2) ((1 + zBar) / 2)) := by
    rw [hmin_eq]; exact ⟨by positivity, hΔ_bd⟩
  have hΔ_le_left : Δ ≤ (1 - zBar) / 2 := hΔ_mem.2.trans (min_le_left _ _)
  have hΔ_le_right : Δ ≤ (1 + zBar) / 2 := hΔ_mem.2.trans (min_le_right _ _)
  have ha_ge : -1 ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith [hΔ_mem.1]
  have hb_le : b ≤ 1 := by dsimp [b]; linarith
  have hp_mem : p ∈ monotoneDesigns := by
    classical
    refine mem_monotoneDesigns_iff.mpr
      (isMonotoneRandomizedTest_iff.mpr ⟨isRandomizedTest_iff.mpr ⟨?_, fun x ↦ by
        dsimp [p]; split_ifs <;> norm_num⟩, fun x y hxy ↦ by dsimp [p]; split_ifs <;> linarith⟩)
    have h1 : MeasurableSet {x : ℝ | b ≤ x} := measurableSet_le measurable_const measurable_id
    have h2 : MeasurableSet {x : ℝ | a < x} := measurableSet_lt measurable_const measurable_id
    exact measurable_const.ite h1 (measurable_const.ite h2 measurable_const)
  obtain ⟨hmz, hmxz, _⟩ := unif_moments_threeLevelCutoffs ha_ge hab hb_le
  have hΔ2 : Δ ^ 2 = (1 - zBar ^ 2 - 2 * xzBar) / 4 := by
    dsimp [Δ]; rw [mul_pow, Real.sq_sqrt hrad_nn]; ring
  have hp_ez : ez μ p = zBar := by rw [hmz]; dsimp [a, b]; ring
  have hp_exz : exz μ p = xzBar := by
    rw [hmxz]
    have halg : (2 - a ^ 2 - b ^ 2) / 4 = (1 - zBar ^ 2) / 2 - 2 * Δ ^ 2 := by
      dsimp [a, b]; ring
    rw [halg, hΔ2]; ring
  refine ⟨hΔ_mem, hp_mem, hp_ez, hp_exz, fun hu1_pos ↦ ?_⟩
  have hu1_mem : (1 - zBar) / 2 - Δ ∈ Ioo (0 : ℝ) 1 := ⟨hu1_pos, by linarith [hz1, hΔ_mem.1]⟩
  have ha_q : μ.quantile ((1 - zBar) / 2 - Δ) = a := by
    rw [quantile_uniform_neg_one_one hu1_mem]; dsimp [a]; ring
  have hb_q : μ.quantile ((1 - zBar) / 2 + Δ) = b := by
    rcases eq_or_lt_of_le hΔ_le_right with h_eq | h_lt
    · have hu2 : (1 - zBar) / 2 + Δ = 1 := by linarith
      have hb1 : b = 1 := by dsimp [b]; linarith
      rw [hu2, hb1, Measure.quantile_def]
      have hset : {x : ℝ | (1 : ℝ) ≤ cdf μ x} = Ici 1 := by
        ext x; rw [mem_ofPred_eq, mem_Ici, cdf_uniform_neg_one_one]
        split_ifs with h1 h2
        · exact ⟨fun h ↦ by linarith, fun hx ↦ by linarith⟩
        · exact ⟨fun _ ↦ h2, fun _ ↦ le_rfl⟩
        · exact ⟨fun h ↦ by linarith, fun hx ↦ absurd hx (not_le.mpr (lt_of_not_ge h2))⟩
      rw [hset, csInf_Ici]
    · have hu2_mem : (1 - zBar) / 2 + Δ ∈ Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hz2, hΔ_mem.1], by linarith⟩
      rw [quantile_uniform_neg_one_one hu2_mem]; dsimp [b]; ring
  ext x
  rw [threeLevelQuantileTieBreaker_apply, ha_q, hb_q]

/-- **Counterexample refuting literal Table 1 formula (`rev2.tex:1835`)**:
`Δ_lit(zBar, xzBar) := 2 * √(1 - zBar ^ 2 - 2 * xzBar)` fails BOTH at `(0, 0)` (violating the
validity bound `Δ ≤ 1 / 2`) AND at the interior feasible point `(0, 63 / 128)` (where
`Δ_lit = 1 / 4 ∈ Ioo 0 (1 / 2)`, both quantile levels lie in `(0, 1)`, `ez = 0`, yet
`exz = 3 / 8 ≠ 63 / 128`). -/
theorem table1_delta_counterexample :
    let μ := uniformMeasure (-1) 1
    let Δ_lit (zBar xzBar : ℝ) := 2 * √(1 - zBar ^ 2 - 2 * xzBar)
    ((0, 0) ∈ feasibleInputSpace μ ∧
      ¬ Δ_lit 0 0 ∈ Icc (0 : ℝ) (min ((1 - (0 : ℝ)) / 2) ((1 + (0 : ℝ)) / 2))) ∧
    ((0, 63 / 128) ∈ feasibleInputSpace μ ∧
      Δ_lit 0 (63 / 128) ∈ Ioo (0 : ℝ) (min ((1 - (0 : ℝ)) / 2) ((1 + (0 : ℝ)) / 2)) ∧
      ez μ (threeLevelQuantileTieBreaker μ 0 (Δ_lit 0 (63 / 128))) = 0 ∧
      exz μ (threeLevelQuantileTieBreaker μ 0 (Δ_lit 0 (63 / 128))) = 3 / 8 ∧
      exz μ (threeLevelQuantileTieBreaker μ 0 (Δ_lit 0 (63 / 128))) ≠ 63 / 128) := by
  set μ := uniformMeasure (-1) 1
  have hexz0 : exzMax μ 0 = 1 / 2 := by
    rw [unif_exzMax (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)]; norm_num
  have hfeas0 : (0, 0) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨by norm_num, by norm_num, le_rfl, by rw [hexz0]; norm_num⟩
  have hfeas1 : (0, 63 / 128) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr
      ⟨by norm_num, by norm_num, by norm_num, by rw [hexz0]; norm_num⟩
  have hΔ0 : 2 * √(1 - (0 : ℝ) ^ 2 - 2 * 0) = 2 := by norm_num
  have hΔ1 : 2 * √(1 - (0 : ℝ) ^ 2 - 2 * (63 / 128)) = 1 / 4 := by
    rw [show (1 : ℝ) - (0 : ℝ) ^ 2 - 2 * (63 / 128) = (1 / 8) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hq1 : μ.quantile ((1 - (0 : ℝ)) / 2 - 1 / 4) = -(1 / 2) := by
    rw [show (1 - (0 : ℝ)) / 2 - 1 / 4 = 1 / 4 by norm_num,
      quantile_uniform_neg_one_one (by norm_num)]
    norm_num
  have hq2 : μ.quantile ((1 - (0 : ℝ)) / 2 + 1 / 4) = 1 / 2 := by
    rw [show (1 - (0 : ℝ)) / 2 + 1 / 4 = 3 / 4 by norm_num,
      quantile_uniform_neg_one_one (by norm_num)]
    norm_num
  have hp_eq : threeLevelQuantileTieBreaker μ 0 (1 / 4) =
      fun x ↦ if (1 / 2 : ℝ) ≤ x then 1 else if -(1 / 2 : ℝ) < x then (1 / 2 : ℝ) else 0 := by
    ext x; rw [threeLevelQuantileTieBreaker_apply, hq1, hq2]
  obtain ⟨hmz, hmxz, _⟩ :=
    unif_moments_threeLevelCutoffs (a := -(1 / 2)) (b := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)
  dsimp only
  refine ⟨⟨hfeas0, fun hmem ↦ ?_⟩, ⟨hfeas1, ?_, ?_, ?_, ?_⟩⟩
  · have hle := hmem.2; rw [hΔ0] at hle; linarith [min_le_left ((1 - (0 : ℝ)) / 2) ((1 + 0) / 2)]
  · rw [hΔ1]; exact ⟨by norm_num, lt_min (by norm_num) (by norm_num)⟩
  · rw [hΔ1, hp_eq, hmz]; norm_num
  · rw [hΔ1, hp_eq, hmxz]; norm_num
  · rw [hΔ1, hp_eq, hmxz]; norm_num

/-! ### 3. Section 5.1 Table 2 and Numerical Identities -/

/-- Normalized gain at `zBar = -7 / 10` (`rev2.tex:1906-1915`): `exzMax = 51 / 200` and
`(1 / 4) / exzMax = 50 / 51`. -/
theorem unif_table2_exzMax :
    let μ := uniformMeasure (-1) 1
    exzMax μ (-7 / 10) = 51 / 200 ∧ (1 / 4 : ℝ) / exzMax μ (-7 / 10) = 50 / 51 := by
  have h := unif_exzMax (by norm_num : (-7 / 10 : ℝ) ∈ Ioo (-1) 1)
  have hval : exzMax (uniformMeasure (-1) 1) (-7 / 10) = 51 / 200 := by rw [h]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Table 2 sharp RDD (`\label{table:unif_example}`, `rev2.tex:1906,1916`):
at `zBar = -7 / 10`, `(eff μ (genRdd μ (-7 / 10)))⁻¹ = 9880000 / 44217 ∈ (223.44, 223.45)`. -/
theorem unif_table2_rdd :
    let μ := uniformMeasure (-1) 1
    let p := genRdd μ (-7 / 10)
    ez μ p = -7 / 10 ∧ exz μ p = 51 / 200 ∧ ex2z μ p = -343 / 3000 ∧
      (eff μ p)⁻¹ = 9880000 / 44217 ∧ (eff μ p)⁻¹ ∈ Ioo (223.44 : ℝ) 223.45 := by
  set μ := uniformMeasure (-1) 1
  set p := genRdd μ (-7 / 10)
  have hμ := unifCentered_isCenteredFiniteVar.1
  have _ := unifCentered_noAtoms
  have hz : (-7 / 10 : ℝ) ∈ Ioo (-1) 1 := by norm_num
  have hu : (1 - (-7 / 10 : ℝ)) / 2 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hae := genRdd_ae_eq_twoLevelDesign_of_noAtoms (μ := μ) hz
  rw [quantile_uniform_neg_one_one hu] at hae
  have hq : 2 * ((1 - (-7 / 10 : ℝ)) / 2) - 1 = 7 / 10 := by norm_num
  rw [hq] at hae
  obtain ⟨hmz, hmxz, hmx2z⟩ :=
    unif_moments_upperTwoLevel (ℓ := 0) (t := 7 / 10) (by norm_num) (by norm_num)
  have hez : ez μ p = -7 / 10 := by rw [ez_ae_eq hae, hmz]; norm_num
  have hexz : exz μ p = 51 / 200 := by rw [exz_ae_eq hae, hmxz]; norm_num
  have hex2z : ex2z μ p = -343 / 3000 := by rw [ex2z_ae_eq hae, hmx2z]; norm_num
  have hinv : (eff μ p)⁻¹ = 9880000 / 44217 := by
    rw [eff_eq_effOfMoments hμ p, unifCentered_isCenteredFiniteVar.2.2.1, hez, hexz, hex2z,
      effOfMoments_def, detMOfMoments_def]
    norm_num
  exact ⟨hez, hexz, hex2z, hinv, by rw [hinv]; constructor <;> norm_num⟩

/-- Table 2 three-level tie-breaker (`\label{table:unif_example}`, `rev2.tex:1907,1917`):
at `zBar = -7 / 10, Δ = 1 / 20`, `ez = -7 / 10`, `exz = 1 / 4`, and
`(eff)⁻¹ = 32250000 / 234443 ∈ (137.56, 137.57)`. -/
theorem unif_table2_threeLevel :
    let μ := uniformMeasure (-1) 1
    let p := threeLevelQuantileTieBreaker μ (-7 / 10) (1 / 20)
    p ∈ monotoneDesigns ∧ ez μ p = -7 / 10 ∧ exz μ p = 1 / 4 ∧ ex2z μ p = -91 / 750 ∧
      (eff μ p)⁻¹ = 32250000 / 234443 ∧ (eff μ p)⁻¹ ∈ Ioo (137.56 : ℝ) 137.57 := by
  set μ := uniformMeasure (-1) 1
  set p := threeLevelQuantileTieBreaker μ (-7 / 10) (1 / 20)
  have hμ := unifCentered_isCenteredFiniteVar.1
  have hp_mem : p ∈ monotoneDesigns :=
    mem_monotoneDesigns_iff.mpr (isMonotoneRandomizedTest_threeLevelQuantileTieBreaker μ _ _)
  have hq1 : μ.quantile ((1 - (-7 / 10 : ℝ)) / 2 - 1 / 20) = 3 / 5 := by
    rw [show (1 - (-7 / 10 : ℝ)) / 2 - 1 / 20 = 4 / 5 by norm_num,
      quantile_uniform_neg_one_one (by norm_num)]
    norm_num
  have hq2 : μ.quantile ((1 - (-7 / 10 : ℝ)) / 2 + 1 / 20) = 4 / 5 := by
    rw [show (1 - (-7 / 10 : ℝ)) / 2 + 1 / 20 = 9 / 10 by norm_num,
      quantile_uniform_neg_one_one (by norm_num)]
    norm_num
  have hp_eq :
      p = fun x ↦ if (4 / 5 : ℝ) ≤ x then 1 else if (3 / 5 : ℝ) < x then 1 / 2 else 0 := by
    ext x; dsimp only [p]; rw [threeLevelQuantileTieBreaker_apply, hq1, hq2]
  obtain ⟨hmz, hmxz, hmx2z⟩ :=
    unif_moments_threeLevelCutoffs (a := 3 / 5) (b := 4 / 5) (by norm_num) (by norm_num)
      (by norm_num)
  have hez : ez μ p = -7 / 10 := by rw [hp_eq, hmz]; norm_num
  have hexz : exz μ p = 1 / 4 := by rw [hp_eq, hmxz]; norm_num
  have hex2z : ex2z μ p = -91 / 750 := by rw [hp_eq, hmx2z]; norm_num
  have hinv : (eff μ p)⁻¹ = 32250000 / 234443 := by
    rw [eff_eq_effOfMoments hμ p, unifCentered_isCenteredFiniteVar.2.2.1, hez, hexz, hex2z,
      effOfMoments_def, detMOfMoments_def]
    norm_num
  exact ⟨hp_mem, hez, hexz, hex2z, hinv, by rw [hinv]; constructor <;> norm_num⟩

/-- Table 2 optimal monotone design (`\label{table:unif_example}`, `rev2.tex:1908,1921-1927`):
at `zBar = -7 / 10, xzBar = 1 / 4`, `pMaxMon =ᵐ twoLevelDesign (1 / 290) 1 (12 / 17)`,
`IMonMax = -59 / 510 ≤ aStar = 35 / 408`, `optEffMon = 15979 / 877200`, and
`(optEffMon)⁻¹ = 877200 / 15979 ∈ (54.89, 54.90)`. -/
theorem unif_table2_monotone :
    let μ := uniformMeasure (-1) 1
    pMaxMon μ (-7 / 10) (1 / 4) =ᵐ[μ] twoLevelDesign (1 / 290) 1 ((12 / 17 : ℝ) : EReal) ∧
      IMonMax μ (-7 / 10) (1 / 4) = -59 / 510 ∧ aStar (-7 / 10) (1 / 4) = 35 / 408 ∧
      IMonMax μ (-7 / 10) (1 / 4) ≤ aStar (-7 / 10) (1 / 4) ∧
      optEffMon μ (-7 / 10) (1 / 4) = 15979 / 877200 ∧
      (optEffMon μ (-7 / 10) (1 / 4))⁻¹ = 877200 / 15979 ∧
      (optEffMon μ (-7 / 10) (1 / 4))⁻¹ ∈ Ioo (54.89 : ℝ) 54.90 := by
  set μ := uniformMeasure (-1) 1
  have hμ := unifCentered_isCenteredFiniteVar.1
  have hq : (-7 / 10, 1 / 4) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨by norm_num, by norm_num, by norm_num,
      by rw [unif_table2_exzMax.1]; norm_num⟩
  obtain ⟨_, _, _, hex2z, hae⟩ := table1_pMaxMon hq
  have hℓ : (1 / 2 : ℝ) * (1 - (-7 / 10 : ℝ) ^ 2 - 2 * (1 / 4)) /
      (1 - (-7 / 10) - 1 / 4) = 1 / 290 := by norm_num
  have ht : 1 - 2 * (1 / 4 : ℝ) / (1 - (-7 / 10)) = 12 / 17 := by norm_num
  rw [hℓ, ht] at hex2z hae
  have hI : IMonMax μ (-7 / 10) (1 / 4) = -59 / 510 := by
    rw [IMonMax_def, ex2z_ae_eq hae.symm, hex2z]; norm_num
  have haS : aStar (-7 / 10) (1 / 4) = 35 / 408 := by rw [aStar_def]; norm_num
  have hle_mm := IMonMin_le_IMonMax hμ hq
  have hopt_x2z : optX2ZEff (-7 / 10) (1 / 4) (IMonMin μ (-7 / 10) (1 / 4))
      (IMonMax μ (-7 / 10) (1 / 4)) = -59 / 510 := by
    rw [optX2ZEff_def]; dsimp only
    split_ifs <;> linarith [hI, haS, hle_mm]
  have heff : optEffMon μ (-7 / 10) (1 / 4) = 15979 / 877200 := by
    rw [optEffMon_def, hopt_x2z, unifCentered_isCenteredFiniteVar.2.2.1, effOfMoments_def,
      detMOfMoments_def]
    norm_num
  have hinv : (optEffMon μ (-7 / 10) (1 / 4))⁻¹ = 877200 / 15979 := by rw [heff]; norm_num
  refine ⟨hae.symm, hI, haS, by linarith, heff, hinv, by rw [hinv]; constructor <;> norm_num⟩

/-- Table 2 optimal unconstrained design (`\label{table:unif_example}`, `rev2.tex:1909,1919`):
at `zBar = -7 / 10, xzBar = 1 / 4`, `IAllMax = -23021 / 204000 ≤ aStar = 35 / 408`,
`optEffAll = 12179327 / 516000000`, and
`(optEffAll)⁻¹ = 516000000 / 12179327 ∈ (42.36, 42.37)`. -/
theorem unif_table2_unconstrained :
    let μ := uniformMeasure (-1) 1
    IAllMax μ (-7 / 10) (1 / 4) = -23021 / 204000 ∧
      IAllMax μ (-7 / 10) (1 / 4) ≤ aStar (-7 / 10) (1 / 4) ∧
      optEffAll μ (-7 / 10) (1 / 4) = 12179327 / 516000000 ∧
      (optEffAll μ (-7 / 10) (1 / 4))⁻¹ = 516000000 / 12179327 ∧
      (optEffAll μ (-7 / 10) (1 / 4))⁻¹ ∈ Ioo (42.36 : ℝ) 42.37 := by
  set μ := uniformMeasure (-1) 1
  have hμ := unifCentered_isCenteredFiniteVar.1
  have hq : (-7 / 10, 1 / 4) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨by norm_num, by norm_num, by norm_num,
      by rw [unif_table2_exzMax.1]; norm_num⟩
  obtain ⟨_, _, _, _, hex2z, hae⟩ := table1_pMaxAll hq
  have ha1 : -(1 / 4 : ℝ) / (1 - (-7 / 10)) - (1 - (-7 / 10)) / 2 = -339 / 340 := by norm_num
  have ha2 : -(1 / 4 : ℝ) / (1 - (-7 / 10)) + (1 - (-7 / 10)) / 2 = 239 / 340 := by norm_num
  rw [ha1, ha2] at hex2z hae
  have hI : IAllMax μ (-7 / 10) (1 / 4) = -23021 / 204000 := by
    rw [IAllMax_def, ex2z_ae_eq hae.symm, hex2z]; norm_num
  have haS : aStar (-7 / 10) (1 / 4) = 35 / 408 := by rw [aStar_def]; norm_num
  have hle_mm := IAllMin_le_IAllMax hμ hq
  have hopt_x2z : optX2ZEff (-7 / 10) (1 / 4) (IAllMin μ (-7 / 10) (1 / 4))
      (IAllMax μ (-7 / 10) (1 / 4)) = -23021 / 204000 := by
    rw [optX2ZEff_def]; dsimp only
    split_ifs <;> linarith [hI, haS, hle_mm]
  have heff : optEffAll μ (-7 / 10) (1 / 4) = 12179327 / 516000000 := by
    rw [optEffAll_def, hopt_x2z, unifCentered_isCenteredFiniteVar.2.2.1, effOfMoments_def,
      detMOfMoments_def]
    norm_num
  have hinv : (optEffAll μ (-7 / 10) (1 / 4))⁻¹ = 516000000 / 12179327 := by rw [heff]; norm_num
  refine ⟨hI, by linarith, heff, hinv, by rw [hinv]; constructor <;> norm_num⟩

/-- Section 5.1 RCT at `zBar = -1 / 2` (`rev2.tex:1953-1955`): `twoLevelDesign (1 / 4) (1 / 4) 0`
is monotone, has `ez = -1 / 2`, `exz = 0`, and `eff = 1 / 4`. -/
theorem unif_half_rct :
    let μ := uniformMeasure (-1) 1
    let p := twoLevelDesign (1 / 4) (1 / 4) 0
    p ∈ monotoneDesigns ∧ ez μ p = -1 / 2 ∧ exz μ p = 0 ∧ eff μ p = 1 / 4 := by
  have hprops := twoLevelDesign_rct_properties unifCentered_isCenteredFiniteVar.1
    (by norm_num : (-1 / 2 : ℝ) ∈ Ioo (-1) 1) 0
  rw [show (1 + (-1 / 2 : ℝ)) / 2 = 1 / 4 by norm_num,
    unifCentered_isCenteredFiniteVar.2.2.1] at hprops
  exact ⟨hprops.1, hprops.2.1, hprops.2.2.1, by linarith [hprops.2.2.2.2]⟩

/-- Section 5.1 monotone domination at `zBar = -1 / 2` (`rev2.tex:1955-1956`):
at `xzBar = 1 / 10`, `optEffMon μ (-1 / 2) (1 / 10) = 1127 / 4050 > 1 / 4`. -/
theorem unif_half_monotone_beats_rct :
    let μ := uniformMeasure (-1) 1
    (-1 / 2, 1 / 10) ∈ feasibleInputSpace μ ∧
      optEffMon μ (-1 / 2) (1 / 10) = 1127 / 4050 ∧
      (1 / 4 : ℝ) < optEffMon μ (-1 / 2) (1 / 10) := by
  set μ := uniformMeasure (-1) 1
  have hμ := unifCentered_isCenteredFiniteVar.1
  have hexz : exzMax μ (-1 / 2) = 3 / 8 := by
    rw [unif_exzMax (by norm_num : (-1 / 2 : ℝ) ∈ Ioo (-1) 1)]; norm_num
  have hq : (-1 / 2, 1 / 10) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by rw [hexz]; norm_num⟩
  obtain ⟨_, _, _, hex2z, hae⟩ := table1_pMaxMon hq
  have hℓ : (1 / 2 : ℝ) * (1 - (-1 / 2 : ℝ) ^ 2 - 2 * (1 / 10)) /
      (1 - (-1 / 2) - 1 / 10) = 11 / 56 := by norm_num
  have ht : 1 - 2 * (1 / 10 : ℝ) / (1 - (-1 / 2)) = 13 / 15 := by norm_num
  rw [hℓ, ht] at hex2z hae
  have hI : IMonMax μ (-1 / 2) (1 / 10) = -49 / 450 := by
    rw [IMonMax_def, ex2z_ae_eq hae.symm, hex2z]; norm_num
  have haS : aStar (-1 / 2) (1 / 10) = 1 / 150 := by rw [aStar_def]; norm_num
  have hle_mm := IMonMin_le_IMonMax hμ hq
  have hopt_x2z : optX2ZEff (-1 / 2) (1 / 10) (IMonMin μ (-1 / 2) (1 / 10))
      (IMonMax μ (-1 / 2) (1 / 10)) = -49 / 450 := by
    rw [optX2ZEff_def]; dsimp only
    split_ifs <;> linarith [hI, haS, hle_mm]
  have heff : optEffMon μ (-1 / 2) (1 / 10) = 1127 / 4050 := by
    rw [optEffMon_def, hopt_x2z, unifCentered_isCenteredFiniteVar.2.2.1, effOfMoments_def,
      detMOfMoments_def]
    norm_num
  exact ⟨hq, heff, by rw [heff]; norm_num⟩

/-- Section 5.1 unconstrained optimum at `zBar = -1 / 2, xzBar = 0` (`rev2.tex:1957-1958`):
`optEffAll μ (-1 / 2) 0 = 1 / 3`. -/
theorem unif_half_unconstrained_zero :
    let μ := uniformMeasure (-1) 1
    IAllMin μ (-1 / 2) 0 = -31 / 96 ∧ IAllMax μ (-1 / 2) 0 = 5 / 96 ∧
      optEffAll μ (-1 / 2) 0 = 1 / 3 := by
  set μ := uniformMeasure (-1) 1
  have hexz : exzMax μ (-1 / 2) = 3 / 8 := by
    rw [unif_exzMax (by norm_num : (-1 / 2 : ℝ) ∈ Ioo (-1) 1)]; norm_num
  have hq : (-1 / 2, 0) ∈ feasibleInputSpace μ :=
    mem_feasibleInputSpace_iff.mpr ⟨by norm_num, by norm_num, le_rfl, by rw [hexz]; norm_num⟩
  obtain ⟨_, _, _, _, hmin_x2z, hae_min⟩ := table1_pMinAll hq
  obtain ⟨_, _, _, _, hmax_x2z, hae_max⟩ := table1_pMaxAll hq
  have hb1 : (0 : ℝ) / (1 + (-1 / 2)) - (1 + (-1 / 2)) / 2 = -1 / 4 := by norm_num
  have hb2 : (0 : ℝ) / (1 + (-1 / 2)) + (1 + (-1 / 2)) / 2 = 1 / 4 := by norm_num
  have ha1 : -(0 : ℝ) / (1 - (-1 / 2)) - (1 - (-1 / 2)) / 2 = -3 / 4 := by norm_num
  have ha2 : -(0 : ℝ) / (1 - (-1 / 2)) + (1 - (-1 / 2)) / 2 = 3 / 4 := by norm_num
  rw [hb1, hb2] at hmin_x2z hae_min
  rw [ha1, ha2] at hmax_x2z hae_max
  have hImin : IAllMin μ (-1 / 2) 0 = -31 / 96 := by
    rw [IAllMin_def, ex2z_ae_eq hae_min.symm, hmin_x2z]; norm_num
  have hImax : IAllMax μ (-1 / 2) 0 = 5 / 96 := by
    rw [IAllMax_def, ex2z_ae_eq hae_max.symm, hmax_x2z]; norm_num
  have haS : aStar (-1 / 2) 0 = 0 := by rw [aStar_def]; norm_num
  have hopt_x2z : optX2ZEff (-1 / 2) 0 (IAllMin μ (-1 / 2) 0) (IAllMax μ (-1 / 2) 0) = 0 := by
    rw [optX2ZEff_def]; dsimp only
    split_ifs <;> linarith [hImin, hImax, haS]
  have heff : optEffAll μ (-1 / 2) 0 = 1 / 3 := by
    rw [optEffAll_def, hopt_x2z, unifCentered_isCenteredFiniteVar.2.2.1, effOfMoments_def,
      detMOfMoments_def]
    norm_num
  exact ⟨hImin, hImax, heff⟩

end UniformExample

/-! ### 4. Section 5.2: Centered Weibull Distribution -/

section CenteredWeibullExample

/-- Mean-centered Weibull distribution (`\label{eq:weibull}`, `rev2.tex:1992-1996`) with shape
`k = 1 / 2` and scale `λ = 1`, shifted by its mean `2`. -/
noncomputable def centeredWeibull : Measure ℝ :=
  (weibullMeasure (1 / 2) 1).map (fun y ↦ y - 2)

theorem centeredWeibull_def :
    centeredWeibull = (weibullMeasure (1 / 2) 1).map (fun y ↦ y - 2) := by rfl

private lemma centeredWeibull_eq_map_affine :
    centeredWeibull = (weibullMeasure (1 / 2) 1).map (fun y : ℝ ↦ (-2 : ℝ) + 1 * y) := by
  rw [centeredWeibull_def]; congr 1; ext y; ring

/-- Closed-form CDF of `centeredWeibull` (`\label{eq:weibull}`, `rev2.tex:1992-1995`). -/
theorem cdf_centeredWeibull (x : ℝ) :
    cdf centeredWeibull x = if x ≤ -2 then 0 else 1 - Real.exp (-√(x + 2)) := by
  have _ : IsProbabilityMeasure (weibullMeasure (1 / 2) 1) :=
    isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  rw [centeredWeibull_eq_map_affine, cdf_map_affine_of_pos (by norm_num : (0 : ℝ) < 1),
    cdf_weibullMeasure_eq (by norm_num) one_pos]
  have hx_eq : (x - -2) / 1 = x + 2 := by ring
  rw [hx_eq]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by linarith : x ≤ -2) h2
  · exact absurd (by linarith : x + 2 ≤ 0) h1
  · rw [div_one, Real.sqrt_eq_rpow]

/-- `centeredWeibull` satisfies Assumption 1 (`IsCenteredFiniteVar`) with mean `0`, second moment
`20`, and variance `20`. -/
theorem centeredWeibull_isCenteredFiniteVar :
    IsCenteredFiniteVar centeredWeibull ∧ (∫ x : ℝ, x ∂centeredWeibull = 0) ∧
      (∫ x : ℝ, x ^ 2 ∂centeredWeibull = 20) ∧ variance id centeredWeibull = 20 := by
  have _ : IsProbabilityMeasure (weibullMeasure (1 / 2) 1) :=
    isProbabilityMeasure_weibullMeasure (by norm_num) one_pos
  have hprob : IsProbabilityMeasure centeredWeibull := by
    rw [centeredWeibull_def]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hmemLp_w : MemLp id 2 (weibullMeasure (1 / 2) 1) :=
    (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (by simpa using integrable_pow_weibullMeasure (1 / 2) 1 2)
  have hmemLp : MemLp id 2 centeredWeibull := by
    rw [centeredWeibull_eq_map_affine]
    exact (memLp_id_map_affine_iff (μ := weibullMeasure (1 / 2) 1) (a := -2) (b := 1)
      one_ne_zero).mpr hmemLp_w
  have hGamma3 : Real.Gamma 3 = 2 := by
    simp [Nat.factorial]
  have hGamma5 : Real.Gamma 5 = 24 := by
    simp [Nat.factorial]
  have hid_w : ∫ y : ℝ, y ∂weibullMeasure (1 / 2) 1 = 2 := by
    rw [integral_id_weibullMeasure (by norm_num) one_pos,
      show (1 : ℝ) + 1 / (1 / 2) = 3 by norm_num, hGamma3, one_mul]
  have hid0 : ∫ x : ℝ, x ∂centeredWeibull = 0 := by
    rw [centeredWeibull_eq_map_affine,
      integral_id_map_affine (hmemLp_w.integrable one_le_two), hid_w]
    norm_num
  have hvar_w : variance id (weibullMeasure (1 / 2) 1) = 20 := by
    rw [variance_id_weibullMeasure (by norm_num) one_pos,
      show (1 : ℝ) + 2 / (1 / 2) = 5 by norm_num, show (1 : ℝ) + 1 / (1 / 2) = 3 by norm_num,
      hGamma5, hGamma3]
    norm_num
  have hvar : variance id centeredWeibull = 20 := by
    rw [centeredWeibull_eq_map_affine, variance_id_map_affine, hvar_w]; norm_num
  have hcfv : IsCenteredFiniteVar centeredWeibull :=
    isCenteredFiniteVar_iff.mpr ⟨hprob, hmemLp, hid0, by rw [hvar]; norm_num⟩
  have hsq : ∫ x : ℝ, x ^ 2 ∂centeredWeibull = 20 := by
    rw [hcfv.integral_sq_eq_variance, hvar]
  exact ⟨hcfv, hid0, hsq, hvar⟩

/-- `centeredWeibull` is atomless (`NullSingletonClass centeredWeibull`). -/
theorem centeredWeibull_noAtoms : NullSingletonClass centeredWeibull := by
  have _ := centeredWeibull_isCenteredFiniteVar.1.isProbabilityMeasure
  have hcont : Continuous (cdf centeredWeibull) := by
    have hfun : cdf centeredWeibull = fun x : ℝ ↦ 1 - Real.exp (-√(max (x + 2) 0)) := by
      ext x; rw [cdf_centeredWeibull]
      split_ifs with h
      · have hmax : max (x + 2) 0 = 0 := max_eq_right (by linarith)
        rw [hmax, Real.sqrt_zero, neg_zero, Real.exp_zero, sub_self]
      · have hmax : max (x + 2) 0 = x + 2 := max_eq_left (by linarith)
        rw [hmax]
    rw [hfun]; fun_prop
  exact ⟨fun x ↦ (Measure.continuousAt_cdf_iff centeredWeibull x).mp hcont.continuousAt⟩

/-- Positive derivative of `cdf centeredWeibull` on `Ioi (-2)`. -/
theorem hasDerivAt_cdf_centeredWeibull {x : ℝ} (hx : x ∈ Ioi (-2 : ℝ)) :
    let f := Real.exp (-√(x + 2)) / (2 * √(x + 2))
    0 < f ∧ HasDerivAt (cdf centeredWeibull) f x := by
  have hx2 : 0 < x + 2 := by linarith [mem_Ioi.mp hx]
  have hf_pos : 0 < Real.exp (-√(x + 2)) / (2 * √(x + 2)) := by positivity
  have h1 : HasDerivAt (fun y : ℝ ↦ y + 2) 1 x := (hasDerivAt_id x).add_const 2
  have h2 : HasDerivAt (fun y : ℝ ↦ √(y + 2)) (1 / (2 * √(x + 2))) x := by
    simpa using HasDerivAt.sqrt h1 hx2.ne'
  have h3 : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-√(y + 2)))
      (Real.exp (-√(x + 2)) / (2 * √(x + 2))) x := by
    have hexp : HasDerivAt (fun y : ℝ ↦ 1 - Real.exp (-√(y + 2)))
        (-(Real.exp (-√(x + 2)) * -(1 / (2 * √(x + 2))))) x :=
      h2.neg.exp.const_sub 1
    refine hexp.congr_deriv ?_
    ring
  refine ⟨hf_pos, h3.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
  rw [cdf_centeredWeibull, ite_eq_right (not_le.mpr (mem_Ioi.mp hy))]

/-- Under `centeredWeibull`, the RCT is inadmissible among monotone designs for every
`zBar ∈ (-1, 0)` (`rev2.tex:1998-2002`). -/
theorem centeredWeibull_inadmissible_zBar_neg {zBar : ℝ} (hz : zBar ∈ Ioo (-1 : ℝ) 0) :
    let θ := (1 + zBar) / 2
    let p₁ := twoLevelDesign θ θ 0
    ∃ p₂ ∈ monotoneDesigns, ez centeredWeibull p₂ = zBar ∧
      eff centeredWeibull p₁ < eff centeredWeibull p₂ ∧ 0 < exz centeredWeibull p₂ := by
  have hμ := centeredWeibull_isCenteredFiniteVar.1
  have _ := centeredWeibull_noAtoms
  have htail := tail_condition_of_unbounded hμ (t₀ := 5) (by norm_num)
    (by rw [centeredWeibull_isCenteredFiniteVar.2.2.1]; norm_num) fun t ↦ by
      rw [cdf_centeredWeibull]; split_ifs <;> linarith [Real.exp_pos (-√(t + 2))]
  dsimp only
  rw [twoLevelDesign_const]
  exact exists_monotone_dominating_rct_neg_of_tail hμ hz htail

private lemma centeredWeibull_ae_gt_neg_two : ∀ᵐ x ∂centeredWeibull, (-2 : ℝ) < x := by
  rw [ae_iff, show {x : ℝ | ¬(-2 : ℝ) < x} = Iic (-2) by ext x; simp,
    centeredWeibull_def, Measure.map_apply (by fun_prop) measurableSet_Iic]
  refine measure_mono_null (fun y hy ↦ ?_) (weibullMeasure_Iic_zero (1 / 2) 1)
  simp only [mem_preimage, mem_Iic] at hy ⊢; linarith

private lemma centeredWeibull_integral_Ici_sq_sub_twenty_nonneg (t : ℝ) :
    0 ≤ ∫ x in Ici t, (x ^ 2 - 20) ∂centeredWeibull := by
  have hμ := centeredWeibull_isCenteredFiniteVar.1
  have _ := hμ.isProbabilityMeasure
  have _ := centeredWeibull_noAtoms
  have hHint : Integrable (fun x : ℝ ↦ x ^ 2 - 20) centeredWeibull :=
    hμ.integrable_sq.sub (integrable_const 20)
  have hH0 : ∫ x : ℝ, (x ^ 2 - 20) ∂centeredWeibull = 0 := by
    rw [integral_sub hμ.integrable_sq (integrable_const 20),
      centeredWeibull_isCenteredFiniteVar.2.2.1, integral_const, probReal_univ,
      smul_eq_mul, one_mul, sub_self]
  rcases le_or_gt t (-2) with ht | ht
  · have hset : Ici t =ᵐ[centeredWeibull] univ := by
      filter_upwards [centeredWeibull_ae_gt_neg_two] with x hx
      exact ⟨fun _ ↦ mem_univ x, fun _ ↦ mem_Ici.mpr (ht.trans hx.le)⟩
    rw [setIntegral_congr_set hset, setIntegral_univ, hH0]
  · let H : ℝ → ℝ := fun r ↦ ∫ x in Ici r, (x ^ 2 - 20) ∂centeredWeibull
    let g : ℝ → ℝ := fun u ↦ (u ^ 4 + 4 * u ^ 3 + 8 * u ^ 2 + 16 * u) * Real.exp (-u)
    let G : ℝ → ℝ := fun r ↦ g √(r + 2)
    have hH_eq (r : ℝ) :
        H r = (∫ x in Ici r, x ^ 2 ∂centeredWeibull) - 20 * (1 - cdf centeredWeibull r) := by
      have hIci : centeredWeibull.real (Ici r) = 1 - cdf centeredWeibull r := by
        rw [measureReal_congr (Ioi_ae_eq_Ici (μ := centeredWeibull)).symm,
          Measure.measureReal_Ioi_eq_one_sub_cdf]
      dsimp [H]
      rw [integral_sub hμ.integrable_sq.integrableOn (integrable_const 20).integrableOn,
        setIntegral_const, smul_eq_mul, hIci]; ring
    have hderivH {r : ℝ} (hr : r ∈ Ioi (-2 : ℝ)) :
        HasDerivAt H (-(r ^ 2 - 20) * (Real.exp (-√(r + 2)) / (2 * √(r + 2)))) r := by
      rw [show H = fun y ↦
          (∫ x in Ici y, x ^ 2 ∂centeredWeibull) - 20 * (1 - cdf centeredWeibull y) from
        funext hH_eq]
      have hcdf := (hasDerivAt_cdf_centeredWeibull hr).2
      exact ((hasDerivAt_integral_Ici_sq hμ.integrable_sq hcdf).sub
        ((hcdf.const_sub 1).const_mul 20)).congr_deriv (by ring)
    have hderivG {r : ℝ} (hr : r ∈ Ioi (-2 : ℝ)) :
        HasDerivAt G (-(r ^ 2 - 20) * (Real.exp (-√(r + 2)) / (2 * √(r + 2)))) r := by
      have hr2 : 0 < r + 2 := by linarith [mem_Ioi.mp hr]
      set s := √(r + 2)
      have hs2 : s ^ 2 = r + 2 := Real.sq_sqrt hr2.le
      have hs4 : s ^ 4 = (r + 2) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs2]
      have hg : HasDerivAt g ((-s ^ 4 + 4 * s ^ 2 + 16) * Real.exp (-s)) s := by
        have hpoly : HasDerivAt (fun u : ℝ ↦ u ^ 4 + 4 * u ^ 3 + 8 * u ^ 2 + 16 * u)
            (4 * s ^ 3 + 12 * s ^ 2 + 16 * s + 16) s :=
          ((((hasDerivAt_pow 4 s).fun_add ((hasDerivAt_pow 3 s).const_mul 4)).fun_add
            ((hasDerivAt_pow 2 s).const_mul 8)).fun_add
            ((hasDerivAt_id' s).const_mul 16)).congr_deriv (by norm_num; ring)
        exact (hpoly.fun_mul (hasDerivAt_id' s).fun_neg.exp).congr_deriv (by ring)
      have hrt : HasDerivAt (fun y : ℝ ↦ √(y + 2)) (1 / (2 * s)) r := by
        simpa using HasDerivAt.sqrt ((hasDerivAt_id r).add_const 2) hr2.ne'
      refine (hg.scomp r hrt).congr_deriv ?_
      rw [hs4, hs2]; ring
    have hdiff_const {R : ℝ} (hR : t < R) : H R - G R = H t - G t := by
      have hD : ∀ x ∈ Icc t R, HasDerivAt (fun y ↦ H y - G y) 0 x := fun x hx ↦ by
        have hx_gt : x ∈ Ioi (-2 : ℝ) := mem_Ioi.mpr (lt_of_lt_of_le ht hx.1)
        exact ((hderivH hx_gt).sub (hderivG hx_gt)).congr_deriv (sub_self _)
      obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun y ↦ H y - G y) (fun _ ↦ 0)
        hR (fun x hx ↦ (hD x hx).continuousAt.continuousWithinAt)
        fun x hx ↦ hD x (Ioo_subset_Icc_self hx)
      rcases div_eq_zero_iff.mp hslope.symm with h0 | h0
      · linarith
      · exact absurd h0 (sub_ne_zero.mpr hR.ne')
    have hH_neg (r : ℝ) : H r = -∫ x in Iic r, (x ^ 2 - 20) ∂centeredWeibull := by
      have hsum := setIntegral_union (Iic_disjoint_Ioi (le_refl r)) measurableSet_Ioi
        hHint.integrableOn hHint.integrableOn
      rw [Iic_union_Ioi, setIntegral_univ, hH0,
        ← setIntegral_congr_set (Ioi_ae_eq_Ici (μ := centeredWeibull)).symm] at hsum
      dsimp [H]; linarith
    have hH_lim : Tendsto H atTop (𝓝 0) := by
      rw [show H = fun r ↦ -∫ x in Iic r, (x ^ 2 - 20) ∂centeredWeibull from funext hH_neg]
      simpa only [hH0, neg_zero] using (tendsto_integral_Iic_atTop hHint).neg
    have hs_lim : Tendsto (fun r : ℝ ↦ √(r + 2)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 b ^ 2, fun r hr ↦
        (le_max_right 0 b).trans ((Real.sqrt_sq (le_max_left 0 b)).symm.le.trans
          (Real.sqrt_le_sqrt (by linarith)))⟩
    have hG_lim : Tendsto G atTop (𝓝 0) := by
      have hk (k : ℕ) :
          Tendsto (fun r : ℝ ↦ √(r + 2) ^ k * Real.exp (-√(r + 2))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hs_lim
      rw [show G = fun r ↦ √(r + 2) ^ 4 * Real.exp (-√(r + 2)) +
          4 * (√(r + 2) ^ 3 * Real.exp (-√(r + 2))) +
          8 * (√(r + 2) ^ 2 * Real.exp (-√(r + 2))) +
          16 * (√(r + 2) ^ 1 * Real.exp (-√(r + 2))) by ext r; dsimp [G, g]; ring]
      simpa only [mul_zero, add_zero] using
        (((hk 4).add ((hk 3).const_mul 4)).add ((hk 2).const_mul 8)).add ((hk 1).const_mul 16)
    have hconst_lim : Tendsto (fun R ↦ H R - G R) atTop (𝓝 (H t - G t)) :=
      tendsto_const_nhds.congr' (eventually_gt_atTop t |>.mono fun R hR ↦ (hdiff_const hR).symm)
    have hHG_eq : H t - G t = 0 :=
      tendsto_nhds_unique hconst_lim (by simpa only [sub_zero] using hH_lim.sub hG_lim)
    have hG_nn : 0 ≤ G t := mul_nonneg (by positivity) (Real.exp_pos _).le
    change 0 ≤ H t; linarith

private lemma centeredWeibull_ex2z_ge_twenty_mul_ez {p : ℝ → ℝ} (hp : p ∈ monotoneDesigns) :
    20 * ez centeredWeibull p ≤ ex2z centeredWeibull p := by
  let μ := centeredWeibull
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμ := centeredWeibull_isCenteredFiniteVar.1
  have _ := hμ.isProbabilityMeasure
  have _ := centeredWeibull_noAtoms
  have hν : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hpM := mem_monotoneDesigns_iff.mp hp
  have hpR := hpM.isRandomizedTest
  have hp_rep (x : ℝ) : p x = ∫ u, (if u ≤ p x then (1 : ℝ) else 0) ∂ν := by
    have hinter : Iic (p x) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (p x) := by
      ext u; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (hpR.le_one x)⟩⟩
    rw [show (fun u : ℝ ↦ if u ≤ p x then (1 : ℝ) else 0) =
        (Iic (p x)).indicator (fun _ ↦ (1 : ℝ)) by ext u; simp [Set.indicator_apply],
      integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, hinter,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (hpR.nonneg x)]
  let F : ℝ → ℝ → ℝ := fun x u ↦ (x ^ 2 - 20) * (if u ≤ p x then (1 : ℝ) else 0)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν) := by
    have hset : MeasurableSet {z : ℝ × ℝ | z.2 ≤ p z.1} := by
      have hm : Measurable (fun z : ℝ × ℝ ↦ p z.1 - z.2) :=
        (hpR.measurable.comp measurable_fst).sub measurable_snd
      exact (hm (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))).congr
        (by ext z; simp [sub_nonneg])
    exact (((measurable_fst.pow_const 2).sub measurable_const).mul
      (measurable_const.ite hset measurable_const)).aestronglyMeasurable
  have hHint : Integrable (fun x : ℝ ↦ x ^ 2 - 20) μ :=
    hμ.integrable_sq.sub (integrable_const 20)
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine (hHint.comp_fst ν).mono hF_meas (Eventually.of_forall fun z ↦ ?_)
    dsimp [Function.uncurry, F]; rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> norm_num)
  have hswap := integral_integral_swap hF_int
  have hlhs : ∫ x, ∫ u, F x u ∂ν ∂μ = ∫ x, (x ^ 2 - 20) * p x ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp [F]; rw [integral_const_mul, ← hp_rep x]
  have hrhs_nn : 0 ≤ ∫ u, ∫ x, F x u ∂μ ∂ν := by
    refine integral_nonneg_of_ae (Eventually.of_forall fun u ↦ ?_)
    change 0 ≤ ∫ x, F x u ∂μ
    let S : Set ℝ := {x : ℝ | u ≤ p x}
    by_cases hSne : S.Nonempty
    · by_cases hBdd : BddBelow S
      · set t := sInf S
        have hae : (fun x ↦ F x u) =ᵐ[μ] (Ici t).indicator (fun x ↦ x ^ 2 - 20) := by
          have hne : ∀ᵐ x ∂μ, x ≠ t := by rw [ae_iff]; simp [measure_singleton]
          filter_upwards [hne] with x hxt
          dsimp [F]
          rcases lt_or_gt_of_ne hxt with hlt | hgt
          · have hnot : ¬u ≤ p x := fun hx ↦ hlt.not_ge (csInf_le hBdd hx)
            rw [ite_eq_right hnot, mul_zero,
              Set.indicator_of_notMem (mem_Ici.not.mpr hlt.not_ge)]
          · obtain ⟨y, hyS, hyt⟩ := (csInf_lt_iff hBdd hSne).mp hgt
            have hyx : u ≤ p x := hyS.trans (hpM.monotone hyt.le)
            rw [ite_eq_left hyx, mul_one, Set.indicator_of_mem (mem_Ici.mpr hgt.le)]
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ici]
        exact centeredWeibull_integral_Ici_sq_sub_twenty_nonneg t
      · have hS_all : ∀ x : ℝ, u ≤ p x := fun x ↦ by
          by_contra hx
          exact hBdd ⟨x, fun y hy ↦ not_lt.mp fun hyx ↦ hx (hy.trans (hpM.monotone hyx.le))⟩
        have heq : (fun x ↦ F x u) = fun x ↦ x ^ 2 - 20 := by
          ext x; dsimp [F]; rw [ite_eq_left (hS_all x), mul_one]
        rw [heq, integral_sub hμ.integrable_sq (integrable_const 20),
          centeredWeibull_isCenteredFiniteVar.2.2.1, integral_const, probReal_univ,
          smul_eq_mul, one_mul, sub_self]
    · rw [not_nonempty_iff_eq_empty] at hSne
      have heq : (fun x ↦ F x u) = fun _ ↦ 0 := by
        ext x; dsimp [F]
        have hnot : ¬u ≤ p x := fun hx ↦ by
          have hmem : x ∈ S := hx
          rw [hSne] at hmem; exact hmem
        rw [ite_eq_right hnot, mul_zero]
      rw [heq, integral_zero]
  have hmul_nn : 0 ≤ ∫ x, (x ^ 2 - 20) * p x ∂μ := by linarith
  have hrew : (fun x : ℝ ↦ (x ^ 2 - 20) * p x) = fun x ↦ x ^ 2 * p x - 20 * p x := by
    ext x; ring
  rw [hrew, integral_sub (ex2z_integrable hμ hpR) ((hpR.integrable μ).const_mul 20),
    integral_const_mul] at hmul_nn
  rw [ex2z_def, ez_def, centeredWeibull_isCenteredFiniteVar.2.2.1]; linarith

/-- **Counterexample refuting §5.2 (`rev2.tex:1998-2002`) for `zBar ∈ (0, 1)`**: under
`centeredWeibull`, every monotone design `p₂` with `ez centeredWeibull p₂ = zBar` and
`0 < exz centeredWeibull p₂` has strictly lower efficiency than the constant RCT
`twoLevelDesign ((1 + zBar) / 2) ((1 + zBar) / 2) 0`. -/
theorem centeredWeibull_rct_admissible_zBar_pos {zBar : ℝ} (hz : zBar ∈ Ioo (0 : ℝ) 1) :
    let θ := (1 + zBar) / 2
    let p₁ := twoLevelDesign θ θ 0
    (∀ p₂ ∈ monotoneDesigns, ez centeredWeibull p₂ = zBar → 0 < exz centeredWeibull p₂ →
      eff centeredWeibull p₂ < eff centeredWeibull p₁) ∧
    ¬ ∃ p₂ ∈ monotoneDesigns, ez centeredWeibull p₂ = zBar ∧
      eff centeredWeibull p₁ < eff centeredWeibull p₂ ∧ 0 < exz centeredWeibull p₂ := by
  dsimp only
  have hstrict : ∀ p₂ ∈ monotoneDesigns, ez centeredWeibull p₂ = zBar →
      0 < exz centeredWeibull p₂ →
      eff centeredWeibull p₂ <
        eff centeredWeibull (twoLevelDesign ((1 + zBar) / 2) ((1 + zBar) / 2) 0) := by
    intro p₂ hp₂ hp₂_z hw_pos
    set μ := centeredWeibull
    have hμ := centeredWeibull_isCenteredFiniteVar.1
    have _ := centeredWeibull_noAtoms
    have hz_full : zBar ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2⟩
    have hw_max : exz μ p₂ ≤ exzMax μ zBar :=
      (exz_le_exzMax hμ ⟨hz_full.1.le, hz_full.2.le⟩
        (monotoneDesigns_subset_allDesigns hp₂) hp₂_z).1
    have hq : (zBar, exz μ p₂) ∈ feasibleInputSpace μ :=
      mem_feasibleInputSpace_iff.mpr ⟨hz_full.1, hz_full.2, hw_pos.le, hw_max⟩
    have hm00 : 0 < 1 - zBar ^ 2 - exz μ p₂ ^ 2 / 20 := by
      simpa only [centeredWeibull_isCenteredFiniteVar.2.2.1] using
        schurM_00_pos_of_noAtoms hμ hq
    set w := exz μ p₂
    set d := ex2z μ p₂ - 20 * zBar
    have hd_nn : 0 ≤ d := by
      have hge := centeredWeibull_ex2z_ge_twenty_mul_ez hp₂
      rw [hp₂_z] at hge; dsimp [d]; linarith
    have heff1 : eff μ (twoLevelDesign ((1 + zBar) / 2) ((1 + zBar) / 2) 0) =
        20 * (1 - zBar ^ 2) := by
      have h := (twoLevelDesign_rct_properties hμ hz_full 0).2.2.2.2
      rwa [centeredWeibull_isCenteredFiniteVar.2.2.1] at h
    have heff2 : eff μ p₂ =
        detMOfMoments 20 zBar w (20 * zBar + d) / (1 - zBar ^ 2 - w ^ 2 / 20) := by
      rw [eff_eq_effOfMoments hμ p₂, centeredWeibull_isCenteredFiniteVar.2.2.1, hp₂_z,
        show 20 * zBar + d = ex2z μ p₂ by dsimp [d]; ring, effOfMoments_def]
    have hdiff_id : (1 - zBar ^ 2 - w ^ 2 / 20) *
        (eff μ (twoLevelDesign ((1 + zBar) / 2) ((1 + zBar) / 2) 0) - eff μ p₂) =
        ((1 - zBar ^ 2) / 20) * d ^ 2 + 2 * zBar * d * (1 - zBar ^ 2 + w ^ 2 / 20) +
          w ^ 2 * (1 + 3 * zBar ^ 2 - w ^ 2 / 20) := by
      rw [heff1, heff2, mul_sub, mul_div_cancel₀ _ hm00.ne', detMOfMoments_def]; ring
    have h1z : 0 < 1 - zBar ^ 2 := by nlinarith [hz.1, hz.2]
    have hterm1 : 0 ≤ ((1 - zBar ^ 2) / 20) * d ^ 2 := by positivity
    have hterm2 : 0 ≤ 2 * zBar * d * (1 - zBar ^ 2 + w ^ 2 / 20) := by
      have hz0 : 0 ≤ zBar := hz.1.le
      have hpos : 0 ≤ 1 - zBar ^ 2 + w ^ 2 / 20 := by positivity
      positivity
    have hterm3 : 0 < w ^ 2 * (1 + 3 * zBar ^ 2 - w ^ 2 / 20) :=
      mul_pos (sq_pos_of_pos hw_pos) (by linarith [sq_pos_of_pos hz.1])
    have hprod_pos : 0 < (1 - zBar ^ 2 - w ^ 2 / 20) *
        (eff μ (twoLevelDesign ((1 + zBar) / 2) ((1 + zBar) / 2) 0) - eff μ p₂) := by
      rw [hdiff_id]; linarith
    linarith [pos_of_mul_pos_right hprod_pos hm00.le]
  exact ⟨hstrict, fun ⟨p₂, hp₂, hp₂_z, hlt, hw⟩ ↦ (hstrict p₂ hp₂ hp₂_z hw).not_gt hlt⟩

end CenteredWeibullExample

/-! ### 5. Intended-Domain Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity witness on `gaussianReal 0 1`: simultaneously satisfies
`IsCenteredFiniteVar`, finite third absolute moment, `IsSymmetricPositiveDensity` on `Set.univ`,
and unbounded support, so Theorems 1, 2, 3, and 4 are jointly inhabited on `gaussianReal 0 1`. -/
theorem gaussian_nonvacuity_witness :
    IsCenteredFiniteVar (gaussianReal 0 1) ∧
      Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 1) ∧
      IsSymmetricPositiveDensity (gaussianReal 0 1) (gaussianPDFReal 0 1) Set.univ ∧
      ¬ BddAbove (Set.univ : Set ℝ) ∧
      (∀ {Ψ : Matrix (Fin 4) (Fin 4) ℝ → ℝ}, Continuous Ψ →
        ∀ {zBar xzBar : ℝ}, (zBar, xzBar) ∈ feasibleInputSpace (gaussianReal 0 1) →
          (∃ pOpt ∈ allDesigns, IsOptimalDesign (gaussianReal 0 1) allDesigns Ψ zBar xzBar pOpt ∧
            IsThreeRootAltForm (gaussianReal 0 1) pOpt) ∧
          (∃ pMon ∈ monotoneDesigns,
            IsOptimalDesign (gaussianReal 0 1) monotoneDesigns Ψ zBar xzBar pMon ∧
            IsMonotoneTwoLevelAeForm (gaussianReal 0 1) pMon)) ∧
      (∀ {zBar : ℝ}, zBar ∈ Ioo (-1 : ℝ) 1 →
        StrictAntiOn (optEffAll (gaussianReal 0 1) zBar)
          (Icc 0 (exzMax (gaussianReal 0 1) zBar))) ∧
      (∀ {zBar : ℝ}, zBar ∈ Ioo (-1 : ℝ) 1 → zBar ≠ 0 →
        let θ := (1 + zBar) / 2
        ∃ p₂ ∈ monotoneDesigns, ez (gaussianReal 0 1) p₂ = zBar ∧
          eff (gaussianReal 0 1) (twoLevelDesign θ θ 0) < eff (gaussianReal 0 1) p₂ ∧
          0 < exz (gaussianReal 0 1) p₂) := by
  have hcfv := isCenteredFiniteVar_gaussianReal_zero_one
  have h3 : Integrable (fun x : ℝ ↦ |x| ^ 3) (gaussianReal 0 1) := by
    have hmlp := (memLp_id_gaussianReal 3 (μ := 0) (v := 1)).integrable_norm_pow
      (by norm_num : (3 : ℕ) ≠ 0)
    simpa [Real.norm_eq_abs] using hmlp
  have hspd : IsSymmetricPositiveDensity (gaussianReal 0 1) (gaussianPDFReal 0 1) Set.univ := by
    refine isSymmetricPositiveDensity_iff.mpr
      ⟨hcfv, isOpen_univ, convex_univ, ?_, ?_, ?_, ?_⟩
    · intro x _
      refine ⟨?_, hasDerivAt_cdf_gaussianReal 0 one_ne_zero x⟩
      rw [gaussianPDFReal_zero_one]; positivity
    · exact integrableOn_univ.mpr (integrable_gaussianPDFReal 0 1)
    · rw [setIntegral_univ]; exact integral_gaussianPDFReal_eq_one 0 one_ne_zero
    · intro x _
      have hneg := cdf_gaussianReal_zero_one_neg (-x)
      rw [neg_neg] at hneg
      exact hneg
  refine ⟨hcfv, h3, hspd, not_bddAbove_univ, ?_, ?_, ?_⟩
  · intro Ψ hΨ zBar xzBar hq
    obtain ⟨p1, hp1_mem, hp1_opt, hp1_form, _⟩ := thm_alt_pmax_pmin hcfv h3 hΨ hq
    obtain ⟨p2, hp2_mem, hp2_opt, hp2_form⟩ :=
      exists_isOptimalDesign_monotone_twoLevelAeForm hcfv h3 hq hΨ
    exact ⟨⟨p1, hp1_mem, hp1_opt, hp1_form⟩, ⟨p2, hp2_mem, hp2_opt, hp2_form⟩⟩
  · intro zBar hz
    exact strictAntiOn_optEffAll hspd hz
  · intro zBar hz hz0
    exact exists_monotone_dominating_rct_of_symmetricPositiveDensity hspd hz hz0

/-- Concrete finite-dimensional asymmetric empirical witness `x = ![-3, -1, 0, 4]` with
`pBar = 1 / 4`, `xpBar = 1 / 2`, instantiating `discrete_pMaxMon_monotone_threshold_corollary`
together with strict interior threshold separation `0 < ℓ < ε`. -/
theorem discrete_empirical_witness :
    let x : Fin 4 → ℝ := ![-3, -1, 0, 4]
    let μ := (DiscreteDesign.empiricalFin (by norm_num : 0 < 4) x).toMeasure
    IsCenteredFiniteVar μ ∧ ∃ pVec ∈ finiteMonotoneDesigns 4,
      IsFiniteOptimalDesign x (finiteMonotoneDesigns 4) (fun A ↦ A 1 3) (1 / 4) (1 / 2) pVec ∧
      ∃ t ∈ Set.range x, ∃ ℓ ε : ℝ, 0 < ℓ ∧ ℓ < ε ∧ ε ≤ 1 ∧
        (∀ i : Fin 4, pVec i = discreteUpperDesign ℓ ε t (x i)) ∧
        (∃ i : Fin 4, x i < t) := by
  let x : Fin 4 → ℝ := ![-3, -1, 0, 4]
  let μ := (DiscreteDesign.empiricalFin (by norm_num : 0 < 4) x).toMeasure
  have hx0 : ∑ i : Fin 4, x i = 0 := by
    simp [x, Fin.sum_univ_four]; norm_num
  have hx_mono : Monotone x := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [x]; norm_num)
  have hvar : 0 < ∑ i : Fin 4, x i ^ 2 := by
    simp [x, Fin.sum_univ_four]; norm_num
  have hpBar : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hxp_lo : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) := by norm_num
  have hint_eq (g : ℝ → ℝ) : ∫ y, g y ∂μ = (4 : ℝ)⁻¹ * ∑ i : Fin 4, g (x i) := by
    have h := ez_empiricalFin (by norm_num : 0 < 4) x g
    rw [ez_def] at h
    linarith
  have hae_bd : ∀ᵐ y ∂μ, ‖y‖ ≤ (4 : ℝ) := by
    rw [ae_iff, DiscreteDesign.toMeasure_apply_eq, ENNReal.ofReal_eq_zero,
      DiscreteDesign.mass_def]
    refine Finset.sum_nonpos fun y hy ↦ ?_
    rw [DiscreteDesign.empiricalFin_support] at hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    have hle : ‖x i‖ ≤ (4 : ℝ) := by
      fin_cases i <;> simp [x]; norm_num
    rw [ite_eq_right (fun h ↦ h hle)]
  have hid0 : ∫ y : ℝ, y ∂μ = 0 := by
    rw [show (fun y : ℝ ↦ y) = id from rfl, hint_eq id, Fin.sum_univ_four]
    simp [x]; norm_num
  have hμ_cfv : IsCenteredFiniteVar μ := by
    refine isCenteredFiniteVar_iff.mpr ⟨inferInstance,
      MemLp.of_bound measurable_id.aestronglyMeasurable 4 hae_bd, hid0, ?_⟩
    rw [variance_of_integral_eq_zero measurable_id.aemeasurable hid0,
      show (fun ω : ℝ ↦ id ω ^ 2) = fun y ↦ y ^ 2 from rfl,
      hint_eq (fun y ↦ y ^ 2), Fin.sum_univ_four]
    simp [x]; norm_num
  have hexz_ge2 : (2 : ℝ) ≤ exzMax μ (2 * (1 / 4 : ℝ) - 1) := by
    let q : ℝ → ℝ := twoLevelDesign 0 1 ((2 : ℝ) : EReal)
    have hq_mem : q ∈ allDesigns := mem_allDesigns_iff.mpr
      (isRandomizedTest_twoLevelDesign ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ _)
    have hq0 : q (-3) = 0 := by dsimp [q]; rw [twoLevelDesign_coe, ite_eq_left (by norm_num)]
    have hq1 : q (-1) = 0 := by dsimp [q]; rw [twoLevelDesign_coe, ite_eq_left (by norm_num)]
    have hq2 : q 0 = 0 := by dsimp [q]; rw [twoLevelDesign_coe, ite_eq_left (by norm_num)]
    have hq3 : q 4 = 1 := by dsimp [q]; rw [twoLevelDesign_coe, ite_eq_right (by norm_num)]
    have hq_ez : ez μ q = 2 * (1 / 4 : ℝ) - 1 := by
      rw [ez_empiricalFin (by norm_num : 0 < 4) x q, Fin.sum_univ_four]
      change 2 * ((4 : ℝ)⁻¹ * (q (-3) + q (-1) + q 0 + q 4)) - 1 = 2 * (1 / 4 : ℝ) - 1
      rw [hq0, hq1, hq2, hq3]; norm_num
    have hq_exz : exz μ q = 2 := by
      rw [exz_empiricalFin (by norm_num : 0 < 4) hx0 q, Fin.sum_univ_four]
      change 2 * ((4 : ℝ)⁻¹ * ((-3) * q (-3) + (-1) * q (-1) + 0 * q 0 + 4 * q 4)) = 2
      rw [hq0, hq1, hq2, hq3]; norm_num
    conv_lhs => rw [← hq_exz]
    exact (exz_le_exzMax hμ_cfv (by norm_num) hq_mem hq_ez).1
  obtain ⟨hμ, pVec, hpVec_mem, hpVec_opt, t, ht_mem, ℓ, ε, hℓ, hℓε, hε, hae, hstrict⟩ :=
    discrete_pMaxMon_monotone_threshold_corollary (by norm_num : 0 < 4) hx0 hx_mono hvar
      hpBar hxp_lo (by linarith)
  obtain ⟨hℓ_pos, hℓε_lt, hbelow⟩ := hstrict (by norm_num) (by linarith)
  exact ⟨hμ, pVec, hpVec_mem, hpVec_opt, t, ht_mem, ℓ, ε, hℓ_pos, hℓε_lt, hε, hae, hbelow⟩

end NonVacuityWitnesses

end Papers.arxiv_2202_12511
