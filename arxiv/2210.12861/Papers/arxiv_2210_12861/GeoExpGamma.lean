module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Huber, "Tight relative estimation in
   the mean of Bernoulli random variables", arXiv:2210.12861 (v1),
   https://arxiv.org/abs/2210.12861. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2210_12861.Defs

import Mathlib.Probability.CDF
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Geometric–Exponential Sum, Shifted Moments, and GBAS Properties

Formalizes the Section 1 distributional identities, moments of shifted geometric and negative
binomial laws, geometric–exponential sum identity, and `GBAS` estimator properties in Mark Huber,
*Tight relative estimation in the mean of Bernoulli random variables* (`arXiv:2210.12861v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2210.12861».memLp_id_map_cast_shiftedNegBinMeasure`,
  `Papers.«arxiv-2210.12861».integral_id_map_cast_shiftedNegBinMeasure`,
  `Papers.«arxiv-2210.12861».variance_id_map_cast_shiftedNegBinMeasure`,
  `Papers.«arxiv-2210.12861».integral_id_map_cast_shiftedGeoMeasure`,
  `Papers.«arxiv-2210.12861».variance_id_map_cast_shiftedGeoMeasure`: finite second moment,
  mean `k / p` (resp. `p⁻¹`), and variance `k * (1 - p) / p ^ 2` (resp. `(1 - p) / p ^ 2`) for
  1-based negative binomial and geometric distributions.
* `Papers.«arxiv-2210.12861».hasLaw_sum_iid_shiftedGeoMeasure`: sum of `k` iid 1-based geometric
  variables has law `shiftedNegBinMeasure k p`.
* `Papers.«arxiv-2210.12861».expMeasure_eq_gammaMeasure_one`: identification of `expMeasure r`
  with `gammaMeasure 1 r`.
* `Papers.«arxiv-2210.12861».hasLaw_sum_iid_expMeasure`: sum of `k` iid `Exp(p)` variables has
  law `Gamma(k, p)`.
* `Papers.«arxiv-2210.12861».hasLaw_geometricSum_expMeasure` and
  `Papers.«arxiv-2210.12861».exists_geometricSum_witness`: if `G ~ Geo(p)` and `A_1, A_2, ...`
  are iid `Exp(1)` independent of `G`, then `∑_{i < G} A_i ~ Exp(p)`, together with its product
  probability space non-vacuity witness.
* `Papers.«arxiv-2210.12861».integral_gbasEstimator_eq`: unbiasedness `𝔼[p̂_GBAS] = p` for `k ≥ 2`.
* `Papers.«arxiv-2210.12861».hasLaw_gbasRatio_gammaMeasure`: scale-free distribution
  `p / p̂_GBAS ~ Gamma(k, k - 1)`.
* `Papers.«arxiv-2210.12861».gbasRelativeErrorProb_eq_compl_Icc`,
  `Papers.«arxiv-2210.12861».gbas_isRas`,
  `Papers.«arxiv-2210.12861».gbasRelativeErrorProb_le_chebyshev`,
  `Papers.«arxiv-2210.12861».exists_gbasSampleSize`,
  `Papers.«arxiv-2210.12861».gbasSampleSize_spec`,
  `Papers.«arxiv-2210.12861».gbasSampleSize_isRas`: interval complement characterization,
  `(ε, δ)`-ras guarantee, Chebyshev tail bound, and sample size `gbasSampleSize` specification for
  `GBAS`.

## Source correspondence

* Section 1 (`arXiv:2210.12861v1`, eqs. (1)–(4)): `memLp_id_map_cast_shiftedNegBinMeasure`,
  `integral_id_map_cast_shiftedNegBinMeasure`, `variance_id_map_cast_shiftedNegBinMeasure`,
  `integral_id_map_cast_shiftedGeoMeasure`, `variance_id_map_cast_shiftedGeoMeasure`,
  `hasLaw_sum_iid_shiftedGeoMeasure`.
* Section 1 (`arXiv:2210.12861v1`, Theorem 1.1 / `thm:unnamed-chunk-1`):
  `hasLaw_geometricSum_expMeasure`, `exists_geometricSum_witness`.
* Section 1 (`arXiv:2210.12861v1`, eqs. (5)–(7) and `GBAS` algorithm):
  `hasLaw_sum_iid_expMeasure`, `integral_gbasEstimator_eq`, `hasLaw_gbasRatio_gammaMeasure`,
  `gbasRelativeErrorProb_eq_compl_Icc`, `gbas_isRas`, `gbasRelativeErrorProb_le_chebyshev`,
  `exists_gbasSampleSize`, `gbasSampleSize_spec`, `gbasSampleSize_isRas`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_12861

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal BigOperators

/-! ### Moments and Convolution of Shifted Geometric and Negative Binomial Laws -/

private lemma map_cast_shiftedNegBinMeasure (k : ℕ) (p : ℝ) :
    (shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ) =
      ((TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p).map (Nat.cast : ℕ → ℝ)).map
        (fun x : ℝ ↦ x + (k : ℝ)) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  rw [shiftedNegBinMeasure_def,
    Measure.map_map hcast (measurable_add_const k),
    Measure.map_map (measurable_add_const (k : ℝ)) hcast]
  congr 1
  ext n
  simp [Nat.cast_add]

/-- The 1-based negative binomial distribution `NegBin(k, p)` pushed forward to `ℝ` has finite
second moment. -/
theorem memLp_id_map_cast_shiftedNegBinMeasure {k : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    MemLp id 2 ((shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg k) hp hp1
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have : IsProbabilityMeasure
      ((TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p).map (Nat.cast : ℕ → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).mpr inferInstance
  rw [map_cast_shiftedNegBinMeasure]
  refine (memLp_map_measure_iff aestronglyMeasurable_id
    (measurable_add_const (k : ℝ)).aemeasurable).mpr ?_
  have hmem0 : MemLp id 2
      ((TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p).map (Nat.cast : ℕ → ℝ)) :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 2
  exact hmem0.add (memLp_const (k : ℝ))

/-- The mean of the 1-based negative binomial distribution `NegBin(k, p)` is `k / p`. -/
theorem integral_id_map_cast_shiftedNegBinMeasure {k : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ x, x ∂((shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ)) = (k : ℝ) / p := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg k) hp hp1
  set ν := (TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p).map (Nat.cast : ℕ → ℝ)
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).mpr inferInstance
  rw [map_cast_shiftedNegBinMeasure]
  change (∫ y, id y ∂ν.map (fun x : ℝ ↦ x + (k : ℝ))) = (k : ℝ) / p
  rw [integral_map (measurable_add_const (k : ℝ)).aemeasurable aestronglyMeasurable_id]
  have hmem1 : MemLp id 1 ν :=
    TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1
  have hint : Integrable id ν := hmem1.integrable le_rfl
  change (∫ x, id x + (k : ℝ) ∂ν) = (k : ℝ) / p
  rw [integral_add hint (integrable_const (k : ℝ)), integral_const]
  have hmean := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
    (Nat.cast_nonneg k) hp hp1
  change (∫ x, x ∂ν) + ν.real Set.univ • (k : ℝ) = (k : ℝ) / p
  rw [hmean]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  field_simp [hp.ne']
  ring

/-- The variance of the 1-based negative binomial distribution `NegBin(k, p)` is
`k * (1 - p) / p ^ 2`. -/
theorem variance_id_map_cast_shiftedNegBinMeasure {k : ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    variance id ((shiftedNegBinMeasure k p).map (Nat.cast : ℕ → ℝ)) =
      (k : ℝ) * (1 - p) / p ^ 2 := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg k) hp hp1
  set ν := (TauCeti.Probability.negativeBinomialMeasure (k : ℝ) p).map (Nat.cast : ℕ → ℝ)
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hcast.aemeasurable).mpr inferInstance
  rw [map_cast_shiftedNegBinMeasure,
    variance_map aemeasurable_id (measurable_add_const (k : ℝ)).aemeasurable]
  change variance (fun x : ℝ ↦ id x + (k : ℝ)) ν = (k : ℝ) * (1 - p) / p ^ 2
  rw [variance_add_const aestronglyMeasurable_id (k : ℝ)]
  exact TauCeti.Probability.variance_id_map_cast_negativeBinomialMeasure
    (Nat.cast_nonneg k) hp hp1

/-- The mean of the 1-based geometric distribution `Geo(p)` is `p⁻¹`. -/
theorem integral_id_map_cast_shiftedGeoMeasure {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫ x, x ∂((shiftedGeoMeasure p).map (Nat.cast : ℕ → ℝ)) = p⁻¹ := by
  rw [← shiftedNegBinMeasure_one, integral_id_map_cast_shiftedNegBinMeasure hp hp1]
  simp

/-- The variance of the 1-based geometric distribution `Geo(p)` is `(1 - p) / p ^ 2`. -/
theorem variance_id_map_cast_shiftedGeoMeasure {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    variance id ((shiftedGeoMeasure p).map (Nat.cast : ℕ → ℝ)) = (1 - p) / p ^ 2 := by
  rw [← shiftedNegBinMeasure_one, variance_id_map_cast_shiftedNegBinMeasure hp hp1]
  simp

private lemma conv_map_add_const (μ ν : Measure ℕ) [SFinite ν] (m n : ℕ) :
    (μ.map (· + m)) ∗ (ν.map (· + n)) = (μ ∗ ν).map (· + (m + n)) := by
  simp only [Measure.conv]
  rw [Measure.map_prod_map μ ν (measurable_add_const m) (measurable_add_const n),
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.map_apply]
  omega

/-- The sum of `k` mutually independent 1-based geometric random variables with success probability
`p` has law `NegBin(k, p)` (`shiftedNegBinMeasure k p`). -/
theorem hasLaw_sum_iid_shiftedGeoMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {R : ℕ → Ω → ℕ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hindep : iIndepFun R P) (hlaw : ∀ i, HasLaw (R i) (shiftedGeoMeasure p) P) (k : ℕ) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range k, R i ω) (shiftedNegBinMeasure k p) P := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [shiftedNegBinMeasure_def, Nat.cast_zero,
      TauCeti.Probability.negativeBinomialMeasure_zero hp hp1,
      Measure.map_dirac' (measurable_add_const 0), zero_add]
    exact ⟨aemeasurable_const, by simp⟩
  | succ m ih =>
    have hsum_eq : (fun ω ↦ ∑ i ∈ Finset.range (m + 1), R i ω) =
        (∑ i ∈ Finset.range m, R i) + R m := by
      ext ω
      simp [Finset.sum_range_succ]
    rw [hsum_eq]
    have ih' : HasLaw (∑ i ∈ Finset.range m, R i) (shiftedNegBinMeasure m p) P :=
      (ProbabilityTheory.hasLaw_congr
        (ae_of_all P fun ω ↦ (Finset.sum_apply ω (Finset.range m) R).symm)).mp ih
    have hind_m : IndepFun (∑ i ∈ Finset.range m, R i) (R m) P :=
      hindep.indepFun_finsetSum_of_notMem₀ (s := Finset.range m) (i := m)
        (fun i ↦ (hlaw i).aemeasurable) Finset.notMem_range_self
    have : IsProbabilityMeasure (shiftedNegBinMeasure m p) :=
      isProbabilityMeasure_shiftedNegBinMeasure hp hp1
    have : IsProbabilityMeasure (shiftedGeoMeasure p) :=
      isProbabilityMeasure_shiftedGeoMeasure hp hp1
    have hconv := hind_m.hasLaw_add ih' (hlaw m)
    have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (m : ℝ) p) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg m) hp hp1
    have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (1 : ℝ) p) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure zero_le_one hp hp1
    rw [shiftedNegBinMeasure_def, shiftedGeoMeasure_def,
      conv_map_add_const _ _ m 1,
      TauCeti.Probability.negativeBinomialMeasure_conv_negativeBinomialMeasure
        (Nat.cast_nonneg m) zero_le_one] at hconv
    have hcast : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by
      push_cast
      rfl
    rwa [hcast, ← shiftedNegBinMeasure_def] at hconv

/-! ### Exponential and Gamma Convolution Identities -/

/-- The exponential law with rate `r` coincides with the Gamma law with shape `1` and rate `r`. -/
theorem expMeasure_eq_gammaMeasure_one (r : ℝ) :
    ProbabilityTheory.expMeasure r = ProbabilityTheory.gammaMeasure 1 r := by
  rcases le_or_gt r 0 with hr | hr
  · rw [ProbabilityTheory.expMeasure_of_nonpos hr,
      TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
    have h0 : (fun x ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal 1 r x)) = 0 := by
      ext x
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, ProbabilityTheory.gammaPDFReal,
        Real.Gamma_one, div_one, sub_self, rpow_zero, mul_one, rpow_one]
      split_ifs with hx
      · exact mul_nonpos_of_nonpos_of_nonneg hr (Real.exp_pos _).le
      · exact le_rfl
    rw [h0, withDensity_zero]
  · rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi r,
      TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi 1 r]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : 0 < x := hx
    simp [ProbabilityTheory.exponentialPDF, ProbabilityTheory.exponentialPDFReal,
      ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal, hx'.le]

/-- The sum of `k ≥ 1` mutually independent `Exp(p)` random variables has law `Gamma(k, p)`. -/
theorem hasLaw_sum_iid_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : ℕ → Ω → ℝ} {p : ℝ} (hp : 0 < p)
    (hindep : iIndepFun A P) (hlaw : ∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure p) P)
    {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range k, A i ω)
      (ProbabilityTheory.gammaMeasure (k : ℝ) p) P := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure p) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hp
  induction k, hk using Nat.le_induction with
  | base =>
    simpa [expMeasure_eq_gammaMeasure_one p] using hlaw 0
  | succ m hm ih =>
    have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (m : ℝ) p) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hm) hp
    have hsum_eq : (fun ω ↦ ∑ i ∈ Finset.range (m + 1), A i ω) =
        (∑ i ∈ Finset.range m, A i) + A m := by
      ext ω
      simp [Finset.sum_range_succ]
    rw [hsum_eq]
    have ih' : HasLaw (∑ i ∈ Finset.range m, A i) (ProbabilityTheory.gammaMeasure (m : ℝ) p) P :=
      (ProbabilityTheory.hasLaw_congr
        (ae_of_all P fun ω ↦ (Finset.sum_apply ω (Finset.range m) A).symm)).mp ih
    have hind_m : IndepFun (∑ i ∈ Finset.range m, A i) (A m) P :=
      hindep.indepFun_finsetSum_of_notMem₀ (s := Finset.range m) (i := m)
        (fun i ↦ (hlaw i).aemeasurable) Finset.notMem_range_self
    have hconv := hind_m.hasLaw_add ih' (hlaw m)
    rw [expMeasure_eq_gammaMeasure_one p,
      TauCeti.Probability.gammaMeasure_conv_gammaMeasure (Nat.cast_pos.mpr hm) one_pos hp] at hconv
    simpa [Nat.cast_add, Nat.cast_one] using hconv

/-! ### Theorem 1.1: Geometric Sum of IID Rate-1 Exponentials -/

private lemma measurable_geometricSum {Ω : Type*} [MeasurableSpace Ω] {G : Ω → ℕ}
    {A : ℕ → Ω → ℝ} (hG : Measurable G) (hA : ∀ i, Measurable (A i)) :
    Measurable fun ω ↦ ∑ i ∈ Finset.range (G ω), A i ω := by
  refine measurable_of_Iic fun x ↦ ?_
  have hpre : (fun ω ↦ ∑ i ∈ Finset.range (G ω), A i ω) ⁻¹' Iic x =
      ⋃ n : ℕ, ({ω | G ω = n} ∩ {ω | ∑ i ∈ Finset.range n, A i ω ≤ x}) := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨G ω, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ ?_
  exact (hG (measurableSet_singleton n)).inter
    ((Finset.measurable_sum _ fun i _ ↦ hA i) measurableSet_Iic)

private lemma tsum_gamma_tail_weight {p a : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 ≤ a) :
    (∑' n : ℕ, ENNReal.ofReal (p * (1 - p) ^ n) *
      (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) (Ioi a)) =
      (ProbabilityTheory.expMeasure p) (Ioi a) := by
  have hterm (n : ℕ) :
      ENNReal.ofReal (p * (1 - p) ^ n) *
        (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) (Ioi a) =
      ∫⁻ x in Ioi a, ENNReal.ofReal (p * (1 - p) ^ n * (x ^ n * Real.exp (-x) / n.factorial)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi _ 1,
      withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_restrict measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_left ha,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := lt_of_le_of_lt ha hx
    have hcoeff : 0 ≤ p * (1 - p) ^ n := mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1) n)
    simp only [ProbabilityTheory.gammaPDF, ProbabilityTheory.gammaPDFReal, hx0.le, ↓reduceIte,
      Nat.cast_add, Nat.cast_one, one_rpow, one_div, add_sub_cancel_right, rpow_natCast, one_mul,
      Real.Gamma_nat_eq_factorial]
    rw [← ENNReal.ofReal_mul hcoeff]
    congr 1
    ring
  simp_rw [hterm]
  have hmeas_term (n : ℕ) :
      Measurable fun x : ℝ ↦
        ENNReal.ofReal (p * (1 - p) ^ n * (x ^ n * Real.exp (-x) / n.factorial)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [← lintegral_tsum fun n ↦ (hmeas_term n).aemeasurable.restrict]
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi p,
    withDensity_apply _ measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_left ha]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx0 : 0 < x := lt_of_le_of_lt ha hx
  have hsum : HasSum (fun n : ℕ ↦ p * (1 - p) ^ n * (x ^ n * Real.exp (-x) / n.factorial))
      (p * Real.exp (-p * x)) := by
    have hexp : HasSum (fun n : ℕ ↦ ((1 - p) * x) ^ n / n.factorial) (Real.exp ((1 - p) * x)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((1 - p) * x)
    have hmul := hexp.mul_left (p * Real.exp (-x))
    convert hmul using 1
    · ext n
      rw [mul_pow]
      ring
    · rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ ?_) hsum.summable, hsum.tsum_eq]
  · simp [ProbabilityTheory.exponentialPDF, ProbabilityTheory.exponentialPDFReal, hx0.le]
  · exact mul_nonneg (mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1) n))
      (div_nonneg (mul_nonneg (pow_nonneg hx0.le n) (Real.exp_pos _).le) (Nat.cast_nonneg _))

private lemma measure_eq_of_Ioi_eq {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : ∀ a : ℝ, μ (Ioi a) = ν (Ioi a)) : μ = ν := by
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  have hμ := measure_add_measure_compl (μ := μ) measurableSet_Iic (s := Iic a)
  have hν := measure_add_measure_compl (μ := ν) measurableSet_Iic (s := Iic a)
  rw [compl_Iic, measure_univ] at hμ hν
  rw [h a] at hμ
  exact WithTop.add_right_cancel (measure_ne_top ν (Ioi a)) (hμ.trans hν.symm)

private lemma prob_geometricSum_Ioi_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → ℕ} {A : ℕ → Ω → ℝ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hG_meas : Measurable G) (hA_meas : ∀ i, Measurable (A i))
    (hG : HasLaw G (shiftedGeoMeasure p) P)
    (hsum_law : ∀ n : ℕ, HasLaw (fun ω ↦ ∑ i ∈ Finset.range (n + 1), A i ω)
      (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) P)
    (hGA : IndepFun G (fun ω i ↦ A i ω) P) (a : ℝ) :
    P {ω | a < ∑ i ∈ Finset.range (G ω), A i ω} =
      ∑' n : ℕ, ENNReal.ofReal (p * (1 - p) ^ n) *
        (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) (Ioi a) := by
  let E : ℕ → Set Ω := fun n ↦ {ω | G ω = n} ∩ {ω | a < ∑ i ∈ Finset.range n, A i ω}
  have hdecomp : {ω | a < ∑ i ∈ Finset.range (G ω), A i ω} = ⋃ n : ℕ, E n := by
    ext ω
    simp only [E, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨G ω, rfl, h⟩, fun ⟨n, hn, h⟩ ↦ hn ▸ h⟩
  have hdisj : Pairwise fun m n ↦ Disjoint (E m) (E n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro ω hm hn
    exact hmn (hm.1.symm.trans hn.1)
  have hmeas_term (n : ℕ) : MeasurableSet (E n) :=
    (hG_meas (measurableSet_singleton n)).inter
      ((Finset.measurable_sum _ fun i _ ↦ hA_meas i) measurableSet_Ioi)
  rw [hdecomp, measure_iUnion hdisj hmeas_term]
  have hzero : P (E 0) = 0 := by
    refine measure_mono_null Set.inter_subset_left ?_
    have h0 : P {ω | G ω = 0} = (shiftedGeoMeasure p) {0} := by
      rw [← hG.map_eq, Measure.map_apply hG_meas (measurableSet_singleton 0)]
      rfl
    rw [h0, shiftedGeoMeasure_def,
      Measure.map_apply (measurable_add_const 1) (measurableSet_singleton 0)]
    have hpre : (fun m : ℕ ↦ m + 1) ⁻¹' {0} = ∅ := by
      ext m
      simp
    simp [hpre]
  have hsum_split : (∑' n : ℕ, P (E n)) = P (E 0) + ∑' n : ℕ, P (E (n + 1)) := by
    rw [tsum_eq_add_tsum_ite (f := fun n : ℕ ↦ P (E n)) 0]
    congr 1
    refine (Nat.succ_injective.tsum_eq ?_).symm.trans ?_
    · intro m hm
      cases m with
      | zero => simp at hm
      | succ k => exact ⟨k, rfl⟩
    · simp
  rw [hsum_split, hzero, zero_add]
  congr 1 with n
  dsimp only [E]
  have hGA_sum : IndepFun G (fun ω ↦ ∑ i ∈ Finset.range (n + 1), A i ω) P :=
    hGA.comp measurable_id (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
  have hset_eq : ({ω | G ω = n + 1} ∩ {ω | a < ∑ i ∈ Finset.range (n + 1), A i ω}) =
      (G ⁻¹' {n + 1}) ∩ ((fun ω ↦ ∑ i ∈ Finset.range (n + 1), A i ω) ⁻¹' Ioi a) := rfl
  rw [hset_eq, hGA_sum.measure_inter_preimage_eq_mul {n + 1} (Ioi a)
    (measurableSet_singleton (n + 1)) measurableSet_Ioi]
  have : IsProbabilityMeasure (shiftedGeoMeasure p) := isProbabilityMeasure_shiftedGeoMeasure hp hp1
  have hGn : P (G ⁻¹' {n + 1}) = ENNReal.ofReal (p * (1 - p) ^ n) := by
    rw [← Measure.map_apply hG_meas (measurableSet_singleton (n + 1)), hG.map_eq]
    have hreal := shiftedGeoMeasure_real_singleton_succ hp hp1 n
    rw [Measure.real] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (shiftedGeoMeasure p) _), hreal]
  have hAn : P ((fun ω ↦ ∑ i ∈ Finset.range (n + 1), A i ω) ⁻¹' Ioi a) =
      (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) (Ioi a) := by
    rw [← (hsum_law n).map_eq, Measure.map_apply
      (Finset.measurable_sum _ fun i _ ↦ hA_meas i) measurableSet_Ioi]
  rw [hGn, hAn]

/-- **Theorem 1.1 (`arXiv:2210.12861v1`)**: If `G ~ Geo(p)` (1-based) and `A_1, A_2, ...` are iid
exponential random variables of rate `1` independent of `G`, then `A_1 + ⋯ + A_G ~ Exp(p)`. -/
theorem hasLaw_geometricSum_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : Ω → ℕ} {A : ℕ → Ω → ℝ} {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hG_meas : Measurable G) (hA_meas : ∀ i, Measurable (A i))
    (hG : HasLaw G (shiftedGeoMeasure p) P)
    (hA_indep : iIndepFun A P)
    (hA_law : ∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P)
    (hGA : IndepFun G (fun ω i ↦ A i ω) P) :
    HasLaw (fun ω ↦ ∑ i ∈ Finset.range (G ω), A i ω) (ProbabilityTheory.expMeasure p) P := by
  have hS_meas : Measurable fun ω ↦ ∑ i ∈ Finset.range (G ω), A i ω :=
    measurable_geometricSum hG_meas hA_meas
  have hprob_map : IsProbabilityMeasure (P.map fun ω ↦ ∑ i ∈ Finset.range (G ω), A i ω) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas.aemeasurable).mpr inferInstance
  have hprob_exp : IsProbabilityMeasure (ProbabilityTheory.expMeasure p) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hp
  have hsum_law : ∀ n : ℕ, HasLaw (fun ω ↦ ∑ i ∈ Finset.range (n + 1), A i ω)
      (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) P := fun n ↦
    hasLaw_sum_iid_expMeasure one_pos hA_indep hA_law (Nat.succ_pos n)
  refine ⟨hS_meas.aemeasurable, measure_eq_of_Ioi_eq fun a ↦ ?_⟩
  rw [Measure.map_apply hS_meas measurableSet_Ioi]
  change P {ω | a < ∑ i ∈ Finset.range (G ω), A i ω} = (ProbabilityTheory.expMeasure p) (Ioi a)
  rw [prob_geometricSum_Ioi_eq_tsum hp hp1 hG_meas hA_meas hG hsum_law hGA a]
  rcases lt_or_ge a 0 with ha | ha
  · have hgamma_one (n : ℕ) :
        (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) (Ioi a) = 1 := by
      have hiic : Iic (0 : ℝ) = {x : ℝ | ¬ 0 < x} := by
        ext x
        simp
      have hpos : (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) (Iic 0) = 0 := by
        rw [hiic]
        exact ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure _ _)
      have hcompl : (Ioi a)ᶜ ⊆ Iic 0 := fun x hx ↦ le_trans (not_lt.mp hx) ha.le
      have hnull : (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) (Ioi a)ᶜ = 0 :=
        measure_mono_null hcompl hpos
      have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) :=
        ProbabilityTheory.isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr (Nat.succ_pos n))
          one_pos
      have huniv := measure_add_measure_compl
        (μ := ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) 1) (s := Ioi a) measurableSet_Ioi
      rw [hnull, add_zero, measure_univ] at huniv
      exact huniv
    simp_rw [hgamma_one, mul_one]
    rw [TauCeti.Probability.measure_Ioi_expMeasure hp a, ite_eq_right (not_le_of_gt ha),
      ENNReal.ofReal_one]
    have hgeom : HasSum (fun n : ℕ ↦ p * (1 - p) ^ n) 1 := by
      have h0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have h1 : 1 - p < 1 := sub_lt_self 1 hp
      simpa [mul_inv_cancel₀ hp.ne'] using (hasSum_geometric_of_lt_one h0 h1).mul_left p
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun n ↦ mul_nonneg hp.le (pow_nonneg (sub_nonneg.mpr hp1) n))
      hgeom.summable, hgeom.tsum_eq, ENNReal.ofReal_one]
  · exact tsum_gamma_tail_weight hp hp1 ha

/-- Non-vacuity witness for `hasLaw_geometricSum_expMeasure`: on the product probability space
`Geo(p) × Exp(1)^ℕ`, the coordinate projections `G = Prod.fst` and `A i ω = ω.2 i` satisfy all
hypotheses and the conclusion `∑_{i < G} A_i ~ Exp(p)`. -/
theorem exists_geometricSum_witness {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let P : Measure (ℕ × (ℕ → ℝ)) :=
      (shiftedGeoMeasure p).prod (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)
    ∃ (G : ℕ × (ℕ → ℝ) → ℕ) (A : ℕ → ℕ × (ℕ → ℝ) → ℝ),
      IsProbabilityMeasure P ∧ Measurable G ∧ (∀ i, Measurable (A i)) ∧
        HasLaw G (shiftedGeoMeasure p) P ∧ iIndepFun A P ∧
        (∀ i, HasLaw (A i) (ProbabilityTheory.expMeasure 1) P) ∧
        IndepFun G (fun ω i ↦ A i ω) P ∧
        HasLaw (fun ω ↦ ∑ i ∈ Finset.range (G ω), A i ω) (ProbabilityTheory.expMeasure p) P := by
  intro P
  have : IsProbabilityMeasure (shiftedGeoMeasure p) := isProbabilityMeasure_shiftedGeoMeasure hp hp1
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure (1 : ℝ)) := inferInstance
  have : IsProbabilityMeasure P := inferInstance
  have hA_meas : ∀ i : ℕ, Measurable (fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 i) :=
    fun i ↦ (measurable_pi_apply i).comp measurable_snd
  have hA_law : ∀ i : ℕ, HasLaw (fun ω : ℕ × (ℕ → ℝ) ↦ ω.2 i)
      (ProbabilityTheory.expMeasure (1 : ℝ)) P := by
    intro i
    refine ⟨(hA_meas i).aemeasurable, ?_⟩
    change Measure.map ((fun x : ℕ → ℝ ↦ x i) ∘ Prod.snd) P =
      ProbabilityTheory.expMeasure (1 : ℝ)
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod]
    simp [Measure.infinitePi_map_eval]
  have hA_indep : iIndepFun (fun i (ω : ℕ × (ℕ → ℝ)) ↦ ω.2 i) P :=
    (iIndepFun_iff_hasLaw_Pi_infinitePi hA_law (by fun_prop)).mpr
      MeasureTheory.measurePreserving_snd.hasLaw
  have hG_law : HasLaw (Prod.fst : ℕ × (ℕ → ℝ) → ℕ) (shiftedGeoMeasure p) P :=
    MeasureTheory.measurePreserving_fst.hasLaw
  have hGA : IndepFun (Prod.fst : ℕ × (ℕ → ℝ) → ℕ) (fun (ω : ℕ × (ℕ → ℝ)) i ↦ ω.2 i) P := by
    change IndepFun (fun ω : ℕ × (ℕ → ℝ) ↦ id ω.1) (fun ω : ℕ × (ℕ → ℝ) ↦ id ω.2) P
    exact ProbabilityTheory.indepFun_prod measurable_id measurable_id
  exact ⟨Prod.fst, fun i ω ↦ ω.2 i, inferInstance, measurable_fst, hA_meas, hG_law,
    hA_indep, hA_law, hGA,
    hasLaw_geometricSum_expMeasure hp hp1 measurable_fst hA_meas hG_law hA_indep hA_law hGA⟩

/-! ### GBAS Unbiasedness, Scale-Freeness, and Sample Complexity -/

/-- For `k ≥ 2` and `M ~ Gamma(k, p)`, the `GBAS` estimator `p̂_GBAS = (k - 1) / M` is an
unbiased estimator of `p`: `𝔼[(k - 1) / M] = p`. -/
theorem integral_gbasEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp : 0 < p)
    (hM : HasLaw M (ProbabilityTheory.gammaMeasure (k : ℝ) p) P) :
    ∫ ω, gbasEstimator k (M ω) ∂P = p := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_sub_pos : 0 < (k : ℝ) - 1 := sub_pos.mpr hk1
  have hmeas_est : Measurable fun x : ℝ ↦ gbasEstimator k x := by
    simp only [gbasEstimator_def]
    fun_prop
  have hint : ∫ ω, gbasEstimator k (M ω) ∂P =
      ∫ x, gbasEstimator k x ∂ProbabilityTheory.gammaMeasure (k : ℝ) p :=
    hM.integral_comp hmeas_est.aestronglyMeasurable
  rw [hint]
  simp only [gbasEstimator_def, div_eq_mul_inv]
  rw [MeasureTheory.integral_const_mul]
  have hinv := TauCeti.Probability.integral_inv_pow_gammaMeasure (a := (k : ℝ)) hp 1
    (by exact_mod_cast hk)
  simp only [pow_one, Nat.cast_one] at hinv
  have hgamma : Real.Gamma (k : ℝ) = ((k : ℝ) - 1) * Real.Gamma ((k : ℝ) - 1) := by
    conv_lhs => rw [← sub_add_cancel (k : ℝ) 1]
    exact Real.Gamma_add_one hk_sub_pos.ne'
  rw [hinv, hgamma]
  have hgamma_ne : Real.Gamma ((k : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos hk_sub_pos).ne'
  field_simp [hk_sub_pos.ne', hgamma_ne]

/-- For `k ≥ 2` and `M ~ Gamma(k, p)`, the inverse relative factor `p / p̂_GBAS = p * M / (k - 1)`
follows the scale-free distribution `Gamma(k, k - 1)`. -/
theorem hasLaw_gbasRatio_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp : 0 < p)
    (hM : HasLaw M (ProbabilityTheory.gammaMeasure (k : ℝ) p) P) :
    HasLaw (fun ω ↦ p / gbasEstimator k (M ω))
      (ProbabilityTheory.gammaMeasure (k : ℝ) ((k : ℝ) - 1)) P := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk_sub_pos : 0 < (k : ℝ) - 1 := sub_pos.mpr hk1
  have hc_pos : 0 < p / ((k : ℝ) - 1) := div_pos hp hk_sub_pos
  have hscale : HasLaw (fun ω ↦ (p / ((k : ℝ) - 1)) * M ω)
      (ProbabilityTheory.gammaMeasure (k : ℝ) ((k : ℝ) - 1)) P := by
    have hmp := (measurable_const_mul (p / ((k : ℝ) - 1))).measurePreserving
      (ProbabilityTheory.gammaMeasure (k : ℝ) p)
    have hmap := hmp.fun_comp_hasLaw hM
    rw [TauCeti.Probability.gammaMeasure_map_const_mul hc_pos] at hmap
    have hrate : p / (p / ((k : ℝ) - 1)) = (k : ℝ) - 1 := by
      field_simp [hp.ne', hk_sub_pos.ne']
    rwa [hrate] at hmap
  refine (ProbabilityTheory.hasLaw_congr ?_).mp hscale
  filter_upwards [ae_of_ae_map hM.aemeasurable
    (hM.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure (k : ℝ) p)] with ω hω
  have hω_pos : 0 < M ω := hω
  simp only [gbasEstimator_def]
  field_simp [hk_sub_pos.ne', hω_pos.ne']

/-- For `k ≥ 2` and `0 < ε < 1`, the `GBAS` relative error probability equals the probability that
`X ~ Gamma(k, k - 1)` falls outside `[1 / (1 + ε), 1 / (1 - ε)]`. -/
theorem gbasRelativeErrorProb_eq_compl_Icc {k : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    gbasRelativeErrorProb k ε =
      (ProbabilityTheory.gammaMeasure (k : ℝ) ((k : ℝ) - 1)).real
        (Icc (1 / (1 + ε)) (1 / (1 - ε)))ᶜ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set μ := ProbabilityTheory.gammaMeasure (k : ℝ) ((k : ℝ) - 1)
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk_pos hk_sub_pos
  have h1p : 0 < 1 + ε := by linarith
  have h1m : 0 < 1 - ε := by linarith
  have hcompl_eq : {x : ℝ | |1 / x - 1| > ε} = {x : ℝ | |1 / x - 1| ≤ ε}ᶜ := by ext x; simp
  have hae : {x : ℝ | |1 / x - 1| ≤ ε} =ᵐ[μ] Icc (1 / (1 + ε)) (1 / (1 - ε)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (k : ℝ) ((k : ℝ) - 1)] with x hx0
    simp only [mem_Icc]
    rw [abs_le]
    have h1 : 1 / x - 1 ≤ ε ↔ 1 / (1 + ε) ≤ x := by
      rw [sub_le_iff_le_add, div_le_iff₀' hx0, div_le_iff₀ h1p]
      ring_nf
    have h2 : -ε ≤ 1 / x - 1 ↔ x ≤ 1 / (1 - ε) := by
      rw [le_sub_iff_add_le, le_div_iff₀' hx0, le_div_iff₀ h1m]
      ring_nf
    exact (and_congr h2 h1).trans and_comm
  have hmeas_le : MeasurableSet {x : ℝ | |1 / x - 1| ≤ ε} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [gbasRelativeErrorProb_def]
  change μ.real {x : ℝ | |1 / x - 1| > ε} = μ.real (Icc (1 / (1 + ε)) (1 / (1 - ε)))ᶜ
  rw [hcompl_eq, measureReal_compl hmeas_le, measureReal_compl measurableSet_Icc]
  congr 1
  rw [Measure.real, Measure.real, measure_congr hae]

/-- If `gbasRelativeErrorProb k ε ≤ δ` and `M ~ Gamma(k, p)` with `k ≥ 2`, then
`p̂_GBAS = (k - 1) / M` is an `(ε, δ)`-randomized approximation scheme for `p`. -/
theorem gbas_isRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → ℝ} {k : ℕ} {p ε δ : ℝ} (hk : 2 ≤ k) (hp : 0 < p)
    (hM : HasLaw M (ProbabilityTheory.gammaMeasure (k : ℝ) p) P)
    (hk_err : gbasRelativeErrorProb k ε ≤ δ) :
    IsRas p ε δ P (fun ω ↦ gbasEstimator k (M ω)) := by
  have hratio := hasLaw_gbasRatio_gammaMeasure hk hp hM
  have hae : (fun ω ↦ |gbasEstimator k (M ω) / p - 1|) =ᵐ[P]
      (fun ω ↦ |1 / (p / gbasEstimator k (M ω)) - 1|) := by
    filter_upwards [ae_of_ae_map hM.aemeasurable
      (hM.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure (k : ℝ) p)] with ω hω
    have hω_pos : 0 < M ω := hω
    have hk_ne : ((k : ℝ) - 1) ≠ 0 := by
      have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      linarith
    simp only [gbasEstimator_def]
    have heq : ((((k : ℝ) - 1) / M ω) / p) = 1 / (p / (((k : ℝ) - 1) / M ω)) := by
      field_simp [hp.ne', hω_pos.ne', hk_ne]
    rw [heq]
  have hmeas_set : MeasurableSet {x : ℝ | |1 / x - 1| > ε} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hprob_eq : P.real {ω : Ω | |gbasEstimator k (M ω) / p - 1| > ε} =
      gbasRelativeErrorProb k ε := by
    have hset_ae : {ω : Ω | |gbasEstimator k (M ω) / p - 1| > ε} =ᵐ[P]
        ((fun ω ↦ p / gbasEstimator k (M ω)) ⁻¹' {x : ℝ | |1 / x - 1| > ε}) := by
      filter_upwards [hae] with ω hω
      simp [hω]
    rw [Measure.real, measure_congr hset_ae,
      ← Measure.map_apply_of_aemeasurable hratio.aemeasurable hmeas_set, hratio.map_eq,
      gbasRelativeErrorProb_def, Measure.real]
  rw [isRas_iff, hprob_eq]
  exact hk_err

/-- Chebyshev bound on the `GBAS` relative error probability: for `ε > 0` and
`k ≥ ⌈12 / ε⌉₊ + 5`, `gbasRelativeErrorProb k ε ≤ k / ((k - 1) ^ 2 * min (1 / 2) (ε / 6) ^ 2)`.
-/
theorem gbasRelativeErrorProb_le_chebyshev {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hk : ⌈12 / ε⌉₊ + 5 ≤ k) :
    gbasRelativeErrorProb k ε ≤
      (k : ℝ) / (((k : ℝ) - 1) ^ 2 * (min (1 / 2 : ℝ) (ε / 6)) ^ 2) := by
  set η : ℝ := min (1 / 2 : ℝ) (ε / 6)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_eps : η ≤ ε / 6 := min_le_right _ _
  have hk_ge2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
    linarith
  have hk_sub_ge : 2 / η ≤ (k : ℝ) - 1 := by
    have hceil : 12 / ε ≤ (⌈12 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have hk_cast : (⌈12 / ε⌉₊ : ℝ) + 5 ≤ (k : ℝ) := by exact_mod_cast hk
    have hmax : 2 / η ≤ max 4 (12 / ε) := by
      rw [le_max_iff]
      rcases le_total (1 / 2 : ℝ) (ε / 6) with h | h
      · left
        have hη_eq : η = 1 / 2 := min_eq_left h
        rw [hη_eq]
        norm_num
      · right
        have hη_eq : η = ε / 6 := min_eq_right h
        rw [hη_eq]
        have : 2 / (ε / 6) = 12 / ε := by ring
        linarith
    have hmax_le : max 4 (12 / ε) ≤ (k : ℝ) - 1 := by
      rw [max_le_iff]
      constructor <;> linarith
    exact hmax.trans hmax_le
  set μ := ProbabilityTheory.gammaMeasure (k : ℝ) ((k : ℝ) - 1)
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hk_pos hk_sub_pos
  have hmean : ∫ x, x ∂μ = (k : ℝ) / ((k : ℝ) - 1) :=
    TauCeti.Probability.integral_id_gammaMeasure hk_pos hk_sub_pos
  have hvar : variance id μ = (k : ℝ) / ((k : ℝ) - 1) ^ 2 :=
    TauCeti.Probability.variance_id_gammaMeasure hk_pos hk_sub_pos
  have hmem : MemLp id 2 μ := TauCeti.Probability.memLp_id_gammaMeasure hk_pos hk_sub_pos
  have hsub_ae : {x : ℝ | |1 / x - 1| > ε} ≤ᵐ[μ] {x : ℝ | η ≤ |x - ∫ y, y ∂μ|} := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (k : ℝ) ((k : ℝ) - 1)] with x hx0 hxeps
    simp only [hmean] at hxeps ⊢
    by_contra hlt
    push Not at hlt
    have hinv_k : 1 / ((k : ℝ) - 1) ≤ η / 2 := by
      rw [div_le_iff₀ hk_sub_pos]
      have : 2 ≤ ((k : ℝ) - 1) * η := (div_le_iff₀ hη_pos).mp hk_sub_ge
      linarith
    have hmean_sub : (k : ℝ) / ((k : ℝ) - 1) - 1 = 1 / ((k : ℝ) - 1) := by
      field_simp [hk_sub_pos.ne']
      ring
    have hx1 : |x - 1| ≤ 3 * η / 2 := by
      calc |x - 1| = |(x - (k : ℝ) / ((k : ℝ) - 1)) + ((k : ℝ) / ((k : ℝ) - 1) - 1)| := by ring_nf
        _ ≤ |x - (k : ℝ) / ((k : ℝ) - 1)| + |(k : ℝ) / ((k : ℝ) - 1) - 1| := abs_add_le _ _
        _ ≤ η + 1 / ((k : ℝ) - 1) := by
            rw [hmean_sub, abs_of_pos (one_div_pos.mpr hk_sub_pos)]
            linarith
        _ ≤ 3 * η / 2 := by linarith
    have hx_lower : 1 / 4 ≤ x := by
      have := (abs_le.mp hx1).1
      linarith
    have hrel : |1 / x - 1| ≤ ε := by
      have heq : |1 / x - 1| = |x - 1| / x := by
        have h1x : 1 / x - 1 = (1 - x) / x := by field_simp [hx0.ne']
        rw [h1x, abs_div, abs_sub_comm, abs_of_pos hx0]
      rw [heq, div_le_iff₀ hx0]
      nlinarith
    linarith
  have hle_cheb : gbasRelativeErrorProb k ε ≤ μ.real {x : ℝ | η ≤ |x - ∫ y, y ∂μ|} := by
    rw [gbasRelativeErrorProb_def, Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub_ae)
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem hη_pos
  have hcheb_real : μ.real {x : ℝ | η ≤ |x - ∫ y, y ∂μ|} ≤ variance id μ / η ^ 2 := by
    rw [Measure.real, ← ENNReal.toReal_ofReal (div_nonneg (variance_nonneg id μ) (sq_nonneg η))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
  calc gbasRelativeErrorProb k ε
      ≤ μ.real {x : ℝ | η ≤ |x - ∫ y, y ∂μ|} := hle_cheb
    _ ≤ variance id μ / η ^ 2 := hcheb_real
    _ = ((k : ℝ) / ((k : ℝ) - 1) ^ 2) / η ^ 2 := by rw [hvar]
    _ = (k : ℝ) / (((k : ℝ) - 1) ^ 2 * η ^ 2) := div_div _ _ _

/-- For any `ε > 0` and `δ > 0`, there exists `k ≥ 2` achieving `gbasRelativeErrorProb k ε ≤ δ`. -/
theorem exists_gbasSampleSize {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ k : ℕ, 2 ≤ k ∧ gbasRelativeErrorProb k ε ≤ δ := by
  set η : ℝ := min (1 / 2 : ℝ) (ε / 6)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  set K : ℕ := max (⌈12 / ε⌉₊ + 5) (⌈2 / (δ * η ^ 2)⌉₊ + 2)
  refine ⟨K, by omega, ?_⟩
  have hK1 : ⌈12 / ε⌉₊ + 5 ≤ K := le_max_left _ _
  have hK2 : ⌈2 / (δ * η ^ 2)⌉₊ + 2 ≤ K := le_max_right _ _
  have hcheb := gbasRelativeErrorProb_le_chebyshev hε hK1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_sub_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
    linarith
  have hK_sub_ge : 2 / (δ * η ^ 2) ≤ (K : ℝ) - 1 := by
    have h1 : 2 / (δ * η ^ 2) ≤ (⌈2 / (δ * η ^ 2)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 / (δ * η ^ 2)⌉₊ : ℝ) + 2 ≤ (K : ℝ) := by exact_mod_cast hK2
    linarith
  have hK_le : (K : ℝ) ≤ 2 * ((K : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 2 ≤ K by omega)
    linarith
  refine hcheb.trans ?_
  rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hK_sub_pos) (sq_pos_of_pos hη_pos))]
  have hmul : 2 ≤ ((K : ℝ) - 1) * (δ * η ^ 2) :=
    (div_le_iff₀ (mul_pos hδ (sq_pos_of_pos hη_pos))).mp hK_sub_ge
  nlinarith

/-- For `ε > 0` and `δ > 0`, `gbasSampleSize ε δ` satisfies `2 ≤ gbasSampleSize ε δ` and
`gbasRelativeErrorProb (gbasSampleSize ε δ) ε ≤ δ`. -/
theorem gbasSampleSize_spec {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    2 ≤ gbasSampleSize ε δ ∧ gbasRelativeErrorProb (gbasSampleSize ε δ) ε ≤ δ := by
  rw [gbasSampleSize_def]
  exact Nat.sInf_mem (show Set.Nonempty {k : ℕ | 2 ≤ k ∧ gbasRelativeErrorProb k ε ≤ δ} from
    exists_gbasSampleSize hε hδ)

/-- For `p > 0`, `ε > 0`, and `δ > 0`, `GBAS` with sample count `k = gbasSampleSize ε δ` is an
`(ε, δ)`-randomized approximation scheme for `p`. -/
theorem gbasSampleSize_isRas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℝ}
    {p ε δ : ℝ} (hp : 0 < p) (hε : 0 < ε) (hδ : 0 < δ)
    (hM : HasLaw M (ProbabilityTheory.gammaMeasure (gbasSampleSize ε δ : ℝ) p) P) :
    IsRas p ε δ P (fun ω ↦ gbasEstimator (gbasSampleSize ε δ) (M ω)) := by
  have hspec := gbasSampleSize_spec hε hδ
  exact gbas_isRas hspec.1 hp hM hspec.2

end Papers.arxiv_2210_12861

end
