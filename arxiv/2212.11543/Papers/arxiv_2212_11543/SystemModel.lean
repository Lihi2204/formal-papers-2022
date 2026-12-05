module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashi Bhushan Kotwal, Chinmoy Kundu,
   Sudhakar Modem, Mark F. Flanagan, "Transmitter Selection for Secrecy in Frequency-Selective
   Fading with Multiple Eavesdroppers and Wireless Backhaul Links", arXiv:2212.11543 (v1),
   https://arxiv.org/abs/2212.11543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.AtomMixture
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Distributions.Gamma.PDF
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Relations

/-!
# System Model, Channel Laws, and Secrecy Performance Primitives

Channel SNR laws, secrecy metrics, backhaul mixtures, selector independence, and canonical CSCG
space for `arXiv:2212.11543v1` (Section II, lines 186–270). Source discrepancies: None.
- Main: `erlangCDF`, `cdf_gammaMeasure_nat`, `hasLaw_cscg_norm_sq_gammaMeasure`, `maxGammaPDFReal`,
  `hasLaw_max_gammaMeasure`, `cdf_one_add_div_one_add`, `cdf_div_of_indepFun`, `secrecyRate`, `sop`,
  `esr`, `sop_eq_cdf`, `esr_eq_integral_one_sub_cdf`, `integrable_secrecyRate_of_le_*`,
  `hasLaw_mul_bernoulli_atomMixture`, `cdf_mul_bernoulli_atomMixture`, `argmaxFin`,
  `hasLaw_and_indepFun_eval_selector`, `CanonicalCSCGSpace`, `canonicalCSCGMeasure`, `destSNR`,
  `eaveLinkSNR`, `eaveSNR`, `backhaulInd`.
-/

public section
namespace Papers.arxiv_2212_11543
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open TauCeti (regularizedGamma_natCast regularizedGamma_eq_zero_of_nonpos_right
  complexToRealEuclidean inner_complexToRealEuclidean lintegral_fintype_prod_eq_prod)
open scoped ENNReal unitInterval Topology

/-! ### CSCG Channels and Erlang Channel SNR Laws -/
/-- Closed-form Erlang CDF of shape `M` and scale `lam` evaluated at `x`. -/
def erlangCDF (M : ℕ) (lam x : ℝ) : ℝ :=
  if 0 ≤ x then 1 - Real.exp (-x / lam) * ∑ m ∈ Finset.range M, (x / lam) ^ m / (m.factorial : ℝ)
  else 0
/-- Unfolding identity for `erlangCDF`. -/
theorem erlangCDF_def (M : ℕ) (lam x : ℝ) : erlangCDF M lam x = if 0 ≤ x then 1 - Real.exp
    (-x / lam) * ∑ m ∈ Finset.range M, (x / lam) ^ m / (m.factorial : ℝ) else 0 := by rfl
/-- Evaluation of `erlangCDF` on `[0, ∞)`. -/
@[simp] theorem erlangCDF_of_nonneg (M : ℕ) (lam : ℝ) {x : ℝ} (hx : 0 ≤ x) : erlangCDF M lam x =
    1 - Real.exp (-x / lam) * ∑ m ∈ Finset.range M, (x / lam) ^ m / (m.factorial : ℝ) := by
  simp [erlangCDF_def, hx]
/-- Evaluation of `erlangCDF` on `(-∞, 0)`. -/
@[simp] theorem erlangCDF_of_neg (M : ℕ) (lam : ℝ) {x : ℝ} (hx : x < 0) :
    erlangCDF M lam x = 0 := by simp [erlangCDF_def, hx.not_ge]
/-- The CDF of `gammaMeasure M lam⁻¹` for `1 ≤ M` and `0 < lam` equals `erlangCDF M lam`. -/
theorem cdf_gammaMeasure_nat {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    cdf (gammaMeasure (M : ℝ) lam⁻¹) x = erlangCDF M lam x := by
  rw [cdf_gammaMeasure_eq (Nat.cast_pos.mpr hM) (inv_pos.mpr hlam)]
  rcases le_or_gt 0 x with hx | hx
  · rw [erlangCDF_of_nonneg _ _ hx, regularizedGamma_natCast (Nat.one_le_iff_ne_zero.mp hM)
      (mul_nonneg (inv_nonneg.mpr hlam.le) hx)]; simp only [inv_mul_eq_div, neg_div]
  · simp [hx, regularizedGamma_eq_zero_of_nonpos_right _ (mul_nonpos_of_nonneg_of_nonpos
      (inv_nonneg.mpr hlam.le) hx.le)]
/-- Scaled squared norm `lam * ∑ i, ‖h i‖ ^ 2` of `h ~ CN(0, I_M)` follows `gammaMeasure`. -/
theorem hasLaw_cscg_norm_sq_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 0 < lam) {h : Ω → Fin M → ℂ}
    (hh : HasLaw h (properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)) P) :
    HasLaw (fun ω ↦ lam * ∑ i, ‖h ω i‖ ^ 2) (gammaMeasure (M : ℝ) lam⁻¹) P := by
  have _ := hh.isProbabilityMeasure; let E := EuclideanSpace ℝ (Fin M ⊕ Fin M)
  have hgauss : multivariateGaussian 0 (complexGaussianRealCovariance
      (1 : Matrix (Fin M) (Fin M) ℂ)) = (stdGaussian E).map (Real.sqrt 2⁻¹ • ·) := by
    rw [show complexGaussianRealCovariance (1 : Matrix (Fin M) (Fin M) ℂ) = (Real.sqrt 2⁻¹) ^ 2 • 1
      by ext i j; cases i <;> cases j <;> simp [Matrix.one_apply] <;> split_ifs <;> simp]
    simpa using (map_add_smul_multivariateGaussian (0 : E) .one 0 (Real.sqrt 2⁻¹)).symm
  convert (hasLaw_map (by fun_prop : Measurable fun x : E ↦ lam * ‖x‖ ^ 2).aemeasurable).comp
    (by simpa using hh.complexToRealEuclidean_properComplexGaussianMeasure) using 1
  · ext ω; dsimp only [Function.comp_apply]; rw [← real_inner_self_eq_norm_sq,
      inner_complexToRealEuclidean]; simp [dotProduct, Complex.sq_norm, Complex.normSq_apply]
  · have hfn : (fun x : E ↦ lam * ‖x‖ ^ 2) ∘ (Real.sqrt 2⁻¹ • ·) =
        (fun t ↦ (lam / 2) * t) ∘ (fun x ↦ ‖x‖ ^ 2) := by ext z; simp [norm_smul, mul_pow]; ring
    rw [hgauss, Measure.map_map (by fun_prop) (by fun_prop), hfn,
      ← Measure.map_map (by fun_prop) (by fun_prop), stdGaussian_map_norm_sq E,
      finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, ← two_mul, Nat.cast_mul,
      Nat.cast_ofNat, chiSquaredMeasure_eq_gammaMeasure (by positivity),
      mul_div_cancel_left₀ _ two_ne_zero, gammaMeasure_map_const_mul (half_pos hlam)]
    congr 1; field_simp [hlam.ne']

/-! ### Multiple Eavesdroppers Maximum SNR Distribution -/
/-- Real PDF of the maximum of `N` i.i.d. `gammaMeasure M lam⁻¹` random variables. -/
def maxGammaPDFReal (M : ℕ) (lam : ℝ) (N : ℕ) (y : ℝ) : ℝ :=
  (N : ℝ) * (cdf (gammaMeasure (M : ℝ) lam⁻¹) y) ^ (N - 1) * gammaPDFReal (M : ℝ) lam⁻¹ y
/-- Unfolding identity for `maxGammaPDFReal`. -/
theorem maxGammaPDFReal_def (M : ℕ) (lam : ℝ) (N : ℕ) (y : ℝ) : maxGammaPDFReal M lam N y =
    (N : ℝ) * (cdf (gammaMeasure (M : ℝ) lam⁻¹) y) ^ (N - 1) *
      gammaPDFReal (M : ℝ) lam⁻¹ y := by rfl
/-- `maxGammaPDFReal` is measurable. -/
@[fun_prop] theorem measurable_maxGammaPDFReal (M : ℕ) (lam : ℝ) (N : ℕ) :
    Measurable (maxGammaPDFReal M lam N) :=
  .mul (.const_mul ((monotone_cdf _).measurable.pow_const _) _) (measurable_gammaPDFReal _ _)
/-- `maxGammaPDFReal` is nonnegative everywhere for `1 ≤ M` and `0 < lam`. -/
theorem maxGammaPDFReal_nonneg {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (y : ℝ) :
    0 ≤ maxGammaPDFReal M lam N y := mul_nonneg (mul_nonneg (Nat.cast_nonneg N) <|
  pow_nonneg (cdf_nonneg _ y) _) <| gammaPDFReal_nonneg (Nat.cast_pos.mpr hM) (inv_pos.mpr hlam) y
/-- `maxGammaPDFReal` vanishes on the negative half-line. -/
theorem maxGammaPDFReal_of_neg (M : ℕ) (lam : ℝ) (N : ℕ) {y : ℝ} (hy : y < 0) :
    maxGammaPDFReal M lam N y = 0 := by simp [maxGammaPDFReal_def, gammaPDFReal, hy.not_ge]
/-- `maxGammaPDFReal` is Lebesgue-integrable on `ℝ`. -/
theorem integrable_maxGammaPDFReal {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 0 < lam) (N : ℕ) :
    Integrable (maxGammaPDFReal M lam N) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hlamInv := inv_pos.mpr hlam
  refine ((integrable_gammaPDFReal hMpos hlamInv).const_mul (N : ℝ)).mono'
    (measurable_maxGammaPDFReal M lam N).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (maxGammaPDFReal_nonneg hM hlam N y), maxGammaPDFReal_def]
  simpa using mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg N)
    (pow_le_one₀ (cdf_nonneg _ y) (cdf_le_one _ y))) (gammaPDFReal_nonneg hMpos hlamInv y)
/-- Integral of `maxGammaPDFReal` over `(-∞, y]` equals `(cdf (gammaMeasure M lam⁻¹) y) ^ N`. -/
theorem setIntegral_Iic_maxGammaPDFReal {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    ∫ t in Set.Iic y, maxGammaPDFReal M lam N t = (cdf (gammaMeasure (M : ℝ) lam⁻¹) y) ^ N := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hlamInv := inv_pos.mpr hlam
  have hNne := Nat.ne_of_gt hN; have _ := isProbabilityMeasure_gammaMeasure hMpos hlamInv
  rcases le_or_gt y 0 with hy | hy
  · rw [integral_Iic_eq_integral_Iio, setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      maxGammaPDFReal_of_neg M lam N ((Set.mem_Iio.mp ht).trans_le hy), cdf_gammaMeasure_eq
      hMpos hlamInv, regularizedGamma_eq_zero_of_nonpos_right _ (mul_nonpos_of_nonneg_of_nonpos
      hlamInv.le hy), zero_pow hNne]
  · let F := cdf (gammaMeasure (M : ℝ) lam⁻¹); have hint := integrable_maxGammaPDFReal hM hlam N
    rw [← Set.Iic_union_Ioc_eq_Iic hy.le, setIntegral_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hint.integrableOn hint.integrableOn, integral_Iic_eq_integral_Iio,
      setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ maxGammaPDFReal_of_neg M lam N ht,
      zero_add, ← intervalIntegral.integral_of_le hy.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun u ↦ F u ^ N) hy.le
        ((continuous_cdf_gammaMeasure hMpos hlamInv).continuousOn.pow N) (fun t ht ↦ by
          have hder : HasDerivAt (fun u ↦ F u ^ N)
              ((N : ℝ) * F t ^ (N - 1) * gammaPDFReal (M : ℝ) lam⁻¹ t) t :=
            (hasDerivAt_cdf_of_eq_withDensity (gammaMeasure_eq_withDensity_ofReal _ _)
              (measurable_gammaPDFReal _ _).aemeasurable (ae_of_all _ (gammaPDFReal_nonneg hMpos
                hlamInv)) ((continuousOn_gammaPDFReal _ _).continuousAt (Ioi_mem_nhds ht.1))).pow N
          simpa [maxGammaPDFReal_def, F] using hder) hint.intervalIntegrable]
    simp [F, cdf_gammaMeasure_eq hMpos hlamInv, zero_pow hNne]
/-- The total integral of `maxGammaPDFReal` over `ℝ` is `1` for `1 ≤ M`, `1 ≤ N`, `0 < lam`. -/
theorem integral_maxGammaPDFReal {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, maxGammaPDFReal M lam N y = 1 := by
  have hdom := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Iic)
    (fun _ _ h ↦ Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr h))
    (integrable_maxGammaPDFReal hM hlam N).integrableOn
  rw [show (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ by ext t; simp [exists_nat_ge t],
    setIntegral_univ] at hdom
  exact tendsto_nhds_unique (hdom.congr fun n : ℕ ↦ setIntegral_Iic_maxGammaPDFReal hM hN hlam n)
    (by simpa using ((tendsto_cdf_atTop (gammaMeasure (M : ℝ) lam⁻¹)).comp
      tendsto_natCast_atTop_atTop).pow N)
/-- The Lebesgue measure weighted by `maxGammaPDFReal` is a probability measure. -/
theorem isProbabilityMeasure_withDensity_maxGammaPDFReal {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {lam : ℝ} (hlam : 0 < lam) : IsProbabilityMeasure
      (volume.withDensity fun y ↦ ENNReal.ofReal (maxGammaPDFReal M lam N y)) :=
  ⟨by rw [withDensity_apply _ .univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_maxGammaPDFReal hM hlam N) (ae_of_all _ (maxGammaPDFReal_nonneg hM hlam N)),
    integral_maxGammaPDFReal hM hN hlam, ENNReal.ofReal_one]⟩
/-- CDF of the `maxGammaPDFReal` density measure equals `(cdf (gammaMeasure M lam⁻¹) y) ^ N`. -/
theorem cdf_withDensity_maxGammaPDFReal {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {lam : ℝ}
    (hlam : 0 < lam) (y : ℝ) :
    cdf (volume.withDensity fun t ↦ ENNReal.ofReal (maxGammaPDFReal M lam N t)) y =
      (cdf (gammaMeasure (M : ℝ) lam⁻¹) y) ^ N := by
  have _ := isProbabilityMeasure_withDensity_maxGammaPDFReal hM hN hlam
  rw [cdf_eq_real, measureReal_withDensity_ofReal (ae_of_all _ (maxGammaPDFReal_nonneg hM hlam N))
    measurableSet_Iic (integrable_maxGammaPDFReal hM hlam N).aemeasurable.restrict]
  exact setIntegral_Iic_maxGammaPDFReal hM hN hlam y
/-- Maximum of `N` i.i.d. `gammaMeasure M lam⁻¹` variables has `maxGammaPDFReal` density law. -/
theorem hasLaw_max_gammaMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 < lam) {γE : Fin N → Ω → ℝ}
    (hindep : iIndepFun γE P) (hlaw : ∀ n, HasLaw (γE n) (gammaMeasure (M : ℝ) lam⁻¹) P) :
    HasLaw (fun ω ↦ Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ γE n ω))
      (volume.withDensity fun y ↦ ENNReal.ofReal (maxGammaPDFReal M lam N y)) P := by
  have _ := isProbabilityMeasure_gammaMeasure (Nat.cast_pos.mpr hM) (inv_pos.mpr hlam)
  have _ := isProbabilityMeasure_withDensity_maxGammaPDFReal hM hN hlam
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; have _ := (hlaw ⟨0, hN⟩).isProbabilityMeasure
  refine ⟨by simp_rw [Finset.sup'_univ_eq_ciSup]; exact .iSup fun n ↦ (hlaw n).aemeasurable,
    Measure.eq_of_cdf _ _ (by ext y; rw [cdf_max_iid hindep hlaw y, Fintype.card_fin,
      cdf_withDensity_maxGammaPDFReal hM hN hlam y])⟩

/-! ### General Ratio CDF, Secrecy Rate, SOP, and ESR Identities -/
section RatioCDF
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℝ} {fY : ℝ → ℝ}
private lemma measureReal_le_comp_of_indepFun (hXY : IndepFun X Y P) (hX_meas : AEMeasurable X P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P)
    (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hfY_nn : ∀ y, 0 ≤ fY y) (hfY_meas : AEMeasurable fY volume)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    P.real {ω | X ω ≤ φ (Y ω)} = ∫ y in Set.Ioi (0 : ℝ), cdf (P.map X) (φ y) * fY y := by
  let A : Set (ℝ × ℝ) := {p | p.1 ≤ φ p.2}
  have hA : MeasurableSet A := measurableSet_le measurable_fst (hφ.comp measurable_snd)
  have _ := (Measure.isProbabilityMeasure_map_iff hX_meas).mpr ‹_›
  have _ := (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr ‹_›
  have hg_int : Integrable (fun y ↦ cdf (P.map X) (φ y) * fY y) :=
    (integrable_of_eq_withDensity hY.map_eq hfY_meas (ae_of_all _ hfY_nn)).mono'
      ((((monotone_cdf _).measurable.comp hφ).aemeasurable.mul hfY_meas).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (mul_nonneg (cdf_nonneg _ _) (hfY_nn y))).symm ▸
        mul_le_of_le_one_left (hfY_nn y) (cdf_le_one _ _))
  have hzero : ∀ᵐ y ∂volume.restrict (Set.Ioi 0)ᶜ, cdf (P.map X) (φ y) * fY y = 0 := by
    rw [Set.compl_Ioi, ← Measure.restrict_congr_set Iio_ae_eq_Iic]
    filter_upwards [(lintegral_eq_zero_iff' hfY_meas.ennreal_ofReal.restrict).mp (by
      rw [← withDensity_apply _ measurableSet_Iio, ← hY.map_eq, Measure.map_apply_of_aemeasurable
        hY.aemeasurable measurableSet_Iio, measure_eq_zero_iff_ae_notMem]
      exact hY_nn.mono fun _ h ↦ not_lt.mpr h)] with y hy
    simp [le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (hfY_nn y)]
  suffices h : P.real {ω | X ω ≤ φ (Y ω)} = ∫ y, cdf (P.map X) (φ y) * fY y by
    rw [h, ← integral_add_compl measurableSet_Ioi hg_int, integral_eq_zero_of_ae hzero, add_zero]
  rw [show {ω | X ω ≤ φ (Y ω)} = (fun ω ↦ (X ω, Y ω)) ⁻¹' A from rfl,
    ← map_measureReal_apply_of_aemeasurable (hX_meas.prodMk hY.aemeasurable) hA,
    hXY.map_prod_eq_prod_map_map hX_meas hY.aemeasurable, ← integral_indicator_one hA,
    integral_prod_symm (fun p : ℝ × ℝ ↦ A.indicator 1 p) ((integrable_const 1).indicator hA),
    hY.map_eq, integral_withDensity_ofReal hfY_meas (ae_of_all _ hfY_nn)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_); dsimp only
  rw [show (fun x ↦ A.indicator (1 : ℝ × ℝ → ℝ) (x, y)) = (Set.Iic (φ y)).indicator 1 by
    ext x; by_cases hx : x ≤ φ y <;> simp [A, hx],
    integral_indicator_one measurableSet_Iic, cdf_eq_real, smul_eq_mul, mul_comm]
/-- CDF of `(1 + X) / (1 + Y)` for independent `X, Y` when `Y ≥ 0` a.e. has density `fY`. -/
theorem cdf_one_add_div_one_add (hXY : IndepFun X Y P) (hX_meas : AEMeasurable X P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P)
    (hY_nn : ∀ᵐ ω ∂P, 0 ≤ Y ω) (hfY_nn : ∀ y, 0 ≤ fY y) (hfY_meas : AEMeasurable fY volume)
    (x : ℝ) : cdf (P.map fun ω ↦ (1 + X ω) / (1 + Y ω)) x =
      ∫ y in Set.Ioi (0 : ℝ), cdf (P.map X) (x * (1 + y) - 1) * fY y := by
  have hae : {ω | (1 + X ω) / (1 + Y ω) ≤ x} =ᵐ[P] {ω | X ω ≤ x * (1 + Y ω) - 1} := by
    filter_upwards [hY_nn] with ω hω
    exact (div_le_iff₀ (by linarith)).trans (by constructor <;> intro h <;> linarith)
  rw [Measure.cdf_map P (fun ω ↦ (1 + X ω) / (1 + Y ω))
    ((aemeasurable_const.add hX_meas).div (aemeasurable_const.add hY.aemeasurable))]
  exact (measureReal_congr hae).trans (measureReal_le_comp_of_indepFun hXY hX_meas hY hY_nn
    hfY_nn hfY_meas (by fun_prop : Measurable fun y : ℝ ↦ x * (1 + y) - 1))
/-- High-SNR CDF of `X / Y` for independent `X, Y` when `Y > 0` a.e. has density `fY`. -/
theorem cdf_div_of_indepFun (hXY : IndepFun X Y P) (hX_meas : AEMeasurable X P)
    (hY : HasLaw Y (volume.withDensity fun y ↦ ENNReal.ofReal (fY y)) P)
    (hY_pos : ∀ᵐ ω ∂P, 0 < Y ω) (hfY_nn : ∀ y, 0 ≤ fY y) (hfY_meas : AEMeasurable fY volume)
    (x : ℝ) : cdf (P.map fun ω ↦ X ω / Y ω) x =
      ∫ y in Set.Ioi (0 : ℝ), cdf (P.map X) (x * y) * fY y := by
  have hae : {ω | X ω / Y ω ≤ x} =ᵐ[P] {ω | X ω ≤ x * Y ω} :=
    hY_pos.mono fun _ hω ↦ div_le_iff₀ hω
  rw [Measure.cdf_map P (fun ω ↦ X ω / Y ω) (hX_meas.div hY.aemeasurable)]
  exact (measureReal_congr hae).trans (measureReal_le_comp_of_indepFun hXY hX_meas hY
    (hY_pos.mono fun _ h ↦ h.le) hfY_nn hfY_meas (measurable_const_mul x))
end RatioCDF
/-- Instantaneous secrecy rate `max 0 (log₂ Γ)` for secrecy SNR `Γ`. -/
def secrecyRate (Γ : ℝ) : ℝ := max 0 (Real.log Γ / Real.log 2)
/-- Unfolding identity for `secrecyRate`. -/
theorem secrecyRate_def (Γ : ℝ) : secrecyRate Γ = max 0 (Real.log Γ / Real.log 2) := by rfl
/-- `secrecyRate` is always nonnegative. -/
theorem secrecyRate_nonneg (Γ : ℝ) : 0 ≤ secrecyRate Γ := by simp [secrecyRate_def]
/-- `secrecyRate` vanishes for `0 ≤ Γ ≤ 1`. -/
@[simp] theorem secrecyRate_of_le_one {Γ : ℝ} (hΓ0 : 0 ≤ Γ) (hΓ1 : Γ ≤ 1) :
    secrecyRate Γ = 0 := max_eq_left <|
  div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hΓ0 hΓ1) (Real.log_pos one_lt_two).le
/-- `secrecyRate` equals `log₂ Γ` for `1 ≤ Γ`. -/
theorem secrecyRate_of_one_le {Γ : ℝ} (hΓ : 1 ≤ Γ) : secrecyRate Γ = Real.log Γ / Real.log 2 :=
  max_eq_right (div_nonneg (Real.log_nonneg hΓ) (Real.log_pos one_lt_two).le)
/-- `secrecyRate` is monotone on `[0, ∞)`. -/
theorem secrecyRate_mono_nonneg : MonotoneOn secrecyRate (Set.Ici 0) := fun a ha _ _ hab ↦ by
  rcases le_or_gt a 1 with ha1 | ha1
  · exact (secrecyRate_of_le_one ha ha1).symm ▸ secrecyRate_nonneg _
  · rw [secrecyRate_of_one_le ha1.le, secrecyRate_of_one_le (ha1.le.trans hab)]; gcongr
/-- `secrecyRate Γ ≤ Rth` holds iff `Γ ≤ 2 ^ Rth`, provided `0 ≤ Γ` and `0 ≤ Rth`. -/
theorem secrecyRate_le_iff {Γ Rth : ℝ} (hΓ : 0 ≤ Γ) (hRth : 0 ≤ Rth) :
    secrecyRate Γ ≤ Rth ↔ Γ ≤ (2 : ℝ) ^ Rth := by
  rcases hΓ.eq_or_lt with rfl | hΓpos
  · simp [hRth, Real.rpow_nonneg zero_le_two]
  · rw [secrecyRate_def, max_le_iff, and_iff_right hRth, div_le_iff₀ (Real.log_pos one_lt_two),
      ← Real.log_rpow zero_lt_two Rth, Real.log_le_log_iff hΓpos (by positivity)]
/-- `secrecyRate` is measurable. -/
@[fun_prop] theorem measurable_secrecyRate : Measurable secrecyRate := by
  unfold secrecyRate; exact measurable_const.max (Real.measurable_log.div_const _)
/-- The natural logarithm is integrable under every positive-shape, positive-rate Gamma law. -/
theorem integrable_log_gammaMeasure {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable Real.log (gammaMeasure a r) := by
  refine (((integrable_pow_gammaMeasure ha hr 1).congr (ae_of_all _ fun x ↦ pow_one x)).add
    (((integrable_rpow_gammaMeasure_iff ha hr (-(a / 2))).2 (by linarith)).const_mul
      (2 / a))).mono' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [ae_pos_gammaMeasure a r] with x hx
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (-(a / 2)))
  rw [Real.log_rpow hx] at h1; dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
  have hmul : 2 / a * (a / 2 * (-Real.log x)) = -Real.log x := by field_simp [ha.ne']
  have hle : a / 2 * (-Real.log x) ≤ x ^ (-(a / 2)) := by linarith
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 / a by positivity)],
    by nlinarith [Real.log_le_sub_one_of_pos hx,
      mul_nonneg (show 0 ≤ 2 / a by positivity) (Real.rpow_nonneg hx.le (-(a / 2)))]⟩
section SampleSpaceMetrics
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Secrecy outage probability (SOP) at target rate `Rth`. -/
def sop (P : Measure Ω) (Γ : Ω → ℝ) (Rth : ℝ) : ℝ := P.real {ω | secrecyRate (Γ ω) ≤ Rth}
/-- Unfolding identity for `sop`. -/
theorem sop_def (P : Measure Ω) (Γ : Ω → ℝ) (Rth : ℝ) :
    sop P Γ Rth = P.real {ω | secrecyRate (Γ ω) ≤ Rth} := by rfl
/-- Ergodic secrecy rate (ESR) of secrecy SNR `Γ`. -/
def esr (P : Measure Ω) (Γ : Ω → ℝ) : ℝ := ∫ ω, secrecyRate (Γ ω) ∂P
/-- Unfolding identity for `esr`. -/
theorem esr_def (P : Measure Ω) (Γ : Ω → ℝ) : esr P Γ = ∫ ω, secrecyRate (Γ ω) ∂P := by rfl
variable {P : Measure Ω}
/-- SOP at nonnegative threshold `Rth` equals the CDF of `Γ` evaluated at `2 ^ Rth`. -/
theorem sop_eq_cdf [IsProbabilityMeasure P] {Γ : Ω → ℝ} (hΓ_nn : ∀ᵐ ω ∂P, 0 ≤ Γ ω)
    (hΓ_meas : AEMeasurable Γ P) {Rth : ℝ} (hRth : 0 ≤ Rth) :
    sop P Γ Rth = cdf (P.map Γ) ((2 : ℝ) ^ Rth) := by
  have hae : {ω | secrecyRate (Γ ω) ≤ Rth} =ᵐ[P] {ω | Γ ω ≤ (2 : ℝ) ^ Rth} :=
    hΓ_nn.mono fun _ hω ↦ secrecyRate_le_iff hω hRth
  rw [sop_def, measureReal_congr hae, Measure.cdf_map P Γ hΓ_meas]; rfl
/-- Integral identity expressing ESR via the complementary CDF of `Γ` on `(1, ∞)`. -/
theorem esr_eq_integral_one_sub_cdf [IsProbabilityMeasure P] {Γ : Ω → ℝ}
    (hΓ_nn : ∀ᵐ ω ∂P, 0 ≤ Γ ω) (hΓ_meas : AEMeasurable Γ P)
    (hInt : Integrable (fun ω ↦ secrecyRate (Γ ω)) P) :
    esr P Γ = (Real.log 2)⁻¹ * ∫ x in Set.Ioi (1 : ℝ), (1 - cdf (P.map Γ) x) / x := by
  have hlog2 := Real.log_pos one_lt_two; let φ : ℝ → ℝ := fun t ↦ Real.exp (t * Real.log 2)
  have _ := (Measure.isProbabilityMeasure_map_iff hΓ_meas).mpr ‹_›
  rw [esr_def, hInt.integral_eq_integral_meas_lt (ae_of_all P fun _ ↦ secrecyRate_nonneg _),
    setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ by
      have hae : {ω | t < secrecyRate (Γ ω)} =ᵐ[P] Γ ⁻¹' Set.Ioi (φ t) := by
        filter_upwards [hΓ_nn] with ω hω
        simp only [Set.mem_preimage, Set.mem_Ioi, ← not_le,
          secrecyRate_le_iff hω ht.le, Real.rpow_def_of_pos zero_lt_two, mul_comm, φ]
      rw [measureReal_congr hae, ← map_measureReal_apply_of_aemeasurable hΓ_meas
        measurableSet_Ioi, Measure.measureReal_Ioi_eq_one_sub_cdf]),
    ← show φ '' Set.Ioi (0 : ℝ) = Set.Ioi (1 : ℝ) from by
      ext x; exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ Real.one_lt_exp_iff.mpr (mul_pos ht hlog2), fun hx ↦
        ⟨Real.log x / Real.log 2, div_pos (Real.log_pos hx) hlog2, by
          simp [φ, div_mul_cancel₀ _ hlog2.ne', Real.exp_log (zero_lt_one.trans hx)]⟩⟩,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun t _ ↦ by
      simpa [φ, mul_comm] using (((hasDerivAt_id t).mul_const (Real.log 2)).exp).hasDerivWithinAt)
      (fun _ _ _ _ hab ↦ mul_right_cancel₀ hlog2.ne' (Real.exp_injective hab))]
  symm; rw [inv_mul_eq_div, div_eq_iff hlog2.ne', mul_comm _ (Real.log 2), ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
    rw [smul_eq_mul, abs_of_pos (mul_pos hlog2 (Real.exp_pos _)), mul_assoc,
      mul_div_cancel₀ _ (Real.exp_pos _).ne']
/-- Integrability of `secrecyRate (Γ ω)` when `0 ≤ Γ ≤ 1 + B` a.e. for integrable `B ≥ 0`. -/
theorem integrable_secrecyRate_of_le_one_add {Γ B : Ω → ℝ} (hΓ_nn : ∀ᵐ ω ∂P, 0 ≤ Γ ω)
    (hΓ_meas : AEMeasurable Γ P) (hB_int : Integrable B P) (hB_nn : ∀ᵐ ω ∂P, 0 ≤ B ω)
    (hle : ∀ᵐ ω ∂P, Γ ω ≤ 1 + B ω) : Integrable (fun ω ↦ secrecyRate (Γ ω)) P := by
  have hlog2 := Real.log_pos one_lt_two
  refine (hB_int.const_mul (Real.log 2)⁻¹).mono'
    (measurable_secrecyRate.comp_aemeasurable hΓ_meas).aestronglyMeasurable ?_
  filter_upwards [hΓ_nn, hB_nn, hle] with ω hΓω hBω hleω
  rw [Real.norm_of_nonneg (secrecyRate_nonneg _), inv_mul_eq_div, secrecyRate_def]
  refine max_le (div_nonneg hBω hlog2.le) (div_le_div_of_nonneg_right ?_ hlog2.le)
  refine hΓω.eq_or_lt.elim (fun h0 ↦ by simp [← h0, hBω]) fun hpos ↦ by
    linarith [Real.log_le_log hpos hleω, Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + B ω)]
/-- Integrability of `secrecyRate Γ` when `0 ≤ Γ ≤ B / Z` a.e. (`B ≥ 0`, `log Z` integrable). -/
theorem integrable_secrecyRate_of_le_div {Γ B Z : Ω → ℝ} (hΓ_nn : ∀ᵐ ω ∂P, 0 ≤ Γ ω)
    (hΓ_meas : AEMeasurable Γ P) (hB_int : Integrable B P) (hB_nn : ∀ᵐ ω ∂P, 0 ≤ B ω)
    (hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω) (hZ_log : Integrable (fun ω ↦ Real.log (Z ω)) P)
    (hle : ∀ᵐ ω ∂P, Γ ω ≤ B ω / Z ω) : Integrable (fun ω ↦ secrecyRate (Γ ω)) P := by
  have hlog2 := Real.log_pos one_lt_two
  refine ((hB_int.add hZ_log.norm).const_mul (Real.log 2)⁻¹).mono'
    (measurable_secrecyRate.comp_aemeasurable hΓ_meas).aestronglyMeasurable ?_
  filter_upwards [hΓ_nn, hB_nn, hZ_pos, hle] with ω hΓω hBω hZω hleω
  rw [Real.norm_of_nonneg (secrecyRate_nonneg _), inv_mul_eq_div, secrecyRate_def]
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  refine max_le (div_nonneg (add_nonneg hBω (abs_nonneg _)) hlog2.le)
    (div_le_div_of_nonneg_right ?_ hlog2.le)
  rcases hΓω.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]; positivity
  · have hBp := (div_pos_iff_of_pos_right hZω).mp (hpos.trans_le hleω)
    linarith [(Real.log_le_log hpos hleω).trans_eq (Real.log_div hBp.ne' hZω.ne'),
      Real.log_le_sub_one_of_pos hBp, neg_le_abs (Real.log (Z ω))]
private lemma integrable_of_mem_finset {ι : Type*} [Finite ι] {f : Ω → ℝ} {g : ι → Ω → ℝ}
    (hf : AEMeasurable f P) (hg : ∀ i, Integrable (g i) P) (hmem : ∀ ω, ∃ i, f ω = g i ω) :
    Integrable f P := let _ := Fintype.ofFinite ι; (integrable_finsetSum Finset.univ fun i _ ↦
      (hg i).norm).mono' hf.aestronglyMeasurable (ae_of_all P fun ω ↦ let ⟨i, hi⟩ := hmem ω; hi ▸
    Finset.single_le_sum (f := fun i ↦ ‖g i ω‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
/-- The finite maximum of integrable real random variables is integrable. -/
theorem integrable_sup'_of_integrable {ι : Type*} [Fintype ι] [Nonempty ι] {Z : ι → Ω → ℝ}
    (hZ : ∀ i, Integrable (Z i) P) :
    Integrable (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω)) P :=
  integrable_of_mem_finset (by simp_rw [Finset.sup'_univ_eq_ciSup]; exact .iSup fun i ↦
    (hZ i).aemeasurable) hZ fun ω ↦ let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' _ _; ⟨i, hi⟩
/-- `Real.log` of the finite minimum of variables with integrable logarithms is integrable. -/
theorem integrable_log_inf_of_integrable_log {ι : Type*} [Fintype ι] [Nonempty ι]
    {Z : ι → Ω → ℝ} (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_log : ∀ i, Integrable (fun ω ↦ Real.log (Z i ω)) P) :
    Integrable (fun ω ↦ Real.log (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Z i ω))) P :=
  integrable_of_mem_finset (Real.measurable_log.comp_aemeasurable <| by
    simp_rw [Finset.inf'_univ_eq_ciInf]; exact .iInf hZ_meas) hZ_log fun ω ↦
    let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' _ _; ⟨i, congrArg Real.log hi⟩
/-- `Real.log` of the finite maximum of variables with integrable logarithms is integrable. -/
theorem integrable_log_sup_of_integrable_log {ι : Type*} [Fintype ι] [Nonempty ι]
    {Z : ι → Ω → ℝ} (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    (hZ_log : ∀ i, Integrable (fun ω ↦ Real.log (Z i ω)) P) :
    Integrable (fun ω ↦ Real.log (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Z i ω))) P :=
  integrable_of_mem_finset (Real.measurable_log.comp_aemeasurable <| by
    simp_rw [Finset.sup'_univ_eq_ciSup]; exact .iSup hZ_meas) hZ_log fun ω ↦
    let ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' _ _; ⟨i, congrArg Real.log hi⟩
end SampleSpaceMetrics

/-! ### Backhaul Mixtures and KA/KU Selection Primitives -/
/-- Multiplying `X ~ μ` by independent `ind ~ Ber(1, 0, zeta)` yields an `atomMixture` law. -/
theorem hasLaw_mul_bernoulli_atomMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ind : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {zeta : unitInterval}
    (hXI : IndepFun X ind P) (hX : HasLaw X μ P) (hI : HasLaw ind Ber((1 : ℝ), 0, zeta) P) :
    HasLaw (fun ω ↦ X ω * ind ω) (μ.atomMixture 0 (unitInterval.symm zeta)) P := by
  have _ := hX.isProbabilityMeasure; let m : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
  refine ⟨hX.aemeasurable.mul hI.aemeasurable, ?_⟩
  rw [show (fun ω ↦ X ω * ind ω) = m ∘ fun ω ↦ (X ω, ind ω) from rfl,
    ← AEMeasurable.map_map_of_aemeasurable measurable_mul.aemeasurable
      (hX.aemeasurable.prodMk hI.aemeasurable),
    hXI.map_prod_eq_prod_map_map hX.aemeasurable hI.aemeasurable, hX.map_eq, hI.map_eq]
  ext s hs; have hs' := measurable_mul hs
  rw [Measure.map_apply measurable_mul hs, Measure.prod_apply_symm hs',
    Measure.atomMixture_apply _ _ _ hs, bernoulliMeasure_def, lintegral_add_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_measure_prodMk_right hs')]
  rw [show μ ((fun x : ℝ ↦ (x, (0 : ℝ))) ⁻¹' m ⁻¹' s) = s.indicator 1 0 from by
      by_cases hs0 : (0 : ℝ) ∈ s <;> simp [Set.preimage, m, hs0],
    show μ ((fun x : ℝ ↦ (x, (1 : ℝ))) ⁻¹' m ⁻¹' s) = μ s from by congr 1; ext; simp [m]]
  simp [ENNReal.smul_def, ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal,
    unitInterval.coe_symm_eq, add_comm]
/-- For `x ≥ 0`, the CDF of `X * ind` equals `(1 - zeta) + zeta * cdf μ x`. -/
theorem cdf_mul_bernoulli_atomMixture {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X ind : Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {zeta : unitInterval}
    (hXI : IndepFun X ind P) (hX : HasLaw X μ P) (hI : HasLaw ind Ber((1 : ℝ), 0, zeta) P)
    {x : ℝ} (hx : 0 ≤ x) :
    cdf (P.map fun ω ↦ X ω * ind ω) x = (1 - (zeta : ℝ)) + (zeta : ℝ) * cdf μ x := by
  rw [(hasLaw_mul_bernoulli_atomMixture hXI hX hI).map_eq, μ.cdf_atomMixture]; simp [hx]
/-- Deterministic measurable argmax index on `Fin K → ℝ` for `1 ≤ K` (least maximizing index). -/
def argmaxFin {K : ℕ} (hK : 1 ≤ K) (v : Fin K → ℝ) : Fin K :=
  (Finset.univ.filter fun k ↦ v k = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ v).min' <|
    let ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ v
    ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
/-- `argmaxFin` attains the maximum over `Fin K`. -/
theorem argmaxFin_spec {K : ℕ} (hK : 1 ≤ K) (v : Fin K → ℝ) :
    v (argmaxFin hK v) = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ v :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun k : Fin K ↦
    v k = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ v) _)).2
/-- `argmaxFin` is measurable. -/
@[fun_prop] theorem measurable_argmaxFin {K : ℕ} (hK : 1 ≤ K) : Measurable (argmaxFin hK) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hs : argmaxFin hK ⁻¹' {k} =
      (⋂ j : Fin K, ⋂ _ : j < k, {v | v j < v k}) ∩ ⋂ j : Fin K, {v | v j ≤ v k} := by
    ext v; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]; refine ⟨fun hk ↦ ?_, fun ⟨hlt, hle⟩ ↦ ?_⟩
    · subst hk; have hm := argmaxFin_spec hK v; exact ⟨fun j hj ↦ lt_of_le_of_ne (hm ▸
        Finset.le_sup' v (Finset.mem_univ j)) fun h ↦ not_lt_of_ge (Finset.min'_le _ j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.trans hm⟩)) hj, fun j ↦ hm ▸ Finset.le_sup'
        v (Finset.mem_univ j)⟩
    · have hsup : v k = Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ v := le_antisymm
        (Finset.le_sup' v (Finset.mem_univ k)) (Finset.sup'_le _ _ fun j _ ↦ hle j)
      exact le_antisymm (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsup⟩))
        (Finset.le_min' _ _ k fun j hj ↦ by_contra fun hjk ↦ (hlt j (not_le.mp hjk)).ne
          ((Finset.mem_filter.mp hj).2.trans hsup.symm))
  exact hs ▸ (MeasurableSet.iInter fun j ↦ .iInter fun _ ↦ measurableSet_lt
    (measurable_pi_apply j) (measurable_pi_apply k)).inter
    (.iInter fun j ↦ measurableSet_le (measurable_pi_apply j) (measurable_pi_apply k))
/-- For `X ⟂ᵢ Y` with `Y k ~ ν`, `Y (kStar (X ω)) ω` has law `ν` and is independent of `X`. -/
theorem hasLaw_and_indepFun_eval_selector {Ω α β ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [Finite ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure β}
    [IsProbabilityMeasure ν] {X : Ω → α} {Y : ι → Ω → β} (hX : AEMeasurable X P)
    (hY : ∀ k, HasLaw (Y k) ν P) (hXY : IndepFun X (fun ω k ↦ Y k ω) P)
    {kStar : α → ι} (hkStar : Measurable kStar) :
    HasLaw (fun ω ↦ Y (kStar (X ω)) ω) ν P ∧ IndepFun X (fun ω ↦ Y (kStar (X ω)) ω) P := by
  let Z : Ω → β := fun ω ↦ Y (kStar (X ω)) ω; let Yvec : Ω → ι → β := fun ω k ↦ Y k ω
  let f : α × (ι → β) → α × β := fun p ↦ (p.1, p.2 (kStar p.1))
  have heval : Measurable (fun p : α × (ι → β) ↦ p.2 (kStar p.1)) := fun _ hB ↦ by
    convert MeasurableSet.iUnion fun k ↦ (hkStar (.singleton k)).prod (measurable_pi_apply k hB)
    ext ⟨a, g⟩; simp
  have hf : Measurable f := measurable_fst.prodMk heval
  have hYvec : AEMeasurable Yvec P := aemeasurable_pi_iff.mpr fun k ↦ (hY k).aemeasurable
  have hZ : AEMeasurable Z P := heval.aemeasurable.comp_aemeasurable (hX.prodMk hYvec)
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have _ := (Measure.isProbabilityMeasure_map_iff hYvec).mpr ‹_›
  have hjoint : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod ν := by
    refine (Measure.prod_eq fun A B hA hB ↦ ?_).symm
    rw [show (fun ω ↦ (X ω, Z ω)) = f ∘ fun ω ↦ (X ω, Yvec ω) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hX.prodMk hYvec),
      hXY.map_prod_eq_prod_map_map hX hYvec, Measure.map_apply hf (hA.prod hB),
      Measure.prod_apply (hf (hA.prod hB))]
    simp_rw [show ∀ a, (P.map Yvec) (Prod.mk a ⁻¹' (f ⁻¹' (A ×ˢ B))) =
        A.indicator (fun _ ↦ ν B) a from fun a ↦ by
      by_cases ha : a ∈ A
      · rw [show Prod.mk a ⁻¹' (f ⁻¹' (A ×ˢ B)) = (fun g : ι → β ↦ g (kStar a)) ⁻¹' B
            by ext g; simp [f, ha], Set.indicator_of_mem ha, ← Measure.map_apply
          (measurable_pi_apply _) hB, AEMeasurable.map_map_of_aemeasurable
          (measurable_pi_apply _).aemeasurable hYvec]
        exact congrArg (fun μ : Measure β ↦ μ B) (hY (kStar a)).map_eq
      · simp [Set.preimage, f, ha], lintegral_indicator hA, setLIntegral_const, mul_comm]
  have hZlaw : P.map Z = ν := by simpa [Function.comp_def, hjoint] using
    (AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hX.prodMk hZ)).symm
  exact ⟨⟨hZ, hZlaw⟩, (indepFun_iff_map_prod_eq_prod_map_map hX hZ).mpr (by rw [hjoint, hZlaw])⟩
section SelectorWrappers
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
/-- For `X ⟂ᵢ Y` with `Y k ~ ν` and measurable `kStar`, `ω ↦ Y (kStar X) ω` has law `ν`. -/
theorem hasLaw_eval_argmax_of_indepFun {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X Y : Fin K → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P) (hY : ∀ k, HasLaw (Y k) ν P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    {kStar : (Fin K → ℝ) → Fin K} (hkStar : Measurable kStar) :
    HasLaw (fun ω ↦ Y (kStar (fun k ↦ X k ω)) ω) ν P :=
  (hasLaw_and_indepFun_eval_selector (aemeasurable_pi_iff.mpr hX) hY hXY hkStar).1
/-- Under `hasLaw_eval_argmax_of_indepFun`, `Y (kStar X)` is indep. of `X` and `max_k X k`. -/
theorem indepFun_eval_argmax_of_indepFun (hK : 1 ≤ K) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {X Y : Fin K → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P) (hY : ∀ k, HasLaw (Y k) ν P)
    (hXY : IndepFun (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P)
    {kStar : (Fin K → ℝ) → Fin K} (hkStar : Measurable kStar) :
    IndepFun (fun ω k ↦ X k ω) (fun ω ↦ Y (kStar (fun k ↦ X k ω)) ω) P ∧
      IndepFun (fun ω ↦ Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ X k ω))
        (fun ω ↦ Y (kStar (fun k ↦ X k ω)) ω) P := by
  have hind := (hasLaw_and_indepFun_eval_selector (aemeasurable_pi_iff.mpr hX) hY hXY hkStar).2
  have hsup : Measurable fun x : Fin K → ℝ ↦ Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ x :=
    let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    by simp_rw [Finset.sup'_univ_eq_ciSup]; exact .iSup fun k ↦ measurable_pi_apply k
  exact ⟨hind, hind.comp hsup measurable_id⟩
/-- In KU, `ind (kStar (γD, γE))` has law `Ber(1, 0, zeta)` and is independent of `(γD, γE)`. -/
theorem indepFun_eval_selector_ku {zeta : unitInterval} {γD γE ind : Fin K → Ω → ℝ}
    (hγD : ∀ k, AEMeasurable (γD k) P) (hγE : ∀ k, AEMeasurable (γE k) P)
    (hI : ∀ k, HasLaw (ind k) Ber((1 : ℝ), 0, zeta) P)
    (hindep : IndepFun (fun ω ↦ (fun k ↦ γD k ω, fun k ↦ γE k ω)) (fun ω k ↦ ind k ω) P)
    {kStar : (Fin K → ℝ) × (Fin K → ℝ) → Fin K} (hkStar : Measurable kStar) :
    HasLaw (fun ω ↦ ind (kStar (fun k ↦ γD k ω, fun k ↦ γE k ω)) ω) Ber((1 : ℝ), 0, zeta) P ∧
      IndepFun (fun ω ↦ (fun k ↦ γD k ω, fun k ↦ γE k ω))
        (fun ω ↦ ind (kStar (fun k ↦ γD k ω, fun k ↦ γE k ω)) ω) P :=
  hasLaw_and_indepFun_eval_selector
    ((aemeasurable_pi_iff.mpr hγD).prodMk (aemeasurable_pi_iff.mpr hγE)) hI hindep hkStar
end SelectorWrappers

/-! ### Canonical CSCG Product Probability Space -/
/-- Sample space of the multi-transmitter multi-eavesdropper network with wireless backhaul. -/
abbrev CanonicalCSCGSpace (K N MD ME : ℕ) : Type :=
  (Fin K → Fin MD → ℂ) × (Fin K → Fin N → Fin ME → ℂ) × (Fin K → ℝ)
private abbrev cscgMeas (M : ℕ) := properComplexGaussianMeasure 0 (1 : Matrix (Fin M) (Fin M) ℂ)
private abbrev canonD (K MD : ℕ) := Measure.pi fun _ : Fin K ↦ cscgMeas MD
private abbrev canonEN (N ME : ℕ) := Measure.pi fun _ : Fin N ↦ cscgMeas ME
private abbrev canonE (K N ME : ℕ) := Measure.pi fun _ : Fin K ↦ canonEN N ME
private abbrev canonB (K : ℕ) (z : unitInterval) := Measure.pi fun _ : Fin K ↦ Ber((1 : ℝ), 0, z)
/-- Canonical product probability measure on `CanonicalCSCGSpace K N MD ME`. -/
def canonicalCSCGMeasure (K N MD ME : ℕ) (zeta : unitInterval) :
    Measure (CanonicalCSCGSpace K N MD ME) :=
  (canonD K MD).prod ((canonE K N ME).prod (canonB K zeta))
/-- Unfolding identity for `canonicalCSCGMeasure`. -/
theorem canonicalCSCGMeasure_def (K N MD ME : ℕ) (zeta : unitInterval) :
    canonicalCSCGMeasure K N MD ME zeta =
      (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure 0
        (1 : Matrix (Fin MD) (Fin MD) ℂ)).prod ((Measure.pi fun _ : Fin K ↦ Measure.pi fun
          _ : Fin N ↦ properComplexGaussianMeasure 0 (1 : Matrix (Fin ME) (Fin ME) ℂ)).prod
        (Measure.pi fun _ : Fin K ↦ Ber((1 : ℝ), 0, zeta))) := by rfl
/-- `canonicalCSCGMeasure` is a probability measure. -/
scoped instance isProbabilityMeasure_canonicalCSCGMeasure (K N MD ME : ℕ) (zeta : unitInterval) :
    IsProbabilityMeasure (canonicalCSCGMeasure K N MD ME zeta) := by
  unfold canonicalCSCGMeasure; infer_instance
private lemma mp_pi_prod {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSpace (β i)] (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : (∀ j, α j) × (∀ j, β j) ↦ fun i ↦ (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi fun i ↦ (μ i).prod (ν i)) := by
  let e : (∀ j, α j) × (∀ j, β j) → ∀ i, α i × β i := fun p i ↦ (p.1 i, p.2 i)
  refine ⟨by fun_prop, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply (by fun_prop) (.univ_pi hs),
    Measure.prod_apply ((by fun_prop : Measurable e) (.univ_pi hs))]
  simp_rw [show ∀ x, (Measure.pi ν) (Prod.mk x ⁻¹' (e ⁻¹' Set.univ.pi s)) = ∏ i, ν i
      (Prod.mk (x i) ⁻¹' s i) from fun x ↦ by rw [show Prod.mk x ⁻¹' (e ⁻¹' Set.univ.pi s) =
        Set.univ.pi fun i ↦ Prod.mk (x i) ⁻¹' s i by ext; simp [e], Measure.pi_pi],
    lintegral_fintype_prod_eq_prod μ fun i ↦ measurable_measure_prodMk_left (hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.prod_apply (hs i)).symm
private lemma indepFun_fst_snd_of_mp {Ω Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {e : Ω → Ω₁ × Ω₂} (he : MeasurePreserving e P (μ₁.prod μ₂))
    {f : Ω₁ → α} {g : Ω₂ → β} (hf : Measurable f) (hg : Measurable g) :
    IndepFun (fun ω ↦ f (e ω).1) (fun ω ↦ g (e ω).2) P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s t hs ht
  have h1 : MeasurableSet (Prod.fst ⁻¹' (f ⁻¹' s) : Set (Ω₁ × Ω₂)) := measurable_fst (hf hs)
  have h2 : MeasurableSet (Prod.snd ⁻¹' (g ⁻¹' t) : Set (Ω₁ × Ω₂)) := measurable_snd (hg ht)
  change P (e ⁻¹' ((Prod.fst ⁻¹' (f ⁻¹' s)) ∩ (Prod.snd ⁻¹' (g ⁻¹' t)))) =
    P (e ⁻¹' (Prod.fst ⁻¹' (f ⁻¹' s))) * P (e ⁻¹' (Prod.snd ⁻¹' (g ⁻¹' t)))
  rw [he.measure_preimage (h1.inter h2).nullMeasurableSet, he.measure_preimage h1.nullMeasurableSet,
    he.measure_preimage h2.nullMeasurableSet]
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp (indepFun_prod hf hg)) s t hs ht
private lemma iIndepFun_comp_mp {Ω Ω' ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [∀ i, MeasurableSpace (β i)] {P : Measure Ω} {Q : Measure Ω'}
    {e : Ω → Ω'} (he : MeasurePreserving e P Q) {f : ∀ i, Ω' → β i}
    (hm : ∀ i, Measurable (f i)) (hf : iIndepFun f Q) : iIndepFun (fun i ω ↦ f i (e ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf ⊢; intro S s hs
  have hS : ∀ i ∈ S, MeasurableSet (f i ⁻¹' s i) := fun i hi ↦ hm i (hs i hi)
  rw [show (⋂ i ∈ S, (fun ω ↦ f i (e ω)) ⁻¹' s i) = e ⁻¹' (⋂ i ∈ S, f i ⁻¹' s i) by ext; simp,
    he.measure_preimage (Finset.measurableSet_biInter S hS).nullMeasurableSet, hf S hs]
  exact Finset.prod_congr rfl fun i hi ↦ (he.measure_preimage (hS i hi).nullMeasurableSet).symm
private lemma measurable_eaveMap {K N ME : ℕ} (hN : 1 ≤ N) (lamE : ℝ) :
    Measurable fun q : Fin K → Fin N → Fin ME → ℂ ↦ fun k ↦
      Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ lamE * ∑ j, ‖q k n j‖ ^ 2) :=
  measurable_pi_iff.mpr fun _ ↦ let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; by
    simp_rw [Finset.sup'_univ_eq_ciSup]; exact .iSup fun _ ↦ by fun_prop
section Canonical
variable {K N MD ME : ℕ}
/-- Destination link SNR for transmitter `k` on `CanonicalCSCGSpace`. -/
def destSNR (lamD : ℝ) (k : Fin K) (ω : CanonicalCSCGSpace K N MD ME) : ℝ :=
  lamD * ∑ i, ‖ω.1 k i‖ ^ 2
/-- Unfolding identity for `destSNR`. -/
theorem destSNR_def (lamD : ℝ) (k : Fin K) (ω : CanonicalCSCGSpace K N MD ME) :
    destSNR lamD k ω = lamD * ∑ i, ‖ω.1 k i‖ ^ 2 := by rfl
/-- Individual eavesdropper `(k, n)` link SNR on `CanonicalCSCGSpace`. -/
def eaveLinkSNR (lamE : ℝ) (k : Fin K) (n : Fin N) (ω : CanonicalCSCGSpace K N MD ME) : ℝ :=
  lamE * ∑ j, ‖ω.2.1 k n j‖ ^ 2
/-- Unfolding identity for `eaveLinkSNR`. -/
theorem eaveLinkSNR_def (lamE : ℝ) (k : Fin K) (n : Fin N) (ω : CanonicalCSCGSpace K N MD ME) :
    eaveLinkSNR lamE k n ω = lamE * ∑ j, ‖ω.2.1 k n j‖ ^ 2 := by rfl
/-- Maximum non-colluding eavesdropper SNR for transmitter `k` on `CanonicalCSCGSpace`. -/
def eaveSNR (hN : 1 ≤ N) (lamE : ℝ) (k : Fin K) (ω : CanonicalCSCGSpace K N MD ME) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun n ↦ eaveLinkSNR lamE k n ω)
/-- Unfolding identity for `eaveSNR`. -/
theorem eaveSNR_def (hN : 1 ≤ N) (lamE : ℝ) (k : Fin K) (ω : CanonicalCSCGSpace K N MD ME) :
    eaveSNR hN lamE k ω = Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun n ↦ eaveLinkSNR lamE k n ω) := by rfl
/-- Backhaul activity indicator for transmitter `k` on `CanonicalCSCGSpace`. -/
def backhaulInd (k : Fin K) (ω : CanonicalCSCGSpace K N MD ME) : ℝ := ω.2.2 k
/-- Unfolding identity for `backhaulInd`. -/
theorem backhaulInd_def (k : Fin K) (ω : CanonicalCSCGSpace K N MD ME) :
    backhaulInd k ω = ω.2.2 k := by rfl
/-- On `CanonicalCSCGSpace`, each backhaul indicator `backhaulInd k` has law `Ber(1, 0, zeta)`. -/
theorem hasLaw_backhaulInd_canonical (zeta : unitInterval) (k : Fin K) :
    HasLaw (backhaulInd k) Ber((1 : ℝ), 0, zeta) (canonicalCSCGMeasure K N MD ME zeta) := by
  unfold canonicalCSCGMeasure; exact ((measurePreserving_eval (fun _ ↦ Ber((1 : ℝ), 0, zeta))
    k).comp (measurePreserving_snd.comp measurePreserving_snd)).hasLaw
/-- On `CanonicalCSCGSpace`, `destSNR lamD k` follows `gammaMeasure MD lamD⁻¹`. -/
theorem hasLaw_destSNR_canonical (hMD : 1 ≤ MD) {lamD : ℝ} (hlamD : 0 < lamD)
    (zeta : unitInterval) (k : Fin K) :
    HasLaw (destSNR lamD k) (gammaMeasure (MD : ℝ) lamD⁻¹) (canonicalCSCGMeasure K N MD ME zeta) :=
  hasLaw_cscg_norm_sq_gammaMeasure hMD hlamD <| by
    unfold canonicalCSCGMeasure; exact ((measurePreserving_eval (fun _ ↦ cscgMeas MD) k).comp
      measurePreserving_fst).hasLaw
/-- On `CanonicalCSCGSpace`, `eaveLinkSNR lamE k n` follows `gammaMeasure ME lamE⁻¹`. -/
theorem hasLaw_eaveLinkSNR_canonical (hME : 1 ≤ ME) {lamE : ℝ} (hlamE : 0 < lamE)
    (zeta : unitInterval) (k : Fin K) (n : Fin N) :
    HasLaw (eaveLinkSNR (K := K) (N := N) (MD := MD) (ME := ME) lamE k n)
      (gammaMeasure (ME : ℝ) lamE⁻¹) (canonicalCSCGMeasure K N MD ME zeta) := by
  unfold canonicalCSCGMeasure
  exact hasLaw_cscg_norm_sq_gammaMeasure hME hlamE (((measurePreserving_eval (fun _ ↦ cscgMeas ME)
    n).comp (measurePreserving_eval (fun _ ↦ canonEN N ME) k)).comp
    (measurePreserving_fst.comp measurePreserving_snd)).hasLaw
/-- On `CanonicalCSCGSpace`, `eaveSNR hN lamE k` follows the `maxGammaPDFReal` density law. -/
theorem hasLaw_eaveSNR_canonical (hN : 1 ≤ N) (hME : 1 ≤ ME) {lamE : ℝ} (hlamE : 0 < lamE)
    (zeta : unitInterval) (k : Fin K) :
    HasLaw (eaveSNR (K := K) (N := N) (MD := MD) (ME := ME) hN lamE k)
      (volume.withDensity fun y ↦ ENNReal.ofReal (maxGammaPDFReal ME lamE N y))
      (canonicalCSCGMeasure K N MD ME zeta) :=
  hasLaw_max_gammaMeasure hME hN hlamE (show iIndepFun (fun n ω ↦ eaveLinkSNR lamE k n ω) _ from
    by simpa [canonicalCSCGMeasure, Function.comp_def, eaveLinkSNR_def, canonE] using
      (iIndepFun_comp_mp ((measurePreserving_eval (fun _ ↦ canonEN N ME) k).comp
        (measurePreserving_fst.comp measurePreserving_snd)) (fun n ↦ measurable_pi_apply n)
        (iIndepFun_pi fun _ ↦ aemeasurable_id)).comp
        (fun _ (h : Fin ME → ℂ) ↦ lamE * ∑ j, ‖h j‖ ^ 2) (fun _ ↦ by fun_prop))
    (hasLaw_eaveLinkSNR_canonical hME hlamE zeta k)
/-- On `CanonicalCSCGSpace`, `(destSNR, eaveSNR, backhaulInd)` are mutually independent. -/
theorem iIndepFun_snr_triple_canonical (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) :
    iIndepFun (fun k (ω : CanonicalCSCGSpace K N MD ME) ↦
        (destSNR lamD k ω, (eaveSNR hN lamE k ω, backhaulInd k ω)))
      (canonicalCSCGMeasure K N MD ME zeta) := by
  let φ : (Fin MD → ℂ) × ((Fin N → Fin ME → ℂ) × ℝ) → ℝ × (ℝ × ℝ) := fun p ↦
    (lamD * ∑ i, ‖p.1 i‖ ^ 2, (Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      (fun n ↦ lamE * ∑ j, ‖p.2.1 n j‖ ^ 2), p.2.2))
  have hφ : Measurable φ := by
    let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩; simp_rw [φ, Finset.sup'_univ_eq_ciSup]; fun_prop
  simpa [canonicalCSCGMeasure, Function.comp_def, φ, destSNR_def, eaveSNR_def, eaveLinkSNR_def,
      backhaulInd_def] using (iIndepFun_comp_mp ((mp_pi_prod _ _).comp ((MeasurePreserving.id
    (canonD K MD)).prod (mp_pi_prod _ _))) (fun k ↦ measurable_pi_apply k)
    (iIndepFun_pi fun _ ↦ aemeasurable_id)).comp (fun _ ↦ φ) (fun _ ↦ hφ)
/-- Destination SNRs `destSNR lamD k` are mutually independent across `k : Fin K`. -/
theorem iIndepFun_destSNR_canonical (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) :
    iIndepFun (fun k (ω : CanonicalCSCGSpace K N MD ME) ↦ destSNR lamD k ω)
      (canonicalCSCGMeasure K N MD ME zeta) :=
  (iIndepFun_snr_triple_canonical hN lamD lamE zeta).comp (fun _ ↦ Prod.fst) fun _ ↦ by fun_prop
/-- Maximum eavesdropper SNRs `eaveSNR hN lamE k` are mutually independent across `k : Fin K`. -/
theorem iIndepFun_eaveSNR_canonical (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) :
    iIndepFun (fun k (ω : CanonicalCSCGSpace K N MD ME) ↦ eaveSNR hN lamE k ω)
      (canonicalCSCGMeasure K N MD ME zeta) :=
  (iIndepFun_snr_triple_canonical hN lamD lamE zeta).comp (fun _ p ↦ p.2.1) fun _ ↦ by fun_prop
/-- Backhaul indicators `backhaulInd k` are mutually independent across `k : Fin K`. -/
theorem iIndepFun_backhaulInd_canonical (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) :
    iIndepFun (fun k (ω : CanonicalCSCGSpace K N MD ME) ↦ backhaulInd k ω)
      (canonicalCSCGMeasure K N MD ME zeta) :=
  (iIndepFun_snr_triple_canonical hN lamD lamE zeta).comp (fun _ p ↦ p.2.2) fun _ ↦ by fun_prop
/-- On `CanonicalCSCGSpace`, `destSNR` is independent of `(eaveSNR, backhaulInd)` collectively. -/
theorem indepFun_dest_eave_backhaul_canonical (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) :
    IndepFun (fun ω k ↦ destSNR (N := N) (ME := ME) lamD k ω)
      (fun ω k ↦ (eaveSNR hN lamE k ω, backhaulInd k ω))
      (canonicalCSCGMeasure K N MD ME zeta) := by
  simpa [canonicalCSCGMeasure, destSNR_def, eaveSNR_def, eaveLinkSNR_def, backhaulInd_def] using
    indepFun_prod (by fun_prop : Measurable fun x : Fin K → Fin MD → ℂ ↦ fun k ↦
        lamD * ∑ i, ‖x k i‖ ^ 2) (measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp ((measurable_eaveMap hN lamE).comp measurable_fst)).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
/-- On `CanonicalCSCGSpace`, `(destSNR, eaveSNR)` is independent of `backhaulInd` collectively. -/
theorem indepFun_dest_eave_with_backhaul_canonical (hN : 1 ≤ N) (lamD lamE : ℝ)
    (zeta : unitInterval) :
    IndepFun (fun ω ↦ (fun k ↦ destSNR lamD k ω, fun k ↦ eaveSNR hN lamE k ω))
      (fun ω k ↦ backhaulInd k ω) (canonicalCSCGMeasure K N MD ME zeta) := by
  have hmp : MeasurePreserving (fun ω : CanonicalCSCGSpace K N MD ME ↦ ((ω.1, ω.2.1), ω.2.2))
      (canonicalCSCGMeasure K N MD ME zeta) _ :=
    (measurePreserving_prodAssoc (canonD K MD) (canonE K N ME) (canonB K zeta)).symm
  simpa [destSNR_def, eaveSNR_def, eaveLinkSNR_def, backhaulInd_def] using
    indepFun_fst_snd_of_mp hmp ((by fun_prop : Measurable fun x : Fin K → Fin MD → ℂ ↦ fun k ↦
      lamD * ∑ i, ‖x k i‖ ^ 2).comp measurable_fst |>.prodMk
      ((measurable_eaveMap hN lamE).comp measurable_snd)) measurable_id
/-- On `CanonicalCSCGSpace`, `(destSNR, backhaulInd)` is independent of `eaveSNR` collectively. -/
theorem indepFun_dest_backhaul_eave_canonical (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) :
    IndepFun (fun ω k ↦ (destSNR lamD k ω, backhaulInd k ω))
      (fun ω k ↦ eaveSNR hN lamE k ω) (canonicalCSCGMeasure K N MD ME zeta) := by
  have hmp : MeasurePreserving (fun ω : CanonicalCSCGSpace K N MD ME ↦ ((ω.1, ω.2.2), ω.2.1))
      (canonicalCSCGMeasure K N MD ME zeta) _ :=
    (measurePreserving_prodAssoc (canonD K MD) (canonB K zeta) (canonE K N ME)).symm.comp
      ((MeasurePreserving.id (canonD K MD)).prod Measure.measurePreserving_swap)
  simpa [destSNR_def, eaveSNR_def, eaveLinkSNR_def, backhaulInd_def] using
    indepFun_fst_snd_of_mp hmp (by fun_prop : Measurable fun p : (Fin K → Fin MD → ℂ) ×
      (Fin K → ℝ) ↦ fun k ↦ (lamD * ∑ i, ‖p.1 k i‖ ^ 2, p.2 k)) (measurable_eaveMap hN lamE)
/-- On `CanonicalCSCGSpace`, `destSNR` is independent of `backhaulInd` collectively. -/
theorem indepFun_dest_backhaul_canonical (hN : 1 ≤ N) (lamD lamE : ℝ) (zeta : unitInterval) :
    IndepFun (fun ω k ↦ destSNR (N := N) (ME := ME) lamD k ω)
      (fun ω k ↦ backhaulInd k ω) (canonicalCSCGMeasure K N MD ME zeta) :=
  (indepFun_dest_eave_backhaul_canonical hN lamD lamE zeta).comp measurable_id
    (by fun_prop : Measurable fun p : Fin K → ℝ × ℝ ↦ fun k ↦ (p k).2)
/-- On `CanonicalCSCGSpace`, `destSNR lamD k` is nonnegative everywhere when `0 ≤ lamD`. -/
theorem nonneg_destSNR_canonical {lamD : ℝ} (hlamD : 0 ≤ lamD) (k : Fin K)
    (ω : CanonicalCSCGSpace K N MD ME) : 0 ≤ destSNR lamD k ω :=
  mul_nonneg hlamD (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- On `CanonicalCSCGSpace`, `eaveSNR hN lamE k` is strictly positive almost everywhere. -/
theorem ae_pos_eaveSNR_canonical (hN : 1 ≤ N) (hME : 1 ≤ ME) {lamE : ℝ} (hlamE : 0 < lamE)
    (zeta : unitInterval) (k : Fin K) : ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta,
      0 < eaveSNR (K := K) (N := N) (MD := MD) (ME := ME) hN lamE k ω :=
  have hl := hasLaw_eaveLinkSNR_canonical (MD := MD) hME hlamE zeta k ⟨0, hN⟩
  (ae_of_ae_map hl.aemeasurable (hl.map_eq ▸ ae_pos_gammaMeasure (ME : ℝ) lamE⁻¹)).mono fun ω hω ↦
    hω.trans_le (Finset.le_sup' (f := fun n ↦ eaveLinkSNR lamE k n ω) (Finset.mem_univ ⟨0, hN⟩))
/-- On `CanonicalCSCGSpace`, `backhaulInd k` takes values in `{0, 1}` almost everywhere. -/
theorem backhaulInd_ae_zero_or_one (zeta : unitInterval) (k : Fin K) :
    ∀ᵐ ω ∂canonicalCSCGMeasure K N MD ME zeta, backhaulInd k ω = 0 ∨ backhaulInd k ω = 1 := by
  have hl := hasLaw_backhaulInd_canonical (K := K) (N := N) (MD := MD) (ME := ME) zeta k
  rw [ae_iff, show {ω | ¬(backhaulInd k ω = 0 ∨ backhaulInd k ω = 1)} =
      backhaulInd k ⁻¹' ({(0 : ℝ), 1} : Set ℝ)ᶜ by ext; simp,
    ← Measure.map_apply_of_aemeasurable hl.aemeasurable (by measurability), hl.map_eq,
    bernoulliMeasure_def]; simp
end Canonical
end
end Papers.arxiv_2212_11543
end
