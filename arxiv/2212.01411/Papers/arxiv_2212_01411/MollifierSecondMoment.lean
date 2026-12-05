module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2212_01411.Defs

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2212_01411.MollifierSecondMomentEuler
import Papers.arxiv_2212_01411.MollifierSecondMomentPrep
import Papers.arxiv_2212_01411.PrimeCovarianceSums
import Papers.arxiv_2212_01411.SelbergIntegral
import TauCeti.NumberTheory.LSeries.RiemannZeta

/-!
# Mollifier Second Moment and Mollifying Step (Lemma 2 and Proposition 2)

This module proves Lemma 2 and Proposition 2 of Asher Roberts (`arXiv:2212.01411`), combining
the dyadic first
moment (`MollifierSecondMomentPrep`), Selberg's twisted second moment (`SelbergIntegral`), and
the two-stage powerset/Euler-product estimates (`MollifierSecondMomentEuler`,
`PrimeCovarianceSums`) under standard Lean axioms.

## Main declarations

- `SelbergCLT.exists_integral_dyadic_norm_zeta_mul_mollifier_sub_one_sq_le`:
  uniform dyadic second-moment bound on `A..(2 * A)` for `T / 2 ≤ A ≤ 2 * T`.
- `SelbergCLT.exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_le`:
  `uniformMeasure T (2 * T)` specialization of Lemma 2.
- `SelbergCLT.integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_isBigO`:
  asymptotic `=O[atTop]` formulation of Lemma 2 when `K ≤ 90 * K'`.
- `SelbergCLT.exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_shift_le`:
  shifted `uniformMeasure T (2 * T)` bound for shifts satisfying eventually `|h T| ≤ T / 2`.
- `SelbergCLT.dudleyDistRV_vecW_vecX_isBigO`:
  Proposition 2, bounding `d_D(vecW, vecX)` by
  `O(1 / √(log log T))`.

## Source correspondence

- Lemma :
  `SelbergCLT.exists_integral_dyadic_norm_zeta_mul_mollifier_sub_one_sq_le`,
  `SelbergCLT.exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_le`,
  `SelbergCLT.integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_isBigO`,
  `SelbergCLT.exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_shift_le`.
- Proposition : `SelbergCLT.dudleyDistRV_vecW_vecX_isBigO`.

## Formalization Notes

None.
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ENNReal Real Topology

namespace Papers.arxiv_2212_01411

namespace SelbergCLT

open Papers.arxiv_2212_01411.ProbabilityTheory
open Papers.arxiv_2212_01411.RiemannZeta

noncomputable section

/-! ### Section 1: Elementary analytic, real-zeta, and prime-sum helpers -/

private lemma tendsto_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log T)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private lemma tendsto_log_log_log_atTop :
    Tendsto (fun T : ℝ ↦ Real.log (Real.log (Real.log T))) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_log_log_atTop

private lemma eventually_sigmaZero_le_three_fourths (K : ℝ) :
    ∀ᶠ T : ℝ in atTop, sigmaZero K T ≤ 3 / 4 := by
  have hpow2 : Tendsto (fun u : ℝ ↦ Real.log u ^ 2 / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hpow1 : Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hquot : Tendsto (fun T : ℝ ↦ (Real.log (Real.log (Real.log T))) ^ 2 / Real.log T)
      atTop (𝓝 0) := by
    have hmul := (hpow2.comp tendsto_log_log_atTop).mul (hpow1.comp Real.tendsto_log_atTop)
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [tendsto_log_log_atTop.eventually_gt_atTop 0] with T hT
    change (Real.log (Real.log (Real.log T)) ^ 2 / Real.log (Real.log T)) *
      (Real.log (Real.log T) / Real.log T) = _
    field_simp [hT.ne']
  have hWdiv : Tendsto (fun T : ℝ ↦ paramW K T / Real.log T) atTop (𝓝 0) := by
    have h1 := hquot.const_mul K; rw [mul_zero] at h1
    exact h1.congr fun T ↦ by rw [paramW_def]; ring
  filter_upwards [hWdiv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with T hT
  rw [sigmaZero_def]; linarith

private lemma norm_riemannZeta_ofReal_le {s : ℝ} (hs1 : (1 / 2 : ℝ) ≤ s) (hs2 : s ≤ 2)
    (hsne : s ≠ 1) : ‖riemannZeta (s : ℂ)‖ ≤ 5 + 1 / |s - 1| := by
  have hre : 0 < ((s : ℂ)).re := by simpa using (by linarith : (0 : ℝ) < s)
  have hne : (s : ℂ) ≠ 1 := fun h ↦ hsne (by simpa using congrArg Complex.re h)
  rw [_root_.RiemannZeta.riemannZeta_eq_sum_add_div_sub_mul_integral (N := 1) le_rfl hre hne]
  have hsum : ∑ n ∈ Finset.Icc (1 : ℕ) 1, (n : ℂ) ^ (-(s : ℂ)) = 1 := by simp
  have hpow1 : ((1 : ℕ) : ℂ) ^ (1 - (s : ℂ)) = 1 := by simp
  rw [hsum, hpow1]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s : ℂ) + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hm1 : AEStronglyMeasurable (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ))
        (volume.restrict (Set.Ioi (1 : ℝ))) :=
      (Complex.continuous_ofReal.measurable.comp
        (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))).aestronglyMeasurable
    have hm2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-((s : ℂ) + 1))) (Set.Ioi (1 : ℝ)) :=
      ContinuousOn.cpow Complex.continuous_ofReal.continuousOn continuousOn_const fun t ht ↦
        Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using zero_lt_one.trans ht))
    exact hm1.mul (hm2.aestronglyMeasurable measurableSet_Ioi)
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(3 / 2 : ℝ))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have hpt : ∀ t ∈ Set.Ioi (1 : ℝ),
      ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s : ℂ) + 1))‖ ≤ t ^ (-(3 / 2 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hsaw : ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [Nat.floor_le ht0.le], by linarith [Nat.lt_floor_add_one t]⟩
    have htp : ‖(t : ℂ) ^ (-((s : ℂ) + 1))‖ ≤ t ^ (-(3 / 2 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simpa using Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith : -(s + 1) ≤ -(3 / 2))
    rw [norm_mul]
    exact (mul_le_mul hsaw htp (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hint : IntegrableOn
      (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s : ℂ) + 1))) (Set.Ioi (1 : ℝ)) :=
    hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  have hint_bd : ‖∫ t in Set.Ioi ((1 : ℕ) : ℝ),
      ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s : ℂ) + 1))‖ ≤ 2 := by
    rw [Nat.cast_one]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ t in Set.Ioi (1 : ℝ), ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s : ℂ) + 1))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(3 / 2 : ℝ)) :=
          setIntegral_mono_on hint.norm hdom measurableSet_Ioi hpt
      _ = 2 := by rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]; norm_num
  have hterm2 : ‖(1 : ℂ) / ((s : ℂ) - 1)‖ = 1 / |s - 1| := by
    rw [norm_div, norm_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hterm3 : ‖(s : ℂ) * ∫ t in Set.Ioi ((1 : ℕ) : ℝ),
      ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-((s : ℂ) + 1))‖ ≤ 4 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (mul_le_mul hs2 hint_bd (norm_nonneg _) zero_le_two).trans_eq (by norm_num)
  calc ‖(1 : ℂ) + 1 / ((s : ℂ) - 1) - (s : ℂ) * _‖
      ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / ((s : ℂ) - 1)‖ + ‖(s : ℂ) * _‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 1 + 1 / |s - 1| + 4 := by rw [norm_one, hterm2]; exact add_le_add le_rfl hterm3
    _ = 5 + 1 / |s - 1| := by ring

private lemma eventually_norm_riemannZeta_two_sigmaZero_le {K : ℝ} (hK : 1 < K) :
    ∀ᶠ T : ℝ in atTop,
      ‖riemannZeta ((2 * sigmaZero K T : ℝ) : ℂ)‖ ≤ 2 * Real.log T ∧
      ‖riemannZeta ((2 - 2 * sigmaZero K T : ℝ) : ℂ)‖ ≤ 2 * Real.log T := by
  filter_upwards [eventually_sigmaZero_mem (by linarith : 0 < K),
    eventually_sigmaZero_le_three_fourths K, Real.tendsto_log_atTop.eventually_ge_atTop 5,
    tendsto_log_log_log_atTop.eventually_ge_atTop 1] with T ⟨hσ_lo, _⟩ hσ34 hlogT hlll
  have hdiff : 2 * sigmaZero K T - 1 = 2 * paramW K T / Real.log T := by
    rw [sigmaZero_def]; ring
  have hW_ge : 1 ≤ 2 * paramW K T := by
    rw [paramW_def]; nlinarith [show (1 : ℝ) ≤ (Real.log (Real.log (Real.log T))) ^ 2 by nlinarith]
  have hinv_le : 1 / (2 * sigmaZero K T - 1) ≤ Real.log T := by
    rw [hdiff, one_div_div]; exact div_le_self (by linarith) hW_ge
  have h1 := norm_riemannZeta_ofReal_le (s := 2 * sigmaZero K T) (by linarith) (by linarith)
    (by linarith)
  have h2 := norm_riemannZeta_ofReal_le (s := 2 - 2 * sigmaZero K T) (by linarith) (by linarith)
    (by linarith)
  rw [abs_of_pos (by linarith : 0 < 2 * sigmaZero K T - 1)] at h1
  rw [show 2 - 2 * sigmaZero K T - 1 = -(2 * sigmaZero K T - 1) by ring, abs_neg,
    abs_of_pos (by linarith : 0 < 2 * sigmaZero K T - 1)] at h2
  exact ⟨by linarith, by linarith⟩

private lemma eventually_rpow_neg_le_log_log_rpow_neg {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, T ^ (-ε) ≤ (Real.log (Real.log T)) ^ (-(90 : ℝ)) := by
  have hlim : Tendsto (fun T : ℝ ↦ Real.log T / T ^ (ε / 90)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < ε / 90)).tendsto_div_nhds_zero
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_log_atTop.eventually_ge_atTop 1,
    hlim.eventually (gt_mem_nhds zero_lt_one)] with T hT1 hll1 hsmall
  have hT_pos : 0 < T := zero_lt_one.trans hT1
  have hll_le : Real.log (Real.log T) ≤ T ^ (ε / 90) :=
    (Real.log_le_self (Real.log_nonneg hT1.le)).trans
      (((div_lt_one (Real.rpow_pos_of_pos hT_pos _)).1 hsmall).le)
  have hpow90 : (Real.log (Real.log T)) ^ (90 : ℝ) ≤ T ^ ε := by
    calc (Real.log (Real.log T)) ^ (90 : ℝ)
        ≤ (T ^ (ε / 90)) ^ (90 : ℝ) := Real.rpow_le_rpow (by linarith) hll_le (by norm_num)
      _ = T ^ ε := by rw [← Real.rpow_mul hT_pos.le]; congr 1; ring
  rw [Real.rpow_neg hT_pos.le, Real.rpow_neg (by linarith)]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) hpow90

private lemma primes_Iic_paramX_eq_union {K' T : ℝ} (hY0 : 0 ≤ paramY K' T)
    (hYX : paramY K' T ≤ paramX K' T) :
    (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime =
      (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime ∪
        ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
          (fun p : ℕ ↦ paramY K' T < (p : ℝ)) ∧
    Disjoint ((Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime)
      (((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
        (fun p : ℕ ↦ paramY K' T < (p : ℝ))) := by
  refine ⟨?_, Finset.disjoint_left.2 fun p hp1 hp2 ↦ ?_⟩
  · ext p; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_union]
    constructor
    · rintro ⟨hpX, hp⟩
      by_cases hle : (p : ℝ) ≤ paramY K' T
      · exact Or.inl ⟨(Nat.le_floor_iff hY0).2 hle, hp⟩
      · exact Or.inr ⟨⟨hpX, hp⟩, not_le.1 hle⟩
    · rintro (⟨hpY, hp⟩ | ⟨⟨hpX, hp⟩, _⟩)
      · exact ⟨hpY.trans (Nat.floor_mono hYX), hp⟩
      · exact ⟨hpX, hp⟩
  · simp only [Finset.mem_filter, Finset.mem_Iic] at hp1 hp2
    linarith [(Nat.le_floor_iff hY0).1 hp1.1, hp2.2]

private lemma eventually_prime_sum_bounds {K' : ℝ} (hK' : 0 < K') :
    ∃ C_Y C_YX : ℝ, 0 < C_Y ∧ 0 < C_YX ∧ ∀ᶠ T : ℝ in atTop,
      let P_Y := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
      let P_YX := ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
        (fun p : ℕ ↦ paramY K' T < (p : ℝ))
      (∑ p ∈ P_Y, (1 : ℝ) / p) ≤ Real.log (Real.log T) ∧
      Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - C_Y ≤ ∑ p ∈ P_Y, (1 : ℝ) / p ∧
      (∑ p ∈ P_YX, (1 : ℝ) / p) ≤ Real.log (Real.log (Real.log T)) + C_YX := by
  obtain ⟨C₀, hC₀⟩ := (sum_primes_inv_paramY_asymptotic hK').bound
  set C_Y : ℝ := max C₀ 1
  set C_X : ℝ := 15 / Real.log 2 + |EulerProduct.meisselMertensConstant - Real.log K'|
  set C_YX : ℝ := C_Y + C_X + 1
  refine ⟨C_Y, C_YX, by positivity, by positivity, ?_⟩
  filter_upwards [hC₀, eventually_gt_atTop (1 : ℝ), eventually_two_le_paramY_le_paramX hK',
    tendsto_log_log_atTop.eventually_gt_atTop 0,
    tendsto_log_log_log_atTop.eventually_ge_atTop (max C_Y 1)] with
    T hY_asymp hT1 ⟨h2Y, hYX⟩ hll hlll
  intro P_Y P_YX
  have hY_abs : |(∑ p ∈ P_Y, (1 : ℝ) / p) -
      (Real.log (Real.log T) - Real.log (Real.log (Real.log T)))| ≤ C_Y := by
    rw [Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hY_asymp
    exact hY_asymp.trans (le_max_left C₀ 1)
  have hY_lo : Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - C_Y ≤
      ∑ p ∈ P_Y, (1 : ℝ) / p := by linarith [(abs_le.1 hY_abs).1]
  have hY_hi : ∑ p ∈ P_Y, (1 : ℝ) / p ≤ Real.log (Real.log T) := by
    linarith [(abs_le.1 hY_abs).2, le_max_left C_Y 1]
  have h2X : 2 ≤ paramX K' T := h2Y.trans hYX
  have hlll_ge1 : 1 ≤ Real.log (Real.log (Real.log T)) := (le_max_right C_Y 1).trans hlll
  have hlogX_log : Real.log (Real.log (paramX K' T)) =
      Real.log (Real.log T) - Real.log (Real.log (Real.log (Real.log T))) - Real.log K' := by
    rw [log_paramX (zero_lt_one.trans hT1),
      Real.log_div (Real.log_pos hT1).ne' (mul_pos hK' (by linarith)).ne',
      Real.log_mul hK'.ne' (by linarith)]
    ring
  have hllll_nn : 0 ≤ Real.log (Real.log (Real.log (Real.log T))) := Real.log_nonneg hlll_ge1
  have hmertX := EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le h2X
  have hX_hi : ∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log T) + C_X := by
    rw [show ∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p =
        EulerProduct.mertensSecondSum (paramX K' T) by
      rw [EulerProduct.mertensSecondSum_eq, filter_Iic_prime_eq_primesLE]]
    have h15 : 15 / Real.log (paramX K' T) ≤ 15 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) (Real.log_pos one_lt_two)
        (Real.log_le_log two_pos h2X)
    have hbd := (abs_le.1 hmertX).2
    have hconst := le_abs_self (EulerProduct.meisselMertensConstant - Real.log K')
    dsimp only [C_X]; linarith
  obtain ⟨hunion, hdisj⟩ := primes_Iic_paramX_eq_union (by linarith) hYX
  have hsplit : ∑ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime, (1 : ℝ) / p =
      (∑ p ∈ P_Y, (1 : ℝ) / p) + ∑ p ∈ P_YX, (1 : ℝ) / p := by
    rw [hunion, Finset.sum_union hdisj]
  exact ⟨hY_hi, hY_lo, by dsimp only [C_YX]; linarith⟩

/-! ### Section 2: Bilinear mollifier sums and two-stage Rankin/Euler estimates -/

private lemma sum_mollifierSupport_gcd_factor {K' T α β : ℝ} (hY : 0 ≤ paramY K' T) :
    ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
        ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
          ((Nat.gcd h k : ℝ) ^ α / ((h * k : ℕ) : ℝ) ^ β) =
      (∑ h₁ ∈ mollifierSupport1 K' T, ∑ k₁ ∈ mollifierSupport1 K' T,
          ((ArithmeticFunction.moebius h₁ * ArithmeticFunction.moebius k₁ : ℤ) : ℝ) *
            ((Nat.gcd h₁ k₁ : ℝ) ^ α / ((h₁ * k₁ : ℕ) : ℝ) ^ β)) *
        (∑ h₂ ∈ mollifierSupport2 K' T, ∑ k₂ ∈ mollifierSupport2 K' T,
          ((ArithmeticFunction.moebius h₂ * ArithmeticFunction.moebius k₂ : ℤ) : ℝ) *
            ((Nat.gcd h₂ k₂ : ℝ) ^ α / ((h₂ * k₂ : ℕ) : ℝ) ^ β)) := by
  refine sum_mollifierSupport_factor hY _ fun h₁ hh₁ h₂ hh₂ k₁ hk₁ k₂ hk₂ ↦ ?_
  have hc12 : Nat.Coprime h₁ h₂ := coprime_of_mem_mollifierSupport hY hh₁ hh₂
  have hc34 : Nat.Coprime k₁ k₂ := coprime_of_mem_mollifierSupport hY hk₁ hk₂
  have hc14 : Nat.Coprime h₁ k₂ := coprime_of_mem_mollifierSupport hY hh₁ hk₂
  have hc23 : Nat.Coprime h₂ k₁ := (coprime_of_mem_mollifierSupport hY hk₁ hh₂).symm
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc12,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc34,
    hc34.gcd_mul, hc23.gcd_mul_right_cancel, hc14.gcd_mul_left_cancel]
  push_cast
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    show ((h₁ : ℝ) * h₂) * ((k₁ : ℝ) * k₂) = ((h₁ : ℝ) * k₁) * ((h₂ : ℝ) * k₂) by ring,
    Real.mul_rpow (by positivity) (by positivity)]
  ring

private lemma abs_sum_primeSupport_gcd_sub_prod_le {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (L α β : ℝ) (hβ1 : 1 ≤ β) (hαβ : 1 ≤ 2 * β - α) :
    let S := (P.powerset.filter (fun A ↦ (A.card : ℝ) ≤ L)).image (fun A ↦ ∏ p ∈ A, p)
    |∑ h ∈ S, ∑ k ∈ S,
        ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
          ((Nat.gcd h k : ℝ) ^ α / ((h * k : ℕ) : ℝ) ^ β) -
      ∏ p ∈ P, (1 - 2 * (p : ℝ) ^ (-β) + (p : ℝ) ^ (α - 2 * β))| ≤
      2 * Real.exp (-L) * Real.exp (7 * ∑ p ∈ P, (1 : ℝ) / p) := by
  intro S
  have hrew := sum_support_image_eq_powerset hP L α β
  have hg3_eq : ∀ p ∈ P,
      (-((p : ℝ) ^ (-β))) * (-((p : ℝ) ^ (-β))) * (p : ℝ) ^ α = (p : ℝ) ^ (α - 2 * β) := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.2 (hP p hp).pos
    rw [neg_mul_neg, ← Real.rpow_add hp_pos, ← Real.rpow_add hp_pos]; congr 1; ring
  have hg_le : ∀ p ∈ P, |(-((p : ℝ) ^ (-β)))| ≤ 1 / (p : ℝ) := fun p hp ↦ by
    have hp' := hP p hp
    rw [abs_neg, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hp'.pos) _), one_div,
      ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp'.one_le) (by linarith)
  have hg3_le : ∀ p ∈ P,
      |(-((p : ℝ) ^ (-β))) * (-((p : ℝ) ^ (-β))) * (p : ℝ) ^ α| ≤ 1 / (p : ℝ) := fun p hp ↦ by
    have hp' := hP p hp
    rw [hg3_eq p hp, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hp'.pos) _), one_div,
      ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp'.one_le) (by linarith)
  have hbd := abs_sum_filter_powerset_sub_prod_le (P := P) L
    (fun p ↦ -((p : ℝ) ^ (-β))) (fun p ↦ -((p : ℝ) ^ (-β))) (fun p ↦ (p : ℝ) ^ α)
    hg_le hg_le hg3_le
  have hP_eq : ∏ p ∈ P, (1 + (-((p : ℝ) ^ (-β))) + (-((p : ℝ) ^ (-β))) +
      (-((p : ℝ) ^ (-β))) * (-((p : ℝ) ^ (-β))) * (p : ℝ) ^ α) =
      ∏ p ∈ P, (1 - 2 * (p : ℝ) ^ (-β) + (p : ℝ) ^ (α - 2 * β)) :=
    Finset.prod_congr rfl fun p hp ↦ by rw [hg3_eq p hp]; ring
  rw [hrew, ← hP_eq]
  refine hbd.trans ?_
  have h7 : 2 * Real.exp 1 + 1 ≤ 7 := by linarith [Real.exp_one_lt_d9]
  gcongr

private lemma eventually_summand1_sub_one_le {K K' : ℝ} (hK' : 800 < K') (hK : K' < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ‖riemannZeta ((2 * sigmaZero K T : ℝ) : ℂ) *
        ((∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
          ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
            ((Nat.gcd h k : ℝ) ^ (2 * sigmaZero K T) /
              ((h * k : ℕ) : ℝ) ^ (2 * sigmaZero K T)) : ℝ) : ℂ) - 1‖ ≤
        C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
  have hK'_pos : 0 < K' := by linarith
  have hK_pos : 0 < K := by linarith
  obtain ⟨C_E, hC_E, hEuler⟩ := eventually_norm_zeta_mul_prod_sub_one_le hK'_pos hK_pos
  obtain ⟨C_Y, C_YX, hC_Y, hC_YX, hPsum⟩ := eventually_prime_sum_bounds hK'_pos
  obtain ⟨C_cmp, hCmp⟩ := (sum_primes_inv_sub_rpow_two_sigmaZero_isBigO hK_pos hK'_pos).bound
  have hcmp_small : ∀ᶠ T : ℝ in atTop,
      ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T))) ≤ 1 := by
    have hlim : Tendsto (fun T : ℝ ↦ max C_cmp 1 *
        ((Real.log (Real.log (Real.log T))) ^ 2 / Real.log (Real.log T))) atTop (𝓝 0) := by
      simpa using ((by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero :
        Tendsto (fun u : ℝ ↦ Real.log u ^ 2 / u) atTop (𝓝 0)).comp tendsto_log_log_atTop).const_mul
        (max C_cmp 1)
    filter_upwards [hCmp, eventually_sigmaZero_mem hK_pos,
      tendsto_log_log_atTop.eventually_gt_atTop 0,
      hlim.eventually (gt_mem_nhds zero_lt_one)] with T hT ⟨hσ_lo, _⟩ hll hsm
    have hnn : 0 ≤ ∑ p ∈ (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime,
        ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * sigmaZero K T))) :=
      Finset.sum_nonneg fun p hp ↦
        (inv_sub_rpow_neg_two_sigma_bounds (Finset.mem_filter.1 hp).2 hσ_lo.le).1
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)] at hT
    exact hT.trans ((mul_le_mul_of_nonneg_right (le_max_left C_cmp 1) (by positivity)).trans hsm.le)
  set K_2 : ℝ := 2 * Real.exp (7 * C_YX)
  have hS2_small : ∀ᶠ T : ℝ in atTop, K_2 * (Real.log (Real.log T)) ^ (-(93 : ℝ)) ≤ 1 := by
    have hlim : Tendsto (fun T : ℝ ↦ K_2 * (Real.log (Real.log T)) ^ (-(93 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 93)).comp
        tendsto_log_log_atTop).const_mul K_2
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with T hT; exact hT.le
  set C_tot : ℝ := C_E + 2 * Real.exp (C_Y + 1) * K_2 + 8
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [hEuler, hPsum, hcmp_small, hS2_small,
    eventually_norm_riemannZeta_two_sigmaZero_le (K := K) (by linarith),
    eventually_sigmaZero_mem hK_pos, eventually_two_le_paramY_le_paramX hK'_pos,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_log_atTop.eventually_ge_atTop 1,
    tendsto_log_log_log_atTop.eventually_ge_atTop 1] with
    T hE ⟨hY_hi, hY_lo, hYX_hi⟩ hcmp hS2sm ⟨hζ1, _⟩ ⟨hσ_lo, _⟩ ⟨h2Y, hYX⟩ hlogT1 hll1 hlll1
  set σ₀ : ℝ := sigmaZero K T
  set P_Y : Finset ℕ := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set P_YX : Finset ℕ := ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
    (fun p : ℕ ↦ paramY K' T < (p : ℝ))
  set S₁ : ℝ := ∑ h₁ ∈ mollifierSupport1 K' T, ∑ k₁ ∈ mollifierSupport1 K' T,
    ((ArithmeticFunction.moebius h₁ * ArithmeticFunction.moebius k₁ : ℤ) : ℝ) *
      ((Nat.gcd h₁ k₁ : ℝ) ^ (2 * σ₀) / ((h₁ * k₁ : ℕ) : ℝ) ^ (2 * σ₀))
  set S₂ : ℝ := ∑ h₂ ∈ mollifierSupport2 K' T, ∑ k₂ ∈ mollifierSupport2 K' T,
    ((ArithmeticFunction.moebius h₂ * ArithmeticFunction.moebius k₂ : ℤ) : ℝ) *
      ((Nat.gcd h₂ k₂ : ℝ) ^ (2 * σ₀) / ((h₂ * k₂ : ℕ) : ℝ) ^ (2 * σ₀))
  set P₁ : ℝ := ∏ p ∈ P_Y, (1 - (p : ℝ) ^ (-2 * σ₀))
  set P₂ : ℝ := ∏ p ∈ P_YX, (1 - (p : ℝ) ^ (-2 * σ₀))
  have hfac_simp : ∀ p : ℕ, 1 - 2 * (p : ℝ) ^ (-(2 * σ₀)) + (p : ℝ) ^ (2 * σ₀ - 2 * (2 * σ₀)) =
      1 - (p : ℝ) ^ (-2 * σ₀) := fun p ↦ by
    rw [show 2 * σ₀ - 2 * (2 * σ₀) = -2 * σ₀ by ring, show -(2 * σ₀) = -2 * σ₀ by ring]; ring
  have hS1_diff : |S₁ - P₁| ≤ 2 * (Real.log T) ^ (-(93 : ℝ)) := by
    have hbd := abs_sum_primeSupport_gcd_sub_prod_le (P := P_Y)
      (fun _ hp ↦ (Finset.mem_filter.1 hp).2) (100 * Real.log (Real.log T)) (2 * σ₀) (2 * σ₀)
      (by linarith) (by linarith)
    rw [← mollifierSupport1_def] at hbd
    simp_rw [hfac_simp] at hbd
    refine hbd.trans ?_
    rw [mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) zero_le_two
  have hS2_diff : |S₂ - P₂| ≤ K_2 * (Real.log (Real.log T)) ^ (-(93 : ℝ)) := by
    have hbd := abs_sum_primeSupport_gcd_sub_prod_le (P := P_YX)
      (fun _ hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2)
      (100 * Real.log (Real.log (Real.log T))) (2 * σ₀) (2 * σ₀) (by linarith) (by linarith)
    rw [← mollifierSupport2_def] at hbd
    simp_rw [hfac_simp] at hbd
    refine hbd.trans ?_
    dsimp only [K_2]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) zero_le_two
  have hP1_nn : 0 ≤ P₁ := Finset.prod_nonneg fun p hp ↦ by
    linarith [Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (Finset.mem_filter.1 hp).2.one_le : (1 : ℝ) ≤ p)
      (by linarith : -2 * σ₀ ≤ 0)]
  have hP1_le : P₁ ≤ Real.exp (C_Y + 1) * (Real.log (Real.log T) / Real.log T) := by
    have hsum_lo : Real.log (Real.log T) - Real.log (Real.log (Real.log T)) - (C_Y + 1) ≤
        ∑ p ∈ P_Y, (p : ℝ) ^ (-(2 * σ₀)) := by
      have hsub : (∑ p ∈ P_Y, (1 : ℝ) / p) - (∑ p ∈ P_Y, (p : ℝ) ^ (-(2 * σ₀))) =
          ∑ p ∈ P_Y, ((1 : ℝ) / p - (p : ℝ) ^ (-(2 * σ₀))) := (Finset.sum_sub_distrib _ _).symm
      linarith
    calc P₁ ≤ ∏ p ∈ P_Y, Real.exp (-((p : ℝ) ^ (-(2 * σ₀)))) :=
          Finset.prod_le_prod₀ (fun p hp ↦ by
            linarith [Real.rpow_le_one_of_one_le_of_nonpos
              (by exact_mod_cast (Finset.mem_filter.1 hp).2.one_le : (1 : ℝ) ≤ p)
              (by linarith : -2 * σ₀ ≤ 0)])
            fun p _ ↦ by
              rw [show -2 * σ₀ = -(2 * σ₀) by ring]
              linarith [Real.add_one_le_exp (-((p : ℝ) ^ (-(2 * σ₀))))]
      _ = Real.exp (-(∑ p ∈ P_Y, (p : ℝ) ^ (-(2 * σ₀)))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp ((C_Y + 1) + Real.log (Real.log (Real.log T)) - Real.log (Real.log T)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (C_Y + 1) * (Real.log (Real.log T) / Real.log T) := by
          rw [Real.exp_sub, Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith),
            mul_div_assoc]
  have hS2_abs : |S₂| ≤ 2 := by
    have hP2_nn : 0 ≤ P₂ := Finset.prod_nonneg fun p hp ↦ by
      have hp' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      linarith [Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast hp'.one_le : (1 : ℝ) ≤ p) (by linarith : -2 * σ₀ ≤ 0)]
    have hP2_le1 : P₂ ≤ 1 := by
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) (fun p hp ↦ by
        have hp' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
        linarith [Real.rpow_le_one_of_one_le_of_nonpos
          (by exact_mod_cast hp'.one_le : (1 : ℝ) ≤ p) (by linarith : -2 * σ₀ ≤ 0)])
        fun p hp ↦ by
          have hp' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
          linarith [Real.rpow_pos_of_pos (Nat.cast_pos.2 hp'.pos) (-2 * σ₀)]).trans_eq
        Finset.prod_const_one
    have h1 := abs_add_le P₂ (S₂ - P₂)
    rw [add_sub_cancel, abs_of_nonneg hP2_nn] at h1
    linarith [hS2_diff.trans hS2sm]
  obtain ⟨hunion, hdisj⟩ := primes_Iic_paramX_eq_union (by linarith) hYX
  have hP12 : P₁ * P₂ = ∏ p ∈ (Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime,
      (1 - (p : ℝ) ^ (-2 * σ₀)) := by rw [hunion, Finset.prod_union hdisj]
  have hdecomp : riemannZeta ((2 * σ₀ : ℝ) : ℂ) * ((S₁ * S₂ : ℝ) : ℂ) - 1 =
      (riemannZeta ((2 * σ₀ : ℝ) : ℂ) * ((P₁ * P₂ : ℝ) : ℂ) - 1) +
        riemannZeta ((2 * σ₀ : ℝ) : ℂ) * ((P₁ * (S₂ - P₂) : ℝ) : ℂ) +
        riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (((S₁ - P₁) * S₂ : ℝ) : ℂ) := by push_cast; ring
  have hmin_le90 : (min (K / K') 90 : ℝ) ≤ 90 := min_le_right _ _
  have hmin_le2K : (min (K / K') 90 : ℝ) ≤ 2 * K / K' :=
    (min_le_left _ _).trans (by rw [mul_div_assoc]; linarith [div_pos hK_pos hK'_pos])
  have ht1 : ‖riemannZeta ((2 * σ₀ : ℝ) : ℂ) * ((P₁ * P₂ : ℝ) : ℂ) - 1‖ ≤
      C_E * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
    rw [hP12]
    exact hE.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hll1 (by linarith)) hC_E.le)
  have ht2 : ‖riemannZeta ((2 * σ₀ : ℝ) : ℂ) * ((P₁ * (S₂ - P₂) : ℝ) : ℂ)‖ ≤
      2 * Real.exp (C_Y + 1) * K_2 * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hP1_nn]
    calc ‖riemannZeta ((2 * σ₀ : ℝ) : ℂ)‖ * (P₁ * |S₂ - P₂|)
        ≤ (2 * Real.log T) * ((Real.exp (C_Y + 1) * (Real.log (Real.log T) / Real.log T)) *
            (K_2 * (Real.log (Real.log T)) ^ (-(93 : ℝ)))) := by gcongr
      _ = 2 * Real.exp (C_Y + 1) * K_2 *
            (Real.log (Real.log T) * (Real.log (Real.log T)) ^ (-(93 : ℝ))) := by
          field_simp [(by linarith : (0 : ℝ) < Real.log T).ne']
      _ = 2 * Real.exp (C_Y + 1) * K_2 * (Real.log (Real.log T)) ^ (-(92 : ℝ)) := by
          congr 1; nth_rw 1 [← Real.rpow_one (Real.log (Real.log T))]
          rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ 2 * Real.exp (C_Y + 1) * K_2 * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hll1 (by linarith)) (by positivity)
  have ht3 : ‖riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (((S₁ - P₁) * S₂ : ℝ) : ℂ)‖ ≤
      8 * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    calc ‖riemannZeta ((2 * σ₀ : ℝ) : ℂ)‖ * (|S₁ - P₁| * |S₂|)
        ≤ (2 * Real.log T) * ((2 * (Real.log T) ^ (-(93 : ℝ))) * 2) := by gcongr
      _ = 8 * (Real.log T * (Real.log T) ^ (-(93 : ℝ))) := by ring
      _ = 8 * (Real.log T) ^ (-(92 : ℝ)) := by
          congr 1; nth_rw 1 [← Real.rpow_one (Real.log T)]
          rw [← Real.rpow_add (by linarith)]; norm_num
      _ ≤ 8 * (Real.log (Real.log T)) ^ (-(92 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) (Real.log_le_self (by linarith))
              (by norm_num)) (by norm_num)
      _ ≤ 8 * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hll1 (by linarith)) (by norm_num)
  rw [sum_mollifierSupport_gcd_factor (by linarith : 0 ≤ paramY K' T), hdecomp]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  dsimp only [C_tot]; linarith

private lemma eventually_summand2_le {K K' : ℝ} (hK' : 800 < K') (hK : K' < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ A : ℝ, T / 2 ≤ A → A ≤ 2 * T →
      |(1 / A) * ∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * sigmaZero K T)| *
        ‖riemannZeta ((2 - 2 * sigmaZero K T : ℝ) : ℂ)‖ *
        |∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
          ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
            ((Nat.gcd h k : ℝ) ^ (2 - 2 * sigmaZero K T) / ((h * k : ℕ) : ℝ) ^ (1 : ℝ))| ≤
        C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
  have hK'_pos : 0 < K' := by linarith
  have hK_pos : 0 < K := by linarith
  obtain ⟨C_Y, C_YX, hC_Y, hC_YX, hPsum⟩ := eventually_prime_sum_bounds hK'_pos
  set K_2 : ℝ := 2 * Real.exp (7 * C_YX)
  have hS2_small : ∀ᶠ T : ℝ in atTop, K_2 * (Real.log (Real.log T)) ^ (-(93 : ℝ)) ≤ 1 := by
    have hlim : Tendsto (fun T : ℝ ↦ K_2 * (Real.log (Real.log T)) ^ (-(93 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 93)).comp
        tendsto_log_log_atTop).const_mul K_2
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with T hT; exact hT.le
  set C_tot : ℝ := 16 * Real.pi * (Real.exp C_Y + 2)
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [hPsum, hS2_small,
    eventually_norm_riemannZeta_two_sigmaZero_le (K := K) (by linarith),
    eventually_sigmaZero_mem hK_pos, eventually_two_le_paramY_le_paramX hK'_pos,
    eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_log_atTop.eventually_ge_atTop 1,
    tendsto_log_log_log_atTop.eventually_ge_atTop 1] with
    T ⟨hY_hi, hY_lo, hYX_hi⟩ hS2sm ⟨_, hζ2⟩ ⟨hσ_lo, hσ_hi⟩ ⟨h2Y, _⟩ hT4 hlogT1 hll1 hlll1
  intro A hAT_lo _
  set σ₀ : ℝ := sigmaZero K T
  set P_Y : Finset ℕ := (Finset.Iic ⌊paramY K' T⌋₊).filter Nat.Prime
  set P_YX : Finset ℕ := ((Finset.Iic ⌊paramX K' T⌋₊).filter Nat.Prime).filter
    (fun p : ℕ ↦ paramY K' T < (p : ℝ))
  set S₁' : ℝ := ∑ h₁ ∈ mollifierSupport1 K' T, ∑ k₁ ∈ mollifierSupport1 K' T,
    ((ArithmeticFunction.moebius h₁ * ArithmeticFunction.moebius k₁ : ℤ) : ℝ) *
      ((Nat.gcd h₁ k₁ : ℝ) ^ (2 - 2 * σ₀) / ((h₁ * k₁ : ℕ) : ℝ) ^ (1 : ℝ))
  set S₂' : ℝ := ∑ h₂ ∈ mollifierSupport2 K' T, ∑ k₂ ∈ mollifierSupport2 K' T,
    ((ArithmeticFunction.moebius h₂ * ArithmeticFunction.moebius k₂ : ℤ) : ℝ) *
      ((Nat.gcd h₂ k₂ : ℝ) ^ (2 - 2 * σ₀) / ((h₂ * k₂ : ℕ) : ℝ) ^ (1 : ℝ))
  set P₁' : ℝ := ∏ p ∈ P_Y, (1 - 2 / (p : ℝ) + (p : ℝ) ^ (-(2 * σ₀)))
  set P₂' : ℝ := ∏ p ∈ P_YX, (1 - 2 / (p : ℝ) + (p : ℝ) ^ (-(2 * σ₀)))
  have hfac_simp : ∀ p : ℕ, 1 - 2 * (p : ℝ) ^ (-(1 : ℝ)) + (p : ℝ) ^ (2 - 2 * σ₀ - 2 * 1) =
      1 - 2 / (p : ℝ) + (p : ℝ) ^ (-(2 * σ₀)) := fun p ↦ by
    rw [Real.rpow_neg_one, show 2 - 2 * σ₀ - 2 * 1 = -(2 * σ₀) by ring]; ring
  have hS1'_diff : |S₁' - P₁'| ≤ 2 * (Real.log T) ^ (-(93 : ℝ)) := by
    have hbd := abs_sum_primeSupport_gcd_sub_prod_le (P := P_Y)
      (fun _ hp ↦ (Finset.mem_filter.1 hp).2) (100 * Real.log (Real.log T)) (2 - 2 * σ₀) 1
      le_rfl (by linarith)
    rw [← mollifierSupport1_def] at hbd
    simp_rw [hfac_simp] at hbd
    refine hbd.trans ?_
    rw [mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) zero_le_two
  have hS2'_diff : |S₂' - P₂'| ≤ K_2 * (Real.log (Real.log T)) ^ (-(93 : ℝ)) := by
    have hbd := abs_sum_primeSupport_gcd_sub_prod_le (P := P_YX)
      (fun _ hp ↦ (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2)
      (100 * Real.log (Real.log (Real.log T))) (2 - 2 * σ₀) 1 le_rfl (by linarith)
    rw [← mollifierSupport2_def] at hbd
    simp_rw [hfac_simp] at hbd
    refine hbd.trans ?_
    dsimp only [K_2]
    rw [mul_assoc, mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) zero_le_two
  have hfac_pt : ∀ p : ℕ, p.Prime →
      0 ≤ 1 - 2 / (p : ℝ) + (p : ℝ) ^ (-(2 * σ₀)) ∧
      1 - 2 / (p : ℝ) + (p : ℝ) ^ (-(2 * σ₀)) ≤ 1 - 1 / (p : ℝ) := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hp_pos : (0 : ℝ) < p := by linarith
    have h2p : 2 / (p : ℝ) ≤ 1 := (div_le_one hp_pos).2 hp2
    have hpow : (p : ℝ) ^ (-(2 * σ₀)) ≤ 1 / (p : ℝ) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2sub : 2 / (p : ℝ) - 1 / (p : ℝ) = 1 / (p : ℝ) := by ring
    exact ⟨by linarith [Real.rpow_pos_of_pos hp_pos (-(2 * σ₀))], by linarith⟩
  have hP1'_nn : 0 ≤ P₁' := Finset.prod_nonneg fun p hp ↦ (hfac_pt p (Finset.mem_filter.1 hp).2).1
  have hP1'_le : P₁' ≤ Real.exp C_Y * (Real.log (Real.log T) / Real.log T) := by
    calc P₁' ≤ ∏ p ∈ P_Y, Real.exp (-((1 : ℝ) / p)) :=
          Finset.prod_le_prod₀ (fun p hp ↦ (hfac_pt p (Finset.mem_filter.1 hp).2).1)
            fun p hp ↦ (hfac_pt p (Finset.mem_filter.1 hp).2).2.trans
              (by linarith [Real.add_one_le_exp (-((1 : ℝ) / p))])
      _ = Real.exp (-(∑ p ∈ P_Y, (1 : ℝ) / p)) := by rw [← Real.exp_sum, Finset.sum_neg_distrib]
      _ ≤ Real.exp (C_Y + Real.log (Real.log (Real.log T)) - Real.log (Real.log T)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp C_Y * (Real.log (Real.log T) / Real.log T) := by
          rw [Real.exp_sub, Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith),
            mul_div_assoc]
  have hS1'_abs : |S₁'| ≤ (Real.exp C_Y + 2) * (Real.log (Real.log T) / Real.log T) := by
    have hpow_le : (Real.log T) ^ (-(93 : ℝ)) ≤ Real.log (Real.log T) / Real.log T := by
      calc (Real.log T) ^ (-(93 : ℝ))
          ≤ (Real.log T) ^ (-(1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hlogT1 (by norm_num)
        _ = 1 / Real.log T := by rw [Real.rpow_neg_one, one_div]
        _ ≤ Real.log (Real.log T) / Real.log T := div_le_div_of_nonneg_right hll1 (by linarith)
    have htri := abs_add_le P₁' (S₁' - P₁')
    rw [add_sub_cancel, abs_of_nonneg hP1'_nn] at htri
    linarith
  have hS2'_abs : |S₂'| ≤ 2 := by
    have hP2'_nn : 0 ≤ P₂' := Finset.prod_nonneg fun p hp ↦
      (hfac_pt p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2).1
    have hP2'_le1 : P₂' ≤ 1 := by
      refine (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ))
        (fun p hp ↦ (hfac_pt p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2).1)
        fun p hp ↦ by
          have hp' := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
          linarith [(hfac_pt p hp').2, show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]).trans_eq
        Finset.prod_const_one
    have htri := abs_add_le P₂' (S₂' - P₂')
    rw [add_sub_cancel, abs_of_nonneg hP2'_nn] at htri
    linarith [hS2'_diff.trans hS2sm]
  have hJ_bd : |(1 / A) * ∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀)| ≤
      4 * Real.pi * (Real.log (Real.log T)) ^ (-(91 : ℝ)) := by
    have hA_pos : 0 < A := by linarith
    have hT_pow : T ^ (1 - 2 * σ₀) =
        Real.exp (-(2 * K * (Real.log (Real.log (Real.log T))) ^ 2)) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      congr 1; dsimp only [σ₀]; rw [sigmaZero_def, paramW_def]
      field_simp [(by linarith : (0 : ℝ) < Real.log T).ne']; ring
    have hpt_J : ∀ u ∈ Set.Icc A (2 * A),
        (u / (2 * Real.pi)) ^ (1 - 2 * σ₀) ≤
          4 * Real.pi * Real.exp (-(2 * K * (Real.log (Real.log (Real.log T))) ^ 2)) := by
      intro u hu
      have hu_ge : T / 2 ≤ u := hAT_lo.trans hu.1
      calc (u / (2 * Real.pi)) ^ (1 - 2 * σ₀)
          ≤ ((T / 2) / (2 * Real.pi)) ^ (1 - 2 * σ₀) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
        _ = (T / (4 * Real.pi)) ^ (1 - 2 * σ₀) := by congr 1; ring
        _ = (4 * Real.pi) ^ (2 * σ₀ - 1) * T ^ (1 - 2 * σ₀) := by
            rw [Real.div_rpow (by linarith) (by positivity), div_eq_mul_inv,
              ← Real.rpow_neg (by positivity), mul_comm]; congr 2; ring
        _ ≤ (4 * Real.pi) ^ (1 : ℝ) * T ^ (1 - 2 * σ₀) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith))
              (by positivity)
        _ = 4 * Real.pi * Real.exp (-(2 * K * (Real.log (Real.log (Real.log T))) ^ 2)) := by
            rw [Real.rpow_one, hT_pow]
    have hcont_J : ContinuousOn (fun u : ℝ ↦ (u / (2 * Real.pi)) ^ (1 - 2 * σ₀))
        (Set.Icc A (2 * A)) :=
      (continuousOn_id.div_const _).rpow_const fun u hu ↦
        Or.inl (div_pos (hA_pos.trans_le hu.1) (by positivity)).ne'
    have hJ_nn : 0 ≤ ∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀) :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu ↦
        Real.rpow_nonneg (div_nonneg (hA_pos.le.trans hu.1) (by positivity)) _
    have hJ_le : ∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀) ≤
        A * (4 * Real.pi * Real.exp (-(2 * K * (Real.log (Real.log (Real.log T))) ^ 2))) := by
      refine (intervalIntegral.integral_mono_on (by linarith)
        (hcont_J.intervalIntegrable_of_Icc (by linarith)) intervalIntegrable_const hpt_J).trans_eq
        ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hexp_91 : Real.exp (-(2 * K * (Real.log (Real.log (Real.log T))) ^ 2)) ≤
        (Real.log (Real.log T)) ^ (-(91 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      refine Real.exp_le_exp.2 ?_
      have hsq : Real.log (Real.log (Real.log T)) ≤ (Real.log (Real.log (Real.log T))) ^ 2 := by
        nlinarith
      nlinarith
    rw [abs_of_nonneg (mul_nonneg (by positivity) hJ_nn)]
    calc (1 / A) * ∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀)
        ≤ (1 / A) * (A * (4 * Real.pi *
            Real.exp (-(2 * K * (Real.log (Real.log (Real.log T))) ^ 2)))) :=
          mul_le_mul_of_nonneg_left hJ_le (by positivity)
      _ = 4 * Real.pi * Real.exp (-(2 * K * (Real.log (Real.log (Real.log T))) ^ 2)) := by
          field_simp [hA_pos.ne']
      _ ≤ 4 * Real.pi * (Real.log (Real.log T)) ^ (-(91 : ℝ)) := by gcongr
  have hfac2 : ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
      ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
        ((Nat.gcd h k : ℝ) ^ (2 - 2 * σ₀) / ((h * k : ℕ) : ℝ) ^ (1 : ℝ)) = S₁' * S₂' :=
    sum_mollifierSupport_gcd_factor (by linarith)
  rw [hfac2, abs_mul S₁' S₂']
  calc |(1 / A) * ∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀)| *
        ‖riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ)‖ * (|S₁'| * |S₂'|)
      ≤ (4 * Real.pi * (Real.log (Real.log T)) ^ (-(91 : ℝ))) * (2 * Real.log T) *
          (((Real.exp C_Y + 2) * (Real.log (Real.log T) / Real.log T)) * 2) := by gcongr
    _ = C_tot * (Real.log (Real.log T) * (Real.log (Real.log T)) ^ (-(91 : ℝ))) := by
        dsimp only [C_tot]; field_simp [(by linarith : (0 : ℝ) < Real.log T).ne']; ring
    _ = C_tot * (Real.log (Real.log T)) ^ (-(90 : ℝ)) := by
        congr 1; nth_rw 1 [← Real.rpow_one (Real.log (Real.log T))]
        rw [← Real.rpow_add (by linarith)]; norm_num
    _ ≤ C_tot * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hll1 (by linarith [min_le_right (K / K') (90 : ℝ)]))
          (by positivity)

/-! ### Section 3: Lemma 2 -/

private lemma continuousOn_riemannZeta_line (σ a b : ℝ) (ha : 0 < a) :
    ContinuousOn (fun u : ℝ ↦ riemannZeta ((σ : ℂ) + Complex.I * (u : ℂ))) (Set.Icc a b) := by
  intro u hu
  have hne : (σ : ℂ) + Complex.I * (u : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith [ha.trans_le hu.1]
  have hline : Continuous fun x : ℝ ↦ (σ : ℂ) + Complex.I * (x : ℂ) := by fun_prop
  exact ((differentiableAt_riemannZeta hne).continuousAt.comp_of_eq
    hline.continuousAt rfl).continuousWithinAt

private lemma continuous_mollifier_line_real (K' T σ : ℝ) :
    Continuous (fun u : ℝ ↦ mollifier K' T ((σ : ℂ) + Complex.I * (u : ℂ))) := by
  simp_rw [mollifier_def]
  refine continuous_finsetSum _ fun m hm ↦ continuous_const.mul
    (Continuous.const_cpow (by fun_prop)
      (Or.inl (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (one_le_of_mem_mollifierSupport hm)))))

private lemma norm_sq_mollifier_expand {K' T σ₀ : ℝ} (u : ℝ) :
    ((‖mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
        ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℂ) *
          ((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
          ((h : ℂ) / (k : ℂ)) ^ (Complex.I * (u : ℂ)) := by
  have hsq : ((‖mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      conj (mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hsq, mollifier_def, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hh_pos : (0 : ℝ) < h := Nat.cast_pos.2 (one_le_of_mem_mollifierSupport hh)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (one_le_of_mem_mollifierSupport hk)
  have hh_ne : (h : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (one_le_of_mem_mollifierSupport hh))
  have hk_ne : (k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (one_le_of_mem_mollifierSupport hk))
  have hconj_h : conj ((h : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) =
      Complex.exp (((Real.log (h : ℝ) : ℝ) : ℂ) * (-((σ₀ : ℂ) - Complex.I * (u : ℂ)))) := by
    rw [Complex.cpow_def_of_ne_zero hh_ne, ← Complex.exp_conj, map_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hh_pos.le, Complex.conj_ofReal]
    simp only [map_neg, map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]; ring_nf
  have hpow_k : (k : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * (u : ℂ))) =
      Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) := by
    rw [Complex.cpow_def_of_ne_zero hk_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hk_pos.le]
  have hrat : ((h : ℂ) / (k : ℂ)) ^ (Complex.I * (u : ℂ)) =
      Complex.exp (((Real.log (h : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * (Complex.I * (u : ℂ))) := by
    have hdiv_pos : 0 < (h : ℝ) / (k : ℝ) := div_pos hh_pos hk_pos
    rw [show (h : ℂ) / (k : ℂ) = (((h : ℝ) / (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hdiv_pos.ne'),
      ← Complex.ofReal_log hdiv_pos.le, Real.log_div hh_pos.ne' hk_pos.ne']
  have hprod : ((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) =
      Complex.exp ((((Real.log (h : ℝ) + Real.log (k : ℝ)) * (-σ₀) : ℝ) : ℂ)) := by
    rw [Nat.cast_mul, Real.rpow_def_of_pos (mul_pos hh_pos hk_pos),
      Real.log_mul hh_pos.ne' hk_pos.ne', Complex.ofReal_exp]
  rw [map_mul, map_intCast, hconj_h, hpow_k, hrat, hprod, Int.cast_mul]
  have hexp_eq :
      Complex.exp (((Real.log (h : ℝ) : ℝ) : ℂ) * (-((σ₀ : ℂ) - Complex.I * (u : ℂ)))) *
        Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-((σ₀ : ℂ) + Complex.I * (u : ℂ)))) =
      Complex.exp (((Real.log (h : ℝ) + Real.log (k : ℝ)) * (-σ₀) : ℝ) : ℂ) *
        Complex.exp (((Real.log (h : ℝ) - Real.log (k : ℝ) : ℝ) : ℂ) * (Complex.I * (u : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  calc _ = ((ArithmeticFunction.moebius h : ℂ) * (ArithmeticFunction.moebius k : ℂ)) *
        (Complex.exp (((Real.log (h : ℝ) : ℝ) : ℂ) * (-((σ₀ : ℂ) - Complex.I * (u : ℂ)))) *
          Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-((σ₀ : ℂ) + Complex.I * (u : ℂ))))) := by
        ring
    _ = _ := by rw [hexp_eq]; ring

private lemma integral_norm_sq_zeta_mul_mollifier_eq {K' T σ₀ A : ℝ} (hA : 0 < A) :
    ((∫ u in A..(2 * A),
        ‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
        ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℂ) *
          ((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
          ∫ u in A..(2 * A), ((h : ℂ) / (k : ℂ)) ^ (Complex.I * (u : ℂ)) *
            ((‖riemannZeta ((σ₀ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
  have hcont_ζ := continuousOn_riemannZeta_line σ₀ A (2 * A) hA
  rw [← intervalIntegral.integral_ofReal]
  let term : ℕ → ℕ → ℝ → ℂ := fun h k u ↦
    ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℂ) *
      ((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
      (((h : ℂ) / (k : ℂ)) ^ (Complex.I * (u : ℂ)) *
        ((‖riemannZeta ((σ₀ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ))
  have hpt : ∀ u : ℝ,
      ((‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T, term h k u := fun u ↦ by
    dsimp only [term]
    rw [norm_mul, mul_pow, Complex.ofReal_mul, norm_sq_mollifier_expand u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (u : ℂ) Complex.I]; ring
  simp_rw [hpt]
  have hterm_int : ∀ h ∈ mollifierSupport K' T, ∀ k ∈ mollifierSupport K' T,
      IntervalIntegrable (term h k) volume A (2 * A) := fun h hh k hk ↦ by
    have hne : (h : ℂ) / (k : ℂ) ≠ 0 := div_ne_zero
      (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (one_le_of_mem_mollifierSupport hh)))
      (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 (one_le_of_mem_mollifierSupport hk)))
    have hc1 : Continuous fun u : ℝ ↦ ((h : ℂ) / (k : ℂ)) ^ (Complex.I * (u : ℂ)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl hne)
    have hc2 : ContinuousOn
        (fun u : ℝ ↦ ((‖riemannZeta ((σ₀ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ))
        (Set.Icc A (2 * A)) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((hcont_ζ.congr fun u _ ↦ by rw [mul_comm Complex.I (u : ℂ)]).norm.pow 2)
    exact (continuousOn_const.mul (hc1.continuousOn.mul hc2)).intervalIntegrable_of_Icc
      (by linarith)
  have hsum_int : ∀ h ∈ mollifierSupport K' T,
      IntervalIntegrable (fun u : ℝ ↦ ∑ k ∈ mollifierSupport K' T, term h k u) volume A (2 * A) :=
    fun h hh ↦ by
      have heq : (fun u : ℝ ↦ ∑ k ∈ mollifierSupport K' T, term h k u) =
          ∑ k ∈ mollifierSupport K' T, term h k := funext fun u ↦ (Finset.sum_apply u _ _).symm
      rw [heq]
      exact IntervalIntegrable.sum (mollifierSupport K' T) fun k hk ↦ hterm_int h hh k hk
  rw [intervalIntegral.integral_finsetSum hsum_int]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun k hk ↦ hterm_int h hh k hk]
  refine Finset.sum_congr rfl fun k _ ↦ intervalIntegral.integral_const_mul _ _

private lemma selberg_main_sum_eq {K' T σ₀ A : ℝ} (hA : 0 < A) :
    (A : ℂ) * riemannZeta ((2 * σ₀ : ℝ) : ℂ) *
        ((∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
          ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
            ((Nat.gcd h k : ℝ) ^ (2 * σ₀) / ((h * k : ℕ) : ℝ) ^ (2 * σ₀)) : ℝ) : ℂ) +
      ((∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ) *
        riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) *
        ((∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
          ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
            ((Nat.gcd h k : ℝ) ^ (2 - 2 * σ₀) / ((h * k : ℕ) : ℝ) ^ (1 : ℝ)) : ℝ) : ℂ) =
      ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
        ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℂ) *
          ((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
          ∫ u in A..(2 * A),
            (riemannZeta ((2 * σ₀ : ℝ) : ℂ) *
              ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ σ₀ : ℝ) : ℂ) +
            (((u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ) *
              riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) *
              ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ (1 - σ₀) : ℝ) : ℂ)) := by
  have hcont_J : ContinuousOn (fun u : ℝ ↦ (((u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ))
      (Set.Icc A (2 * A)) :=
    Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_id.div_const _).rpow_const fun u hu ↦
        Or.inl (div_pos (hA.trans_le hu.1) (by positivity)).ne')
  have hAJ : ((∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ) =
      ∫ u in A..(2 * A), (((u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ) :=
    (intervalIntegral.integral_ofReal).symm
  have hinner : ∀ h ∈ mollifierSupport K' T, ∀ k ∈ mollifierSupport K' T,
      ((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
        ∫ u in A..(2 * A),
          (riemannZeta ((2 * σ₀ : ℝ) : ℂ) *
            ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ σ₀ : ℝ) : ℂ) +
          (((u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ) *
            riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) *
            ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ (1 - σ₀) : ℝ) : ℂ)) =
      (A : ℂ) * riemannZeta ((2 * σ₀ : ℝ) : ℂ) *
          (((Nat.gcd h k : ℝ) ^ (2 * σ₀) / ((h * k : ℕ) : ℝ) ^ (2 * σ₀) : ℝ) : ℂ) +
        ((∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ) *
          riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) *
          (((Nat.gcd h k : ℝ) ^ (2 - 2 * σ₀) / ((h * k : ℕ) : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) := by
    intro h hh k hk
    have hhk_pos : (0 : ℝ) < ((h * k : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.mul_pos (one_le_of_mem_mollifierSupport hh)
        (one_le_of_mem_mollifierSupport hk))
    have hw : ∀ γ : ℝ, ((h * k : ℕ) : ℝ) ^ (-σ₀) *
        ((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ γ =
        (Nat.gcd h k : ℝ) ^ (2 * γ) / ((h * k : ℕ) : ℝ) ^ (γ + σ₀) := fun γ ↦ by
      rw [Real.div_rpow (sq_nonneg _) (by positivity), ← Nat.cast_mul,
        ← Real.rpow_natCast (Nat.gcd h k : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _),
        show ((2 : ℕ) : ℝ) * γ = 2 * γ by norm_num, div_eq_mul_inv,
        ← Real.rpow_neg hhk_pos.le, ← mul_assoc, mul_comm (((h * k : ℕ) : ℝ) ^ (-σ₀)),
        mul_assoc, ← Real.rpow_add hhk_pos, show -σ₀ + -γ = -(γ + σ₀) by ring,
        Real.rpow_neg hhk_pos.le, ← div_eq_mul_inv]
    have h2_int : IntervalIntegrable (fun u : ℝ ↦
        (((u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) *
          ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ (1 - σ₀) : ℝ) : ℂ))
        volume A (2 * A) :=
      ((hcont_J.mul continuousOn_const).mul continuousOn_const).intervalIntegrable_of_Icc
        (by linarith)
    rw [intervalIntegral.integral_add intervalIntegrable_const h2_int,
      intervalIntegral.integral_const, Complex.real_smul,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, ← hAJ,
      show ((2 * A - A : ℝ) : ℂ) = (A : ℂ) by push_cast; ring]
    have hc1 : ((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
        ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ σ₀ : ℝ) : ℂ) =
        (((Nat.gcd h k : ℝ) ^ (2 * σ₀) / ((h * k : ℕ) : ℝ) ^ (2 * σ₀) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hw σ₀, show σ₀ + σ₀ = 2 * σ₀ by ring]
    have hc2 : ((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
        ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ (1 - σ₀) : ℝ) : ℂ) =
        (((Nat.gcd h k : ℝ) ^ (2 - 2 * σ₀) / ((h * k : ℕ) : ℝ) ^ (1 : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hw (1 - σ₀), show 2 * (1 - σ₀) = 2 - 2 * σ₀ by ring,
        show 1 - σ₀ + σ₀ = (1 : ℝ) by ring]
    calc _ = (A : ℂ) * riemannZeta ((2 * σ₀ : ℝ) : ℂ) *
            (((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
              ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ σ₀ : ℝ) : ℂ)) +
          ((∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ) *
            riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) *
            (((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
              ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ (1 - σ₀) : ℝ) : ℂ)) := by ring
      _ = _ := by rw [hc1, hc2]
  simp_rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h hh ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mul_assoc ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℂ),
    hinner h hh k hk]
  push_cast; ring

/-- **Lemma 2, dyadic form**: for `800 < K'` and `K' < K`, there
exists `C > 0` such that eventually as `T → ∞`, uniformly for `T / 2 ≤ A ≤ 2 * T`,
`(1 / A) * ∫_A^{2A} ‖ζ(σ₀ + i u) M(σ₀ + i u) - 1‖² du ≤ C (log log T)^{-min(K / K', 90)}`. -/
theorem exists_integral_dyadic_norm_zeta_mul_mollifier_sub_one_sq_le
    {K K' : ℝ} (hK' : 800 < K') (hK : K' < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, ∀ A : ℝ, T / 2 ≤ A → A ≤ 2 * T →
      (1 / A) * ∫ u in A..(2 * A),
          ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * (u : ℂ)) *
            mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * (u : ℂ)) - 1‖ ^ 2 ≤
        C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
  have hK'_pos : 0 < K' := by linarith
  have hK_pos : 0 < K := by linarith
  have h400_lt : 400 / K' < 1 / 2 := by rw [div_lt_iff₀ hK'_pos]; linarith
  set ε : ℝ := (1 / 2 - 400 / K') / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  obtain ⟨C_S, hC_S, hSelb⟩ := RiemannZeta.selbergIntegral hε
  obtain ⟨C_fm, hC_fm, hFM⟩ :=
    eventually_norm_integral_riemannZeta_mul_mollifier_sub_self_le hK' hK
  obtain ⟨C₁, hC₁, hSum1⟩ := eventually_summand1_sub_one_le hK' hK
  obtain ⟨C₂, hC₂, hSum2⟩ := eventually_summand2_le hK' hK
  have hpow_half : ∀ᶠ T : ℝ in atTop, T ^ (200 / K') ≤ T / 2 := by
    have hexp_neg : 200 / K' - 1 < 0 := by
      have : 200 / K' < 1 / 4 := by rw [div_lt_iff₀ hK'_pos]; linarith
      linarith
    have hlim : Tendsto (fun T : ℝ ↦ T ^ (200 / K' - 1)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < -(200 / K' - 1)) |>.congr fun T ↦ by
        simp only [neg_neg]
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with T hT0 hsm
    have hmul : T ^ (200 / K') = T * T ^ (200 / K' - 1) := by
      nth_rw 2 [← Real.rpow_one T]; rw [← Real.rpow_add hT0]; congr 1; ring
    rw [hmul]; nlinarith
  set C_selb_tot : ℝ := 8 * C_S * (2 : ℝ) ^ (1 / 2 + ε)
  set C_tot : ℝ := C_selb_tot + C₁ + C₂ + 4 * C_fm
  refine ⟨C_tot, by positivity, ?_⟩
  filter_upwards [hFM, hSum1, hSum2, hpow_half, eventually_rpow_neg_le_log_log_rpow_neg hε,
    eventually_sigmaZero_mem hK_pos, eventually_ge_atTop (4 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    tendsto_log_log_atTop.eventually_ge_atTop 1,
    tendsto_log_log_log_atTop.eventually_ge_atTop 1] with
    T hFM_T hS1_T hS2_T hT200 hTε ⟨hσ_lo, hσ_hi⟩ hT4 hlogT1 hll1 hlll1
  intro A hAT_lo hAT_hi
  set σ₀ : ℝ := sigmaZero K T
  have hA2 : 2 ≤ A := by linarith
  have hA_pos : 0 < A := by linarith
  have hT_pos : 0 < T := by linarith
  have hcont_ζ := continuousOn_riemannZeta_line σ₀ A (2 * A) hA_pos
  have hcont_ζM := hcont_ζ.mul (continuous_mollifier_line_real K' T σ₀).continuousOn
  have hint_sq : IntervalIntegrable
      (fun u : ℝ ↦ ‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ^ 2) volume A (2 * A) :=
    (hcont_ζM.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
  have hint_re : IntervalIntegrable
      (fun u : ℝ ↦ (riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))).re) volume A (2 * A) :=
    (Complex.continuous_re.comp_continuousOn hcont_ζM).intervalIntegrable_of_Icc (by linarith)
  set I₂ : ℝ := ∫ u in A..(2 * A),
    ‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
      mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ^ 2
  set I₁ : ℂ := ∫ u in A..(2 * A),
    riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
      mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))
  have hI_expand : (1 / A) * ∫ u in A..(2 * A),
      ‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) - 1‖ ^ 2 =
      (1 / A) * I₂ - 2 * (I₁ / (A : ℂ)).re + 1 := by
    have hpt : ∀ u : ℝ,
        ‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
            mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) - 1‖ ^ 2 =
          ‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
            mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ^ 2 -
          2 * (riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
            mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))).re + 1 := fun u ↦ by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [sub_re, one_re, sub_im, one_im, sub_zero]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hint_sq.sub (hint_re.const_mul 2)) intervalIntegrable_const,
      intervalIntegral.integral_sub hint_sq (hint_re.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hre_int : (∫ u in A..(2 * A), (riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))).re) = I₁.re := by
      simpa [I₁] using Complex.reCLM.intervalIntegral_comp_comm
        (hcont_ζM.intervalIntegrable_of_Icc (by linarith))
    have hI2_fold : (∫ u in A..(2 * A), ‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ))‖ ^ 2) = I₂ := rfl
    rw [hre_int, hI2_fold, show (I₁ / (A : ℂ)).re = I₁.re / A by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]]
    field_simp [hA_pos.ne']; ring
  set S₁_tot : ℝ := ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
    ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
      ((Nat.gcd h k : ℝ) ^ (2 * σ₀) / ((h * k : ℕ) : ℝ) ^ (2 * σ₀))
  set S₂_tot : ℝ := ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
    ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℝ) *
      ((Nat.gcd h k : ℝ) ^ (2 - 2 * σ₀) / ((h * k : ℕ) : ℝ) ^ (1 : ℝ))
  set J_A : ℝ := (1 / A) * ∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀)
  have hI2_eq := integral_norm_sq_zeta_mul_mollifier_eq (K' := K') (T := T) (σ₀ := σ₀) hA_pos
  have hmain_eq := selberg_main_sum_eq (K' := K') (T := T) (σ₀ := σ₀) hA_pos
  have hAJ_real : A * J_A = ∫ u in A..(2 * A), (u / (2 * Real.pi)) ^ (1 - 2 * σ₀) := by
    dsimp only [J_A]; field_simp [hA_pos.ne']
  rw [← hAJ_real] at hmain_eq
  set E_selb : ℂ := ((I₂ : ℂ) - ((A : ℂ) * riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) +
      ((A * J_A : ℝ) : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ))) / (A : ℂ)
  have hEselb_bd : ‖E_selb‖ ≤ C_selb_tot * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
    let errTerm : ℕ → ℕ → ℂ := fun h k ↦
      ((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℂ) *
        ((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ) *
        ((∫ u in A..(2 * A), ((h : ℂ) / (k : ℂ)) ^ (Complex.I * (u : ℂ)) *
            ((‖riemannZeta ((σ₀ : ℂ) + (u : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ)) -
          (∫ u in A..(2 * A),
            (riemannZeta ((2 * σ₀ : ℝ) : ℂ) *
              ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ σ₀ : ℝ) : ℂ) +
            (((u / (2 * Real.pi)) ^ (1 - 2 * σ₀) : ℝ) : ℂ) *
              riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) *
              ((((Nat.gcd h k : ℝ) ^ 2 / ((h : ℝ) * (k : ℝ))) ^ (1 - σ₀) : ℝ) : ℂ))))
    have hdiff_sum : (I₂ : ℂ) - ((A : ℂ) * riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) +
        ((A * J_A : ℝ) : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ)) =
        ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T, errTerm h k := by
      rw [hI2_eq, hmain_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [errTerm]; ring
    have hA_pow : A ^ (1 - σ₀ + ε) ≤ (2 : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε) := by
      calc A ^ (1 - σ₀ + ε) ≤ A ^ (1 / 2 + ε) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ (2 * T) ^ (1 / 2 + ε) := Real.rpow_le_rpow hA_pos.le hAT_hi (by positivity)
        _ = (2 : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε) := Real.mul_rpow zero_le_two hT_pos.le
    have hsum_bd : ‖(I₂ : ℂ) - ((A : ℂ) * riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) +
        ((A * J_A : ℝ) : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ))‖ ≤
        (4 * C_S * (2 : ℝ) ^ (1 / 2 + ε)) * T ^ (1 - ε) := by
      rw [hdiff_sum]
      refine (norm_sum_le _ _).trans ?_
      have hinner_bd : ∀ h ∈ mollifierSupport K' T,
          ‖∑ k ∈ mollifierSupport K' T, errTerm h k‖ ≤
            ∑ k ∈ mollifierSupport K' T,
              ((h : ℝ) ^ (-σ₀) * (k : ℝ) ^ (-σ₀)) *
                (C_S * ((2 : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε)) * T ^ (200 / K')) := by
        intro h hh
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have hhA : (h : ℝ) ≤ A := (le_rpow_of_mem_mollifierSupport hK'_pos (by linarith)
          (by linarith) (by linarith) hh).trans (hT200.trans hAT_lo)
        have hkA : (k : ℝ) ≤ A := (le_rpow_of_mem_mollifierSupport hK'_pos (by linarith)
          (by linarith) (by linarith) hk).trans (hT200.trans hAT_lo)
        have hmin_le : (min h k : ℝ) ≤ T ^ (200 / K') :=
          (by exact_mod_cast min_le_left h k : (min h k : ℝ) ≤ h).trans
            (le_rpow_of_mem_mollifierSupport hK'_pos (by linarith) (by linarith) (by linarith) hh)
        have hmu :
            ‖((ArithmeticFunction.moebius h * ArithmeticFunction.moebius k : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast, Int.cast_mul, abs_mul]
          exact (mul_le_mul (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := h))
            (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)) (abs_nonneg _)
            zero_le_one).trans_eq (mul_one 1)
        have hhk_pow : ‖((((h * k : ℕ) : ℝ) ^ (-σ₀) : ℝ) : ℂ)‖ =
            (h : ℝ) ^ (-σ₀) * (k : ℝ) ^ (-σ₀) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Nat.cast_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        have hselb_hk := hSelb A σ₀ h k hA2 hσ_lo hσ_hi.le (one_le_of_mem_mollifierSupport hh)
          (one_le_of_mem_mollifierSupport hk) hhA hkA
        dsimp only [errTerm]
        rw [norm_mul, norm_mul, hhk_pow]
        calc _ ≤ 1 * ((h : ℝ) ^ (-σ₀) * (k : ℝ) ^ (-σ₀)) *
                (C_S * ((2 : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε)) * T ^ (200 / K')) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hmu (by positivity)) ?_
                (norm_nonneg _) (by positivity)
              exact hselb_hk.trans (mul_le_mul (mul_le_mul_of_nonneg_left hA_pow hC_S.le) hmin_le
                (by positivity) (by positivity))
          _ = _ := by rw [one_mul]
      have hM_sum := sum_mollifierSupport_rpow_neg_le (K' := K') (T := T) hK'_pos (by linarith)
        (by linarith) (by linarith) hσ_lo.le
      have hT_exp : T ^ (1 / 2 + ε) * T ^ (200 / K') * (T ^ (100 / K') * T ^ (100 / K')) =
          T ^ (1 - ε) := by
        rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]
        congr 1; dsimp only [ε]; ring
      calc ∑ h ∈ mollifierSupport K' T, ‖∑ k ∈ mollifierSupport K' T, errTerm h k‖
          ≤ ∑ h ∈ mollifierSupport K' T, ∑ k ∈ mollifierSupport K' T,
              ((h : ℝ) ^ (-σ₀) * (k : ℝ) ^ (-σ₀)) *
                (C_S * ((2 : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε)) * T ^ (200 / K')) :=
            Finset.sum_le_sum hinner_bd
        _ = (∑ h ∈ mollifierSupport K' T, (h : ℝ) ^ (-σ₀)) *
              (∑ k ∈ mollifierSupport K' T, (k : ℝ) ^ (-σ₀)) *
              (C_S * ((2 : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε)) * T ^ (200 / K')) := by
            simp_rw [← Finset.sum_mul, Finset.sum_mul_sum]
        _ ≤ (2 * T ^ (100 / K')) * (2 * T ^ (100 / K')) *
              (C_S * ((2 : ℝ) ^ (1 / 2 + ε) * T ^ (1 / 2 + ε)) * T ^ (200 / K')) := by gcongr
        _ = (4 * C_S * (2 : ℝ) ^ (1 / 2 + ε)) *
              (T ^ (1 / 2 + ε) * T ^ (200 / K') * (T ^ (100 / K') * T ^ (100 / K'))) := by ring
        _ = (4 * C_S * (2 : ℝ) ^ (1 / 2 + ε)) * T ^ (1 - ε) := by rw [hT_exp]
    dsimp only [E_selb]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hA_pos.le]
    calc ‖_‖ / A
        ≤ ((4 * C_S * (2 : ℝ) ^ (1 / 2 + ε)) * T ^ (1 - ε)) / (T / 2) :=
          div_le_div₀ (by positivity) hsum_bd (by positivity) hAT_lo
      _ = C_selb_tot * (T ^ (1 - ε) / T) := by dsimp only [C_selb_tot]; ring
      _ = C_selb_tot * T ^ (-ε) := by
          congr 1; rw [Real.rpow_sub hT_pos, Real.rpow_one, Real.rpow_neg hT_pos.le]
          field_simp [hT_pos.ne']
      _ ≤ C_selb_tot * (Real.log (Real.log T)) ^ (-(90 : ℝ)) :=
          mul_le_mul_of_nonneg_left hTε (by positivity)
      _ ≤ C_selb_tot * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hll1 (by linarith [min_le_right (K / K') (90 : ℝ)]))
            (by positivity)
  have hFM_bd : 2 * ‖I₁ / (A : ℂ) - 1‖ ≤
      4 * C_fm * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
    have hdiv : I₁ / (A : ℂ) - 1 = (I₁ - (A : ℂ)) / (A : ℂ) := by
      field_simp [Complex.ofReal_ne_zero.2 hA_pos.ne']
    rw [hdiv, norm_div, Complex.norm_real, Real.norm_of_nonneg hA_pos.le]
    have hexp_le : 1 / 2 + 100 / K' - 1 ≤ -ε := by
      dsimp only [ε]
      have h100 : 0 < 100 / K' := by positivity
      have h400 : 400 / K' = 4 * (100 / K') := by ring
      linarith
    calc 2 * (‖I₁ - (A : ℂ)‖ / A)
        ≤ 2 * ((C_fm * T ^ (1 / 2 + 100 / K')) / (T / 2)) := by
          gcongr; exact hFM_T A hAT_lo hAT_hi
      _ = 4 * C_fm * (T ^ (1 / 2 + 100 / K') / T) := by ring
      _ = 4 * C_fm * T ^ (1 / 2 + 100 / K' - 1) := by
          congr 1; nth_rw 2 [← Real.rpow_one T]; rw [← Real.rpow_sub hT_pos]
      _ ≤ 4 * C_fm * T ^ (-ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le)
            (by positivity)
      _ ≤ 4 * C_fm * (Real.log (Real.log T)) ^ (-(90 : ℝ)) :=
          mul_le_mul_of_nonneg_left hTε (by positivity)
      _ ≤ 4 * C_fm * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hll1 (by linarith [min_le_right (K / K') (90 : ℝ)]))
            (by positivity)
  have hsum_all : (1 / A) * I₂ - 2 * (I₁ / (A : ℂ)).re + 1 =
      (E_selb + (riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) - 1) +
        (J_A : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ) -
        2 * (I₁ / (A : ℂ) - 1)).re := by
    have hE_eq : E_selb = (I₂ : ℂ) / (A : ℂ) - riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) -
        (J_A : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ) := by
      dsimp only [E_selb]; push_cast; field_simp [Complex.ofReal_ne_zero.2 hA_pos.ne']; ring
    rw [hE_eq, show (I₂ : ℂ) / (A : ℂ) - riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) -
        (J_A : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ) +
        (riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) - 1) +
        (J_A : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ) -
        2 * (I₁ / (A : ℂ) - 1) = ((I₂ / A : ℝ) : ℂ) - 2 * (I₁ / (A : ℂ)) + 1 by push_cast; ring]
    simp only [add_re, sub_re, Complex.ofReal_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      one_re, one_div_mul_eq_div]
  rw [hI_expand, hsum_all]
  have hre_bd : (E_selb + (riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) - 1) +
        (J_A : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ) -
        2 * (I₁ / (A : ℂ) - 1)).re ≤
      ‖E_selb‖ + ‖riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) - 1‖ +
        |J_A| * ‖riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ)‖ * |S₂_tot| +
        2 * ‖I₁ / (A : ℂ) - 1‖ := by
    calc _ ≤ ‖E_selb + (riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) - 1) +
              (J_A : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ) -
              2 * (I₁ / (A : ℂ) - 1)‖ := Complex.re_le_norm _
      _ ≤ ‖E_selb‖ + ‖riemannZeta ((2 * σ₀ : ℝ) : ℂ) * (S₁_tot : ℂ) - 1‖ +
            ‖(J_A : ℂ) * riemannZeta ((2 - 2 * σ₀ : ℝ) : ℂ) * (S₂_tot : ℂ)‖ +
            ‖(2 : ℂ) * (I₁ / (A : ℂ) - 1)‖ :=
          (norm_sub_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ = _ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, norm_mul, Complex.norm_ofNat]
  have hS2_AT := hS2_T A hAT_lo hAT_hi
  dsimp only [C_tot]; linarith

/-- **Lemma 2, `uniformMeasure` form**: specialization of
`exists_integral_dyadic_norm_zeta_mul_mollifier_sub_one_sq_le` to `A = T`. -/
theorem exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_le
    {K K' : ℝ} (hK' : 800 < K') (hK : K' < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      ∫ t, ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * (t : ℂ)) *
            mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * (t : ℂ)) - 1‖ ^ 2
        ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
        C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
  obtain ⟨C, hC, hdy⟩ := exists_integral_dyadic_norm_zeta_mul_mollifier_sub_one_sq_le hK' hK
  refine ⟨C, hC, ?_⟩
  filter_upwards [hdy, eventually_gt_atTop (0 : ℝ)] with T hT hT0
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T), smul_eq_mul,
    show (2 * T - T)⁻¹ = 1 / T by rw [one_div]; congr 1; ring]
  exact hT T (by linarith) (by linarith)

/-- **Lemma 2, `=O[atTop]` form**: when `800 < K' < K ≤ 90 * K'`,
the second moment of `ζ(σ₀ + i t) M(σ₀ + i t) - 1` under `uniformMeasure T (2 * T)` is
`O((log log T)^{-K / K'})`. -/
theorem integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_isBigO
    {K K' : ℝ} (hK' : 800 < K') (hK : K' < K) (hK_le : K ≤ 90 * K') :
    (fun T ↦ ∫ t, ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * (t : ℂ)) *
            mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * (t : ℂ)) - 1‖ ^ 2
        ∂(TauCeti.Probability.uniformMeasure T (2 * T))) =O[atTop]
      (fun T ↦ (Real.log (Real.log T)) ^ (-(K / K'))) := by
  obtain ⟨C, _, hbd⟩ := exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_le hK' hK
  have hmin : min (K / K') (90 : ℝ) = K / K' :=
    min_eq_left ((div_le_iff₀ (by linarith)).2 hK_le)
  refine IsBigO.of_bound C ?_
  filter_upwards [hbd, tendsto_log_log_atTop.eventually_gt_atTop 0] with T hT hll
  rw [hmin] at hT
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hll.le _)]
  exact hT

/-- **Lemma 2, shifted `uniformMeasure` form**: for any shift `h`
satisfying eventually `|h T| ≤ T / 2`, the shifted second moment satisfies the same
`O((log log T)^{-min(K / K', 90)})` bound. -/
theorem exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_shift_le
    {K K' : ℝ} (hK' : 800 < K') (hK : K' < K)
    {h : ℝ → ℝ} (hh : ∀ᶠ T in atTop, |h T| ≤ T / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop,
      ∫ t, ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h T : ℂ))) *
            mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h T : ℂ))) - 1‖ ^ 2
        ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
        C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
  obtain ⟨C, hC, hdy⟩ := exists_integral_dyadic_norm_zeta_mul_mollifier_sub_one_sq_le hK' hK
  refine ⟨(7 / 2) * C, by positivity, ?_⟩
  filter_upwards [hdy, hh, eventually_gt_atTop (0 : ℝ)] with T hT hhT hT0
  set σ₀ : ℝ := sigmaZero K T
  set f : ℝ → ℝ := fun u ↦
    ‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
      mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) - 1‖ ^ 2
  have hlo : T / 2 ≤ T + h T := by linarith [(abs_le.1 hhT).1]
  have hhi : 2 * T + h T ≤ 4 * T := by linarith [(abs_le.1 hhT).2]
  have hcont : ContinuousOn f (Set.Icc (T / 2) (4 * T)) :=
    (((continuousOn_riemannZeta_line σ₀ (T / 2) (4 * T) (by linarith)).mul
      (continuous_mollifier_line_real K' T σ₀).continuousOn).sub continuousOn_const).norm.pow 2
  have hint_sub : ∀ a b : ℝ, T / 2 ≤ a → a ≤ b → b ≤ 4 * T →
      IntervalIntegrable f volume a b := fun a b ha hab hb ↦
    (hcont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hrew : (∫ t, ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h T : ℂ))) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h T : ℂ))) - 1‖ ^ 2
      ∂(TauCeti.Probability.uniformMeasure T (2 * T))) =
      (1 / T) * ∫ u in (T + h T)..(2 * T + h T), f u := by
    rw [TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T), smul_eq_mul,
      show (2 * T - T)⁻¹ = 1 / T by rw [one_div]; congr 1; ring]
    congr 1
    rw [← intervalIntegral.integral_comp_add_right f (h T)]
    refine intervalIntegral.integral_congr fun t _ ↦ by dsimp only [f]; push_cast; rfl
  have hcover : ∫ u in (T + h T)..(2 * T + h T), f u ≤ ∫ u in (T / 2)..(4 * T), f u := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub (T / 2) (T + h T) le_rfl hlo (by linarith))
      (hint_sub (T + h T) (2 * T + h T) hlo (by linarith) hhi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub (T / 2) (2 * T + h T) le_rfl (by linarith) hhi)
      (hint_sub (2 * T + h T) (4 * T) (by linarith) hhi le_rfl)
    have hnn1 : 0 ≤ ∫ u in (T / 2)..(T + h T), f u :=
      intervalIntegral.integral_nonneg hlo fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ u in (2 * T + h T)..(4 * T), f u :=
      intervalIntegral.integral_nonneg hhi fun _ _ ↦ sq_nonneg _
    linarith
  have hsplit3 : ∫ u in (T / 2)..(4 * T), f u =
      (∫ u in (T / 2)..(2 * (T / 2)), f u) + (∫ u in T..(2 * T), f u) +
        (∫ u in (2 * T)..(2 * (2 * T)), f u) := by
    rw [show 2 * (T / 2) = T by ring, show 2 * (2 * T) = 4 * T by ring,
      intervalIntegral.integral_add_adjacent_intervals
        (hint_sub (T / 2) T le_rfl (by linarith) (by linarith))
        (hint_sub T (2 * T) (by linarith) (by linarith) (by linarith)),
      intervalIntegral.integral_add_adjacent_intervals
        (hint_sub (T / 2) (2 * T) le_rfl (by linarith) (by linarith))
        (hint_sub (2 * T) (4 * T) (by linarith) (by linarith) le_rfl)]
  have hmul_dy : ∀ A : ℝ, T / 2 ≤ A → A ≤ 2 * T →
      ∫ u in A..(2 * A), f u ≤ A * (C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ))) := by
    intro A hA1 hA2
    have hA_pos : 0 < A := by linarith
    have hdyA : (1 / A) * ∫ u in A..(2 * A), f u ≤
        C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by simpa [f] using hT A hA1 hA2
    rw [one_div_mul_eq_div, div_le_iff₀ hA_pos] at hdyA
    linarith
  have hb1 := hmul_dy (T / 2) le_rfl (by linarith)
  have hb2 := hmul_dy T (by linarith) (by linarith)
  have hb3 := hmul_dy (2 * T) (by linarith) le_rfl
  rw [hrew]
  calc (1 / T) * ∫ u in (T + h T)..(2 * T + h T), f u
      ≤ (1 / T) * ((T / 2) * (C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ))) +
          T * (C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ))) +
          (2 * T) * (C * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)))) :=
        mul_le_mul_of_nonneg_left (hcover.trans (hsplit3.symm ▸ by linarith)) (by positivity)
    _ = ((7 / 2) * C) * (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) := by
        field_simp [hT0.ne']; ring

/-! ### Section 4: Proposition 2 -/

private lemma abs_log_norm_sub_log_norm_inv_le_log_two {z w : ℂ} (hzw : ‖z * w - 1‖ ≤ 1 / 2) :
    |Real.log ‖z‖ - Real.log ‖w⁻¹‖| ≤ Real.log 2 := by
  have hlo : (1 / 2 : ℝ) ≤ ‖z * w‖ := by
    have h2 : ‖(1 : ℂ)‖ ≤ ‖z * w‖ + ‖z * w - 1‖ := by
      simpa [sub_eq_add_neg] using norm_sub_le (z * w) (z * w - 1)
    rw [norm_one] at h2; linarith
  have hhi : ‖z * w‖ ≤ 2 := by
    have h1 : ‖z * w‖ ≤ ‖z * w - 1‖ + ‖(1 : ℂ)‖ := by
      simpa using norm_add_le (z * w - 1) (1 : ℂ)
    rw [norm_one] at h1; linarith
  have hprod_pos : 0 < ‖z‖ * ‖w‖ := by rw [← norm_mul]; linarith
  have hz_ne : ‖z‖ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  have hw_ne : ‖w‖ ≠ 0 := fun h ↦ by simp [h] at hprod_pos
  have hlog_eq : Real.log ‖z‖ - Real.log ‖w⁻¹‖ = Real.log ‖z * w‖ := by
    rw [norm_inv, Real.log_inv, sub_neg_eq_add, ← Real.log_mul hz_ne hw_ne, norm_mul]
  rw [hlog_eq, abs_le]
  refine ⟨?_, Real.log_le_log (by linarith) hhi⟩
  have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hlo
  rwa [one_div, Real.log_inv] at h1

private lemma split_event_coord_bounds {K' T σ₀ s h_val : ℝ} (hT0 : 0 < T)
    (hs : 0 < s) (hh : |h_val| ≤ T / 2) :
    let μ := TauCeti.Probability.uniformMeasure T (2 * T)
    let E := {t : ℝ |
      ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) - 1‖ ≤ 1 / 2}
    MeasurableSet E ∧
    IntegrableOn (fun t : ℝ ↦
      |Real.log ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ)))‖ / s -
       Real.log ‖(mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))))⁻¹‖ / s|)
      E μ ∧
    (∫ t in E,
      |Real.log ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ)))‖ / s -
       Real.log ‖(mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))))⁻¹‖ / s| ∂μ) ≤
      Real.log 2 / s ∧
    (μ Eᶜ).toReal ≤
      4 * ∫ t, ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) - 1‖ ^ 2 ∂μ := by
  intro μ E
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith)
  have hmeas_ζ : Measurable fun t : ℝ ↦
      riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) :=
    TauCeti.measurable_riemannZeta.comp (by fun_prop)
  have hmeas_M : Measurable fun t : ℝ ↦
      mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) :=
    measurable_mollifier_line K' T σ₀ h_val
  have hmeas_E : MeasurableSet E :=
    measurableSet_Iic.preimage (((hmeas_ζ.mul hmeas_M).sub measurable_const).norm)
  have hmeas_diff : Measurable fun t : ℝ ↦
      |Real.log ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ)))‖ / s -
       Real.log ‖(mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))))⁻¹‖ / s| :=
    continuous_abs.measurable.comp
      ((hmeas_ζ.norm.log.div_const s).sub (hmeas_M.inv.norm.log.div_const s))
  have hpt_E : ∀ t ∈ E,
      |Real.log ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ)))‖ / s -
       Real.log ‖(mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))))⁻¹‖ / s| ≤
        Real.log 2 / s := fun t ht ↦ by
    rw [← sub_div, abs_div, abs_of_pos hs]
    exact div_le_div_of_nonneg_right (abs_log_norm_sub_log_norm_inv_le_log_two ht) hs.le
  have hint_E : IntegrableOn (fun t : ℝ ↦
      |Real.log ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ)))‖ / s -
       Real.log ‖(mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))))⁻¹‖ / s|)
      E μ :=
    Integrable.of_bound hmeas_diff.aestronglyMeasurable (Real.log 2 / s)
      (ae_restrict_of_forall_mem hmeas_E fun t ht ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_E t ht)
  have hI_E : (∫ t in E,
      |Real.log ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ)))‖ / s -
       Real.log ‖(mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))))⁻¹‖ / s| ∂μ) ≤
      Real.log 2 / s := by
    calc ∫ t in E, _ ∂μ ≤ ∫ _ in E, (Real.log 2 / s) ∂μ :=
          setIntegral_mono_on hint_E (integrable_const _) hmeas_E hpt_E
      _ = (μ E).toReal * (Real.log 2 / s) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ 1 * (Real.log 2 / s) :=
          mul_le_mul_of_nonneg_right (by
            have hle := ENNReal.toReal_mono (measure_ne_top μ Set.univ)
              (measure_mono (Set.subset_univ E))
            simpa using hle) (by positivity)
      _ = Real.log 2 / s := one_mul _
  have hcont_g : ContinuousOn (fun t : ℝ ↦
      ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) - 1‖ ^ 2)
      (Set.Icc T (2 * T)) := by
    have hshift : ContinuousOn (fun u : ℝ ↦
        ‖riemannZeta ((σ₀ : ℂ) + Complex.I * (u : ℂ)) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * (u : ℂ)) - 1‖ ^ 2)
        (Set.Icc (T + h_val) (2 * T + h_val)) :=
      (((continuousOn_riemannZeta_line σ₀ (T + h_val) (2 * T + h_val)
        (by linarith [(abs_le.1 hh).1])).mul
        (continuous_mollifier_line_real K' T σ₀).continuousOn).sub continuousOn_const).norm.pow 2
    have hcomp := hshift.comp (s := Set.Icc T (2 * T))
      (by fun_prop : Continuous fun t : ℝ ↦ t + h_val).continuousOn
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hcomp.congr fun t _ ↦ by simp only [Function.comp_apply, Complex.ofReal_add]
  have hint_g : Integrable (fun t : ℝ ↦
      ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) - 1‖ ^ 2) μ :=
    TauCeti.Probability.integrable_uniformMeasure
      (hcont_g.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have hmarkov : (μ Eᶜ).toReal ≤
      4 * ∫ t, ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) *
        mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) - 1‖ ^ 2 ∂μ := by
    have h14 : (1 / 4 : ℝ) * (μ Eᶜ).toReal ≤
        ∫ t in Eᶜ, ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) - 1‖ ^ 2 ∂μ := by
      calc (1 / 4 : ℝ) * (μ Eᶜ).toReal
          = ∫ _ in Eᶜ, (1 / 4 : ℝ) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
        _ ≤ ∫ t in Eᶜ, _ ∂μ :=
            setIntegral_mono_on (integrable_const _) hint_g.integrableOn hmeas_E.compl fun t ht ↦ by
              have hgt : (1 / 2 : ℝ) < _ := not_le.1 ht
              nlinarith
    have hle_full : ∫ t in Eᶜ, ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) - 1‖ ^ 2 ∂μ ≤
        ∫ t, ‖riemannZeta ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) *
          mollifier K' T ((σ₀ : ℂ) + Complex.I * ((t : ℂ) + (h_val : ℂ))) - 1‖ ^ 2 ∂μ :=
      setIntegral_le_integral hint_g (ae_of_all _ fun _ ↦ sq_nonneg _)
    linarith
  exact ⟨hmeas_E, hint_E, hI_E, hmarkov⟩

/-- **Proposition 2**: for `800 < K' < K` and shifts satisfying
eventually `|h T| ≤ T / 2` and `|h' T| ≤ T / 2`, the Dudley distance between the off-axis
observable `vecW` and the mollifier observable `vecX` is `O(1 / √(log log T))`. -/
theorem dudleyDistRV_vecW_vecX_isBigO
    {K K' : ℝ} (hK' : 800 < K') (hK : K' < K)
    {h h' : ℝ → ℝ} (hh : ∀ᶠ T in atTop, |h T| ≤ T / 2)
    (hh' : ∀ᶠ T in atTop, |h' T| ≤ T / 2) :
    (fun T ↦ dudleyDistRV (TauCeti.Probability.uniformMeasure T (2 * T))
      (vecW K T (h T) (h' T)) (vecX K K' T (h T) (h' T))) =O[atTop]
    (fun T ↦ 1 / Real.sqrt (Real.log (Real.log T))) := by
  obtain ⟨C₁, hC₁, hbd1⟩ :=
    exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_shift_le hK' hK hh
  obtain ⟨C₂, hC₂, hbd2⟩ :=
    exists_integral_uniformMeasure_norm_zeta_mul_mollifier_sub_one_sq_shift_le hK' hK hh'
  have hmin_ge : (1 / 2 : ℝ) ≤ min (K / K') 90 :=
    le_min (by have : 1 < K / K' := (one_lt_div (by linarith)).2 hK; linarith) (by norm_num)
  refine IsBigO.of_bound (2 * Real.sqrt 2 * Real.log 2 + 8 * C₁ + 8 * C₂) ?_
  filter_upwards [hbd1, hbd2, hh, hh', eventually_gt_atTop (0 : ℝ), eventually_stdDev_pos,
    tendsto_log_log_atTop.eventually_ge_atTop 1] with T h1 h2 hhT hh'T hT0 hs hll1
  set μ := TauCeti.Probability.uniformMeasure T (2 * T)
  have : IsProbabilityMeasure μ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith)
  set E₀ : Set ℝ := {t : ℝ |
    ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h T : ℂ))) *
      mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h T : ℂ))) - 1‖ ≤ 1 / 2}
  set E₁ : Set ℝ := {t : ℝ |
    ‖riemannZeta ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h' T : ℂ))) *
      mollifier K' T ((sigmaZero K T : ℂ) + Complex.I * ((t : ℂ) + (h' T : ℂ))) - 1‖ ≤ 1 / 2}
  have hc0 := split_event_coord_bounds (K' := K') (σ₀ := sigmaZero K T) hT0 hs hhT
  have hc1 := split_event_coord_bounds (K' := K') (σ₀ := sigmaZero K T) hT0 hs hh'T
  have hdud := dudleyDistRV_fin2_le_split_event μ
    (measurable_vecW K T (h T) (h' T)).aemeasurable
    (measurable_vecX K K' T (h T) (h' T)).aemeasurable
    hc0.1 hc1.1
    (by simpa [vecW_def, vecX_def] using hc0.2.1)
    (by simpa [vecW_def, vecX_def] using hc1.2.1)
  have hrpow_le : (Real.log (Real.log T)) ^ (-(min (K / K') 90 : ℝ)) ≤
      1 / Real.sqrt (Real.log (Real.log T)) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hll1 (by linarith)
  have hsd_eq : Real.log 2 / stdDev T =
      (Real.sqrt 2 * Real.log 2) * (1 / Real.sqrt (Real.log (Real.log T))) := by
    rw [stdDev_def, one_div_mul_eq_div, Real.sqrt_div (by linarith)]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
    have hsqll : Real.sqrt (Real.log (Real.log T)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    field_simp [hsq2, hsqll]
  have hI0 : ∫ t in E₀, |vecW K T (h T) (h' T) t 0 - vecX K K' T (h T) (h' T) t 0| ∂μ ≤
      Real.log 2 / stdDev T := by simpa [vecW_def, vecX_def, E₀] using hc0.2.2.1
  have hI1 : ∫ t in E₁, |vecW K T (h T) (h' T) t 1 - vecX K K' T (h T) (h' T) t 1| ∂μ ≤
      Real.log 2 / stdDev T := by simpa [vecW_def, vecX_def, E₁] using hc1.2.2.1
  have hP0 : (μ E₀ᶜ).toReal ≤ 4 * C₁ * (1 / Real.sqrt (Real.log (Real.log T))) :=
    hc0.2.2.2.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
  have hP1 : (μ E₁ᶜ).toReal ≤ 4 * C₂ * (1 / Real.sqrt (Real.log (Real.log T))) :=
    hc1.2.2.2.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow_le (by positivity)))
  rw [Real.norm_of_nonneg (dudleyDistRV_nonneg _ _ _), Real.norm_of_nonneg (by positivity)]
  change dudleyDistRV μ (vecW K T (h T) (h' T)) (vecX K K' T (h T) (h' T)) ≤ _
  linarith

end

end SelbergCLT

end Papers.arxiv_2212_01411
