module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ernst Schulte-Geers and Bo Waggoner, "Balls and Bins - Simple Concentration Bounds",
arXiv:2205.14494, https://arxiv.org/abs/2205.14494. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2205_14494.LowerBound
public import Papers.arxiv_2205_14494.UpperBound

import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Expected Waiting Time, Flajolet Integral, and Uniform Optimality

This module formalizes the expected waiting-time bounds, Flajolet integral representation,
constant `c_k` lower/upper bounds, and uniform-distribution sharpness limit for the balls-and-bins
waiting time `waitTime X k` until some bin reaches load at least `k`:

- **Two-sided expected waiting-time bounds**: `Papers.«arxiv-2205.14494».cor_expected_wait` and
  `Papers.«arxiv-2205.14494».cor_expected_wait_canonicalBallsMeasure` prove
  `(1 / e) * (k / (k + 1)) * (k / ‖p‖_k) ≤ E[waitTime X k] ≤ k / ‖p‖_k` for `1 ≤ k`, using the
  negative-binomial tail series `Papers.«arxiv-2205.14494».hasSum_binomial_real_lt_eq` and integral
  comparison against `max 0 (1 - (m * e * ‖p‖_k / k) ^ k)`.
- **Truncated exponential bound and Flajolet integral**: `Papers.«arxiv-2205.14494».expTrunc`,
  `Papers.«arxiv-2205.14494».exp_neg_div_factorial_le_expTrunc_mul_exp`, and
  `Papers.«arxiv-2205.14494».integral_natCast_waitTime_eq_flajolet`.
- **Best-possible lower bound constant for `‖p‖_k * E[waitTime X k]`**:
  `Papers.«arxiv-2205.14494».waitTimeConst`,
  `Papers.«arxiv-2205.14494».waitTimeConst_eq_factorial_mul_gamma`,
  `Papers.«arxiv-2205.14494».loadNorm_mul_integral_waitTime_ge`,
  `Papers.«arxiv-2205.14494».loadNorm_mul_integral_waitTime_le`,
  `Papers.«arxiv-2205.14494».tendsto_loadNorm_mul_waitTime_uniformSimplex`, and
  `Papers.«arxiv-2205.14494».waitTimeConst_best_possible`.
- **Non-vacuity witnesses**: `Papers.«arxiv-2205.14494».exists_expected_wait_fin2_exact_witness` and
  `Papers.«arxiv-2205.14494».exists_expected_wait_fin3_nonuniform_witness`.

## Main declarations

* `Papers.«arxiv-2205.14494».cor_expected_wait`,
  `Papers.«arxiv-2205.14494».cor_expected_wait_canonicalBallsMeasure`
* `Papers.«arxiv-2205.14494».expTrunc`,
  `Papers.«arxiv-2205.14494».exp_neg_div_factorial_le_expTrunc_mul_exp`,
  `Papers.«arxiv-2205.14494».integral_natCast_waitTime_eq_flajolet`
* `Papers.«arxiv-2205.14494».waitTimeConst`,
  `Papers.«arxiv-2205.14494».waitTimeConst_eq_factorial_mul_gamma`,
  `Papers.«arxiv-2205.14494».loadNorm_mul_integral_waitTime_ge`,
  `Papers.«arxiv-2205.14494».loadNorm_mul_integral_waitTime_le`,
  `Papers.«arxiv-2205.14494».tendsto_loadNorm_mul_waitTime_uniformSimplex`,
  `Papers.«arxiv-2205.14494».waitTimeConst_best_possible`
* `Papers.«arxiv-2205.14494».exists_expected_wait_fin2_exact_witness`,
  `Papers.«arxiv-2205.14494».exists_expected_wait_fin3_nonuniform_witness`

## Source correspondence

Formalizes Section 1.1 (Corollary 5, lines 150–158) and Section 5.1 (lines
523–564) of `arXiv:2205.14494` (`max-loaded-bin_fin.tex`):

* Corollary 5 (lines 152–158, 527–548):
  `Papers.«arxiv-2205.14494».cor_expected_wait`,
  `Papers.«arxiv-2205.14494».cor_expected_wait_canonicalBallsMeasure`.
* Flajolet integral representation and exponential truncation bound (lines 552–560):
  `Papers.«arxiv-2205.14494».expTrunc`,
  `Papers.«arxiv-2205.14494».integral_natCast_waitTime_eq_flajolet`,
  `Papers.«arxiv-2205.14494».exp_neg_div_factorial_le_expTrunc_mul_exp`.
* Proposition (1) & (2) inequalities and uniform optimality (lines 556–564):
  `Papers.«arxiv-2205.14494».waitTimeConst`,
  `Papers.«arxiv-2205.14494».waitTimeConst_eq_factorial_mul_gamma`,
  `Papers.«arxiv-2205.14494».loadNorm_mul_integral_waitTime_ge`,
  `Papers.«arxiv-2205.14494».loadNorm_mul_integral_waitTime_le`,
  `Papers.«arxiv-2205.14494».tendsto_loadNorm_mul_waitTime_uniformSimplex`,
  `Papers.«arxiv-2205.14494».waitTimeConst_best_possible`.

-/

public section

noncomputable section

open Convexity Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

namespace Papers.arxiv_2205_14494

/-! ### Expectation tail-sum and expected waiting-time bounds -/

section CorollaryExpectedWait

private lemma integral_natCast_waitTime_eq_sum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ι} (hX : ∀ j, AEMeasurable (X j) P) (k : ℕ) :
    ∫ ω, (waitTime X k ω : ℝ) ∂P =
      ∑ m ∈ Finset.range ((k - 1) * Fintype.card ι + 1), P.real {ω | m < waitTime X k ω} := by
  let M : ℕ := (k - 1) * Fintype.card ι + 1
  have hwt_ae_meas : AEMeasurable (waitTime X k) P := aemeasurable_waitTime hX k
  let W : Ω → ℕ := hwt_ae_meas.mk (waitTime X k)
  have hW_meas : Measurable W := hwt_ae_meas.measurable_mk
  have hW_ae : waitTime X k =ᵐ[P] W := hwt_ae_meas.ae_eq_mk
  have hwt_le : ∀ ω, waitTime X k ω ≤ M := fun ω ↦ waitTime_le_pigeonhole X k ω
  have hcast_ae : (fun ω ↦ (waitTime X k ω : ℝ)) =ᵐ[P]
      fun ω ↦ ∑ m ∈ Finset.range M, Set.indicator {ω' | m < W ω'} (1 : Ω → ℝ) ω := by
    filter_upwards [hW_ae] with ω hω
    have heq : (Finset.range M).filter (fun m ↦ m < waitTime X k ω) =
        Finset.range (waitTime X k ω) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le (hwt_le ω), h⟩⟩
    have hcard : ((Finset.range M).filter (fun m ↦ m < waitTime X k ω)).card =
        waitTime X k ω := by
      rw [heq, Finset.card_range]
    calc
      (waitTime X k ω : ℝ)
          = (((Finset.range M).filter (fun m ↦ m < waitTime X k ω)).card : ℝ) := by
              rw [hcard]
      _ = ∑ m ∈ Finset.range M, Set.indicator {ω' | m < W ω'} (1 : Ω → ℝ) ω := by
              rw [Finset.card_filter, Nat.cast_sum]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              have hlt_iff : m < waitTime X k ω ↔ m < W ω := by rw [hω]
              by_cases hm : m < waitTime X k ω
              · simp [Set.indicator, hm, hlt_iff.mp hm]
              · simp [Set.indicator, hm, hlt_iff.not.mp hm]
  have hmeas_lt : ∀ m : ℕ, MeasurableSet {ω' | m < W ω'} := fun m ↦
    hW_meas measurableSet_Ioi
  have hint_ind : ∀ m : ℕ, Integrable (Set.indicator {ω' | m < W ω'} (1 : Ω → ℝ)) P :=
    fun m ↦ (integrable_const (1 : ℝ)).indicator (hmeas_lt m)
  rw [integral_congr_ae hcast_ae, integral_finsetSum _ fun m _ ↦ hint_ind m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_indicator_one (hmeas_lt m)]
  refine measureReal_congr ?_
  filter_upwards [hW_ae] with ω hω
  simp [hω]

private lemma measureReal_lt_waitTime_eq_zero_of_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (X : ℕ → Ω → ι) {k m : ℕ} (hm : (k - 1) * Fintype.card ι + 1 ≤ m) :
    P.real {ω | m < waitTime X k ω} = 0 := by
  have hempty : {ω | m < waitTime X k ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (waitTime_le_pigeonhole X k ω).trans hm
  rw [hempty, measureReal_empty]

private lemma integral_natCast_waitTime_eq_tsum {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ι} (hX : ∀ j, AEMeasurable (X j) P) (k : ℕ) :
    HasSum (fun m : ℕ ↦ P.real {ω | m < waitTime X k ω}) (∫ ω, (waitTime X k ω : ℝ) ∂P) := by
  rw [integral_natCast_waitTime_eq_sum hX k]
  refine hasSum_sum_of_ne_finset_zero (s := Finset.range ((k - 1) * Fintype.card ι + 1))
    fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  exact measureReal_lt_waitTime_eq_zero_of_le P X hm

private lemma hasSum_binomial_real_singleton {α : unitInterval} (hα : 0 < (α : ℝ)) (j : ℕ) :
    HasSum (fun m : ℕ ↦ Bin(m, α).real {j}) (1 / (α : ℝ)) := by
  rcases (unitInterval.le_one α).eq_or_lt with hα1 | hα_lt1
  · have hite : (fun m : ℕ ↦ Bin(m, α).real {j}) = fun m ↦ if m = j then (1 : ℝ) else 0 := by
      ext m
      rw [binomial_real_singleton, hα1, sub_self]
      rcases eq_or_ne m j with rfl | hmj
      · simp
      · by_cases hjm : j ≤ m
        · have hnz : m - j ≠ 0 := by omega
          simp [zero_pow hnz, hmj]
        · have hchoose0 : m.choose j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hjm)
          simp [hchoose0, hmj]
    rw [hite, hα1, div_one]
    exact hasSum_ite_eq j (1 : ℝ)
  · have hzero : ∀ m < j, Bin(m, α).real {j} = 0 := fun m hm ↦ by
      rw [binomial_real_singleton, Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_mul, zero_mul]
    rw [← hasSum_nat_add_iff' j,
      Finset.sum_eq_zero fun m hm ↦ hzero m (Finset.mem_range.mp hm), sub_zero]
    have hq_abs : |1 - (α : ℝ)| < 1 :=
      abs_lt.mpr ⟨by linarith [unitInterval.le_one α], by linarith⟩
    have hmc := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
      (r := ((j + 1 : ℕ) : ℝ)) hq_abs).mul_left ((α : ℝ) ^ j)
    have hval : (α : ℝ) ^ j * (1 / (1 - (1 - (α : ℝ))) ^ ((j + 1 : ℕ) : ℝ)) = 1 / (α : ℝ) := by
      rw [sub_sub_cancel, Real.rpow_natCast, pow_succ]
      field_simp [hα.ne']
    rw [hval] at hmc
    refine hmc.congr_fun fun r ↦ ?_
    rw [binomial_real_singleton, add_comm r j, Nat.add_sub_cancel_left]
    have hchoose : Ring.multichoose ((j + 1 : ℕ) : ℝ) r = (((j + r).choose j : ℕ) : ℝ) := by
      have hrfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      apply mul_left_cancel₀ hrfac
      have h1 : (r.factorial : ℝ) * Ring.multichoose ((j + 1 : ℕ) : ℝ) r =
          (ascPochhammer ℕ r).smeval ((j + 1 : ℕ) : ℝ) := by
        simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer
          ((j + 1 : ℕ) : ℝ) r
      have h2 : (ascPochhammer ℕ r).smeval ((j + 1 : ℕ) : ℝ) =
          (((ascPochhammer ℕ r).smeval (j + 1) : ℕ) : ℝ) := by
        simpa using (Polynomial.smeval_at_natCast (ascPochhammer ℕ r) (j + 1))
      have h3 : (ascPochhammer ℕ r).smeval (j + 1) = r.factorial * (j + r).choose j := by
        have hnat := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (j + 1) r
        have hm : Ring.multichoose (j + 1) r = Nat.multichoose (j + 1) r := rfl
        rw [smul_eq_mul, hm, Nat.multichoose_eq, show j + 1 + r - 1 = j + r by omega] at hnat
        have hsym : (j + r).choose r = (j + r).choose j := by
          rw [← Nat.choose_symm (by omega : j ≤ j + r), Nat.add_sub_cancel_left]
        rw [hsym] at hnat
        exact hnat.symm
      rw [h1, h2, h3, Nat.cast_mul]
    rw [hchoose]
    ring

/-- The infinite sum of binomial lower-tail probabilities `∑ m, Bin(m, α).real {j | j < k}`
equals `k / α` for `0 < (α : ℝ)`. -/
theorem hasSum_binomial_real_lt_eq {α : unitInterval} (hα : 0 < (α : ℝ)) (k : ℕ) :
    HasSum (fun m : ℕ ↦ Bin(m, α).real {j : ℕ | j < k}) ((k : ℝ) / (α : ℝ)) := by
  have hsum : HasSum (fun m : ℕ ↦ ∑ j ∈ Finset.range k, Bin(m, α).real {j})
      (∑ _j ∈ Finset.range k, (1 / (α : ℝ))) :=
    hasSum_sum fun j _ ↦ hasSum_binomial_real_singleton hα j
  have hsum_val : (∑ _j ∈ Finset.range k, (1 / (α : ℝ))) = (k : ℝ) / (α : ℝ) := by
    simp [nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum_val] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  have hset : {j : ℕ | j < k} = ((Finset.range k : Finset ℕ) : Set ℕ) := by
    ext j; simp
  rw [hset, sum_measureReal_singleton]

private lemma nat_choose_le_exp_mul_div_pow_wait (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (m.choose k : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
    exact (Finset.single_le_sum (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hs
  have hdesc : (m.choose k : ℝ) * (k.factorial : ℝ) ≤ (m : ℝ) ^ k := by
    exact_mod_cast (by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow m k : m.choose k * k.factorial ≤ m ^ k)
  have hexp_pow : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  have hk_pow_le : (k : ℝ) ^ k ≤ Real.exp 1 ^ k * (k.factorial : ℝ) := by
    rw [hexp_pow] at hterm
    exact (div_le_iff₀ hfact_pos).mp hterm
  have hmul : (m.choose k : ℝ) * (k : ℝ) ^ k ≤ (Real.exp 1 * (m : ℝ)) ^ k := calc
    (m.choose k : ℝ) * (k : ℝ) ^ k
        ≤ (m.choose k : ℝ) * (Real.exp 1 ^ k * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hk_pow_le (Nat.cast_nonneg _)
    _ = Real.exp 1 ^ k * ((m.choose k : ℝ) * (k.factorial : ℝ)) := by ring
    _ ≤ Real.exp 1 ^ k * (m : ℝ) ^ k := mul_le_mul_of_nonneg_left hdesc (by positivity)
    _ = (Real.exp 1 * (m : ℝ)) ^ k := (mul_pow _ _ _).symm
  rw [div_pow]
  exact (le_div_iff₀ (pow_pos hk_pos k)).mpr hmul

private lemma integral_max_zero_sub_mul_pow_eq {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (0 : ℝ)..(1 / α), max 0 (1 - (x * α) ^ k) =
      ((k : ℝ) / ((k : ℝ) + 1)) * (1 / α) := by
  set M : ℝ := 1 / α
  have hM_pos : 0 < M := one_div_pos.mpr hα
  have hcongr : Set.EqOn (fun x : ℝ ↦ max 0 (1 - (x * α) ^ k)) (fun x ↦ 1 - (x * α) ^ k)
      (Set.uIcc 0 M) := by
    intro x hx
    rw [Set.uIcc_of_le hM_pos.le] at hx
    have hxa : x * α ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hx.2 hα.le
      simpa only [M, one_div_mul_cancel hα.ne'] using this
    exact max_eq_right (sub_nonneg.mpr (pow_le_one₀ (mul_nonneg hx.1 hα.le) hxa))
  have hint_sub : IntervalIntegrable (fun x : ℝ ↦ (x * α) ^ k) volume 0 M :=
    (by fun_prop : Continuous fun x : ℝ ↦ (x * α) ^ k).intervalIntegrable 0 M
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_sub intervalIntegrable_const hint_sub,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hpow_int : ∫ x in (0 : ℝ)..M, (x * α) ^ k = α ^ k * (M ^ (k + 1) / ((k : ℝ) + 1)) := by
    have hfun : (fun x : ℝ ↦ (x * α) ^ k) = fun x ↦ α ^ k * x ^ k := by
      ext x; rw [mul_pow, mul_comm]
    rw [hfun, intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega), sub_zero]
  rw [hpow_int]
  have hMα : M * α = 1 := one_div_mul_cancel hα.ne'
  calc
    M - α ^ k * (M ^ (k + 1) / ((k : ℝ) + 1))
        = M - (M * α) ^ k * M / ((k : ℝ) + 1) := by rw [mul_pow, pow_succ]; ring
    _ = M - M / ((k : ℝ) + 1) := by rw [hMα, one_pow, one_mul]
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * M := by field_simp; ring

/-- Lower and upper bounds on the expected waiting time for any finite bin type `ι`,
`p : Convexity.StdSimplex ℝ≥0 ι`, i.i.d. sequence `X` with law `categoricalMeasure p`, and
`1 ≤ k`: `(1 / e) * (k / (k + 1)) * (k / ‖p‖_k) ≤ E[waitTime X k] ≤ k / ‖p‖_k`. -/
theorem cor_expected_wait {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {k : ℕ} (hk : 1 ≤ k) :
    (1 / Real.exp 1) * ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / loadNorm p k) ≤
        ∫ ω, (waitTime X k ω : ℝ) ∂P ∧
      ∫ ω, (waitTime X k ω : ℝ) ∂P ≤ (k : ℝ) / loadNorm p k := by
  have := hind.isProbabilityMeasure
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hnorm_pos : 0 < loadNorm p k := loadNorm_pos p hk_pos
  let α_bin : unitInterval := loadNormToUnitInterval p k hkR
  have hα_pos : 0 < (α_bin : ℝ) := by simpa [α_bin] using hnorm_pos
  have hwt_hasSum := integral_natCast_waitTime_eq_tsum (fun j ↦ (hX j).aemeasurable) k
  have hbin_hasSum :
      HasSum (fun m ↦ Bin(m, α_bin).real {j | j < k}) ((k : ℝ) / loadNorm p k) := by
    simpa [α_bin] using hasSum_binomial_real_lt_eq hα_pos k
  have hub : ∫ ω, (waitTime X k ω : ℝ) ∂P ≤ (k : ℝ) / loadNorm p k := by
    refine hasSum_le (fun m ↦ ?_) hwt_hasSum hbin_hasSum
    have hset_lt : {ω | m < waitTime X k ω} = {ω | maxLoad X m ω < k} := by
      ext ω; exact lt_waitTime_iff X k m ω
    have hcompl_X : {ω | maxLoad X m ω < k} = ({ω | k ≤ maxLoad X m ω})ᶜ := by ext ω; simp
    have hmX : NullMeasurableSet {ω | k ≤ maxLoad X m ω} P :=
      (aemeasurable_maxLoad (fun j ↦ (hX j).aemeasurable) m).nullMeasurableSet_preimage
        measurableSet_Ici
    have haddX := measureReal_add_measureReal_compl₀ hmX
    rw [probReal_univ, ← hcompl_X, ← hset_lt] at haddX
    have hcompl_B : ({j : ℕ | j < k} : Set ℕ) = ({j : ℕ | k ≤ j} : Set ℕ)ᶜ := by ext j; simp
    have haddB := measureReal_add_measureReal_compl (s := {j : ℕ | k ≤ j}) .of_discrete
      (μ := Bin(m, α_bin))
    rw [probReal_univ, ← hcompl_B] at haddB
    have hlow := prop_lower_bound hind hX m hk
    change Bin(m, α_bin).real {j : ℕ | k ≤ j} ≤ P.real {ω | k ≤ maxLoad X m ω} at hlow
    linarith
  have hlb : (1 / Real.exp 1) * ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / loadNorm p k) ≤
      ∫ ω, (waitTime X k ω : ℝ) ∂P := by
    set α : ℝ := Real.exp 1 * loadNorm p k / (k : ℝ)
    set M : ℝ := 1 / α
    have hα_pos' : 0 < α := by positivity
    have hM_pos : 0 < M := by positivity
    let f : ℝ → ℝ := fun x ↦ max 0 (1 - (x * α) ^ k)
    let N : ℕ := Nat.ceil M
    let R : ℕ := max ((k - 1) * Fintype.card ι + 1) N
    have hMR : M ≤ (R : ℝ) := (Nat.le_ceil M).trans (Nat.cast_le.mpr (le_max_right _ _))
    have hf_anti : AntitoneOn f (Set.Icc (0 : ℝ) (R : ℝ)) := by
      intro x hx y _ hxy
      refine max_le_max_left 0 (sub_le_sub_left ?_ 1)
      exact pow_le_pow_left₀ (mul_nonneg hx.1 hα_pos'.le)
        (mul_le_mul_of_nonneg_right hxy hα_pos'.le) k
    have hf_cont : Continuous f := by fun_prop
    have hf_nonneg : ∀ x, 0 ≤ f x := fun _ ↦ le_max_left _ _
    have htail_le : ∀ m : ℕ, P.real {ω | waitTime X k ω ≤ m} ≤ ((m : ℝ) * α) ^ k := fun m ↦ by
      rw [measureReal_waitTime_le_eq_maxLoad]
      have hcol := prop_collision_upper hind hX m hk
      have hchoose := nat_choose_le_exp_mul_div_pow_wait m hk
      have hprod : (m.choose k : ℝ) * loadNorm p k ^ k ≤ ((m : ℝ) * α) ^ k := calc
        (m.choose k : ℝ) * loadNorm p k ^ k
            ≤ (Real.exp 1 * (m : ℝ) / (k : ℝ)) ^ k * loadNorm p k ^ k :=
              mul_le_mul_of_nonneg_right hchoose (pow_nonneg hnorm_pos.le k)
        _ = (Real.exp 1 * (m : ℝ) / (k : ℝ) * loadNorm p k) ^ k := (mul_pow _ _ _).symm
        _ = ((m : ℝ) * α) ^ k := by congr 1; dsimp only [α]; ring
      exact hcol.trans hprod
    have hpoint : ∀ m : ℕ, f (m : ℝ) ≤ P.real {ω | m < waitTime X k ω} := fun m ↦ by
      have hm_meas : NullMeasurableSet {ω | waitTime X k ω ≤ m} P :=
        (aemeasurable_waitTime (fun j ↦ (hX j).aemeasurable) k).nullMeasurableSet_preimage
          measurableSet_Iic
      have hcompl : {ω | m < waitTime X k ω} = ({ω | waitTime X k ω ≤ m})ᶜ := by
        ext ω; simp [not_le]
      have hadd := measureReal_add_measureReal_compl₀ hm_meas
      rw [probReal_univ, ← hcompl] at hadd
      have hprob_eq : P.real {ω | m < waitTime X k ω} =
          1 - P.real {ω | waitTime X k ω ≤ m} := by linarith
      rw [hprob_eq]
      exact max_le (by rw [← hprob_eq]; exact measureReal_nonneg)
        (sub_le_sub_left (htail_le m) 1)
    have hsum_R : ∑ m ∈ Finset.range ((k - 1) * Fintype.card ι + 1),
          P.real {ω | m < waitTime X k ω} =
        ∑ m ∈ Finset.range R, P.real {ω | m < waitTime X k ω} := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun m _ hm_not ↦ ?_
      rw [Finset.mem_range, not_lt] at hm_not
      exact measureReal_lt_waitTime_eq_zero_of_le P X hm_not
    have hint_le_sum : ∫ x in (0 : ℝ)..(R : ℝ), f x ≤ ∑ m ∈ Finset.range R, f (m : ℝ) := by
      have hanti0 : AntitoneOn f (Set.Icc (0 : ℝ) (0 + (R : ℝ))) := by
        simpa only [zero_add] using hf_anti
      simpa only [zero_add] using hanti0.integral_le_sum
    have hint_M_le_R : ∫ x in (0 : ℝ)..M, f x ≤ ∫ x in (0 : ℝ)..(R : ℝ), f x :=
      intervalIntegral.integral_mono_interval le_rfl hM_pos.le hMR
        (Filter.Eventually.of_forall hf_nonneg)
        (hf_cont.intervalIntegrable (0 : ℝ) (R : ℝ))
    have hM_eq : M = (1 / Real.exp 1) * ((k : ℝ) / loadNorm p k) := by
      dsimp only [M, α]; field_simp [(Real.exp_pos 1).ne', hnorm_pos.ne', hk_pos.ne']
    have hint_M_eq : ∫ x in (0 : ℝ)..M, f x =
        (1 / Real.exp 1) * ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / loadNorm p k) := by
      rw [show ∫ x in (0 : ℝ)..M, f x = ((k : ℝ) / ((k : ℝ) + 1)) * M from
        integral_max_zero_sub_mul_pow_eq hα_pos' hk, hM_eq]
      ring
    rw [integral_natCast_waitTime_eq_sum (fun j ↦ (hX j).aemeasurable) k, hsum_R]
    calc
      (1 / Real.exp 1) * ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / loadNorm p k)
          = ∫ x in (0 : ℝ)..M, f x := hint_M_eq.symm
      _ ≤ ∫ x in (0 : ℝ)..(R : ℝ), f x := hint_M_le_R
      _ ≤ ∑ m ∈ Finset.range R, f (m : ℝ) := hint_le_sum
      _ ≤ ∑ m ∈ Finset.range R, P.real {ω | m < waitTime X k ω} :=
            Finset.sum_le_sum fun m _ ↦ hpoint m
  exact ⟨hlb, hub⟩

/-- Canonical product-space specialization of `cor_expected_wait` under
`canonicalBallsMeasure p`. -/
theorem cor_expected_wait_canonicalBallsMeasure {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] (p : Convexity.StdSimplex ℝ≥0 ι) {k : ℕ} (hk : 1 ≤ k) :
    (1 / Real.exp 1) * ((k : ℝ) / ((k : ℝ) + 1)) * ((k : ℝ) / loadNorm p k) ≤
        ∫ ω : ℕ → ι, (waitTime (fun j x ↦ x j) k ω : ℝ) ∂canonicalBallsMeasure p ∧
      ∫ ω : ℕ → ι, (waitTime (fun j x ↦ x j) k ω : ℝ) ∂canonicalBallsMeasure p ≤
        (k : ℝ) / loadNorm p k :=
  cor_expected_wait (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) hk

end CorollaryExpectedWait

/-! ### Truncated exponential series and Flajolet integral representation -/

section FlajoletIntegral

/-- The `k`-term partial sum `∑ j < k, t ^ j / j!` of the exponential power series. -/
def expTrunc (k : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ)

/-- Unfolding formula for `expTrunc`. -/
theorem expTrunc_def (k : ℕ) (t : ℝ) :
    expTrunc k t = ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) := (rfl)

/-- For `k = 0`, `expTrunc 0 t = 0`. -/
@[simp, grind =]
theorem expTrunc_zero (t : ℝ) : expTrunc 0 t = 0 := by
  simp [expTrunc_def]

/-- For `k = 1`, `expTrunc 1 t = 1`. -/
@[simp, grind =]
theorem expTrunc_one (t : ℝ) : expTrunc 1 t = 1 := by
  simp [expTrunc_def]

/-- Recurrence step `expTrunc (k + 1) t = expTrunc k t + t ^ k / k!`. -/
theorem expTrunc_succ (k : ℕ) (t : ℝ) :
    expTrunc (k + 1) t = expTrunc k t + t ^ k / (k.factorial : ℝ) := by
  rw [expTrunc_def, Finset.sum_range_succ, expTrunc_def]

/-- Evaluation at `t = 0`: `expTrunc k 0 = 1` for `1 ≤ k`, and `0` for `k = 0`. -/
@[simp, grind =]
theorem expTrunc_zero_right (k : ℕ) : expTrunc k 0 = if k = 0 then 0 else 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [expTrunc_def, Finset.sum_range_succ']
    simp

/-- For `t ≥ 0`, `expTrunc k t` is nonnegative. -/
theorem expTrunc_nonneg (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ expTrunc k t :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For `1 ≤ k` and `t ≥ 0`, `1 ≤ expTrunc k t`. -/
theorem one_le_expTrunc {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ expTrunc k t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [expTrunc_def, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity)

/-- For `t ≥ 0`, `expTrunc k t ≤ Real.exp t`. -/
theorem expTrunc_le_exp (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : expTrunc k t ≤ Real.exp t :=
  Real.sum_le_exp_of_nonneg ht k

/-- For `t > 0`, `expTrunc k t < Real.exp t`. -/
theorem expTrunc_lt_exp (k : ℕ) {t : ℝ} (ht : 0 < t) : expTrunc k t < Real.exp t := by
  have h1 : expTrunc k t < expTrunc (k + 1) t := by
    rw [expTrunc_succ]
    exact lt_add_of_pos_right _ (by positivity)
  exact h1.trans_le (expTrunc_le_exp (k + 1) ht.le)

/-- `expTrunc k` is continuous for every `k : ℕ`. -/
@[continuity, fun_prop]
theorem continuous_expTrunc (k : ℕ) : Continuous (expTrunc k) := by
  have hfun : expTrunc k = fun t : ℝ ↦ ∑ j ∈ Finset.range k, t ^ j / (j.factorial : ℝ) :=
    funext (expTrunc_def k)
  rw [hfun]
  fun_prop

/-- Derivative of `expTrunc k`: for `1 ≤ k`, `(expTrunc k)' = expTrunc (k - 1)`. -/
theorem hasDerivAt_expTrunc {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (expTrunc k) (expTrunc (k - 1) t) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [Nat.succ_sub_one]
  have hfun : expTrunc (m + 1) = fun x ↦ ∑ j ∈ Finset.range (m + 1), x ^ j / (j.factorial : ℝ) :=
    funext (expTrunc_def (m + 1))
  rw [hfun]
  have hterm : ∀ j ∈ Finset.range (m + 1),
      HasDerivAt (fun x : ℝ ↦ x ^ j / (j.factorial : ℝ))
        (if j = 0 then 0 else t ^ (j - 1) / ((j - 1).factorial : ℝ)) t := fun j _ ↦ by
    cases j with
    | zero => simpa using hasDerivAt_const t (1 : ℝ)
    | succ j =>
      have hd := (hasDerivAt_pow (j + 1) t).div_const (((j + 1).factorial : ℕ) : ℝ)
      refine hd.congr_deriv ?_
      simp only [Nat.add_succ_sub_one, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hj1 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hj1]
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  rw [Finset.sum_range_succ', expTrunc_def]
  simp

private lemma log_expTrunc_sub_add_bounds {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.log (expTrunc k t) - t + t ^ k / (k.factorial : ℝ) ∧
      Real.log (expTrunc k t) - t + t ^ k / (k.factorial : ℝ) ≤
        t ^ (k + 1) / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  rw [Nat.succ_sub_one]
  let g : ℝ → ℝ := fun x ↦ Real.log (expTrunc (m + 1) x) - x + x ^ (m + 1) / ((m + 1).factorial : ℝ)
  have hg0 : g 0 = 0 := by simp [g]
  have hdiff : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (x ^ m / (m.factorial : ℝ) * (1 - 1 / expTrunc (m + 1) x)) x := by
    intro x hx
    have hx0 : 0 ≤ x := hx
    have hexp_ge1 : 1 ≤ expTrunc (m + 1) x := one_le_expTrunc hk hx0
    have hexp_pos : 0 < expTrunc (m + 1) x := zero_lt_one.trans_le hexp_ge1
    have hd1 : HasDerivAt (fun y ↦ Real.log (expTrunc (m + 1) y))
        (expTrunc m x / expTrunc (m + 1) x) x := by
      simpa only [Nat.succ_sub_one] using (hasDerivAt_expTrunc hk x).log hexp_pos.ne'
    have hd2 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
    have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ (m + 1) / ((m + 1).factorial : ℝ))
        (x ^ m / (m.factorial : ℝ)) x := by
      have hd := (hasDerivAt_pow (m + 1) x).div_const (((m + 1).factorial : ℕ) : ℝ)
      refine hd.congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm1]
    have hsplit : expTrunc (m + 1) x = expTrunc m x + x ^ m / (m.factorial : ℝ) :=
      expTrunc_succ m x
    refine ((hd1.sub hd2).add hd3).congr_deriv ?_
    have hsub1 : expTrunc m x / expTrunc (m + 1) x - 1 =
        -(x ^ m / (m.factorial : ℝ)) / expTrunc (m + 1) x := by
      rw [div_sub_one hexp_pos.ne', hsplit]
      ring
    rw [hsub1]
    ring
  have hg_cont : ContinuousOn g (Set.Ici 0) := fun x hx ↦
    (hdiff x hx).continuousAt.continuousWithinAt
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hg_cont
      (fun x hx ↦ (hdiff x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
    have hx0 : 0 ≤ x := (interior_subset hx : 0 ≤ x)
    have hexp_ge1 : 1 ≤ expTrunc (m + 1) x := one_le_expTrunc hk hx0
    have hfactor : 0 ≤ 1 - 1 / expTrunc (m + 1) x :=
      sub_nonneg.mpr (div_le_one_of_le₀ hexp_ge1 (by linarith))
    exact mul_nonneg (by positivity) hfactor
  have hlb : 0 ≤ g t := hg0 ▸ hg_mono Set.self_mem_Ici ht ht
  let h : ℝ → ℝ := fun x ↦ g x - x ^ (m + 2) / (((m + 1 : ℕ) : ℝ) + 1) / (m.factorial : ℝ)
  have hh0 : h 0 = 0 := by simp [h, hg0]
  have hh_diff : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt h
        (x ^ m / (m.factorial : ℝ) * (1 - 1 / expTrunc (m + 1) x) -
          x ^ (m + 1) / (m.factorial : ℝ)) x := by
    intro x hx
    have hd_sub : HasDerivAt
        (fun y : ℝ ↦ y ^ (m + 2) / (((m + 1 : ℕ) : ℝ) + 1) / (m.factorial : ℝ))
        (x ^ (m + 1) / (m.factorial : ℝ)) x := by
      have hd := ((hasDerivAt_pow (m + 2) x).div_const (((m + 1 : ℕ) : ℝ) + 1)).div_const
        (m.factorial : ℝ)
      refine hd.congr_deriv ?_
      have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have heq : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      have hexp : m + 2 - 1 = m + 1 := by omega
      rw [heq, hexp]
      field_simp [hm2]
      push_cast
      ring
    exact (hdiff x hx).sub hd_sub
  have hh_cont : ContinuousOn h (Set.Ici 0) := fun x hx ↦
    (hh_diff x hx).continuousAt.continuousWithinAt
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    have hneg : MonotoneOn (-h) (Set.Ici 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hh_cont.neg
        (fun x hx ↦ (hh_diff x (interior_subset hx)).neg.hasDerivWithinAt) fun x hx ↦ ?_
      · have hx0 : 0 ≤ x := (interior_subset hx : 0 ≤ x)
        have h1e : 1 - 1 / expTrunc (m + 1) x ≤ x := by
          have hexp_le : expTrunc (m + 1) x ≤ Real.exp x := expTrunc_le_exp (m + 1) hx0
          have h1 : 1 - 1 / expTrunc (m + 1) x ≤ 1 - Real.exp (-x) := by
            have hdiv : Real.exp (-x) ≤ 1 / expTrunc (m + 1) x := by
              rw [Real.exp_neg, one_div]
              exact inv_anti₀ (by linarith [one_le_expTrunc hk hx0]) hexp_le
            linarith
          have h2 : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
          exact h1.trans h2
        have hmul : x ^ m / (m.factorial : ℝ) * (1 - 1 / expTrunc (m + 1) x) ≤
            x ^ (m + 1) / (m.factorial : ℝ) := by
          calc
            x ^ m / (m.factorial : ℝ) * (1 - 1 / expTrunc (m + 1) x)
                ≤ x ^ m / (m.factorial : ℝ) * x :=
                  mul_le_mul_of_nonneg_left h1e (by positivity)
            _ = x ^ (m + 1) / (m.factorial : ℝ) := by rw [pow_succ, div_mul_eq_mul_div]
        linarith
    exact fun x hx y hy hxy ↦ neg_le_neg_iff.mp (hneg hx hy hxy)
  have hub_raw : h t ≤ 0 := hh0 ▸ hh_anti Set.self_mem_Ici ht ht
  have hub : g t ≤ t ^ (m + 2) / ((((m + 1 : ℕ) : ℝ) + 1) * (m.factorial : ℝ)) := by
    have hsub : h t = g t - t ^ (m + 2) / ((((m + 1 : ℕ) : ℝ) + 1) * (m.factorial : ℝ)) := by
      dsimp only [h]
      rw [div_div]
    linarith
  exact ⟨hlb, hub⟩

/-- Pointwise exponential truncation inequality: for `1 ≤ k` and `t ≥ 0`,
`exp (-t ^ k / k!) ≤ expTrunc k t * exp (-t)`. -/
theorem exp_neg_div_factorial_le_expTrunc_mul_exp {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t ^ k / (k.factorial : ℝ)) ≤ expTrunc k t * Real.exp (-t) := by
  have hexp_pos : 0 < expTrunc k t := zero_lt_one.trans_le (one_le_expTrunc hk ht)
  have hlog : 0 ≤ Real.log (expTrunc k t) - t + t ^ k / (k.factorial : ℝ) :=
    (log_expTrunc_sub_add_bounds hk ht).1
  have hineq : -t ^ k / (k.factorial : ℝ) ≤ Real.log (expTrunc k t) - t := by
    rw [neg_div]
    linarith
  calc
    Real.exp (-t ^ k / (k.factorial : ℝ))
        ≤ Real.exp (Real.log (expTrunc k t) - t) := Real.exp_le_exp.mpr hineq
    _ = expTrunc k t * Real.exp (-t) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hexp_pos]

private lemma flajolet_integrand_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℕ) (t : ℝ) :
    (∏ i : ι, expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t))) =
      ∑ c ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range k),
        (∏ i : ι, (p.weights i : ℝ) ^ c i / ((c i).factorial : ℝ)) *
          (t ^ (∑ i : ι, c i) * Real.exp (-t)) := by
  have hsum_w : ∑ i : ι, (p.weights i : ℝ) = 1 := by exact_mod_cast p.total_of_fintype
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum_exp : (∑ i : ι, -((p.weights i : ℝ) * t)) = -t := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_w, one_mul]
  rw [hsum_exp]
  simp_rw [expTrunc_def]
  rw [Finset.prod_univ_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hprod_split :
      (∏ i : ι, ((p.weights i : ℝ) * t) ^ c i / ((c i).factorial : ℝ)) =
        (∏ i : ι, (p.weights i : ℝ) ^ c i / ((c i).factorial : ℝ)) *
          t ^ (∑ i : ι, c i) := by
    simp_rw [mul_pow, mul_div_right_comm, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_split, mul_assoc]

/-- Integrability on `(0, ∞)` of the Flajolet integrand for any `p : Convexity.StdSimplex ℝ≥0 ι`
and `k : ℕ`. -/
theorem flajolet_integrableOn {ι : Type*} [Fintype ι] (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦
        ∏ i : ι, expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t)))
      (Set.Ioi (0 : ℝ)) := by
  classical
  have hfun :
      (fun t : ℝ ↦
        ∏ i : ι, expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t))) =
      fun t : ℝ ↦ ∑ c ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range k),
        (∏ i : ι, (p.weights i : ℝ) ^ c i / ((c i).factorial : ℝ)) *
          (t ^ (∑ i : ι, c i) * Real.exp (-t)) :=
    funext (flajolet_integrand_eq_sum p k)
  rw [hfun]
  refine integrable_finsetSum _ fun c _ ↦ ?_
  exact ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (∑ i : ι, c i) one_pos).congr_fun
    (fun t _ ↦ by simp) measurableSet_Ioi).const_mul _

/-- Integral representation of the expected waiting time for i.i.d. categorical throws with
distribution `p`: `E[waitTime X k] = ∫ t in (0, ∞), ∏ i, expTrunc k (p_i * t) * exp (-p_i * t)`. -/
theorem integral_natCast_waitTime_eq_flajolet {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P) (k : ℕ) :
    ∫ ω, (waitTime X k ω : ℝ) ∂P =
      ∫ t in Set.Ioi (0 : ℝ),
        ∏ i : ι, expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t)) := by
  classical
  have := hind.isProbabilityMeasure
  have hrhs_expand :
      (∫ t in Set.Ioi (0 : ℝ),
        ∏ i : ι, expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t))) =
      ∑ c ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range k),
        ((∑ i : ι, c i).factorial : ℝ) *
          (∏ i : ι, (p.weights i : ℝ) ^ c i / ((c i).factorial : ℝ)) := by
    have hfun :
        (fun t : ℝ ↦
          ∏ i : ι, expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t))) =
        fun t : ℝ ↦ ∑ c ∈ Fintype.piFinset (fun _ : ι ↦ Finset.range k),
          (∏ i : ι, (p.weights i : ℝ) ^ c i / ((c i).factorial : ℝ)) *
            (t ^ (∑ i : ι, c i) * Real.exp (-t)) :=
      funext (flajolet_integrand_eq_sum p k)
    rw [hfun, integral_finsetSum]
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [integral_const_mul]
      have hint_val := TauCeti.integral_pow_mul_exp_neg_mul_Ioi (∑ i : ι, c i) one_pos
      simp only [one_mul, one_pow, div_one] at hint_val
      rw [hint_val, mul_comm]
    · intro c _
      exact ((TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (∑ i : ι, c i) one_pos).congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi).const_mul _
  rw [integral_natCast_waitTime_eq_sum (fun j ↦ (hX j).aemeasurable) k, hrhs_expand]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hpi0 : Fintype.piFinset (fun _ : ι ↦ Finset.range 0) = ∅ := by
      have hne : Nonempty ι := by
        by_contra hempty
        have : IsEmpty ι := not_nonempty_iff.mp hempty
        have htot := p.total_of_fintype
        simp at htot
      obtain ⟨i₀⟩ := hne
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      simpa using Fintype.mem_piFinset.mp hc i₀
    rw [hpi0, Finset.sum_empty]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have huniv : {ω | m < waitTime X 0 ω} = ∅ := by ext ω; simp
    rw [huniv, measureReal_empty]
  have hprob_eq : ∀ m : ℕ, P.real {ω | m < waitTime X k ω} =
      ∑ v ∈ (Finset.piAntidiag Finset.univ m).filter (fun v ↦ ∀ i : ι, v i < k),
        ((m.factorial : ℝ) * (∏ i : ι, (p.weights i : ℝ) ^ v i / ((v i).factorial : ℝ))) := by
    intro m
    have hset : {ω | m < waitTime X k ω} = {ω | maxLoad X m ω < k} := by
      ext ω; exact lt_waitTime_iff X k m ω
    have hlaw := hasLaw_binLoad_multinomialMeasure hind hX m
    have hset_bin : {ω | maxLoad X m ω < k} =
        {ω | ∀ i : ι, binLoad X m i ω < k} := by
      ext ω
      simp only [Set.mem_ofPred_eq, maxLoad_def, maxLoadIn_def, Finset.sup_lt_iff hk,
        Finset.mem_univ, true_implies]
    have hmeas_set : MeasurableSet {v : ι → ℕ | ∀ i : ι, v i < k} := .of_discrete
    rw [hset, hset_bin, hlaw.measureReal_eq (p := fun v : ι → ℕ ↦ ∀ i : ι, v i < k) hmeas_set]
    let _ := isProbabilityMeasure_multinomialMeasure m p
    have hind_int : (multinomialMeasure m p).real {v : ι → ℕ | ∀ i : ι, v i < k} =
        ∑ v ∈ Finset.piAntidiag Finset.univ m,
          multinomialWeightReal p.weights v • Set.indicator {v | ∀ i : ι, v i < k} 1 v := by
      rw [← integral_indicator_one hmeas_set, integral_multinomialMeasure]
    have hsum_filter :
        (∑ v ∈ Finset.piAntidiag Finset.univ m,
          multinomialWeightReal p.weights v • Set.indicator {v | ∀ i : ι, v i < k} 1 v) =
        ∑ v ∈ (Finset.piAntidiag Finset.univ m).filter (fun v ↦ ∀ i : ι, v i < k),
          multinomialWeightReal p.weights v := by
      simp_rw [smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one,
        mul_zero]
      rw [← Finset.sum_filter]
    rw [hind_int, hsum_filter]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hv_mem := Finset.mem_filter.mp hv
    have hv_sum : ∑ i : ι, v i = m := (Finset.mem_piAntidiag.mp hv_mem.1).1
    have hsing := multinomialMeasure_real_singleton m p v
    simp only [hv_sum, ↓reduceIte] at hsing
    have hmul_eq : multinomialWeightReal p.weights v =
        (multinomialMeasure m p).real {v} := by
      rw [measureReal_def, multinomialMeasure_singleton]
      simp only [hv_sum, ↓reduceIte, multinomialWeight_toReal]
    rw [hmul_eq, hsing, div_eq_mul_inv, Finset.prod_div_distrib]
    ring
  simp_rw [hprob_eq]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun ⟨m, v⟩ _ ↦ v) ?_ ?_ ?_ ?_
  · rintro ⟨m, v⟩ hv
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_piAntidiag] at hv
    exact Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hv.2.2 i)
  · rintro ⟨m₁, v₁⟩ hv₁ ⟨m₂, v₂⟩ hv₂ heq
    dsimp only at heq
    subst heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_piAntidiag] at hv₁ hv₂
    have hm_eq : m₁ = m₂ := hv₁.2.1.1.symm.trans hv₂.2.1.1
    subst hm_eq
    rfl
  · intro c hc
    have hc_lt : ∀ i : ι, c i < k := fun i ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hc i)
    have hsum_le : ∑ i : ι, c i ≤ Fintype.card ι * (k - 1) := by
      have hle : ∀ i : ι, c i ≤ k - 1 := fun i ↦ Nat.le_pred_of_lt (hc_lt i)
      exact (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq (by simp [Finset.card_univ])
    have hsum_lt : ∑ i : ι, c i < (k - 1) * Fintype.card ι + 1 := by
      rw [mul_comm] at hsum_le
      omega
    refine ⟨⟨∑ i : ι, c i, c⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_piAntidiag,
      Finset.mem_univ, implies_true, and_true]
    exact ⟨hsum_lt, by simp, hc_lt⟩
  · rintro ⟨m, v⟩ hv
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_piAntidiag] at hv
    rw [hv.2.1.1]

/-- Canonical product-space specialization of `integral_natCast_waitTime_eq_flajolet`. -/
theorem integral_natCast_waitTime_canonicalBallsMeasure_eq_flajolet {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (p : Convexity.StdSimplex ℝ≥0 ι) (k : ℕ) :
    ∫ ω : ℕ → ι, (waitTime (fun j x ↦ x j) k ω : ℝ) ∂canonicalBallsMeasure p =
      ∫ t in Set.Ioi (0 : ℝ),
        ∏ i : ι, expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t)) :=
  integral_natCast_waitTime_eq_flajolet (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) k

end FlajoletIntegral

/-! ### Constant `c_k`, sharp bounds on `‖p‖_k * E[waitTime X k]`, and uniform optimality -/

section TightnessAndProposition

/-- The asymptotic normalized waiting-time constant
`c_k := ∫ t in (0, ∞), exp (-t ^ k / k!)`. -/
def waitTimeConst (k : ℕ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ k / (k.factorial : ℝ))

/-- Unfolding formula for `waitTimeConst`. -/
theorem waitTimeConst_def (k : ℕ) :
    waitTimeConst k = ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ k / (k.factorial : ℝ)) := (rfl)

/-- Integrability of `exp (-t ^ k / k!)` on `(0, ∞)` for `1 ≤ k`. -/
theorem integrableOn_exp_neg_div_factorial {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ k / (k.factorial : ℝ))) (Set.Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (k : ℝ)) (s := 0)
    (b := (k.factorial : ℝ)⁻¹) (by norm_num) (Nat.cast_pos.mpr hk)
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))
  refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  rw [Set.mem_Ioi] at ht
  simp [Real.rpow_zero, Real.rpow_natCast, div_eq_mul_inv, mul_comm]

/-- Gamma evaluation of `waitTimeConst k`: for `1 ≤ k`,
`waitTimeConst k = (k!) ^ (1 / k) * Real.Gamma (1 + 1 / k)`. -/
theorem waitTimeConst_eq_factorial_mul_gamma {k : ℕ} (hk : 1 ≤ k) :
    waitTimeConst k = (k.factorial : ℝ) ^ (1 / (k : ℝ)) * Real.Gamma (1 + 1 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h := integral_exp_neg_mul_rpow (p := (k : ℝ)) (b := (k.factorial : ℝ)⁻¹) hk_pos
    (inv_pos.mpr hfact_pos)
  have hlhs : waitTimeConst k =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(k.factorial : ℝ)⁻¹ * t ^ (k : ℝ)) := by
    rw [waitTimeConst_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [Real.rpow_natCast, div_eq_mul_inv, mul_comm]
  rw [hlhs, h]
  congr 1
  · rw [Real.inv_rpow hfact_pos.le, ← Real.rpow_neg hfact_pos.le, neg_div, neg_neg]
  · rw [add_comm]

/-- `waitTimeConst k` is strictly positive for every `1 ≤ k`. -/
theorem waitTimeConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < waitTimeConst k := by
  rw [waitTimeConst_eq_factorial_mul_gamma hk]
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) _)
    (Real.Gamma_pos_of_pos (by positivity))

/-- Lower bound for the normalized expected waiting time: for every `1 ≤ k` and i.i.d. categorical
throws with distribution `p`, `waitTimeConst k ≤ ‖p‖_k * E[waitTime X k]`. -/
theorem loadNorm_mul_integral_waitTime_ge {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {k : ℕ} (hk : 1 ≤ k) :
    waitTimeConst k ≤ loadNorm p k * ∫ ω, (waitTime X k ω : ℝ) ∂P := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hq_pos : 0 < loadNorm p k := loadNorm_pos p hk_pos
  rw [integral_natCast_waitTime_eq_flajolet hind hX k]
  have hscale : waitTimeConst k =
      loadNorm p k *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(loadNorm p k * t) ^ k / (k.factorial : ℝ)) := by
    have hcomp := integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ Real.exp (-t ^ k / (k.factorial : ℝ))) 0 hq_pos
    rw [mul_zero, smul_eq_mul] at hcomp
    rw [waitTimeConst_def, hcomp, mul_inv_cancel_left₀ hq_pos.ne']
  have hint_lhs :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(loadNorm p k * t) ^ k / (k.factorial : ℝ)))
        (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (k : ℝ)) (s := 0)
      (b := loadNorm p k ^ k / (k.factorial : ℝ)) (by norm_num) hk_pos (by positivity)
    refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at ht
    simp only [Real.rpow_zero, one_mul, Real.rpow_natCast]
    congr 1
    rw [mul_pow]
    ring
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp (-(loadNorm p k * t) ^ k / (k.factorial : ℝ)) ≤
        ∏ i : ι, expTrunc k ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t)) := by
    intro t ht
    rw [Set.mem_Ioi] at ht
    have hexp_eq : Real.exp (-(loadNorm p k * t) ^ k / (k.factorial : ℝ)) =
        ∏ i : ι, Real.exp (-((p.weights i : ℝ) * t) ^ k / (k.factorial : ℝ)) := by
      rw [← Real.exp_sum]
      congr 1
      rw [mul_pow, loadNorm_pow p hk, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, neg_div]
    rw [hexp_eq]
    refine Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ ?_
    exact exp_neg_div_factorial_le_expTrunc_mul_exp hk (mul_nonneg (p.weights i).coe_nonneg ht.le)
  have hint_le := setIntegral_mono_on hint_lhs (flajolet_integrableOn p k) measurableSet_Ioi hpt
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hint_le hq_pos.le

/-- Upper bound for the normalized expected waiting time: for every `1 ≤ k` and i.i.d. categorical
throws with distribution `p`, `‖p‖_k * E[waitTime X k] ≤ k`. -/
theorem loadNorm_mul_integral_waitTime_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {P : Measure Ω} {p : Convexity.StdSimplex ℝ≥0 ι} {X : ℕ → Ω → ι}
    (hind : iIndepFun X P) (hX : ∀ j, HasLaw (X j) (categoricalMeasure p) P)
    {k : ℕ} (hk : 1 ≤ k) :
    loadNorm p k * ∫ ω, (waitTime X k ω : ℝ) ∂P ≤ (k : ℝ) := by
  have hq_pos : 0 < loadNorm p k := loadNorm_pos p (Nat.cast_pos.mpr hk)
  rw [mul_comm]
  exact (le_div_iff₀ hq_pos).mp (cor_expected_wait hind hX hk).2

private lemma flajolet_uniformSimplex_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    loadNorm (uniformSimplex (n + 1)) k *
        ∫ ω : ℕ → Fin (n + 1), (waitTime (fun j x ↦ x j) k ω : ℝ)
          ∂canonicalBallsMeasure (uniformSimplex (n + 1)) =
      ∫ s in Set.Ioi (0 : ℝ),
        (expTrunc k (s / ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))) *
          Real.exp (-(s / ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))))) ^ (n + 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set M : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hn_pos _
  set q : ℝ := loadNorm (uniformSimplex (n + 1)) k
  have hq_eq : q = M / ((n + 1 : ℕ) : ℝ) := by
    simpa [q, M] using loadNorm_uniformSimplex (n + 1) hk_pos
  have hq_pos : 0 < q := by rw [hq_eq]; exact div_pos hM_pos hn_pos
  rw [integral_natCast_waitTime_canonicalBallsMeasure_eq_flajolet]
  have hprod : ∀ t : ℝ,
      (∏ i : Fin (n + 1),
        expTrunc k (((uniformSimplex (n + 1)).weights i : ℝ) * t) *
          Real.exp (-(((uniformSimplex (n + 1)).weights i : ℝ) * t))) =
      (expTrunc k (((n + 1 : ℕ) : ℝ)⁻¹ * t) *
        Real.exp (-(((n + 1 : ℕ) : ℝ)⁻¹ * t))) ^ (n + 1) := by
    intro t
    simp [Finset.prod_const]
  simp_rw [hprod]
  have hcomp := integral_comp_mul_left_Ioi
    (fun t : ℝ ↦ (expTrunc k (((n + 1 : ℕ) : ℝ)⁻¹ * t) *
      Real.exp (-(((n + 1 : ℕ) : ℝ)⁻¹ * t))) ^ (n + 1)) 0 (inv_pos.mpr hq_pos)
  rw [mul_zero, inv_inv, smul_eq_mul] at hcomp
  rw [← hcomp]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  have harg : ((n + 1 : ℕ) : ℝ)⁻¹ * (q⁻¹ * s) = s / M := by
    rw [hq_eq]
    field_simp [hn_pos.ne', hM_pos.ne']
  rw [harg]

private lemma log_expTrunc_sub_ge_one_le {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 1 ≤ u) :
    Real.log (expTrunc k u) - u ≤
      -(1 - Real.log (expTrunc k 1)) -
        (1 / (((k - 1).factorial : ℝ) * expTrunc k 1)) * (u - 1) := by
  set c : ℝ := 1 - Real.log (expTrunc k 1)
  set δ : ℝ := 1 / (((k - 1).factorial : ℝ) * expTrunc k 1)
  let h : ℝ → ℝ := fun x ↦ Real.log (expTrunc k x) - x + δ * x
  have hdiff : ∀ x ∈ Set.Ici (1 : ℝ),
      HasDerivAt h (-(x ^ (k - 1) / ((k - 1).factorial : ℝ)) / expTrunc k x + δ) x := by
    intro x hx
    have hx1 : 1 ≤ x := hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx1
    have hexp_ge1 : 1 ≤ expTrunc k x := one_le_expTrunc hk hx0
    have hexp_pos : 0 < expTrunc k x := zero_lt_one.trans_le hexp_ge1
    have hd1 : HasDerivAt (fun y ↦ Real.log (expTrunc k y))
        (expTrunc (k - 1) x / expTrunc k x) x :=
      (hasDerivAt_expTrunc hk x).log hexp_pos.ne'
    have hd2 : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
    have hd3 : HasDerivAt (fun y : ℝ ↦ δ * y) δ x := by
      simpa using (hasDerivAt_id x).const_mul δ
    have hsplit : expTrunc k x = expTrunc (k - 1) x + x ^ (k - 1) / ((k - 1).factorial : ℝ) := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      conv_lhs => rw [hk1, expTrunc_succ]
    refine ((hd1.sub hd2).add hd3).congr_deriv ?_
    have hsub1 : expTrunc (k - 1) x / expTrunc k x - 1 =
        -(x ^ (k - 1) / ((k - 1).factorial : ℝ)) / expTrunc k x := by
      rw [div_sub_one hexp_pos.ne', hsplit]
      ring
    rw [hsub1]
  have hh_anti : AntitoneOn h (Set.Ici (1 : ℝ)) := by
    have hneg : MonotoneOn (-h) (Set.Ici (1 : ℝ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ))
        (fun x hx ↦ (hdiff x hx).neg.continuousAt.continuousWithinAt)
        (fun x hx ↦ (hdiff x (interior_subset hx)).neg.hasDerivWithinAt) fun x hx ↦ ?_
      have hx1 : 1 ≤ x := interior_subset hx
      have hx0 : 0 ≤ x := zero_le_one.trans hx1
      have hexp_pos : 0 < expTrunc k x := zero_lt_one.trans_le (one_le_expTrunc hk hx0)
      have hexp1_pos : 0 < expTrunc k 1 := zero_lt_one.trans_le (one_le_expTrunc hk zero_le_one)
      have htrunc_le : expTrunc k x ≤ x ^ (k - 1) * expTrunc k 1 := by
        rw [expTrunc_def, expTrunc_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        have hpow : x ^ j ≤ x ^ (k - 1) := pow_le_pow_right₀ hx1 (Nat.le_pred_of_lt hj)
        have hdiv : x ^ j / (j.factorial : ℝ) ≤ x ^ (k - 1) / (j.factorial : ℝ) :=
          div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
        simpa [one_pow, div_eq_mul_inv, mul_comm (x ^ (k - 1))] using hdiv
      have hfact_pos : (0 : ℝ) < (k - 1).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hxp_pos : 0 < x ^ (k - 1) := pow_pos (zero_lt_one.trans_le hx1) _
      have hle_ratio : δ ≤ x ^ (k - 1) / ((k - 1).factorial : ℝ) / expTrunc k x := by
        calc
          δ = x ^ (k - 1) / ((k - 1).factorial : ℝ) / (x ^ (k - 1) * expTrunc k 1) := by
                dsimp only [δ]
                field_simp [hxp_pos.ne', hfact_pos.ne', hexp1_pos.ne']
          _ ≤ x ^ (k - 1) / ((k - 1).factorial : ℝ) / expTrunc k x :=
                div_le_div_of_nonneg_left (by positivity) hexp_pos htrunc_le
      rw [neg_div] at *
      linarith
    exact fun x hx y hy hxy ↦ neg_le_neg_iff.mp (hneg hx hy hxy)
  have hle := hh_anti Set.self_mem_Ici hu hu
  have h1 : h 1 = -c + δ := by simp [h, c]
  rw [h1] at hle
  dsimp only [h] at hle
  linarith

private lemma uniform_integrand_bound_on {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {s : ℝ} (hs : 0 < s) :
    let a : ℝ := min (1 - Real.log (expTrunc k 1))
      (1 / (((k - 1).factorial : ℝ) * expTrunc k 1))
    let M : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))
    ‖(expTrunc k (s / M) * Real.exp (-(s / M))) ^ (n + 1)‖ ≤
      Real.exp (-s ^ k / ((k + 1).factorial : ℝ)) + Real.exp (-(a * s)) := by
  dsimp only
  have hk1 : 1 ≤ k := by omega
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk
  set c : ℝ := 1 - Real.log (expTrunc k 1)
  set δ : ℝ := 1 / (((k - 1).factorial : ℝ) * expTrunc k 1)
  set a : ℝ := min c δ
  have hc_pos : 0 < c := by
    have hexp1_pos : 0 < expTrunc k 1 := zero_lt_one.trans_le (one_le_expTrunc hk1 zero_le_one)
    have hlog_lt : Real.log (expTrunc k 1) < 1 :=
      (Real.log_lt_iff_lt_exp hexp1_pos).mpr (expTrunc_lt_exp k zero_lt_one)
    linarith
  have hδ_pos : 0 < δ := by
    have : 0 < expTrunc k 1 := zero_lt_one.trans_le (one_le_expTrunc hk1 zero_le_one)
    positivity
  have ha_pos : 0 < a := lt_min hc_pos hδ_pos
  set M : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hn1_pos _
  have hu_nn : 0 ≤ s / M := div_nonneg hs.le hM_pos.le
  have htrunc_pos : 0 < expTrunc k (s / M) := zero_lt_one.trans_le (one_le_expTrunc hk1 hu_nn)
  have hF_nn : 0 ≤ (expTrunc k (s / M) * Real.exp (-(s / M))) ^ (n + 1) :=
    pow_nonneg (mul_nonneg htrunc_pos.le (Real.exp_pos _).le) _
  rw [Real.norm_of_nonneg hF_nn]
  have hF_exp : (expTrunc k (s / M) * Real.exp (-(s / M))) ^ (n + 1) =
      Real.exp (((n + 1 : ℕ) : ℝ) * (Real.log (expTrunc k (s / M)) - s / M)) := by
    conv_lhs => rw [← Real.exp_log htrunc_pos, ← Real.exp_add]
    rw [← Real.exp_nat_mul]
    congr 1
  have hMk : M ^ k = ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, show M = ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ)) from rfl,
      ← Real.rpow_mul hn1_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  rw [hF_exp]
  by_cases hu1 : s / M ≤ 1
  · have hub := (log_expTrunc_sub_add_bounds hk1 hu_nn).2
    set u : ℝ := s / M
    have hpow_le : u ^ (k + 1) ≤ u ^ k := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hu_nn k) hu1
    have hlog_le : Real.log (expTrunc k u) - u ≤ -(u ^ k / ((k + 1).factorial : ℝ)) := by
      have h1 : Real.log (expTrunc k u) - u ≤
          -(u ^ k / (k.factorial : ℝ)) +
            u ^ k / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ)) := by
        have hdiv : u ^ (k + 1) / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ)) ≤
            u ^ k / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ)) :=
          div_le_div_of_nonneg_right hpow_le (by positivity)
        linarith
      have hfac_succ : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hfac_k : (k.factorial : ℝ) = (k : ℝ) * ((k - 1).factorial : ℝ) := by
        rw [← Nat.mul_factorial_pred hk_ne, Nat.cast_mul]
      have hcoef : -(1 / (k.factorial : ℝ)) + 1 / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ)) =
          -(1 / ((k + 1).factorial : ℝ)) := by
        rw [hfac_succ, hfac_k]
        have hkf_ne : ((k - 1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [hkf_ne, hk_pos.ne']
        ring
      calc
        Real.log (expTrunc k u) - u
            ≤ u ^ k * (-(1 / (k.factorial : ℝ)) +
                1 / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ))) := by
              linarith [show -(u ^ k / (k.factorial : ℝ)) +
                  u ^ k / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ)) =
                u ^ k * (-(1 / (k.factorial : ℝ)) +
                  1 / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ))) by ring]
        _ = -(u ^ k / ((k + 1).factorial : ℝ)) := by rw [hcoef]; ring
    have hmul_le : ((n + 1 : ℕ) : ℝ) * (Real.log (expTrunc k u) - u) ≤
        -s ^ k / ((k + 1).factorial : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le hn1_pos.le
      have hsu : ((n + 1 : ℕ) : ℝ) * (u ^ k / ((k + 1).factorial : ℝ)) =
          s ^ k / ((k + 1).factorial : ℝ) := by
        dsimp only [u]
        rw [div_pow, hMk]
        field_simp [hn1_pos.ne']
      rw [mul_neg, hsu, ← neg_div] at hmul
      exact hmul
    exact (Real.exp_le_exp.mpr hmul_le).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · push Not at hu1
    have hge := log_expTrunc_sub_ge_one_le hk1 hu1.le
    have ha_le_c : a ≤ c := min_le_left _ _
    have ha_le_δ : a ≤ δ := min_le_right _ _
    have hlin : -c - δ * (s / M - 1) ≤ -(a * (s / M)) := by nlinarith
    have hM_le_n1 : M ≤ ((n + 1 : ℕ) : ℝ) := by
      have h1n : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      have h1k_le1 : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith [hk2R]) hk_pos.le
      simpa only [M, Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1n h1k_le1
    have hs_le : s ≤ ((n + 1 : ℕ) : ℝ) * (s / M) := by
      calc
        s = 1 * s := (one_mul s).symm
        _ ≤ (((n + 1 : ℕ) : ℝ) / M) * s :=
              mul_le_mul_of_nonneg_right ((one_le_div hM_pos).mpr hM_le_n1) hs.le
        _ = ((n + 1 : ℕ) : ℝ) * (s / M) := by ring
    have hmul_le : ((n + 1 : ℕ) : ℝ) * (Real.log (expTrunc k (s / M)) - s / M) ≤ -(a * s) := by
      have h1 : Real.log (expTrunc k (s / M)) - s / M ≤ -(a * (s / M)) := by
        dsimp only [c, δ] at hge hlin ⊢
        exact hge.trans hlin
      have h2 := mul_le_mul_of_nonneg_left h1 hn1_pos.le
      have h3 : a * s ≤ a * (((n + 1 : ℕ) : ℝ) * (s / M)) :=
        mul_le_mul_of_nonneg_left hs_le ha_pos.le
      linarith
    exact (Real.exp_le_exp.mpr hmul_le).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

private lemma tendsto_uniform_integrand_pointwise {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 < s) :
    Tendsto
      (fun n : ℕ ↦
        (expTrunc k (s / ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))) *
          Real.exp (-(s / ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))))) ^ (n + 1))
      atTop (𝓝 (Real.exp (-s ^ k / (k.factorial : ℝ)))) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  let M : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))
  have hM_tendsto : Tendsto M atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.mpr hk_pos)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let C_s : ℝ := s ^ (k + 1) / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ))
  have hlim_err : Tendsto (fun n : ℕ ↦ C_s / M n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hM_tendsto
  have hMk : ∀ n : ℕ, M n ^ k = ((n + 1 : ℕ) : ℝ) := fun n ↦ by
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [← Real.rpow_natCast, show M n = ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ)) from rfl,
      ← Real.rpow_mul hn1_pos.le, one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hlog_tendsto :
      Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (Real.log (expTrunc k (s / M n)) - s / M n))
        atTop (𝓝 (-s ^ k / (k.factorial : ℝ))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hlim_err :
        Tendsto (fun n ↦ -s ^ k / (k.factorial : ℝ) + C_s / M n) atTop
          (𝓝 (-s ^ k / (k.factorial : ℝ))))
      (fun n ↦ ?_) (fun n ↦ ?_)
    · have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hM_pos : 0 < M n := Real.rpow_pos_of_pos hn1_pos _
      have hlb := (log_expTrunc_sub_add_bounds hk1 (div_nonneg hs.le hM_pos.le)).1
      have hmul := mul_le_mul_of_nonneg_left hlb hn1_pos.le
      have hterm : ((n + 1 : ℕ) : ℝ) * ((s / M n) ^ k / (k.factorial : ℝ)) =
          s ^ k / (k.factorial : ℝ) := by
        rw [div_pow, hMk n]
        field_simp [hn1_pos.ne']
      rw [mul_add, mul_zero, hterm] at hmul
      rw [neg_div]
      linarith
    · have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hM_pos : 0 < M n := Real.rpow_pos_of_pos hn1_pos _
      have hub := (log_expTrunc_sub_add_bounds hk1 (div_nonneg hs.le hM_pos.le)).2
      have hmul := mul_le_mul_of_nonneg_left hub hn1_pos.le
      have hterm1 : ((n + 1 : ℕ) : ℝ) * ((s / M n) ^ k / (k.factorial : ℝ)) =
          s ^ k / (k.factorial : ℝ) := by
        rw [div_pow, hMk n]
        field_simp [hn1_pos.ne']
      have hterm2 : ((n + 1 : ℕ) : ℝ) *
          ((s / M n) ^ (k + 1) / (((k : ℝ) + 1) * ((k - 1).factorial : ℝ))) = C_s / M n := by
        dsimp only [C_s]
        rw [div_pow, pow_succ s k, pow_succ (M n) k, hMk n]
        field_simp [hn1_pos.ne', hM_pos.ne']
      rw [mul_add, hterm1, hterm2] at hmul
      rw [neg_div]
      linarith
  have hexp_tendsto :
      Tendsto (fun n ↦ Real.exp (((n + 1 : ℕ) : ℝ) * (Real.log (expTrunc k (s / M n)) - s / M n)))
        atTop (𝓝 (Real.exp (-s ^ k / (k.factorial : ℝ)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog_tendsto
  refine hexp_tendsto.congr fun n ↦ ?_
  have hM_pos : 0 < M n := Real.rpow_pos_of_pos (by positivity) _
  have htrunc_pos : 0 < expTrunc k (s / M n) :=
    zero_lt_one.trans_le (one_le_expTrunc hk1 (div_nonneg hs.le hM_pos.le))
  conv_rhs => rw [← Real.exp_log htrunc_pos, ← Real.exp_add]
  rw [← Real.exp_nat_mul]
  congr 1

/-- Uniform-distribution limit: for every fixed `k ≥ 2`,
`‖uniformSimplex (n + 1)‖_k * E[waitTime X k] → waitTimeConst k` as `n → ∞`. -/
theorem tendsto_loadNorm_mul_waitTime_uniformSimplex {k : ℕ} (hk : 2 ≤ k) :
    Tendsto
      (fun n : ℕ ↦
        loadNorm (uniformSimplex (n + 1)) k *
          ∫ ω : ℕ → Fin (n + 1), (waitTime (fun j x ↦ x j) k ω : ℝ)
            ∂canonicalBallsMeasure (uniformSimplex (n + 1)))
      atTop (𝓝 (waitTimeConst k)) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  simp_rw [flajolet_uniformSimplex_eq _ hk1]
  rw [waitTimeConst_def]
  let M : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / (k : ℝ))
  let F : ℕ → ℝ → ℝ := fun n s ↦
    (expTrunc k (s / M n) * Real.exp (-(s / M n))) ^ (n + 1)
  change Tendsto (fun n ↦ ∫ s in Set.Ioi (0 : ℝ), F n s) atTop
    (𝓝 (∫ s in Set.Ioi (0 : ℝ), Real.exp (-s ^ k / (k.factorial : ℝ))))
  set c : ℝ := 1 - Real.log (expTrunc k 1)
  set δ : ℝ := 1 / (((k - 1).factorial : ℝ) * expTrunc k 1)
  set a : ℝ := min c δ
  have hc_pos : 0 < c := by
    have hexp1_pos : 0 < expTrunc k 1 := zero_lt_one.trans_le (one_le_expTrunc hk1 zero_le_one)
    have hlog_lt : Real.log (expTrunc k 1) < 1 :=
      (Real.log_lt_iff_lt_exp hexp1_pos).mpr (expTrunc_lt_exp k zero_lt_one)
    linarith
  have hδ_pos : 0 < δ := by
    have : 0 < expTrunc k 1 := zero_lt_one.trans_le (one_le_expTrunc hk1 zero_le_one)
    positivity
  have ha_pos : 0 < a := lt_min hc_pos hδ_pos
  let bound : ℝ → ℝ := fun s ↦
    Real.exp (-s ^ k / ((k + 1).factorial : ℝ)) + Real.exp (-(a * s))
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) := by
    have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-s ^ k / ((k + 1).factorial : ℝ)))
        (Set.Ioi (0 : ℝ)) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (k : ℝ)) (s := 0)
        (b := ((k + 1).factorial : ℝ)⁻¹) (by norm_num) hk_pos
        (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))))
      refine h.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      rw [Set.mem_Ioi] at ht
      simp [Real.rpow_zero, Real.rpow_natCast, div_eq_mul_inv, mul_comm]
    have h2 : IntegrableOn (fun s : ℝ ↦ Real.exp (-(a * s))) (Set.Ioi (0 : ℝ)) := by
      simpa using TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 ha_pos
    exact h1.add h2
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun n ↦ by
      have hcont : Continuous (F n) := by dsimp only [F]; fun_prop
      exact hcont.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))), ‖F n s‖ ≤ bound s :=
    fun n ↦ (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦
      uniform_integrand_bound_on hk n (Set.mem_Ioi.mp hs))
  have hF_lim : ∀ᵐ s ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n ↦ F n s) atTop (𝓝 (Real.exp (-s ^ k / (k.factorial : ℝ)))) :=
    (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun s hs ↦
      tendsto_uniform_integrand_pointwise hk (Set.mem_Ioi.mp hs))
  exact tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim

/-- Best-possible optimality of `waitTimeConst k` as a lower bound for
`‖p‖_k * E[waitTime X k]`: for `2 ≤ k`, no constant strictly larger than `waitTimeConst k` can
universally lower-bound `‖p‖_k * E[waitTime X k]`. -/
theorem waitTimeConst_best_possible {k : ℕ} (hk : 2 ≤ k) {C : ℝ}
    (hC : ∀ n : ℕ,
      C ≤ loadNorm (uniformSimplex (n + 1)) k *
        ∫ ω : ℕ → Fin (n + 1), (waitTime (fun j x ↦ x j) k ω : ℝ)
          ∂canonicalBallsMeasure (uniformSimplex (n + 1))) :
    C ≤ waitTimeConst k :=
  ge_of_tendsto (tendsto_loadNorm_mul_waitTime_uniformSimplex hk)
    (Filter.Eventually.of_forall hC)

end TightnessAndProposition

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Exact non-vacuity witness on `Fin 2` uniform bins with `k = 2`:
`E[waitTime X 2] = 5 / 2`, `loadNorm (uniformSimplex 2) 2 ^ 2 = 1 / 2`, and the expected
waiting-time bounds hold non-trivially. -/
theorem exists_expected_wait_fin2_exact_witness :
    let p := uniformSimplex 2
    let P := canonicalBallsMeasure p
    let E : ℝ := ∫ ω : ℕ → Fin 2, (waitTime (fun j x ↦ x j) 2 ω : ℝ) ∂P
    loadNorm p 2 ^ (2 : ℕ) = 1 / 2 ∧
      E = 5 / 2 ∧
      (1 / Real.exp 1) * ((2 : ℝ) / ((2 : ℝ) + 1)) * ((2 : ℝ) / loadNorm p 2) ≤ E ∧
      E ≤ (2 : ℝ) / loadNorm p 2 ∧
      waitTimeConst 2 ≤ loadNorm p 2 * E ∧
      loadNorm p 2 * E ≤ 2 := by
  let p := uniformSimplex 2
  let P := canonicalBallsMeasure p
  let E : ℝ := ∫ ω : ℕ → Fin 2, (waitTime (fun j x ↦ x j) 2 ω : ℝ) ∂P
  have hnorm2 : loadNorm p 2 ^ (2 : ℕ) = 1 / 2 := by
    simpa using (loadNorm_pow p (by decide : 1 ≤ 2)).trans (by simp [p]; norm_num)
  have hE_eq : E = 5 / 2 := by
    dsimp only [E, P]
    rw [integral_natCast_waitTime_canonicalBallsMeasure_eq_flajolet p 2]
    have hcongr :
        (fun t : ℝ ↦
          ∏ i : Fin 2, expTrunc 2 ((p.weights i : ℝ) * t) * Real.exp (-((p.weights i : ℝ) * t))) =
        fun t : ℝ ↦
          t ^ 0 * Real.exp (-(1 * t)) + t ^ 1 * Real.exp (-(1 * t)) +
            (1 / 4 : ℝ) * (t ^ 2 * Real.exp (-(1 * t))) := by
      ext t
      rw [Fin.prod_univ_two]
      have hw0 : (p.weights 0 : ℝ) = 1 / 2 := by simp [p]
      have hw1 : (p.weights 1 : ℝ) = 1 / 2 := by simp [p]
      have hexp2 : ∀ u : ℝ, expTrunc 2 u = 1 + u := fun u ↦ by
        rw [expTrunc_def, Finset.sum_range_succ, Finset.sum_range_one]
        simp
      rw [hw0, hw1, hexp2, pow_zero, pow_one, one_mul, one_mul]
      calc
        (1 + 1 / 2 * t) * Real.exp (-(1 / 2 * t)) * ((1 + 1 / 2 * t) * Real.exp (-(1 / 2 * t)))
            = (1 + 1 / 2 * t) ^ 2 * (Real.exp (-(1 / 2 * t)) * Real.exp (-(1 / 2 * t))) := by ring
        _ = (1 + t + 1 / 4 * t ^ 2) * Real.exp (-t) := by
              rw [← Real.exp_add, show -(1 / 2 * t) + -(1 / 2 * t) = -t by ring]
              ring
        _ = Real.exp (-t) + t * Real.exp (-t) + 1 / 4 * (t ^ 2 * Real.exp (-t)) := by ring
    have hi0 : IntegrableOn (fun t : ℝ ↦ t ^ 0 * Real.exp (-(1 * t))) (Set.Ioi (0 : ℝ)) :=
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 one_pos
    have hi1 : IntegrableOn (fun t : ℝ ↦ t ^ 1 * Real.exp (-(1 * t))) (Set.Ioi (0 : ℝ)) :=
      TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 1 one_pos
    have hi2 : IntegrableOn (fun t : ℝ ↦ (1 / 4 : ℝ) * (t ^ 2 * Real.exp (-(1 * t))))
        (Set.Ioi (0 : ℝ)) :=
      (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 2 one_pos).const_mul _
    have hadd1 := integral_add (hi0.add hi1) hi2
    have hadd0 := integral_add hi0 hi1
    simp only [Pi.add_apply] at hadd1 hadd0
    rw [hcongr, hadd1, hadd0, integral_const_mul,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 1 one_pos,
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 2 one_pos]
    norm_num [Nat.factorial]
  have hcor := cor_expected_wait_canonicalBallsMeasure p (by decide : 1 ≤ 2)
  have hge := loadNorm_mul_integral_waitTime_ge (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) (by decide : 1 ≤ 2)
  have hle := loadNorm_mul_integral_waitTime_le (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) (by decide : 1 ≤ 2)
  exact ⟨hnorm2, hE_eq, by simpa using hcor.1, by simpa using hcor.2, by simpa using hge,
    by simpa using hle⟩

/-- Intended-domain non-uniform witness on `Fin 3` with weights `(1/2, 1/3, 1/6)` and `k = 2`. -/
theorem exists_expected_wait_fin3_nonuniform_witness :
    ∃ p : Convexity.StdSimplex ℝ≥0 (Fin 3),
      p.weights 0 = 1 / 2 ∧ p.weights 1 = 1 / 3 ∧ p.weights 2 = 1 / 6 ∧
      p ≠ uniformSimplex 3 ∧ loadNorm p 2 ^ (2 : ℕ) = 7 / 18 ∧
      let E : ℝ := ∫ ω : ℕ → Fin 3, (waitTime (fun j x ↦ x j) 2 ω : ℝ) ∂canonicalBallsMeasure p
      (1 / Real.exp 1) * ((2 : ℝ) / ((2 : ℝ) + 1)) * ((2 : ℝ) / loadNorm p 2) ≤ E ∧
        E ≤ (2 : ℝ) / loadNorm p 2 ∧
        waitTimeConst 2 ≤ loadNorm p 2 * E ∧
        loadNorm p 2 * E ≤ 2 := by
  let w : Fin 3 → ℝ≥0 := ![1 / 2, 1 / 3, 1 / 6]
  let p : Convexity.StdSimplex ℝ≥0 (Fin 3) :=
    { weights := Finsupp.equivFunOnFinite.symm w
      nonneg := fun _ ↦ bot_le
      total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simp [Fin.sum_univ_three, w]; norm_num }
  have hp0 : p.weights 0 = 1 / 2 := by simp [p, w]
  have hp1 : p.weights 1 = 1 / 3 := by simp [p, w]
  have hp2 : p.weights 2 = 1 / 6 := by simp [p, w]
  have hne : p ≠ uniformSimplex 3 := by
    intro h
    have h0 := congrArg (fun q : Convexity.StdSimplex ℝ≥0 (Fin 3) ↦ q.weights 0) h
    rw [hp0, uniformSimplex_weights_apply] at h0
    norm_num at h0
  have hnorm2 : loadNorm p 2 ^ (2 : ℕ) = 7 / 18 := by
    have hpow := loadNorm_pow p (by decide : 1 ≤ 2)
    rw [Fin.sum_univ_three] at hpow
    have h0 : (p.weights 0 : ℝ) = 1 / 2 := by rw [hp0]; norm_num
    have h1 : (p.weights 1 : ℝ) = 1 / 3 := by rw [hp1]; norm_num
    have h2 : (p.weights 2 : ℝ) = 1 / 6 := by rw [hp2]; norm_num
    rw [h0, h1, h2] at hpow
    norm_num at hpow
    simpa using hpow
  have hcor := cor_expected_wait_canonicalBallsMeasure p (by decide : 1 ≤ 2)
  have hge := loadNorm_mul_integral_waitTime_ge (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) (by decide : 1 ≤ 2)
  have hle := loadNorm_mul_integral_waitTime_le (iIndepFun_eval_canonicalBallsMeasure p)
    (hasLaw_eval_canonicalBallsMeasure p) (by decide : 1 ≤ 2)
  exact ⟨p, hp0, hp1, hp2, hne, hnorm2, by simpa using hcor.1, by simpa using hcor.2,
    by simpa using hge, by simpa using hle⟩

end Witnesses

end Papers.arxiv_2205_14494
