module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.InfiniteBatteryCoding

import PaperLib.InformationTheory.ChannelCapacity.CausalStateFactorization
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Zero-Battery Single-Letter Information Quantities and Operational Definitions

Single-letter information-theoretic foundations and operational block-code definitions for
Section IV (*No Battery Case: $B_{\max} = 0$*) of Omur Ozel, Aylin Yener, and Sennur Ulukus,
*"State Amplification and Masking While Timely Updating"* (`arXiv:2202.11682v1`):

1. Canonical single-letter zero-battery causal-state components (`zeroBatteryStatePMF`,
   `zeroBatteryStrategyPMF`, `zeroBatteryEncoder`, `zeroBatteryRandEncoder`), exact single-letter
   mutual-information evaluations and general reductions over `noiselessBinaryChannel`, and closed-
   form regions `InZeroBatteryAmpRegion` and `InZeroBatteryMaskRegion`.
2. Operational zero-battery causal block codes (`IsZeroBatteryCausalInput`,
   `IsZeroBatteryCausalCode`) bridged to `IsZeroBatteryCausal` and `IsInfBatteryCausalCode 0`,
   operational achievability predicates (general and deterministic, unconstrained and peak-AoI
   constrained), and diagonalization helper `diagonalize_zeroBattery`.
All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2202_11682

private lemma sum_toReal_pmf_eq_one {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  have h1 : (∑ a : α, P a) = 1 := by simpa [tsum_fintype] using P.tsum_coe
  rw [← ENNReal.toReal_sum fun a _ ↦ P.apply_ne_top a, h1, ENNReal.toReal_one]

private lemma pmfShannonEntropyReal_bernoulliPMF_div_log_two {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    InformationTheory.pmfShannonEntropyReal (InformationTheory.bernoulliPMF r) / Real.log 2 =
      InformationTheory.realBinaryEntropyBits r := by
  have h := entropyRVBits_bernoulliPMF hr0 hr1
  rwa [InformationTheory.entropyRVBits_def, PMF.map_id] at h

/-! ### 1. Single-Letter Zero-Battery Model, Regions & General Reductions -/

section SingleLetterAndRegions

/-- Single-letter i.i.d. $\mathrm{Bernoulli}(q)$ energy-arrival state distribution on `Bool`. -/
def zeroBatteryStatePMF (q : ℝ) : PMF Bool := InformationTheory.bernoulliPMF q
/-- Definitional unfolding of `zeroBatteryStatePMF`. -/
lemma zeroBatteryStatePMF_def (q : ℝ) :
    zeroBatteryStatePMF q = InformationTheory.bernoulliPMF q := by rfl

/-- Single-letter $\mathrm{Bernoulli}(p)$ auxiliary causal strategy distribution on `Bool`. -/
def zeroBatteryStrategyPMF (p : ℝ) : PMF Bool := InformationTheory.bernoulliPMF p
/-- Definitional unfolding of `zeroBatteryStrategyPMF`. -/
lemma zeroBatteryStrategyPMF_def (p : ℝ) :
    zeroBatteryStrategyPMF p = InformationTheory.bernoulliPMF p := by rfl

/-- Deterministic energy-causal zero-battery encoder $X = U \land S$. -/
def zeroBatteryEncoder : Bool → Bool → PMF Bool := fun u s ↦ PMF.pure (u && s)
/-- Definitional unfolding of `zeroBatteryEncoder`. -/
lemma zeroBatteryEncoder_def : zeroBatteryEncoder = fun u s ↦ PMF.pure (u && s) := by rfl
/-- Pointwise evaluation of `zeroBatteryEncoder`. -/
@[simp, grind =] lemma zeroBatteryEncoder_apply (u s : Bool) :
    zeroBatteryEncoder u s = PMF.pure (u && s) := by rfl

/-- `zeroBatteryEncoder` is a deterministic causal encoder. -/
theorem isDetCausalEncoder_zeroBatteryEncoder :
    InformationTheory.IsDetCausalEncoder zeroBatteryEncoder :=
  (InformationTheory.isDetCausalEncoder_iff zeroBatteryEncoder).mpr fun u s ↦ ⟨u && s, rfl⟩

/-- Randomized zero-battery encoder transmitting w.p. $\alpha_1$ when $U = S = \mathrm{true}$. -/
def zeroBatteryRandEncoder (α₁ : ℝ) : Bool → Bool → PMF Bool :=
  fun u s ↦ if u && s then InformationTheory.bernoulliPMF α₁ else PMF.pure false
/-- Definitional unfolding of `zeroBatteryRandEncoder`. -/
lemma zeroBatteryRandEncoder_def (α₁ : ℝ) : zeroBatteryRandEncoder α₁ =
    fun u s ↦ if u && s then InformationTheory.bernoulliPMF α₁ else PMF.pure false := by rfl
/-- Pointwise evaluation of `zeroBatteryRandEncoder`. -/
@[simp, grind =] lemma zeroBatteryRandEncoder_apply (α₁ : ℝ) (u s : Bool) :
    zeroBatteryRandEncoder α₁ u s =
      if u && s then InformationTheory.bernoulliPMF α₁ else PMF.pure false := by rfl

/-- At $\alpha_1 = 1$, `zeroBatteryRandEncoder 1` reduces to `zeroBatteryEncoder`. -/
@[simp, grind =] theorem zeroBatteryRandEncoder_one :
    zeroBatteryRandEncoder 1 = zeroBatteryEncoder := by
  funext u s; rw [zeroBatteryRandEncoder_apply, zeroBatteryEncoder_apply]
  cases u <;> cases s <;> ext y <;> cases y <;>
    simp [InformationTheory.bernoulliPMF_apply_true, InformationTheory.bernoulliPMF_apply_false]

/-- Maximum zero-battery message rate $R_{\max}^0(q, p) = H_b(p q) - p H_b(q)$. -/
def zeroBatteryMaxRate (q p : ℝ) : ℝ :=
  InformationTheory.realBinaryEntropyBits (p * q) - p * InformationTheory.realBinaryEntropyBits q
/-- Definitional unfolding of `zeroBatteryMaxRate`. -/
lemma zeroBatteryMaxRate_def (q p : ℝ) : zeroBatteryMaxRate q p =
    InformationTheory.realBinaryEntropyBits (p * q) -
      p * InformationTheory.realBinaryEntropyBits q := by rfl

/-- Minimum deterministic zero-battery state masking leakage $\Delta_{m,\min}^0(q, p) = p H_b(q)$.
-/
def zeroBatteryMinMask (q p : ℝ) : ℝ := p * InformationTheory.realBinaryEntropyBits q
/-- Definitional unfolding of `zeroBatteryMinMask`. -/
lemma zeroBatteryMinMask_def (q p : ℝ) :
    zeroBatteryMinMask q p = p * InformationTheory.realBinaryEntropyBits q := by rfl

/-- Zero-battery state amplification region (Section IV, Eq. (17)). -/
def InZeroBatteryAmpRegion (q p R Δ_a : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ_a ∧ R ≤ zeroBatteryMaxRate q p ∧
    Δ_a ≤ InformationTheory.realBinaryEntropyBits q ∧
    R + Δ_a ≤ InformationTheory.realBinaryEntropyBits (p * q)
/-- Definitional unfolding of `InZeroBatteryAmpRegion`. -/
lemma inZeroBatteryAmpRegion_def (q p R Δ_a : ℝ) : InZeroBatteryAmpRegion q p R Δ_a =
    (0 ≤ R ∧ 0 ≤ Δ_a ∧ R ≤ zeroBatteryMaxRate q p ∧
      Δ_a ≤ InformationTheory.realBinaryEntropyBits q ∧
      R + Δ_a ≤ InformationTheory.realBinaryEntropyBits (p * q)) := by rfl
/-- Equivalence characterization of `InZeroBatteryAmpRegion`. -/
@[simp, grind =] theorem inZeroBatteryAmpRegion_iff (q p R Δ_a : ℝ) :
    InZeroBatteryAmpRegion q p R Δ_a ↔
      0 ≤ R ∧ 0 ≤ Δ_a ∧ R ≤ zeroBatteryMaxRate q p ∧
        Δ_a ≤ InformationTheory.realBinaryEntropyBits q ∧
        R + Δ_a ≤ InformationTheory.realBinaryEntropyBits (p * q) := Iff.rfl

/-- Zero-battery state masking region of Eq. (18) (exact for deterministic causal codes). -/
def InZeroBatteryMaskRegion (q p R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧ R ≤ zeroBatteryMaxRate q p ∧ zeroBatteryMinMask q p ≤ Δ_m
/-- Definitional unfolding of `InZeroBatteryMaskRegion`. -/
lemma inZeroBatteryMaskRegion_def (q p R Δ_m : ℝ) : InZeroBatteryMaskRegion q p R Δ_m =
    (0 ≤ R ∧ R ≤ zeroBatteryMaxRate q p ∧ zeroBatteryMinMask q p ≤ Δ_m) := by rfl
/-- Equivalence characterization of `InZeroBatteryMaskRegion`. -/
@[simp, grind =] theorem inZeroBatteryMaskRegion_iff (q p R Δ_m : ℝ) :
    InZeroBatteryMaskRegion q p R Δ_m ↔
      0 ≤ R ∧ R ≤ zeroBatteryMaxRate q p ∧ zeroBatteryMinMask q p ≤ Δ_m := Iff.rfl

/-- Zero-battery stationary average peak Age of Information $A_p = \frac{1}{p q}$ (Eq. (19)). -/
def zeroBatteryPeakAoI (q p : ℝ) : ℝ := 1 / (p * q)
/-- Definitional unfolding of `zeroBatteryPeakAoI`. -/
lemma zeroBatteryPeakAoI_def (q p : ℝ) : zeroBatteryPeakAoI q p = 1 / (p * q) := by rfl

/-- Nonnegativity of `zeroBatteryMaxRate q p` for $q, p \in [0, 1]$. -/
theorem zeroBatteryMaxRate_nonneg {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ zeroBatteryMaxRate q p := by
  rw [zeroBatteryMaxRate_def, sub_nonneg]
  have hconc := InformationTheory.strictConcaveOn_realBinaryEntropyBits.concaveOn.2
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨hq0, hq1⟩ : q ∈ Icc 0 1)
    (sub_nonneg.mpr hp1) hp0 (sub_add_cancel 1 p)
  simpa [smul_eq_mul, InformationTheory.realBinaryEntropyBits_zero] using hconc

/-- Continuity of `zeroBatteryMaxRate q`. -/
theorem continuous_zeroBatteryMaxRate (q : ℝ) : Continuous (zeroBatteryMaxRate q) := by
  have hfun : zeroBatteryMaxRate q = fun p ↦ InformationTheory.realBinaryEntropyBits (p * q) -
      p * InformationTheory.realBinaryEntropyBits q := funext fun p ↦ zeroBatteryMaxRate_def q p
  rw [hfun]
  exact (InformationTheory.continuous_realBinaryEntropyBits.comp
    (continuous_id.mul continuous_const)).sub (continuous_id.mul continuous_const)

/-- Effective channel of any zero-battery causal encoder (`pX u false = PMF.pure false`). -/
theorem causalStateEffChannel_zeroBattery_general {U : Type*} {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pX : U → Bool → PMF Bool)
    (h0 : ∀ u, pX u false = PMF.pure false) (u : U) :
    InformationTheory.causalStateEffChannel (InformationTheory.bernoulliPMF q)
        pX noiselessBinaryChannel u =
      InformationTheory.bernoulliPMF (q * (pX u true true).toReal) := by
  have hα0 : 0 ≤ (pX u true true).toReal := ENNReal.toReal_nonneg
  have hα1 : (pX u true true).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((pX u true).coe_le_one true)
  have hqα0 : 0 ≤ q * (pX u true true).toReal := mul_nonneg hq0 hα0
  have hqα1 : q * (pX u true true).toReal ≤ 1 := (mul_le_of_le_one_right hq0 hα1).trans hq1
  have hfalse : (pX u true false).toReal = 1 - (pX u true true).toReal := by
    have hsum : (pX u true true).toReal + (pX u true false).toReal = 1 := by
      simpa [Fintype.sum_bool] using sum_toReal_pmf_eq_one (pX u true)
    linarith
  ext y; rw [InformationTheory.causalStateEffChannel_apply, Fintype.sum_bool]
  simp only [Fintype.sum_bool, h0, noiselessBinaryChannel_apply]
  cases y
  · simp only [PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, mul_one,
      mul_zero, zero_add, InformationTheory.bernoulliPMF_apply_true hq0 hq1,
      InformationTheory.bernoulliPMF_apply_false hq0 hq1,
      InformationTheory.bernoulliPMF_apply_false hqα0 hqα1]
    rw [← ENNReal.ofReal_toReal ((pX u true).apply_ne_top false), hfalse,
      ← ENNReal.ofReal_mul hq0,
      ← ENNReal.ofReal_add (mul_nonneg hq0 (sub_nonneg.mpr hα1)) (sub_nonneg.mpr hq1)]
    congr 1; ring
  · simp only [PMF.pure_apply, ↓reduceIte, Bool.true_eq_false, mul_one,
      mul_zero, add_zero, InformationTheory.bernoulliPMF_apply_true hq0 hq1,
      InformationTheory.bernoulliPMF_apply_true hqα0 hqα1]
    conv_lhs => rw [← ENNReal.ofReal_toReal ((pX u true).apply_ne_top true)]
    rw [← ENNReal.ofReal_mul hq0]

/-- The average transmit probability $\sum_u p(u)\, p_{X\mid U,S}(1 \mid u, 1)$ lies in $[0, 1]$. -/
theorem zeroBatteryAvgTxProb_mem_Icc {U : Type*} [Fintype U]
    (pU : PMF U) (pX : U → Bool → PMF Bool) :
    (∑ u : U, (pU u).toReal * (pX u true true).toReal) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  calc ∑ u : U, (pU u).toReal * (pX u true true).toReal
      ≤ ∑ u : U, (pU u).toReal * 1 := Finset.sum_le_sum fun u _ ↦
        mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.one_ne_top
          ((pX u true).coe_le_one true)) ENNReal.toReal_nonneg
    _ = 1 := by simp

/-- Marginal output distribution of any zero-battery causal encoder `pX`. -/
theorem causalStateOutputPMF_zeroBattery_general {U : Type*} [Fintype U] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (pX : U → Bool → PMF Bool)
    (h0 : ∀ u, pX u false = PMF.pure false) :
    InformationTheory.causalStateOutputPMF (InformationTheory.bernoulliPMF q) pU pX
        noiselessBinaryChannel =
      InformationTheory.bernoulliPMF (q * ∑ u : U, (pU u).toReal * (pX u true true).toReal) := by
  obtain ⟨hαbar0, hαbar1⟩ := zeroBatteryAvgTxProb_mem_Icc pU pX
  have hqbar0 : 0 ≤ q * ∑ u : U, (pU u).toReal * (pX u true true).toReal := mul_nonneg hq0 hαbar0
  have hqbar1 : q * ∑ u : U, (pU u).toReal * (pX u true true).toReal ≤ 1 :=
    (mul_le_of_le_one_right hq0 hαbar1).trans hq1
  rw [InformationTheory.causalStateOutputPMF_eq_channelOutputPMF]; ext y
  rw [PMF.bind_apply, tsum_fintype]
  have hterm : ∀ u : U, pU u * InformationTheory.causalStateEffChannel
      (InformationTheory.bernoulliPMF q) pX noiselessBinaryChannel u y =
      ENNReal.ofReal ((pU u).toReal *
        (if y then q * (pX u true true).toReal else 1 - q * (pX u true true).toReal)) := fun u ↦ by
    rw [causalStateEffChannel_zeroBattery_general hq0 hq1 pX h0 u]
    have hα0 : 0 ≤ (pX u true true).toReal := ENNReal.toReal_nonneg
    have hα1 : (pX u true true).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top ((pX u true).coe_le_one true)
    have hqα0 : 0 ≤ q * (pX u true true).toReal := mul_nonneg hq0 hα0
    have hqα1 : q * (pX u true true).toReal ≤ 1 := (mul_le_of_le_one_right hq0 hα1).trans hq1
    cases y
    · rw [InformationTheory.bernoulliPMF_apply_false hqα0 hqα1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (pU.apply_ne_top u)]
    · rw [InformationTheory.bernoulliPMF_apply_true hqα0 hqα1]
      simp only [↓reduceIte]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (pU.apply_ne_top u)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (by
    have hα0 : 0 ≤ (pX u true true).toReal := ENNReal.toReal_nonneg
    have hα1 : (pX u true true).toReal ≤ 1 :=
      ENNReal.toReal_mono ENNReal.one_ne_top ((pX u true).coe_le_one true)
    cases y
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_nonneg]
      exact (mul_le_of_le_one_right hq0 hα1).trans hq1
    · simp only [↓reduceIte]; exact mul_nonneg hq0 hα0)]
  cases y
  · rw [InformationTheory.bernoulliPMF_apply_false hqbar0 hqbar1]
    congr 1; simp only [Bool.false_eq_true, ↓reduceIte, mul_sub, mul_one,
      Finset.sum_sub_distrib, sum_toReal_pmf_eq_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ by ring
  · rw [InformationTheory.bernoulliPMF_apply_true hqbar0 hqbar1]
    congr 1; simp only [↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring

/-- For `noiselessBinaryChannel` and any causal encoder `pX`, $I_2(X, S; Y) = H_2(Y)$. -/
theorem causalJointInputStateMutualInfoBits_noiseless {U : Type*} [Finite U]
    (pS : PMF Bool) (pU : PMF U) (pX : U → Bool → PMF Bool) :
    InformationTheory.causalJointInputStateMutualInfoBits pS pU pX noiselessBinaryChannel =
      InformationTheory.entropyRVBits
        (InformationTheory.causalStateOutputPMF pS pU pX noiselessBinaryChannel) id := by
  let _ := Fintype.ofFinite U
  rw [InformationTheory.causalJointInputStateMutualInfoBits_eq_sub]
  have hzero : ∀ x s : Bool,
      InformationTheory.pmfShannonEntropyReal (noiselessBinaryChannel x s) = 0 := fun x s ↦ by
    rw [noiselessBinaryChannel_apply, InformationTheory.pmfShannonEntropyReal_pure]
  simp only [hzero, mul_zero, Finset.sum_const_zero, sub_zero]
  rw [InformationTheory.entropyRVBits_def, PMF.map_id]

/-- Exact $I_2(X, S; Y)$ for any zero-battery causal encoder `pX`. -/
theorem causalJointInputStateMutualInfoBits_zeroBattery_general {U : Type*} [Fintype U] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (pX : U → Bool → PMF Bool)
    (h0 : ∀ u, pX u false = PMF.pure false) :
    InformationTheory.causalJointInputStateMutualInfoBits (InformationTheory.bernoulliPMF q)
        pU pX noiselessBinaryChannel =
      InformationTheory.realBinaryEntropyBits
        ((∑ u : U, (pU u).toReal * (pX u true true).toReal) * q) := by
  obtain ⟨hαbar0, hαbar1⟩ := zeroBatteryAvgTxProb_mem_Icc pU pX
  rw [causalJointInputStateMutualInfoBits_noiseless,
    causalStateOutputPMF_zeroBattery_general hq0 hq1 pU pX h0,
    entropyRVBits_bernoulliPMF (mul_nonneg hq0 hαbar0)
      ((mul_le_of_le_one_right hq0 hαbar1).trans hq1),
    mul_comm]

/-- Exact $I_2(U; Y)$ for any zero-battery causal encoder `pX`. -/
theorem causalMessageMutualInfoBits_zeroBattery_general {U : Type*} [Fintype U] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (pX : U → Bool → PMF Bool)
    (h0 : ∀ u, pX u false = PMF.pure false) :
    InformationTheory.causalMessageMutualInfoBits (InformationTheory.bernoulliPMF q)
        pU pX noiselessBinaryChannel =
      InformationTheory.realBinaryEntropyBits
          (q * ∑ u : U, (pU u).toReal * (pX u true true).toReal) -
        ∑ u : U, (pU u).toReal *
          InformationTheory.realBinaryEntropyBits (q * (pX u true true).toReal) := by
  obtain ⟨hαbar0, hαbar1⟩ := zeroBatteryAvgTxProb_mem_Icc pU pX
  rw [InformationTheory.causalMessageMutualInfoBits_eq_sub,
    causalStateOutputPMF_zeroBattery_general hq0 hq1 pU pX h0, sub_div,
    pmfShannonEntropyReal_bernoulliPMF_div_log_two (mul_nonneg hq0 hαbar0)
      ((mul_le_of_le_one_right hq0 hαbar1).trans hq1), Finset.sum_div]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hα0 : 0 ≤ (pX u true true).toReal := ENNReal.toReal_nonneg
  have hα1 : (pX u true true).toReal ≤ 1 :=
    ENNReal.toReal_mono ENNReal.one_ne_top ((pX u true).coe_le_one true)
  rw [causalStateEffChannel_zeroBattery_general hq0 hq1 pX h0 u, mul_div_assoc,
    pmfShannonEntropyReal_bernoulliPMF_div_log_two (mul_nonneg hq0 hα0)
      ((mul_le_of_le_one_right hq0 hα1).trans hq1)]

/-- Concavity upper bound: $I_2(U; Y) \le R_{\max}^0(q, \bar{\alpha})$ for any zero-battery causal
encoder `pX`. -/
theorem causalMessageMutualInfoBits_zeroBattery_le_maxRate {U : Type*} [Fintype U] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (pX : U → Bool → PMF Bool)
    (h0 : ∀ u, pX u false = PMF.pure false) :
    InformationTheory.causalMessageMutualInfoBits (InformationTheory.bernoulliPMF q)
        pU pX noiselessBinaryChannel ≤
      zeroBatteryMaxRate q (∑ u : U, (pU u).toReal * (pX u true true).toReal) := by
  rw [causalMessageMutualInfoBits_zeroBattery_general hq0 hq1 pU pX h0,
    zeroBatteryMaxRate_def, mul_comm q]
  have hle : (∑ u : U, (pU u).toReal * (pX u true true).toReal) *
        InformationTheory.realBinaryEntropyBits q ≤
      ∑ u : U, (pU u).toReal *
        InformationTheory.realBinaryEntropyBits (q * (pX u true true).toReal) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun u _ ↦ ?_; rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have hnn := zeroBatteryMaxRate_nonneg hq0 hq1 (ENNReal.toReal_nonneg (a := pX u true true))
      (ENNReal.toReal_mono ENNReal.one_ne_top ((pX u true).coe_le_one true))
    rw [zeroBatteryMaxRate_def, sub_nonneg, mul_comm _ q] at hnn; exact hnn
  linarith

/-- Exact $I_2(S; Y \mid U)$ for any zero-battery causal encoder `pX`. -/
theorem causalCondStateMutualInfoBits_zeroBattery_general {U : Type*} [Fintype U] {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (pX : U → Bool → PMF Bool)
    (h0 : ∀ u, pX u false = PMF.pure false) :
    InformationTheory.causalCondStateMutualInfoBits (InformationTheory.bernoulliPMF q)
        pU pX noiselessBinaryChannel =
      ∑ u : U, (pU u).toReal *
        (InformationTheory.realBinaryEntropyBits (q * (pX u true true).toReal) -
          q * InformationTheory.realBinaryEntropyBits (pX u true true).toReal) := by
  rw [InformationTheory.causalCondStateMutualInfoBits_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_; congr 1
  have hsimp_bind : ((InformationTheory.bernoulliPMF q).bind fun s ↦
        ((pX u s).bind fun x ↦ noiselessBinaryChannel x s).map fun y ↦ (s, y)) =
      ((InformationTheory.bernoulliPMF q).bind fun s ↦ (pX u s).map fun y ↦ (s, y)) := by
    congr 1; funext s; simp only [noiselessBinaryChannel_apply, PMF.bind_pure]
  rw [hsimp_bind]
  set α : ℝ := (pX u true true).toReal
  have hα0 : 0 ≤ α := ENNReal.toReal_nonneg
  have hα1 : α ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top ((pX u true).coe_le_one true)
  have hqα0 : 0 ≤ q * α := mul_nonneg hq0 hα0
  have hqα1 : q * α ≤ 1 := (mul_le_of_le_one_right hq0 hα1).trans hq1
  have hα_false : (pX u true false).toReal = 1 - α := by
    have hsum : (pX u true true).toReal + (pX u true false).toReal = 1 := by
      simpa [Fintype.sum_bool] using sum_toReal_pmf_eq_one (pX u true)
    linarith
  set Q : PMF (Bool × Bool) :=
    (InformationTheory.bernoulliPMF q).bind fun s ↦ (pX u s).map fun y ↦ (s, y)
  have hQ_apply : ∀ s y : Bool, Q (s, y) = InformationTheory.bernoulliPMF q s * pX u s y := by
    intro s y; dsimp only [Q]; rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hterm : ∀ s' : Bool,
        ((pX u s').map fun y' ↦ (s', y')) (s, y) = if s = s' then pX u s' y else 0 := fun s' ↦ by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp only [Prod.mk.injEq]
      cases y <;> by_cases hs : s = s' <;> simp [hs]
    simp_rw [hterm]; cases s <;> simp
  have hQ_snd : Q.map Prod.snd = InformationTheory.bernoulliPMF (q * α) := by
    ext y; rw [PMF.map_snd_apply_fintype, Fintype.sum_bool, hQ_apply true y, hQ_apply false y, h0 u]
    cases y
    · simp only [PMF.pure_apply, ↓reduceIte, mul_one,
        InformationTheory.bernoulliPMF_apply_true hq0 hq1,
        InformationTheory.bernoulliPMF_apply_false hq0 hq1,
        InformationTheory.bernoulliPMF_apply_false hqα0 hqα1]
      rw [← ENNReal.ofReal_toReal ((pX u true).apply_ne_top false), hα_false,
        ← ENNReal.ofReal_mul hq0,
        ← ENNReal.ofReal_add (mul_nonneg hq0 (sub_nonneg.mpr hα1)) (sub_nonneg.mpr hq1)]
      congr 1; ring
    · simp only [PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, mul_zero, add_zero,
        InformationTheory.bernoulliPMF_apply_true hq0 hq1,
        InformationTheory.bernoulliPMF_apply_true hqα0 hqα1]
      conv_lhs => rw [← ENNReal.ofReal_toReal ((pX u true).apply_ne_top true)]
      rw [← ENNReal.ofReal_mul hq0]
  have hQ_fst : Q.map Prod.fst = InformationTheory.bernoulliPMF q := by
    ext s; rw [PMF.map_fst_apply_fintype, Fintype.sum_bool, hQ_apply s true, hQ_apply s false,
      ← mul_add]
    have hsum : pX u s true + pX u s false = 1 := by
      simpa [Fintype.sum_bool, tsum_fintype] using (pX u s).tsum_coe
    rw [hsum, mul_one]
  rw [InformationTheory.condMutualInfoRVBits_comm,
    InformationTheory.condMutualInfoRVBits_eq_cond_sub,
    InformationTheory.condEntropyRVBits_of_subsingleton_right,
    InformationTheory.condEntropyRVBits_equiv_right Q (Equiv.prodPUnit Bool) Prod.snd
      (fun z ↦ (z.1, ())) Prod.fst (fun _ ↦ rfl)]
  have hHY : InformationTheory.entropyRVBits Q Prod.snd =
      InformationTheory.realBinaryEntropyBits (q * α) := by
    rw [InformationTheory.entropyRVBits_def, hQ_snd,
      pmfShannonEntropyReal_bernoulliPMF_div_log_two hqα0 hqα1]
  have hHY_S : InformationTheory.condEntropyRVBits Q Prod.snd Prod.fst =
      q * InformationTheory.realBinaryEntropyBits α := by
    rw [InformationTheory.condEntropyRVBits_def, InformationTheory.pmfCondEntropyReal_def,
      Fintype.sum_bool]
    have hmap : ∀ y s : Bool, (Q.map fun z ↦ (z.2, z.1)) (y, s) =
        InformationTheory.bernoulliPMF q s * pX u s y := fun y s ↦ by
      rw [PMF.map_apply, tsum_eq_single (s, y)]; · simp [hQ_apply]
      · rintro ⟨s', y'⟩ hne; simp only [Prod.mk.injEq]
        exact ite_eq_right_iff.mpr fun ⟨hy, hs⟩ ↦ absurd (Prod.ext hs.symm hy.symm) hne
    have hsnd : ∀ s : Bool, ((Q.map fun z ↦ (z.2, z.1)).map Prod.snd) s =
        InformationTheory.bernoulliPMF q s := fun s ↦ by
      rw [PMF.map_comp]; exact congrFun (congrArg DFunLike.coe hQ_fst) s
    simp_rw [Fintype.sum_bool, hmap, hsnd, ENNReal.toReal_mul]
    rw [toReal_bernoulliPMF_apply hq0 hq1 true, toReal_bernoulliPMF_apply hq0 hq1 false, h0 u]
    simp only [↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, PMF.pure_apply,
      ENNReal.toReal_zero, ENNReal.toReal_one, mul_zero, mul_one, zero_mul, zero_add]
    have hself : (1 - q) * Real.log ((1 - q) / (1 - q)) = 0 := by
      rcases eq_or_ne (1 - q) 0 with h | h <;> simp [h]
    rw [hself, add_zero, hα_false, realBinaryEntropyBits_eq_negMulLog, ← mul_div_assoc]; congr 1
    rcases hq0.eq_or_lt with rfl | hqpos
    · simp
    · have h1 : q * α * Real.log (q / (q * α)) = q * Real.negMulLog α := by
        rcases hα0.eq_or_lt with hαz | hαpos
        · rw [← hαz]; simp
        · rw [show q / (q * α) = 1 / α by field_simp [hqpos.ne', hαpos.ne'],
            Real.log_div one_ne_zero hαpos.ne', Real.log_one, zero_sub, Real.negMulLog_def]; ring
      have h2 : q * (1 - α) * Real.log (q / (q * (1 - α))) = q * Real.negMulLog (1 - α) := by
        rcases (sub_nonneg.mpr hα1).eq_or_lt with hαz | hαpos
        · rw [← hαz]; simp
        · rw [show q / (q * (1 - α)) = 1 / (1 - α) by field_simp [hqpos.ne', hαpos.ne'],
            Real.log_div one_ne_zero hαpos.ne', Real.log_one, zero_sub, Real.negMulLog_def]; ring
      rw [h1, h2, mul_add]
  rw [hHY, hHY_S]

/-- For a deterministic zero-battery causal encoder `pX`, $I_2(U; Y) = R_{\max}^0(q, \bar{\alpha})$.
-/
theorem causalMessageMutualInfoBits_zeroBattery_of_isDetCausalEncoder {U : Type*} [Fintype U]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (pX : U → Bool → PMF Bool)
    (hdet : InformationTheory.IsDetCausalEncoder pX) (h0 : ∀ u, pX u false = PMF.pure false) :
    InformationTheory.causalMessageMutualInfoBits (InformationTheory.bernoulliPMF q)
        pU pX noiselessBinaryChannel =
      zeroBatteryMaxRate q (∑ u : U, (pU u).toReal * (pX u true true).toReal) := by
  rw [causalMessageMutualInfoBits_zeroBattery_general hq0 hq1 pU pX h0,
    zeroBatteryMaxRate_def, mul_comm q]; congr 1
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases (InformationTheory.isDetCausalEncoder_iff pX).mp hdet u true with ⟨b, hb⟩
  cases b <;> simp [hb, InformationTheory.realBinaryEntropyBits_zero]

/-- For a deterministic zero-battery causal encoder `pX`,
$I_2(S; Y \mid U) = \Delta_{m,\min}^0(q, \bar{\alpha})$. -/
theorem causalCondStateMutualInfoBits_zeroBattery_of_isDetCausalEncoder {U : Type*} [Fintype U]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (pU : PMF U) (pX : U → Bool → PMF Bool)
    (hdet : InformationTheory.IsDetCausalEncoder pX) (h0 : ∀ u, pX u false = PMF.pure false) :
    InformationTheory.causalCondStateMutualInfoBits (InformationTheory.bernoulliPMF q)
        pU pX noiselessBinaryChannel =
      zeroBatteryMinMask q (∑ u : U, (pU u).toReal * (pX u true true).toReal) := by
  rw [causalCondStateMutualInfoBits_zeroBattery_general hq0 hq1 pU pX h0,
    zeroBatteryMinMask_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases (InformationTheory.isDetCausalEncoder_iff pX).mp hdet u true with ⟨b, hb⟩
  cases b <;> simp [hb, InformationTheory.realBinaryEntropyBits_zero,
    InformationTheory.realBinaryEntropyBits_one]

/-- Effective channel of `zeroBatteryRandEncoder α₁`. -/
theorem causalStateEffChannel_zeroBatteryRandEncoder {q α₁ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hα0 : 0 ≤ α₁) (hα1 : α₁ ≤ 1) (u : Bool) :
    InformationTheory.causalStateEffChannel (zeroBatteryStatePMF q)
        (zeroBatteryRandEncoder α₁) noiselessBinaryChannel u =
      if u then InformationTheory.bernoulliPMF (q * α₁) else PMF.pure false := by
  rw [zeroBatteryStatePMF_def,
    causalStateEffChannel_zeroBattery_general hq0 hq1 _ (fun u' ↦ by cases u' <;> simp)]
  cases u
  · ext y; cases y <;> simp [InformationTheory.bernoulliPMF_apply_true,
      InformationTheory.bernoulliPMF_apply_false]
  · simp [toReal_bernoulliPMF_apply hα0 hα1 true]

/-- Marginal output distribution of `zeroBatteryRandEncoder α₁` is `bernoulliPMF (p * q * α₁)`. -/
theorem causalStateOutputPMF_zeroBatteryRandEncoder {q p α₁ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hα0 : 0 ≤ α₁) (hα1 : α₁ ≤ 1) :
    InformationTheory.causalStateOutputPMF (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p)
        (zeroBatteryRandEncoder α₁) noiselessBinaryChannel =
      InformationTheory.bernoulliPMF (p * q * α₁) := by
  rw [zeroBatteryStatePMF_def, zeroBatteryStrategyPMF_def,
    causalStateOutputPMF_zeroBattery_general hq0 hq1 _ _ (fun u ↦ by cases u <;> simp)]
  simp only [Fintype.sum_bool, zeroBatteryRandEncoder_apply, Bool.true_and, Bool.false_and,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, PMF.pure_apply, ENNReal.toReal_zero,
    mul_zero, add_zero, toReal_bernoulliPMF_apply hp0 hp1 true,
    toReal_bernoulliPMF_apply hα0 hα1 true]
  congr 1; ring

/-- Marginal output distribution of `zeroBatteryEncoder` is `bernoulliPMF (p * q)`. -/
theorem causalStateOutputPMF_zeroBattery {q p : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.causalStateOutputPMF (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p)
        zeroBatteryEncoder noiselessBinaryChannel =
      InformationTheory.bernoulliPMF (p * q) := by
  have h := causalStateOutputPMF_zeroBatteryRandEncoder hq0 hq1 hp0 hp1 zero_le_one le_rfl
  rwa [zeroBatteryRandEncoder_one, mul_one] at h

/-- Single-letter $I_2(X, S; Y)$ of `zeroBatteryRandEncoder α₁`. -/
theorem causalJointInputStateMutualInfoBits_zeroBatteryRandEncoder
    {q p α₁ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α₁) (hα1 : α₁ ≤ 1) :
    InformationTheory.causalJointInputStateMutualInfoBits (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel =
      InformationTheory.realBinaryEntropyBits (p * q * α₁) := by
  have hpqα0 : 0 ≤ p * q * α₁ := by positivity
  have hpqα1 : p * q * α₁ ≤ 1 := by
    rw [mul_assoc]; exact (mul_le_of_le_one_left (mul_nonneg hq0 hα0) hp1).trans
      ((mul_le_of_le_one_right hq0 hα1).trans hq1)
  rw [causalJointInputStateMutualInfoBits_noiseless,
    causalStateOutputPMF_zeroBatteryRandEncoder hq0 hq1 hp0 hp1 hα0 hα1,
    entropyRVBits_bernoulliPMF hpqα0 hpqα1]

/-- Single-letter $I_2(X, S; Y)$ of `zeroBatteryEncoder`. -/
theorem causalJointInputStateMutualInfoBits_zeroBattery
    {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.causalJointInputStateMutualInfoBits (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) zeroBatteryEncoder noiselessBinaryChannel =
      InformationTheory.realBinaryEntropyBits (p * q) := by
  have h := causalJointInputStateMutualInfoBits_zeroBatteryRandEncoder hq0 hq1 hp0 hp1
    zero_le_one le_rfl
  rwa [zeroBatteryRandEncoder_one, mul_one] at h

/-- Single-letter $I_2(U; Y)$ of `zeroBatteryRandEncoder α₁`. -/
theorem causalMessageMutualInfoBits_zeroBatteryRandEncoder
    {q p α₁ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α₁) (hα1 : α₁ ≤ 1) :
    InformationTheory.causalMessageMutualInfoBits (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel =
      InformationTheory.realBinaryEntropyBits (p * q * α₁) -
        p * InformationTheory.realBinaryEntropyBits (q * α₁) := by
  rw [zeroBatteryStatePMF_def, zeroBatteryStrategyPMF_def,
    causalMessageMutualInfoBits_zeroBattery_general hq0 hq1 _ _ (fun u ↦ by cases u <;> simp)]
  simp only [Fintype.sum_bool, zeroBatteryRandEncoder_apply, Bool.true_and, Bool.false_and,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, PMF.pure_apply, ENNReal.toReal_zero,
    mul_zero, add_zero, toReal_bernoulliPMF_apply hp0 hp1 true,
    toReal_bernoulliPMF_apply hp0 hp1 false, toReal_bernoulliPMF_apply hα0 hα1 true,
    InformationTheory.realBinaryEntropyBits_zero]
  rw [show q * (p * α₁) = p * q * α₁ by ring]

/-- Single-letter $I_2(U; Y)$ of deterministic `zeroBatteryEncoder`. -/
theorem causalMessageMutualInfoBits_zeroBattery
    {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.causalMessageMutualInfoBits (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) zeroBatteryEncoder noiselessBinaryChannel =
      InformationTheory.realBinaryEntropyBits (p * q) -
        p * InformationTheory.realBinaryEntropyBits q := by
  have h := causalMessageMutualInfoBits_zeroBatteryRandEncoder hq0 hq1 hp0 hp1 zero_le_one le_rfl
  rwa [zeroBatteryRandEncoder_one, mul_one, mul_one] at h

/-- Single-letter $I_2(S; Y \mid U)$ of `zeroBatteryRandEncoder α₁`. -/
theorem causalCondStateMutualInfoBits_zeroBatteryRandEncoder
    {q p α₁ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α₁) (hα1 : α₁ ≤ 1) :
    InformationTheory.causalCondStateMutualInfoBits (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel =
      p * (InformationTheory.realBinaryEntropyBits (q * α₁) -
        q * InformationTheory.realBinaryEntropyBits α₁) := by
  rw [zeroBatteryStatePMF_def, zeroBatteryStrategyPMF_def,
    causalCondStateMutualInfoBits_zeroBattery_general hq0 hq1 _ _ (fun u ↦ by cases u <;> simp)]
  simp only [Fintype.sum_bool, zeroBatteryRandEncoder_apply, Bool.true_and, Bool.false_and,
    ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, PMF.pure_apply, ENNReal.toReal_zero,
    mul_zero, toReal_bernoulliPMF_apply hp0 hp1 true, toReal_bernoulliPMF_apply hp0 hp1 false,
    toReal_bernoulliPMF_apply hα0 hα1 true, InformationTheory.realBinaryEntropyBits_zero,
    sub_zero, add_zero]

/-- Single-letter $I_2(S; Y \mid U)$ of deterministic `zeroBatteryEncoder`. -/
theorem causalCondStateMutualInfoBits_zeroBattery
    {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    InformationTheory.causalCondStateMutualInfoBits (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) zeroBatteryEncoder noiselessBinaryChannel =
      p * InformationTheory.realBinaryEntropyBits q := by
  have h := causalCondStateMutualInfoBits_zeroBatteryRandEncoder hq0 hq1 hp0 hp1 zero_le_one le_rfl
  rwa [zeroBatteryRandEncoder_one, mul_one, InformationTheory.realBinaryEntropyBits_one,
    mul_zero, sub_zero] at h

/-- Equivalence between `InformationTheory.InCausalAmpRegion` and `InZeroBatteryAmpRegion`. -/
theorem inCausalAmpRegion_zeroBattery_iff
    {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R Δ_a : ℝ) :
    InformationTheory.InCausalAmpRegion (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p)
        zeroBatteryEncoder noiselessBinaryChannel R Δ_a ↔
      InZeroBatteryAmpRegion q p R Δ_a := by
  rw [InformationTheory.inCausalAmpRegion_iff, inZeroBatteryAmpRegion_iff,
    causalMessageMutualInfoBits_zeroBattery hq0 hq1 hp0 hp1,
    causalJointInputStateMutualInfoBits_zeroBattery hq0 hq1 hp0 hp1,
    zeroBatteryStatePMF_def, entropyRVBits_bernoulliPMF hq0 hq1, zeroBatteryMaxRate_def]

/-- Equivalence between `InformationTheory.InCausalMaskRegion` and `InZeroBatteryMaskRegion`. -/
theorem inCausalMaskRegion_zeroBattery_iff
    {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (R Δ_m : ℝ) :
    InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p)
        zeroBatteryEncoder noiselessBinaryChannel R Δ_m ↔
      InZeroBatteryMaskRegion q p R Δ_m := by
  rw [InformationTheory.inCausalMaskRegion_iff, inZeroBatteryMaskRegion_iff,
    causalMessageMutualInfoBits_zeroBattery hq0 hq1 hp0 hp1,
    causalCondStateMutualInfoBits_zeroBattery hq0 hq1 hp0 hp1,
    zeroBatteryMaxRate_def, zeroBatteryMinMask_def]

end SingleLetterAndRegions

/-! ### 2. Zero-Battery Operational Block Codes and Achievability Predicates -/

section OperationalDefinitions

/-- Slotwise zero-battery energy causality constraint $X \le S$ on `Bool`. -/
def IsZeroBatteryCausalInput (s x : Bool) : Prop := x = true → s = true
/-- Definitional unfolding of `IsZeroBatteryCausalInput`. -/
lemma isZeroBatteryCausalInput_def (s x : Bool) :
    IsZeroBatteryCausalInput s x = (x = true → s = true) := by rfl
/-- Equivalence characterization of `IsZeroBatteryCausalInput`. -/
@[simp, grind =] theorem isZeroBatteryCausalInput_iff (s x : Bool) :
    IsZeroBatteryCausalInput s x ↔ (x = true → s = true) := Iff.rfl

/-- Operational zero-battery ($B_{\max} = 0$) causality predicate for a block code `C`: at every
slot `t`, `C.encoder t m k h = true` only when the current energy arrival `h t = true`. -/
def IsZeroBatteryCausalCode {N M K : ℕ} (C : InfBatteryBlockCode N M K) : Prop :=
  ∀ t m k h, C.encoder t m k h = true → h ⟨t.1, Nat.lt_succ_self t.1⟩ = true
/-- Definitional unfolding of `IsZeroBatteryCausalCode`. -/
lemma isZeroBatteryCausalCode_def {N M K : ℕ} (C : InfBatteryBlockCode N M K) :
    IsZeroBatteryCausalCode C =
      ∀ t m k h, C.encoder t m k h = true → h ⟨t.1, Nat.lt_succ_self t.1⟩ = true := by rfl
/-- Equivalence characterization of `IsZeroBatteryCausalCode`. -/
@[simp, grind =] theorem isZeroBatteryCausalCode_iff {N M K : ℕ} {C : InfBatteryBlockCode N M K} :
    IsZeroBatteryCausalCode C ↔
      ∀ t m k h, C.encoder t m k h = true → h ⟨t.1, Nat.lt_succ_self t.1⟩ = true := Iff.rfl

/-- Exact equivalence between `IsZeroBatteryCausalCode C` and `IsZeroBatteryCausal` from
`Model.lean` on zero-padded extensions `extBoolBlock`. -/
theorem isZeroBatteryCausalCode_iff_isZeroBatteryCausal {N M K : ℕ}
    {C : InfBatteryBlockCode N M K} :
    IsZeroBatteryCausalCode C ↔
      ∀ (m : Fin M) (k : Fin K) (e : Fin N → Bool),
        IsZeroBatteryCausal (extBoolBlock e) (extBoolBlock (codeInputSeq C m k e)) := by
  constructor
  · intro hC m k e; rw [isZeroBatteryCausal_iff]; intro t
    rw [extBoolBlock_apply, extBoolBlock_apply]
    by_cases ht : t < N
    · simp only [ht, ↓reduceDIte, codeInputSeq_apply]
      have hslot := hC ⟨t, ht⟩ m k (InformationTheory.statePrefix ⟨t, ht⟩ e)
      simp only [InformationTheory.statePrefix_def] at hslot
      cases h1 : C.encoder ⟨t, ht⟩ m k (InformationTheory.statePrefix ⟨t, ht⟩ e) <;>
        cases h2 : e ⟨t, ht⟩
      · simp
      · simp
      · rw [InformationTheory.statePrefix_def] at h1
        exact absurd (hslot h1) (by simp [h2])
      · simp
    · simp [ht]
  · intro h t m k hp htrue
    let e : Fin N → Bool := fun j ↦ if hj : j.1 < t.1 + 1 then hp ⟨j.1, hj⟩ else false
    have hpref : InformationTheory.statePrefix t e = hp := funext fun j ↦ by
      simp only [InformationTheory.statePrefix_def, e, j.2, ↓reduceDIte]
    have hslot := ((isZeroBatteryCausal_iff.mp (h m k e)) t.1).1
    rw [extBoolBlock_apply, extBoolBlock_apply] at hslot
    simp only [t.2, ↓reduceDIte, codeInputSeq_apply, hpref, htrue, ↓reduceIte, e,
      Nat.lt_succ_self] at hslot
    cases hval : hp ⟨t.1, Nat.lt_succ_self t.1⟩
    · simp [hval] at hslot
    · rfl

/-- Every zero-battery causal block code is an infinite-battery causal block code with $B_0 = 0$.
-/
theorem IsZeroBatteryCausalCode.isInfBatteryCausalCode_zero {N M K : ℕ}
    {C : InfBatteryBlockCode N M K} (hC : IsZeroBatteryCausalCode C) :
    IsInfBatteryCausalCode 0 C :=
  isInfBatteryCausalCode_iff_isInfiniteBatteryCausal.mpr fun m k e ↦
    ((isZeroBatteryCausalCode_iff_isZeroBatteryCausal.mp hC) m k e).isInfiniteBatteryCausal 0

/-- Operational zero-battery state amplification achievability (general causal block codes). -/
def IsZeroBatteryAmpAchievable (q R Δ_a : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ_a ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
    (∀ N, IsZeroBatteryCausalCode (C N)) ∧
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
    ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      Δ_a - δ ≤ (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N)

/-- Definitional unfolding of `IsZeroBatteryAmpAchievable`. -/
lemma isZeroBatteryAmpAchievable_def (q R Δ_a : ℝ) :
    IsZeroBatteryAmpAchievable q R Δ_a =
      (0 ≤ R ∧ 0 ≤ Δ_a ∧
      ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
        (∀ N, IsZeroBatteryCausalCode (C N)) ∧
        Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
        ∀ δ > 0, ∀ᶠ N in atTop,
          R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
          Δ_a - δ ≤ (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM N)) := by rfl

/-- Operational zero-battery state amplification achievability (deterministic causal block codes).
-/
def IsZeroBatteryDetAmpAchievable (q R Δ_a : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ_a ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
    (∀ N, (C N).IsDeterministic) ∧ (∀ N, IsZeroBatteryCausalCode (C N)) ∧
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
    ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      Δ_a - δ ≤ (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N)

/-- Definitional unfolding of `IsZeroBatteryDetAmpAchievable`. -/
lemma isZeroBatteryDetAmpAchievable_def (q R Δ_a : ℝ) :
    IsZeroBatteryDetAmpAchievable q R Δ_a =
      (0 ≤ R ∧ 0 ≤ Δ_a ∧
      ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
        (∀ N, (C N).IsDeterministic) ∧ (∀ N, IsZeroBatteryCausalCode (C N)) ∧
        Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
        ∀ δ > 0, ∀ᶠ N in atTop,
          R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
          Δ_a - δ ≤ (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM N)) := by rfl

/-- Operational zero-battery state masking achievability (general causal block codes). -/
def IsZeroBatteryMaskAchievable (q R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
    (∀ N, IsZeroBatteryCausalCode (C N)) ∧
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
    ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N) ≤ Δ_m + δ

/-- Definitional unfolding of `IsZeroBatteryMaskAchievable`. -/
lemma isZeroBatteryMaskAchievable_def (q R Δ_m : ℝ) :
    IsZeroBatteryMaskAchievable q R Δ_m =
      (0 ≤ R ∧
      ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
        (∀ N, IsZeroBatteryCausalCode (C N)) ∧
        Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
        ∀ δ > 0, ∀ᶠ N in atTop,
          R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
          (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM N) ≤ Δ_m + δ) := by rfl

/-- Operational zero-battery state masking achievability (deterministic causal block codes). -/
def IsZeroBatteryDetMaskAchievable (q R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
    (∀ N, (C N).IsDeterministic) ∧ (∀ N, IsZeroBatteryCausalCode (C N)) ∧
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
    ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N) ≤ Δ_m + δ

/-- Definitional unfolding of `IsZeroBatteryDetMaskAchievable`. -/
lemma isZeroBatteryDetMaskAchievable_def (q R Δ_m : ℝ) :
    IsZeroBatteryDetMaskAchievable q R Δ_m =
      (0 ≤ R ∧
      ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
        (∀ N, (C N).IsDeterministic) ∧ (∀ N, IsZeroBatteryCausalCode (C N)) ∧
        Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
        ∀ δ > 0, ∀ᶠ N in atTop,
          R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
          (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM N) ≤ Δ_m + δ) := by rfl

/-- Operational peak-AoI-constrained zero-battery state masking achievability (general codes). -/
def IsZeroBatteryPeakMaskAchievable (c_p q R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
    (∀ N, IsZeroBatteryCausalCode (C N)) ∧
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
    ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N) ≤ Δ_m + δ ∧
      codePeakAoI q (hM N) (C N) ≤ c_p + δ

/-- Definitional unfolding of `IsZeroBatteryPeakMaskAchievable`. -/
lemma isZeroBatteryPeakMaskAchievable_def (c_p q R Δ_m : ℝ) :
    IsZeroBatteryPeakMaskAchievable c_p q R Δ_m =
      (0 ≤ R ∧
      ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
        (∀ N, IsZeroBatteryCausalCode (C N)) ∧
        Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
        ∀ δ > 0, ∀ᶠ N in atTop,
          R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
          (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM N) ≤ Δ_m + δ ∧
          codePeakAoI q (hM N) (C N) ≤ c_p + δ) := by rfl

/-- Operational peak-AoI-constrained zero-battery state masking achievability (deterministic codes).
-/
def IsZeroBatteryDetPeakMaskAchievable (c_p q R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧
  ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
    (∀ N, (C N).IsDeterministic) ∧ (∀ N, IsZeroBatteryCausalCode (C N)) ∧
    Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
    ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N) ≤ Δ_m + δ ∧
      codePeakAoI q (hM N) (C N) ≤ c_p + δ

/-- Definitional unfolding of `IsZeroBatteryDetPeakMaskAchievable`. -/
lemma isZeroBatteryDetPeakMaskAchievable_def (c_p q R Δ_m : ℝ) :
    IsZeroBatteryDetPeakMaskAchievable c_p q R Δ_m =
      (0 ≤ R ∧
      ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
        (∀ N, (C N).IsDeterministic) ∧ (∀ N, IsZeroBatteryCausalCode (C N)) ∧
        Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
        ∀ δ > 0, ∀ᶠ N in atTop,
          R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
          (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM N) ≤ Δ_m + δ ∧
          codePeakAoI q (hM N) (C N) ≤ c_p + δ) := by rfl

theorem IsZeroBatteryDetAmpAchievable.isZeroBatteryAmpAchievable {q R Δ_a : ℝ}
    (h : IsZeroBatteryDetAmpAchievable q R Δ_a) : IsZeroBatteryAmpAchievable q R Δ_a := by
  rcases h with ⟨hR, hΔ, M, K, hM, C, _, hC, herr, hlim⟩
  exact ⟨hR, hΔ, M, K, hM, C, hC, herr, hlim⟩

theorem IsZeroBatteryDetMaskAchievable.isZeroBatteryMaskAchievable {q R Δ_m : ℝ}
    (h : IsZeroBatteryDetMaskAchievable q R Δ_m) : IsZeroBatteryMaskAchievable q R Δ_m := by
  rcases h with ⟨hR, M, K, hM, C, _, hC, herr, hlim⟩
  exact ⟨hR, M, K, hM, C, hC, herr, hlim⟩

theorem IsZeroBatteryDetPeakMaskAchievable.isZeroBatteryPeakMaskAchievable {c_p q R Δ_m : ℝ}
    (h : IsZeroBatteryDetPeakMaskAchievable c_p q R Δ_m) :
    IsZeroBatteryPeakMaskAchievable c_p q R Δ_m := by
  rcases h with ⟨hR, M, K, hM, C, _, hC, herr, hlim⟩
  exact ⟨hR, M, K, hM, C, hC, herr, hlim⟩

theorem IsZeroBatteryPeakMaskAchievable.isZeroBatteryMaskAchievable {c_p q R Δ_m : ℝ}
    (h : IsZeroBatteryPeakMaskAchievable c_p q R Δ_m) : IsZeroBatteryMaskAchievable q R Δ_m := by
  rcases h with ⟨hR, M, K, hM, C, hC, herr, hlim⟩
  exact ⟨hR, M, K, hM, C, hC, herr, fun δ hδ ↦ (hlim δ hδ).mono fun _ H ↦ ⟨H.1, H.2.1⟩⟩

/-- Diagonalization helper extracting a single asymptotically vanishing-error sequence of
zero-battery causal block codes from an `ε`-parametrized family. -/
theorem diagonalize_zeroBattery {q : ℝ}
    {Inv : ∀ N M K, InfBatteryBlockCode N M K → Prop}
    {Q : ℝ → ∀ N M K, 0 < M → InfBatteryBlockCode N M K → Prop}
    (hQmono : ∀ {ε₁ ε₂ N M K hM C}, ε₁ ≤ ε₂ → Q ε₁ N M K hM C → Q ε₂ N M K hM C)
    (h : ∀ ε > 0, ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N)
      (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
      (∀ N, Inv N (M N) (K N) (C N)) ∧
      ∀ᶠ N in atTop,
        (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N) ≤ ε ∧
        Q ε N (M N) (K N) (hM N) (C N)) :
    ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N) (C : ∀ N, InfBatteryBlockCode N (M N) (K N)),
      (∀ N, Inv N (M N) (K N) (C N)) ∧
      Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N)) atTop (𝓝 0) ∧
      ∀ δ > 0, ∀ᶠ N in atTop, Q δ N (M N) (K N) (hM N) (C N) := by
  classical
  have hseq : ∀ k : ℕ, ∃ (M K : ℕ → ℕ) (hM : ∀ N, 0 < M N)
      (C : ∀ N, InfBatteryBlockCode N (M N) (K N)), (∀ N, Inv N (M N) (K N) (C N)) ∧
      ∃ N₀, ∀ N ≥ N₀,
        (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N) ≤
          1 / ((k : ℝ) + 1) ∧ Q (1 / ((k : ℝ) + 1)) N (M N) (K N) (hM N) (C N) := fun k ↦ by
    obtain ⟨Mk, Kk, hMk, Ck, hIk, hev⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev; exact ⟨Mk, Kk, hMk, Ck, hIk, N₀, hN₀⟩
  choose Mf Kf hMf Cf hIf hN0f using hseq; choose T0 hT0 using hN0f
  let T : ℕ → ℕ := Nat.rec (T0 0) fun k prev ↦ max (prev + 1) (T0 (k + 1))
  have hT_ge : ∀ k, T0 k ≤ T k := fun k ↦ by cases k <;> [exact le_rfl; exact le_max_right _ _]
  have hT_strict : StrictMono T := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (T k)) (le_max_left _ _)
  let idx : ℕ → ℕ := Nat.rec 0 fun N prev ↦ if T (prev + 1) ≤ N + 1 then prev + 1 else prev
  have hidx_succ : ∀ N, idx (N + 1) = if T (idx N + 1) ≤ N + 1 then idx N + 1 else idx N :=
    fun _ ↦ rfl
  have hidx_pos_imp : ∀ N, 0 < idx N → T (idx N) ≤ N := fun N ↦ by
    induction N with
    | zero => intro h0; exact absurd h0 (by simp [idx])
    | succ N ih =>
      rw [hidx_succ]; split_ifs with hle
      · exact fun _ ↦ hle
      · exact fun hp ↦ (ih hp).trans (Nat.le_succ N)
  have hidx_lt : ∀ N : ℕ, N < T (idx N + 1) ∧ (T 0 ≤ N → T (idx N) ≤ N) := fun N ↦ by
    induction N with
    | zero =>
      exact ⟨by simpa [idx] using lt_of_le_of_lt (Nat.zero_le _) (hT_strict Nat.zero_lt_one),
        fun h0 ↦ h0⟩
    | succ N ih =>
      rw [hidx_succ]; split_ifs with hle
      · have hst : T (idx N + 1) < T (idx N + 1 + 1) :=
          hT_strict (show idx N + 1 < idx N + 1 + 1 by omega)
        exact ⟨by omega, fun _ ↦ hle⟩
      · refine ⟨by omega, fun h0 ↦ ?_⟩
        rcases Nat.eq_zero_or_pos (idx N) with h0i | hp
        · rw [h0i]; exact h0
        · exact (hidx_pos_imp N hp).trans (Nat.le_succ N)
  have hP : ∀ k : ℕ, ∀ᶠ N in atTop,
      (Cf (idx N) N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel
        (hMf (idx N) N) ≤ 1 / ((k : ℝ) + 1) ∧
      Q (1 / ((k : ℝ) + 1)) N (Mf (idx N) N) (Kf (idx N) N) (hMf (idx N) N) (Cf (idx N) N) :=
    fun k ↦ eventually_atTop.mpr ⟨T k, fun N hN ↦ by
      have hTidx : T (idx N) ≤ N := (hidx_lt N).2 ((hT_strict.monotone (Nat.zero_le k)).trans hN)
      have hk_le : k ≤ idx N :=
        Nat.le_of_lt_succ (hT_strict.lt_iff_lt.mp (lt_of_le_of_lt hN (hidx_lt N).1))
      have hi : (1 : ℝ) / ((idx N : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_le 1)
      have hspec := hT0 (idx N) N ((hT_ge (idx N)).trans hTidx)
      exact ⟨hspec.1.trans hi, hQmono hi hspec.2⟩⟩
  refine ⟨fun N ↦ Mf (idx N) N, fun N ↦ Kf (idx N) N, fun N ↦ hMf (idx N) N,
    fun N ↦ Cf (idx N) N, fun N ↦ hIf (idx N) N, ?_, fun δ hδ ↦ ?_⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hP k)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((Cf (idx N) N).blockAvgError_nonneg _ _ _)]
    exact (hN₀ N hN).1.trans_lt hk
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    filter_upwards [hP k] with N H; exact hQmono hk.le H.2

end OperationalDefinitions

end Papers.arxiv_2202_11682

end
