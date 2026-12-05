module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03582.ChannelCorrelations
public import Papers.arxiv_2208_03582.FourierChiSquared
public import Papers.arxiv_2208_03582.PowerOptimization

import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.Probability.Independence.Integration

/-!
# Exact Physical Outage Probability and Finite-`M` Characteristic-Function Analysis

This module formalizes the exact physical-layer outage probability definitions, difference-of-norm
reformulations, rate and imperfect-SIC monotonicity properties, and finite-`M` cross-covariance and
characteristic-function non-factorization theorems on `channelMeasure` for the two-user hybrid
reconfigurable intelligent surface (RIS) over-the-air uplink NOMA system of Arslan et al.
(`arXiv:2208.03582v1`) under standard Lean axioms.

## Main declarations

* `rateThresholdToSINR`: maps a target spectral efficiency `r` (bps/Hz) to the SINR threshold
  `2 ^ r - 1`, together with positivity and strict monotonicity.
* `rvG1`, `rvG2`, `rvG2ImperfectSIC`, `sinrOne_lt_iff_rvG1_lt`, `sinrTwo_lt_iff_rvG2_lt`,
  `sinrTwoImperfectSIC_lt_iff_rvG2ImperfectSIC_lt`: difference-of-chi-squared random variables and
  pointwise SINR threshold equivalences when `0 < sys.W0`.
* `outageProbOne`, `outageProbTwo`, `outageProbTwoImperfectSIC`,
  `outageProbOne_eq_measureReal_rvG1_lt`, `outageProbTwo_eq_measureReal_rvG2_lt`,
  `outageProbTwoImperfectSIC_eq_measureReal_rvG2ImperfectSIC_lt`,
  `outageProbOne_monotone`, `outageProbTwo_monotone`, `outageProbTwoImperfectSIC_monotone_rate`,
  `outageProbTwoImperfectSIC_monotone_eps`: exact outage probabilities on `channelMeasure`,
  difference-of-squares measure identities, and monotonicity in target rate and residual SIC factor.
* `covariance_norm_sq_rvC_sum_norm_sq_rvE`, `covariance_norm_sq_add_rvCD_sum_norm_sq_rvE`,
  `cov_eq_zero_of_charFun_sub_eq_mul`, `cov_rel_of_charFun_sub_sub_eq_mul`,
  `not_indepFun_sinrNumOne_ampNoise`, `not_charFun_rvG2_eq_mul_on_channelMeasure`,
  `not_charFun_rvG1_eq_mul_on_channelMeasure_activeOnly`,
  `defaultSystem_not_charFun_rvG2_eq_mul`: exact finite-`M` cross-covariances and refutation of
  exact multiplicative characteristic-function factorization on the physical fading space.

## Source correspondence

Corresponds to `main.tex`, Section III ("Theoretical Outage
Probability Analysis"):
* Outage threshold `OP_k = P(γ_k < 2 ^ r_k - 1)` and Eq.: `rateThresholdToSINR`,
  `rvG1`, `rvG2`, `rvG2ImperfectSIC`, `outageProbOne`, `outageProbTwo`,
  `outageProbTwoImperfectSIC`, `outageProbOne_eq_measureReal_rvG1_lt`,
  `outageProbTwo_eq_measureReal_rvG2_lt`,
  `outageProbTwoImperfectSIC_eq_measureReal_rvG2ImperfectSIC_lt`.
* Section V imperfect-SIC outage scaling: `outageProbTwoImperfectSIC_monotone_eps`.
* Lemma 4 and Eq. finite-`M` physical-channel dependence:
  `not_indepFun_sinrNumOne_ampNoise`, `not_charFun_rvG2_eq_mul_on_channelMeasure`,
  `not_charFun_rvG1_eq_mul_on_channelMeasure_activeOnly`, `defaultSystem_not_charFun_rvG2_eq_mul`.

## Formalization Notes

* In `arXiv:2208.03582v1`, Section III, Eq., the characteristic function of `G` is
  factored as the product of the individual characteristic functions of the signal, interference,
  and amplified-noise terms. On the exact finite-`M` Rayleigh fading probability space
  `channelMeasure M N v`, these terms share the active-RIS-to-BS channel magnitudes `‖hBS m‖` and
  have strictly positive covariance (`covariance_norm_sq_add_rvAB_sum_norm_sq_rvE`,
  `covariance_rvA_sq_norm_sq_rvC`, `covariance_norm_sq_add_rvCD_sum_norm_sq_rvE`), so exact
  multiplicative characteristic-function factorization fails at every finite `M > 0`
  (`not_charFun_rvG2_eq_mul_on_channelMeasure`,
  `not_charFun_rvG1_eq_mul_on_channelMeasure_activeOnly`). The asymptotic CLT Gaussian-surrogate
  model in which Eq. and Eq. hold with equality is formalized in
  `GaussianSurrogateOutage`.
-/

namespace Papers.arxiv_2208_03582

@[expose] public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Target Rate Threshold and Difference-of-Squares Variables -/

/-- Converts a minimum target spectral efficiency `r` (in bps/Hz) into the SINR threshold
`2 ^ r - 1`. -/
def rateThresholdToSINR (r : ℝ) : ℝ :=
  (2 : ℝ) ^ r - 1

/-- Definitional unfolding lemma for `rateThresholdToSINR`. -/
theorem rateThresholdToSINR_def (r : ℝ) :
    rateThresholdToSINR r = (2 : ℝ) ^ r - 1 :=
  rfl

@[simp]
theorem rateThresholdToSINR_zero : rateThresholdToSINR 0 = 0 := by
  simp [rateThresholdToSINR_def]

@[simp]
theorem rateThresholdToSINR_one : rateThresholdToSINR 1 = 1 := by
  norm_num [rateThresholdToSINR_def]

/-- Non-negativity of `rateThresholdToSINR r` for `0 ≤ r`. -/
theorem rateThresholdToSINR_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ rateThresholdToSINR r := by
  rw [rateThresholdToSINR_def, sub_nonneg]
  exact Real.one_le_rpow (by norm_num) hr

/-- Strict positivity of `rateThresholdToSINR r` for `0 < r`. -/
theorem rateThresholdToSINR_pos {r : ℝ} (hr : 0 < r) : 0 < rateThresholdToSINR r := by
  rw [rateThresholdToSINR_def, sub_pos]
  exact Real.one_lt_rpow (by norm_num) hr

/-- Strict monotonicity of `rateThresholdToSINR`. -/
theorem rateThresholdToSINR_strictMono : StrictMono rateThresholdToSINR := by
  intro r₁ r₂ hlt
  rw [rateThresholdToSINR_def, rateThresholdToSINR_def]
  linarith [Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlt]

/-- Difference-of-squares random variable `G_1` for user 1 at SINR threshold `thresh`:
`Pt * ‖A + B‖^2 - Pt * ‖C + D‖^2 * thresh - sigmaZSq * alpha * (∑ m, ‖E_m‖^2) * thresh`. -/
def rvG1 (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) (thresh : ℝ) : ℝ :=
  sys.Pt * ‖(rvA sys.alpha ch : ℂ) + rvB ch‖ ^ 2 -
    sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 * thresh -
    sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2) * thresh

/-- Definitional unfolding lemma for `rvG1`. -/
theorem rvG1_def (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) (thresh : ℝ) :
    rvG1 sys ch thresh =
      sys.Pt * ‖(rvA sys.alpha ch : ℂ) + rvB ch‖ ^ 2 -
        sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 * thresh -
        sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2) * thresh :=
  rfl

/-- Difference-of-squares random variable `G_2` for user 2 under perfect SIC at threshold
`thresh`: `Pt * ‖C + D‖^2 - sigmaZSq * alpha * (∑ m, ‖E_m‖^2) * thresh`. -/
def rvG2 (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) (thresh : ℝ) : ℝ :=
  sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 -
    sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2) * thresh

/-- Definitional unfolding lemma for `rvG2`. -/
theorem rvG2_def (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N) (thresh : ℝ) :
    rvG2 sys ch thresh =
      sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 -
        sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2) * thresh :=
  rfl

/-- Difference-of-squares random variable for user 2 under imperfect SIC (`eps`) at threshold
`thresh`. -/
def rvG2ImperfectSIC (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N)
    (eps thresh : ℝ) : ℝ :=
  sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 -
    eps * sys.Pt * ‖(rvA sys.alpha ch : ℂ) + rvB ch‖ ^ 2 * thresh -
    sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2) * thresh

/-- Definitional unfolding lemma for `rvG2ImperfectSIC`. -/
theorem rvG2ImperfectSIC_def (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N)
    (eps thresh : ℝ) :
    rvG2ImperfectSIC sys ch eps thresh =
      sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 -
        eps * sys.Pt * ‖(rvA sys.alpha ch : ℂ) + rvB ch‖ ^ 2 * thresh -
        sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2) * thresh :=
  rfl

@[simp]
theorem rvG2ImperfectSIC_zero (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N)
    (thresh : ℝ) :
    rvG2ImperfectSIC sys ch 0 thresh = rvG2 sys ch thresh := by
  simp [rvG2ImperfectSIC_def, rvG2_def]

/-- Pointwise outage event equivalence for user 1 (`0 < sys.W0`):
`sinrOne sys ch < thresh ↔ rvG1 sys ch thresh < sys.W0 * thresh`. -/
theorem sinrOne_lt_iff_rvG1_lt (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N)
    (hW0 : 0 < sys.W0) (thresh : ℝ) :
    sinrOne sys ch < thresh ↔ rvG1 sys ch thresh < sys.W0 * thresh := by
  rw [sinrOne_eq_rv, rvG1_def]
  have hden : 0 < sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 +
      sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 + sys.W0 := by
    have h1 : 0 ≤ sys.Pt * ‖rvC sys.alpha ch + (rvD ch : ℂ)‖ ^ 2 :=
      mul_nonneg sys.hPt (sq_nonneg _)
    have h2 : 0 ≤ sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 :=
      mul_nonneg (mul_nonneg sys.hSigmaZSq sys.hAlpha) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Pointwise outage event equivalence for user 2 under perfect SIC (`0 < sys.W0`):
`sinrTwo sys ch < thresh ↔ rvG2 sys ch thresh < sys.W0 * thresh`. -/
theorem sinrTwo_lt_iff_rvG2_lt (sys : HybridRISSystem) (ch : ChannelRealization sys.M sys.N)
    (hW0 : 0 < sys.W0) (thresh : ℝ) :
    sinrTwo sys ch < thresh ↔ rvG2 sys ch thresh < sys.W0 * thresh := by
  rw [sinrTwo_eq_rv, rvG2_def]
  have hden : 0 < sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 + sys.W0 := by
    have h2 : 0 ≤ sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 :=
      mul_nonneg (mul_nonneg sys.hSigmaZSq sys.hAlpha) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-- Pointwise outage event equivalence for user 2 under imperfect SIC (`0 ≤ eps`, `0 < sys.W0`):
`sinrTwoImperfectSIC sys ch eps < thresh ↔ rvG2ImperfectSIC sys ch eps thresh < sys.W0 * thresh`. -/
theorem sinrTwoImperfectSIC_lt_iff_rvG2ImperfectSIC_lt (sys : HybridRISSystem)
    (ch : ChannelRealization sys.M sys.N) {eps : ℝ} (heps : 0 ≤ eps) (hW0 : 0 < sys.W0)
    (thresh : ℝ) :
    sinrTwoImperfectSIC sys ch eps < thresh ↔
      rvG2ImperfectSIC sys ch eps thresh < sys.W0 * thresh := by
  rw [sinrTwoImperfectSIC_eq_rv, rvG2ImperfectSIC_def]
  have hden : 0 < eps * sys.Pt * ‖(rvA sys.alpha ch : ℂ) + rvB ch‖ ^ 2 +
      sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 + sys.W0 := by
    have h1 : 0 ≤ eps * sys.Pt * ‖(rvA sys.alpha ch : ℂ) + rvB ch‖ ^ 2 :=
      mul_nonneg (mul_nonneg heps sys.hPt) (sq_nonneg _)
    have h2 : 0 ≤ sys.sigmaZSq * sys.alpha * ∑ m : Fin sys.M, ‖rvE ch m‖ ^ 2 :=
      mul_nonneg (mul_nonneg sys.hSigmaZSq sys.hAlpha) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  rw [div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

/-! ### Exact Physical Outage Probabilities on `channelMeasure` -/

/-- Exact outage probability `P(sinrOne < 2 ^ r1 - 1)` of user 1 on `channelMeasure sys.M sys.N v`.
-/
def outageProbOne (sys : HybridRISSystem) (v : ChannelVariances) (r1 : ℝ) : ℝ :=
  (channelMeasure sys.M sys.N v).real
    {ω | sinrOne sys (toChannelRealization ω) < rateThresholdToSINR r1}

/-- Definitional unfolding lemma for `outageProbOne`. -/
theorem outageProbOne_def (sys : HybridRISSystem) (v : ChannelVariances) (r1 : ℝ) :
    outageProbOne sys v r1 =
      (channelMeasure sys.M sys.N v).real
        {ω | sinrOne sys (toChannelRealization ω) < rateThresholdToSINR r1} :=
  rfl

/-- Exact outage probability `P(sinrTwo < 2 ^ r2 - 1)` of user 2 under perfect SIC on
`channelMeasure sys.M sys.N v`. -/
def outageProbTwo (sys : HybridRISSystem) (v : ChannelVariances) (r2 : ℝ) : ℝ :=
  (channelMeasure sys.M sys.N v).real
    {ω | sinrTwo sys (toChannelRealization ω) < rateThresholdToSINR r2}

/-- Definitional unfolding lemma for `outageProbTwo`. -/
theorem outageProbTwo_def (sys : HybridRISSystem) (v : ChannelVariances) (r2 : ℝ) :
    outageProbTwo sys v r2 =
      (channelMeasure sys.M sys.N v).real
        {ω | sinrTwo sys (toChannelRealization ω) < rateThresholdToSINR r2} :=
  rfl

/-- Exact outage probability `P(sinrTwoImperfectSIC < 2 ^ r2 - 1)` of user 2 under imperfect SIC
(`eps`) on `channelMeasure sys.M sys.N v`. -/
def outageProbTwoImperfectSIC (sys : HybridRISSystem) (v : ChannelVariances) (eps r2 : ℝ) : ℝ :=
  (channelMeasure sys.M sys.N v).real
    {ω | sinrTwoImperfectSIC sys (toChannelRealization ω) eps < rateThresholdToSINR r2}

/-- Definitional unfolding lemma for `outageProbTwoImperfectSIC`. -/
theorem outageProbTwoImperfectSIC_def (sys : HybridRISSystem) (v : ChannelVariances)
    (eps r2 : ℝ) :
    outageProbTwoImperfectSIC sys v eps r2 =
      (channelMeasure sys.M sys.N v).real
        {ω | sinrTwoImperfectSIC sys (toChannelRealization ω) eps < rateThresholdToSINR r2} :=
  rfl

@[simp]
theorem outageProbTwoImperfectSIC_zero (sys : HybridRISSystem) (v : ChannelVariances) (r2 : ℝ) :
    outageProbTwoImperfectSIC sys v 0 r2 = outageProbTwo sys v r2 := by
  simp [outageProbTwoImperfectSIC_def, outageProbTwo_def]

/-- `outageProbOne` lies in `[0, 1]`. -/
theorem outageProbOne_mem_Icc (sys : HybridRISSystem) (v : ChannelVariances) (r1 : ℝ) :
    outageProbOne sys v r1 ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans (by simp)⟩

/-- `outageProbTwo` lies in `[0, 1]`. -/
theorem outageProbTwo_mem_Icc (sys : HybridRISSystem) (v : ChannelVariances) (r2 : ℝ) :
    outageProbTwo sys v r2 ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans (by simp)⟩

/-- `outageProbTwoImperfectSIC` lies in `[0, 1]`. -/
theorem outageProbTwoImperfectSIC_mem_Icc (sys : HybridRISSystem) (v : ChannelVariances)
    (eps r2 : ℝ) :
    outageProbTwoImperfectSIC sys v eps r2 ∈ Set.Icc 0 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans (by simp)⟩

/-- At zero target rate (`r1 = 0`), `outageProbOne` is zero since `sinrOne ≥ 0`. -/
@[simp]
theorem outageProbOne_zero (sys : HybridRISSystem) (v : ChannelVariances) :
    outageProbOne sys v 0 = 0 := by
  rw [outageProbOne_def, rateThresholdToSINR_zero]
  have hemp : {ω : ChannelOmega sys.M sys.N |
      sinrOne sys (toChannelRealization ω) < 0} = ∅ := by
    ext ω; simp [not_lt_of_ge (sinrOne_nonneg sys (toChannelRealization ω))]
  simp [hemp]

/-- Difference-of-squares outage probability reformulation for user 1 (`0 < sys.W0`). -/
theorem outageProbOne_eq_measureReal_rvG1_lt (sys : HybridRISSystem) (v : ChannelVariances)
    (hW0 : 0 < sys.W0) (r1 : ℝ) :
    outageProbOne sys v r1 =
      (channelMeasure sys.M sys.N v).real
        {ω | rvG1 sys (toChannelRealization ω) (rateThresholdToSINR r1) <
          sys.W0 * rateThresholdToSINR r1} := by
  rw [outageProbOne_def]
  congr 1
  ext ω
  exact sinrOne_lt_iff_rvG1_lt sys (toChannelRealization ω) hW0 (rateThresholdToSINR r1)

/-- Difference-of-squares outage probability reformulation for user 2 under perfect SIC
(`0 < sys.W0`). -/
theorem outageProbTwo_eq_measureReal_rvG2_lt (sys : HybridRISSystem) (v : ChannelVariances)
    (hW0 : 0 < sys.W0) (r2 : ℝ) :
    outageProbTwo sys v r2 =
      (channelMeasure sys.M sys.N v).real
        {ω | rvG2 sys (toChannelRealization ω) (rateThresholdToSINR r2) <
          sys.W0 * rateThresholdToSINR r2} := by
  rw [outageProbTwo_def]
  congr 1
  ext ω
  exact sinrTwo_lt_iff_rvG2_lt sys (toChannelRealization ω) hW0 (rateThresholdToSINR r2)

/-- Difference-of-squares outage probability reformulation for user 2 under imperfect SIC
(`0 ≤ eps`, `0 < sys.W0`). -/
theorem outageProbTwoImperfectSIC_eq_measureReal_rvG2ImperfectSIC_lt (sys : HybridRISSystem)
    (v : ChannelVariances) {eps : ℝ} (heps : 0 ≤ eps) (hW0 : 0 < sys.W0) (r2 : ℝ) :
    outageProbTwoImperfectSIC sys v eps r2 =
      (channelMeasure sys.M sys.N v).real
        {ω | rvG2ImperfectSIC sys (toChannelRealization ω) eps (rateThresholdToSINR r2) <
          sys.W0 * rateThresholdToSINR r2} := by
  rw [outageProbTwoImperfectSIC_def]
  congr 1
  ext ω
  exact sinrTwoImperfectSIC_lt_iff_rvG2ImperfectSIC_lt sys (toChannelRealization ω) heps hW0
    (rateThresholdToSINR r2)

/-- Monotonicity of `outageProbOne` in the target rate `r1`. -/
theorem outageProbOne_monotone (sys : HybridRISSystem) (v : ChannelVariances) :
    Monotone (outageProbOne sys v) := by
  intro r₁ r₂ hle
  rw [outageProbOne_def, outageProbOne_def]
  refine measureReal_mono fun ω hω ↦ ?_
  exact lt_of_lt_of_le hω (rateThresholdToSINR_strictMono.monotone hle)

/-- Monotonicity of `outageProbTwo` in the target rate `r2`. -/
theorem outageProbTwo_monotone (sys : HybridRISSystem) (v : ChannelVariances) :
    Monotone (outageProbTwo sys v) := by
  intro r₁ r₂ hle
  rw [outageProbTwo_def, outageProbTwo_def]
  refine measureReal_mono fun ω hω ↦ ?_
  exact lt_of_lt_of_le hω (rateThresholdToSINR_strictMono.monotone hle)

/-- Monotonicity of `outageProbTwoImperfectSIC` in the target rate `r2`. -/
theorem outageProbTwoImperfectSIC_monotone_rate (sys : HybridRISSystem) (v : ChannelVariances)
    (eps : ℝ) :
    Monotone (outageProbTwoImperfectSIC sys v eps) := by
  intro r₁ r₂ hle
  rw [outageProbTwoImperfectSIC_def, outageProbTwoImperfectSIC_def]
  refine measureReal_mono fun ω hω ↦ ?_
  exact lt_of_lt_of_le hω (rateThresholdToSINR_strictMono.monotone hle)

/-- Monotonicity of `outageProbTwoImperfectSIC` in the residual SIC factor `eps ≥ 0` (`0 < sys.W0`).
-/
theorem outageProbTwoImperfectSIC_monotone_eps (sys : HybridRISSystem) (v : ChannelVariances)
    (hW0 : 0 < sys.W0) (r2 : ℝ) :
    MonotoneOn (fun eps ↦ outageProbTwoImperfectSIC sys v eps r2) {eps : ℝ | 0 ≤ eps} := by
  intro eps₁ heps₁ eps₂ heps₂ hle
  simp only [Set.mem_ofPred_eq] at heps₁ heps₂
  dsimp only
  rw [outageProbTwoImperfectSIC_def, outageProbTwoImperfectSIC_def]
  refine measureReal_mono fun ω hω ↦ ?_
  have hle_sinr : sinrTwoImperfectSIC sys (toChannelRealization ω) eps₂ ≤
      sinrTwoImperfectSIC sys (toChannelRealization ω) eps₁ := by
    rw [sinrTwoImperfectSIC_def, sinrTwoImperfectSIC_def]
    set ch := toChannelRealization ω
    have hnoise : 0 < totalEffectiveNoisePower sys ch := by
      rw [totalEffectiveNoisePower_def]
      have hact : 0 ≤ sys.sigmaZSq * sys.alpha *
          ∑ m : Fin sys.M, ‖coherentActiveTheta ch m * ch.hBS m‖ ^ 2 :=
        mul_nonneg (mul_nonneg sys.hSigmaZSq sys.hAlpha) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have hden1 : 0 < eps₁ * sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2 +
        totalEffectiveNoisePower sys ch :=
      add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg heps₁ sys.hPt) (sq_nonneg _)) hnoise
    have hnum : 0 ≤ sys.Pt * ‖coherentUserTwoChannel sys ch‖ ^ 2 :=
      mul_nonneg sys.hPt (sq_nonneg _)
    refine div_le_div_of_nonneg_left hnum hden1 ?_
    have hm : eps₁ * (sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2) ≤
        eps₂ * (sys.Pt * ‖coherentUserOneChannel sys ch‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hle (mul_nonneg sys.hPt (sq_nonneg _))
    linarith
  exact lt_of_le_of_lt hle_sinr hω

/-! ### Finite-`M` Cross-Covariances and Characteristic-Function Non-Factorization -/

private lemma variance_sum_norm_sq_hBS (M N : ℕ) (v : ChannelVariances) :
    Var[fun ω : ChannelOmega M N ↦ ∑ k : Fin M, ‖ω (.hBS k)‖ ^ 2;
      channelMeasure M N v] = M * v.sigmaSqHBS ^ 2 := by
  let P := channelMeasure M N v
  let Y2 : Fin M → ChannelOmega M N → ℝ := fun k ω ↦ ‖ω (.hBS k)‖ ^ 2
  have hLp : ∀ k : Fin M, MemLp (Y2 k) 2 P := fun k ↦
    memLp_pow_of_forall (fun q hq ↦ (memLp_coord v (.hBS k) q hq).norm) 2 2 (by simp)
  change Var[fun ω ↦ ∑ k : Fin M, Y2 k ω; P] = _
  rw [variance_fun_sum hLp]
  have hrow : ∀ k₁ : Fin M, (∑ k₂ : Fin M, cov[Y2 k₁, Y2 k₂; P]) = v.sigmaSqHBS ^ 2 := by
    intro k₁
    rw [Finset.sum_eq_single k₁]
    · rw [covariance_self (hLp k₁).aemeasurable, variance_eq_sub (hLp k₁)]
      have hLaw := hasLaw_coord_channelMeasure M N v (.hBS k₁)
      have hsq : Y2 k₁ ^ 2 = fun ω : ChannelOmega M N ↦ ‖ω (.hBS k₁)‖ ^ 4 := by
        ext ω; simp only [Pi.pow_apply, Y2]; ring
      rw [hsq, integral_norm_pow_four_of_hasLaw_complexGaussianLaw hLaw v.hHBS,
        integral_norm_sq_of_hasLaw_complexGaussianLaw hLaw v.hHBS]
      simp only [ChannelVariances.coordVariance_hBS]; ring
    · intro k₂ _ hne
      have hInd : IndepFun (Y2 k₁) (Y2 k₂) P :=
        (indepFun_coord_channelMeasure M N v (by simp [hne.symm])).comp
          (continuous_norm.measurable.pow_const 2) (continuous_norm.measurable.pow_const 2)
      exact hInd.covariance_eq_zero (hLp k₁) (hLp k₂)
    · simp
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact finite-`M` cross-covariance between `‖C‖^2` and `∑ m, ‖E_m‖^2` (`0 ≤ alpha`). -/
theorem covariance_norm_sq_rvC_sum_norm_sq_rvE (M N : ℕ) (v : ChannelVariances)
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    cov[fun ω ↦ ‖rvC alpha (toChannelRealization ω)‖ ^ 2,
      fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2;
      channelMeasure M N v] =
      alpha * M * v.sigmaSqH2 * v.sigmaSqHBS ^ 2 := by
  let P := channelMeasure M N v
  let C : ChannelOmega M N → ℂ := fun ω ↦ rvC alpha (toChannelRealization ω)
  let Z : Fin M → ChannelOmega M N → ℂ :=
    fun k ω ↦ (Real.sqrt alpha : ℂ) * (coherentActiveTheta (toChannelRealization ω) k * ω (.hBS k))
  let SYY : ChannelOmega M N → ℝ := fun ω ↦ ∑ k : Fin M, ‖ω (.hBS k)‖ ^ 2
  have hC_Lp : ∀ p, p ≠ ⊤ → MemLp C p P := memLp_rvC M N v alpha
  have hC2_Lp : MemLp (fun ω ↦ ‖C ω‖ ^ 2) 2 P :=
    memLp_pow_of_forall (fun q hq ↦ (hC_Lp q hq).norm) 2 2 (by simp)
  have hSYY_Lp : ∀ p, p ≠ ⊤ → MemLp SYY p P := fun p hp ↦ by
    have hpt : SYY = ∑ k : Fin M, fun ω : ChannelOmega M N ↦ ‖ω (.hBS k)‖ ^ 2 := by
      ext ω; simp [SYY]
    rw [hpt]
    exact memLp_finsetSum' Finset.univ fun k _ ↦
      memLp_pow_of_forall (fun q hq ↦ (memLp_coord v (.hBS k) q hq).norm) 2 p hp
  have hZ_Lp : ∀ k p, p ≠ ⊤ → MemLp (Z k) p P := fun k p hp ↦
    (memLp_of_hasLaw_complexGaussianLaw (hasLaw_rvE M N v k) p hp).const_mul _
  have hProd_eq : ∫ ω, ‖C ω‖ ^ 2 * SYY ω ∂P = alpha * v.sigmaSqH2 * ∫ ω, SYY ω ^ 2 ∂P := by
    let term : Fin M → Fin M → ChannelOmega M N → ℂ := fun k₁ k₂ ω ↦
      ω (.h2 k₁) * (starRingEnd ℂ (ω (.h2 k₂)) *
        (((SYY ω : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₂ ω))))
    have hpt : (fun ω ↦ ((‖C ω‖ ^ 2 * SYY ω : ℝ) : ℂ)) =
        fun ω ↦ ∑ k₁ : Fin M, ∑ k₂ : Fin M, term k₁ k₂ ω := by
      ext ω
      have hnormC : ((‖C ω‖ ^ 2 : ℝ) : ℂ) = C ω * starRingEnd ℂ (C ω) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have hC_sum : C ω = ∑ k : Fin M, ω (.h2 k) * Z k ω := by
        dsimp only [C]; rw [rvC_def, activeCascadeSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Z, toChannelRealization_h2, toChannelRealization_hBS]; ring
      rw [Complex.ofReal_mul, hnormC, hC_sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp only [term, map_mul]; ring
    have hrest_Lp : ∀ k₁ k₂ p, p ≠ ⊤ →
        MemLp (fun ω ↦ starRingEnd ℂ (ω (.h2 k₂)) *
          (((SYY ω : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₂ ω)))) p P :=
      fun k₁ k₂ ↦ memLp_fun_mul_of_forall (fun q hq ↦ memLp_conj (memLp_coord v (.h2 k₂) q hq))
        (memLp_fun_mul_of_forall (fun q hq ↦ memLp_ofReal (hSYY_Lp q hq))
          (memLp_fun_mul_of_forall (hZ_Lp k₁) (fun q hq ↦ memLp_conj (hZ_Lp k₂ q hq))))
    have hint_term : ∀ k₁ k₂ : Fin M, Integrable (term k₁ k₂) P := fun k₁ k₂ ↦
      (memLp_coord v (.h2 k₁) 2 (by simp)).integrable_mul (hrest_Lp k₁ k₂ 2 (by simp))
    have hSYY_meas : Measurable SYY := by simp only [SYY]; fun_prop
    have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ by
      simp only [Z, coherentActiveTheta_def, toChannelRealization_h1, toChannelRealization_hBS]
      fun_prop
    have hcomplex : ∫ ω, ((‖C ω‖ ^ 2 * SYY ω : ℝ) : ℂ) ∂P =
        ((alpha * v.sigmaSqH2 * ∫ ω, SYY ω ^ 2 ∂P : ℝ) : ℂ) := by
      rw [hpt, integral_finsetSum _ fun k₁ _ ↦
        integrable_finsetSum _ fun k₂ _ ↦ hint_term k₁ k₂]
      simp_rw [integral_finsetSum _ fun k₂ _ ↦ hint_term _ k₂]
      have hrow : ∀ k₁ : Fin M,
          (∑ k₂ : Fin M, ∫ ω, term k₁ k₂ ω ∂P) =
            ((alpha * v.sigmaSqH2 * ∫ ω, SYY ω * ‖ω (.hBS k₁)‖ ^ 2 ∂P : ℝ) : ℂ) := by
        intro k₁; rw [Finset.sum_eq_single k₁]
        · have hpt1 : term k₁ k₁ =
              fun ω ↦ ((‖ω (.h2 k₁)‖ ^ 2 * (alpha * (SYY ω * ‖ω (.hBS k₁)‖ ^ 2)) : ℝ) : ℂ) := by
            ext ω; dsimp only [term]
            have h1 : ω (.h2 k₁) * starRingEnd ℂ (ω (.h2 k₁)) = ((‖ω (.h2 k₁)‖ : ℂ) ^ 2) :=
              Complex.mul_conj' _
            have h2 : Z k₁ ω * starRingEnd ℂ (Z k₁ ω) =
                (alpha : ℂ) * ((‖ω (.hBS k₁)‖ : ℂ) ^ 2) := by
              dsimp only [Z]
              rw [Complex.mul_conj', norm_mul, norm_mul, coherentActiveTheta_def,
                norm_coherentPhase, one_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (Real.sqrt_nonneg alpha), ← Complex.ofReal_pow, mul_pow,
                Real.sq_sqrt halpha, Complex.ofReal_mul, Complex.ofReal_pow]
            calc ω (.h2 k₁) * (starRingEnd ℂ (ω (.h2 k₁)) *
                  (((SYY ω : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₁ ω))))
              _ = (ω (.h2 k₁) * starRingEnd ℂ (ω (.h2 k₁))) *
                    (((SYY ω : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₁ ω))) := by ring
              _ = ((‖ω (.h2 k₁)‖ : ℂ) ^ 2) *
                    (((SYY ω : ℝ) : ℂ) * ((alpha : ℂ) * ((‖ω (.hBS k₁)‖ : ℂ) ^ 2))) := by
                  rw [h1, h2]
              _ = ((‖ω (.h2 k₁)‖ ^ 2 * (alpha * (SYY ω * ‖ω (.hBS k₁)‖ ^ 2)) : ℝ) : ℂ) := by
                  push_cast; ring
          let SA : Set (ChannelIndex M N) := {idx | ∃ m, idx = .h1 m ∨ idx = .hBS m}
          have hdisj : Disjoint ({.h2 k₁} : Set (ChannelIndex M N)) SA := by
            rw [Set.disjoint_left]; rintro x rfl ⟨m, h | h⟩ <;> cases h
          have hInd : IndepFun (fun ω ↦ ‖ω (.h2 k₁)‖ ^ 2)
              (fun ω ↦ alpha * (SYY ω * ‖ω (.hBS k₁)‖ ^ 2)) P :=
            indepFun_of_support v {.h2 k₁} SA hdisj (by fun_prop) (by fun_prop)
              (fun _ _ h ↦ by rw [h _ (by simp)])
              (fun ω₁ ω₂ h ↦ by
                have hS : SYY ω₁ = SYY ω₂ := Finset.sum_congr rfl fun m _ ↦ by
                  rw [h _ ⟨m, Or.inr rfl⟩]
                rw [hS, h _ ⟨k₁, Or.inr rfl⟩])
          have hY_Lp : ∀ p, p ≠ ⊤ → MemLp (fun ω : ChannelOmega M N ↦ ‖ω (.hBS k₁)‖ ^ 2) p P :=
            memLp_pow_of_forall (fun q hq ↦ (memLp_coord v (.hBS k₁) q hq).norm) 2
          have hrest_aesm :
              AEStronglyMeasurable (fun ω ↦ alpha * (SYY ω * ‖ω (.hBS k₁)‖ ^ 2)) P :=
            ((memLp_fun_mul_of_forall hSYY_Lp hY_Lp 1 (by simp)).const_mul
              alpha).aestronglyMeasurable
          rw [hpt1, integral_complex_ofReal,
            hInd.integral_fun_mul_eq_mul_integral
              (memLp_pow_of_forall (fun q hq ↦ (memLp_coord v (.h2 k₁) q hq).norm) 2 1
                (by simp)).aestronglyMeasurable hrest_aesm,
            integral_norm_sq_of_hasLaw_complexGaussianLaw
              (hasLaw_coord_channelMeasure M N v (.h2 k₁)) v.hH2,
            integral_const_mul]
          simp only [ChannelVariances.coordVariance_h2]
          push_cast; ring
        · intro k₂ _ hne
          let T : Set (ChannelIndex M N) :=
            {idx | idx = .h2 k₂ ∨ ∃ m, idx = .h1 m ∨ idx = .hBS m}
          have hdisj : Disjoint ({.h2 k₁} : Set (ChannelIndex M N)) T := by
            rw [Set.disjoint_left]; rintro x rfl (h | ⟨m, h | h⟩)
            · exact hne (ChannelIndex.h2.inj h).symm
            · cases h
            · cases h
          have hInd : IndepFun (fun ω ↦ ω (.h2 k₁))
              (fun ω ↦ starRingEnd ℂ (ω (.h2 k₂)) *
                (((SYY ω : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₂ ω)))) P :=
            indepFun_of_support v {.h2 k₁} T hdisj (by fun_prop) (by fun_prop)
              (fun _ _ h ↦ h _ (by simp))
              (fun ω₁ ω₂ h ↦ by
                have hS : SYY ω₁ = SYY ω₂ := Finset.sum_congr rfl fun m _ ↦ by
                  rw [h _ (Or.inr ⟨m, Or.inr rfl⟩)]
                have hZ : ∀ k, Z k ω₁ = Z k ω₂ := fun k ↦ by
                  simp only [Z, coherentActiveTheta_def, toChannelRealization_h1,
                    toChannelRealization_hBS]
                  rw [h _ (Or.inr ⟨k, Or.inl rfl⟩), h _ (Or.inr ⟨k, Or.inr rfl⟩)]
                rw [h _ (Or.inl rfl), hS, hZ k₁, hZ k₂])
          rw [hInd.integral_fun_mul_eq_mul_integral
            (memLp_coord v (.h2 k₁) 1 (by simp)).aestronglyMeasurable
            (hrest_Lp k₁ k₂ 1 (by simp)).aestronglyMeasurable,
            integral_of_hasLaw_complexGaussianLaw (hasLaw_coord_channelMeasure M N v (.h2 k₁)),
            zero_mul]
        · simp
      have hsum_row : (∑ k₁ : Fin M, ∑ k₂ : Fin M, ∫ ω, term k₁ k₂ ω ∂P) =
          ∑ k₁ : Fin M, ((alpha * v.sigmaSqH2 * ∫ ω, SYY ω * ‖ω (.hBS k₁)‖ ^ 2 ∂P : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun k₁ _ ↦ hrow k₁
      rw [hsum_row, ← Complex.ofReal_sum]
      congr 1
      have hSYY2 : (fun ω ↦ SYY ω ^ 2) = fun ω ↦ ∑ k₁ : Fin M, SYY ω * ‖ω (.hBS k₁)‖ ^ 2 := by
        ext ω; rw [sq, Finset.mul_sum]
      rw [← Finset.mul_sum, hSYY2]
      congr 1
      exact (integral_finsetSum _ fun k₁ _ ↦
        (hSYY_Lp 2 (by simp)).integrable_mul
          (memLp_pow_of_forall (fun q hq ↦ (memLp_coord v (.hBS k₁) q hq).norm) 2 2
            (by simp))).symm
    have hre := congrArg Complex.re hcomplex
    rw [integral_complex_ofReal] at hre; simpa using hre
  have hSE_eq : (fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2) = SYY := by
    ext ω; simp [SYY]
  have hSYY_mean : ∫ ω, SYY ω ∂P = M * v.sigmaSqHBS := by
    rw [← hSE_eq, integral_sum_norm_sq_rvE]
  rw [hSE_eq, covariance_eq_sub hC2_Lp (hSYY_Lp 2 (by simp))]
  simp only [Pi.mul_apply]
  change ∫ ω, ‖C ω‖ ^ 2 * SYY ω ∂P - (∫ ω, ‖C ω‖ ^ 2 ∂P) * ∫ ω, SYY ω ∂P = _
  rw [hProd_eq, integral_norm_sq_rvC M N v halpha]
  have hvar := variance_eq_sub (hSYY_Lp 2 (by simp))
  change Var[SYY; P] = ∫ ω, SYY ω ^ 2 ∂P - (∫ ω, SYY ω ∂P) ^ 2 at hvar
  calc alpha * v.sigmaSqH2 * ∫ ω, SYY ω ^ 2 ∂P -
      (alpha * M * v.sigmaSqH2 * v.sigmaSqHBS) * ∫ ω, SYY ω ∂P
    _ = alpha * v.sigmaSqH2 * (∫ ω, SYY ω ^ 2 ∂P - (∫ ω, SYY ω ∂P) ^ 2) := by
        rw [hSYY_mean]; ring
    _ = alpha * v.sigmaSqH2 * Var[SYY; P] := by rw [← hvar]
    _ = alpha * M * v.sigmaSqH2 * v.sigmaSqHBS ^ 2 := by
        dsimp only [SYY, P]; rw [variance_sum_norm_sq_hBS]; ring

/-- Exact finite-`M` cross-covariance between `‖C + (D : ℂ)‖^2` and `∑ m, ‖E_m‖^2` (`0 ≤ alpha`).
-/
theorem covariance_norm_sq_add_rvCD_sum_norm_sq_rvE (M N : ℕ) (v : ChannelVariances)
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    cov[fun ω ↦ ‖rvC alpha (toChannelRealization ω) +
        (rvD (toChannelRealization ω) : ℂ)‖ ^ 2,
      fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2;
      channelMeasure M N v] =
      alpha * M * v.sigmaSqH2 * v.sigmaSqHBS ^ 2 := by
  let P := channelMeasure M N v
  let C : ChannelOmega M N → ℂ := fun ω ↦ rvC alpha (toChannelRealization ω)
  let D : ChannelOmega M N → ℝ := fun ω ↦ rvD (toChannelRealization ω)
  let SE : ChannelOmega M N → ℝ := fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2
  have hC_Lp : ∀ p, p ≠ ⊤ → MemLp C p P := memLp_rvC M N v alpha
  have hCre_Lp : ∀ p, p ≠ ⊤ → MemLp (fun ω ↦ (C ω).re) p P :=
    fun p hp ↦ (hC_Lp p hp).continuousLinearMap_comp Complex.reCLM
  have hD_Lp : ∀ p, p ≠ ⊤ → MemLp D p P := memLp_rvD M N v
  have hSE_Lp : ∀ p, p ≠ ⊤ → MemLp SE p P := memLp_sum_norm_sq_rvE M N v
  have hC2_Lp : MemLp (fun ω ↦ ‖C ω‖ ^ 2) 2 P :=
    memLp_pow_of_forall (fun q hq ↦ (hC_Lp q hq).norm) 2 2 (by simp)
  have hCD_Lp : MemLp (fun ω ↦ 2 * ((C ω).re * D ω)) 2 P :=
    (memLp_fun_mul_of_forall hCre_Lp hD_Lp 2 (by simp)).const_mul 2
  have hD2_Lp : MemLp (fun ω ↦ D ω ^ 2) 2 P := memLp_pow_of_forall hD_Lp 2 2 (by simp)
  have hnorm : (fun ω ↦ ‖C ω + (D ω : ℂ)‖ ^ 2) =
      ((fun ω ↦ ‖C ω‖ ^ 2) + fun ω ↦ 2 * ((C ω).re * D ω)) + fun ω ↦ D ω ^ 2 := by
    ext ω; rw [Pi.add_apply, Pi.add_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]; ring
  rw [hnorm, covariance_add_left (hC2_Lp.add hCD_Lp) hD2_Lp (hSE_Lp 2 (by simp)),
    covariance_add_left hC2_Lp hCD_Lp (hSE_Lp 2 (by simp))]
  let SD : Set (ChannelIndex M N) := {idx | ∃ n, idx = .g2 n ∨ idx = .gBS n}
  let SC : Set (ChannelIndex M N) := {idx | ∃ m, idx = .h1 m ∨ idx = .h2 m ∨ idx = .hBS m}
  have hdisj : Disjoint SD SC := by
    rw [Set.disjoint_left]; rintro x ⟨n, rfl | rfl⟩ ⟨m, h | h | h⟩ <;> cases h
  have hD_meas : Measurable D := measurable_rvD_omega
  have hCSE_meas : Measurable (fun ω ↦ (C ω, SE ω)) := by
    refine Measurable.prodMk (measurable_rvC_omega alpha) ?_
    simp only [SE, norm_rvE_eq_norm_hBS, toChannelRealization_hBS]; fun_prop
  have hIndD_CSE : IndepFun D (fun ω ↦ (C ω, SE ω)) P :=
    indepFun_of_support v SD SC hdisj hD_meas hCSE_meas
      (fun ω₁ ω₂ h ↦ by
        simp only [D, rvD_def, toChannelRealization_g2, toChannelRealization_gBS]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [h _ ⟨n, Or.inl rfl⟩, h _ ⟨n, Or.inr rfl⟩])
      (fun ω₁ ω₂ h ↦ by
        simp only [C, SE, rvC_def, activeCascadeSum_def, coherentActiveTheta_def,
          norm_rvE_eq_norm_hBS, toChannelRealization_h1, toChannelRealization_h2,
          toChannelRealization_hBS]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [h _ ⟨m, Or.inl rfl⟩, h _ ⟨m, Or.inr (Or.inl rfl)⟩, h _ ⟨m, Or.inr (Or.inr rfl)⟩]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [h _ ⟨m, Or.inr (Or.inr rfl)⟩])
  have hCovD2 : cov[fun ω ↦ D ω ^ 2, SE; P] = 0 :=
    (hIndD_CSE.comp (measurable_id.pow_const 2) measurable_snd).covariance_eq_zero
      hD2_Lp (hSE_Lp 2 (by simp))
  have hMeanCSE : ∫ ω, (C ω).re * SE ω ∂P = 0 := by
    have hCSE_C : ∫ ω, C ω * (SE ω : ℂ) ∂P = 0 := by
      let W : Fin M → ChannelOmega M N → ℂ := fun m ω ↦
        (Real.sqrt alpha : ℂ) * coherentActiveTheta (toChannelRealization ω) m *
          ω (.hBS m) * (SE ω : ℂ)
      have hsum : (fun ω ↦ C ω * (SE ω : ℂ)) = fun ω ↦ ∑ m : Fin M, ω (.h2 m) * W m ω := by
        ext ω; simp only [C, W, rvC_def, activeCascadeSum_def, Finset.mul_sum, Finset.sum_mul,
          toChannelRealization_h2, toChannelRealization_hBS]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
      have hW_Lp : ∀ m, MemLp (W m) 2 P := fun m ↦ by
        have heq : W m = fun ω ↦ ((Real.sqrt alpha : ℂ) * rvE (toChannelRealization ω) m) *
            (SE ω : ℂ) := by
          ext ω; simp only [W, rvE_def, toChannelRealization_hBS]; ring
        rw [heq]
        exact memLp_fun_mul_of_forall
          (fun q hq ↦ (memLp_of_hasLaw_complexGaussianLaw (hasLaw_rvE M N v m) q hq).const_mul _)
          (fun q hq ↦ memLp_ofReal (hSE_Lp q hq)) 2 (by simp)
      rw [hsum, integral_finsetSum (f := fun m ω ↦ ω (.h2 m) * W m ω) _ fun m _ ↦
        (memLp_coord v (.h2 m) 2 (by simp)).integrable_mul (hW_Lp m)]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      let SA : Set (ChannelIndex M N) := {idx | ∃ k, idx = .h1 k ∨ idx = .hBS k}
      have hInd : IndepFun (fun ω : ChannelOmega M N ↦ ω (.h2 m)) (W m) P :=
        indepFun_of_support v {.h2 m} SA
          (by rw [Set.disjoint_left]; rintro x rfl ⟨k, h | h⟩ <;> cases h)
          (by fun_prop)
          (by simp only [W, SE, coherentActiveTheta_def, norm_rvE_eq_norm_hBS,
            toChannelRealization_h1, toChannelRealization_hBS]; fun_prop)
          (fun _ _ h ↦ h _ (by simp))
          (fun ω₁ ω₂ h ↦ by
            have hS : SE ω₁ = SE ω₂ := by
              simp only [SE, norm_rvE_eq_norm_hBS, toChannelRealization_hBS]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [h _ ⟨k, Or.inr rfl⟩]
            simp only [W, coherentActiveTheta_def, toChannelRealization_h1,
              toChannelRealization_hBS]
            rw [h _ ⟨m, Or.inl rfl⟩, h _ ⟨m, Or.inr rfl⟩, hS])
      rw [hInd.integral_fun_mul_eq_mul_integral
        (memLp_coord v (.h2 m) 1 (by simp)).aestronglyMeasurable (hW_Lp m).aestronglyMeasurable,
        integral_of_hasLaw_complexGaussianLaw (hasLaw_coord_channelMeasure M N v (.h2 m)), zero_mul]
    have hint : Integrable (fun ω ↦ C ω * (SE ω : ℂ)) P :=
      (hC_Lp 2 (by simp)).integrable_mul (memLp_ofReal (hSE_Lp 2 (by simp)))
    have hpt : (fun ω ↦ Complex.reCLM (C ω * (SE ω : ℂ))) = fun ω ↦ (C ω).re * SE ω := by
      ext ω; simp
    have h := Complex.reCLM.integral_comp_comm hint
    rwa [hpt, hCSE_C, map_zero] at h
  have hCovCD : cov[fun ω ↦ 2 * ((C ω).re * D ω), SE; P] = 0 := by
    rw [covariance_const_mul_left,
      covariance_eq_sub (memLp_fun_mul_of_forall hCre_Lp hD_Lp 2 (by simp)) (hSE_Lp 2 (by simp))]
    have hInd1 : IndepFun D (fun ω ↦ (C ω).re * SE ω) P :=
      hIndD_CSE.comp measurable_id ((Complex.continuous_re.measurable.comp measurable_fst).mul
        measurable_snd)
    have hInd2 : IndepFun (fun ω ↦ (C ω).re) D P :=
      (hIndD_CSE.comp measurable_id (Complex.continuous_re.measurable.comp measurable_fst)).symm
    have hMeanCre : ∫ ω, (C ω).re ∂P = 0 := by
      have h := Complex.reCLM.integral_comp_comm ((hC_Lp 1 (by simp)).integrable le_rfl)
      dsimp only [C] at h; rw [integral_rvC, map_zero] at h; exact h
    have hpt : (fun ω ↦ ((C ω).re * D ω) * SE ω) = fun ω ↦ D ω * ((C ω).re * SE ω) := by
      ext ω; ring
    simp only [Pi.mul_apply]
    rw [hpt,
      hInd1.integral_fun_mul_eq_mul_integral (hD_Lp 1 (by simp)).aestronglyMeasurable
        ((hCre_Lp 2 (by simp)).integrable_mul (hSE_Lp 2 (by simp))).aestronglyMeasurable,
      hInd2.integral_fun_mul_eq_mul_integral (hCre_Lp 1 (by simp)).aestronglyMeasurable
        (hD_Lp 1 (by simp)).aestronglyMeasurable,
      hMeanCSE, hMeanCre]; ring
  rw [covariance_norm_sq_rvC_sum_norm_sq_rvE M N v halpha, hCovCD, hCovD2, add_zero, add_zero]

private lemma variance_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : ℝ → ℝ) 2 μ) (hν : MemLp (id : ℝ → ℝ) 2 ν) :
    Var[(id : ℝ → ℝ); μ ∗ ν] = Var[(id : ℝ → ℝ); μ] + Var[(id : ℝ → ℝ); ν] := by
  rw [Measure.conv, variance_id_map measurable_add.aemeasurable]
  exact variance_add_prod (X := id) (Y := id) hμ hν

private lemma memLp_id_map_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : MemLp X 2 P) : MemLp (id : ℝ → ℝ) 2 (P.map X) :=
  (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX

private lemma isProb_map {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → β} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]; simp⟩

/-- If the characteristic function of `U - V` factors as `charFun U * charFun (-V)` at all
frequencies on a probability space with `U, V ∈ L^2`, then `cov[U, V; P] = 0`. -/
theorem cov_eq_zero_of_charFun_sub_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U V : Ω → ℝ} (hU : MemLp U 2 P) (hV : MemLp V 2 P)
    (hcf : ∀ w : ℝ, charFun (P.map (fun ω ↦ U ω - V ω)) w =
      charFun (P.map U) w * charFun (P.map (fun ω ↦ -V ω)) w) :
    cov[U, V; P] = 0 := by
  have hVn : MemLp (fun ω ↦ -V ω) 2 P := hV.neg
  have hUV : MemLp (fun ω ↦ U ω - V ω) 2 P := hU.sub hV
  let μU : Measure ℝ := P.map U
  let μV : Measure ℝ := P.map (fun ω ↦ -V ω)
  have _ : IsProbabilityMeasure μU := isProb_map hU.aemeasurable
  have _ : IsProbabilityMeasure μV := isProb_map hVn.aemeasurable
  have hmap : P.map (fun ω ↦ U ω - V ω) = μU ∗ μV := by
    apply Measure.ext_of_charFun
    ext w
    rw [hcf w, charFun_conv]
  have hv1 : Var[(id : ℝ → ℝ); P.map (fun ω ↦ U ω - V ω)] =
      Var[U; P] - 2 * cov[U, V; P] + Var[V; P] := by
    rw [variance_id_map hUV.aemeasurable]
    exact variance_fun_sub hU hV
  have hv2 : Var[(id : ℝ → ℝ); μU ∗ μV] = Var[U; P] + Var[V; P] := by
    dsimp only [μU, μV]
    rw [variance_id_conv (memLp_id_map_two hU) (memLp_id_map_two hVn),
      variance_id_map hU.aemeasurable, variance_id_map hVn.aemeasurable, variance_fun_neg]
  rw [hmap, hv2] at hv1
  linarith

/-- If the characteristic function of `T1 - T2 - T3` factors as the product of the marginal
characteristic functions of `T1`, `-T2`, and `-T3` for `L^2` random variables, then
`cov[T1, T2] + cov[T1, T3] - cov[T2, T3] = 0`. -/
theorem cov_rel_of_charFun_sub_sub_eq_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T1 T2 T3 : Ω → ℝ}
    (h1 : MemLp T1 2 P) (h2 : MemLp T2 2 P) (h3 : MemLp T3 2 P)
    (hcf : ∀ w : ℝ, charFun (P.map (fun ω ↦ T1 ω - T2 ω - T3 ω)) w =
      charFun (P.map T1) w * charFun (P.map (fun ω ↦ -T2 ω)) w *
        charFun (P.map (fun ω ↦ -T3 ω)) w) :
    cov[T1, T2; P] + cov[T1, T3; P] - cov[T2, T3; P] = 0 := by
  have h2n : MemLp (fun ω ↦ -T2 ω) 2 P := h2.neg
  have h3n : MemLp (fun ω ↦ -T3 ω) 2 P := h3.neg
  have h123 : MemLp (fun ω ↦ T1 ω - T2 ω - T3 ω) 2 P := (h1.sub h2).sub h3
  let μ1 : Measure ℝ := P.map T1
  let μ2 : Measure ℝ := P.map (fun ω ↦ -T2 ω)
  let μ3 : Measure ℝ := P.map (fun ω ↦ -T3 ω)
  have _ : IsProbabilityMeasure μ1 := isProb_map h1.aemeasurable
  have _ : IsProbabilityMeasure μ2 := isProb_map h2n.aemeasurable
  have _ : IsProbabilityMeasure μ3 := isProb_map h3n.aemeasurable
  have _ : IsProbabilityMeasure (μ1 ∗ μ2) := by
    rw [Measure.conv]
    exact isProb_map measurable_add.aemeasurable
  have h12_Lp : MemLp (id : ℝ → ℝ) 2 (μ1 ∗ μ2) := by
    rw [Measure.conv]
    refine (memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable).mpr ?_
    exact ((memLp_id_map_two h1).comp_measurePreserving measurePreserving_fst).add
      ((memLp_id_map_two h2n).comp_measurePreserving measurePreserving_snd)
  have hmap : P.map (fun ω ↦ T1 ω - T2 ω - T3 ω) = (μ1 ∗ μ2) ∗ μ3 := by
    apply Measure.ext_of_charFun
    ext w
    rw [hcf w, charFun_conv, charFun_conv]
  have hv1 : Var[(id : ℝ → ℝ); P.map (fun ω ↦ T1 ω - T2 ω - T3 ω)] =
      Var[T1; P] - 2 * cov[T1, T2; P] + Var[T2; P] -
        2 * (cov[T1, T3; P] - cov[T2, T3; P]) + Var[T3; P] := by
    rw [variance_id_map h123.aemeasurable]
    change Var[fun ω ↦ (T1 - T2) ω - T3 ω; P] = _
    rw [variance_fun_sub (h1.sub h2) h3, variance_sub h1 h2, covariance_sub_left h1 h2 h3]
  have hv2 : Var[(id : ℝ → ℝ); (μ1 ∗ μ2) ∗ μ3] = Var[T1; P] + Var[T2; P] + Var[T3; P] := by
    dsimp only [μ1, μ2, μ3] at h12_Lp ⊢
    rw [variance_id_conv h12_Lp (memLp_id_map_two h3n),
      variance_id_conv (memLp_id_map_two h1) (memLp_id_map_two h2n),
      variance_id_map h1.aemeasurable, variance_id_map h2n.aemeasurable,
      variance_id_map h3n.aemeasurable, variance_fun_neg, variance_fun_neg]
  rw [hmap, hv2] at hv1
  linarith

/-- Non-independence of the signal power `Pt * ‖(A : ℂ) + B‖^2` and the scaled amplified active-RIS
noise `sigmaZSq * alpha * (∑ m, ‖E_m‖^2) * thresh` on `channelMeasure sys.M sys.N v` at finite
`sys.M > 0`. -/
theorem not_indepFun_sinrNumOne_ampNoise (sys : HybridRISSystem) (v : ChannelVariances)
    (hM : 0 < sys.M) (hPt : 0 < sys.Pt) (hZ : 0 < sys.sigmaZSq) (hAlpha : 0 < sys.alpha)
    {thresh : ℝ} (hthresh : 0 < thresh) (hH1 : 0 < v.sigmaSqH1) (hHBS : 0 < v.sigmaSqHBS) :
    ¬ IndepFun
      (fun ω ↦ sys.Pt *
        ‖(rvA sys.alpha (toChannelRealization ω) : ℂ) + rvB (toChannelRealization ω)‖ ^ 2)
      (fun ω ↦ sys.sigmaZSq * sys.alpha *
        (∑ m : Fin sys.M, ‖rvE (toChannelRealization ω) m‖ ^ 2) * thresh)
      (channelMeasure sys.M sys.N v) := by
  intro hInd
  let c1 : ℝ := sys.Pt
  let c3 : ℝ := sys.sigmaZSq * sys.alpha * thresh
  have hc1 : c1 ≠ 0 := hPt.ne'
  have hc3 : c3 ≠ 0 := by positivity
  have hInd0 : IndepFun
      (fun ω ↦ ‖(rvA sys.alpha (toChannelRealization ω) : ℂ) + rvB (toChannelRealization ω)‖ ^ 2)
      (fun ω ↦ ∑ m : Fin sys.M, ‖rvE (toChannelRealization ω) m‖ ^ 2)
      (channelMeasure sys.M sys.N v) := by
    have hcomp := hInd.comp (measurable_const_mul c1⁻¹) (measurable_const_mul c3⁻¹)
    refine hcomp.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    · dsimp only [Function.comp_def, c1]; field_simp [hc1]
    · dsimp only [Function.comp_def, c3]; field_simp [hc3]
  exact not_indepFun_norm_sq_add_rvAB_sum_norm_sq_rvE sys.M sys.N v hM hAlpha hH1 hHBS hInd0

/-- On `channelMeasure sys.M sys.N v` at any finite `sys.M > 0`, the characteristic function of
`rvG2` does **not** factor into the product of the characteristic functions of its signal and
amplified-noise terms whenever all active parameters and `thresh` are strictly positive. -/
theorem not_charFun_rvG2_eq_mul_on_channelMeasure (sys : HybridRISSystem) (v : ChannelVariances)
    (hM : 0 < sys.M) (hPt : 0 < sys.Pt) (hZ : 0 < sys.sigmaZSq) (hAlpha : 0 < sys.alpha)
    {thresh : ℝ} (hthresh : 0 < thresh) (hH2 : 0 < v.sigmaSqH2) (hHBS : 0 < v.sigmaSqHBS) :
    let P := channelMeasure sys.M sys.N v
    let T1 : ChannelOmega sys.M sys.N → ℝ := fun ω ↦
      sys.Pt * ‖rvC sys.alpha (toChannelRealization ω) + (rvD (toChannelRealization ω) : ℂ)‖ ^ 2
    let T3 : ChannelOmega sys.M sys.N → ℝ := fun ω ↦
      sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖rvE (toChannelRealization ω) m‖ ^ 2) * thresh
    ¬ ∀ w : ℝ, charFun (P.map (fun ω ↦ rvG2 sys (toChannelRealization ω) thresh)) w =
      charFun (P.map T1) w * charFun (P.map (fun ω ↦ -T3 ω)) w := by
  intro P T1 T3 hcf
  have h1 : MemLp T1 2 P :=
    (memLp_pow_of_forall (fun q hq ↦
      ((memLp_rvC sys.M sys.N v sys.alpha q hq).add
        (memLp_ofReal (memLp_rvD sys.M sys.N v q hq))).norm) 2 2 (by simp)).const_mul sys.Pt
  have h3 : MemLp T3 2 P := by
    have heq : T3 = fun ω ↦ (sys.sigmaZSq * sys.alpha * thresh) *
        ∑ m : Fin sys.M, ‖rvE (toChannelRealization ω) m‖ ^ 2 := by ext ω; dsimp only [T3]; ring
    rw [heq]
    exact (memLp_sum_norm_sq_rvE sys.M sys.N v 2 (by simp)).const_mul _
  have hG : (fun ω ↦ rvG2 sys (toChannelRealization ω) thresh) = fun ω ↦ T1 ω - T3 ω := rfl
  rw [hG] at hcf
  have hcov0 := cov_eq_zero_of_charFun_sub_eq_mul h1 h3 hcf
  have hcov : cov[T1, T3; P] = sys.Pt * (sys.sigmaZSq * sys.alpha * thresh) *
      (sys.alpha * sys.M * v.sigmaSqH2 * v.sigmaSqHBS ^ 2) := by
    have hT3 : T3 = fun ω ↦ (sys.sigmaZSq * sys.alpha * thresh) *
        ∑ m : Fin sys.M, ‖rvE (toChannelRealization ω) m‖ ^ 2 := by ext ω; dsimp only [T3]; ring
    dsimp only [T1]
    rw [hT3, covariance_const_mul_left, covariance_const_mul_right,
      covariance_norm_sq_add_rvCD_sum_norm_sq_rvE sys.M sys.N v sys.hAlpha]
    ring
  rw [hcov] at hcov0
  have hpos : 0 < sys.Pt * (sys.sigmaZSq * sys.alpha * thresh) *
      (sys.alpha * sys.M * v.sigmaSqH2 * v.sigmaSqHBS ^ 2) := by positivity
  linarith

/-- Concrete instantiation on `defaultHybridRISSystem` (`M = 512`, `N = 512`) and
`defaultChannelVariances`: at any positive rate `0 < r2`, the characteristic function of `rvG2`
does not equal the product of its marginal characteristic functions on `channelMeasure 512 512`. -/
theorem defaultSystem_not_charFun_rvG2_eq_mul {r2 : ℝ} (hr2 : 0 < r2) :
    let sys := defaultHybridRISSystem
    let v := defaultChannelVariances
    let thresh := rateThresholdToSINR r2
    let P := channelMeasure sys.M sys.N v
    let T1 : ChannelOmega sys.M sys.N → ℝ := fun ω ↦
      sys.Pt * ‖rvC sys.alpha (toChannelRealization ω) + (rvD (toChannelRealization ω) : ℂ)‖ ^ 2
    let T3 : ChannelOmega sys.M sys.N → ℝ := fun ω ↦
      sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖rvE (toChannelRealization ω) m‖ ^ 2) * thresh
    ¬ ∀ w : ℝ, charFun (P.map (fun ω ↦ rvG2 sys (toChannelRealization ω) thresh)) w =
      charFun (P.map T1) w * charFun (P.map (fun ω ↦ -T3 ω)) w :=
  not_charFun_rvG2_eq_mul_on_channelMeasure defaultHybridRISSystem defaultChannelVariances
    (by decide) (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
    (by change (0 : ℝ) < 8.5; norm_num) (rateThresholdToSINR_pos hr2)
    defaultChannelVariances_sigmaSqH2_pos defaultChannelVariances_sigmaSqHBS_pos

/-- On an active-only hybrid RIS (`sys.N = 0`) with `0 < sys.M`, positive active parameters,
`0 < thresh ≤ 1`, and `v.sigmaSqH2 ≤ v.sigmaSqH1`, the three-factor characteristic-function
product identity for `rvG1` fails on `channelMeasure sys.M sys.N v`. -/
theorem not_charFun_rvG1_eq_mul_on_channelMeasure_activeOnly (sys : HybridRISSystem)
    (v : ChannelVariances) (hN : sys.N = 0) (hM : 0 < sys.M) (hPt : 0 < sys.Pt)
    (hAlpha : 0 < sys.alpha) {thresh : ℝ} (hthresh0 : 0 < thresh) (hthresh1 : thresh ≤ 1)
    (hH1 : 0 < v.sigmaSqH1) (hH2 : 0 < v.sigmaSqH2) (hHBS : 0 < v.sigmaSqHBS)
    (hH2_le : v.sigmaSqH2 ≤ v.sigmaSqH1) :
    let P := channelMeasure sys.M sys.N v
    let T1 : ChannelOmega sys.M sys.N → ℝ := fun ω ↦
      sys.Pt * ‖(rvA sys.alpha (toChannelRealization ω) : ℂ) + rvB (toChannelRealization ω)‖ ^ 2
    let T2 : ChannelOmega sys.M sys.N → ℝ := fun ω ↦
      sys.Pt * ‖rvC sys.alpha (toChannelRealization ω) + (rvD (toChannelRealization ω) : ℂ)‖ ^ 2 *
        thresh
    let T3 : ChannelOmega sys.M sys.N → ℝ := fun ω ↦
      sys.sigmaZSq * sys.alpha * (∑ m : Fin sys.M, ‖rvE (toChannelRealization ω) m‖ ^ 2) * thresh
    ¬ ∀ w : ℝ, charFun (P.map (fun ω ↦ rvG1 sys (toChannelRealization ω) thresh)) w =
      charFun (P.map T1) w * charFun (P.map (fun ω ↦ -T2 ω)) w *
        charFun (P.map (fun ω ↦ -T3 ω)) w := by
  intro P T1 T2 T3 hcf
  have h1 : MemLp T1 2 P :=
    (memLp_pow_of_forall (fun q hq ↦
      ((memLp_ofReal (memLp_rvA sys.M sys.N v sys.alpha q hq)).add
        (memLp_rvB sys.M sys.N v q hq)).norm) 2 2 (by simp)).const_mul sys.Pt
  have h2 : MemLp T2 2 P := by
    have heq : T2 = fun ω ↦ (sys.Pt * thresh) *
        ‖rvC sys.alpha (toChannelRealization ω) + (rvD (toChannelRealization ω) : ℂ)‖ ^ 2 := by
      ext ω; dsimp only [T2]; ring
    rw [heq]
    exact (memLp_pow_of_forall (fun q hq ↦
      ((memLp_rvC sys.M sys.N v sys.alpha q hq).add
        (memLp_ofReal (memLp_rvD sys.M sys.N v q hq))).norm) 2 2 (by simp)).const_mul _
  have h3 : MemLp T3 2 P := by
    have heq : T3 = fun ω ↦ (sys.sigmaZSq * sys.alpha * thresh) *
        ∑ m : Fin sys.M, ‖rvE (toChannelRealization ω) m‖ ^ 2 := by ext ω; dsimp only [T3]; ring
    rw [heq]
    exact (memLp_sum_norm_sq_rvE sys.M sys.N v 2 (by simp)).const_mul _
  have hrel := cov_rel_of_charFun_sub_sub_eq_mul h1 h2 h3 hcf
  have hB0 : ∀ ch : ChannelRealization sys.M sys.N, rvB ch = 0 := fun ch ↦ by
    cases sys with
    | mk M N _ _ _ _ _ _ _ _ =>
      subst hN; simp [rvB_def, passiveCascadeSum_def]
  have hD0 : ∀ ch : ChannelRealization sys.M sys.N, rvD ch = 0 := fun ch ↦ by
    cases sys with
    | mk M N _ _ _ _ _ _ _ _ =>
      subst hN; simp [rvD_def]
  have hT1_eq : T1 = fun ω ↦ sys.Pt * rvA sys.alpha (toChannelRealization ω) ^ 2 := by
    ext ω; dsimp only [T1]; rw [hB0, add_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hT2_eq : T2 = fun ω ↦ (sys.Pt * thresh) * ‖rvC sys.alpha (toChannelRealization ω)‖ ^ 2 := by
    ext ω; dsimp only [T2]; rw [hD0, Complex.ofReal_zero, add_zero]; ring
  have hT3_eq : T3 = fun ω ↦ (sys.sigmaZSq * sys.alpha * thresh) *
      ∑ m : Fin sys.M, ‖rvE (toChannelRealization ω) m‖ ^ 2 := by ext ω; dsimp only [T3]; ring
  have hc12 : cov[T1, T2; P] = sys.Pt ^ 2 * thresh *
      (sys.alpha ^ 2 * sys.M * v.sigmaSqH1 * v.sigmaSqH2 * v.sigmaSqHBS ^ 2 *
        (1 + ((sys.M : ℝ) - 1) * Real.pi ^ 2 / 16)) := by
    rw [hT1_eq, hT2_eq, covariance_const_mul_left, covariance_const_mul_right,
      covariance_rvA_sq_norm_sq_rvC sys.M sys.N v sys.hAlpha]; ring
  have hc13 : cov[T1, T3; P] = sys.Pt * (sys.sigmaZSq * sys.alpha * thresh) *
      (sys.alpha * sys.M * v.sigmaSqH1 * v.sigmaSqHBS ^ 2 *
        (1 + ((sys.M : ℝ) - 1) * Real.pi ^ 2 / 16)) := by
    dsimp only [T1]
    rw [hT3_eq, covariance_const_mul_left, covariance_const_mul_right,
      covariance_norm_sq_add_rvAB_sum_norm_sq_rvE sys.M sys.N v sys.hAlpha]; ring
  have hc23 : cov[T2, T3; P] = (sys.Pt * thresh) * (sys.sigmaZSq * sys.alpha * thresh) *
      (sys.alpha * sys.M * v.sigmaSqH2 * v.sigmaSqHBS ^ 2) := by
    rw [hT2_eq, hT3_eq, covariance_const_mul_left, covariance_const_mul_right,
      covariance_norm_sq_rvC_sum_norm_sq_rvE sys.M sys.N v sys.hAlpha]; ring
  have hM1 : (0 : ℝ) ≤ (sys.M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ sys.M := Nat.one_le_cast.mpr hM; linarith
  have hfac_ge : (1 : ℝ) ≤ 1 + ((sys.M : ℝ) - 1) * Real.pi ^ 2 / 16 := by
    have : 0 ≤ ((sys.M : ℝ) - 1) * Real.pi ^ 2 / 16 := by positivity
    linarith
  have hc12_pos : 0 < cov[T1, T2; P] := by rw [hc12]; positivity
  have hc_diff : 0 ≤ cov[T1, T3; P] - cov[T2, T3; P] := by
    rw [hc13, hc23]
    have hle1 : thresh * v.sigmaSqH2 ≤ 1 * v.sigmaSqH1 :=
      mul_le_mul hthresh1 hH2_le v.hH2 zero_le_one
    have hle2 : 1 * v.sigmaSqH1 ≤ v.sigmaSqH1 * (1 + ((sys.M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
      rw [one_mul]; exact le_mul_of_one_le_right v.hH1 hfac_ge
    have hsub : 0 ≤ v.sigmaSqH1 * (1 + ((sys.M : ℝ) - 1) * Real.pi ^ 2 / 16) -
        thresh * v.sigmaSqH2 := by linarith
    have hpref : 0 ≤ sys.Pt * sys.sigmaZSq * sys.alpha ^ 2 * thresh * sys.M * v.sigmaSqHBS ^ 2 := by
      have := sys.hSigmaZSq; positivity
    have hid : sys.Pt * (sys.sigmaZSq * sys.alpha * thresh) *
          (sys.alpha * sys.M * v.sigmaSqH1 * v.sigmaSqHBS ^ 2 *
            (1 + ((sys.M : ℝ) - 1) * Real.pi ^ 2 / 16)) -
        (sys.Pt * thresh) * (sys.sigmaZSq * sys.alpha * thresh) *
          (sys.alpha * sys.M * v.sigmaSqH2 * v.sigmaSqHBS ^ 2) =
        (sys.Pt * sys.sigmaZSq * sys.alpha ^ 2 * thresh * sys.M * v.sigmaSqHBS ^ 2) *
          (v.sigmaSqH1 * (1 + ((sys.M : ℝ) - 1) * Real.pi ^ 2 / 16) - thresh * v.sigmaSqH2) := by
      ring
    rw [hid]
    exact mul_nonneg hpref hsub
  linarith

end

end

end Papers.arxiv_2208_03582
