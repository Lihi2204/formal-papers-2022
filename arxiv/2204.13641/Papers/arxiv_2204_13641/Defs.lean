module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Manzano, Daniele Musso, Álvaro
   Leitao, "Real Quantum Amplitude Estimation", arXiv:2204.13641,
   https://arxiv.org/abs/2204.13641. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2204_13641.QuantumOracle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RQAE Parameter Configuration and Stochastic Algorithm Specification

This module defines the parameter configuration from Section 3 (`sec:configuration_properties`,
equations `eq:number_shots`–`eq:max_iterations`, `eq:oracle_bound`) and the full iterative Real
Quantum Amplitude Estimation (RQAE) algorithm from Section 2 and Algorithm 1 (`alg:RQAE`,
`main.tex:219–472`) of Manzano–Musso–Leitao, *Real Quantum Amplitude Estimation*
(`arXiv:2204.13641`).

## Main definitions

* `Papers.arxiv_2204_13641.epsP`, `Papers.arxiv_2204_13641.b1`,
  `Papers.arxiv_2204_13641.maxIter`, `Papers.arxiv_2204_13641.gammaStep`,
  `Papers.arxiv_2204_13641.numShots`, `Papers.arxiv_2204_13641.epsPStep`,
  `Papers.arxiv_2204_13641.kMax`: the static RQAE parameter configuration of Theorem 3.1.
* `Papers.arxiv_2204_13641.oracleBound` and `Papers.arxiv_2204_13641.oracleABound`: the
  theoretical upper bounds on Grover and oracle calls from eq. `eq:oracle_bound` and Appendix A.6.
* `Papers.arxiv_2204_13641.IntervalState` and `Papers.arxiv_2204_13641.RQAEState`: runtime
  confidence-interval and amplification-history state of Algorithm 1.
* `Papers.arxiv_2204_13641.firstStep`, `Papers.arxiv_2204_13641.nextKUncapped`,
  `Papers.arxiv_2204_13641.nextK`, `Papers.arxiv_2204_13641.followingStep`: exact update
  equations of Section 2.1, Section 2.2, and Algorithm 1.
* `Papers.arxiv_2204_13641.rqaePMF`: the full adaptive finite-`PMF` distribution of Algorithm 1
  coupled to a `ShiftedOracle` via Born-rule Bernoulli sampling.

## Main results

* `Papers.arxiv_2204_13641.sign_amplitude_identity`: the polarization identity
  `a = ((a + b₁)² - (a - b₁)²) / (4 b₁)` (eq. `ide`).
* `Papers.arxiv_2204_13641.arcsin_sqrt_two_epsP`: simplification
  `arcsin (√(2 ε^p(q))) = π / (2 (q + 2))`.
* `Papers.arxiv_2204_13641.maxIter_gt_one_iff`: sharp characterization
  `maxIter q ε > 1 ↔ arcsin (2 ε) < q * π / (2 * (q + 2))`.
-/

public section

namespace Papers.arxiv_2204_13641

open Real
open scoped NNReal

/-! ### Static RQAE Parameter Configuration (Section 3 & Theorem 3.1) -/

/-- The reference angle `φ_q = π / (2 (q + 2))` appearing throughout Section 3 and Theorem 3.1. -/
noncomputable def baseAngle (q : ℝ) : ℝ :=
  π / (2 * (q + 2))

/-- The probability precision bound `ε^p(q) = (1 / 2) sin²(π / (2 (q + 2)))`
(`main.tex:491`, eq. `eq:min_precision`). -/
noncomputable def epsP (q : ℝ) : ℝ :=
  (1 / 2) * sin (baseAngle q) ^ 2

/-- The initial shift `b₁(q) = (1 / 2) sin(π / (2 (q + 2)))` (`main.tex:487`, eq. `eq:b1`). -/
noncomputable def b1 (q : ℝ) : ℝ :=
  (1 / 2) * sin (baseAngle q)

/-- The iteration bound `T(q, ε) = log_q (q² arcsin(√(2 ε^p(q))) / arcsin(2 ε))`
(`main.tex:494`, eq. `eq:max_iterations`). -/
noncomputable def maxIter (q ε : ℝ) : ℝ :=
  logb q (q ^ 2 * (arcsin (Real.sqrt (2 * epsP q)) / arcsin (2 * ε)))

/-- The per-iteration failure probability `γ_i(q, ε, γ) = γ / T(q, ε)`
(`main.tex:484`, eq. `eq:max_confidence`). -/
noncomputable def gammaStep (q ε γ : ℝ) : ℝ :=
  γ / maxIter q ε

/-- The unrounded shot count `N = (1 / (2 (ε^p(q))²)) log (2 T(q, ε) / γ)`
(`main.tex:481`, eq. `eq:number_shots`). -/
noncomputable def realShots (q ε γ : ℝ) : ℝ :=
  (1 / (2 * epsP q ^ 2)) * Real.log (2 * maxIter q ε / γ)

/-- The integer number of shots per iteration `N_i = ⌈N⌉`
(`main.tex:481`, eq. `eq:number_shots`). -/
noncomputable def numShots (q ε γ : ℝ) : ℕ :=
  Nat.ceil (realShots q ε γ)

/-- The Hoeffding statistical error per iteration
`ε^p_i = √((1 / (2 N_i)) log (2 / γ_i))` (`main.tex:443`, Algorithm 1). -/
noncomputable def epsPStep (q ε γ : ℝ) : ℝ :=
  Real.sqrt ((1 / (2 * (numShots q ε γ : ℝ))) * Real.log (2 / gammaStep q ε γ))

/-- The maximum Grover exponent
`k_I^max = ⌈(1 / 2) (arcsin(√(2 ε^p(q))) / arcsin(2 ε)) - 1 / 2⌉`
(`main.tex:444, 508`, eq. `eq:depth_bound`). -/
noncomputable def kMax (q ε : ℝ) : ℕ :=
  Nat.ceil ((1 / 2) * (arcsin (Real.sqrt (2 * epsP q)) / arcsin (2 * ε)) - 1 / 2)

/-- The maximum amplification factor `K_I^max = 2 k_I^max + 1`. -/
noncomputable def KMax (q ε : ℝ) : ℕ :=
  2 * kMax q ε + 1

/-- The closed-form upper bound on Grover oracle calls `N_oracle` from Theorem 3.1 item 6
(`main.tex:521`, eq. `eq:oracle_bound`). -/
noncomputable def oracleBound (q ε γ : ℝ) : ℝ :=
  (1 / sin (π / (2 * (q + 2))) ^ 4) *
    Real.log (2 * Real.sqrt (Real.exp 1) *
      logb q (q ^ 2 * π / (2 * (q + 2) * arcsin (2 * ε))) / γ) *
    (π / (2 * (q + 2) * arcsin (2 * ε)) + 2) *
    (1 + q / (q - 1))

/-- The upper bound `N_i (1 + (1 + q / (q - 1)) K^max)` on total `A`/`A†` oracle calls
`N_oracle^A` from Appendix A.6 (`main.tex:1198`). -/
noncomputable def oracleABound (q ε γ : ℝ) : ℝ :=
  (numShots q ε γ : ℝ) * (1 + (1 + q / (q - 1)) * (KMax q ε : ℝ))

/-! ### Basic Parameter Identities and Positivity Lemmas -/

/-- For `1 < q`, the base angle `π / (2 (q + 2))` lies strictly in `(0, π / 6)`. -/
theorem baseAngle_mem_Ioo {q : ℝ} (hq : 1 < q) :
    0 < baseAngle q ∧ baseAngle q < π / 6 := by
  unfold baseAngle
  constructor
  · exact div_pos pi_pos (by linarith)
  · rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [pi_pos]

/-- For `1 < q`, `0 < sin (baseAngle q)` and `sin (baseAngle q) < 1 / 2`. -/
theorem sin_baseAngle_bounds {q : ℝ} (hq : 1 < q) :
    0 < sin (baseAngle q) ∧ sin (baseAngle q) < 1 / 2 := by
  have ⟨h0, hlt⟩ := baseAngle_mem_Ioo hq
  have hpi : baseAngle q < π := by linarith [pi_pos]
  constructor
  · exact sin_pos_of_pos_of_lt_pi h0 hpi
  · calc
      sin (baseAngle q) < sin (π / 6) :=
        sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) hlt
      _ = 1 / 2 := sin_pi_div_six

/-- For `1 < q`, `0 < b₁(q)` and `b₁(q) < 1 / 4`. -/
theorem b1_bounds {q : ℝ} (hq : 1 < q) : 0 < b1 q ∧ b1 q < 1 / 4 := by
  have ⟨h0, hlt⟩ := sin_baseAngle_bounds hq
  unfold b1
  constructor <;> linarith

/-- For `1 < q`, `0 < ε^p(q)` and `ε^p(q) < 1 / 8` (in particular `< 1 / 2`). -/
theorem epsP_bounds {q : ℝ} (hq : 1 < q) : 0 < epsP q ∧ epsP q < 1 / 8 := by
  have ⟨h0, hlt⟩ := sin_baseAngle_bounds hq
  unfold epsP
  constructor
  · positivity
  · nlinarith

/-- For `1 < q`, `√(2 ε^p(q)) = sin (baseAngle q)`. -/
theorem sqrt_two_epsP {q : ℝ} (hq : 1 < q) :
    Real.sqrt (2 * epsP q) = sin (baseAngle q) := by
  have ⟨h0, _⟩ := sin_baseAngle_bounds hq
  unfold epsP
  have h : 2 * ((1 / 2 : ℝ) * sin (baseAngle q) ^ 2) = sin (baseAngle q) ^ 2 := by ring
  rw [h, Real.sqrt_sq (le_of_lt h0)]

/-- For `1 < q`, `arcsin (√(2 ε^p(q))) = π / (2 (q + 2))`. -/
theorem arcsin_sqrt_two_epsP {q : ℝ} (hq : 1 < q) :
    arcsin (Real.sqrt (2 * epsP q)) = baseAngle q := by
  have ⟨h0, hlt⟩ := baseAngle_mem_Ioo hq
  rw [sqrt_two_epsP hq, arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])]

/-- Ratio identity `ε^p(q) / |b₁(q)| = sin (baseAngle q)` for `1 < q`. -/
theorem epsP_div_abs_b1 {q : ℝ} (hq : 1 < q) :
    epsP q / |b1 q| = sin (baseAngle q) := by
  have ⟨h0, _⟩ := sin_baseAngle_bounds hq
  have hb0 : 0 < b1 q := (b1_bounds hq).1
  rw [abs_of_pos hb0]
  unfold epsP b1
  field_simp

/-- Simplified formula `T(q, ε) = log_q (q² π / (2 (q + 2) arcsin (2 ε)))` matching
eq. `eq:oracle_bound` (`main.tex:521`). -/
theorem maxIter_eq_logb {q ε : ℝ} (hq : 1 < q) :
    maxIter q ε = logb q (q ^ 2 * π / (2 * (q + 2) * arcsin (2 * ε))) := by
  unfold maxIter
  rw [arcsin_sqrt_two_epsP hq, baseAngle]
  congr 1
  rw [div_div, mul_div_assoc]

/-- Additive decomposition `T(q, ε) = 2 + log_q (baseAngle q / arcsin (2 ε))`. -/
theorem maxIter_eq_two_add {q ε : ℝ} (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    maxIter q ε = 2 + logb q (baseAngle q / arcsin (2 * ε)) := by
  have ha_pos : 0 < arcsin (2 * ε) := arcsin_pos.mpr (by linarith)
  have hba_pos : 0 < baseAngle q := (baseAngle_mem_Ioo hq).1
  have hq0 : q ≠ 0 := by linarith
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hratio : baseAngle q / arcsin (2 * ε) ≠ 0 := div_ne_zero (ne_of_gt hba_pos) (ne_of_gt ha_pos)
  unfold maxIter
  rw [arcsin_sqrt_two_epsP hq, logb_mul hq2 hratio, logb_pow, logb_self_eq_one hq]
  norm_num

/-- Power identity `q ^ (T(q, ε) - 2) = baseAngle q / arcsin (2 ε)` (`main.tex:1107`). -/
theorem rpow_maxIter_sub_two {q ε : ℝ} (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    q ^ (maxIter q ε - 2) = baseAngle q / arcsin (2 * ε) := by
  rw [maxIter_eq_two_add hq hε0 hε1, add_sub_cancel_left]
  have ha_pos : 0 < arcsin (2 * ε) := arcsin_pos.mpr (by linarith)
  have hba_pos : 0 < baseAngle q := (baseAngle_mem_Ioo hq).1
  exact rpow_logb (by linarith) (ne_of_gt hq) (div_pos hba_pos ha_pos)

/-- Sharp characterization of `maxIter q ε > 1`:
`T(q, ε) > 1 ↔ arcsin (2 ε) < q * baseAngle q`. -/
theorem maxIter_gt_one_iff {q ε : ℝ} (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    1 < maxIter q ε ↔ arcsin (2 * ε) < q * baseAngle q := by
  have ha_pos : 0 < arcsin (2 * ε) := arcsin_pos.mpr (by linarith)
  have hba_pos : 0 < baseAngle q := (baseAngle_mem_Ioo hq).1
  have hq_pos : 0 < q := by linarith
  have harg_pos : 0 < q ^ 2 * (baseAngle q / arcsin (2 * ε)) := by positivity
  unfold maxIter
  rw [arcsin_sqrt_two_epsP hq, lt_logb_iff_rpow_lt hq harg_pos, rpow_one]
  constructor
  · intro h
    have h1 : q * arcsin (2 * ε) < q ^ 2 * baseAngle q := by
      have h' := (lt_div_iff₀ ha_pos).mp (by
        calc q / 1 = q := div_one q
        _ < q ^ 2 * (baseAngle q / arcsin (2 * ε)) := h
        _ = q ^ 2 * baseAngle q / arcsin (2 * ε) := by ring)
      linarith
    nlinarith
  · intro h
    have h1 : q * arcsin (2 * ε) < q ^ 2 * baseAngle q := by nlinarith
    have h2 : q < q ^ 2 * baseAngle q / arcsin (2 * ε) := (lt_div_iff₀ ha_pos).mpr h1
    linarith [show q ^ 2 * baseAngle q / arcsin (2 * ε) =
      q ^ 2 * (baseAngle q / arcsin (2 * ε)) by ring]

/-- Whenever `1 < maxIter q ε` and `0 < γ < 1`, the real shot count `realShots q ε γ` is
strictly positive, hence `1 ≤ numShots q ε γ`. -/
theorem realShots_pos {q ε γ : ℝ} (hq : 1 < q) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < realShots q ε γ := by
  have hεp : 0 < epsP q := (epsP_bounds hq).1
  have hlog_arg : 1 < 2 * maxIter q ε / γ := by
    rw [one_lt_div hγ0]
    linarith
  have hlog : 0 < Real.log (2 * maxIter q ε / γ) := Real.log_pos hlog_arg
  unfold realShots
  positivity

/-- Whenever `1 < maxIter q ε` and `0 < γ < 1`, `0 < numShots q ε γ`. -/
theorem numShots_pos {q ε γ : ℝ} (hq : 1 < q) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < numShots q ε γ :=
  Nat.ceil_pos.mpr (realShots_pos hq hT hγ0 hγ1)

/-- Whenever `1 < maxIter q ε` and `0 < γ < 1`, `gammaStep q ε γ > 0` and
`2 / gammaStep q ε γ = 2 * maxIter q ε / γ`. -/
theorem two_div_gammaStep {q ε γ : ℝ} :
    2 / gammaStep q ε γ = 2 * maxIter q ε / γ := by
  rw [gammaStep, div_div_eq_mul_div]

/-- Equation lemma for `gammaStep`. -/
theorem gammaStep_eq (q ε γ : ℝ) : gammaStep q ε γ = γ / maxIter q ε := by
  rfl

/-- Positivity of `gammaStep q ε γ` whenever `1 < maxIter q ε` and `0 < γ`. -/
theorem gammaStep_pos {q ε γ : ℝ} (hT : 1 < maxIter q ε) (hγ0 : 0 < γ) :
    0 < gammaStep q ε γ := by
  rw [gammaStep_eq]
  exact div_pos hγ0 (by linarith)

/-- The Hoeffding identity `2 * exp (-2 * N_i * (ε^p_i)²) = γ_i` (`main.tex:991`). -/
theorem two_mul_exp_hoeffding_eq_gammaStep {q ε γ : ℝ} (hq : 1 < q)
    (hT : 1 < maxIter q ε) (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    2 * Real.exp (-2 * (numShots q ε γ : ℝ) * epsPStep q ε γ ^ 2) = gammaStep q ε γ := by
  have hN : (0 : ℝ) < (numShots q ε γ : ℝ) := Nat.cast_pos.mpr (numShots_pos hq hT hγ0 hγ1)
  have harg : 1 < 2 / gammaStep q ε γ := by
    rw [two_div_gammaStep, one_lt_div hγ0]
    linarith
  have hlog_nn : 0 ≤ Real.log (2 / gammaStep q ε γ) := le_of_lt (Real.log_pos harg)
  have hsq : epsPStep q ε γ ^ 2 =
      (1 / (2 * (numShots q ε γ : ℝ))) * Real.log (2 / gammaStep q ε γ) := by
    unfold epsPStep
    exact Real.sq_sqrt (by positivity)
  have harg_pos : 0 < 2 / gammaStep q ε γ := by linarith
  have hgamma_pos : 0 < gammaStep q ε γ := div_pos hγ0 (by linarith)
  rw [hsq]
  have hexp_arg : -2 * (numShots q ε γ : ℝ) *
      (1 / (2 * (numShots q ε γ : ℝ)) * Real.log (2 / gammaStep q ε γ)) =
      -Real.log (2 / gammaStep q ε γ) := by
    field_simp
  rw [hexp_arg, Real.exp_neg, Real.exp_log harg_pos]
  field_simp

/-- `epsPStep q ε γ` is always nonnegative. -/
theorem epsPStep_nonneg (q ε γ : ℝ) : 0 ≤ epsPStep q ε γ :=
  Real.sqrt_nonneg _

/-- Squared formula for `epsPStep` whenever `1 < maxIter q ε` and `0 < γ < 1`. -/
theorem epsPStep_sq {q ε γ : ℝ} (hq : 1 < q) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    epsPStep q ε γ ^ 2 =
      (1 / (2 * (numShots q ε γ : ℝ))) * Real.log (2 / gammaStep q ε γ) := by
  have hN : (0 : ℝ) < (numShots q ε γ : ℝ) := Nat.cast_pos.mpr (numShots_pos hq hT hγ0 hγ1)
  have harg : 1 < 2 / gammaStep q ε γ := by
    rw [two_div_gammaStep, one_lt_div hγ0]
    linarith
  have hlog : 0 ≤ Real.log (2 / gammaStep q ε γ) := le_of_lt (Real.log_pos harg)
  unfold epsPStep
  exact Real.sq_sqrt (by positivity)

/-- `realShots q ε γ ≤ numShots q ε γ`. -/
theorem realShots_le_numShots (q ε γ : ℝ) : realShots q ε γ ≤ (numShots q ε γ : ℝ) :=
  Nat.le_ceil _

/-- Unrounded shot identity `2 * realShots q ε γ * epsP q ^ 2 = log (2 * maxIter q ε / γ)`. -/
theorem two_mul_realShots_mul_epsP_sq {q ε γ : ℝ} (hq : 1 < q) :
    2 * realShots q ε γ * epsP q ^ 2 = Real.log (2 * maxIter q ε / γ) := by
  have hεp : epsP q ≠ 0 := ne_of_gt (epsP_bounds hq).1
  unfold realShots
  field_simp

/-- Ceiling upper bound `numShots q ε γ < realShots q ε γ + 1`. -/
theorem numShots_lt_realShots_add_one {q ε γ : ℝ} (hq : 1 < q) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (numShots q ε γ : ℝ) < realShots q ε γ + 1 :=
  Nat.ceil_lt_add_one (le_of_lt (realShots_pos hq hT hγ0 hγ1))

/-- Shot-count upper bound `N_i < N^max = (1 / (2 (ε^p)²)) log (2 √e T / γ)`
(`main.tex:1168-1171`). -/
theorem numShots_lt_nMax {q ε γ : ℝ} (hq : 1 < q) (hT : 1 < maxIter q ε)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (numShots q ε γ : ℝ) <
      (1 / (2 * epsP q ^ 2)) * Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) := by
  have ⟨hεp0, hεp_lt⟩ := epsP_bounds hq
  have hlt1 : (numShots q ε γ : ℝ) < realShots q ε γ + 1 :=
    numShots_lt_realShots_add_one hq hT hγ0 hγ1
  have hratio_pos : 0 < 2 * maxIter q ε / γ := by positivity
  have hexp_pos : 0 < Real.exp (2 * epsP q ^ 2) := Real.exp_pos _
  have hsqrt_e : Real.sqrt (Real.exp 1) = Real.exp (1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    norm_num
  have h2eps_lt : 2 * epsP q ^ 2 < 1 / 2 := by nlinarith
  have hexp_lt : Real.exp (2 * epsP q ^ 2) < Real.sqrt (Real.exp 1) := by
    rw [hsqrt_e]
    exact Real.exp_lt_exp.mpr h2eps_lt
  have hrewrite :
      realShots q ε γ + 1 =
        (1 / (2 * epsP q ^ 2)) *
          Real.log (Real.exp (2 * epsP q ^ 2) * (2 * maxIter q ε / γ)) := by
    unfold realShots
    rw [Real.log_mul (ne_of_gt hexp_pos) (ne_of_gt hratio_pos), Real.log_exp]
    field_simp
    ring
  rw [hrewrite] at hlt1
  have hmul_lt :
      Real.exp (2 * epsP q ^ 2) * (2 * maxIter q ε / γ) <
        2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ := by
    have hEq : 2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ =
        Real.sqrt (Real.exp 1) * (2 * maxIter q ε / γ) := by ring
    rw [hEq]
    exact mul_lt_mul_of_pos_right hexp_lt hratio_pos
  have hlog_lt :
      Real.log (Real.exp (2 * epsP q ^ 2) * (2 * maxIter q ε / γ)) <
        Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) :=
    Real.log_lt_log (by positivity) hmul_lt
  calc
    (numShots q ε γ : ℝ)
        < (1 / (2 * epsP q ^ 2)) *
            Real.log (Real.exp (2 * epsP q ^ 2) * (2 * maxIter q ε / γ)) := hlt1
    _ < (1 / (2 * epsP q ^ 2)) *
            Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) :=
          mul_lt_mul_of_pos_left hlog_lt (by positivity)

/-- For `1 < q`, `π / (2 * baseAngle q) = q + 2`. -/
theorem pi_div_two_mul_baseAngle {q : ℝ} (hq : 1 < q) :
    π / (2 * baseAngle q) = q + 2 := by
  unfold baseAngle
  have hpi : π ≠ 0 := ne_of_gt pi_pos
  have hq2 : q + 2 ≠ 0 := by linarith
  field_simp

/-- Equation lemma for `KMax`. -/
theorem KMax_eq (q ε : ℝ) : KMax q ε = 2 * kMax q ε + 1 := by
  rfl

/-- `KMax q ε` is always positive. -/
theorem KMax_pos (q ε : ℝ) : 0 < KMax q ε := by
  rw [KMax_eq]
  omega

/-- Lower bound `arcsin (√(2 ε^p(q))) / arcsin (2 ε) ≤ K_I^max = 2 k_I^max + 1`. -/
theorem ratio_le_KMax (q ε : ℝ) :
    arcsin (Real.sqrt (2 * epsP q)) / arcsin (2 * ε) ≤ (KMax q ε : ℝ) := by
  have hceil : (1 / 2) * (arcsin (Real.sqrt (2 * epsP q)) / arcsin (2 * ε)) - 1 / 2 ≤
      (kMax q ε : ℝ) := Nat.le_ceil _
  unfold KMax
  push_cast
  linarith

/-- Upper bound `K_I^max < π / (2 (q + 2) arcsin (2 ε)) + 2` (`main.tex:1184`). -/
theorem KMax_lt {q ε : ℝ} (hq : 1 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (KMax q ε : ℝ) < π / (2 * (q + 2) * arcsin (2 * ε)) + 2 := by
  have ha_pos : 0 < arcsin (2 * ε) := arcsin_pos.mpr (by linarith)
  have hba_pos : 0 < baseAngle q := (baseAngle_mem_Ioo hq).1
  have hR_eq : arcsin (Real.sqrt (2 * epsP q)) / arcsin (2 * ε) =
      π / (2 * (q + 2) * arcsin (2 * ε)) := by
    rw [arcsin_sqrt_two_epsP hq, baseAngle, div_div]
  have hR_pos : 0 < π / (2 * (q + 2) * arcsin (2 * ε)) := by
    rw [← hR_eq]
    exact div_pos (by rw [arcsin_sqrt_two_epsP hq]; exact hba_pos) ha_pos
  unfold KMax kMax
  rw [hR_eq]
  push_cast
  by_cases hnn : 0 ≤ (1 / 2 : ℝ) * (π / (2 * (q + 2) * arcsin (2 * ε))) - 1 / 2
  · have hlt := Nat.ceil_lt_add_one hnn
    linarith
  · have hzero : Nat.ceil ((1 / 2 : ℝ) * (π / (2 * (q + 2) * arcsin (2 * ε))) - 1 / 2) = 0 :=
      Nat.ceil_eq_zero.mpr (le_of_not_ge hnn)
    rw [hzero]
    push_cast
    linarith

/-- Relationship `(2 * ε^p(q))² = sin⁴(π / (2 (q + 2)))`. -/
theorem two_mul_epsP_sq (q : ℝ) :
    (2 * epsP q) ^ 2 = sin (π / (2 * (q + 2))) ^ 4 := by
  unfold epsP baseAngle
  ring

/-- Rewriting `oracleBound q ε γ` in terms of `epsP q` and `maxIter q ε`. -/
theorem oracleBound_eq_epsP_maxIter {q ε γ : ℝ} (hq : 1 < q) :
    oracleBound q ε γ =
      (1 / (2 * epsP q) ^ 2) * Real.log (2 * Real.sqrt (Real.exp 1) * maxIter q ε / γ) *
        (π / (2 * (q + 2) * arcsin (2 * ε)) + 2) * (1 + q / (q - 1)) := by
  unfold oracleBound
  rw [two_mul_epsP_sq, maxIter_eq_logb hq]

/-- Equation lemma for `oracleABound`. -/
theorem oracleABound_eq (q ε γ : ℝ) :
    oracleABound q ε γ = (numShots q ε γ : ℝ) * (1 + (1 + q / (q - 1)) * (KMax q ε : ℝ)) := by
  rfl

/-! ### Section 2.1–2.2 Iteration Equations and Runtime State -/

/-- Polarization identity (`main.tex:233`, eq. `ide`):
`a = ((a + b₁)² - (a - b₁)²) / (4 b₁)` for any `b₁ ≠ 0`. -/
theorem sign_amplitude_identity (a b₁ : ℝ) (hb : b₁ ≠ 0) :
    a = ((a + b₁) ^ 2 - (a - b₁) ^ 2) / (4 * b₁) := by
  field_simp
  ring

/-- A confidence interval `[aMin, aMax]` for the target amplitude `a`. -/
@[ext]
structure IntervalState where
  /-- Lower endpoint `a_i^min`. -/
  aMin : ℝ
  /-- Upper endpoint `a_i^max`. -/
  aMax : ℝ

namespace IntervalState

/-- Interval midpoint `a_i = (a_i^max + a_i^min) / 2` (`main.tex:246, 385`). -/
noncomputable def aEst (s : IntervalState) : ℝ :=
  (s.aMax + s.aMin) / 2

/-- Half-width `ε_i^a = (a_i^max - a_i^min) / 2` (`main.tex:247, 386`). -/
noncomputable def epsA (s : IntervalState) : ℝ :=
  (s.aMax - s.aMin) / 2

/-- Equation lemma for `IntervalState.aEst`. -/
theorem aEst_eq (s : IntervalState) : s.aEst = (s.aMax + s.aMin) / 2 := by
  rfl

/-- Equation lemma for `IntervalState.epsA`. -/
theorem epsA_eq (s : IntervalState) : s.epsA = (s.aMax - s.aMin) / 2 := by
  rfl

/-- Whenever `a ∈ [aMin, aMax]`, the midpoint error satisfies `|a - aEst| ≤ epsA`. -/
theorem abs_sub_aEst_le_epsA {s : IntervalState} {a : ℝ}
    (ha : a ∈ Set.Icc s.aMin s.aMax) :
    |a - s.aEst| ≤ s.epsA := by
  rw [abs_le]
  unfold aEst epsA
  constructor <;> linarith [ha.1, ha.2]

end IntervalState

/-- First-iteration confidence interval update (`main.tex:243-248, 448-451`,
eq. `eq:first_amplitude_bounds`). -/
noncomputable def firstStep (b₁ εp pSum pDiff : ℝ) : IntervalState where
  aMax := min ((pSum - pDiff) / (4 * b₁) + εp / |2 * b₁|) 1
  aMin := max ((pSum - pDiff) / (4 * b₁) - εp / |2 * b₁|) (-1)

/-- Upper endpoint of `firstStep`. -/
@[simp]
theorem firstStep_aMax (b₁ εp pSum pDiff : ℝ) :
    (firstStep b₁ εp pSum pDiff).aMax = min ((pSum - pDiff) / (4 * b₁) + εp / |2 * b₁|) 1 := by
  rfl

/-- Lower endpoint of `firstStep`. -/
@[simp]
theorem firstStep_aMin (b₁ εp pSum pDiff : ℝ) :
    (firstStep b₁ εp pSum pDiff).aMin = max ((pSum - pDiff) / (4 * b₁) - εp / |2 * b₁|) (-1) := by
  rfl

/-- Uncapped Grover exponent `k_{i+1} = ⌊π / (4 arcsin(2 ε_i^a)) - 1 / 2⌋`
(`main.tex:355`, eq. `eq:next_k`). -/
noncomputable def nextKUncapped (epsA : ℝ) : ℕ :=
  Nat.floor (π / (4 * arcsin (2 * epsA)) - 1 / 2)

/-- Formula for `nextKUncapped`. -/
theorem nextKUncapped_eq (epsA : ℝ) :
    nextKUncapped epsA = Nat.floor (π / (4 * arcsin (2 * epsA)) - 1 / 2) := by
  rfl

/-- Capped Grover exponent `min(k_{i+1}^uncapped, k^max)` used in Algorithm 1
(`main.tex:455-458`). -/
noncomputable def nextK (q ε epsA : ℝ) : ℕ :=
  min (nextKUncapped epsA) (kMax q ε)

/-- Formula for `nextK`. -/
theorem nextK_eq (q ε epsA : ℝ) : nextK q ε epsA = min (nextKUncapped epsA) (kMax q ε) := by
  rfl

/-- First-quadrant safety bound `(2 k_{i+1}^uncapped + 1) arcsin (2 ε_i^a) ≤ π / 2`
(`main.tex:353-357`). -/
theorem two_mul_nextKUncapped_add_one_mul_le {epsA : ℝ}
    (h0 : 0 < epsA) :
    (2 * (nextKUncapped epsA : ℝ) + 1) * arcsin (2 * epsA) ≤ π / 2 := by
  have ha_pos : 0 < arcsin (2 * epsA) := arcsin_pos.mpr (by linarith)
  have ha_le : arcsin (2 * epsA) ≤ π / 2 := arcsin_le_pi_div_two _
  have harg_nn : 0 ≤ π / (4 * arcsin (2 * epsA)) - 1 / 2 := by
    have hge : 1 / 2 ≤ π / (4 * arcsin (2 * epsA)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    linarith
  have hfl : (nextKUncapped epsA : ℝ) ≤ π / (4 * arcsin (2 * epsA)) - 1 / 2 := by
    unfold nextKUncapped
    exact Nat.floor_le harg_nn
  have h2 : 2 * (nextKUncapped epsA : ℝ) + 1 ≤ π / (2 * arcsin (2 * epsA)) := by
    have hmul : 2 * (π / (4 * arcsin (2 * epsA)) - 1 / 2) + 1 = π / (2 * arcsin (2 * epsA)) := by
      field_simp
      ring
    linarith
  calc
    (2 * (nextKUncapped epsA : ℝ) + 1) * arcsin (2 * epsA)
        ≤ (π / (2 * arcsin (2 * epsA))) * arcsin (2 * epsA) :=
          mul_le_mul_of_nonneg_right h2 (le_of_lt ha_pos)
    _ = π / 2 := by field_simp

/-- Lower bound `π / (2 arcsin (2 ε_i^a)) - 2 < 2 k_{i+1}^uncapped + 1`
(`main.tex:1012`). -/
theorem pi_div_sub_two_lt_nextKUncapped {epsA : ℝ} (h0 : 0 < epsA) :
    π / (2 * arcsin (2 * epsA)) - 2 < 2 * (nextKUncapped epsA : ℝ) + 1 := by
  have ha_pos : 0 < arcsin (2 * epsA) := arcsin_pos.mpr (by linarith)
  have hfl : π / (4 * arcsin (2 * epsA)) - 1 / 2 - 1 < (nextKUncapped epsA : ℝ) := by
    unfold nextKUncapped
    linarith [Nat.lt_floor_add_one (π / (4 * arcsin (2 * epsA)) - 1 / 2)]
  have hmul : 2 * (π / (4 * arcsin (2 * epsA)) - 1 / 2 - 1) + 1 =
      π / (2 * arcsin (2 * epsA)) - 2 := by
    field_simp
    ring
  linarith

/-- Capped `nextK` also preserves the first-quadrant invariant
`(2 k_{i+1} + 1) arcsin (2 ε_i^a) ≤ π / 2`. -/
theorem two_mul_nextK_add_one_mul_le {q ε epsA : ℝ} (h0 : 0 < epsA) :
    (2 * (nextK q ε epsA : ℝ) + 1) * arcsin (2 * epsA) ≤ π / 2 := by
  have ha_nn : 0 ≤ arcsin (2 * epsA) := le_of_lt (arcsin_pos.mpr (by linarith))
  have hle : (nextK q ε epsA : ℝ) ≤ (nextKUncapped epsA : ℝ) := by
    exact_mod_cast Nat.min_le_left (nextKUncapped epsA) (kMax q ε)
  calc
    (2 * (nextK q ε epsA : ℝ) + 1) * arcsin (2 * epsA)
        ≤ (2 * (nextKUncapped epsA : ℝ) + 1) * arcsin (2 * epsA) := by nlinarith
    _ ≤ π / 2 := two_mul_nextKUncapped_add_one_mul_le h0

/-- Upper probability bound `p^max = min(p̂ + ε^p, 1)` (`main.tex:365`, eq. `pmaxmin`). -/
def pMax (pHat εp : ℝ) : ℝ :=
  min (pHat + εp) 1

/-- Formula for `pMax`. -/
theorem pMax_eq (pHat εp : ℝ) : pMax pHat εp = min (pHat + εp) 1 := by
  rfl

/-- Lower probability bound `p^min = max(p̂ - ε^p, 0)` (`main.tex:366`, eq. `pmaxmin`). -/
def pMin (pHat εp : ℝ) : ℝ :=
  max (pHat - εp) 0

/-- Formula for `pMin`. -/
theorem pMin_eq (pHat εp : ℝ) : pMin pHat εp = max (pHat - εp) 0 := by
  rfl

/-- Unamplified upper angle `θ^max = arcsin(√p^max) / (2k + 1)` (`main.tex:373`). -/
noncomputable def thetaMax (k : ℕ) (pHat εp : ℝ) : ℝ :=
  arcsin (Real.sqrt (pMax pHat εp)) / (2 * (k : ℝ) + 1)

/-- Formula for `thetaMax`. -/
theorem thetaMax_eq (k : ℕ) (pHat εp : ℝ) :
    thetaMax k pHat εp = arcsin (Real.sqrt (pMax pHat εp)) / (2 * (k : ℝ) + 1) := by
  rfl

/-- Unamplified lower angle `θ^min = arcsin(√p^min) / (2k + 1)` (`main.tex:374`). -/
noncomputable def thetaMin (k : ℕ) (pHat εp : ℝ) : ℝ :=
  arcsin (Real.sqrt (pMin pHat εp)) / (2 * (k : ℝ) + 1)

/-- Formula for `thetaMin`. -/
theorem thetaMin_eq (k : ℕ) (pHat εp : ℝ) :
    thetaMin k pHat εp = arcsin (Real.sqrt (pMin pHat εp)) / (2 * (k : ℝ) + 1) := by
  rfl

/-- Subsequent-iteration confidence interval update (`main.tex:383-386, 460-467`,
eq. `eqn:following_amplitude_bounds`). -/
noncomputable def followingStep (b : ℝ) (k : ℕ) (εp pHat : ℝ) : IntervalState where
  aMax := sin (thetaMax k pHat εp) - b
  aMin := sin (thetaMin k pHat εp) - b

/-- Upper endpoint of `followingStep`. -/
@[simp]
theorem followingStep_aMax (b : ℝ) (k : ℕ) (εp pHat : ℝ) :
    (followingStep b k εp pHat).aMax = sin (thetaMax k pHat εp) - b := by
  rfl

/-- Lower endpoint of `followingStep`. -/
@[simp]
theorem followingStep_aMin (b : ℝ) (k : ℕ) (εp pHat : ℝ) :
    (followingStep b k εp pHat).aMin = sin (thetaMin k pHat εp) - b := by
  rfl

/-- Full runtime state of Algorithm 1 (`alg:RQAE`): current confidence interval and chronological
list `kHist = [k₁, …, k_I]` of Grover exponents used so far (with `k₁ = 0`). -/
@[ext]
structure RQAEState where
  /-- Current amplitude confidence interval `[a_i^min, a_i^max]`. -/
  interval : IntervalState
  /-- Chronological list `[k₁, …, k_i]` of Grover amplification exponents. -/
  kHist : List ℕ

namespace RQAEState

/-- Number of iterations completed so far (`I = kHist.length`). -/
def iter (s : RQAEState) : ℕ :=
  s.kHist.length

/-- Grover exponent `k_I` of the latest iteration. -/
def lastK (s : RQAEState) : ℕ :=
  s.kHist.getLastD 0

/-- Total number of Grover oracle calls `N_oracle = ∑_{i=1}^I N_i k_i` (`main.tex:1138`). -/
def groverCalls (N : ℕ) (s : RQAEState) : ℕ :=
  N * s.kHist.sum

/-- Total number of `A` / `A†` oracle calls `N_oracle^A = ∑_{i=1}^I N_i (2 k_i + 1)`
(`main.tex:1190`). -/
def oracleCalls (N : ℕ) (s : RQAEState) : ℕ :=
  N * (s.kHist.map (fun k => 2 * k + 1)).sum

/-- Lower confidence bound `a_I^min`. -/
def aMin (s : RQAEState) : ℝ := s.interval.aMin

/-- Upper confidence bound `a_I^max`. -/
def aMax (s : RQAEState) : ℝ := s.interval.aMax

/-- Point estimate `a_I = (a_I^max + a_I^min) / 2`. -/
noncomputable def aEst (s : RQAEState) : ℝ := s.interval.aEst

/-- Half-width `ε_I^a = (a_I^max - a_I^min) / 2`. -/
noncomputable def epsA (s : RQAEState) : ℝ := s.interval.epsA

/-- Advance `s` by one iteration with exponent `k` and new confidence interval `iv`. -/
def advance (s : RQAEState) (k : ℕ) (iv : IntervalState) : RQAEState where
  interval := iv
  kHist := s.kHist ++ [k]

/-- Amplification ratio `q_i = (2 k_{i+1} + 1) / (2 k_i + 1)` at 0-based index `idx`
(`main.tex:162`, eq. `eq:qqq`). -/
noncomputable def ampRatio (s : RQAEState) (idx : ℕ) : ℝ :=
  (2 * (s.kHist.getD (idx + 1) 0 : ℝ) + 1) / (2 * (s.kHist.getD idx 0 : ℝ) + 1)

/-- Equation lemmas for `RQAEState` projections. -/
theorem iter_eq (s : RQAEState) : s.iter = s.kHist.length := by rfl

/-- Equation lemma for `RQAEState.lastK`. -/
theorem lastK_eq (s : RQAEState) : s.lastK = s.kHist.getLastD 0 := by rfl

/-- Equation lemma for `RQAEState.groverCalls`. -/
theorem groverCalls_eq (N : ℕ) (s : RQAEState) : s.groverCalls N = N * s.kHist.sum := by rfl

/-- Equation lemma for `RQAEState.oracleCalls`. -/
theorem oracleCalls_eq (N : ℕ) (s : RQAEState) :
    s.oracleCalls N = N * (s.kHist.map (fun k => 2 * k + 1)).sum := by rfl

/-- Equation lemma for `RQAEState.aMin`. -/
theorem aMin_eq (s : RQAEState) : s.aMin = s.interval.aMin := by rfl

/-- Equation lemma for `RQAEState.aMax`. -/
theorem aMax_eq (s : RQAEState) : s.aMax = s.interval.aMax := by rfl

/-- Equation lemma for `RQAEState.aEst`. -/
theorem aEst_eq (s : RQAEState) : s.aEst = s.interval.aEst := by rfl

/-- Equation lemma for `RQAEState.epsA`. -/
theorem epsA_eq (s : RQAEState) : s.epsA = s.interval.epsA := by rfl

/-- Equation lemma for `RQAEState.ampRatio`. -/
theorem ampRatio_eq (s : RQAEState) (idx : ℕ) :
    s.ampRatio idx =
      (2 * (s.kHist.getD (idx + 1) 0 : ℝ) + 1) / (2 * (s.kHist.getD idx 0 : ℝ) + 1) := by
  rfl

/-- `interval` of `advance`. -/
@[simp]
theorem advance_interval (s : RQAEState) (k : ℕ) (iv : IntervalState) :
    (s.advance k iv).interval = iv := by rfl

/-- `kHist` of `advance`. -/
@[simp]
theorem advance_kHist (s : RQAEState) (k : ℕ) (iv : IntervalState) :
    (s.advance k iv).kHist = s.kHist ++ [k] := by rfl

end RQAEState

/-! ### Stochastic Algorithm 1 via Finite `PMF`s and Born-Rule Sampling -/

/-- Bernoulli distribution on `Bool` with success probability `p ∈ [0, 1]`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hp.1 (by linarith [hp.2]), add_sub_cancel, ENNReal.ofReal_one]

/-- Evaluation of `bernoulliPMF` on `b : Bool`. -/
theorem bernoulliPMF_apply (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    bernoulliPMF p hp b = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
  rfl

/-- `toReal` probability of `true` under `bernoulliPMF p hp` equals `p`. -/
theorem bernoulliPMF_true_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF p hp true).toReal = p := by
  simp [bernoulliPMF_apply, ENNReal.toReal_ofReal hp.1]

/-- `toReal` probability of `false` under `bernoulliPMF p hp` equals `1 - p`. -/
theorem bernoulliPMF_false_toReal (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF p hp false).toReal = 1 - p := by
  simp [bernoulliPMF_apply, ENNReal.toReal_ofReal (show 0 ≤ 1 - p by linarith [hp.2])]

/-- Mean of the indicator score `if b then 1 else 0` under `bernoulliPMF p hp` equals `p`. -/
theorem sum_bernoulliPMF_indicator (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ b : Bool, (bernoulliPMF p hp b).toReal * (if b then (1 : ℝ) else 0) = p := by
  rw [Fintype.sum_bool]
  simp [bernoulliPMF_true_toReal]

/-- Joint single-shot distribution of measuring `|ψ₁⟩_+` and `|ψ₁⟩_-` independently in
iteration 1 (`main.tex:221-240`). -/
noncomputable def firstShotPMF (pSum pDiff : ℝ)
    (hpSum : pSum ∈ Set.Icc (0 : ℝ) 1) (hpDiff : pDiff ∈ Set.Icc (0 : ℝ) 1) :
    PMF (Bool × Bool) :=
  (bernoulliPMF pSum hpSum).bind fun bSum =>
    (bernoulliPMF pDiff hpDiff).map fun bDiff => (bSum, bDiff)

/-- Point mass of `firstShotPMF` is the product of the two Bernoulli probabilities. -/
theorem firstShotPMF_apply (pSum pDiff : ℝ)
    (hpSum : pSum ∈ Set.Icc (0 : ℝ) 1) (hpDiff : pDiff ∈ Set.Icc (0 : ℝ) 1)
    (bSum bDiff : Bool) :
    firstShotPMF pSum pDiff hpSum hpDiff (bSum, bDiff) =
      bernoulliPMF pSum hpSum bSum * bernoulliPMF pDiff hpDiff bDiff := by
  unfold firstShotPMF
  rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  cases bSum <;> simp [PMF.map_apply, tsum_fintype]

/-- Mean of the signed difference score `(if bSum then 1 else 0) - (if bDiff then 1 else 0)`
under `firstShotPMF pSum pDiff` equals `pSum - pDiff`. -/
theorem sum_firstShotPMF_diff (pSum pDiff : ℝ)
    (hpSum : pSum ∈ Set.Icc (0 : ℝ) 1) (hpDiff : pDiff ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x : Bool × Bool, (firstShotPMF pSum pDiff hpSum hpDiff x).toReal *
        ((if x.1 then (1 : ℝ) else 0) - (if x.2 then (1 : ℝ) else 0)) =
      pSum - pDiff := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, firstShotPMF_apply, ENNReal.toReal_mul,
    bernoulliPMF_true_toReal, bernoulliPMF_false_toReal, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Empirical frequency `N̂ / N` of `true` outcomes in `N` Boolean samples (`main.tex:239`). -/
noncomputable def empFreq {N : ℕ} (ω : Fin N → Bool) : ℝ :=
  (∑ j : Fin N, if ω j then (1 : ℝ) else 0) / (N : ℝ)

/-- Equation lemma for `empFreq`. -/
theorem empFreq_eq {N : ℕ} (ω : Fin N → Bool) :
    empFreq ω = (∑ j : Fin N, if ω j then (1 : ℝ) else 0) / (N : ℝ) := by
  rfl

/-- `empFreq ω` always lies in `[0, 1]`. -/
theorem empFreq_mem_Icc {N : ℕ} (ω : Fin N → Bool) :
    empFreq ω ∈ Set.Icc (0 : ℝ) 1 := by
  unfold empFreq
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    constructor
    · refine div_nonneg ?_ (le_of_lt hNpos)
      exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [div_le_one hNpos]
      calc
        (∑ j : Fin N, if ω j then (1 : ℝ) else 0)
            ≤ ∑ _j : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => by split_ifs <;> norm_num
        _ = (N : ℝ) := by simp

/-- First iteration of Algorithm 1 as a `PMF RQAEState` driven by a `ShiftedOracle`. -/
noncomputable def firstIterPMF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (O : ShiftedOracle H a) (q ε γ : ℝ) : PMF RQAEState :=
  let N := numShots q ε γ
  let pSum := O.successProb (b1 q) 0
  let pDiff := O.successProb (-b1 q) 0
  let dist := Cslib.Probability.PMF.pi (fun _ : Fin N =>
    firstShotPMF pSum pDiff (O.successProb_mem_Icc (b1 q) 0) (O.successProb_mem_Icc (-b1 q) 0))
  dist.map fun ω =>
    { interval := firstStep (b1 q) (epsPStep q ε γ)
        (empFreq (fun j => (ω j).1)) (empFreq (fun j => (ω j).2))
      kHist := [0] }

/-- One iteration of the `while ε^a > ε` loop of Algorithm 1 (`main.tex:453-468`) as a
Markov transition `RQAEState → PMF RQAEState`. Once `s.epsA ≤ ε`, the state is absorbing. -/
noncomputable def stepPMF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (O : ShiftedOracle H a) (q ε γ : ℝ) (s : RQAEState) : PMF RQAEState := by
  classical
  exact if s.epsA ≤ ε then
    PMF.pure s
  else
    let b := -s.aMin
    let k := nextK q ε s.epsA
    let N := numShots q ε γ
    let p := O.successProb b k
    let dist := Cslib.Probability.PMF.pi (fun _ : Fin N =>
      bernoulliPMF p (O.successProb_mem_Icc b k))
    dist.map fun ω =>
      s.advance k (followingStep b k (epsPStep q ε γ) (empFreq ω))

/-- Iterating a Markov transition `step` `r` times from an initial distribution `μ`. -/
noncomputable def iterBind {α : Type*} (step : α → PMF α) : ℕ → PMF α → PMF α
  | 0, μ => μ
  | r + 1, μ => iterBind step r (μ.bind step)

/-- The deterministic maximum number of iterations `M(q, ε) = ⌈T(q, ε)⌉ - 1` strictly below
`T(q, ε)`. -/
noncomputable def maxIterNat (q ε : ℝ) : ℕ :=
  Nat.ceil (maxIter q ε) - 1

/-- Whenever `1 < maxIter q ε`, `1 ≤ maxIterNat q ε` and `(maxIterNat q ε : ℝ) < maxIter q ε`. -/
theorem maxIterNat_bounds {q ε : ℝ} (hT : 1 < maxIter q ε) :
    1 ≤ maxIterNat q ε ∧ (maxIterNat q ε : ℝ) < maxIter q ε := by
  unfold maxIterNat
  have hceil2 : 2 ≤ Nat.ceil (maxIter q ε) := by
    have h1 : 1 < Nat.ceil (maxIter q ε) := Nat.lt_ceil.mpr (by exact_mod_cast hT)
    omega
  constructor
  · omega
  · have hlt : (Nat.ceil (maxIter q ε) : ℝ) < maxIter q ε + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hsub : ((Nat.ceil (maxIter q ε) - 1 : ℕ) : ℝ) = (Nat.ceil (maxIter q ε) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    linarith

/-- Whenever `1 < maxIter q ε`, `(maxIterNat q ε : ℝ) + 1 = Nat.ceil (maxIter q ε)`. -/
theorem maxIterNat_add_one {q ε : ℝ} (hT : 1 < maxIter q ε) :
    (maxIterNat q ε : ℝ) + 1 = (Nat.ceil (maxIter q ε) : ℝ) := by
  unfold maxIterNat
  have hceil1 : 1 ≤ Nat.ceil (maxIter q ε) :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  rw [Nat.cast_sub hceil1, Nat.cast_one]
  ring

/-- Full Algorithm 1 (`alg:RQAE`) execution distribution as a `PMF RQAEState`: runs iteration 1
followed by `maxIterNat q ε - 1` loop steps. As proved in `Bounds.lean`, every state in the support
terminates (`s.epsA ≤ ε`) within `maxIterNat q ε` iterations, so running additional loop steps
leaves the distribution unchanged. -/
noncomputable def rqaePMF {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (O : ShiftedOracle H a) (q ε γ : ℝ) : PMF RQAEState :=
  iterBind (stepPMF O q ε γ) (maxIterNat q ε - 1) (firstIterPMF O q ε γ)

/-- `iterBind` at `0` steps is the initial distribution. -/
@[simp]
theorem iterBind_zero {α : Type*} (step : α → PMF α) (μ : PMF α) :
    iterBind step 0 μ = μ := by
  rfl

/-- `iterBind` at `r + 1` steps binds `step` once and iterates `r` more times. -/
@[simp]
theorem iterBind_succ {α : Type*} (step : α → PMF α) (r : ℕ) (μ : PMF α) :
    iterBind step (r + 1) μ = iterBind step r (μ.bind step) := by
  rfl

/-- Right-unfolding of `iterBind`: `r + 1` steps equals `r` steps followed by `step`. -/
theorem iterBind_succ_right {α : Type*} (step : α → PMF α) (r : ℕ) (μ : PMF α) :
    iterBind step (r + 1) μ = (iterBind step r μ).bind step := by
  induction r generalizing μ with
  | zero => rfl
  | succ r ih => rw [iterBind_succ, ih, iterBind_succ]

/-- Equation lemma for `rqaePMF`. -/
theorem rqaePMF_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (O : ShiftedOracle H a) (q ε γ : ℝ) :
    rqaePMF O q ε γ = iterBind (stepPMF O q ε γ) (maxIterNat q ε - 1) (firstIterPMF O q ε γ) := by
  rfl

/-- Equation lemma for `firstIterPMF`. -/
theorem firstIterPMF_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (O : ShiftedOracle H a) (q ε γ : ℝ) :
    firstIterPMF O q ε γ =
      (Cslib.Probability.PMF.pi (fun _ : Fin (numShots q ε γ) =>
        firstShotPMF (O.successProb (b1 q) 0) (O.successProb (-b1 q) 0)
          (O.successProb_mem_Icc (b1 q) 0) (O.successProb_mem_Icc (-b1 q) 0))).map fun ω =>
        { interval := firstStep (b1 q) (epsPStep q ε γ)
            (empFreq (fun j => (ω j).1)) (empFreq (fun j => (ω j).2))
          kHist := [0] } := by
  rfl

/-- When `s.epsA ≤ ε`, `stepPMF` is absorbing (`PMF.pure s`). -/
theorem stepPMF_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (O : ShiftedOracle H a) (q ε γ : ℝ) {s : RQAEState} (hs : s.epsA ≤ ε) :
    stepPMF O q ε γ s = PMF.pure s := by
  unfold stepPMF
  simp [hs]

/-- When `ε < s.epsA`, `stepPMF` draws `numShots q ε γ` Bernoulli samples from the amplified state
with shift `-s.aMin` and exponent `nextK q ε s.epsA`. -/
theorem stepPMF_of_gt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a : ℝ} (O : ShiftedOracle H a) (q ε γ : ℝ) {s : RQAEState} (hs : ε < s.epsA) :
    stepPMF O q ε γ s =
      (Cslib.Probability.PMF.pi (fun _ : Fin (numShots q ε γ) =>
        bernoulliPMF (O.successProb (-s.aMin) (nextK q ε s.epsA))
          (O.successProb_mem_Icc (-s.aMin) (nextK q ε s.epsA)))).map fun ω =>
        s.advance (nextK q ε s.epsA)
          (followingStep (-s.aMin) (nextK q ε s.epsA) (epsPStep q ε γ) (empFreq ω)) := by
  unfold stepPMF
  simp [not_le.mpr hs]

end Papers.arxiv_2204_13641
