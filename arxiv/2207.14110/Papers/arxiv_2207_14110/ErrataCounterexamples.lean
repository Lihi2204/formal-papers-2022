module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge González-Camus, "Well-posedness for
   Cauchy fractional problems involving discrete convolution operators", arXiv:2207.14110v2,
   https://arxiv.org/abs/2207.14110. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14110.NonlinearApplications

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Genuine-Carrier Counterexamples for Compiled Source Discrepancies

Formal counterexamples on canonical carriers (`ConvL1`, `lpSeq ∞`, `Measure.count`, `ℝ`)
demonstrating the exact failure of each literal discrepancy in Jorge González-Camus,
*Well-posedness for Cauchy fractional problems involving discrete convolution operators*
(`arXiv:2207.14110v2`), in Lean with standard Lean axioms.

## Main declarations

* `erratum_euler_semigroup_sign`: negative coordinate `(exp (1 • (-fwdEulerKernel))) (-1) < 0`
  and failure of `IsMarkovSemigroup` for `-fwdEulerKernel` (`-Δ`).
* `erratum_wright_truncation_gap`: strict underestimation
  `∫ τ in Set.Ioo (0 : ℝ) 1, mainardiWrightReal (1 / 2) τ < 1` when truncating `(0, ∞)` to `(0, t)`.
* `erratum_unshifted_resolvent_comparison`: failure of the unshifted comparison bounds
  `S_β(t) φ ≤ S_β^ρ(t) φ` and `P_β(t) φ ≤ P_β^ρ(t) φ` at `b = 0`, `β = 1`, `ρ = 1`, `t = 1`,
  `φ = lpConstOne`.
* `erratum_pointwise_resolvent_comparison_fails`: failure of the pointwise RHS `S_β^ρ(t) φ(n)` and
  `P_β^ρ(t) φ(n)` in Proposition 3.2 for non-constant `φ = lpConstOne - lpDeltaZero ∈ LSet 1` at
  a spatial minimum `n = 0` (`b = -bwdEulerKernel`, `β = 1`, `ρ = 1`, `t = 1`).
* `erratum_unshifted_fixedpoint_escapes_LSet`: escape from `LSet 1` under the unshifted mild
  operator `mildCoord 0 1 1 (shiftedNonlin 1 (fun _ _ ↦ 0)) lpConstOne`, contrasted with
  invariance under `shiftedMildCoord`.
* `fUnbdd`, `erratum_unbounded_deriv_zero_antitone`,
  `erratum_unbounded_deriv_zero_antitone_nonunique`: smooth concave nonlinearity
  `fUnbdd x s = -s + (1 / 2) * (1 - Real.exp (-Real.exp (-x) * s))` satisfying every explicit
  hypothesis of Lemma 3.1 (with `ρ = 1` on `γ = 1`) and Theorem 3.3 (including antitone
  `x ↦ ∂_s f(x, 0)`), yet having unbounded `∂_s f(x, 0)` as `x → -∞` and admitting two distinct
  continuous `LSet 1`-valued mild solutions (`0` and `upperLimit`) for `b = -bwdEulerKernel`,
  `β = 1`, `c = 1`, `φ = 0`.
* `erratum_power_factor_identity_fails`: failure of `γ * (r - γ ^ p) = γ ^ (1 / p) * (r - γ)`
  at `γ = 2`, `p = 2`, `r = 1`.
* `erratum_power_equilibrium_threshold_fails`: failure of `f(x, γ) ≤ 0` when `r ≤ γ ^ (1 / p)`
  instead of `r ≤ γ ^ p` at `γ = 1 / 4`, `p = 2`, `r = 1 / 2`.
* `erratum_fisherKpp_lower_bound_needed`: failure of Lemma 3.1's `ρ + ∂_s f(x, γ) ≥ 0` for a
  smooth, strictly increasing, bounded habitat `r(x) = -2 + 3 / (1 + exp (-x))` with
  `r(∞) = 1 = γ` when the lower bound `-γ ≤ r(x)` is omitted.

## Source correspondence

* `main.tex`: line 302 (Euler semigroup generator sign; also lines 272, 278, 667), lines
  409, 413, 422, 426 (subordination upper limit `t` vs `∞` and `t ^ (β - 1)` prefactor), lines
  429–436 (Proposition 3.2, Eqs. (3.8)–(3.9)), line 466 (Eq. (3.10)), lines 460–462, 558–569
  (Theorem 3.3, unbounded `∂_s f(x, 0)`, monotonicity reversal, and non-uniqueness), and lines
  699–714 (Section 4.2, power prefactor identity, equilibrium threshold `r(∞) = γ ^ p`, and lower
  bound `-γ ^ p ≤ r(x)`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Euler Semigroup Generator Sign (`main.tex` line 302) -/

/-- Counterexample to `main.tex` line 302: for `fwdEulerKernel = δ_{-1} - δ_0` (`Δ`), the
opposite-sign generator `-fwdEulerKernel` (`-Δ = δ_0 - δ_{-1}`) has strictly negative `(-1)`-st
semigroup kernel coordinate at `t = 1` and fails to generate a Markovian semigroup on
`MeasureTheory.Lp ℝ 1 (Measure.count : Measure ℤ)`. -/
theorem erratum_euler_semigroup_sign :
    (NormedSpace.exp ((1 : ℝ) • (-fwdEulerKernel))).ofConv (Multiplicative.ofAdd (-1)) < 0 ∧
      ¬ IsMarkovSemigroup Measure.count (convLpOneSemigroup (-fwdEulerKernel)) := by
  have hneg :
      (NormedSpace.exp ((1 : ℝ) • (-fwdEulerKernel))).ofConv (Multiplicative.ofAdd (-1)) < 0 := by
    rw [ofConv_exp_smul_neg_fwdEulerKernel]
    simp only [Int.reduceLE, ↓reduceIte, Int.reduceNeg, Int.toNat_one, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one, mul_neg, mul_one, Left.neg_neg_iff]
    exact Real.exp_pos 1
  refine ⟨hneg, fun hM ↦ ?_⟩
  have hnn :=
    ((isMarkovSemigroup_convLpOneSemigroup_iff (-fwdEulerKernel)).mp hM 1 zero_le_one).1 (-1)
  linarith

/-! ### 2. Subordination Integral Upper Limit (`main.tex` lines 409, 413, 422, 426) -/

/-- Counterexample to the finite upper limit `∫_0^t` in Eq. (3.3) (`main.tex` line 409):
at `b = 0`, `β = 1 / 2`, `t = 1`, the half-line resolvent kernel equals `1`, whereas truncating
the Mainardi–Wright integral to `(0, 1)` yields a value strictly less than `1`. -/
theorem erratum_wright_truncation_gap :
    (∫ τ in Set.Ioo (0 : ℝ) 1, mainardiWrightReal (1 / 2) τ) < 1 ∧
      resolventKernel 0 (1 / 2) 1 = 1 := by
  have hβ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hβ1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hker : resolventKernel (0 : ConvL1) (1 / 2) 1 = 1 := by
    rw [resolventKernel_of_ne_one (0 : ConvL1) hβ1.ne 1]
    simp only [smul_zero, NormedSpace.exp_zero, integral_smul_const,
      integral_mainardiWrightReal_Ioi hβ0 hβ1, one_smul]
  have hint : IntegrableOn (mainardiWrightReal (1 / 2)) (Set.Ioi 0) :=
    integrableOn_mainardiWrightReal_Ioi hβ0 hβ1
  have hint_left : IntegrableOn (mainardiWrightReal (1 / 2)) (Set.Ioc 0 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hint_right : IntegrableOn (mainardiWrightReal (1 / 2)) (Set.Ioi 1) :=
    hint.mono_set (Ioi_subset_Ioi zero_le_one)
  have hunion :
      (∫ τ in Set.Ioc (0 : ℝ) 1, mainardiWrightReal (1 / 2) τ) +
        (∫ τ in Set.Ioi 1, mainardiWrightReal (1 / 2) τ) = 1 := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint_left hint_right,
      Ioc_union_Ioi_eq_Ioi zero_le_one, integral_mainardiWrightReal_Ioi hβ0 hβ1]
  have htail_pos : 0 < ∫ τ in Set.Ioi (1 : ℝ), mainardiWrightReal (1 / 2) τ := by
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] mainardiWrightReal (1 / 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
      exact (mainardiWrightReal_pos hβ0 hβ1 (by linarith [mem_Ioi.mp hτ])).le
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint_right]
    have hsupp : Function.support (mainardiWrightReal (1 / 2)) ∩ Set.Ioi 1 = Set.Ioi 1 := by
      ext τ
      simp only [mem_inter_iff, Function.mem_support, ne_eq, and_iff_right_iff_imp]
      intro hτ
      exact (mainardiWrightReal_pos hβ0 hβ1 (by linarith [mem_Ioi.mp hτ])).ne'
    rw [hsupp, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  rw [← integral_Ioc_eq_integral_Ioo]
  exact ⟨by linarith, hker⟩

/-! ### 3. Unshifted and Pointwise Resolvent Comparison (`main.tex` lines 429–436) -/

/-- Counterexample to Eqs. (3.8) and (3.9) (`main.tex` lines 431, 435) without the `-ρ I` generator
shift: for `b = 0` (which generates the trivial Markovian semigroup `I`), `β = 1`, `ρ = 1`,
`t = 1`, and `φ = lpConstOne ∈ LSet 1`, both unshifted resolvent operators evaluate to `1` while
the scalar `-ρ I` resolvents equal `Real.exp (-1) < 1`. -/
theorem erratum_unshifted_resolvent_comparison :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup 0) ∧
      lpConstOne ∈ LSet 1 ∧
      scalarResolvent 1 1 1 < (convOp ∞ (resolventKernel 0 1 1) lpConstOne) 0 ∧
      scalarIntegralResolvent 1 1 1 <
        (convOp ∞ (integralResolventKernel 0 1 1) lpConstOne) 0 := by
  have hM : IsMarkovSemigroup Measure.count (convLpOneSemigroup 0) := by
    rw [isMarkovSemigroup_convLpOneSemigroup_iff]
    intro t _
    simp only [smul_zero, NormedSpace.exp_zero, norm_one, and_true]
    intro n
    rw [← deltaMass_zero_eq_one, ofConv_deltaMass_apply]
    split_ifs <;> norm_num
  have hφ : lpConstOne ∈ LSet 1 := by
    simpa only [one_smul] using const_mem_LSet (γ := 1) (c := 1) zero_le_one le_rfl
  have hexp : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine ⟨hM, hφ, ?_, ?_⟩
  · rw [scalarResolvent_one, resolventKernel_one, smul_zero, NormedSpace.exp_zero, map_one,
      one_apply_eq_self, lpConstOne_apply]
    simpa only [neg_mul, one_mul] using hexp
  · rw [scalarIntegralResolvent_one, integralResolventKernel_one, smul_zero,
      NormedSpace.exp_zero, map_one, one_apply_eq_self, lpConstOne_apply]
    simpa only [neg_mul, one_mul] using hexp

/-- Counterexample to the pointwise RHS `S_β^ρ(t) φ(n)` and `P_β^ρ(t) φ(n)` in Proposition 3.2
(`main.tex` lines 429–436), even after inserting the `-ρ I` shift: for `b = -bwdEulerKernel`,
`β = 1`, `ρ = 1`, `t = 1`, and the non-constant initial datum `φ = lpConstOne - lpDeltaZero ∈
LSet 1`, at the spatial minimum `n = 0` (`φ 0 = 0`) the scalar RHS equals `0` whereas both shifted
resolvent operators evaluate to a strictly positive value. -/
theorem erratum_pointwise_resolvent_comparison_fails :
    IsMarkovSemigroup Measure.count (convLpOneSemigroup (-bwdEulerKernel)) ∧
      (lpConstOne - lpDeltaZero) ∈ LSet 1 ∧
      scalarResolvent 1 1 1 * (lpConstOne - lpDeltaZero) 0 <
        (convOp ∞ (resolventKernel (-bwdEulerKernel - (1 : ℝ) • 1) 1 1)
          (lpConstOne - lpDeltaZero)) 0 ∧
      scalarIntegralResolvent 1 1 1 * (lpConstOne - lpDeltaZero) 0 <
        (convOp ∞ (integralResolventKernel (-bwdEulerKernel - (1 : ℝ) • 1) 1 1)
          (lpConstOne - lpDeltaZero)) 0 := by
  let φ : lpSeq ∞ := lpConstOne - lpDeltaZero
  have hφ : φ ∈ LSet 1 := by
    rw [mem_LSet_iff]
    intro n
    simp only [φ, lp.coeFn_sub, Pi.sub_apply, lpConstOne_apply, lpDeltaZero_apply]
    split_ifs <;> norm_num
  have hφ0 : φ 0 = 0 := by
    simp [φ, lpConstOne_apply, lpDeltaZero_apply]
  have hker_pos :
      0 < (convOp ∞ (NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel - (1 : ℝ) • 1))) φ) 0 := by
    rw [convOp_apply_eval, exp_smul_sub_smul_one]
    have hterm_nn : ∀ j : ℤ, 0 ≤ (Real.exp (-(1 : ℝ)) •
        NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))).ofConv (Multiplicative.ofAdd (0 - j)) *
        φ j := by
      intro j
      rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
        ofConv_exp_smul_neg_bwdEulerKernel]
      refine mul_nonneg (mul_nonneg (Real.exp_pos _).le ?_) ((mem_LSet_iff 1 φ).mp hφ j).1
      split_ifs <;> positivity
    have hsumm : Summable fun j : ℤ ↦ (Real.exp (-(1 : ℝ)) •
        NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))).ofConv (Multiplicative.ofAdd (0 - j)) *
        φ j := by
      refine Summable.of_nonneg_of_le hterm_nn (fun j ↦ ?_)
        (((Equiv.subLeft (0 : ℤ)).summable_iff.2
          (summable_norm_ofConv_int (Real.exp (-(1 : ℝ)) •
            NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))))).mul_right 1)
      have hle : φ j ≤ 1 := ((mem_LSet_iff 1 φ).mp hφ j).2
      have hk0 : 0 ≤ (Real.exp (-(1 : ℝ)) •
          NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))).ofConv (Multiplicative.ofAdd (0 - j)) := by
        rw [DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
          ofConv_exp_smul_neg_bwdEulerKernel]
        refine mul_nonneg (Real.exp_pos _).le ?_
        split_ifs <;> positivity
      calc (Real.exp (-(1 : ℝ)) •
              NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))).ofConv (Multiplicative.ofAdd (0 - j)) *
            φ j
          ≤ (Real.exp (-(1 : ℝ)) •
              NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))).ofConv (Multiplicative.ofAdd (0 - j)) *
            1 := mul_le_mul_of_nonneg_left hle hk0
        _ ≤ ‖(Real.exp (-(1 : ℝ)) •
              NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))).ofConv
              (Multiplicative.ofAdd (0 - j))‖ * 1 := by
            rw [Real.norm_of_nonneg hk0]
    have hle_j : (Real.exp (-(1 : ℝ)) •
        NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))).ofConv (Multiplicative.ofAdd (0 - (-1))) *
        φ (-1) ≤
        ∑' j : ℤ, (Real.exp (-(1 : ℝ)) •
          NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))).ofConv (Multiplicative.ofAdd (0 - j)) *
          φ j := hsumm.le_tsum (-1) fun j _ ↦ hterm_nn j
    have hj_pos : 0 < (Real.exp (-(1 : ℝ)) •
        NormedSpace.exp ((1 : ℝ) • (-bwdEulerKernel))).ofConv (Multiplicative.ofAdd (0 - (-1))) *
        φ (-1) := by
      have hφm1 : φ (-1) = 1 := by
        simp [φ, lpConstOne_apply, lpDeltaZero_apply]
      rw [hφm1, mul_one, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
        ofConv_exp_smul_neg_bwdEulerKernel]
      simp only [sub_neg_eq_add, zero_add, Int.reduceLE, ↓reduceIte, Int.toNat_one, pow_one,
        Nat.factorial_one, Nat.cast_one, div_one, mul_one]
      positivity
    simpa only [neg_mul, mul_one] using hj_pos.trans_le hle_j
  refine ⟨isMarkovSemigroup_neg_bwdEulerKernel, hφ, ?_, ?_⟩
  · rw [hφ0, mul_zero, resolventKernel_one]
    exact hker_pos
  · rw [hφ0, mul_zero, integralResolventKernel_one]
    exact hker_pos

/-! ### 4. Unshifted Fixed-Point Operator Escaping $\mathcal{L}_\gamma$ (`main.tex` line 466) -/

/-- Counterexample to Eq. (3.10) (`main.tex` line 466) without the `-ρ I`
generator shift: for `b = 0`, `β = 1`, `ρ = 1`, `γ = 1`, `c = 1`, `f = 0`, and `φ = lpConstOne ∈
LSet 1`, evaluating the unshifted coordinatewise mild operator `mildCoord 0 1 1 (shiftedNonlin 1
(fun _ _ ↦ 0)) lpConstOne` on the constant trajectory `t ↦ lpConstOne` at `t = 1` gives `2 > 1`
(violating membership in `LSet 1`), whereas `shiftedMildCoord` remains in `LSet 1`. -/
theorem erratum_unshifted_fixedpoint_escapes_LSet :
    lpConstOne ∈ LSet 1 ∧
      1 < (mildCoord 0 1 1 (shiftedNonlin 1 (fun _ _ ↦ 0)) lpConstOne
        (fun _ ↦ lpConstOne) 1) 0 ∧
      shiftedMildCoord 0 1 1 1 (fun _ _ ↦ 0) lpConstOne (fun _ ↦ lpConstOne) 1 ∈ LSet 1 := by
  let f₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let u₀ : ℝ → lpSeq ∞ := fun _ ↦ lpConstOne
  have hφ : lpConstOne ∈ LSet 1 := by
    simpa only [one_smul] using const_mem_LSet (γ := 1) (c := 1) zero_le_one le_rfl
  have hbdd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℤ,
      |shiftedNonlin 1 f₀ (j - 1 * s) (u₀ s j)| ≤ 1 := by
    intro s _ j
    simp [f₀, u₀, shiftedNonlin_def]
  have hunshifted :
      1 < (mildCoord 0 1 1 (shiftedNonlin 1 f₀) lpConstOne u₀ 1) 0 := by
    rw [mildCoord_apply (0 : ConvL1) zero_lt_one le_rfl 1 (shiftedNonlin 1 f₀) lpConstOne u₀
      zero_le_one hbdd 0, mildCoordVal_def]
    have hfirst : (convOp ∞ (resolventKernel (0 : ConvL1) 1 1) lpConstOne) 0 = 1 := by
      rw [resolventKernel_one, smul_zero, NormedSpace.exp_zero, map_one,
        one_apply_eq_self, lpConstOne_apply]
    have hintegrand : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (∑' j : ℤ, (integralResolventKernel (0 : ConvL1) 1 (1 - s)).ofConv
          (Multiplicative.ofAdd (0 - j)) * shiftedNonlin 1 f₀ (j - 1 * s) (u₀ s j)) = 1 := by
      intro s _
      rw [tsum_eq_single (0 : ℤ)]
      · rw [integralResolventKernel_one, smul_zero, NormedSpace.exp_zero, ← deltaMass_zero_eq_one]
        simp [f₀, u₀, shiftedNonlin_def]
      · intro j hj
        rw [integralResolventKernel_one, smul_zero, NormedSpace.exp_zero, ← deltaMass_zero_eq_one,
          ofConv_deltaMass_apply, ite_eq_right (by omega : 0 - j ≠ 0), zero_mul]
    rw [hfirst, setIntegral_congr_fun measurableSet_Ioo hintegrand, setIntegral_const,
      Measure.real, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
    norm_num
  have hshifted : shiftedMildCoord 0 1 1 1 f₀ lpConstOne u₀ 1 ∈ LSet 1 := by
    rw [mem_LSet_iff]
    intro n
    rw [shiftedMildCoord_apply (0 : ConvL1) 1 zero_lt_one le_rfl 1 f₀ lpConstOne u₀
      zero_le_one hbdd n]
    have hker0 : (0 : ConvL1) - (1 : ℝ) • 1 = -(1 : ℝ) • (1 : ConvL1) := by simp
    have hfirst :
        (convOp ∞ (resolventKernel ((0 : ConvL1) - (1 : ℝ) • 1) 1 1) lpConstOne) n =
          Real.exp (-1) := by
      rw [hker0, resolventKernel_neg_smul_one 1 zero_lt_one le_rfl 1, scalarResolvent_one,
        map_smul, smul_apply, map_one, one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, lpConstOne_apply]
      norm_num
    have hintegrand : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (∑' j : ℤ, (integralResolventKernel ((0 : ConvL1) - (1 : ℝ) • 1) 1 (1 - s)).ofConv
          (Multiplicative.ofAdd (n - j)) * shiftedNonlin 1 f₀ (j - 1 * s) (u₀ s j)) =
          Real.exp (s - 1) := by
      intro s hs
      have hs0 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2.le
      rw [tsum_eq_single n]
      · rw [hker0, integralResolventKernel_neg_smul_one 1 zero_lt_one le_rfl hs0,
          scalarIntegralResolvent_one, DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
          ← deltaMass_zero_eq_one, ofConv_deltaMass_apply, sub_self, ite_eq_left rfl]
        simp only [f₀, u₀, shiftedNonlin_def, lpConstOne_apply, mul_one, add_zero,
          show -(1 : ℝ) * (1 - s) = s - 1 by ring]
      · intro j hj
        rw [hker0, integralResolventKernel_neg_smul_one 1 zero_lt_one le_rfl hs0,
          DiscreteConvolution.MonoidLpOneAlgebra.ofConv_smul_apply,
          ← deltaMass_zero_eq_one, ofConv_deltaMass_apply, ite_eq_right (sub_ne_zero.mpr hj.symm),
          mul_zero, zero_mul]
    have hftc : (∫ s in Set.Ioo (0 : ℝ) 1, Real.exp (s - 1)) = 1 - Real.exp (-1) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ Real.exp (t - 1)) (Real.exp (s - 1)) s := fun s _ ↦ by
        simpa only [mul_one] using ((hasDerivAt_id' s).sub_const (1 : ℝ)).exp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 1)]
      norm_num
    rw [hfirst, setIntegral_congr_fun measurableSet_Ioo hintegrand, hftc]
    exact ⟨by linarith [Real.exp_pos (-1 : ℝ)], by linarith⟩
  exact ⟨hφ, hunshifted, hshifted⟩

/-! ### 5. Unbounded $\partial_s f(x, 0)$ and Non-Uniqueness (`main.tex` lines 460–462, 558–569) -/

/-- Smooth concave nonlinearity `fUnbdd x s = -s + (1 / 2) * (1 - Real.exp (-Real.exp (-x) * s))`
satisfying every explicit hypothesis of Lemma 3.1 (with `ρ = 1` on `γ = 1`) and Theorem 3.3
with antitone `x ↦ ∂_s f(x, 0)`, while `∂_s f(x, 0) → +∞` as `x → -∞`. -/
def fUnbdd (x s : ℝ) : ℝ := -s + (1 / 2 : ℝ) * (1 - Real.exp (-Real.exp (-x) * s))

/-- Definitional unfolding of `fUnbdd`. -/
lemma f_unbdd_def (x s : ℝ) :
    fUnbdd x s = -s + (1 / 2 : ℝ) * (1 - Real.exp (-Real.exp (-x) * s)) := by rfl

/-- Pointwise evaluation of `fUnbdd`. -/
@[simp] theorem f_unbdd_apply (x s : ℝ) :
    fUnbdd x s = -s + (1 / 2 : ℝ) * (1 - Real.exp (-Real.exp (-x) * s)) := by rfl

private lemma hasDerivAt_fUnbdd (x s : ℝ) :
    HasDerivAt (fUnbdd x) (-1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * s))
      s := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -Real.exp (-x) * t) (-Real.exp (-x)) s := by
    simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-Real.exp (-x))
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-Real.exp (-x) * t))
      (Real.exp (-x) * Real.exp (-Real.exp (-x) * s)) s := by
    have h1 := (hasDerivAt_const s (1 : ℝ)).fun_sub hlin.exp
    exact h1.congr_deriv (by ring)
  have hfull := (hasDerivAt_id' s).neg.fun_add (hexp.const_mul (1 / 2 : ℝ))
  exact (hfull.congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ (f_unbdd_def x t).symm)

private lemma derivWithin_fUnbdd_zero (x : ℝ) :
    derivWithin (fUnbdd x) (Set.Icc 0 1) 0 = -1 + (1 / 2 : ℝ) * Real.exp (-x) := by
  have hd : HasDerivWithinAt (fUnbdd x)
      (-1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * 0)) (Set.Icc 0 1) 0 :=
    (hasDerivAt_fUnbdd x 0).hasDerivWithinAt
  rw [hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl, zero_le_one⟩)]
  simp

private lemma derivWithin_fUnbdd_one (x : ℝ) :
    derivWithin (fUnbdd x) (Set.Icc 0 1) 1 =
      -1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x)) := by
  have hd : HasDerivWithinAt (fUnbdd x)
      (-1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * 1)) (Set.Icc 0 1) 1 :=
    (hasDerivAt_fUnbdd x 1).hasDerivWithinAt
  rw [hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 1 ⟨zero_le_one, le_rfl⟩)]
  simp

/-- Counterexample to `main.tex` lines 460–462 and 558–569: `fUnbdd` satisfies every explicit
hypothesis of Lemma 3.1 (with `ρ = 1` on `γ = 1`) and Theorem 3.3 (joint measurability, `C^1`
and concave in `s ∈ [0, 1]`, `f(x, 0) = 0`, `1 + ∂_s f(x, 1) ≥ 0`, `f(x, 1) ≤ 0`, and antitone
`x ↦ ∂_s f(x, 0)`), yet `x ↦ ∂_s f(x, 0)` is unbounded above as `x → -∞`, invalidating the
Gronwall constant `∂_s F(n, 0)` on `ℤ_-`. -/
theorem erratum_unbounded_deriv_zero_antitone :
    Measurable (Function.uncurry fUnbdd) ∧
      (∀ x : ℝ, ContDiffOn ℝ 1 (fUnbdd x) (Set.Icc 0 1)) ∧
      (∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 1) (fUnbdd x)) ∧
      (∀ x : ℝ, fUnbdd x 0 = 0) ∧
      (∀ x : ℝ, 0 ≤ 1 + derivWithin (fUnbdd x) (Set.Icc 0 1) 1) ∧
      (∀ x : ℝ, fUnbdd x 1 ≤ 0) ∧
      Antitone (fun x : ℝ ↦ derivWithin (fUnbdd x) (Set.Icc 0 1) 0) ∧
      ¬ BddAbove (Set.range fun x : ℝ ↦ derivWithin (fUnbdd x) (Set.Icc 0 1) 0) := by
  have hmeas : Measurable (Function.uncurry fUnbdd) := by
    have hcont : Continuous (Function.uncurry fUnbdd) := by
      unfold Function.uncurry
      simp_rw [f_unbdd_def]
      fun_prop
    exact hcont.measurable
  have hc1 : ∀ x : ℝ, ContDiffOn ℝ 1 (fUnbdd x) (Set.Icc 0 1) := by
    intro x
    have hcd : ContDiff ℝ 1 (fUnbdd x) := by
      rw [show fUnbdd x =
          fun s : ℝ ↦ -s + (1 / 2 : ℝ) * (1 - Real.exp (-Real.exp (-x) * s)) from rfl]
      fun_prop
    exact hcd.contDiffOn
  have hconc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 1) (fUnbdd x) := by
    intro x
    have hderiv_eq : EqOn (deriv (fUnbdd x))
        (fun s : ℝ ↦ -1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * s))
        (Set.Ioo 0 1) :=
      fun s _ ↦ (hasDerivAt_fUnbdd x s).deriv
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) (hc1 x).continuousOn ?_ ?_ ?_
    · exact fun s _ ↦ (hasDerivAt_fUnbdd x s).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      refine (differentiableOn_congr hderiv_eq).mpr fun s _ ↦ ?_
      have hlin : HasDerivAt (fun t : ℝ ↦ -Real.exp (-x) * t) (-Real.exp (-x)) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-Real.exp (-x))
      have hd2 : HasDerivAt
          (fun t : ℝ ↦ -1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * t))
          (-((1 / 2 : ℝ) * (Real.exp (-x)) ^ 2 * Real.exp (-Real.exp (-x) * s))) s := by
        have h2 := (hasDerivAt_const s (-1 : ℝ)).fun_add
          (hlin.exp.const_mul ((1 / 2 : ℝ) * Real.exp (-x)))
        exact h2.congr_deriv (by ring)
      exact hd2.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      dsimp only [Function.iterate_succ, Function.iterate_zero, Function.id_def,
        Function.comp_def]
      have hd_within : deriv (deriv (fUnbdd x)) s =
          deriv (fun t : ℝ ↦ -1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * t))
            s :=
        Filter.EventuallyEq.deriv_eq
          (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun t ht ↦ hderiv_eq ht)
      rw [hd_within]
      have hlin : HasDerivAt (fun t : ℝ ↦ -Real.exp (-x) * t) (-Real.exp (-x)) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (-Real.exp (-x))
      have hd2 : HasDerivAt
          (fun t : ℝ ↦ -1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * t))
          (-((1 / 2 : ℝ) * (Real.exp (-x)) ^ 2 * Real.exp (-Real.exp (-x) * s))) s := by
        have h2 := (hasDerivAt_const s (-1 : ℝ)).fun_add
          (hlin.exp.const_mul ((1 / 2 : ℝ) * Real.exp (-x)))
        exact h2.congr_deriv (by ring)
      rw [hd2.deriv]
      have hpos : 0 ≤ (1 / 2 : ℝ) * (Real.exp (-x)) ^ 2 * Real.exp (-Real.exp (-x) * s) := by
        positivity
      linarith
  have hrho : ∀ x : ℝ, 0 ≤ 1 + derivWithin (fUnbdd x) (Set.Icc 0 1) 1 := by
    intro x
    rw [derivWithin_fUnbdd_one x]
    have hpos : 0 ≤ (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x)) := by positivity
    linarith
  have hanti : Antitone (fun x : ℝ ↦ derivWithin (fUnbdd x) (Set.Icc 0 1) 0) := by
    intro x y hxy
    dsimp only
    rw [derivWithin_fUnbdd_zero x, derivWithin_fUnbdd_zero y]
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  have hunbdd : ¬ BddAbove (Set.range fun x : ℝ ↦ derivWithin (fUnbdd x) (Set.Icc 0 1) 0) := by
    rintro ⟨M, hM⟩
    let B : ℝ := max (2 * (M + 2)) 1
    let x : ℝ := -Real.log B
    have hB : 0 < B := by positivity
    have hle : derivWithin (fUnbdd x) (Set.Icc 0 1) 0 ≤ M := hM ⟨x, rfl⟩
    rw [derivWithin_fUnbdd_zero] at hle
    have hexp : Real.exp (-x) = B := by simp [x, Real.exp_log hB]
    rw [hexp] at hle
    linarith [le_max_left (2 * (M + 2)) 1]
  refine ⟨hmeas, hc1, hconc, fun x ↦ by simp, hrho, ?_, hanti, hunbdd⟩
  intro x
  simp only [f_unbdd_def, mul_one]
  linarith [Real.exp_pos (-Real.exp (-x))]

private def cubicRamp (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else if s < 1 then 3 * s ^ 2 - 2 * s ^ 3 else 1

private def cubicRampDeriv (s : ℝ) : ℝ :=
  if 0 < s ∧ s < 1 then 6 * s * (1 - s) else 0

private lemma cubicRamp_mem_Icc (s : ℝ) : 0 ≤ cubicRamp s ∧ cubicRamp s ≤ 1 := by
  dsimp only [cubicRamp]
  split_ifs with h0 h1
  · exact ⟨le_rfl, zero_le_one⟩
  · have hs0 : 0 ≤ s := (not_le.mp h0).le
    have hs1 : s ≤ 1 := h1.le
    refine ⟨?_, ?_⟩
    · nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 3 - 2 * s by linarith)]
    · nlinarith [mul_nonneg (sq_nonneg (1 - s)) (show 0 ≤ 1 + 2 * s by linarith)]
  · exact ⟨zero_le_one, le_rfl⟩

private lemma sq_le_cubicRamp {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : s ^ 2 ≤ cubicRamp s := by
  dsimp only [cubicRamp]
  split_ifs with h0 h1
  · have : s = 0 := le_antisymm h0 hs0
    simp [this]
  · nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr h1.le)]
  · nlinarith [show s = 1 from le_antisymm hs1 (not_lt.mp h1)]

private lemma cubicRampDeriv_eq_clamp (s : ℝ) :
    cubicRampDeriv s = 6 * max 0 (min s 1) * (1 - max 0 (min s 1)) := by
  dsimp only [cubicRampDeriv]
  split_ifs with h
  · have hmin : min s 1 = s := min_eq_left h.2.le
    have hmax : max 0 s = s := max_eq_right h.1.le
    rw [hmin, hmax]
  · rcases le_or_gt s 0 with h0 | h0
    · have hmin : min s 1 = s := min_eq_left (h0.trans zero_le_one)
      have hmax : max 0 s = 0 := max_eq_left h0
      rw [hmin, hmax]; ring
    · have h1 : 1 ≤ s := not_lt.mp fun hlt ↦ h ⟨h0, hlt⟩
      have hmin : min s 1 = 1 := min_eq_right h1
      have hmax : max 0 (1 : ℝ) = 1 := max_eq_right zero_le_one
      rw [hmin, hmax]; ring

private lemma cubicRampDeriv_lipschitz (s₁ s₂ : ℝ) :
    |cubicRampDeriv s₁ - cubicRampDeriv s₂| ≤ 6 * |s₁ - s₂| := by
  rw [cubicRampDeriv_eq_clamp, cubicRampDeriv_eq_clamp]
  let c₁ : ℝ := max 0 (min s₁ 1)
  let c₂ : ℝ := max 0 (min s₂ 1)
  have hc₁ : 0 ≤ c₁ ∧ c₁ ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hc₂ : 0 ≤ c₂ ∧ c₂ ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hid : 6 * c₁ * (1 - c₁) - 6 * c₂ * (1 - c₂) = 6 * (c₁ - c₂) * (1 - (c₁ + c₂)) := by ring
  have hcl : |c₁ - c₂| ≤ |s₁ - s₂| := by
    have hmin : |min s₁ 1 - min s₂ 1| ≤ |s₁ - s₂| := by
      rw [abs_le]
      rcases le_total s₁ 1 with h₁ | h₁ <;> rcases le_total s₂ 1 with h₂ | h₂ <;>
        simp only [min_eq_left, min_eq_right, h₁, h₂] <;>
        exact ⟨by linarith [abs_nonneg (s₁ - s₂), neg_le_abs (s₁ - s₂), le_abs_self (s₁ - s₂)],
          by linarith [abs_nonneg (s₁ - s₂), neg_le_abs (s₁ - s₂), le_abs_self (s₁ - s₂)]⟩
    dsimp only [c₁, c₂]
    rw [abs_le] at hmin ⊢
    rcases le_total 0 (min s₁ 1) with h₁ | h₁ <;> rcases le_total 0 (min s₂ 1) with h₂ | h₂ <;>
      simp only [max_eq_left, max_eq_right, h₁, h₂] <;>
      exact ⟨by linarith [hmin.1, hmin.2], by linarith [hmin.1, hmin.2]⟩
  have hfac : |1 - (c₁ + c₂)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  change |6 * c₁ * (1 - c₁) - 6 * c₂ * (1 - c₂)| ≤ 6 * |s₁ - s₂|
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
  calc 6 * |c₁ - c₂| * |1 - (c₁ + c₂)|
      ≤ 6 * |c₁ - c₂| * 1 := mul_le_mul_of_nonneg_left hfac (by positivity)
    _ ≤ 6 * |s₁ - s₂| := by linarith

private lemma hasDerivAt_cubicRamp (s : ℝ) : HasDerivAt cubicRamp (cubicRampDeriv s) s := by
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · have hderiv : cubicRampDeriv s = 0 := by simp [cubicRampDeriv, hs0.not_gt]
    rw [hderiv]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs0] with t ht
    simp [cubicRamp, ht.le]
  · have hderiv : cubicRampDeriv 0 = 0 := by simp [cubicRampDeriv]
    rw [hderiv, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min (ε / 6) (1 / 2), lt_min (by positivity) (by norm_num), fun t ht_ne ht_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at ht_dist
    rw [slope_def_field, Real.dist_eq, sub_zero]
    have hbd_half : |t| < 1 / 2 := (lt_min_iff.mp ht_dist).2
    have hlt1 : t < 1 := by linarith [(abs_lt.mp hbd_half).2]
    have hbd_dist : |t| < ε / 6 := (lt_min_iff.mp ht_dist).1
    have hcr0 : cubicRamp 0 = 0 := by simp [cubicRamp]
    rw [hcr0, sub_zero]
    dsimp only [cubicRamp]
    by_cases h0 : t ≤ 0
    · simp [h0, hε]
    · simp only [h0, ↓reduceIte, hlt1]
      have hne : t ≠ 0 := by simpa using ht_ne
      have hdiv : (3 * t ^ 2 - 2 * t ^ 3) / (t - 0) = t * (3 - 2 * t) := by
        field_simp [hne]; ring
      rw [hdiv, abs_mul]
      have hfac : |3 - 2 * t| ≤ 3 :=
        abs_le.mpr ⟨by linarith [not_le.mp h0], by linarith [not_le.mp h0]⟩
      calc |t| * |3 - 2 * t| ≤ |t| * 3 := mul_le_mul_of_nonneg_left hfac (abs_nonneg t)
        _ < (ε / 6) * 3 := mul_lt_mul_of_pos_right hbd_dist (by norm_num)
        _ < ε := by linarith
  · rcases lt_trichotomy s 1 with hs1 | rfl | hs1
    · have hderiv : cubicRampDeriv s = 6 * s * (1 - s) := by simp [cubicRampDeriv, hs0, hs1]
      rw [hderiv]
      have hpoly : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 2 * t ^ 3) (6 * s * (1 - s)) s := by
        have h := ((hasDerivAt_pow 2 s).const_mul 3).sub ((hasDerivAt_pow 3 s).const_mul 2)
        exact h.congr_deriv (by ring)
      refine hpoly.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs0 hs1] with t ht
      simp [cubicRamp, ht.1.not_ge, ht.2]
    · have hderiv : cubicRampDeriv 1 = 0 := by simp [cubicRampDeriv]
      rw [hderiv, hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (ε / 6) (1 / 2), lt_min (by positivity) (by norm_num), fun t ht_ne ht_dist ↦ ?_⟩
      rw [Real.dist_eq] at ht_dist
      rw [slope_def_field, Real.dist_eq, sub_zero]
      have hgt0 : 0 < t := by linarith [abs_lt.mp ((lt_min_iff.mp ht_dist).2)]
      have hlt2 : t < 2 := by linarith [abs_lt.mp ((lt_min_iff.mp ht_dist).2)]
      have hbd_dist : |t - 1| < ε / 6 := (lt_min_iff.mp ht_dist).1
      have hc1 : cubicRamp 1 = 1 := by simp [cubicRamp]
      rw [hc1]
      dsimp only [cubicRamp]
      split_ifs with h0 h1
      · linarith
      · have hne : t - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using ht_ne)
        have hdiv : (3 * t ^ 2 - 2 * t ^ 3 - 1) / (t - 1) = -(t - 1) * (2 * t + 1) := by
          field_simp [hne]; ring
        rw [hdiv, abs_mul, abs_neg]
        have hfac : |2 * t + 1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc |t - 1| * |2 * t + 1| ≤ |t - 1| * 5 := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
          _ < (ε / 6) * 5 := mul_lt_mul_of_pos_right hbd_dist (by norm_num)
          _ < ε := by linarith
      · simp [hε]
    · have hderiv : cubicRampDeriv s = 0 := by simp [cubicRampDeriv, not_lt_of_gt hs1]
      rw [hderiv]
      refine (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hs1] with t ht
      simp [cubicRamp, not_le_of_gt (zero_lt_one.trans ht), not_lt_of_gt ht]

private def waveStep (k : ℕ) : ℝ := 18 * Real.exp (-(k : ℝ) / 2)

private def waveTime (k : ℕ) : ℝ :=
  18 * Real.exp (-(k : ℝ) / 2) / (1 - Real.exp (-(1 / 2 : ℝ)))

private lemma one_sub_exp_neg_half_pos : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by
  have h : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

private lemma waveStep_pos (k : ℕ) : 0 < waveStep k := by
  dsimp only [waveStep]; positivity

private lemma waveTime_pos (k : ℕ) : 0 < waveTime k := by
  dsimp only [waveTime]
  exact div_pos (by positivity) one_sub_exp_neg_half_pos

private lemma waveTime_sub_succ (k : ℕ) : waveTime k - waveTime (k + 1) = waveStep k := by
  dsimp only [waveTime, waveStep]
  have hexp : Real.exp (-((k + 1 : ℕ) : ℝ) / 2) =
      Real.exp (-(k : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_one, show -((k : ℝ) + 1) / 2 = -(k : ℝ) / 2 + -(1 / 2 : ℝ) by ring,
      Real.exp_add]
  have hden : 1 - Real.exp (-(1 / 2 : ℝ)) ≠ 0 := one_sub_exp_neg_half_pos.ne'
  rw [hexp]
  field_simp [hden]

private def waveCoord (n : ℤ) (t : ℝ) : ℝ :=
  if _ : n ≤ -3 then
    Real.exp (n : ℝ) * cubicRamp ((t - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat)
  else 0

private def waveDerivCoord (n : ℤ) (t : ℝ) : ℝ :=
  if _ : n ≤ -3 then
    (Real.exp (n : ℝ) / waveStep (-n).toNat) *
      cubicRampDeriv ((t - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat)
  else 0

private lemma waveCoord_mem_Icc (n : ℤ) (t : ℝ) : 0 ≤ waveCoord n t ∧ waveCoord n t ≤ 1 := by
  dsimp only [waveCoord]
  split_ifs with hn
  · have hr := cubicRamp_mem_Icc ((t - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat)
    have hexp : Real.exp (n : ℝ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by exact_mod_cast (by omega : n ≤ 0))
    refine ⟨mul_nonneg (Real.exp_pos _).le hr.1, ?_⟩
    calc Real.exp (n : ℝ) * cubicRamp _ ≤ Real.exp (n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hr.2 (Real.exp_pos _).le
      _ ≤ 1 := by linarith
  · exact ⟨le_rfl, zero_le_one⟩

private lemma abs_waveDerivCoord_le (n : ℤ) (t : ℝ) : |waveDerivCoord n t| ≤ 1 := by
  dsimp only [waveDerivCoord]
  split_ifs with hn
  · have hc0 : 0 ≤ Real.exp (n : ℝ) / waveStep (-n).toNat :=
      div_nonneg (Real.exp_pos _).le (waveStep_pos _).le
    have hcoeff : Real.exp (n : ℝ) / waveStep (-n).toNat ≤ 1 / 18 := by
      have hk : ((-n).toNat : ℝ) = -(n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hexp_eq : Real.exp (n : ℝ) / waveStep (-n).toNat =
          (1 / 18) * Real.exp (-( ((-n).toNat : ℝ) / 2)) := by
        dsimp only [waveStep]
        have he : Real.exp (n : ℝ) = Real.exp (-((-n).toNat : ℝ) / 2) *
            Real.exp (-((-n).toNat : ℝ) / 2) := by
          rw [← Real.exp_add, hk]; ring_nf
        rw [he, show -((-n).toNat : ℝ) / 2 = -(((-n).toNat : ℝ) / 2) by ring]
        field_simp
      rw [hexp_eq]
      have he1 : Real.exp (-(((-n).toNat : ℝ) / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      linarith
    have hderiv_le :
        |cubicRampDeriv ((t - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat)| ≤ 6 := by
      dsimp only [cubicRampDeriv]
      split_ifs with h
      · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) h.1.le) (sub_nonneg.mpr h.2.le))]
        nlinarith [h.1, h.2]
      · norm_num
    rw [abs_mul, abs_of_nonneg hc0]
    calc (Real.exp (n : ℝ) / waveStep (-n).toNat) * |cubicRampDeriv _|
        ≤ (1 / 18) * 6 := mul_le_mul hcoeff hderiv_le (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  · norm_num

private lemma waveDerivCoord_lipschitz (n : ℤ) (t₁ t₂ : ℝ) :
    |waveDerivCoord n t₁ - waveDerivCoord n t₂| ≤ (1 / 54 : ℝ) * |t₁ - t₂| := by
  dsimp only [waveDerivCoord]
  split_ifs with hn
  · have hfac_nn : 0 ≤ Real.exp (n : ℝ) / waveStep (-n).toNat :=
      div_nonneg (Real.exp_pos _).le (waveStep_pos _).le
    rw [← mul_sub, abs_mul, abs_of_nonneg hfac_nn]
    have hlip := cubicRampDeriv_lipschitz
      ((t₁ - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat)
      ((t₂ - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat)
    have harg : (t₁ - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat -
        (t₂ - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat =
        (t₁ - t₂) / waveStep (-n).toNat := by ring
    rw [harg, abs_div, abs_of_pos (waveStep_pos _)] at hlip
    have hk : ((-n).toNat : ℝ) = -(n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    have hsq_eq : Real.exp (n : ℝ) / (waveStep (-n).toNat * waveStep (-n).toNat) = 1 / 324 := by
      dsimp only [waveStep]
      have he : Real.exp (-((-n).toNat : ℝ) / 2) * Real.exp (-((-n).toNat : ℝ) / 2) =
          Real.exp (n : ℝ) := by
        rw [← Real.exp_add, hk]; ring_nf
      calc Real.exp (n : ℝ) /
            (18 * Real.exp (-((-n).toNat : ℝ) / 2) * (18 * Real.exp (-((-n).toNat : ℝ) / 2)))
          = Real.exp (n : ℝ) / (324 * Real.exp (n : ℝ)) := by rw [← he]; ring
        _ = 1 / 324 := by
            have hne : Real.exp (n : ℝ) ≠ 0 := (Real.exp_pos _).ne'
            field_simp [hne]
    calc (Real.exp (n : ℝ) / waveStep (-n).toNat) * |cubicRampDeriv _ - cubicRampDeriv _|
        ≤ (Real.exp (n : ℝ) / waveStep (-n).toNat) *
            (6 * (|t₁ - t₂| / waveStep (-n).toNat)) :=
          mul_le_mul_of_nonneg_left hlip hfac_nn
      _ = 6 * (Real.exp (n : ℝ) / (waveStep (-n).toNat * waveStep (-n).toNat)) * |t₁ - t₂| := by
          ring
      _ = (1 / 54 : ℝ) * |t₁ - t₂| := by rw [hsq_eq]; norm_num
  · simp [abs_nonneg]

private lemma hasDerivAt_waveCoord (n : ℤ) (t : ℝ) :
    HasDerivAt (waveCoord n) (waveDerivCoord n t) t := by
  by_cases hn : n ≤ -3
  · have haff : HasDerivAt (fun s : ℝ ↦ (s - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat)
        (waveStep (-n).toNat)⁻¹ t := by
      simpa only [one_mul, div_eq_mul_inv] using
        ((hasDerivAt_id' t).sub_const (waveTime ((-n).toNat + 1))).mul_const
          (waveStep (-n).toNat)⁻¹
    have hcomp := (hasDerivAt_cubicRamp
      ((t - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat)).comp t haff
    have hfull := hcomp.const_mul (Real.exp (n : ℝ))
    have hwd : waveDerivCoord n t = (Real.exp (n : ℝ) / waveStep (-n).toNat) *
        cubicRampDeriv ((t - waveTime ((-n).toNat + 1)) / waveStep (-n).toNat) := by
      simp only [waveDerivCoord, hn, ↓reduceDIte]
    rw [hwd]
    refine (hfull.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [waveCoord, hn, ↓reduceDIte]; rfl
  · have hwd : waveDerivCoord n t = 0 := by simp only [waveDerivCoord, hn, ↓reduceDIte]
    rw [hwd]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [waveCoord, hn, ↓reduceDIte]

private def waveTraj (t : ℝ) : lpSeq ∞ :=
  ⟨fun n : ℤ ↦ waveCoord n t, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    dsimp only
    have hm := waveCoord_mem_Icc n t
    rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
    exact hm.2⟩⟩

private def waveDerivTraj (t : ℝ) : lpSeq ∞ :=
  ⟨fun n : ℤ ↦ waveDerivCoord n t, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact abs_waveDerivCoord_le n t⟩⟩

private lemma hasDerivAt_waveTraj (t : ℝ) : HasDerivAt waveTraj (waveDerivTraj t) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c * 54, by positivity, fun t' ht' ↦ ?_⟩
  rw [Real.dist_eq] at ht'
  rw [Real.norm_eq_abs]
  refine lp.norm_le_of_forall_le (mul_nonneg hc.le (abs_nonneg _)) fun n ↦ ?_
  rw [lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  change |waveCoord n t' - waveCoord n t - (t' - t) * waveDerivCoord n t| ≤ c * |t' - t|
  rcases lt_trichotomy t t' with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (waveCoord n) (waveDerivCoord n) hlt
      (fun s _ ↦ (hasDerivAt_waveCoord n s).continuousAt.continuousWithinAt)
      fun s _ ↦ hasDerivAt_waveCoord n s
    have hne : t' - t ≠ 0 := sub_ne_zero.mpr hlt.ne'
    have heq : waveCoord n t' - waveCoord n t = (t' - t) * waveDerivCoord n ξ := by
      rw [hsl]; field_simp [hne]
    rw [heq, ← mul_sub, abs_mul]
    have hξt : |ξ - t| ≤ |t' - t| := by
      rw [abs_of_pos (sub_pos.mpr hlt), abs_of_pos (sub_pos.mpr hξ.1)]
      linarith [hξ.2]
    have hlip := (waveDerivCoord_lipschitz n ξ t).trans
      (mul_le_mul_of_nonneg_left hξt (by positivity))
    calc |t' - t| * |waveDerivCoord n ξ - waveDerivCoord n t|
        ≤ |t' - t| * ((1 / 54 : ℝ) * |t' - t|) :=
          mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
      _ ≤ |t' - t| * c := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          linarith [ht']
      _ = c * |t' - t| := mul_comm _ _
  · simp
  · obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (waveCoord n) (waveDerivCoord n) hgt
      (fun s _ ↦ (hasDerivAt_waveCoord n s).continuousAt.continuousWithinAt)
      fun s _ ↦ hasDerivAt_waveCoord n s
    have hne : t - t' ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have heq : waveCoord n t' - waveCoord n t = (t' - t) * waveDerivCoord n ξ := by
      have hsub' : waveCoord n t - waveCoord n t' = (t - t') * waveDerivCoord n ξ := by
        rw [hsl]; field_simp [hne]
      linarith
    rw [heq, ← mul_sub, abs_mul]
    have hξt : |ξ - t| ≤ |t' - t| := by
      rw [abs_sub_comm t' t, abs_of_pos (sub_pos.mpr hgt),
        abs_sub_comm ξ t, abs_of_pos (sub_pos.mpr hξ.2)]
      linarith [hξ.1]
    have hlip := (waveDerivCoord_lipschitz n ξ t).trans
      (mul_le_mul_of_nonneg_left hξt (by positivity))
    calc |t' - t| * |waveDerivCoord n ξ - waveDerivCoord n t|
        ≤ |t' - t| * ((1 / 54 : ℝ) * |t' - t|) :=
          mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
      _ ≤ |t' - t| * c := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          linarith [ht']
      _ = c * |t' - t| := mul_comm _ _

private lemma waveTraj_zero : waveTraj 0 = 0 := by
  ext n
  dsimp only [waveTraj, waveCoord]
  change (if _ : n ≤ -3 then _ else 0) = 0
  split_ifs with hn
  · have harg : -waveTime ((-n).toNat + 1) / waveStep (-n).toNat ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [waveTime_pos ((-n).toNat + 1)])
        (waveStep_pos _).le
    simp only [cubicRamp, zero_sub, harg, ↓reduceIte, mul_zero]
  · rfl

private lemma waveTraj_mem_LSet (t : ℝ) : waveTraj t ∈ LSet 1 := by
  rw [mem_LSet_iff]
  intro n
  exact waveCoord_mem_Icc n t

private lemma wave_subsolution_coord (n : ℤ) (t : ℝ) :
    waveDerivCoord n t ≤
      (convOp ∞ (-bwdEulerKernel) (waveTraj t)) n + fUnbdd (n : ℝ) (waveCoord n t) := by
  rw [convOp_neg_bwdEulerKernel_apply]
  change waveDerivCoord n t ≤ waveCoord (n - 1) t - waveCoord n t + fUnbdd (n : ℝ) (waveCoord n t)
  by_cases hn : n ≤ -3
  · let k : ℕ := (-n).toNat
    have hk_ge : 3 ≤ k := by dsimp only [k]; omega
    have hk_real : (n : ℝ) = -(k : ℝ) := by
      have : n = -(k : ℤ) := by dsimp only [k]; omega
      exact_mod_cast this
    have hk_sub : (-(n - 1)).toNat = k + 1 := by dsimp only [k]; omega
    let s : ℝ := (t - waveTime (k + 1)) / waveStep k
    have hw_eq : waveCoord n t = Real.exp (-(k : ℝ)) * cubicRamp s := by
      simp only [waveCoord, hn, ↓reduceDIte, hk_real]; rfl
    have hwd_eq : waveDerivCoord n t = (Real.exp (-(k : ℝ)) / waveStep k) * cubicRampDeriv s := by
      simp only [waveDerivCoord, hn, ↓reduceDIte, hk_real]; rfl
    have hprev_nn : 0 ≤ waveCoord (n - 1) t := (waveCoord_mem_Icc (n - 1) t).1
    have hg_bound : ∀ y : ℝ, 0 ≤ y → y ≤ Real.exp (-(k : ℝ)) →
        (1 / 8 : ℝ) * Real.exp (k : ℝ) * y ≤ -y + fUnbdd (n : ℝ) y := by
      intro y hy0 hy1
      rw [f_unbdd_def, hk_real, neg_neg]
      have hz0 : 0 ≤ Real.exp (k : ℝ) * y := mul_nonneg (Real.exp_pos _).le hy0
      have hz1 : Real.exp (k : ℝ) * y ≤ 1 := by
        calc Real.exp (k : ℝ) * y ≤ Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) :=
              mul_le_mul_of_nonneg_left hy1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hexp_half : (1 / 2 : ℝ) * (Real.exp (k : ℝ) * y) ≤
          1 - Real.exp (-(Real.exp (k : ℝ) * y)) := by
        have hmem := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
          (sub_nonneg.mpr hz1) hz0 (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hmem
        have he1 : 1 / 2 ≤ 1 - Real.exp (-1 : ℝ) := by
          have he_gt : (2 : ℝ) < Real.exp 1 := by
            linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          have hinv : Real.exp (-1 : ℝ) < 1 / 2 := by
            rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
          linarith
        nlinarith [hz0]
      have he3 : (16 : ℝ) ≤ Real.exp (k : ℝ) := by
        have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h3 : (16 : ℝ) ≤ Real.exp (3 : ℝ) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
          have : (2.7 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h27.le 3
          linarith [show (16 : ℝ) ≤ 2.7 ^ 3 by norm_num]
        have h3k : Real.exp (3 : ℝ) ≤ Real.exp (k : ℝ) :=
          Real.exp_le_exp.mpr (by exact_mod_cast hk_ge)
        exact h3.trans h3k
      have heq_neg : -(Real.exp (k : ℝ) * y) = -Real.exp (k : ℝ) * y := by ring
      rw [heq_neg] at hexp_half
      nlinarith
    rcases le_or_gt s 0 with hs0 | hs0
    · have hw0 : waveCoord n t = 0 := by rw [hw_eq]; simp [cubicRamp, hs0]
      have hwd0 : waveDerivCoord n t = 0 := by rw [hwd_eq]; simp [cubicRampDeriv, not_lt_of_ge hs0]
      rw [hwd0, hw0]
      simp only [sub_zero, f_unbdd_apply, mul_zero, neg_zero, Real.exp_zero, sub_self, add_zero]
      exact hprev_nn
    · rcases le_or_gt 1 s with hs1 | hs1
      · have hw1 : waveCoord n t = Real.exp (-(k : ℝ)) := by
          rw [hw_eq]; simp [cubicRamp, not_le_of_gt hs0, not_lt_of_ge hs1]
        have hwd0 : waveDerivCoord n t = 0 := by
          rw [hwd_eq]; simp [cubicRampDeriv, not_lt_of_ge hs1]
        have hgg := hg_bound (waveCoord n t) (hw1 ▸ (Real.exp_pos _).le) hw1.le
        have hge0 : 0 ≤ (1 / 8 : ℝ) * Real.exp (k : ℝ) * waveCoord n t := by
          rw [hw1]
          have : Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          nlinarith
        linarith
      · have hn1 : n - 1 ≤ -3 := by omega
        have hprev_eq : waveCoord (n - 1) t = Real.exp (-((k + 1 : ℕ) : ℝ)) := by
          simp only [waveCoord, hn1, ↓reduceDIte, hk_sub]
          have harg1 : 1 ≤ (t - waveTime (k + 1 + 1)) / waveStep (k + 1) := by
            have ht_gt : waveTime (k + 1) < t := by
              have : 0 < (t - waveTime (k + 1)) / waveStep k := hs0
              exact sub_pos.mp ((div_pos_iff_of_pos_right (waveStep_pos k)).mp this)
            have hwt : waveTime (k + 1) - waveTime (k + 1 + 1) = waveStep (k + 1) :=
              waveTime_sub_succ (k + 1)
            rw [le_div_iff₀ (waveStep_pos (k + 1))]
            linarith
          have hc1 : cubicRamp ((t - waveTime (k + 1 + 1)) / waveStep (k + 1)) = 1 := by
            simp [cubicRamp, not_le_of_gt (zero_lt_one.trans_le harg1), not_lt_of_ge harg1]
          have hcast : ((n - 1 : ℤ) : ℝ) = -((k + 1 : ℕ) : ℝ) := by
            rw [Int.cast_sub, Int.cast_one, hk_real]; push_cast; ring
          rw [hc1, mul_one, hcast]
        have hmem := cubicRamp_mem_Icc s
        have hgg := hg_bound (waveCoord n t)
          (hw_eq ▸ mul_nonneg (Real.exp_pos _).le hmem.1)
          (hw_eq ▸ mul_le_of_le_one_right (Real.exp_pos _).le hmem.2)
        have hsq : Real.exp (-(k : ℝ)) * s ^ 2 ≤ waveCoord n t := by
          rw [hw_eq]
          exact mul_le_mul_of_nonneg_left (sq_le_cubicRamp hs0.le hs1.le) (Real.exp_pos _).le
        have hg_s : (1 / 8 : ℝ) * s ^ 2 ≤ -waveCoord n t + fUnbdd (n : ℝ) (waveCoord n t) := by
          have he_cancel : (1 / 8 : ℝ) * Real.exp (k : ℝ) * (Real.exp (-(k : ℝ)) * s ^ 2) =
              (1 / 8 : ℝ) * s ^ 2 := by
            have h1 : Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = 1 := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            calc (1 / 8 : ℝ) * Real.exp (k : ℝ) * (Real.exp (-(k : ℝ)) * s ^ 2)
                = (1 / 8 : ℝ) * (Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) * s ^ 2 := by ring
              _ = (1 / 8 : ℝ) * s ^ 2 := by rw [h1, mul_one]
          have hmul : (1 / 8 : ℝ) * s ^ 2 ≤ (1 / 8 : ℝ) * Real.exp (k : ℝ) * waveCoord n t := by
            rw [← he_cancel]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
          exact hmul.trans hgg
        have hwd_le : waveDerivCoord n t ≤ (1 / 3 : ℝ) * Real.exp (-(k : ℝ) / 2) * s := by
          rw [hwd_eq]
          have hexp_div : Real.exp (-(k : ℝ)) / waveStep k =
              (1 / 18) * Real.exp (-(k : ℝ) / 2) := by
            dsimp only [waveStep]
            have he : Real.exp (-(k : ℝ)) = Real.exp (-(k : ℝ) / 2) * Real.exp (-(k : ℝ) / 2) := by
              rw [← Real.exp_add]; ring_nf
            rw [he]; field_simp
          have hcd_eq : cubicRampDeriv s = 6 * s * (1 - s) := by
            simp [cubicRampDeriv, hs0, hs1]
          rw [hexp_div, hcd_eq]
          nlinarith [hs0.le, hs1.le, Real.exp_pos (-(k : ℝ) / 2)]
        have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hthird_le_inv_exp : (2 / 9 : ℝ) ≤ Real.exp (-1 : ℝ) := by
          rw [Real.exp_neg]
          have h1 : (1 / 3 : ℝ) ≤ (Real.exp 1)⁻¹ :=
            (one_div (Real.exp 1)).symm ▸ (one_div_le_one_div_of_le (Real.exp_pos 1) hexp_lt3.le)
          linarith
        have hcomp_sq : (1 / 3 : ℝ) * Real.exp (-(k : ℝ) / 2) * s ≤
            Real.exp (-((k + 1 : ℕ) : ℝ)) + (1 / 8 : ℝ) * s ^ 2 := by
          have hek1 : Real.exp (-((k + 1 : ℕ) : ℝ)) =
              Real.exp (-1 : ℝ) * Real.exp (-(k : ℝ)) := by
            rw [Nat.cast_add, Nat.cast_one, show -((k : ℝ) + 1) = -1 + -(k : ℝ) by ring,
              Real.exp_add]
          have he_sq : Real.exp (-(k : ℝ) / 2) ^ 2 = Real.exp (-(k : ℝ)) := by
            rw [sq, ← Real.exp_add]; ring_nf
          have hsq0 : 0 ≤ (1 / 8 : ℝ) * (s - (4 / 3 : ℝ) * Real.exp (-(k : ℝ) / 2)) ^ 2 := by
            positivity
          nlinarith [mul_le_mul_of_nonneg_right hthird_le_inv_exp (Real.exp_pos (-(k : ℝ))).le]
        rw [hprev_eq]
        linarith
  · have hw0 : waveCoord n t = 0 := by simp [waveCoord, hn]
    have hwd0 : waveDerivCoord n t = 0 := by simp [waveDerivCoord, hn]
    rw [hwd0, hw0]
    simp only [sub_zero, f_unbdd_apply, mul_zero, neg_zero, Real.exp_zero, sub_self, add_zero]
    exact (waveCoord_mem_Icc (n - 1) t).1

/-- Even under all explicit hypotheses of Theorem 3.3 and Lemma 3.1 (with `ρ = 1`, `γ = 1`,
`b = -bwdEulerKernel`, `β = 1`, `c = 1`, `φ = 0`), uniqueness in Theorem 3.3 genuinely fails for
`fUnbdd`: both `0` and `upperLimit (-bwdEulerKernel) 1 1 1 1 fUnbdd 0` are continuous
`LSet 1`-valued mild solutions to Eq. (3.5), and they are distinct. -/
theorem erratum_unbounded_deriv_zero_antitone_nonunique :
    ∃ u₁ u₂ : ℝ → lpSeq ∞,
      (∀ t ≥ 0, u₁ t ∈ LSet 1) ∧
      ContinuousOn u₁ (Set.Ici 0) ∧
      (∀ t ≥ 0, u₁ t = mildCoord (-bwdEulerKernel) 1 1 fUnbdd 0 u₁ t) ∧
      (∀ t ≥ 0, u₂ t ∈ LSet 1) ∧
      ContinuousOn u₂ (Set.Ici 0) ∧
      (∀ t ≥ 0, u₂ t = mildCoord (-bwdEulerKernel) 1 1 fUnbdd 0 u₂ t) ∧
      u₁ ≠ u₂ := by
  obtain ⟨hf_meas, hfC1, hfConc, hfZero, hρ, hfγ, _, _⟩ := erratum_unbounded_deriv_zero_antitone
  have hφ0 : (0 : lpSeq ∞) ∈ LSet 1 := by
    rw [mem_LSet_iff]; intro n; exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨_, u₂, hmem, _, hu₂_cont, _, hu₂_mild, _, hlim⟩ :=
    mainTheorem_mild_existence isMarkovSemigroup_neg_bwdEulerKernel zero_lt_one le_rfl zero_lt_one
      zero_lt_one (c := 1) hf_meas hfC1 hfConc hfZero hρ hfγ hφ0
  have hu₁_mem : ∀ t ≥ 0, (0 : lpSeq ∞) ∈ LSet 1 := fun _ _ ↦ hφ0
  have hu₁_mild : ∀ t ≥ 0, (0 : lpSeq ∞) =
      mildCoord (-bwdEulerKernel) 1 1 fUnbdd 0 (fun _ ↦ 0) t := by
    intro t ht
    ext n
    have hbdd : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ, |fUnbdd (j - 1 * s) ((0 : lpSeq ∞) j)| ≤ 0 := by
      intro s _ j; simp
    rw [mildCoord_apply (-bwdEulerKernel) zero_lt_one le_rfl 1 fUnbdd 0 (fun _ ↦ 0) ht hbdd n,
      mildCoordVal_def, map_zero]
    simp
  have hsub : ∀ t ≥ 0, ∀ n : ℤ,
      waveTraj t n ≤ (shiftedMildCoord (-bwdEulerKernel) 1 1 1 fUnbdd 0 waveTraj t) n := by
    intro t ht n
    let a : ConvL1 := -bwdEulerKernel - (1 : ℝ) • 1
    let r : ℝ → lpSeq ∞ := fun s ↦ waveDerivTraj s - convOp ∞ a (waveTraj s)
    have hwave_cont : ContinuousOn waveTraj (Set.Icc 0 t) :=
      (fun s _ ↦ (hasDerivAt_waveTraj s).continuousAt.continuousWithinAt)
    have hr_cont : ContinuousOn r (Set.Icc 0 t) := by
      have hd_cont : ContinuousOn waveDerivTraj (Set.Icc 0 t) := by
        intro s _
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        refine ⟨ε * 54, by positivity, fun s' _ hs' ↦ ?_⟩
        rw [Real.dist_eq] at hs'
        rw [dist_eq_norm]
        have hle : ‖waveDerivTraj s' - waveDerivTraj s‖ ≤ (1 / 54 : ℝ) * |s' - s| := by
          refine lp.norm_le_of_forall_le (by positivity) fun m ↦ ?_
          rw [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]
          exact waveDerivCoord_lipschitz m s' s
        calc ‖waveDerivTraj s' - waveDerivTraj s‖ ≤ (1 / 54 : ℝ) * |s' - s| := hle
          _ < (1 / 54 : ℝ) * (ε * 54) := mul_lt_mul_of_pos_left hs' (by positivity)
          _ = ε := by ring
      exact hd_cont.sub ((convOp ∞ a).continuous.comp_continuousOn hwave_cont)
    have hderiv_lin : ∀ s ∈ Set.Ioo 0 t,
        HasDerivAt waveTraj (convOp ∞ a (waveTraj s) + r s) s := by
      intro s _
      simpa only [r, add_sub_cancel] using hasDerivAt_waveTraj s
    have hwave_lin :=
      (wellPosed_linear_classical ∞ a ht 0 hr_cont).2.2.2 waveTraj hwave_cont waveTraj_zero
        hderiv_lin t ⟨ht, le_rfl⟩
    have hlin_eval : (linearMild ∞ a 1 0 r t) n =
        ∫ s in Set.Ioo 0 t, ∑' j : ℤ,
          (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * r s j := by
      rw [linearMild_def, map_zero, zero_add]
      let eval_n : lpSeq ∞ →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ n
      have hcomm : (∫ s in (0 : ℝ)..t,
          convOp ∞ (integralResolventKernel a 1 (t - s)) (r s)) n =
          ∫ s in (0 : ℝ)..t,
            eval_n (convOp ∞ (integralResolventKernel a 1 (t - s)) (r s)) := by
        have hint : IntervalIntegrable
            (fun s ↦ convOp ∞ (integralResolventKernel a 1 (t - s)) (r s)) volume 0 t :=
          intervalIntegrable_convOp_integralResolventKernel a zero_lt_one le_rfl ht
            ((hr_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
            fun s hs ↦ (isCompact_Icc.exists_bound_of_continuousOn hr_cont).choose_spec s
              (Ioo_subset_Icc_self hs)
        exact (ContinuousLinearMap.intervalIntegral_comp_comm eval_n hint).symm
      rw [hcomm, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      change (convOp ∞ (integralResolventKernel a 1 (t - s)) (r s)) n = _
      exact convOp_apply_eval ∞ _ _ n
    have hr_le : ∀ s : ℝ, 0 ≤ s → ∀ j : ℤ,
        r s j ≤ shiftedNonlin 1 fUnbdd (j - 1 * s) (waveTraj s j) := by
      intro s hs0 j
      have hconv_eq : (convOp ∞ a (waveTraj s)) j =
          (convOp ∞ (-bwdEulerKernel) (waveTraj s)) j - waveTraj s j := by
        simp [a, map_sub, map_one]
      have hsub_j := wave_subsolution_coord j s
      have hf_shift : fUnbdd (j : ℝ) (waveCoord j s) ≤ fUnbdd (j - 1 * s) (waveCoord j s) := by
        have hexp_le : Real.exp (-(j : ℝ)) ≤ Real.exp (-(j - 1 * s)) :=
          Real.exp_le_exp.mpr (by linarith)
        have hprod_le : -Real.exp (-(j - 1 * s)) * waveCoord j s ≤
            -Real.exp (-(j : ℝ)) * waveCoord j s := by
          have hw0 : 0 ≤ waveCoord j s := (waveCoord_mem_Icc j s).1
          nlinarith
        have hexp2 : Real.exp (-Real.exp (-(j - 1 * s)) * waveCoord j s) ≤
            Real.exp (-Real.exp (-(j : ℝ)) * waveCoord j s) := Real.exp_le_exp.mpr hprod_le
        simp only [f_unbdd_apply]
        linarith
      rw [lp.coeFn_sub, Pi.sub_apply, hconv_eq, shiftedNonlin_def, one_mul]
      change waveDerivCoord j s - ((convOp ∞ (-bwdEulerKernel) (waveTraj s)) j - waveCoord j s) ≤
        waveCoord j s + fUnbdd (j - 1 * s) (waveCoord j s)
      linarith
    have hbddF : ∀ s ∈ Set.Ioo 0 t, ∀ j : ℤ,
        |shiftedNonlin 1 fUnbdd (j - 1 * s) (waveTraj s j)| ≤ 1 * 1 := fun s _ j ↦ by
      rw [abs_of_nonneg (shiftedNonlin_nonneg zero_lt_one (hfC1 _) (hfConc _) (hfZero _) (hρ _)
        ((mem_LSet_iff 1 _).mp (waveTraj_mem_LSet s) j))]
      exact shiftedNonlin_le_const zero_lt_one (hfC1 _) (hfConc _) (hρ _) (hfγ _)
        ((mem_LSet_iff 1 _).mp (waveTraj_mem_LSet s) j)
    have hr_bdd : ∃ M : ℝ, ∀ s ∈ Set.Icc 0 t, ∀ j : ℤ, |r s j| ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hr_cont
      refine ⟨M, fun s hs j ↦ ?_⟩
      exact (lp.norm_apply_le_norm (by simp) (r s) j).trans (hM s hs)
    obtain ⟨Mr, hMr⟩ := hr_bdd
    have hint_r : IntegrableOn (fun s : ℝ ↦ ∑' j : ℤ,
        (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * r s j)
        (Set.Ioo 0 t) := by
      have hint_lp : IntegrableOn
          (fun s ↦ convOp ∞ (integralResolventKernel a 1 (t - s)) (r s)) (Set.Ioo 0 t) :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
          (intervalIntegrable_convOp_integralResolventKernel a zero_lt_one le_rfl ht
            ((hr_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
            fun s hs ↦ (isCompact_Icc.exists_bound_of_continuousOn hr_cont).choose_spec s
              (Ioo_subset_Icc_self hs))).mono_set Ioo_subset_Ioc_self
      let eval_n : lpSeq ∞ →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ n
      refine (eval_n.integrable_comp hint_lp).congr (ae_of_all _ fun s ↦ ?_)
      exact convOp_apply_eval ∞ _ _ n
    have hint_F : IntegrableOn (fun s : ℝ ↦ ∑' j : ℤ,
        (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          shiftedNonlin 1 fUnbdd (j - 1 * s) (waveTraj s j)) (Set.Ioo 0 t) := by
      let e : ℕ ≃ ℤ := (Denumerable.eqv ℤ).symm
      let Term : ℤ → ℝ → ℝ := fun j s ↦
        (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          shiftedNonlin 1 fUnbdd (j - 1 * s) (waveTraj s j)
      have hterm_cont : ∀ j : ℤ, ContinuousOn (Term j) (Set.Ioo 0 t) := by
        intro j
        have hk_cont : ContinuousOn (fun s : ℝ ↦
            (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)))
            (Set.Ioo 0 t) := by
          let eval_k : ConvL1 →L[ℝ] ℝ :=
            (lp.evalCLM ℝ (fun _ : Multiplicative ℤ ↦ ℝ) 1 (Multiplicative.ofAdd (n - j))).comp
              (DiscreteConvolution.MonoidLpOneAlgebra.linearIsometryEquiv ℝ
                (Multiplicative ℤ)).toContinuousLinearEquiv.toContinuousLinearMap
          exact eval_k.continuous.comp_continuousOn
            ((continuousOn_integralResolventKernel a zero_lt_one le_rfl).comp
              (continuous_const.sub continuous_id).continuousOn fun s hs ↦ sub_pos.mpr hs.2)
        have hf_cont : Continuous (fun s : ℝ ↦
            shiftedNonlin 1 fUnbdd (j - 1 * s) (waveTraj s j)) := by
          have hwc : Continuous (waveCoord j) :=
            continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_waveCoord j s).continuousAt
          have hf1 : Continuous (fun p : ℝ × ℝ ↦ shiftedNonlin 1 fUnbdd p.1 p.2) := by
            simp_rw [shiftedNonlin_def, f_unbdd_def]
            fun_prop
          have harg : Continuous (fun s : ℝ ↦ ((j : ℝ) - 1 * s, waveCoord j s)) :=
            (continuous_const.sub (continuous_const.mul continuous_id)).prodMk hwc
          refine (hf1.comp harg).congr fun s ↦ ?_
          simp [waveTraj]
        exact hk_cont.mul hf_cont.continuousOn
      have hsum_cont : ∀ N : ℕ,
          ContinuousOn (fun s ↦ ∑ k ∈ Finset.range N, Term (e k) s) (Set.Ioo 0 t) := by
        intro N
        induction N with
        | zero => simp [continuousOn_const]
        | succ N ih =>
          simp only [Finset.sum_range_succ]
          exact ContinuousOn.add ih (hterm_cont (e N))
      have hmeas_F : AEStronglyMeasurable (fun s : ℝ ↦ ∑' j : ℤ, Term j s)
          (volume.restrict (Set.Ioo 0 t)) := by
        refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
          (f := fun N s ↦ ∑ k ∈ Finset.range N, Term (e k) s)
          (fun N ↦ (hsum_cont N).aestronglyMeasurable measurableSet_Ioo) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hs_sum : Summable fun j : ℤ ↦ Term j s :=
          Summable.of_norm_bounded (((Equiv.subLeft n).summable_iff.2
            (summable_norm_ofConv_int (integralResolventKernel a 1 (t - s)))).mul_right 1)
            fun j ↦ by
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left ((hbddF s hs j).trans (by norm_num)) (abs_nonneg _)
        have hxe : Summable fun k : ℕ ↦ Term (e k) s := (e.summable_iff).mpr hs_sum
        simpa only [Function.comp_apply, ← e.tsum_eq fun j ↦ Term j s] using
          hxe.hasSum.tendsto_sum_nat
      refine ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self).mono' hmeas_F ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hker_nn : ∀ j : ℤ,
          0 ≤ (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) :=
        fun j ↦ ofConv_integralResolventKernel_sub_nonneg
          (markovSemigroup_kernel_spec isMarkovSemigroup_neg_bwdEulerKernel) 1 zero_lt_one le_rfl
          (sub_nonneg.mpr hs.2.le) (n - j)
      have hs_F : Summable fun j : ℤ ↦ Term j s :=
        Summable.of_norm_bounded (((Equiv.subLeft n).summable_iff.2
          (summable_norm_ofConv_int (integralResolventKernel a 1 (t - s)))).mul_right 1)
          fun j ↦ by
            rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left ((hbddF s hs j).trans (by norm_num)) (abs_nonneg _)
      have hs_ker : Summable fun j : ℤ ↦
          (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) :=
        (Equiv.subLeft n).summable_iff.2 (summable_ofConv_int (integralResolventKernel a 1 (t - s)))
      have hsum_ker : (∑' j : ℤ,
          (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j))) =
          scalarIntegralResolvent 1 1 (t - s) :=
        ((Equiv.subLeft n).tsum_eq fun m : ℤ ↦
          (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd m)).trans
          (tsum_ofConv_integralResolventKernel_sub
            (markovSemigroup_kernel_spec isMarkovSemigroup_neg_bwdEulerKernel) 1 zero_lt_one le_rfl
            (sub_nonneg.mpr hs.2.le))
      have hnorm_sum : (∑' j : ℤ, ‖Term j s‖) ≤ 1 := by
        calc ∑' j : ℤ, ‖Term j s‖
            ≤ ∑' j : ℤ, (integralResolventKernel a 1 (t - s)).ofConv
                (Multiplicative.ofAdd (n - j)) := by
              refine hs_F.norm.tsum_le_tsum (fun j ↦ ?_) hs_ker
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hker_nn j)]
              exact mul_le_of_le_one_right (hker_nn j) ((hbddF s hs j).trans (by norm_num))
          _ = scalarIntegralResolvent 1 1 (t - s) := hsum_ker
          _ ≤ 1 := by
              rw [scalarIntegralResolvent_one, Real.exp_le_one_iff]
              linarith [hs.2]
      exact (norm_tsum_le_tsum_norm hs_F.norm).trans hnorm_sum
    rw [hwave_lin, hlin_eval,
      shiftedMildCoord_apply (-bwdEulerKernel) 1 zero_lt_one le_rfl 1 fUnbdd 0 waveTraj ht hbddF n,
      map_zero, lp.coeFn_zero, Pi.zero_apply, zero_add]
    change ∫ s in Set.Ioo 0 t,
        ∑' j : ℤ, (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          r s j ≤
      ∫ s in Set.Ioo 0 t,
        ∑' j : ℤ, (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          shiftedNonlin 1 fUnbdd (j - 1 * s) (waveTraj s j)
    refine setIntegral_mono_on hint_r hint_F measurableSet_Ioo fun s hs ↦ ?_
    have hker_nn : ∀ j : ℤ,
        0 ≤ (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) :=
      fun j ↦ ofConv_integralResolventKernel_sub_nonneg
        (markovSemigroup_kernel_spec isMarkovSemigroup_neg_bwdEulerKernel) 1 zero_lt_one le_rfl
        (sub_nonneg.mpr hs.2.le) (n - j)
    have hs_r : Summable fun j : ℤ ↦
        (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) * r s j :=
      Summable.of_norm_bounded (((Equiv.subLeft n).summable_iff.2
        (summable_norm_ofConv_int (integralResolventKernel a 1 (t - s)))).mul_right Mr) fun j ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hMr s ⟨hs.1.le, hs.2.le⟩ j) (abs_nonneg _)
    have hs_F : Summable fun j : ℤ ↦
        (integralResolventKernel a 1 (t - s)).ofConv (Multiplicative.ofAdd (n - j)) *
          shiftedNonlin 1 fUnbdd (j - 1 * s) (waveTraj s j) :=
      Summable.of_norm_bounded (((Equiv.subLeft n).summable_iff.2
        (summable_norm_ofConv_int (integralResolventKernel a 1 (t - s)))).mul_right 1) fun j ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((hbddF s hs j).trans (by norm_num)) (abs_nonneg _)
    exact hs_r.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (hr_le s hs.1.le j) (hker_nn j))
      hs_F
  have hle_iter : ∀ k : ℕ, ∀ t ≥ 0, ∀ n : ℤ,
      waveTraj t n ≤ upperIter (-bwdEulerKernel) 1 1 1 1 fUnbdd 0 k t n := by
    intro k
    induction k with
    | zero =>
      intro t _ n
      rw [upperIter_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lpConstOne_apply, mul_one]
      exact ((mem_LSet_iff 1 (waveTraj t)).mp (waveTraj_mem_LSet t) n).2
    | succ k ih =>
      intro t ht n
      rw [upperIter_succ]
      have hk_mem : ∀ s ≥ 0, upperIter (-bwdEulerKernel) 1 1 1 1 fUnbdd 0 k s ∈ LSet 1 :=
        fun _ hs ↦ upperIter_mem_LSet isMarkovSemigroup_neg_bwdEulerKernel zero_lt_one le_rfl
          zero_lt_one zero_lt_one hf_meas hfC1 hfConc hfZero hρ hfγ hφ0 k hs
      have hk_meas : ∀ j : ℤ, AEStronglyMeasurable
          (fun s : ℝ ↦ upperIter (-bwdEulerKernel) 1 1 1 1 fUnbdd 0 k s j)
          (volume.restrict (Set.Ici 0)) := fun j ↦
        ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
          (upperIter_continuousOn isMarkovSemigroup_neg_bwdEulerKernel zero_lt_one le_rfl
            zero_lt_one zero_lt_one hf_meas hfC1 hfConc hfZero hρ hfγ hφ0
            k)).aestronglyMeasurable measurableSet_Ici
      have hw_meas : ∀ j : ℤ, AEStronglyMeasurable (fun s : ℝ ↦ waveTraj s j)
          (volume.restrict (Set.Ici 0)) := fun j ↦
        ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℝ) ∞ j).continuous.comp_continuousOn
          (fun s _ ↦ (hasDerivAt_waveTraj s).continuousAt.continuousWithinAt)).aestronglyMeasurable
          measurableSet_Ici
      exact (hsub t ht n).trans (shiftedMildCoord_mono isMarkovSemigroup_neg_bwdEulerKernel
        zero_lt_one le_rfl zero_lt_one zero_le_one hf_meas hfC1 hfConc hfZero hρ hfγ 0
        (fun s _ ↦ waveTraj_mem_LSet s) hk_mem hw_meas hk_meas ih ht n)
  have hle_u2 : ∀ t ≥ 0, ∀ n : ℤ, waveTraj t n ≤ u₂ t n := by
    intro t ht n
    rw [(hlim t ht).2]
    exact ge_of_tendsto'
      (tendsto_upperIter_apply isMarkovSemigroup_neg_bwdEulerKernel zero_lt_one le_rfl
        zero_lt_one zero_lt_one hf_meas hfC1 hfConc hfZero hρ hfγ hφ0 ht n)
      fun k ↦ hle_iter k t ht n
  refine ⟨fun _ ↦ 0, u₂, fun _ _ ↦ hφ0, continuousOn_const, hu₁_mild, fun t ht ↦ (hmem t ht).2,
    hu₂_cont, hu₂_mild, fun heq ↦ ?_⟩
  let T : ℝ := waveTime 3
  have hT : 0 ≤ T := (waveTime_pos 3).le
  have hpos_wave : 0 < waveTraj T (-3) := by
    change 0 < waveCoord (-3) T
    simp only [waveCoord, show (-3 : ℤ) ≤ -3 from le_rfl, ↓reduceDIte]
    have harg1 : 1 ≤ (T - waveTime 4) / waveStep 3 := by
      rw [le_div_iff₀ (waveStep_pos 3), one_mul]
      exact (waveTime_sub_succ 3).ge
    have hc1 : cubicRamp ((T - waveTime 4) / waveStep 3) = 1 := by
      simp [cubicRamp, not_le_of_gt (zero_lt_one.trans_le harg1), not_lt_of_ge harg1]
    rw [show (-(-3 : ℤ)).toNat = 3 by decide, show (3 + 1 : ℕ) = 4 by decide, hc1, mul_one]
    exact Real.exp_pos _
  have hu2_zero : u₂ T (-3) = 0 := by
    have := congrArg (fun f : ℝ → lpSeq ∞ ↦ f T (-3)) heq
    simpa using this.symm
  linarith [hle_u2 T hT (-3)]

/-! ### 6. Power Prefactor Identity, Threshold, and Lower Bound (`main.tex` lines 699–714) -/

/-- Counterexample to `γ * (r - γ ^ p) = γ ^ (1 / p) * (r - γ)` printed in `main.tex` lines 699
and 713: for `γ = 2`, `p = 2`, and `r = 1`, the left-hand side equals `-6` while the right-hand
side equals `-2 ^ (1 / 2) ≠ -6`. -/
theorem erratum_power_factor_identity_fails :
    (2 : ℝ) * (1 - (2 : ℝ) ^ (2 : ℝ)) ≠ (2 : ℝ) ^ ((1 : ℝ) / 2) * (1 - 2) := by
  intro heq
  have h1 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
  rw [h1] at heq
  have hsqrt : (2 : ℝ) ^ ((1 : ℝ) / 2) = 6 := by linarith
  have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) = 36 := by rw [hsqrt]; norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two] at hsq
  norm_num at hsq

/-- Counterexample to setting `r(∞) = γ ^ (1 / p)` instead of `r(∞) = γ ^ p` in Eq. (4.3)
(`main.tex` line 708): for `γ = 1 / 4`, `p = 2`, and `r = 1 / 2`, we have `r ≤ γ ^ (1 / p)` yet
`f(x, γ) = (1 / 4) * (1 / 2 - (1 / 4) ^ 2) = 7 / 64 > 0`. -/
theorem erratum_power_equilibrium_threshold_fails :
    (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) ∧
      0 < (1 / 4 : ℝ) * (1 / 2 - (1 / 4 : ℝ) ^ (2 : ℝ)) := by
  refine ⟨?_, by norm_num⟩
  have hsq : ((1 / 2 : ℝ) : ℝ) ^ (2 : ℕ) = ((1 / 4 : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast ((1 / 4 : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpos : 0 ≤ (1 / 4 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
  nlinarith

/-- Counterexample showing that the lower bound `-γ ^ p ≤ r(x)` omitted in `main.tex` lines
701–713 is necessary for `ρ = (p + 2) * γ ^ p` to satisfy Lemma 3.1's `0 ≤ ρ + ∂_s f(x, γ)`: for
`γ = 1`, `p = 1`, `ρ = 3`, the smooth, strictly increasing, bounded habitat `r x = -2 + 3 / (1 +
Real.exp (-x))` satisfies `r(∞) = 1` and `fisherKppNonlin r x 1 ≤ 0`, yet `3 + ∂_s f(-2, 1) < 0`. -/
theorem erratum_fisherKpp_lower_bound_needed :
    let r : ℝ → ℝ := fun x ↦ -2 + 3 / (1 + Real.exp (-x))
    ContDiff ℝ ⊤ r ∧ StrictMono r ∧ (∀ x : ℝ, -2 ≤ r x ∧ r x ≤ 1) ∧
      Tendsto r atTop (𝓝 1) ∧ (∀ x : ℝ, fisherKppNonlin r x 1 ≤ 0) ∧
      3 * 1 + derivWithin (fisherKppNonlin r (-2)) (Set.Icc 0 1) 1 < 0 := by
  intro r
  have hcd : ContDiff ℝ ⊤ r := by
    refine contDiff_const.add (contDiff_const.div (contDiff_const.add
      (contDiff_neg.exp)) fun x ↦ (by positivity : 1 + Real.exp (-x) ≠ 0))
  have hsmono : StrictMono r := by
    intro x y hxy
    have h1 : 1 + Real.exp (-y) < 1 + Real.exp (-x) := by
      linarith [Real.exp_lt_exp.mpr (neg_lt_neg hxy)]
    have hdiv : 3 / (1 + Real.exp (-x)) < 3 / (1 + Real.exp (-y)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) h1
    dsimp only [r]; linarith
  have hbd : ∀ x : ℝ, -2 ≤ r x ∧ r x ≤ 1 := by
    intro x
    have hpos : 0 < 3 / (1 + Real.exp (-x)) := by positivity
    have hle : 3 / (1 + Real.exp (-x)) ≤ 3 :=
      div_le_self (by norm_num) (by linarith [Real.exp_pos (-x)])
    dsimp only [r]; exact ⟨by linarith, by linarith⟩
  have htend : Tendsto r atTop (𝓝 1) := by
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hden : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hexp
    have hq : Tendsto (fun x : ℝ ↦ -2 + 3 / (1 + Real.exp (-x))) atTop (𝓝 (-2 + 3 / (1 + 0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div hden (by norm_num))
    simpa only [add_zero, div_one, show (-2 + 3 : ℝ) = 1 by norm_num] using hq
  have hfg : ∀ x : ℝ, fisherKppNonlin r x 1 ≤ 0 := by
    intro x
    rw [fisherKppNonlin_apply]
    linarith [(hbd x).2]
  have hderiv : derivWithin (fisherKppNonlin r (-2)) (Set.Icc 0 1) 1 = r (-2) - 2 := by
    have hd : HasDerivAt (fisherKppNonlin r (-2)) (r (-2) - 2 * 1) 1 := by
      have hmul := (hasDerivAt_id' (1 : ℝ)).fun_mul
        ((hasDerivAt_const (1 : ℝ) (r (-2))).fun_sub (hasDerivAt_id' (1 : ℝ)))
      refine (hmul.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      simp [fisherKppNonlin_apply]
    rw [hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 1 ⟨zero_le_one, le_rfl⟩)]
    ring
  have hexp2 : (3 : ℝ) < Real.exp 2 := by linarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hr2 : r (-2) < -1 := by
    dsimp only [r]
    have hden : (4 : ℝ) < 1 + Real.exp (- -2) := by rw [neg_neg]; linarith
    have hdiv : 3 / (1 + Real.exp (- -2)) < 3 / 4 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
    linarith
  exact ⟨hcd, hsmono, hbd, htend, hfg, by rw [hderiv]; linarith⟩

end Papers.arxiv_2207_14110
