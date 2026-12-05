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

public import Papers.arxiv_2207_14110.VolterraEquivalence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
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
* `erratum_unshifted_fixedpoint_escapes_LSet`: escape from `LSet 1` under the unshifted mild
  operator `mildCoord 0 1 0 (shiftedNonlin 1 (fun _ _ ↦ 0)) lpConstOne`, contrasted with
  invariance under `shiftedMildCoord`.
* `f_unbdd`, `erratum_unbounded_deriv_zero_antitone`: smooth concave nonlinearity
  `f_unbdd x s = -s + (1 / 2) * (1 - Real.exp (-Real.exp (-x) * s))` satisfying every explicit
  hypothesis of Lemma `lemmaF` (with `ρ = 1` on `γ = 1`) and Theorem `MainTheorem`, yet having
  unbounded `∂_s f(x, 0)` as `x → -∞`.
* `erratum_power_factor_identity_fails`: failure of `γ * (r - γ ^ p) = γ ^ (1 / p) * (r - γ)`
  at `γ = 2`, `p = 2`, `r = 1`.
* `erratum_power_equilibrium_threshold_fails`: failure of `f(x, γ) ≤ 0` when `r ≤ γ ^ (1 / p)`
  instead of `r ≤ γ ^ p` at `γ = 1 / 4`, `p = 2`, `r = 1 / 2`.

## Source correspondence

* `main.tex`: line 306 (Euler semigroup generator sign), lines
  413, 417, 426, 430 (subordination upper limit `t` vs `∞`), lines 435, 439
  (`\eqref{cotaresolventeB}`–`\eqref{cotaintegralresolvente}`), line 470
  (`\eqref{fixedpointoperator}`), lines 465, 562–572 (unbounded `∂_s f(x, 0)` and uniform `ρ`),
  and lines 703, 712–717 (power prefactor identity and equilibrium threshold `r(∞) = γ ^ p`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval Real

namespace Papers.arxiv_2207_14110

/-! ### 1. Euler Semigroup Generator Sign (`main.tex` line 306) -/

/-- Counterexample to `main.tex` line 306: for `fwdEulerKernel = δ_{-1} - δ_0` (`Δ`), the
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

/-! ### 2. Subordination Integral Upper Limit (`main.tex` lines 413, 417, 426, 430) -/

/-- Counterexample to the finite upper limit `∫_0^t` in `\eqref{Resolvent}` (`main.tex` line 413):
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

/-! ### 3. Unshifted Resolvent Comparison (`main.tex` lines 435, 439) -/

/-- Counterexample to `\eqref{cotaresolventeB}` and `\eqref{cotaintegralresolvente}` (`main.tex`
lines 435, 439) without the `-ρ I` generator shift: for `b = 0` (which generates the trivial
Markovian semigroup `I`), `β = 1`, `ρ = 1`, `t = 1`, and `φ = lpConstOne ∈ LSet 1`, both
unshifted resolvent operators evaluate to `1` while the scalar `-ρ I` resolvents equal
`Real.exp (-1) < 1`. -/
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

/-! ### 4. Unshifted Fixed-Point Operator Escaping $\mathcal{L}_\gamma$ (`main.tex` line 470) -/

/-- Counterexample to `\eqref{fixedpointoperator}` (`main.tex` line 470) without the `-ρ I`
generator shift: for `b = 0`, `β = 1`, `ρ = 1`, `γ = 1`, `c = 0`, `f = 0`, and `φ = lpConstOne ∈
LSet 1`, evaluating the unshifted coordinatewise mild operator `mildCoord 0 1 0 (shiftedNonlin 1
(fun _ _ ↦ 0)) lpConstOne` on the constant trajectory `t ↦ lpConstOne` at `t = 1` gives `2 > 1`
(violating membership in `LSet 1`), whereas `shiftedMildCoord` remains in `LSet 1`. -/
theorem erratum_unshifted_fixedpoint_escapes_LSet :
    lpConstOne ∈ LSet 1 ∧
      1 < (mildCoord 0 1 0 (shiftedNonlin 1 (fun _ _ ↦ 0)) lpConstOne
        (fun _ ↦ lpConstOne) 1) 0 ∧
      shiftedMildCoord 0 1 1 0 (fun _ _ ↦ 0) lpConstOne (fun _ ↦ lpConstOne) 1 ∈ LSet 1 := by
  let f₀ : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let u₀ : ℝ → lpSeq ∞ := fun _ ↦ lpConstOne
  have hφ : lpConstOne ∈ LSet 1 := by
    simpa only [one_smul] using const_mem_LSet (γ := 1) (c := 1) zero_le_one le_rfl
  have hbdd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ j : ℤ,
      |shiftedNonlin 1 f₀ (j - 0 * s) (u₀ s j)| ≤ 1 := by
    intro s _ j
    simp [f₀, u₀, shiftedNonlin_def]
  have hunshifted :
      1 < (mildCoord 0 1 0 (shiftedNonlin 1 f₀) lpConstOne u₀ 1) 0 := by
    rw [mildCoord_apply (0 : ConvL1) zero_lt_one le_rfl 0 (shiftedNonlin 1 f₀) lpConstOne u₀
      zero_le_one hbdd 0, mildCoordVal_def]
    have hfirst : (convOp ∞ (resolventKernel (0 : ConvL1) 1 1) lpConstOne) 0 = 1 := by
      rw [resolventKernel_one, smul_zero, NormedSpace.exp_zero, map_one,
        one_apply_eq_self, lpConstOne_apply]
    have hintegrand : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        (∑' j : ℤ, (integralResolventKernel (0 : ConvL1) 1 (1 - s)).ofConv
          (Multiplicative.ofAdd (0 - j)) * shiftedNonlin 1 f₀ (j - 0 * s) (u₀ s j)) = 1 := by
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
  have hshifted : shiftedMildCoord 0 1 1 0 f₀ lpConstOne u₀ 1 ∈ LSet 1 := by
    rw [mem_LSet_iff]
    intro n
    rw [shiftedMildCoord_apply (0 : ConvL1) 1 zero_lt_one le_rfl 0 f₀ lpConstOne u₀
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
          (Multiplicative.ofAdd (n - j)) * shiftedNonlin 1 f₀ (j - 0 * s) (u₀ s j)) =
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

/-! ### 5. Unbounded $\partial_s f(x, 0)$ (`main.tex` lines 465, 562) -/

/-- Smooth concave nonlinearity `f_unbdd x s = -s + (1 / 2) * (1 - Real.exp (-Real.exp (-x) * s))`
satisfying every explicit hypothesis of Lemma `lemmaF` (with `ρ = 1` on `γ = 1`) and Theorem
`MainTheorem` with antitone `x ↦ ∂_s f(x, 0)`, while `∂_s f(x, 0) → +∞` as `x → -∞`. -/
def f_unbdd (x s : ℝ) : ℝ := -s + (1 / 2 : ℝ) * (1 - Real.exp (-Real.exp (-x) * s))

/-- Definitional unfolding of `f_unbdd`. -/
lemma f_unbdd_def (x s : ℝ) :
    f_unbdd x s = -s + (1 / 2 : ℝ) * (1 - Real.exp (-Real.exp (-x) * s)) := by rfl

/-- Pointwise evaluation of `f_unbdd`. -/
@[simp] theorem f_unbdd_apply (x s : ℝ) :
    f_unbdd x s = -s + (1 / 2 : ℝ) * (1 - Real.exp (-Real.exp (-x) * s)) := by rfl

private lemma hasDerivAt_f_unbdd (x s : ℝ) :
    HasDerivAt (f_unbdd x) (-1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * s))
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

private lemma derivWithin_f_unbdd_zero (x : ℝ) :
    derivWithin (f_unbdd x) (Set.Icc 0 1) 0 = -1 + (1 / 2 : ℝ) * Real.exp (-x) := by
  have hd : HasDerivWithinAt (f_unbdd x)
      (-1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * 0)) (Set.Icc 0 1) 0 :=
    (hasDerivAt_f_unbdd x 0).hasDerivWithinAt
  rw [hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 0 ⟨le_rfl, zero_le_one⟩)]
  simp

private lemma derivWithin_f_unbdd_one (x : ℝ) :
    derivWithin (f_unbdd x) (Set.Icc 0 1) 1 =
      -1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x)) := by
  have hd : HasDerivWithinAt (f_unbdd x)
      (-1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * 1)) (Set.Icc 0 1) 1 :=
    (hasDerivAt_f_unbdd x 1).hasDerivWithinAt
  rw [hd.derivWithin ((uniqueDiffOn_Icc zero_lt_one) 1 ⟨zero_le_one, le_rfl⟩)]
  simp

/-- Counterexample to `main.tex` lines 465 and 562–572: `f_unbdd` satisfies every explicit
hypothesis of Lemma `lemmaF` (with `ρ = 1` on `γ = 1`) and Theorem `MainTheorem` (joint
measurability, `C^1` and concave in `s ∈ [0, 1]`, `f(x, 0) = 0`, `1 + ∂_s f(x, 1) ≥ 0`,
`f(x, 1) ≤ 0`, and antitone `x ↦ ∂_s f(x, 0)`), yet `x ↦ ∂_s f(x, 0)` is unbounded above as
`x → -∞`, invalidating the Gronwall constant `∂_s F(n, 0)` on `ℤ_-`. -/
theorem erratum_unbounded_deriv_zero_antitone :
    Measurable (Function.uncurry f_unbdd) ∧
      (∀ x : ℝ, ContDiffOn ℝ 1 (f_unbdd x) (Set.Icc 0 1)) ∧
      (∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 1) (f_unbdd x)) ∧
      (∀ x : ℝ, f_unbdd x 0 = 0) ∧
      (∀ x : ℝ, 0 ≤ 1 + derivWithin (f_unbdd x) (Set.Icc 0 1) 1) ∧
      (∀ x : ℝ, f_unbdd x 1 ≤ 0) ∧
      Antitone (fun x : ℝ ↦ derivWithin (f_unbdd x) (Set.Icc 0 1) 0) ∧
      ¬ BddAbove (Set.range fun x : ℝ ↦ derivWithin (f_unbdd x) (Set.Icc 0 1) 0) := by
  have hmeas : Measurable (Function.uncurry f_unbdd) := by
    have hcont : Continuous (Function.uncurry f_unbdd) := by
      unfold Function.uncurry
      simp_rw [f_unbdd_def]
      fun_prop
    exact hcont.measurable
  have hc1 : ∀ x : ℝ, ContDiffOn ℝ 1 (f_unbdd x) (Set.Icc 0 1) := by
    intro x
    have hcd : ContDiff ℝ 1 (f_unbdd x) := by
      rw [show f_unbdd x =
          fun s : ℝ ↦ -s + (1 / 2 : ℝ) * (1 - Real.exp (-Real.exp (-x) * s)) from rfl]
      fun_prop
    exact hcd.contDiffOn
  have hconc : ∀ x : ℝ, ConcaveOn ℝ (Set.Icc 0 1) (f_unbdd x) := by
    intro x
    have hderiv_eq : EqOn (deriv (f_unbdd x))
        (fun s : ℝ ↦ -1 + (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x) * s))
        (Set.Ioo 0 1) :=
      fun s _ ↦ (hasDerivAt_f_unbdd x s).deriv
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) (hc1 x).continuousOn ?_ ?_ ?_
    · exact fun s _ ↦ (hasDerivAt_f_unbdd x s).differentiableAt.differentiableWithinAt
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
      have hd_within : deriv (deriv (f_unbdd x)) s =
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
  have hrho : ∀ x : ℝ, 0 ≤ 1 + derivWithin (f_unbdd x) (Set.Icc 0 1) 1 := by
    intro x
    rw [derivWithin_f_unbdd_one x]
    have hpos : 0 ≤ (1 / 2 : ℝ) * Real.exp (-x) * Real.exp (-Real.exp (-x)) := by positivity
    linarith
  have hanti : Antitone (fun x : ℝ ↦ derivWithin (f_unbdd x) (Set.Icc 0 1) 0) := by
    intro x y hxy
    dsimp only
    rw [derivWithin_f_unbdd_zero x, derivWithin_f_unbdd_zero y]
    linarith [Real.exp_le_exp.mpr (neg_le_neg hxy)]
  have hunbdd : ¬ BddAbove (Set.range fun x : ℝ ↦ derivWithin (f_unbdd x) (Set.Icc 0 1) 0) := by
    rintro ⟨M, hM⟩
    let B : ℝ := max (2 * (M + 2)) 1
    let x : ℝ := -Real.log B
    have hB : 0 < B := by positivity
    have hle : derivWithin (f_unbdd x) (Set.Icc 0 1) 0 ≤ M := hM ⟨x, rfl⟩
    rw [derivWithin_f_unbdd_zero] at hle
    have hexp : Real.exp (-x) = B := by simp [x, Real.exp_log hB]
    rw [hexp] at hle
    linarith [le_max_left (2 * (M + 2)) 1]
  refine ⟨hmeas, hc1, hconc, fun x ↦ by simp, hrho, ?_, hanti, hunbdd⟩
  intro x
  simp only [f_unbdd_def, mul_one]
  linarith [Real.exp_pos (-Real.exp (-x))]

/-! ### 6. Power Prefactor Identity (`main.tex` lines 703, 717) -/

/-- Counterexample to `γ * (r - γ ^ p) = γ ^ (1 / p) * (r - γ)` printed in `main.tex` lines 703
and 717: for `γ = 2`, `p = 2`, and `r = 1`, the left-hand side equals `-6` while the right-hand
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

/-- Counterexample to setting `r(∞) = γ ^ (1 / p)` instead of `r(∞) = γ ^ p` in `\eqref{Nonlinear3}`
(`main.tex` line 712): for `γ = 1 / 4`, `p = 2`, and `r = 1 / 2`, we have `r ≤ γ ^ (1 / p)` yet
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

end Papers.arxiv_2207_14110
