module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some formulas for
   fully degenerate Bernoulli numbers and polynomials", arXiv:2202.04819,
   https://arxiv.org/abs/2202.04819. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.Complex
public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.IwasawaLog
public import PaperLib.NumberTheory.Padics.VolkenbornIntegral
public import Papers.arxiv_2202_04819.DegenerateBernoulliSeries

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.RingTheory.PowerSeries.Binomial
import PaperLib.NumberTheory.Bernoulli.FullyDegenerate
import PaperLib.NumberTheory.Padics.DegenerateMoments
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Analytic Convergence, Classical Limits, and $p$-Adic Volkenborn Integrals

Real and complex analytic generating series, classical $\lambda \to 0$ limits, and the $p$-adic
Volkenborn integral identities on $\mathbb{Z}_p$ (`Eq. (3-1)` and its Witt-type consequence) for
fully degenerate Bernoulli polynomials.

## Main declarations

- **Real and complex degenerate logarithm and exponential**:
  `realDegLog`, `real_degenerateExp_one_ne_one`, `complexDegLog`, `complexDegenerateExp`,
  `hasSum_complex_degenerateExp`, `exists_pos_radius_degLog_lt_two_pi`.
- **Convergent complex and real generating series (`Eqs. (2)–(3)`)**:
  `hasSum_complex_carlitzDegBernoulliEval`, `hasSum_complex_fullyDegBernoulliEval`,
  `hasSum_real_carlitzDegBernoulliEval_of_disk`, `hasSum_real_carlitzDegBernoulliEval`,
  `hasSum_real_fullyDegBernoulliEval_of_disk`, `hasSum_real_fullyDegBernoulliEval`.
- **Continuity and classical $\lambda \to 0$ limit (`Section 1, line 99`)**:
  `continuous_fullyDegBernoulliEval`, `tendsto_fullyDegBernoulliEval_zero`.
- **Volkenborn $p$-adic integral identities (`Section 1, lines 104–121`, `Eq. (3-1)`)**:
  `volkenbornLimit`, `volkenbornLimit_pow`, `volkenbornLimit_degenerateDescFactorial_add`,
  `volkenbornLimit_iff_hasVolkenbornIntegral`, `volkenbornIntegral_shift_sub_eq_padicDeriv`,
  `volkenbornLimit_shift_of_contDiffOne`, `padicComplex_degLog_eq_logOneAdd_div`,
  `volkenbornIntegral_degenerateExp_add`, `volkenbornLimit_degenerateExp_add`,
  `volkenbornIntegral_degenerateExp_add_of_ne_zero`,
  `volkenbornLimit_degenerateExp_add_of_ne_zero`,
  `volkenbornIntegral_degenerateExp_add_eq_tsum`, `volkenbornLimit_degenerateExp_add_eq_tsum`.
- **Non-vacuity, separation, and domain-guard witnesses**:
  `exists_degBernoulliAnalytic_witness`, `exists_padic_degExp_not_summable_witness`,
  `volkenbornIntegral_degenerateExp_add_zero_ne`.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.04819v1`):
- Section 1, Eq. `(1)` (lines 85–88): `complexDegenerateExp`,
  `hasSum_complex_degenerateExp`.
- Section 1, Eq. `(2)` (lines 91–93): `hasSum_complex_carlitzDegBernoulliEval`,
  `hasSum_real_carlitzDegBernoulliEval`.
- Section 1, Eq. `(3)` and $\lambda \to 0$ limit (lines 96–102):
  `hasSum_complex_fullyDegBernoulliEval`, `hasSum_real_fullyDegBernoulliEval`,
  `continuous_fullyDegBernoulliEval`, `tendsto_fullyDegBernoulliEval_zero`.
- Section 1, Volkenborn integral, shift property, `Eq. (3-1)`, and Witt-type identity
  (lines 104–121): `volkenbornLimit`, `volkenbornLimit_pow`,
  `volkenbornLimit_degenerateDescFactorial_add`, `volkenbornLimit_iff_hasVolkenbornIntegral`,
  `volkenbornIntegral_shift_sub_eq_padicDeriv`, `volkenbornLimit_shift_of_contDiffOne`,
  `volkenbornIntegral_degenerateExp_add`, `volkenbornLimit_degenerateExp_add`,
  `volkenbornIntegral_degenerateExp_add_of_ne_zero`,
  `volkenbornLimit_degenerateExp_add_of_ne_zero`,
  `volkenbornIntegral_degenerateExp_add_eq_tsum`, `volkenbornLimit_degenerateExp_add_eq_tsum`.

## Formalization Notes

In `main.tex` (Section 1, lines 113–116), `Eq. (3-1)` states
$\int_{\mathbb{Z}_p} e_\lambda^{x+y}(t)\, d\mu(y) =
\frac{\log(1 + \lambda t)}{\lambda(e_\lambda(t) - 1)} e_\lambda^x(t)$
under the single bound $|\lambda t|_p < p^{-1/(p-1)}$. That hypothesis alone is insufficient for
convergence of $e_\lambda^{x+y}(t)$ on $\mathbb{Z}_p$ (as witnessed by
`exists_padic_degExp_not_summable_witness` at $p = 3$ for $(\lambda, x, t) = (3, 1, 1)$,
$(0, 1, 1)$, and $(3, 1/3, 3)$); the sharp sufficient condition is
$\max(1, \|x\|_p, \|\lambda\|_p)\, \|t\|_p < p^{-1/(p-1)}$, together with $t \neq 0$ (and
$\lambda \neq 0$ for the literal quotient $\log(1 + \lambda t)/\lambda$, whereas `Padic.degLog`
extends continuously to $\lambda = 0$ and the power-series identity holds at $t = 0$ as well).
-/

public section

namespace Papers.arxiv_2202_04819

open Finset Polynomial
open scoped Topology PowerSeries

/-! ### Real and complex degenerate logarithm and exponential functions -/

section RealDegLog

/-- Real degenerate logarithm $\frac{\log(1 + \lambda t)}{\lambda}$ ($\lambda \ne 0$),
extended continuously at $\lambda = 0$ by $t$. -/
noncomputable def realDegLog (lam t : ℝ) : ℝ :=
  if lam = 0 then t else Real.log (1 + lam * t) / lam

/-- Unfolding identity for `realDegLog`. -/
theorem realDegLog_def (lam t : ℝ) :
    realDegLog lam t = if lam = 0 then t else Real.log (1 + lam * t) / lam := by
  rfl

/-- Evaluation at $\lambda = 0$: `realDegLog 0 t = t`. -/
@[simp, grind =]
theorem realDegLog_zero_left (t : ℝ) : realDegLog 0 t = t := by
  simp [realDegLog_def]

/-- Evaluation for $\lambda \ne 0$: `realDegLog lam t = Real.log (1 + lam * t) / lam`. -/
theorem realDegLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    realDegLog lam t = Real.log (1 + lam * t) / lam := by
  simp [realDegLog_def, hlam]

/-- Evaluation at $t = 0$: `realDegLog lam 0 = 0`. -/
@[simp, grind =]
theorem realDegLog_zero_right (lam : ℝ) : realDegLog lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [realDegLog_def, h]

/-- For $|\lambda t| < 1$ and $t \ne 0$, $e_\lambda(t) \ne 1$. -/
theorem real_degenerateExp_one_ne_one {lam t : ℝ} (ht0 : t ≠ 0) (ht : |lam * t| < 1) :
    Real.degenerateExp lam 1 t ≠ 1 := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  by_cases hlam : lam = 0
  · subst hlam
    simpa using ht0
  · rw [Real.degenerateExp_of_ne_zero hlam, Real.rpow_def_of_pos hpos, ne_eq, Real.exp_eq_one_iff,
      mul_eq_zero, Real.log_eq_zero]
    rintro ((h1 | h1 | h1) | hdiv) <;>
      [linarith; exact mul_ne_zero hlam ht0 (by linarith); linarith; simp [hlam] at hdiv]

end RealDegLog

section ComplexDegExpLog

/-- Complex degenerate logarithm $\frac{\log(1 + \lambda z)}{\lambda}$ ($\lambda \ne 0$),
extended at $\lambda = 0$ by $z$. -/
noncomputable def complexDegLog (lam z : ℂ) : ℂ :=
  if lam = 0 then z else Complex.log (1 + lam * z) / lam

/-- Unfolding identity for `complexDegLog`. -/
theorem complexDegLog_def (lam z : ℂ) :
    complexDegLog lam z = if lam = 0 then z else Complex.log (1 + lam * z) / lam := by
  rfl

/-- Evaluation at $\lambda = 0$: `complexDegLog 0 z = z`. -/
@[simp, grind =]
theorem complexDegLog_zero_left (z : ℂ) : complexDegLog 0 z = z := by
  simp [complexDegLog_def]

/-- Evaluation for $\lambda \ne 0$: `complexDegLog lam z = Complex.log (1 + lam * z) / lam`. -/
theorem complexDegLog_of_ne_zero {lam : ℂ} (hlam : lam ≠ 0) (z : ℂ) :
    complexDegLog lam z = Complex.log (1 + lam * z) / lam := by
  simp [complexDegLog_def, hlam]

/-- Evaluation at $z = 0$: `complexDegLog lam 0 = 0`. -/
@[simp, grind =]
theorem complexDegLog_zero_right (lam : ℂ) : complexDegLog lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [complexDegLog_def, h]

/-- Agreement of `complexDegLog` and `realDegLog` on real arguments with $1 + \lambda t > 0$. -/
theorem complexDegLog_ofReal {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    complexDegLog (lam : ℂ) (t : ℂ) = (realDegLog lam t : ℂ) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp
  · rw [complexDegLog_of_ne_zero (Complex.ofReal_ne_zero.mpr hlam), realDegLog_of_ne_zero hlam,
      Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log hpos.le]

/-- Complex degenerate exponential
$e_\lambda^x(z) = \exp(x \cdot \mathrm{complexDegLog}_\lambda(z))$. -/
noncomputable def complexDegenerateExp (lam x z : ℂ) : ℂ :=
  if lam = 0 then Complex.exp (x * z) else Complex.exp (x * complexDegLog lam z)

/-- Unfolding identity for `complexDegenerateExp`. -/
theorem complexDegenerateExp_def (lam x z : ℂ) :
    complexDegenerateExp lam x z =
      if lam = 0 then Complex.exp (x * z) else Complex.exp (x * complexDegLog lam z) := by
  rfl

/-- Evaluation at $\lambda = 0$: $e_0^x(z) = \exp(x z)$. -/
@[simp, grind =]
theorem complexDegenerateExp_zero_left (x z : ℂ) :
    complexDegenerateExp 0 x z = Complex.exp (x * z) := by
  simp [complexDegenerateExp_def]

/-- Unified formula $e_\lambda^x(z) = \exp(x \cdot \mathrm{complexDegLog}_\lambda(z))$. -/
theorem complexDegenerateExp_eq_exp_mul_degLog (lam x z : ℂ) :
    complexDegenerateExp lam x z = Complex.exp (x * complexDegLog lam z) := by
  by_cases h : lam = 0 <;> simp [complexDegenerateExp_def, h]

/-- Evaluation at $x = 0$: $e_\lambda^0(z) = 1$. -/
@[simp, grind =]
theorem complexDegenerateExp_zero_right (lam z : ℂ) :
    complexDegenerateExp lam 0 z = 1 := by
  simp [complexDegenerateExp_eq_exp_mul_degLog]

/-- Evaluation at $z = 0$: $e_\lambda^x(0) = 1$. -/
@[simp, grind =]
theorem complexDegenerateExp_zero_arg (lam x : ℂ) :
    complexDegenerateExp lam x 0 = 1 := by
  simp [complexDegenerateExp_eq_exp_mul_degLog]

/-- Exponential addition law $e_\lambda^{x + y}(z) = e_\lambda^x(z) e_\lambda^y(z)$. -/
theorem complexDegenerateExp_add (lam x y z : ℂ) :
    complexDegenerateExp lam (x + y) z =
      complexDegenerateExp lam x z * complexDegenerateExp lam y z := by
  simp only [complexDegenerateExp_eq_exp_mul_degLog, add_mul, Complex.exp_add]

/-- Agreement of `complexDegenerateExp` and `Real.degenerateExp` when $1 + \lambda t > 0$. -/
theorem complexDegenerateExp_ofReal {lam x t : ℝ} (hpos : 0 < 1 + lam * t) :
    complexDegenerateExp (lam : ℂ) (x : ℂ) (t : ℂ) = (Real.degenerateExp lam x t : ℂ) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [Complex.ofReal_exp]
  · rw [complexDegenerateExp_eq_exp_mul_degLog, complexDegLog_ofReal hpos,
      Real.degenerateExp_of_ne_zero hlam, Real.rpow_def_of_pos hpos, realDegLog_of_ne_zero hlam,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2
    ring

private lemma complexDegenerateExp_eq_cpow_of_norm_lt_one {lam x z : ℂ} (hlam : lam ≠ 0)
    (h : ‖lam * z‖ < 1) : complexDegenerateExp lam x z = (1 + lam * z) ^ (x / lam) := by
  have hne := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one h)
  rw [complexDegenerateExp_eq_exp_mul_degLog, complexDegLog_of_ne_zero hlam,
    Complex.cpow_def_of_ne_zero hne]
  congr 1
  ring

private lemma degenerateDescFactorial_eq_factorial_choose_complex {lam x : ℂ} (hlam : lam ≠ 0)
    (k : ℕ) :
    (k.factorial : ℂ) * lam ^ k * Ring.choose (x / lam) k = degenerateDescFactorial lam x k := by
  have hch :
      (k.factorial : ℂ) * Ring.choose (x / lam) k = (descPochhammer ℂ k).eval (x / lam) := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
        Polynomial.smeval_natCast]
      simp
  rw [mul_assoc, mul_comm (lam ^ k), ← mul_assoc, hch, mul_comm _ (lam ^ k),
    ← degenerateDescFactorial_one_left, pow_mul_degenerateDescFactorial, mul_one,
    mul_div_cancel₀ x hlam]

/-- Explicit positive radius $r = \frac{1}{2 (\|\lambda\| + 1)} > 0$ on whose open disk
`‖w‖ < r` both `‖lam * w‖ < 1` and `‖complexDegLog lam w‖ < 2 * Real.pi` hold. -/
theorem exists_pos_radius_degLog_lt_two_pi (lam : ℂ) :
    ∃ r > 0, ∀ w : ℂ, ‖w‖ < r → ‖lam * w‖ < 1 ∧ ‖complexDegLog lam w‖ < 2 * Real.pi := by
  refine ⟨1 / (2 * (‖lam‖ + 1)), by positivity, fun w hw ↦ ?_⟩
  have hlamw : ‖lam * w‖ < 1 / 2 := by
    rw [norm_mul]
    calc
      ‖lam‖ * ‖w‖ ≤ ‖lam‖ * (1 / (2 * (‖lam‖ + 1))) := by gcongr
      _ < (‖lam‖ + 1) * (1 / (2 * (‖lam‖ + 1))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp [show (‖lam‖ + 1 : ℝ) ≠ 0 by positivity]
  refine ⟨hlamw.trans (by norm_num), ?_⟩
  by_cases hlam : lam = 0
  · subst hlam
    simp only [complexDegLog_zero_left, norm_zero, zero_add, mul_one] at hw ⊢
    linarith [Real.pi_gt_three]
  · have hlog := Complex.norm_log_one_add_half_le_self hlamw.le
    rw [complexDegLog_of_ne_zero hlam, norm_div]
    rw [norm_mul] at hlog
    have hlam0 : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hdiv_le : 1 / (2 * (‖lam‖ + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith [norm_nonneg lam])
    calc
      ‖Complex.log (1 + lam * w)‖ / ‖lam‖
          ≤ ((3 / 2 : ℝ) * (‖lam‖ * ‖w‖)) / ‖lam‖ := by gcongr
      _ = (3 / 2 : ℝ) * ‖w‖ := by field_simp
      _ < (3 / 2 : ℝ) * (1 / (2 * (‖lam‖ + 1))) := by gcongr
      _ ≤ (3 / 2 : ℝ) * (1 / 2) := by gcongr
      _ < 2 * Real.pi := by linarith [Real.pi_gt_three]

end ComplexDegExpLog

/-! ### Convergent complex and real generating series (`Eqs. (2)–(3)`) -/

section AnalyticGeneratingSeries

private lemma analyticAt_complexDegLog (lam : ℂ) {w : ℂ} (hw : ‖lam * w‖ < 1) :
    AnalyticAt ℂ (complexDegLog lam) w := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [show complexDegLog 0 = id from funext complexDegLog_zero_left]
    exact analyticAt_id
  · rw [show complexDegLog lam = fun u ↦ Complex.log (1 + lam * u) / lam from
      funext (complexDegLog_of_ne_zero hlam)]
    exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).clog
      (Complex.mem_slitPlane_of_norm_lt_one hw)).div analyticAt_const hlam

private lemma hasDerivAt_complexDegLog_zero (lam : ℂ) : HasDerivAt (complexDegLog lam) 1 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [show complexDegLog 0 = id from funext complexDegLog_zero_left]
    exact hasDerivAt_id 0
  · rw [show complexDegLog lam = fun u ↦ Complex.log (1 + lam * u) / lam from
      funext (complexDegLog_of_ne_zero hlam)]
    have h1 : HasDerivAt (fun u : ℂ ↦ 1 + lam * u) lam 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul lam).const_add 1
    simpa [hlam] using ((Complex.hasDerivAt_log (by simp)).comp 0 h1).div_const lam

private lemma complexDegLog_ne_zero_of_ne_zero {lam w : ℂ} (hw0 : w ≠ 0) (hw : ‖lam * w‖ < 1) :
    complexDegLog lam w ≠ 0 := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa using hw0
  · rw [complexDegLog_of_ne_zero hlam]
    intro h0
    have hexp := congrArg Complex.exp ((div_eq_zero_iff.mp h0).resolve_right hlam)
    rw [Complex.exp_log (Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hw)),
      Complex.exp_zero] at hexp
    exact hw0 ((mul_eq_zero.mp (add_eq_left.mp hexp)).resolve_left hlam)

private lemma exp_sub_one_ne_zero_of_ne_zero {u : ℂ} (hu0 : u ≠ 0) (hu : ‖u‖ < 2 * Real.pi) :
    Complex.exp u - 1 ≠ 0 := by
  rw [sub_ne_zero, ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hk0 : k = 0 := by
    by_contra hne
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hnorm : 2 * Real.pi ≤ ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ := by
      rw [norm_mul, Complex.norm_intCast, norm_mul, norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
      nlinarith [Real.pi_pos]
    linarith [hk ▸ hnorm]
  subst hk0
  simp only [Int.cast_zero, zero_mul] at hk
  exact hu0 hk

private lemma dslope_cexp_zero_ne_zero {u : ℂ} (hu : ‖u‖ < 2 * Real.pi) :
    dslope Complex.exp 0 u ≠ 0 := by
  by_cases hu0 : u = 0
  · subst hu0
    simp [dslope_same]
  · rw [dslope_of_ne _ hu0, slope_def_field, sub_zero, Complex.exp_zero]
    exact div_ne_zero (exp_sub_one_ne_zero_of_ne_zero hu0 hu) hu0

private lemma taylorSeries_complexDegLog (lam : ℂ) :
    TauCeti.taylorSeries (complexDegLog lam) 0 = PowerSeries.degLog lam := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [show complexDegLog 0 = fun z : ℂ ↦ z - 0 from by ext; simp,
      TauCeti.taylorSeries_sub_const, PowerSeries.degLog_zero]
  · set L : ℂ →L[ℂ] ℂ := lam • ContinuousLinearMap.id ℂ ℂ
    have hclog0 :
        HasFPowerSeriesAt (fun w : ℂ ↦ Complex.log (1 + w))
          (FormalMultilinearSeries.ofScalars ℂ fun n ↦ -(-1 : ℂ) ^ n / n) (L 0) := by
      simpa [L] using hasFPowerSeriesAt_clog_one_add
    have hfps :
        HasFPowerSeriesAt (fun w : ℂ ↦ Complex.log (1 + lam * w))
          ((FormalMultilinearSeries.ofScalars ℂ fun n ↦ -(-1 : ℂ) ^ n / n).compContinuousLinearMap
            L) 0 := by
      simpa [Function.comp_def, L] using hclog0.compContinuousLinearMap
    have hfps2 :
        HasFPowerSeriesAt (complexDegLog lam) (lam⁻¹ •
          ((FormalMultilinearSeries.ofScalars ℂ fun n ↦ -(-1 : ℂ) ^ n / n).compContinuousLinearMap
            L)) 0 :=
      (hfps.const_smul (c := lam⁻¹)).congr (Filter.Eventually.of_forall fun w ↦ by
        simp [complexDegLog_of_ne_zero hlam, div_eq_inv_mul])
    ext (_ | n)
    · rw [hfps2.coeff_taylorSeries, FormalMultilinearSeries.coeff, PowerSeries.coeff_degLog_zero,
        FormalMultilinearSeries.smul_apply, smul_apply,
        FormalMultilinearSeries.compContinuousLinearMap_apply,
        show (⇑L ∘ (1 : Fin 0 → ℂ)) = fun _ ↦ lam from funext fun i ↦ Fin.elim0 i,
        FormalMultilinearSeries.ofScalars_apply_eq]
      simp
    · rw [hfps2.coeff_taylorSeries, FormalMultilinearSeries.coeff, PowerSeries.coeff_degLog_succ,
        eq_ratCast, FormalMultilinearSeries.smul_apply, smul_apply,
        FormalMultilinearSeries.compContinuousLinearMap_apply,
        show (⇑L ∘ (1 : Fin (n + 1) → ℂ)) = fun _ ↦ lam from funext fun _ ↦ by simp [L],
        FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, smul_eq_mul]
      push_cast
      rw [neg_eq_neg_one_mul lam, mul_pow, pow_succ']
      field_simp [hlam]
      ring

private lemma taylorSeries_complexDegenerateExp (lam x : ℂ) :
    TauCeti.taylorSeries (complexDegenerateExp lam x) 0 = PowerSeries.degExp lam x := by
  by_cases hlam : lam = 0
  · subst hlam
    set L : ℂ →L[ℂ] ℂ := x • ContinuousLinearMap.id ℂ ℂ
    have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) (L 0) := by
      rw [Complex.exp_eq_exp_ℂ]
      simpa [L] using NormedSpace.exp_hasFPowerSeriesAt_zero
    have hfps :
        HasFPowerSeriesAt (complexDegenerateExp 0 x)
          ((NormedSpace.expSeries ℂ ℂ).compContinuousLinearMap L) 0 :=
      (hexp.compContinuousLinearMap (u := L) (x := 0)).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [L])
    ext n
    rw [hfps.coeff_taylorSeries, FormalMultilinearSeries.coeff, PowerSeries.coeff_degExp,
      degenerateDescFactorial_zero_left, Algebra.smul_def, eq_ratCast,
      FormalMultilinearSeries.compContinuousLinearMap_apply,
      show (⇑L ∘ (1 : Fin n → ℂ)) = fun _ ↦ x from funext fun _ ↦ by simp [L],
      NormedSpace.expSeries_apply_eq]
    push_cast
    simp [smul_eq_mul]
  · set L : ℂ →L[ℂ] ℂ := lam • ContinuousLinearMap.id ℂ ℂ
    have hcpow :
        HasFPowerSeriesAt (fun w : ℂ ↦ (1 + w) ^ (x / lam))
          (_root_.binomialSeries ℂ (x / lam)) (L 0) := by
      simpa [L] using Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := x / lam)
    have hcomp :
        HasFPowerSeriesAt (fun w : ℂ ↦ (1 + lam * w) ^ (x / lam))
          ((_root_.binomialSeries ℂ (x / lam)).compContinuousLinearMap L) 0 := by
      simpa [Function.comp_def, L] using hcpow.compContinuousLinearMap
    have hfps :
        HasFPowerSeriesAt (complexDegenerateExp lam x)
          ((_root_.binomialSeries ℂ (x / lam)).compContinuousLinearMap L) 0 :=
      hcomp.congr (by
        filter_upwards
          [(isOpen_lt (continuous_const.mul continuous_id).norm continuous_const).mem_nhds
            (by simp : ‖lam * (0 : ℂ)‖ < 1)] with w hw
        exact (complexDegenerateExp_eq_cpow_of_norm_lt_one hlam hw).symm)
    ext n
    rw [hfps.coeff_taylorSeries, FormalMultilinearSeries.coeff, PowerSeries.coeff_degExp,
      Algebra.smul_def, eq_ratCast, FormalMultilinearSeries.compContinuousLinearMap_apply,
      show (⇑L ∘ (1 : Fin n → ℂ)) = fun _ ↦ lam from funext fun _ ↦ by simp [L],
      _root_.binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
      ← degenerateDescFactorial_eq_factorial_choose_complex hlam n]
    have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    push_cast
    field_simp [hn0]

/-- Convergent complex Taylor expansion
$\sum_{k=0}^{\infty} (x)_{k, \lambda} \frac{z^k}{k!} = e_\lambda^x(z)$ for $\|\lambda z\| < 1$. -/
theorem hasSum_complex_degenerateExp {lam x z : ℂ} (h : ‖lam * z‖ < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam x k * (z ^ k / (k.factorial : ℂ)))
      (complexDegenerateExp lam x z) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [degenerateDescFactorial_zero_left, complexDegenerateExp_zero_left]
    have hexp := NormedSpace.expSeries_div_hasSum_exp (x * z)
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    exact hexp.congr_fun fun k ↦ by rw [mul_pow]; ring
  · have hlam0 : 0 < ‖lam‖ := norm_pos_iff.mpr hlam
    have hzr : z ∈ Metric.ball (0 : ℂ) (1 / ‖lam‖) := by
      rw [mem_ball_zero_iff, lt_div_iff₀' hlam0, ← norm_mul]
      exact h
    have hdL : DifferentiableOn ℂ (complexDegLog lam) (Metric.ball 0 (1 / ‖lam‖)) := fun w hw ↦
      (analyticAt_complexDegLog lam (by
        rw [mem_ball_zero_iff, lt_div_iff₀' hlam0, ← norm_mul] at hw
        exact hw)).differentiableAt.differentiableWithinAt
    have hdiff : DifferentiableOn ℂ (complexDegenerateExp lam x) (Metric.ball 0 (1 / ‖lam‖)) := by
      rw [show complexDegenerateExp lam x = fun w ↦ Complex.exp (x * complexDegLog lam w) from
        funext (complexDegenerateExp_eq_exp_mul_degLog lam x)]
      exact (hdL.const_mul x).cexp
    refine (Complex.hasSum_taylorSeries_on_ball hdiff hzr).congr_fun fun k ↦ ?_
    have ha := hdiff.analyticAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity)))
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm,
      show (k.factorial : ℂ)⁻¹ * iteratedDeriv k (complexDegenerateExp lam x) 0 =
        PowerSeries.coeff k (TauCeti.taylorSeries (complexDegenerateExp lam x) 0) by
          rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
            div_eq_inv_mul],
      taylorSeries_complexDegenerateExp, PowerSeries.coeff_degExp, Algebra.smul_def, eq_ratCast]
    push_cast
    ring

private lemma hasSum_degBernoulli_complex_core {lam x z : ℂ} {r : ℝ} (hz : ‖z‖ < r)
    (hdisk : ∀ w : ℂ, ‖w‖ < r → ‖lam * w‖ < 1 ∧ ‖complexDegLog lam w‖ < 2 * Real.pi)
    (factor denom_factor : ℂ → ℂ) (factor_ser G : PowerSeries ℂ) (a : ℕ → ℂ)
    (hdenom_diff : DifferentiableOn ℂ denom_factor (Metric.ball 0 r))
    (hdenom_ne : ∀ w ∈ Metric.ball (0 : ℂ) r, denom_factor w ≠ 0)
    (hfactor0 : factor 0 = 0) (hfactor_an : AnalyticAt ℂ factor 0)
    (hfactor_ts : TauCeti.taylorSeries factor 0 = factor_ser)
    (hG_eq : G * (PowerSeries.degExp lam 1 - 1) = factor_ser * PowerSeries.degExp lam x)
    (hcoeff : ∀ n : ℕ, PowerSeries.coeff n G = algebraMap ℚ ℂ (1 / (n.factorial : ℚ)) * a n)
    (hf_eq : ∀ w ∈ Metric.ball (0 : ℂ) r, (if w = 0 then (1 : ℂ) else
      factor w * complexDegenerateExp lam x w / (complexDegenerateExp lam 1 w - 1)) =
      complexDegenerateExp lam x w /
        (denom_factor w * dslope Complex.exp 0 (complexDegLog lam w))) :
    HasSum (fun n : ℕ ↦ a n * (z ^ n / (n.factorial : ℂ))) (if z = 0 then 1
      else factor z * complexDegenerateExp lam x z / (complexDegenerateExp lam 1 z - 1)) := by
  let f : ℂ → ℂ := fun w ↦ if w = 0 then 1
    else factor w * complexDegenerateExp lam x w / (complexDegenerateExp lam 1 w - 1)
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  have hdL : DifferentiableOn ℂ (complexDegLog lam) (Metric.ball 0 r) := fun w hw ↦
    (analyticAt_complexDegLog lam
      (hdisk w (mem_ball_zero_iff.mp hw)).1).differentiableAt.differentiableWithinAt
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 r) :=
    ((by
      rw [show complexDegenerateExp lam x = fun w ↦ Complex.exp (x * complexDegLog lam w) from
        funext (complexDegenerateExp_eq_exp_mul_degLog lam x)]
      exact (hdL.const_mul x).cexp :
      DifferentiableOn ℂ (complexDegenerateExp lam x) (Metric.ball 0 r)).div
      (hdenom_diff.mul (((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_exp.differentiableOn).comp hdL (Set.mapsTo_univ _ _)))
      fun w hw ↦ mul_ne_zero (hdenom_ne w hw)
        (dslope_cexp_zero_ne_zero (hdisk w (mem_ball_zero_iff.mp hw)).2)).congr hf_eq
  have ha_f := hf_diff.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have ha_exp : ∀ y : ℂ, AnalyticAt ℂ (complexDegenerateExp lam y) 0 := fun y ↦ by
    rw [show complexDegenerateExp lam y = fun u ↦ Complex.exp (y * complexDegLog lam u) from
      funext (complexDegenerateExp_eq_exp_mul_degLog lam y)]
    exact (analyticAt_const.mul (analyticAt_complexDegLog lam (hdisk 0 (by simpa using hr)).1)).cexp
  have hts_mul := TauCeti.taylorSeries_congr (f := fun w : ℂ ↦
      f w * (complexDegenerateExp lam 1 w - 1)) (g := fun w ↦ factor w *
      complexDegenerateExp lam x w) (by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with w hw
    obtain ⟨hw1, hw2⟩ := hdisk w (mem_ball_zero_iff.mp hw)
    by_cases hw0 : w = 0
    · simp [f, hw0, hfactor0]
    · have hE0 : complexDegenerateExp lam 1 w - 1 ≠ 0 := by
        rw [complexDegenerateExp_eq_exp_mul_degLog, one_mul]
        exact exp_sub_one_ne_zero_of_ne_zero (complexDegLog_ne_zero_of_ne_zero hw0 hw1) hw2
      simp [f, hw0, div_mul_cancel₀ _ hE0])
  rw [show (fun w : ℂ ↦ f w * (complexDegenerateExp lam 1 w - 1)) =
      f * (complexDegenerateExp lam 1 - fun _ ↦ (1 : ℂ)) from rfl,
    show (fun w : ℂ ↦ factor w * complexDegenerateExp lam x w) =
      factor * complexDegenerateExp lam x from rfl,
    TauCeti.taylorSeries_mul ha_f ((ha_exp 1).sub analyticAt_const),
    TauCeti.taylorSeries_mul hfactor_an (ha_exp x)] at hts_mul
  change TauCeti.taylorSeries f 0 *
    TauCeti.taylorSeries (fun w ↦ complexDegenerateExp lam 1 w - 1) 0 = _ at hts_mul
  rw [show TauCeti.taylorSeries (fun w ↦ complexDegenerateExp lam 1 w - 1) 0 =
      PowerSeries.degExp lam 1 - 1 by
    rw [show (fun w : ℂ ↦ complexDegenerateExp lam 1 w - 1) =
        complexDegenerateExp lam 1 + fun _ ↦ (-1 : ℂ) from by ext; simp [sub_eq_add_neg],
      TauCeti.taylorSeries_add (ha_exp 1) analyticAt_const, taylorSeries_complexDegenerateExp,
      TauCeti.taylorSeries_const, map_neg, map_one, sub_eq_add_neg],
    hfactor_ts, taylorSeries_complexDegenerateExp] at hts_mul
  have hts : TauCeti.taylorSeries f 0 = G := eq_of_mul_degExp_sub_one_eq (hts_mul.trans hG_eq.symm)
  refine (Complex.hasSum_taylorSeries_on_ball hf_diff (mem_ball_zero_iff.mpr hz)).congr_fun
    fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm,
    show (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 = PowerSeries.coeff n (TauCeti.taylorSeries f 0)
      by rw [ha_f.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
        div_eq_inv_mul],
    hts, hcoeff, eq_ratCast]
  push_cast
  ring

private lemma exists_complex_disk_of_real_degLog_bound {lam t : ℝ}
    (h1 : |lam * t| < 1) (h2 : realDegLog (-|lam|) |t| < 2 * Real.pi) :
    ∃ r > 0, |t| < r ∧
      ∀ w : ℂ, ‖w‖ < r → ‖(lam : ℂ) * w‖ < 1 ∧ ‖complexDegLog (lam : ℂ) w‖ < 2 * Real.pi := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [abs_zero, neg_zero, realDegLog_zero_left] at h2
    refine ⟨(|t| + 2 * Real.pi) / 2, by positivity, by linarith, fun w hw ↦ ?_⟩
    simp only [Complex.ofReal_zero, zero_mul, norm_zero, zero_lt_one, complexDegLog_zero_left,
      true_and]
    linarith
  · have habs : 0 < |lam| := abs_pos.mpr hlam
    let g : ℝ → ℝ := fun s ↦ -Real.log (1 - |lam| * s) / |lam|
    have hpos_t : 0 < 1 - |lam| * |t| := by rw [← abs_mul]; linarith
    have hcont_g : ContinuousAt g |t| :=
      (ContinuousAt.comp (g := Real.log) (f := fun s : ℝ ↦ 1 - |lam| * s)
        (Real.continuousAt_log hpos_t.ne') (by fun_prop)).neg.div_const |lam|
    obtain ⟨δ, hδpos, hδ⟩ := Metric.eventually_nhds_iff.mp
      ((hcont_g.eventually_lt continuousAt_const (by
        rw [realDegLog_of_ne_zero (neg_ne_zero.mpr habs.ne')] at h2
        simpa [g, sub_eq_add_neg, neg_mul, div_neg, neg_div] using h2)).and
        ((by fun_prop : ContinuousAt (fun s : ℝ ↦ |lam| * s) |t|).eventually_lt
          continuousAt_const (by simpa [abs_mul] using h1)))
    set r : ℝ := |t| + δ / 2
    have hr_eq : r = |t| + δ / 2 := rfl
    obtain ⟨hr_g, hr_m⟩ := hδ (y := r) (by
      rw [hr_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
      linarith)
    refine ⟨r, by linarith [abs_nonneg t, hr_eq], by linarith [hr_eq], fun w hw ↦ ?_⟩
    have hu : ‖(lam : ℂ) * w‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_lt_mul_of_pos_left hw habs).trans hr_m
    refine ⟨hu, ?_⟩
    have hsum_real :
        HasSum (fun n : ℕ ↦ ‖(lam : ℂ) * w‖ ^ n / (n : ℝ)) (-Real.log (1 - ‖(lam : ℂ) * w‖)) := by
      refine (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log
        (z := (‖(lam : ℂ) * w‖ : ℂ)) (by simpa using hu))).congr_fun (fun n ↦ ?_) |>.trans_eq ?_
      · rw [show (‖(lam : ℂ) * w‖ : ℂ) ^ n / (n : ℂ) = ((‖(lam : ℂ) * w‖ ^ n / (n : ℝ) : ℝ) : ℂ)
          by push_cast; rfl, Complex.ofReal_re]
      · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.neg_re, Complex.log_ofReal_re]
    have hle_tsum : ‖Complex.log (1 + (lam : ℂ) * w)‖ ≤ -Real.log (1 - ‖(lam : ℂ) * w‖) := by
      rw [← (Complex.hasSum_taylorSeries_log hu).tsum_eq, ← hsum_real.tsum_eq]
      exact (norm_tsum_le_tsum_norm (hsum_real.summable.congr fun n ↦ by
        simp [norm_pow])).trans (le_of_eq (tsum_congr fun n ↦ by simp [norm_pow]))
    have hlt_u : ‖(lam : ℂ) * w‖ < |lam| * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_lt_mul_of_pos_left hw habs
    have hlog_lt : -Real.log (1 - ‖(lam : ℂ) * w‖) < -Real.log (1 - |lam| * r) :=
      neg_lt_neg (Real.log_lt_log (by linarith) (by linarith))
    rw [complexDegLog_of_ne_zero (Complex.ofReal_ne_zero.mpr hlam), norm_div, Complex.norm_real,
      Real.norm_eq_abs]
    calc
      ‖Complex.log (1 + (lam : ℂ) * w)‖ / |lam|
          ≤ (-Real.log (1 - ‖(lam : ℂ) * w‖)) / |lam| := by gcongr
      _ < g r := by simp only [g]; gcongr
      _ < 2 * Real.pi := hr_g

/-- Convergent complex generating series for Carlitz degenerate Bernoulli polynomials (`Eq. (2)`)
on any open disk `‖z‖ < r` inside `{w : ℂ | ‖lam * w‖ < 1 ∧ ‖complexDegLog lam w‖ < 2 * π}`. -/
theorem hasSum_complex_carlitzDegBernoulliEval {lam x z : ℂ} {r : ℝ} (hz : ‖z‖ < r)
    (hdisk : ∀ w : ℂ, ‖w‖ < r → ‖lam * w‖ < 1 ∧ ‖complexDegLog lam w‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ carlitzDegBernoulliEval lam x n * (z ^ n / (n.factorial : ℂ)))
      (if z = 0 then 1
        else z * complexDegenerateExp lam x z / (complexDegenerateExp lam 1 z - 1)) := by
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  have hdL : DifferentiableOn ℂ (complexDegLog lam) (Metric.ball 0 r) := fun w hw ↦
    (analyticAt_complexDegLog lam
      (hdisk w (mem_ball_zero_iff.mp hw)).1).differentiableAt.differentiableWithinAt
  have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) r, dslope (complexDegLog lam) 0 w ≠ 0 := fun w hw ↦ by
    have hw1 := (hdisk w (mem_ball_zero_iff.mp hw)).1
    by_cases hw0 : w = 0
    · subst hw0
      rw [dslope_same, (hasDerivAt_complexDegLog_zero lam).deriv]
      exact one_ne_zero
    · rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, complexDegLog_zero_right, sub_zero]
      exact div_ne_zero (complexDegLog_ne_zero_of_ne_zero hw0 hw1) hw0
  refine (hasSum_degBernoulli_complex_core hz hdisk (fun w : ℂ ↦ w - 0)
    (dslope (complexDegLog lam) 0) PowerSeries.X (carlitzDegBernoulliSeries lam x)
    (fun n ↦ carlitzDegBernoulliEval lam x n) ((Complex.differentiableOn_dslope
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).mpr hdL) hden_ne (by simp)
    (analyticAt_id.sub analyticAt_const) TauCeti.taylorSeries_sub_const
    (carlitzDegBernoulliSeries_mul_degExp_sub_one lam x) (coeff_carlitzDegBernoulliSeries lam x)
    fun w hw ↦ ?_).trans_eq (by simp)
  obtain ⟨hw1, hw2⟩ := hdisk w (mem_ball_zero_iff.mp hw)
  by_cases hw0 : w = 0
  · subst hw0
    simp [dslope_same, (hasDerivAt_complexDegLog_zero lam).deriv]
  · have hL0 := complexDegLog_ne_zero_of_ne_zero hw0 hw1
    simp only [ite_eq_right hw0, dslope_of_ne _ hw0, dslope_of_ne _ hL0, slope_def_field,
      sub_zero, complexDegLog_zero_right, Complex.exp_zero,
      complexDegenerateExp_eq_exp_mul_degLog lam 1 w, one_mul]
    field_simp [hw0, hL0, exp_sub_one_ne_zero_of_ne_zero hL0 hw2]

/-- Convergent complex generating series for fully degenerate Bernoulli polynomials (`Eq. (3)`)
on any open disk `‖z‖ < r` inside `{w : ℂ | ‖lam * w‖ < 1 ∧ ‖complexDegLog lam w‖ < 2 * π}`. -/
theorem hasSum_complex_fullyDegBernoulliEval {lam x z : ℂ} {r : ℝ} (hz : ‖z‖ < r)
    (hdisk : ∀ w : ℂ, ‖w‖ < r → ‖lam * w‖ < 1 ∧ ‖complexDegLog lam w‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ fullyDegBernoulliEval lam x n * (z ^ n / (n.factorial : ℂ)))
      (if z = 0 then 1 else complexDegLog lam z * complexDegenerateExp lam x z /
        (complexDegenerateExp lam 1 z - 1)) := by
  have hr : 0 < r := (norm_nonneg z).trans_lt hz
  refine hasSum_degBernoulli_complex_core hz hdisk (complexDegLog lam) (fun _ ↦ (1 : ℂ))
    (PowerSeries.degLog lam) (fullyDegBernoulliSeries lam x)
    (fun n ↦ fullyDegBernoulliEval lam x n) (differentiableOn_const 1) (fun _ _ ↦ one_ne_zero)
    (complexDegLog_zero_right lam) (analyticAt_complexDegLog lam (hdisk 0 (by simpa using hr)).1)
    (taylorSeries_complexDegLog lam) (fullyDegBernoulliSeries_mul_degExp_sub_one lam x)
    (coeff_fullyDegBernoulliSeries lam x) fun w hw ↦ ?_
  obtain ⟨hw1, hw2⟩ := hdisk w (mem_ball_zero_iff.mp hw)
  by_cases hw0 : w = 0
  · subst hw0
    simp [dslope_same]
  · have hL0 := complexDegLog_ne_zero_of_ne_zero hw0 hw1
    simp only [ite_eq_right hw0, dslope_of_ne _ hL0, slope_def_field, sub_zero, Complex.exp_zero,
      complexDegenerateExp_eq_exp_mul_degLog lam 1 w, one_mul]
    field_simp [hL0, exp_sub_one_ne_zero_of_ne_zero hL0 hw2]

private lemma real_hasSum_of_complex_eval {lam t r : ℝ} (ht : |t| < r)
    (hdisk : ∀ w : ℂ, ‖w‖ < r →
      ‖(lam : ℂ) * w‖ < 1 ∧ ‖complexDegLog (lam : ℂ) w‖ < 2 * Real.pi)
    {aR : ℕ → ℝ} {aC : ℕ → ℂ} (hcoef : ∀ n, (aR n : ℂ) = aC n)
    {limR : ℝ} {limC : ℂ} (hlim : limC = (limR : ℂ))
    (hsumC : HasSum (fun n : ℕ ↦ aC n * ((t : ℂ) ^ n / (n.factorial : ℂ))) limC) :
    HasSum (fun n : ℕ ↦ aR n * (t ^ n / (n.factorial : ℝ))) limR := by
  have _ := hdisk (t : ℂ) (by simpa using ht)
  refine ((Complex.hasSum_re hsumC).congr_fun fun n ↦ ?_).trans_eq ?_
  · rw [show aC n * ((t : ℂ) ^ n / (n.factorial : ℂ)) =
        ((aR n * (t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) by rw [← hcoef n]; push_cast; rfl,
      Complex.ofReal_re]
  · rw [hlim, Complex.ofReal_re]

/-- Convergent real generating series for Carlitz degenerate Bernoulli polynomials (`Eq. (2)`)
on any complex disk `‖w‖ < r` inside `{w : ℂ | ‖lam * w‖ < 1 ∧ ‖complexDegLog lam w‖ < 2 * π}`. -/
theorem hasSum_real_carlitzDegBernoulliEval_of_disk {lam x t r : ℝ} (ht : |t| < r)
    (hdisk : ∀ w : ℂ, ‖w‖ < r →
      ‖(lam : ℂ) * w‖ < 1 ∧ ‖complexDegLog (lam : ℂ) w‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ carlitzDegBernoulliEval lam x n * (t ^ n / (n.factorial : ℝ)))
      (if t = 0 then 1
        else t * Real.degenerateExp lam x t / (Real.degenerateExp lam 1 t - 1)) := by
  have h1 : |lam * t| < 1 := by simpa [norm_mul] using (hdisk (t : ℂ) (by simpa using ht)).1
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp h1).1]
  refine real_hasSum_of_complex_eval ht hdisk
    (fun n ↦ by simpa using map_carlitzDegBernoulliEval Complex.ofRealHom lam x n) ?_
    (hasSum_complex_carlitzDegBernoulliEval (x := (x : ℂ)) (by simpa using ht) hdisk)
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · simp only [ht0, Complex.ofReal_ne_zero.mpr ht0, ↓reduceIte]
    rw [complexDegenerateExp_ofReal (x := x) hpos, ← Complex.ofReal_one,
      complexDegenerateExp_ofReal (x := 1) hpos]
    push_cast
    rfl

/-- Convergent real generating series for Carlitz degenerate Bernoulli polynomials (`Eq. (2)`)
under `|lam * t| < 1` and `realDegLog (-|lam|) |t| < 2 * Real.pi`. -/
theorem hasSum_real_carlitzDegBernoulliEval {lam x t : ℝ} (h1 : |lam * t| < 1)
    (h2 : realDegLog (-|lam|) |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ carlitzDegBernoulliEval lam x n * (t ^ n / (n.factorial : ℝ)))
      (if t = 0 then 1
        else t * Real.degenerateExp lam x t / (Real.degenerateExp lam 1 t - 1)) := by
  obtain ⟨r, _, htr, hdisk⟩ := exists_complex_disk_of_real_degLog_bound h1 h2
  exact hasSum_real_carlitzDegBernoulliEval_of_disk htr hdisk

/-- Convergent real generating series for fully degenerate Bernoulli polynomials (`Eq. (3)`)
on any complex disk `‖w‖ < r` inside `{w : ℂ | ‖lam * w‖ < 1 ∧ ‖complexDegLog lam w‖ < 2 * π}`. -/
theorem hasSum_real_fullyDegBernoulliEval_of_disk {lam x t r : ℝ} (ht : |t| < r)
    (hdisk : ∀ w : ℂ, ‖w‖ < r →
      ‖(lam : ℂ) * w‖ < 1 ∧ ‖complexDegLog (lam : ℂ) w‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ fullyDegBernoulliEval lam x n * (t ^ n / (n.factorial : ℝ)))
      (if t = 0 then 1 else realDegLog lam t * Real.degenerateExp lam x t /
        (Real.degenerateExp lam 1 t - 1)) := by
  have h1 : |lam * t| < 1 := by simpa [norm_mul] using (hdisk (t : ℂ) (by simpa using ht)).1
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp h1).1]
  refine real_hasSum_of_complex_eval ht hdisk
    (fun n ↦ by simpa using map_fullyDegBernoulliEval Complex.ofRealHom lam x n) ?_
    (hasSum_complex_fullyDegBernoulliEval (x := (x : ℂ)) (by simpa using ht) hdisk)
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · simp only [ht0, Complex.ofReal_ne_zero.mpr ht0, ↓reduceIte]
    rw [complexDegLog_ofReal hpos, complexDegenerateExp_ofReal (x := x) hpos,
      ← Complex.ofReal_one, complexDegenerateExp_ofReal (x := 1) hpos]
    push_cast
    rfl

/-- Convergent real generating series for fully degenerate Bernoulli polynomials (`Eq. (3)`)
under `|lam * t| < 1` and `realDegLog (-|lam|) |t| < 2 * Real.pi`. -/
theorem hasSum_real_fullyDegBernoulliEval {lam x t : ℝ} (h1 : |lam * t| < 1)
    (h2 : realDegLog (-|lam|) |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ fullyDegBernoulliEval lam x n * (t ^ n / (n.factorial : ℝ)))
      (if t = 0 then 1 else realDegLog lam t * Real.degenerateExp lam x t /
        (Real.degenerateExp lam 1 t - 1)) := by
  obtain ⟨r, _, htr, hdisk⟩ := exists_complex_disk_of_real_degLog_bound h1 h2
  exact hasSum_real_fullyDegBernoulliEval_of_disk htr hdisk

end AnalyticGeneratingSeries

/-! ### Continuity and classical $\lambda \to 0$ limit (`Section 1, line 99`) -/

section RealLimits

private lemma continuous_degenerateDescFactorial_real (x : ℝ) (k : ℕ) :
    Continuous (fun lam : ℝ ↦ degenerateDescFactorial lam x k) := by
  simp_rw [degenerateDescFactorial_def]
  exact continuous_finsetProd _ fun _ _ ↦ by fun_prop

private lemma continuous_coeff_invOfUnit_carlitzDenom_real (m : ℕ) :
    Continuous (fun lam : ℝ ↦
      PowerSeries.coeff m (PowerSeries.invOfUnit (carlitzDenom lam) 1)) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero =>
      simp_rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit]
      exact continuous_const
    | succ m =>
      rw [show (fun lam : ℝ ↦
          PowerSeries.coeff (m + 1) (PowerSeries.invOfUnit (carlitzDenom lam) 1)) =
          fun lam : ℝ ↦ -(1 : ℝ) * ∑ p ∈ Finset.antidiagonal (m + 1), if p.2 < m + 1 then
            PowerSeries.coeff p.1 (carlitzDenom lam) *
              PowerSeries.coeff p.2 (PowerSeries.invOfUnit (carlitzDenom lam) 1) else 0 from by
        ext lam
        rw [PowerSeries.coeff_invOfUnit]
        simp]
      refine continuous_const.mul (continuous_finsetSum _ fun p _ ↦ ?_)
      split_ifs with hp
      · simp_rw [coeff_carlitzDenom, PowerSeries.coeff_degExp, Algebra.smul_def]
        exact (continuous_const.mul (continuous_degenerateDescFactorial_real 1 _)).mul (ih p.2 hp)
      · exact continuous_const

/-- Continuity of $\lambda \mapsto \beta_{n, \lambda}(x)$ on $\mathbb{R}$. -/
theorem continuous_fullyDegBernoulliEval (x : ℝ) (n : ℕ) :
    Continuous (fun lam : ℝ ↦ fullyDegBernoulliEval lam x n) := by
  simp_rw [fullyDegBernoulliEval_eq_sum]
  refine continuous_finsetSum _ fun k _ ↦ (continuous_const.mul ?_).mul
    (continuous_degenerateDescFactorial_real x k)
  simp_rw [fullyDegBernoulliNum_def, fullyDegBernoulliSeries_def, PowerSeries.degExp_zero_right,
    mul_one, PowerSeries.coeff_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_daehee,
    daeheeNumber_div_factorial]
  exact continuous_const.mul (continuous_finsetSum _ fun p _ ↦
    ((continuous_pow p.1).mul continuous_const).mul
      (continuous_coeff_invOfUnit_carlitzDenom_real p.2))

/-- Classical limit $\lim_{\lambda \to 0} \beta_{n, \lambda}(x) = B_n(x)$ (`Section 1, line 99`). -/
theorem tendsto_fullyDegBernoulliEval_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ fullyDegBernoulliEval lam x n) (𝓝 0)
      (𝓝 (Polynomial.aeval x (Polynomial.bernoulli n))) := by
  simpa [fullyDegBernoulliEval_zero_left] using (continuous_fullyDegBernoulliEval x n).tendsto 0

end RealLimits

/-! ### $p$-adic Volkenborn integral identities (`Section 1, lines 104–121`) -/

section VolkenbornIntegral

/-- Convergence of the Volkenborn Riemann averages
$\frac{1}{p^m} \sum_{j=0}^{p^m - 1} f(j) \to v$ in $\mathbb{C}_p$ (`PadicComplex p`). -/
def volkenbornLimit (p : ℕ) [Fact p.Prime] (f : PadicComplex p → PadicComplex p)
    (v : PadicComplex p) : Prop :=
  Filter.Tendsto
    (fun m : ℕ ↦
      (1 / (p : PadicComplex p) ^ m) * ∑ j ∈ Finset.range (p ^ m), f (j : PadicComplex p))
    Filter.atTop (𝓝 v)

/-- Unfolding identity for `volkenbornLimit`. -/
theorem volkenbornLimit_def (p : ℕ) [Fact p.Prime] (f : PadicComplex p → PadicComplex p)
    (v : PadicComplex p) :
    volkenbornLimit p f v ↔
      Filter.Tendsto
        (fun m : ℕ ↦
          (1 / (p : PadicComplex p) ^ m) * ∑ j ∈ Finset.range (p ^ m), f (j : PadicComplex p))
        Filter.atTop (𝓝 v) :=
  Iff.rfl

private lemma padicComplex_natCast_pow_tendsto_zero (p : ℕ) [hp : Fact p.Prime] {d : ℕ}
    (hd : 1 ≤ d) :
    Filter.Tendsto (fun m : ℕ ↦ ((p ^ m : ℕ) : PadicComplex p) ^ d) Filter.atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hpnorm : ‖(p : PadicComplex p)‖ = 1 / (p : ℝ) := by
    rw [← PadicComplex.coe_natCast p, UniformSpace.Completion.norm_coe,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p,
      one_div]
  have hnorm :
      (fun m : ℕ ↦ ‖((p ^ m : ℕ) : PadicComplex p) ^ d‖) =
        fun m : ℕ ↦ ((1 / (p : ℝ)) ^ d) ^ m := by
    ext m
    rw [norm_pow, Nat.cast_pow, norm_pow, hpnorm, ← pow_mul, mul_comm m d, pow_mul]
  rw [hnorm]
  refine tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ?_
  have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.1.one_lt
  exact pow_lt_one₀ (by positivity) ((div_lt_one (by positivity)).mpr hp1) (by omega)

private lemma tendsto_range_sum {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (n : ℕ) (f : ℕ → ℕ → α) (a : ℕ → α)
    (hf : ∀ i ∈ Finset.range n, Filter.Tendsto (fun m ↦ f m i) Filter.atTop (𝓝 (a i))) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ Finset.range n, f m i) Filter.atTop
      (𝓝 (∑ i ∈ Finset.range n, a i)) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact tendsto_const_nhds
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))).add
      (hf n (Finset.self_mem_range_succ n))

/-- Classical Volkenborn integral of monomials on $\mathbb{Z}_p$:
$\int_{\mathbb{Z}_p} y^k\, d\mu(y) = B_k$ in $\mathbb{C}_p$. -/
theorem volkenbornLimit_pow (p : ℕ) [hp : Fact p.Prime] (k : ℕ) :
    volkenbornLimit p (fun y : PadicComplex p ↦ y ^ k)
      (algebraMap ℚ (PadicComplex p) (_root_.bernoulli k)) := by
  rw [volkenbornLimit_def]
  have hp_ne : (p : PadicComplex p) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
  cases k with
  | zero =>
    have hconst :
        (fun m : ℕ ↦
          (1 / (p : PadicComplex p) ^ m) * ∑ j ∈ Finset.range (p ^ m), (j : PadicComplex p) ^ 0) =
        fun _ ↦ algebraMap ℚ (PadicComplex p) (_root_.bernoulli 0) := by
      ext m
      have hpow : (p : PadicComplex p) ^ m ≠ 0 := pow_ne_zero m hp_ne
      simp only [pow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        Nat.cast_pow, _root_.bernoulli_zero, map_one]
      exact one_div_mul_cancel hpow
    rw [hconst]
    exact tendsto_const_nhds
  | succ d =>
    have hq : ∀ m : ℕ,
        (1 / (p : ℚ) ^ m) * ∑ j ∈ Finset.range (p ^ m), (j : ℚ) ^ (d + 1) =
          _root_.bernoulli (d + 1) +
            (1 / ((d + 2 : ℕ) : ℚ)) *
              (((p ^ m : ℕ) : ℚ) ^ (d + 1) +
                ∑ s ∈ Finset.range d,
                  _root_.bernoulli (d - s) * ((d + 2).choose (s + 2) : ℚ) *
                    ((p ^ m : ℕ) : ℚ) ^ (s + 1)) := by
      intro m
      have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.1.ne_zero
      have hN : ((p ^ m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero m hp.1.ne_zero)
      have hd2 : ((d + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hfaul := Polynomial.sum_range_pow_eq_bernoulli_sub (p ^ m) (d + 1)
      rw [Polynomial.bernoulli_def, Polynomial.eval_finsetSum, Finset.sum_range_succ,
        Nat.sub_self, Nat.choose_self] at hfaul
      rw [Finset.sum_range_succ', Nat.sub_zero, Nat.choose_zero_right] at hfaul
      rw [Finset.sum_range_succ', Nat.succ_sub_one, Nat.choose_one_right] at hfaul
      simp only [Polynomial.eval_monomial, Nat.cast_one, mul_one, pow_zero,
        _root_.bernoulli_zero, one_mul, Nat.succ_sub_succ_eq_sub] at hfaul
      have hsum_eq :
          ∑ j ∈ Finset.range (p ^ m), (j : ℚ) ^ (d + 1) =
            (1 / ((d + 2 : ℕ) : ℚ)) *
              (((p ^ m : ℕ) : ℚ) ^ (d + 2) +
                (_root_.bernoulli (d + 1) * ((d + 2 : ℚ) * ((p ^ m : ℕ) : ℚ)) +
                  ∑ s ∈ Finset.range d,
                    _root_.bernoulli (d - s) * ((d + 2).choose (s + 2) : ℚ) *
                      ((p ^ m : ℕ) : ℚ) ^ (s + 2))) := by
        have h1 :
            ((d + 2 : ℕ) : ℚ) * ∑ j ∈ Finset.range (p ^ m), (j : ℚ) ^ (d + 1) =
              ((p ^ m : ℕ) : ℚ) ^ (d + 2) +
                (_root_.bernoulli (d + 1) * ((d + 2 : ℚ) * ((p ^ m : ℕ) : ℚ)) +
                  ∑ s ∈ Finset.range d,
                    _root_.bernoulli (d - s) * ((d + 2).choose (s + 2) : ℚ) *
                      ((p ^ m : ℕ) : ℚ) ^ (s + 2)) := by
          push_cast at hfaul ⊢
          linarith
        rw [← h1]
        field_simp [hd2]
      rw [hsum_eq, ← Nat.cast_pow]
      have hpow1 : ((p ^ m : ℕ) : ℚ) ^ (d + 2) =
          ((p ^ m : ℕ) : ℚ) * ((p ^ m : ℕ) : ℚ) ^ (d + 1) := by ring
      have hpow2 :
          ∑ s ∈ Finset.range d,
            _root_.bernoulli (d - s) * ((d + 2).choose (s + 2) : ℚ) *
              ((p ^ m : ℕ) : ℚ) ^ (s + 2) =
          ((p ^ m : ℕ) : ℚ) *
            ∑ s ∈ Finset.range d,
              _root_.bernoulli (d - s) * ((d + 2).choose (s + 2) : ℚ) *
                ((p ^ m : ℕ) : ℚ) ^ (s + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
      rw [hpow1, hpow2]
      push_cast
      field_simp [hpq, hN, hd2]
      ring
    have hcp :
        (fun m : ℕ ↦
          (1 / (p : PadicComplex p) ^ m) *
            ∑ j ∈ Finset.range (p ^ m), (j : PadicComplex p) ^ (d + 1)) =
        fun m : ℕ ↦
          algebraMap ℚ (PadicComplex p) (_root_.bernoulli (d + 1)) +
            algebraMap ℚ (PadicComplex p) (1 / ((d + 2 : ℕ) : ℚ)) *
              (((p ^ m : ℕ) : PadicComplex p) ^ (d + 1) +
                ∑ s ∈ Finset.range d,
                  algebraMap ℚ (PadicComplex p)
                    (_root_.bernoulli (d - s) * ((d + 2).choose (s + 2) : ℚ)) *
                      ((p ^ m : ℕ) : PadicComplex p) ^ (s + 1)) := by
      ext m
      have h := congrArg (algebraMap ℚ (PadicComplex p)) (hq m)
      simpa using h
    rw [hcp]
    have hlim_sum :
        Filter.Tendsto
          (fun m : ℕ ↦
            ∑ s ∈ Finset.range d,
              algebraMap ℚ (PadicComplex p)
                (_root_.bernoulli (d - s) * ((d + 2).choose (s + 2) : ℚ)) *
                  ((p ^ m : ℕ) : PadicComplex p) ^ (s + 1))
          Filter.atTop (𝓝 0) := by
      simpa using tendsto_range_sum d
        (fun m s ↦
          algebraMap ℚ (PadicComplex p)
            (_root_.bernoulli (d - s) * ((d + 2).choose (s + 2) : ℚ)) *
              ((p ^ m : ℕ) : PadicComplex p) ^ (s + 1))
        (fun _ ↦ 0) fun s _ ↦
        by simpa using tendsto_const_nhds.mul (padicComplex_natCast_pow_tendsto_zero p (by omega))
    have hlim_tot :
        Filter.Tendsto
          (fun m : ℕ ↦
            algebraMap ℚ (PadicComplex p) (_root_.bernoulli (d + 1)) +
              algebraMap ℚ (PadicComplex p) (1 / ((d + 2 : ℕ) : ℚ)) *
                (((p ^ m : ℕ) : PadicComplex p) ^ (d + 1) +
                  ∑ s ∈ Finset.range d,
                    algebraMap ℚ (PadicComplex p)
                      (_root_.bernoulli (d - s) * ((d + 2).choose (s + 2) : ℚ)) *
                        ((p ^ m : ℕ) : PadicComplex p) ^ (s + 1)))
          Filter.atTop
          (𝓝 (algebraMap ℚ (PadicComplex p) (_root_.bernoulli (d + 1)) +
            algebraMap ℚ (PadicComplex p) (1 / ((d + 2 : ℕ) : ℚ)) * (0 + 0))) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul
        ((padicComplex_natCast_pow_tendsto_zero p (by omega)).add hlim_sum))
    simpa using hlim_tot

/-- Witt-type Volkenborn integral identity on $\mathbb{C}_p$ (`Section 1, line 119`):
$\int_{\mathbb{Z}_p} (x + y)_{n, \lambda}\, d\mu(y) = \beta_{n, \lambda}(x)$. -/
theorem volkenbornLimit_degenerateDescFactorial_add (p : ℕ) [Fact p.Prime]
    (lam x : PadicComplex p) (n : ℕ) :
    volkenbornLimit p
      (fun y : PadicComplex p ↦ degenerateDescFactorial lam (x + y) n)
      (fullyDegBernoulliEval lam x n) := by
  rw [volkenbornLimit_def]
  have hterm :
      (fun m : ℕ ↦
        (1 / (p : PadicComplex p) ^ m) *
          ∑ j ∈ Finset.range (p ^ m),
            degenerateDescFactorial lam (x + (j : PadicComplex p)) n) =
      fun m : ℕ ↦
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : PadicComplex p) * degenerateDescFactorial lam x k *
            ∑ l ∈ Finset.range (n - k + 1),
              degenerateStirlingFirst lam (n - k) l *
                ((1 / (p : PadicComplex p) ^ m) *
                  ∑ j ∈ Finset.range (p ^ m), (j : PadicComplex p) ^ l) := by
    ext m
    simp_rw [degenerateDescFactorial_add, degenerateDescFactorial_eq_sum_degenerateStirlingFirst]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hterm, fullyDegBernoulliEval_eq_sum]
  refine tendsto_range_sum (n + 1)
    (fun m k ↦
      (n.choose k : PadicComplex p) * degenerateDescFactorial lam x k *
        ∑ l ∈ Finset.range (n - k + 1),
          degenerateStirlingFirst lam (n - k) l *
            ((1 / (p : PadicComplex p) ^ m) *
              ∑ j ∈ Finset.range (p ^ m), (j : PadicComplex p) ^ l))
    (fun k ↦
      (n.choose k : PadicComplex p) * fullyDegBernoulliNum lam (n - k) *
        degenerateDescFactorial lam x k) fun k _ ↦ ?_
  have hinner :
      Filter.Tendsto
        (fun m : ℕ ↦
          ∑ l ∈ Finset.range (n - k + 1),
            degenerateStirlingFirst lam (n - k) l *
              ((1 / (p : PadicComplex p) ^ m) *
                ∑ j ∈ Finset.range (p ^ m), (j : PadicComplex p) ^ l))
        Filter.atTop
        (𝓝 (∑ l ∈ Finset.range (n - k + 1),
          degenerateStirlingFirst lam (n - k) l *
            algebraMap ℚ (PadicComplex p) (_root_.bernoulli l))) :=
    tendsto_range_sum (n - k + 1)
      (fun m l ↦
        degenerateStirlingFirst lam (n - k) l *
          ((1 / (p : PadicComplex p) ^ m) *
            ∑ j ∈ Finset.range (p ^ m), (j : PadicComplex p) ^ l))
      (fun l ↦
        degenerateStirlingFirst lam (n - k) l *
          algebraMap ℚ (PadicComplex p) (_root_.bernoulli l)) fun l _ ↦
      tendsto_const_nhds.mul (volkenbornLimit_pow p l)
  rw [← fullyDegBernoulliNum_eq_sum_degenerateStirlingFirst_mul_bernoulli] at hinner
  have hmul := (tendsto_const_nhds (x := (n.choose k : PadicComplex p) *
    degenerateDescFactorial lam x k)).mul hinner
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmul

private lemma volkenbornSum_padicComplex_eq (p : ℕ) [Fact p.Prime]
    (f : PadicComplex p → PadicComplex p) (m : ℕ) :
    PadicInt.volkenbornSum
        (fun y : ℤ_[p] ↦ f (algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p]))) m =
      (1 / (p : PadicComplex p) ^ m) *
        ∑ j ∈ Finset.range (p ^ m), f (j : PadicComplex p) := by
  rw [PadicInt.volkenbornSum_def, Algebra.smul_def, map_inv₀, map_pow, map_natCast, one_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Equivalence between `volkenbornLimit` on `ℂ_[p]` and `PadicInt.HasVolkenbornIntegral`
(`Section 1, lines 105–108`). -/
theorem volkenbornLimit_iff_hasVolkenbornIntegral (p : ℕ) [Fact p.Prime]
    (f : PadicComplex p → PadicComplex p) (v : PadicComplex p) :
    volkenbornLimit p f v ↔
      PadicInt.HasVolkenbornIntegral
        (fun y : ℤ_[p] ↦ f (algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p]))) v := by
  rw [volkenbornLimit_def, PadicInt.hasVolkenbornIntegral_iff]
  exact Filter.tendsto_congr (fun m ↦ (volkenbornSum_padicComplex_eq p f m).symm)

/-- Fundamental translation property of the Volkenborn integral (`Section 1, line 111`):
$\int_{\mathbb{Z}_p} f(y + 1)\, d\mu(y) - \int_{\mathbb{Z}_p} f(y)\, d\mu(y) = f'(0)$
for any $C^1$ function $f : \mathbb{Z}_p \to \mathbb{C}_p$. -/
theorem volkenbornIntegral_shift_sub_eq_padicDeriv (p : ℕ) [Fact p.Prime]
    {f : ℤ_[p] → PadicComplex p} (hf : PadicInt.ContDiffOne f) :
    PadicInt.volkenbornIntegral (fun y ↦ f (y + 1)) - PadicInt.volkenbornIntegral f =
      PadicInt.padicDeriv f 0 :=
  hf.volkenbornIntegral_shift_sub

/-- `volkenbornLimit` form of the fundamental translation property (`Section 1, line 111`). -/
theorem volkenbornLimit_shift_of_contDiffOne (p : ℕ) [Fact p.Prime]
    {f : PadicComplex p → PadicComplex p}
    (hf : PadicInt.ContDiffOne
      (fun y : ℤ_[p] ↦ f (algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])))) :
    volkenbornLimit p (fun y ↦ f (y + 1))
      (PadicInt.volkenbornIntegral
          (fun y : ℤ_[p] ↦ f (algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p]))) +
        PadicInt.padicDeriv
          (fun y : ℤ_[p] ↦ f (algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p]))) 0) := by
  rw [volkenbornLimit_iff_hasVolkenbornIntegral]
  have hshift := hf.hasVolkenbornIntegral.shift_one (hf.hasPadicDerivAt 0)
  simpa only [PadicInt.coe_add, PadicInt.coe_one, map_add, map_one] using hshift

/-- On `‖lam * t‖ < 1` with `lam ≠ 0`, `Padic.degLog lam t = log(1 + lam * t) / lam`. -/
theorem padicComplex_degLog_eq_logOneAdd_div (p : ℕ) [Fact p.Prime]
    {lam t : PadicComplex p} (hlam : lam ≠ 0) (ht : ‖lam * t‖ < 1) :
    Padic.degLog lam t = PadicComplex.logOneAdd (lam * t) / lam := by
  have h1 : HasSum
      (fun k : ℕ ↦ (-1 : PadicComplex p) ^ k * (lam * t) ^ (k + 1) /
        ((k + 1 : ℕ) : PadicComplex p))
      (PadicComplex.logOneAdd (lam * t)) :=
    PadicComplex.hasSum_logOneAdd ht
  have h2 : HasSum
      (fun k : ℕ ↦ lam * ((-lam) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : PadicComplex p)))
      (lam * Padic.degLog lam t) :=
    (Padic.hasSum_degLog (p := p) ht).mul_left lam
  have hfun :
      (fun k : ℕ ↦ (-1 : PadicComplex p) ^ k * (lam * t) ^ (k + 1) /
        ((k + 1 : ℕ) : PadicComplex p)) =
      fun k : ℕ ↦ lam * ((-lam) ^ k * t ^ (k + 1) / ((k + 1 : ℕ) : PadicComplex p)) := by
    ext k
    rw [neg_pow, mul_pow, pow_succ]
    ring
  rw [hfun] at h1
  exact eq_div_of_mul_eq hlam (by rw [mul_comm, ← h1.unique h2])

/-- Analytic Volkenborn integral generating identity on $\mathbb{Z}_p$ (`Section 1, Eq. (3-1)`,
lines 114–116), `PadicInt.volkenbornIntegral` form: for $\lambda, x, t \in \mathbb{C}_p$ with
$t \ne 0$ and $\max(1, \|x\|_p, \|\lambda\|_p)\, \|t\|_p < p^{-1/(p-1)}$,
$$\int_{\mathbb{Z}_p} e_\lambda^{x+y}(t)\, d\mu(y) =
  \frac{L_\lambda(t)}{e_\lambda(t) - 1} e_\lambda^x(t).$$ -/
theorem volkenbornIntegral_degenerateExp_add (p : ℕ) [Fact p.Prime]
    {lam x t : PadicComplex p} (ht0 : t ≠ 0)
    (ht : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun y : ℤ_[p] ↦
          Padic.degenerateExp lam (x + algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])) t) =
      Padic.degLog lam t / (Padic.degenerateExp lam 1 t - 1) *
        Padic.degenerateExp lam x t := by
  have ht1 : max 1 ‖lam‖ * ‖t‖ < Padic.expRadius p :=
    (mul_le_mul_of_nonneg_right (max_le_max_left 1 (le_max_right ‖x‖ ‖lam‖))
      (norm_nonneg t)).trans_lt ht
  have htx : max ‖x‖ ‖lam‖ * ‖t‖ < Padic.expRadius p :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 (max ‖x‖ ‖lam‖)) (norm_nonneg t)).trans_lt ht
  have hconv0 : max 1 (max ‖(0 : PadicComplex p)‖ ‖lam‖) * ‖t‖ < Padic.expRadius p := by
    rwa [norm_zero, max_eq_right (norm_nonneg lam)]
  have hc1 : PadicInt.ContDiffOne
      (fun y : ℤ_[p] ↦
        Padic.degenerateExp lam (algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])) t) := by
    simpa only [zero_add] using Padic.contDiffOne_degenerateExp_add (p := p) hconv0
  have hfun :
      (fun y : ℤ_[p] ↦
        Padic.degenerateExp lam (x + algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])) t) =
      fun y : ℤ_[p] ↦ Padic.degenerateExp lam x t *
        Padic.degenerateExp lam (algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])) t :=
    funext fun y ↦ by
      have hy_norm : ‖algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])‖ ≤ 1 := by
        rw [norm_algebraMap']
        exact y.norm_le_one
      have hty : max ‖algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])‖ ‖lam‖ * ‖t‖ <
          Padic.expRadius p :=
        (mul_le_mul_of_nonneg_right (max_le_max_right ‖lam‖ hy_norm)
          (norm_nonneg t)).trans_lt ht1
      exact Padic.degenerateExp_add (p := p) htx hty
  let mulL : PadicComplex p →L[ℚ_[p]] PadicComplex p :=
    ⟨LinearMap.mulLeft ℚ_[p] (Padic.degenerateExp lam x t), continuous_const.mul continuous_id⟩
  have hmap := mulL.map_volkenbornIntegral hc1.volkenbornIntegrable
  change Padic.degenerateExp lam x t *
      PadicInt.volkenbornIntegral
        (fun y : ℤ_[p] ↦
          Padic.degenerateExp lam (algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])) t) =
      PadicInt.volkenbornIntegral
        (fun y : ℤ_[p] ↦
          Padic.degenerateExp lam x t *
            Padic.degenerateExp lam (algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])) t) at hmap
  rw [hfun, ← hmap, PaperLib.PadicInt.volkenbornIntegral_degenerateExp (p := p) ht0 ht1, mul_comm]

/-- Analytic Volkenborn integral generating identity on $\mathbb{Z}_p$ (`Section 1, Eq. (3-1)`,
lines 114–116), `volkenbornLimit` form. -/
theorem volkenbornLimit_degenerateExp_add (p : ℕ) [Fact p.Prime]
    {lam x t : PadicComplex p} (ht0 : t ≠ 0)
    (ht : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < Padic.expRadius p) :
    volkenbornLimit p
      (fun y : PadicComplex p ↦ Padic.degenerateExp lam (x + y) t)
      (Padic.degLog lam t / (Padic.degenerateExp lam 1 t - 1) *
        Padic.degenerateExp lam x t) := by
  rw [volkenbornLimit_iff_hasVolkenbornIntegral, ← volkenbornIntegral_degenerateExp_add p ht0 ht]
  exact (Padic.contDiffOne_degenerateExp_add (p := p) ht).hasVolkenbornIntegral

/-- Literal `Eq. (3-1)` (`Section 1, lines 114–116`) for $\lambda \ne 0$, $t \ne 0$,
`PadicInt.volkenbornIntegral` form:
$$\int_{\mathbb{Z}_p} e_\lambda^{x+y}(t)\, d\mu(y) =
  \frac{\log(1 + \lambda t)}{\lambda (e_\lambda(t) - 1)} e_\lambda^x(t).$$ -/
theorem volkenbornIntegral_degenerateExp_add_of_ne_zero (p : ℕ) [Fact p.Prime]
    {lam x t : PadicComplex p} (hlam : lam ≠ 0) (ht0 : t ≠ 0)
    (ht : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun y : ℤ_[p] ↦
          Padic.degenerateExp lam (x + algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])) t) =
      PadicComplex.logOneAdd (lam * t) /
        (lam * (Padic.degenerateExp lam 1 t - 1)) * Padic.degenerateExp lam x t := by
  have hlt : ‖lam * t‖ < 1 := by
    rw [norm_mul]
    have h1 : ‖lam‖ * ‖t‖ ≤ max 1 (max ‖x‖ ‖lam‖) * ‖t‖ :=
      mul_le_mul_of_nonneg_right ((le_max_right ‖x‖ ‖lam‖).trans (le_max_right 1 _))
        (norm_nonneg t)
    exact (h1.trans_lt ht).trans (Padic.expRadius_lt_one (p := p))
  rw [volkenbornIntegral_degenerateExp_add p ht0 ht,
    padicComplex_degLog_eq_logOneAdd_div p hlam hlt, div_div]

/-- Literal `Eq. (3-1)` (`Section 1, lines 114–116`) for $\lambda \ne 0$, $t \ne 0$,
`volkenbornLimit` form. -/
theorem volkenbornLimit_degenerateExp_add_of_ne_zero (p : ℕ) [Fact p.Prime]
    {lam x t : PadicComplex p} (hlam : lam ≠ 0) (ht0 : t ≠ 0)
    (ht : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < Padic.expRadius p) :
    volkenbornLimit p
      (fun y : PadicComplex p ↦ Padic.degenerateExp lam (x + y) t)
      (PadicComplex.logOneAdd (lam * t) /
        (lam * (Padic.degenerateExp lam 1 t - 1)) * Padic.degenerateExp lam x t) := by
  rw [volkenbornLimit_iff_hasVolkenbornIntegral,
    ← volkenbornIntegral_degenerateExp_add_of_ne_zero p hlam ht0 ht]
  exact (Padic.contDiffOne_degenerateExp_add (p := p) ht).hasVolkenbornIntegral

private lemma fullyDegBernoulliSeries_zero_eq_paperLib {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) :
    fullyDegBernoulliSeries lam 0 = PaperLib.PowerSeries.fullyDegBernoulli R lam := by
  apply eq_of_mul_degExp_sub_one_eq (lam := lam)
  rw [fullyDegBernoulliSeries_mul_degExp_sub_one, PowerSeries.degExp_zero_right, mul_one,
    mul_comm, PaperLib.PowerSeries.degExp_sub_one_mul_fullyDegBernoulli]

/-- Volkenborn integral and generating-series identity for fully degenerate Bernoulli polynomials
on $\mathbb{C}_p$ (`Section 1, Eqs. (1), (3), (3-1)`, lines 114–120), including `t = 0` and
`\lambda = 0`:
$$\int_{\mathbb{Z}_p} e_\lambda^{x+y}(t)\, d\mu(y) =
  \sum_{n=0}^{\infty} \beta_{n, \lambda}(x) \frac{t^n}{n!}.$$ -/
theorem volkenbornIntegral_degenerateExp_add_eq_tsum (p : ℕ) [Fact p.Prime]
    {lam x t : PadicComplex p}
    (ht : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun y : ℤ_[p] ↦
          Padic.degenerateExp lam (x + algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])) t) =
      ∑' n : ℕ, fullyDegBernoulliEval lam x n * (t ^ n / (n.factorial : PadicComplex p)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [Padic.degenerateExp_zero_right, PadicInt.volkenbornIntegral_const]
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [zero_pow hn]
  · set M : ℝ := max 1 (max ‖x‖ ‖lam‖)
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
    set r : ℝ := Padic.expRadius p / M
    have hr0 : 0 ≤ r := div_nonneg Padic.expRadius_pos.le hM_pos.le
    have htr : ‖t‖ < r := (lt_div_iff₀' hM_pos).mpr ht
    have hr1 : r * max 1 ‖lam‖ ≤ Padic.expRadius p := by
      have hle : max 1 ‖lam‖ ≤ M := max_le_max_left 1 (le_max_right ‖x‖ ‖lam‖)
      calc r * max 1 ‖lam‖ ≤ r * M := mul_le_mul_of_nonneg_left hle hr0
        _ = Padic.expRadius p := div_mul_cancel₀ _ hM_pos.ne'
    have hr2 : max ‖x‖ ‖lam‖ * r ≤ Padic.expRadius p := by
      have hle : max ‖x‖ ‖lam‖ ≤ M := le_max_right 1 _
      calc max ‖x‖ ‖lam‖ * r ≤ M * r := mul_le_mul_of_nonneg_right hle hr0
        _ = Padic.expRadius p := mul_div_cancel₀ _ hM_pos.ne'
    have hb1 : PowerSeries.IsBoundedPadic r
        (PaperLib.PowerSeries.fullyDegBernoulli (PadicComplex p) lam) :=
      PaperLib.Padic.isBoundedPadic_fullyDegBernoulli (p := p) hr0 hr1
    have hb2 : PowerSeries.IsBoundedPadic r (PowerSeries.degExp lam x) :=
      Padic.isBoundedPadic_degExp (p := p) hr0 hr2
    have htsum :
        (∑' n : ℕ, fullyDegBernoulliEval lam x n * (t ^ n / (n.factorial : PadicComplex p))) =
          PowerSeries.ultrametricEval (fullyDegBernoulliSeries lam x) t := by
      rw [PowerSeries.ultrametricEval_def]
      refine tsum_congr fun n ↦ ?_
      rw [coeff_fullyDegBernoulliSeries, map_div₀, map_one, map_natCast, div_eq_mul_inv]
      ring
    have ht1 : max 1 ‖lam‖ * ‖t‖ < Padic.expRadius p :=
      (mul_le_mul_of_nonneg_right (max_le_max_left 1 (le_max_right ‖x‖ ‖lam‖))
        (norm_nonneg t)).trans_lt ht
    rw [htsum, fullyDegBernoulliSeries_eq_zero_mul, fullyDegBernoulliSeries_zero_eq_paperLib,
      PowerSeries.ultrametricEval_mul hb1 hb2 htr,
      PaperLib.Padic.ultrametricEval_fullyDegBernoulli (p := p) ht0 ht1,
      ← Padic.degenerateExp_eq_ultrametricEval, volkenbornIntegral_degenerateExp_add p ht0 ht]

/-- `volkenbornLimit` form of `volkenbornIntegral_degenerateExp_add_eq_tsum` (`Section 1,
Eqs. (1), (3), (3-1)`, lines 114–120). -/
theorem volkenbornLimit_degenerateExp_add_eq_tsum (p : ℕ) [Fact p.Prime]
    {lam x t : PadicComplex p}
    (ht : max 1 (max ‖x‖ ‖lam‖) * ‖t‖ < Padic.expRadius p) :
    volkenbornLimit p
      (fun y : PadicComplex p ↦ Padic.degenerateExp lam (x + y) t)
      (∑' n : ℕ, fullyDegBernoulliEval lam x n * (t ^ n / (n.factorial : PadicComplex p))) := by
  rw [volkenbornLimit_iff_hasVolkenbornIntegral,
    ← volkenbornIntegral_degenerateExp_add_eq_tsum p ht]
  exact (Padic.contDiffOne_degenerateExp_add (p := p) ht).hasVolkenbornIntegral

end VolkenbornIntegral

/-- Concrete non-vacuity and separation witness on $\mathbb{Q}$ verifying explicit `n = 1, 2`
evaluations of `carlitzDegBernoulliEval`, `fullyDegBernoulliEval`, and `degPolyBernoulliEval`,
together with `Eq. (45)` specialization and strict separation across families and parameters. -/
theorem exists_degBernoulliAnalytic_witness :
    Nontrivial ℚ ∧ carlitzDegBernoulliEval (2 : ℚ) 3 1 = 7 / 2 ∧
      carlitzDegBernoulliEval (2 : ℚ) 3 2 = 11 / 2 ∧
      fullyDegBernoulliEval (2 : ℚ) 3 1 = 5 / 2 ∧
      fullyDegBernoulliEval (2 : ℚ) 3 2 = 7 / 6 ∧
      degPolyBernoulliEval (2 : ℚ) 3 2 1 = 11 / 4 ∧
      degPolyBernoulliEval (2 : ℚ) 3 1 2 = carlitzDegBernoulliEval (-2 : ℚ) 4 2 ∧
      carlitzDegBernoulliEval (2 : ℚ) 3 1 ≠ fullyDegBernoulliEval (2 : ℚ) 3 1 ∧
      degPolyBernoulliEval (2 : ℚ) 3 2 1 ≠ degPolyBernoulliEval (2 : ℚ) 3 1 1 := by
  have hc1 : carlitzDegBernoulliEval (2 : ℚ) 3 1 = 7 / 2 := by
    simp [carlitzDegBernoulliEval_eq_sum, Finset.sum_range_succ, carlitzDegBernoulliNum_one]
    norm_num
  have hf1 : fullyDegBernoulliEval (2 : ℚ) 3 1 = 5 / 2 := by
    simp [fullyDegBernoulliEval_eq_sum, Finset.sum_range_succ, fullyDegBernoulliNum_one]
    norm_num
  have hp1 : degPolyBernoulliEval (2 : ℚ) 3 2 1 = 11 / 4 := by
    simp [degPolyBernoulliEval_eq_sum, Finset.sum_range_succ, degPolyBernoulliNum_one]
    norm_num
  have hp1_1 : degPolyBernoulliEval (2 : ℚ) 3 1 1 = 5 / 2 := by
    simp [degPolyBernoulliEval_eq_sum, Finset.sum_range_succ, degPolyBernoulliNum_one]
    norm_num
  have hc2 : carlitzDegBernoulliEval (2 : ℚ) 3 2 = 11 / 2 := by
    have h3 := congrArg (PowerSeries.coeff 3)
      (carlitzDegBernoulliSeries_mul_degExp_sub_one (2 : ℚ) 3)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      PowerSeries.coeff_succ_X_mul] at h3
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_degExp, coeff_carlitzDegBernoulliSeries,
      carlitzDegBernoulliEval_zero_right, hc1] at h3
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ] at h3
    linarith
  have hf2 : fullyDegBernoulliEval (2 : ℚ) 3 2 = 7 / 6 := by
    have h3 := congrArg (PowerSeries.coeff 3)
      (fullyDegBernoulliSeries_mul_degExp_sub_one (2 : ℚ) 3)
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h3
    simp only [Nat.sub_zero, Nat.reduceSub, Nat.sub_self, map_sub, PowerSeries.coeff_one,
      PowerSeries.coeff_degLog_succ, PowerSeries.coeff_degExp, coeff_fullyDegBernoulliSeries,
      fullyDegBernoulliEval_zero_right, hf1] at h3
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ] at h3
    linarith
  refine ⟨inferInstance, hc1, hc2, hf1, hf2, hp1, ?_, ?_, ?_⟩
  · have h := degPolyBernoulliEval_one_left (2 : ℚ) 3 2
    norm_num at h
    exact h
  · rw [hc1, hf1]
    norm_num
  · rw [hp1, hp1_1]
    norm_num

private lemma padicComplex_three_norm : ‖(3 : PadicComplex 3)‖ = (3 : ℝ)⁻¹ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa using PadicComplex.norm_p 3

private lemma padicComplex_three_norm_one_sub {y : PadicComplex 3} (hy : ‖y‖ < 1) :
    ‖(1 : PadicComplex 3) - y‖ = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max 1 (-y)).trans (max_le (by simp) ?_)
    simpa [norm_neg] using hy.le
  · by_contra! hlt
    have h1 : ‖(1 : PadicComplex 3)‖ ≤ max ‖(1 : PadicComplex 3) - y‖ ‖y‖ := by
      simpa using IsUltrametricDist.norm_add_le_max ((1 : PadicComplex 3) - y) y
    have hmax : max ‖(1 : PadicComplex 3) - y‖ ‖y‖ < 1 := max_lt hlt hy
    linarith [show ‖(1 : PadicComplex 3)‖ = 1 by simp]

private lemma padicComplex_natCast_norm_le_one (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ‖(n : PadicComplex p)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))

private lemma padicComplex_three_not_summable_div_factorial {a : ℕ → PadicComplex 3}
    (ha : ∀ k : ℕ, ‖a k‖ = 1) :
    ¬ Summable (fun k : ℕ ↦ a k / (k.factorial : PadicComplex 3)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro hs
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖a k / (k.factorial : PadicComplex 3)‖)
      Filter.atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  set k := max N 3
  have hkN : N ≤ k := le_max_left N 3
  have hk3 : 3 ≤ k := le_max_right N 3
  have hdvd : 3 ∣ k.factorial := Nat.dvd_factorial (by decide) hk3
  obtain ⟨m, hm⟩ := hdvd
  have hfac_ne : (k.factorial : PadicComplex 3) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm_norm : ‖(m : PadicComplex 3)‖ ≤ 1 := padicComplex_natCast_norm_le_one 3 m
  have hfac_norm : ‖(k.factorial : PadicComplex 3)‖ ≤ (3 : ℝ)⁻¹ := by
    simp only [hm, Nat.cast_mul, Nat.cast_ofNat, norm_mul, padicComplex_three_norm]
    exact mul_le_of_le_one_right (by positivity) hm_norm
  have hfac_pos : 0 < ‖(k.factorial : PadicComplex 3)‖ := norm_pos_iff.mpr hfac_ne
  have hge : (1 : ℝ) ≤ ‖a k / (k.factorial : PadicComplex 3)‖ := by
    rw [norm_div, ha k, one_div]
    have hinv : ((3 : ℝ)⁻¹)⁻¹ ≤ ‖(k.factorial : PadicComplex 3)‖⁻¹ :=
      inv_anti₀ hfac_pos hfac_norm
    norm_num at hinv
    linarith
  have hlt : ‖a k / (k.factorial : PadicComplex 3)‖ < 1 := by
    simpa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN k hkN
  linarith

/-- Sharpness witness for `Section 1, Eq. (3-1)` (`main.tex:113`): the paper's stated
condition $|\lambda t|_p < p^{-1/(p-1)}$ alone does not guarantee convergence of the degenerate
exponential series (1) in $\mathbb{C}_p$, nor does $\max(1, \|\lambda\|_p)\|t\|_p < r_p$
without bounding $\|x t\|_p$. -/
theorem exists_padic_degExp_not_summable_witness :
    ‖(3 : PadicComplex 3) * (1 : PadicComplex 3)‖ < Padic.expRadius 3 ∧
      ¬ Summable (fun k : ℕ ↦
        degenerateDescFactorial (3 : PadicComplex 3) 1 k *
          ((1 : PadicComplex 3) ^ k / (k.factorial : PadicComplex 3))) ∧
    ‖(0 : PadicComplex 3) * (1 : PadicComplex 3)‖ < Padic.expRadius 3 ∧
      ¬ Summable (fun k : ℕ ↦
        degenerateDescFactorial (0 : PadicComplex 3) 1 k *
          ((1 : PadicComplex 3) ^ k / (k.factorial : PadicComplex 3))) ∧
    max 1 ‖(3 : PadicComplex 3)‖ * ‖(3 : PadicComplex 3)‖ < Padic.expRadius 3 ∧
      ¬ Summable (fun k : ℕ ↦
        degenerateDescFactorial (3 : PadicComplex 3) ((3 : PadicComplex 3)⁻¹) k *
          ((3 : PadicComplex 3) ^ k / (k.factorial : PadicComplex 3))) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hrad : (3 : ℝ)⁻¹ < Padic.expRadius 3 := Padic.inv_lt_expRadius (p := 3) (by decide)
  have h3_lt_1 : (3 : ℝ)⁻¹ < 1 := by norm_num
  have hnorm_nat : ∀ j : ℕ, ‖(j : PadicComplex 3)‖ ≤ 1 := padicComplex_natCast_norm_le_one 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [padicComplex_three_norm] using hrad
  · have ha : ∀ k : ℕ, ‖degenerateDescFactorial (3 : PadicComplex 3) 1 k‖ = 1 := fun k ↦ by
      rw [degenerateDescFactorial_def, norm_prod]
      refine Finset.prod_eq_one fun j _ ↦ padicComplex_three_norm_one_sub ?_
      rw [norm_mul, padicComplex_three_norm]
      exact (mul_le_of_le_one_left (by positivity) (hnorm_nat j)).trans_lt h3_lt_1
    have heq :
        (fun k : ℕ ↦
          degenerateDescFactorial (3 : PadicComplex 3) 1 k *
            ((1 : PadicComplex 3) ^ k / (k.factorial : PadicComplex 3))) =
        fun k : ℕ ↦
          degenerateDescFactorial (3 : PadicComplex 3) 1 k / (k.factorial : PadicComplex 3) := by
      ext k; rw [one_pow, one_div, div_eq_mul_inv]
    rw [heq]
    exact padicComplex_three_not_summable_div_factorial ha
  · simpa using Padic.expRadius_pos (p := 3)
  · have ha : ∀ k : ℕ, ‖(1 : PadicComplex 3)‖ = 1 := fun _ ↦ by simp
    have heq :
        (fun k : ℕ ↦
          degenerateDescFactorial (0 : PadicComplex 3) 1 k *
            ((1 : PadicComplex 3) ^ k / (k.factorial : PadicComplex 3))) =
        fun k : ℕ ↦ (1 : PadicComplex 3) / (k.factorial : PadicComplex 3) := by
      ext k; rw [degenerateDescFactorial_zero_left, one_pow, one_mul]
    rw [heq]
    exact padicComplex_three_not_summable_div_factorial ha
  · rw [padicComplex_three_norm, max_eq_left (by norm_num), one_mul]
    exact hrad
  · have h3ne : (3 : PadicComplex 3) ≠ 0 := by norm_num
    have heq :
        (fun k : ℕ ↦
          degenerateDescFactorial (3 : PadicComplex 3) ((3 : PadicComplex 3)⁻¹) k *
            ((3 : PadicComplex 3) ^ k / (k.factorial : PadicComplex 3))) =
        fun k : ℕ ↦
          (∏ j ∈ Finset.range k, ((1 : PadicComplex 3) - (j : PadicComplex 3) * 9)) /
            (k.factorial : PadicComplex 3) := by
      ext k
      rw [mul_div_assoc']
      congr 1
      rw [degenerateDescFactorial_def,
        show (3 : PadicComplex 3) ^ k = ∏ _j ∈ Finset.range k, (3 : PadicComplex 3) by
          rw [Finset.prod_const, Finset.card_range],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [sub_mul, inv_mul_cancel₀ h3ne]
      ring_nf
    rw [heq]
    refine padicComplex_three_not_summable_div_factorial fun k ↦ ?_
    rw [norm_prod]
    refine Finset.prod_eq_one fun j _ ↦ padicComplex_three_norm_one_sub ?_
    rw [norm_mul, show (9 : PadicComplex 3) = (3 : PadicComplex 3) * 3 by norm_num, norm_mul,
      padicComplex_three_norm]
    exact (mul_le_of_le_one_left (by positivity) (hnorm_nat j)).trans_lt (by norm_num)

/-- Guard witness at `t = 0`: the Volkenborn integral of $e_\lambda^{x+y}(0)$ is $1$, whereas the
totalized quotient $\frac{L_\lambda(0)}{e_\lambda(0) - 1} e_\lambda^x(0)$ evaluates to $0$. -/
theorem volkenbornIntegral_degenerateExp_add_zero_ne (p : ℕ) [Fact p.Prime]
    (lam x : PadicComplex p) :
    PadicInt.volkenbornIntegral
        (fun y : ℤ_[p] ↦
          Padic.degenerateExp lam (x + algebraMap ℚ_[p] (PadicComplex p) (y : ℚ_[p])) 0) ≠
      Padic.degLog lam 0 / (Padic.degenerateExp lam 1 0 - 1) *
        Padic.degenerateExp lam x 0 := by
  simp

end Papers.arxiv_2202_04819
