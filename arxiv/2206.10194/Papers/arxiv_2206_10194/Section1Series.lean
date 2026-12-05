module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Degenerate
   r-associated Stirling numbers", arXiv:2206.10194 (v1), https://arxiv.org/abs/2206.10194v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import PaperLib.Combinatorics.Enumerative.RestrictedStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Papers.arxiv_2206_10194.Prelims
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Analytic.TaylorSeries

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1 Generating Series, Taylor Bridges, and Background Errata

Analytic Taylor bridges and Section 1 generating-function identities from Taekyun Kim and
Dae San Kim, *Degenerate $r$-associated Stirling numbers* (`arXiv:2206.10194v1`), extending
`Papers.arxiv-2206.10194.Prelims`.

## Main declarations

- `complexDegInvLog`, `analyticAt_complexDegInvLog`, `taylorSeries_complexDegInvLog_zero`,
  `taylorSeries_poly_zero`, `hasSum_real_of_complex_taylorSeries`: complex-analytic inverse
  degenerate logarithm and general real Taylor-series bridge from `TauCeti.taylorSeries` on the
  open unit disk.
- `hasSum_realDegInvLog`, `hasSum_degenerateStirlingFirstInv_div_factorial`,
  `hasSum_degenerateStirlingSecond_div_factorial`: convergent real exponential generating series
  for eq. (3), eq. (7), and eq. (8) valid for all $\lambda \in \mathbb{R}$.
- `stirlingSecondAssocPow`, `exp_sub_trunc_pow_eq_factorial_smul`,
  `hasSum_stirlingSecondAssoc_div_factorial`,
  `hasSum_stirlingSecondAssoc_div_factorial_from_mul`: formal and convergent real generating
  series for classical $r$-associated Stirling numbers of the second kind (eq. (10)).
- `erratum_eq4_literal_counterexample`, `erratum_stirlingSecondAssoc_init_counterexample`:
  counterexamples for the missing $t^n / n!$ factor in literal eq. (4) (`main.tex:89`) and the
  inaccurate initial conditions for $S_2^{(r)}(n, k)$ at `main.tex:125`.

## Source correspondence

- `main.tex` Section 1 (`main.tex:81-125`):
  - eq. (3): `hasSum_realDegInvLog`.
  - eq. (4)--(6): `erratum_eq4_literal_counterexample`,
    `Real.hasSum_signedStirlingFirst_div_factorial`, `Real.hasSum_stirlingSecond_div_factorial`,
    `Nat.signedStirlingFirst_succ_succ`, `Nat.stirlingSecond_succ_succ`.
  - eq. (7)--(8): `hasSum_degenerateStirlingFirstInv_div_factorial`,
    `hasSum_degenerateStirlingSecond_div_factorial`.
  - eq. (10)--(11): `stirlingSecondAssocPow`, `exp_sub_trunc_pow_eq_factorial_smul`,
    `hasSum_stirlingSecondAssoc_div_factorial`, `erratum_stirlingSecondAssoc_init_counterexample`.

## Formalization Notes

- `main.tex:89` (eq. (4)) omits $t^n / n!$ in the summand of $\sum_{n=k}^\infty S_1(n, k)$,
  producing a divergent series (`erratum_eq4_literal_counterexample`).
- `main.tex:125` claims $S_2^{(r)}(n, k) = 0$ if $k = 0$ and $S_2^{(r)}(n, k) = 1$ if $n = r k$,
  which fails at $(0, 0)$ (where $S_2^{(r)}(0, 0) = 1$) and at $(r, n, k) = (2, 4, 2)$ (where
  $S_2^{(2)}(4, 2) = 3 \neq 1$), verified in `erratum_stirlingSecondAssoc_init_counterexample`.
-/

public section

namespace Papers.arxiv_2206_10194

open Finset Combinatorics
open scoped Topology PowerSeries

/-! ### Complex inverse degenerate logarithm and real Taylor bridge -/

section ComplexTaylorBridge

/-- Complex inverse degenerate logarithm
$\log_\lambda(1 + w) = \frac{(1 + w)^\lambda - 1}{\lambda}$ for $\lambda \neq 0$, extended at
$\lambda = 0$ by `Complex.log (1 + w)`. -/
@[expose] noncomputable def complexDegInvLog (lam w : ℂ) : ℂ :=
  if lam = 0 then Complex.log (1 + w) else ((1 + w) ^ lam - 1) / lam

/-- Definitional unfolding of `complexDegInvLog`. -/
theorem complexDegInvLog_def (lam w : ℂ) :
    complexDegInvLog lam w = if lam = 0 then Complex.log (1 + w) else ((1 + w) ^ lam - 1) / lam :=
  rfl

@[simp] theorem complexDegInvLog_zero_left (w : ℂ) :
    complexDegInvLog 0 w = Complex.log (1 + w) := by
  simp [complexDegInvLog_def]

/-- Evaluation formula $\log_\lambda(1 + w) = \frac{(1 + w)^\lambda - 1}{\lambda}$ for
$\lambda \neq 0$. -/
theorem complexDegInvLog_of_ne_zero {lam : ℂ} (hlam : lam ≠ 0) (w : ℂ) :
    complexDegInvLog lam w = ((1 + w) ^ lam - 1) / lam := by
  simp [complexDegInvLog_def, hlam]

/-- Compatibility with `realDegInvLog` on the real interval $1 + t > 0$. -/
theorem complexDegInvLog_ofReal (lam : ℝ) {t : ℝ} (ht : 0 < 1 + t) :
    complexDegInvLog (lam : ℂ) (t : ℂ) = (realDegInvLog lam t : ℂ) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [Complex.ofReal_zero, complexDegInvLog_zero_left, realDegInvLog_zero_left]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_log ht.le]
  · have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
    rw [complexDegInvLog_of_ne_zero hlamC, realDegInvLog_of_ne_zero hlam]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_cpow ht.le]
    push_cast
    rfl

/-- Analyticity of `complexDegInvLog lam` on the open unit disk $\lVert w \rVert < 1$. -/
theorem analyticAt_complexDegInvLog (lam : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    AnalyticAt ℂ (complexDegInvLog lam) w := by
  have hw_slit : 1 + w ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one hw
  have ha1 : AnalyticAt ℂ (fun u : ℂ ↦ 1 + u) w := by fun_prop
  by_cases hlam : lam = 0
  · subst hlam
    have hfn : complexDegInvLog 0 = fun u : ℂ ↦ Complex.log (1 + u) :=
      funext complexDegInvLog_zero_left
    rw [hfn]
    exact ha1.clog hw_slit
  · have hfn : complexDegInvLog lam = fun u : ℂ ↦ ((1 + u) ^ lam - 1) / lam :=
      funext (complexDegInvLog_of_ne_zero hlam)
    rw [hfn]
    exact ((ha1.cpow analyticAt_const hw_slit).sub analyticAt_const).div_const

/-- The Taylor series of `complexDegInvLog lam` at $0$ coincides with `degInvLog lam` in
$\mathbb{C}\llbracket X \rrbracket$. -/
theorem taylorSeries_complexDegInvLog_zero (lam : ℂ) :
    TauCeti.taylorSeries (complexDegInvLog lam) 0 = degInvLog lam := by
  by_cases hlam : lam = 0
  · subst hlam
    have hfn : complexDegInvLog 0 = fun w : ℂ ↦ Complex.log (1 + w) := by
      ext w
      exact complexDegInvLog_zero_left w
    rw [hfn, degInvLog_zero]
    ext n
    rw [hasFPowerSeriesAt_clog_one_add.coeff_taylorSeries,
      FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_log]
    cases n with
    | zero => simp
    | succ n => simp [eq_ratCast, pow_add]
  · have hfn : complexDegInvLog lam =
        (fun _ : ℂ ↦ lam⁻¹) * ((fun w : ℂ ↦ (1 + w) ^ lam) + (fun _ : ℂ ↦ (-1 : ℂ))) := by
      ext w
      rw [complexDegInvLog_of_ne_zero hlam]
      dsimp only [Pi.mul_apply, Pi.add_apply]
      ring
    have ha_cpow : AnalyticAt ℂ (fun w : ℂ ↦ (1 + w) ^ lam) 0 :=
      (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := lam)).analyticAt
    rw [hfn, TauCeti.taylorSeries_mul analyticAt_const (ha_cpow.add analyticAt_const),
      TauCeti.taylorSeries_add ha_cpow analyticAt_const,
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_const]
    ext n
    rw [PowerSeries.coeff_C_mul, map_add]
    cases n with
    | zero =>
      simp [(Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := lam)).coeff_taylorSeries,
        _root_.binomialSeries]
    | succ m =>
      rw [PowerSeries.coeff_C,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), add_zero,
        (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := lam)).coeff_taylorSeries,
        coeff_degInvLog_succ, eq_ratCast]
      dsimp only [_root_.binomialSeries]
      rw [FormalMultilinearSeries.coeff_ofScalars]
      have hch : ((m + 1).factorial : ℂ) * Ring.choose lam (m + 1) =
          (descPochhammer ℂ (m + 1)).eval lam := by
        rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
        induction m + 1 with
        | zero => simp
        | succ k ih =>
          rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
            Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
            Polynomial.smeval_natCast]
          simp
      have hdesc : (descPochhammer ℂ (m + 1)).eval lam =
          lam * degenerateDescFactorial (1 : ℂ) (lam - 1) m := by
        rw [← degenerateDescFactorial_one_left, degenerateDescFactorial_def,
          Finset.prod_range_succ']
        simp only [Nat.cast_zero, sub_zero, mul_one, mul_comm _ lam]
        congr 1
        rw [degenerateDescFactorial_def]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        push_cast
        ring
      have hm0 : ((m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch' : Ring.choose lam (m + 1) =
          lam * degenerateDescFactorial (1 : ℂ) (lam - 1) m / ((m + 1).factorial : ℂ) := by
        rw [eq_div_iff hm0, mul_comm, hch, hdesc]
      rw [hch']
      push_cast
      field_simp [hlam, hm0]

/-- Taylor series at $0$ of a complex polynomial $P \in \mathbb{C}[X]$ equals `P.toPowerSeries`. -/
theorem taylorSeries_poly_zero (P : Polynomial ℂ) :
    TauCeti.taylorSeries (fun w : ℂ ↦ P.eval w) 0 = Polynomial.toPowerSeries P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hfn : (fun w : ℂ ↦ (p + q).eval w) = (fun w : ℂ ↦ p.eval w) + (fun w : ℂ ↦ q.eval w) := by
      ext w
      simp
    have hpa : AnalyticAt ℂ (fun w : ℂ ↦ p.eval w) 0 := (Polynomial.differentiable p).analyticAt 0
    have hqa : AnalyticAt ℂ (fun w : ℂ ↦ q.eval w) 0 := (Polynomial.differentiable q).analyticAt 0
    rw [hfn, TauCeti.taylorSeries_add hpa hqa, hp, hq]
    ext n
    simp [Polynomial.coeff_coe]
  | monomial n a =>
    let g : ℂ → ℂ := fun w ↦ w - 0
    have hfn : (fun w : ℂ ↦ (Polynomial.monomial n a).eval w) = (fun _ : ℂ ↦ a) * g ^ n := by
      ext w
      simp [g, Polynomial.eval_monomial]
    have hg : AnalyticAt ℂ g 0 := by fun_prop
    rw [hfn, TauCeti.taylorSeries_mul analyticAt_const (hg.pow n),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow hg n,
      TauCeti.taylorSeries_sub_const]
    ext m
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Polynomial.coeff_coe,
      Polynomial.coeff_monomial]
    by_cases h : m = n
    · subst h; simp
    · simp [h]

/-- Real convergent power series extracted from a complex-differentiable function on the open unit
disk whose Taylor series at $0$ is the image of `S : ℝ⟦X⟧`. -/
theorem hasSum_real_of_complex_taylorSeries (f : ℂ → ℂ) (S : ℝ⟦X⟧)
    (hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1))
    (hts : TauCeti.taylorSeries f 0 = PowerSeries.map (algebraMap ℝ ℂ) S)
    {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n S * t ^ n) (f (t : ℂ)).re := by
  have hz : ‖(t : ℂ)‖ < 1 := by simpa using ht
  have ha : AnalyticAt ℂ f 0 :=
    hf_diff.analyticAt (Metric.isOpen_ball.mem_nhds (by simp))
  have hsum := Complex.hasSum_taylorSeries_on_ball hf_diff (mem_ball_zero_iff.mpr hz)
  have hre := Complex.hasSum_re hsum
  refine hre.congr_fun fun n ↦ ?_
  have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
    rw [ha.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      div_eq_inv_mul]
  have hterm : (n.factorial : ℂ)⁻¹ • ((t : ℂ) - 0) ^ n • iteratedDeriv n f 0 =
      ((PowerSeries.coeff n S * t ^ n : ℝ) : ℂ) := by
    rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, hts, PowerSeries.coeff_map,
      Complex.coe_algebraMap]
    push_cast
    ring
  rw [hterm, Complex.ofReal_re]

end ComplexTaylorBridge

/-! ### Real generating series for eq. (3), eq. (4)--(8) -/

section RealSection1Series

/-- Convergent real Taylor expansion of $\log_\lambda(1 + t)$ (eq. (3)) for all
$\lambda \in \mathbb{R}$ and $|t| < 1$, including $\lambda = 0$. -/
theorem hasSum_realDegInvLog (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (degInvLog lam) * t ^ n) (realDegInvLog lam t) := by
  have hf_diff : DifferentiableOn ℂ (complexDegInvLog (lam : ℂ)) (Metric.ball (0 : ℂ) 1) :=
    fun w hw ↦
      have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      (analyticAt_complexDegInvLog (lam : ℂ) hw').differentiableAt.differentiableWithinAt
  have hts : TauCeti.taylorSeries (complexDegInvLog (lam : ℂ)) 0 =
      PowerSeries.map (algebraMap ℝ ℂ) (degInvLog lam) := by
    rw [taylorSeries_complexDegInvLog_zero, map_degInvLog]
    rfl
  have hpos : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have hre := hasSum_real_of_complex_taylorSeries (complexDegInvLog (lam : ℂ)) (degInvLog lam)
    hf_diff hts ht
  rwa [complexDegInvLog_ofReal lam hpos, Complex.ofReal_re] at hre

/-- Convergent real exponential generating series (eq. (7))
$\sum_{n=0}^{\infty} S_{1, \lambda}^{\mathrm{inv}}(n, k) \frac{t^n}{n!} =
\frac{(\log_\lambda(1 + t))^k}{k!}$ for all $\lambda \in \mathbb{R}$, $k \in \mathbb{N}$, and
$|t| < 1$. -/
theorem hasSum_degenerateStirlingFirstInv_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateStirlingFirstInv lam n k * (t ^ n / (n.factorial : ℝ)))
      (realDegInvLog lam t ^ k / (k.factorial : ℝ)) := by
  let f : ℂ → ℂ := fun w ↦ (complexDegInvLog (lam : ℂ) w) ^ k
  let S : ℝ⟦X⟧ := (degInvLog lam) ^ k
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := fun w hw ↦
    ((analyticAt_complexDegInvLog (lam : ℂ)
      (by simpa [Metric.mem_ball, dist_zero_right] using hw)).pow
      k).differentiableAt.differentiableWithinAt
  have ha0 : AnalyticAt ℂ (complexDegInvLog (lam : ℂ)) 0 :=
    analyticAt_complexDegInvLog (lam : ℂ) (by simp)
  have hts : TauCeti.taylorSeries f 0 = PowerSeries.map (algebraMap ℝ ℂ) S := by
    change TauCeti.taylorSeries ((complexDegInvLog (lam : ℂ)) ^ k) 0 =
      PowerSeries.map (algebraMap ℝ ℂ) ((degInvLog lam) ^ k)
    rw [TauCeti.taylorSeries_pow ha0 k, taylorSeries_complexDegInvLog_zero, map_pow, map_degInvLog]
    rfl
  have hre := (hasSum_real_of_complex_taylorSeries f S hf_diff hts ht).div_const (k.factorial : ℝ)
  have hpos : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have hlim : (f (t : ℂ)).re / (k.factorial : ℝ) = realDegInvLog lam t ^ k / (k.factorial : ℝ) := by
    dsimp only [f]
    rw [complexDegInvLog_ofReal lam hpos, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hlim] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [show S = (degInvLog lam) ^ k from rfl, degInvLog_pow_eq_factorial_smul,
    PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul, eq_ratCast]
  push_cast
  field_simp [hk0]

/-- Convergent real exponential generating series (eq. (8))
$\sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{t^n}{n!} = \frac{(e_\lambda(t) - 1)^k}{k!}$
for all $\lambda, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_degenerateStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hdegpow : ∀ j : ℕ, (Real.degenerateExp lam 1 t) ^ j = Real.degenerateExp lam (j : ℝ) t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hbin : (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp lam (j : ℝ) t := by
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hdegpow]; ring
  have hsum : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ))))
      ((Real.degenerateExp lam 1 t - 1) ^ k) := by
    rw [hbin]
    exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp ht).mul_left _
  have hterm : (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ ↦ (k.factorial : ℝ) *
        (degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ))) := by
    funext n
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← factorial_mul_degenerateStirlingSecond_eq_sum lam n k, mul_assoc]
  rw [hterm] at hsum
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

/-- Counterexample to the literal statement of eq. (4) (`main.tex:89`), where the factor
$t^n / n!$ is omitted on the right-hand side: for $k = 1$ and $t = 1 / 2$, the literal series
$\sum_{n=1}^{\infty} s(n, 1)$ is not summable and does not sum to $\log(1 + 1 / 2)$. -/
theorem erratum_eq4_literal_counterexample :
    ¬ Summable (fun n : ℕ ↦ if 1 ≤ n then (Nat.signedStirlingFirst n 1 : ℝ) else 0) ∧
      ¬ HasSum (fun n : ℕ ↦ if 1 ≤ n then (Nat.signedStirlingFirst n 1 : ℝ) else 0)
        (Real.log (1 + 1 / 2) ^ 1 / ((1 : ℕ).factorial : ℝ)) := by
  have hge : ∀ n : ℕ, 1 ≤ n → 1 ≤ |(Nat.signedStirlingFirst n 1 : ℝ)| := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : 1 ≤ m + 1 := Nat.succ_pos m
      have ih' := ih hm
      rw [Nat.add_right_comm, Nat.signedStirlingFirst_succ_succ,
        Nat.signedStirlingFirst_succ_zero, zero_sub, Int.cast_neg, abs_neg, Int.cast_mul,
        abs_mul, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), Nat.zero_add]
      have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm
      nlinarith
  have hnsum : ¬ Summable (fun n : ℕ ↦ if 1 ≤ n then (Nat.signedStirlingFirst n 1 : ℝ) else 0) := by
    intro hs
    have htend := hs.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend 1 zero_lt_one
    have hlt := hN (N + 1) (Nat.le_succ N)
    simp only [Real.dist_eq, sub_zero, Nat.le_add_left, ↓reduceIte] at hlt
    exact absurd (hge (N + 1) (Nat.succ_pos N)) (not_le.mpr hlt)
  exact ⟨hnsum, fun hsum ↦ hnsum hsum.summable⟩

end RealSection1Series

/-! ### Formal and real EGFs for $S_2^{(r)}(n, k)$ (eq. 10) and `main.tex:125` erratum -/

section ClassicalAssocSecond

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} S_2^{(r)}(n, k) \frac{X^n}{n!} \in R\llbracket X \rrbracket$. -/
@[expose] noncomputable def stirlingSecondAssocPow (r k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R ((Nat.stirlingSecondAssoc r n k : ℚ) / (n.factorial : ℚ))

/-- Definitional unfolding of `stirlingSecondAssocPow`. -/
theorem stirlingSecondAssocPow_def (r k : ℕ) :
    stirlingSecondAssocPow (R := R) r k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R ((Nat.stirlingSecondAssoc r n k : ℚ) / (n.factorial : ℚ)) :=
  rfl

@[simp] theorem coeff_stirlingSecondAssocPow (r k n : ℕ) :
    PowerSeries.coeff n (stirlingSecondAssocPow (R := R) r k) =
      algebraMap ℚ R ((Nat.stirlingSecondAssoc r n k : ℚ) / (n.factorial : ℚ)) := by
  simp [stirlingSecondAssocPow_def]

@[simp] theorem constantCoeff_stirlingSecondAssocPow (r k : ℕ) :
    PowerSeries.constantCoeff (stirlingSecondAssocPow (R := R) r k) =
      if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_stirlingSecondAssocPow]
  cases k with
  | zero => simp
  | succ k => simp

@[simp] theorem map_stirlingSecondAssocPow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (r k : ℕ) :
    PowerSeries.map f (stirlingSecondAssocPow (R := R) r k) =
      stirlingSecondAssocPow (R := S) r k := by
  ext n
  simp [RingHom.map_rat_algebraMap]

private lemma eq_zero_of_deriv_eq_mul_of_constantCoeff_zero {g : R⟦X⟧} (c : R)
    (hd : d⁄dX g = PowerSeries.C c * g) (hc : PowerSeries.constantCoeff g = 0) : g = 0 := by
  have : HasUniqueDiv R := .of_module_rat R
  ext n
  induction n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    apply nsmul_right_injective (Nat.succ_ne_zero n)
    dsimp only
    rw [map_zero, nsmul_zero, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, Nat.cast_succ,
      mul_comm, ← PowerSeries.coeff_derivative]
    have hstep := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_C_mul, ih, map_zero, mul_zero] at hstep
    exact hstep

/-- Formal exponential generating series (eq. (10)) for classical $r$-associated Stirling numbers
of the second kind ($r \ge 1$):
$\left(e^X - \sum_{l=0}^{r-1} \frac{X^l}{l!}\right)^k =
k!\, \sum_{n=0}^{\infty} S_2^{(r)}(n, k) \frac{X^n}{n!}$. -/
theorem exp_sub_trunc_pow_eq_factorial_smul {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    (PowerSeries.exp R -
        ∑ l ∈ Finset.range r, algebraMap ℚ R (1 / (l.factorial : ℚ)) • (PowerSeries.X : R⟦X⟧) ^ l) ^
        k =
      (k.factorial : R) • stirlingSecondAssocPow (R := R) r k := by
  let E : R⟦X⟧ :=
    PowerSeries.exp R -
      ∑ l ∈ Finset.range r, algebraMap ℚ R (1 / (l.factorial : ℚ)) • (PowerSeries.X : R⟦X⟧) ^ l
  have hE_coeff : ∀ n : ℕ, PowerSeries.coeff n E =
      if n < r then 0 else algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
    intro n
    dsimp only [E]
    rw [map_sub, PowerSeries.coeff_exp, map_sum]
    have hsum : ∑ l ∈ Finset.range r,
        PowerSeries.coeff n
          (algebraMap ℚ R (1 / (l.factorial : ℚ)) • (PowerSeries.X : R⟦X⟧) ^ l) =
        if n < r then algebraMap ℚ R (1 / (n.factorial : ℚ)) else 0 := by
      simp_rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
        mul_zero]
      rw [Finset.sum_ite_eq]
      simp only [Finset.mem_range]
    rw [hsum]
    split_ifs <;> simp [one_div]
  have hE_const : PowerSeries.constantCoeff E = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hE_coeff 0]
    simp [show 0 < r from hr]
  have hE_deriv : d⁄dX E =
      E + algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) • (PowerSeries.X : R⟦X⟧) ^ (r - 1) := by
    ext n
    rw [PowerSeries.coeff_derivative, hE_coeff (n + 1), map_add, hE_coeff n,
      PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
    have hinv : algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * ((n : R) + 1) =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) := by
      have hn1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
      rw [hn1, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn10 : ((n : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hn0, hn10]
    rcases lt_trichotomy n (r - 1) with hlt | heq | hgt
    · have h1 : n + 1 < r := by omega
      have h2 : n < r := by omega
      simp [h1, h2, hlt.ne]
    · have h1 : ¬ n + 1 < r := by omega
      have h2 : n < r := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd heq h), zero_add, mul_one, hinv, heq]
    · have h1 : ¬ n + 1 < r := by omega
      have h2 : ¬ n < r := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'), mul_zero, add_zero, hinv]
  have hF_ode : ∀ j : ℕ, d⁄dX (stirlingSecondAssocPow (R := R) r (j + 1)) =
      ((j + 1 : ℕ) : R) • stirlingSecondAssocPow (R := R) r (j + 1) +
        algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) •
          ((PowerSeries.X : R⟦X⟧) ^ (r - 1) * stirlingSecondAssocPow (R := R) r j) := by
    intro j
    ext n
    rw [PowerSeries.coeff_derivative, coeff_stirlingSecondAssocPow, map_add,
      PowerSeries.coeff_smul, coeff_stirlingSecondAssocPow, PowerSeries.coeff_smul, smul_eq_mul,
      smul_eq_mul, PowerSeries.coeff_X_pow_mul']
    have hinv : algebraMap ℚ R ((Nat.stirlingSecondAssoc r (n + 1) (j + 1) : ℚ) /
          ((n + 1).factorial : ℚ)) * ((n : R) + 1) =
        algebraMap ℚ R ((Nat.stirlingSecondAssoc r (n + 1) (j + 1) : ℚ) / (n.factorial : ℚ)) := by
      have hn1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
      rw [hn1, ← map_mul]
      congr 1
      rw [Nat.factorial_succ]
      push_cast
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn10 : ((n : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hn0, hn10]
    rw [hinv]
    have hj1 : ((j + 1 : ℕ) : R) = algebraMap ℚ R ((j + 1 : ℕ) : ℚ) := by simp
    by_cases hnr : r - 1 ≤ n
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hnr h), coeff_stirlingSecondAssocPow, hj1,
        ← map_mul, ← map_mul, ← map_add]
      congr 1
      have hrec := Nat.stirlingSecondAssoc_add_of_succ hr (n + 1 - r) j
      have hrn : n + 1 - r + r = n + 1 := by omega
      have hsub1 : n + 1 - 1 = n := by omega
      have hsub : n + 1 - r = n - (r - 1) := by omega
      rw [hrn, hsub1, hsub] at hrec
      rw [hrec]
      push_cast
      have hchoose := Nat.choose_mul_factorial_mul_factorial hnr
      have hfac_n : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hfac_r : ((r - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfac_sub : ((n - (r - 1)).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hchQ : (n.choose (r - 1) : ℚ) =
          (n.factorial : ℚ) / (((r - 1).factorial : ℚ) * ((n - (r - 1)).factorial : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero hfac_r hfac_sub), ← mul_assoc]
        exact_mod_cast hchoose
      rw [hchQ]
      field_simp [hfac_n, hfac_r, hfac_sub]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnr), mul_zero, add_zero, hj1, ← map_mul]
      have hlt1 : n + 1 < (j + 1) * r := by
        have hnr' : n + 1 < r := by omega
        exact lt_of_lt_of_le hnr' (Nat.le_mul_of_pos_left r (Nat.succ_pos j))
      have hlt0 : n < (j + 1) * r := lt_trans (Nat.lt_succ_self n) hlt1
      rw [Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hr hlt1,
        Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hr hlt0]
      simp
  induction k with
  | zero =>
    ext n
    cases n with
    | zero => simp
    | succ n => simp
  | succ k ih =>
    set f : R⟦X⟧ := E ^ (k + 1)
    set g : R⟦X⟧ := ((k + 1).factorial : R) • stirlingSecondAssocPow (R := R) r (k + 1)
    have hf_ode : d⁄dX f =
        ((k + 1 : ℕ) : R) • f +
          algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) •
            ((PowerSeries.X : R⟦X⟧) ^ (r - 1) *
              ((k + 1).factorial : R) • stirlingSecondAssocPow (R := R) r k) := by
      dsimp only [f]
      rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, hE_deriv, mul_add]
      have h1 : ((k + 1 : ℕ) : R⟦X⟧) * E ^ k * E = ((k + 1 : ℕ) : R) • E ^ (k + 1) := by
        rw [PowerSeries.smul_eq_C_mul, map_natCast, pow_succ]
        ring
      have h2 : ((k + 1 : ℕ) : R⟦X⟧) * E ^ k *
            (algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) • (PowerSeries.X : R⟦X⟧) ^ (r - 1)) =
          algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) •
            ((PowerSeries.X : R⟦X⟧) ^ (r - 1) *
              ((k + 1).factorial : R) • stirlingSecondAssocPow (R := R) r k) := by
        rw [ih]
        simp only [PowerSeries.smul_eq_C_mul, Nat.factorial_succ, Nat.cast_mul, map_mul,
          map_natCast]
        ring
      rw [h1, h2]
    have hg_ode : d⁄dX g =
        ((k + 1 : ℕ) : R) • g +
          algebraMap ℚ R (1 / ((r - 1).factorial : ℚ)) •
            ((PowerSeries.X : R⟦X⟧) ^ (r - 1) *
              ((k + 1).factorial : R) • stirlingSecondAssocPow (R := R) r k) := by
      dsimp only [g]
      rw [Derivation.map_smul, hF_ode]
      simp only [PowerSeries.smul_eq_C_mul, map_natCast]
      ring
    have hdiff_ode : d⁄dX (f - g) = PowerSeries.C ((k + 1 : ℕ) : R) * (f - g) := by
      rw [map_sub, hf_ode, hg_ode]
      simp only [PowerSeries.smul_eq_C_mul, map_natCast]
      ring
    have hdiff_const : PowerSeries.constantCoeff (f - g) = 0 := by
      simp [f, g, hE_const]
    exact sub_eq_zero.mp
      (eq_zero_of_deriv_eq_mul_of_constantCoeff_zero _ hdiff_ode hdiff_const)

/-- Convergent real exponential generating series (eq. (10))
$\sum_{n=0}^{\infty} S_2^{(r)}(n, k) \frac{t^n}{n!} =
\frac{1}{k!} \left(e^t - \sum_{l=0}^{r-1} \frac{t^l}{l!}\right)^k$ for $r \ge 1$ and every
$t \in \mathbb{R}$. -/
theorem hasSum_stirlingSecondAssoc_div_factorial {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (Nat.stirlingSecondAssoc r n k : ℝ) * t ^ n / (n.factorial : ℝ))
      ((Real.exp t - ∑ l ∈ Finset.range r, t ^ l / (l.factorial : ℝ)) ^ k / (k.factorial : ℝ)) := by
  let P : Polynomial ℂ :=
    ∑ l ∈ Finset.range r, Polynomial.C ((l.factorial : ℂ)⁻¹) * Polynomial.X ^ l
  let g : ℂ → ℂ := fun w ↦ (Complex.exp w - P.eval w) ^ k
  have hg_diff : Differentiable ℂ g := by
    have hp : Differentiable ℂ (fun w : ℂ ↦ P.eval w) := Polynomial.differentiable P
    exact (Complex.differentiable_exp.sub hp).pow k
  have hexp_ts : TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
    ext n
    have hexp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
      rw [Complex.exp_eq_exp_ℂ]
      exact NormedSpace.exp_hasFPowerSeriesAt_zero
    rw [hexp.coeff_taylorSeries, PowerSeries.coeff_exp, eq_ratCast]
    change (NormedSpace.expSeries ℂ ℂ n) (fun _ ↦ 1) = _
    rw [NormedSpace.expSeries_apply_eq]
    simp
  have hp_diff : Differentiable ℂ (fun w : ℂ ↦ P.eval w) := Polynomial.differentiable P
  have hp_analytic : AnalyticAt ℂ (fun w : ℂ ↦ P.eval w) 0 := hp_diff.analyticAt 0
  have hsub_ts : TauCeti.taylorSeries (fun w : ℂ ↦ Complex.exp w - P.eval w) 0 =
      PowerSeries.exp ℂ -
        ∑ l ∈ Finset.range r,
          algebraMap ℚ ℂ (1 / (l.factorial : ℚ)) • (PowerSeries.X : ℂ⟦X⟧) ^ l := by
    have hfn :
        (fun w : ℂ ↦ Complex.exp w - P.eval w) = Complex.exp + (-fun w : ℂ ↦ P.eval w) := by
      ext w
      simp [sub_eq_add_neg]
    have hp_ts : TauCeti.taylorSeries (fun w : ℂ ↦ P.eval w) 0 =
        ∑ l ∈ Finset.range r,
          algebraMap ℚ ℂ (1 / (l.factorial : ℚ)) • (PowerSeries.X : ℂ⟦X⟧) ^ l := by
      rw [taylorSeries_poly_zero]
      ext m
      rw [Polynomial.coeff_coe, map_sum, ← Polynomial.lcoeff_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Polynomial.lcoeff_apply, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, eq_ratCast]
      push_cast
      simp
    have hneg_ts : TauCeti.taylorSeries (-fun w : ℂ ↦ P.eval w) 0 =
        -TauCeti.taylorSeries (fun w : ℂ ↦ P.eval w) 0 := by
      have hneg_eq :
          (-fun w : ℂ ↦ P.eval w) = (fun _ : ℂ ↦ (-1 : ℂ)) * (fun w : ℂ ↦ P.eval w) := by
        ext w
        simp
      rw [hneg_eq, TauCeti.taylorSeries_mul analyticAt_const hp_analytic,
        TauCeti.taylorSeries_const]
      simp
    rw [hfn, TauCeti.taylorSeries_add analyticAt_cexp hp_analytic.neg, hexp_ts, hneg_ts, hp_ts,
      sub_eq_add_neg]
  have hts :
      TauCeti.taylorSeries g 0 = (k.factorial : ℂ) • stirlingSecondAssocPow (R := ℂ) r k := by
    change TauCeti.taylorSeries ((Complex.exp - fun w : ℂ ↦ P.eval w) ^ k) 0 = _
    rw [TauCeti.taylorSeries_pow (analyticAt_cexp.sub hp_analytic) k]
    have hsub' : TauCeti.taylorSeries (Complex.exp - fun w : ℂ ↦ P.eval w) 0 =
        PowerSeries.exp ℂ -
          ∑ l ∈ Finset.range r,
            algebraMap ℚ ℂ (1 / (l.factorial : ℚ)) • (PowerSeries.X : ℂ⟦X⟧) ^ l := hsub_ts
    rw [hsub', exp_sub_trunc_pow_eq_factorial_smul hr k]
  have ha0 : AnalyticAt ℂ g 0 := hg_diff.analyticAt 0
  have hsumC : HasSum (fun n : ℕ ↦ (Nat.stirlingSecondAssoc r n k : ℂ) * (t : ℂ) ^ n /
        (n.factorial : ℂ)) (g (t : ℂ) / (k.factorial : ℂ)) := by
    have hsum0 := Complex.hasSum_taylorSeries_of_entire hg_diff 0 (t : ℂ)
    have hsum' : HasSum (fun n : ℕ ↦ (k.factorial : ℂ) *
          ((Nat.stirlingSecondAssoc r n k : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ)))
        (g (t : ℂ)) := by
      refine hsum0.congr_fun fun n ↦ ?_
      have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n g 0 =
          PowerSeries.coeff n (TauCeti.taylorSeries g 0) := by
        rw [ha0.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
          div_eq_inv_mul]
      rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, hts, PowerSeries.coeff_smul,
        coeff_stirlingSecondAssocPow, smul_eq_mul, eq_ratCast]
      push_cast
      ring
    have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simpa [mul_div_cancel_left₀ _ hk0] using hsum'.div_const (k.factorial : ℂ)
  have hre := Complex.hasSum_re hsumC
  refine (hre.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hterm : (Nat.stirlingSecondAssoc r n k : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        (((Nat.stirlingSecondAssoc r n k : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hterm, Complex.ofReal_re]
  · have hp_re : P.eval (t : ℂ) =
        ((∑ l ∈ Finset.range r, t ^ l / (l.factorial : ℝ) : ℝ) : ℂ) := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, div_eq_inv_mul, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_pow]
    have hlim : g (t : ℂ) / (k.factorial : ℂ) =
        (((Real.exp t - ∑ l ∈ Finset.range r, t ^ l / (l.factorial : ℝ)) ^ k /
          (k.factorial : ℝ) : ℝ) : ℂ) := by
      dsimp only [g]
      rw [hp_re, ← Complex.ofReal_exp]
      push_cast
      rfl
    rw [hlim, Complex.ofReal_re]

/-- Convergent real exponential generating series (eq. (10)) indexed from $n = r k$:
$\sum_{n=r k}^{\infty} S_2^{(r)}(n, k) \frac{t^n}{n!} =
\frac{1}{k!} \left(e^t - \sum_{l=0}^{r-1} \frac{t^l}{l!}\right)^k$ for $r \ge 1$ and every
$t \in \mathbb{R}$. -/
theorem hasSum_stirlingSecondAssoc_div_factorial_from_mul {r : ℕ} (hr : 1 ≤ r) (k : ℕ) (t : ℝ) :
    HasSum
      (fun n : ℕ ↦
        if r * k ≤ n then (Nat.stirlingSecondAssoc r n k : ℝ) * t ^ n / (n.factorial : ℝ) else 0)
      ((Real.exp t - ∑ l ∈ Finset.range r, t ^ l / (l.factorial : ℝ)) ^ k /
        (k.factorial : ℝ)) := by
  refine (hasSum_stirlingSecondAssoc_div_factorial hr k t).congr_fun fun n ↦ ?_
  by_cases hn : r * k ≤ n
  · simp [hn]
  · have hlt : n < k * r := by
      rw [Nat.mul_comm]
      exact Nat.lt_of_not_ge hn
    simp [hn, Nat.stirlingSecondAssoc_eq_zero_of_lt_mul hr hlt]

/-- Counterexample to the initial conditions stated at `main.tex:125`:
literal text claims $S_2^{(r)}(n, k) = 0$ if $k = 0$ and $S_2^{(r)}(n, k) = 1$ if $n = r k$,
whereas $S_2^{(r)}(0, 0) = 1$ and $S_2^{(2)}(4, 2) = 3 \neq 1$. -/
theorem erratum_stirlingSecondAssoc_init_counterexample (r : ℕ) :
    Nat.stirlingSecondAssoc r 0 0 = 1 ∧
      Nat.stirlingSecondAssoc 2 (2 * 2) 2 = 3 ∧
      Nat.stirlingSecondAssoc 2 (2 * 2) 2 ≠ 1 := by
  have h00 : Nat.stirlingSecondAssoc r 0 0 = 1 := Nat.stirlingSecondAssoc_zero_zero r
  have h42 : Nat.stirlingSecondAssoc 2 (2 * 2) 2 = 3 := by
    rw [Nat.stirlingSecondAssoc_mul_eq_factorial_div (by decide)]
    decide
  exact ⟨h00, h42, by omega⟩

end ClassicalAssocSecond

end Papers.arxiv_2206_10194

end
