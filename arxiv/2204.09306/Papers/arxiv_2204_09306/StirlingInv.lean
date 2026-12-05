module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.Defs
public import PaperLib.Analysis.SpecialFunctions.SectorialStirling

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex Bessel Prefactor and Inverse-Gamma Sectorial Stirling Expansion

Complex-analytic extension of the phase function $\Phi(\mu, x)$, the Bessel large-order
prefactor, and the truncated inverse-Gamma Stirling expansion $\sum_{k=0}^6 \gamma_k / (i\mu)^k$
on the closed sector $\{\mu \in \mathbb{C} : \mathrm{Re}\,\mu > 0,\ |\mathrm{Im}\,\mu| \le
\frac{1}{2}\mathrm{Re}\,\mu\}$.

Building on the sectorial Stirling asymptotics in
`PaperLib.Analysis.SpecialFunctions.SectorialStirling` (`M = 4`, order $O(\|\mu\|^{-8})$ for
`TauCeti.logGamma`) and Taylor truncation of `Complex.exp` at order `n = 7`, this module proves
both the absolute and relative $O(\|\mu\|^{-7})$ sectorial bounds for
$(x / 2)^{i\mu} / \Gamma(1 + i\mu)$.

## Main declarations

* `Papers.arxiv_2204_09306.phaseFnComplex`, `Papers.arxiv_2204_09306.phaseFnComplex_def`,
  `Papers.arxiv_2204_09306.phaseFnComplex_ofReal`: complex phase function $\Phi(\mu, x)$ and
  positive-real compatibility with `Papers.arxiv_2204_09306.phaseFn`.
* `Papers.arxiv_2204_09306.stirlingInvSum`, `Papers.arxiv_2204_09306.stirlingInvSum_def`,
  `Papers.arxiv_2204_09306.stirlingInvSum_six`: truncated inverse-Gamma Stirling series
  $\sum_{k=0}^N \gamma_k / s^k$ and explicit degree-$6$ expansion.
* `Papers.arxiv_2204_09306.besselPrefactor`, `Papers.arxiv_2204_09306.besselPrefactor_def`,
  `Papers.arxiv_2204_09306.besselPrefactor_ofReal`,
  `Papers.arxiv_2204_09306.differentiableOn_besselPrefactor`,
  `Papers.arxiv_2204_09306.besselPrefactor_ne_zero`: holomorphic Bessel prefactor on
  $\{\mu : \mathrm{Re}\,\mu > 0\}$, real-axis agreement with
  $e^{\pi\nu/2}/\sqrt{2\pi\nu}\, e^{-i\Phi(\nu, x)}$, and global nonvanishing.
* `Papers.arxiv_2204_09306.abs_arg_I_mul_le`, `Papers.arxiv_2204_09306.log_I_mul`,
  `Papers.arxiv_2204_09306.cpow_div_exp_stirlingApprox_zero_div`: sectorial argument bound
  $|\arg(i\mu)| \le 2\pi/3 \le \pi - \pi/4$, logarithm shift on $\mathrm{Re}\,\mu > 0$, and exact
  leading-order algebraic prefactor identity.
* `Papers.arxiv_2204_09306.exists_norm_cpow_div_Gamma_sub_besselPrefactor_mul_le`,
  `Papers.arxiv_2204_09306.exists_norm_cpow_div_Gamma_div_besselPrefactor_sub_le`: uniform
  absolute and relative inverse-Gamma sectorial asymptotic expansions to order $O(\|\mu\|^{-7})$.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Section 2: inverse-Gamma Stirling expansion of
    $1/\Gamma(1 + i\nu)$, phase function $\Phi$, and prefactor $e^{\pi\nu/2}/\sqrt{2\pi\nu}\,
    e^{-i\Phi}$, extended here uniformly in the right-half-plane sector
    $|\mathrm{Im}\,\mu| \le \frac{1}{2}\mathrm{Re}\,\mu$.
  - Section 3: same inverse-Gamma factor for $J_{i\nu}(x)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Complex phase, inverse-Gamma Stirling sum, and Bessel prefactor -/

/-- Complex analytic extension `μ * log (phaseParam x * μ) + π / 4` of the phase function
`phaseFn`. -/
def phaseFnComplex (μ : ℂ) (x : ℝ) : ℂ :=
  μ * Complex.log ((phaseParam x : ℂ) * μ) + (Real.pi / 4 : ℝ)

/-- Definitional unfolding of `phaseFnComplex`. -/
theorem phaseFnComplex_def (μ : ℂ) (x : ℝ) :
    phaseFnComplex μ x = μ * Complex.log ((phaseParam x : ℂ) * μ) + (Real.pi / 4 : ℝ) := by
  rfl

/-- Compatibility of `phaseFnComplex` with `phaseFn` for `0 < ν` and `0 < x`. -/
theorem phaseFnComplex_ofReal {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    phaseFnComplex (ν : ℂ) x = (phaseFn ν x : ℂ) := by
  have hprod : 0 < phaseParam x * ν := mul_pos (phaseParam_pos hx) hν
  rw [phaseFnComplex_def, phaseFn_def]
  have hmul : (phaseParam x : ℂ) * (ν : ℂ) = ((phaseParam x * ν : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hmul, ← Complex.ofReal_log hprod.le]
  push_cast
  rfl

/-- Truncated inverse-Gamma Stirling asymptotic sum `∑ k ∈ range (N + 1), γ_k / s^k`. -/
def stirlingInvSum (N : ℕ) (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), (stirlingInvCoeff k : ℂ) / s ^ k

/-- Definitional unfolding of `stirlingInvSum`. -/
theorem stirlingInvSum_def (N : ℕ) (s : ℂ) :
    stirlingInvSum N s = ∑ k ∈ Finset.range (N + 1), (stirlingInvCoeff k : ℂ) / s ^ k := by
  rfl

/-- Explicit expansion of `stirlingInvSum 6 s`. -/
theorem stirlingInvSum_six (s : ℂ) :
    stirlingInvSum 6 s =
      1 + (-1 / 12 : ℂ) / s + (1 / 288 : ℂ) / s ^ 2 + (139 / 51840 : ℂ) / s ^ 3 +
        (-571 / 2488320 : ℂ) / s ^ 4 + (-163879 / 209018880 : ℂ) / s ^ 5 +
        (5246819 / 75246796800 : ℂ) / s ^ 6 := by
  rw [stirlingInvSum_def]
  iterate 6 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_one, stirlingInvCoeff_zero, stirlingInvCoeff_one, stirlingInvCoeff_two,
    stirlingInvCoeff_three, stirlingInvCoeff_four, stirlingInvCoeff_five, stirlingInvCoeff_six]
  push_cast
  ring

/-- Complex analytic Bessel prefactor
`exp (π * μ / 2) / exp (log (2 * π * μ) / 2) * exp (-I * phaseFnComplex μ x)`. -/
def besselPrefactor (μ : ℂ) (x : ℝ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * μ / 2) /
      Complex.exp (Complex.log (2 * (Real.pi : ℂ) * μ) / 2) *
    Complex.exp (-Complex.I * phaseFnComplex μ x)

/-- Definitional unfolding of `besselPrefactor`. -/
theorem besselPrefactor_def (μ : ℂ) (x : ℝ) :
    besselPrefactor μ x =
      Complex.exp ((Real.pi : ℂ) * μ / 2) /
          Complex.exp (Complex.log (2 * (Real.pi : ℂ) * μ) / 2) *
        Complex.exp (-Complex.I * phaseFnComplex μ x) := by
  rfl

/-- Compatibility of `besselPrefactor` with the positive-real Bessel prefactor for `0 < ν` and
`0 < x`. -/
theorem besselPrefactor_ofReal {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    besselPrefactor (ν : ℂ) x =
      ((Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) := by
  have hy : 0 < 2 * Real.pi * ν := mul_pos (mul_pos two_pos Real.pi_pos) hν
  have hsqrt : Real.exp (Real.log (2 * Real.pi * ν) / 2) = Real.sqrt (2 * Real.pi * ν) := by
    rw [← Real.sqrt_sq (Real.exp_pos _).le, sq, ← Real.exp_add, add_halves, Real.exp_log hy]
  have hnum : Complex.exp ((Real.pi : ℂ) * (ν : ℂ) / 2) = (Real.exp (Real.pi * ν / 2) : ℂ) := by
    have harg : (Real.pi : ℂ) * (ν : ℂ) / 2 = ((Real.pi * ν / 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [harg, Complex.ofReal_exp]
  have hden : Complex.exp (Complex.log (2 * (Real.pi : ℂ) * (ν : ℂ)) / 2) =
      (Real.sqrt (2 * Real.pi * ν) : ℂ) := by
    have hprod : 2 * (Real.pi : ℂ) * (ν : ℂ) = ((2 * Real.pi * ν : ℝ) : ℂ) := by
      push_cast
      ring
    have hlog : Complex.log ((2 * Real.pi * ν : ℝ) : ℂ) / 2 =
        ((Real.log (2 * Real.pi * ν) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log hy.le]
      push_cast
      rfl
    rw [hprod, hlog, ← Complex.ofReal_exp, hsqrt]
  rw [besselPrefactor_def, phaseFnComplex_ofReal hν hx, hnum, hden, Complex.ofReal_div]

/-- Global nonvanishing of `besselPrefactor μ x`. -/
theorem besselPrefactor_ne_zero {μ : ℂ} {x : ℝ} : besselPrefactor μ x ≠ 0 := by
  rw [besselPrefactor_def]
  exact mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
    (Complex.exp_ne_zero _)

/-- Holomorphy of `μ ↦ besselPrefactor μ x` on `{μ : ℂ | 0 < μ.re}` for `0 < x`. -/
theorem differentiableOn_besselPrefactor {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (fun μ ↦ besselPrefactor μ x) {μ : ℂ | 0 < μ.re} := by
  let S : Set ℂ := {μ : ℂ | 0 < μ.re}
  have hnum : DifferentiableOn ℂ (fun μ : ℂ ↦ Complex.exp ((Real.pi : ℂ) * μ / 2)) S :=
    ((differentiable_id.const_mul (Real.pi : ℂ)).div_const 2).cexp.differentiableOn
  have hden_slit : ∀ μ ∈ S, 2 * (Real.pi : ℂ) * μ ∈ Complex.slitPlane := by
    intro μ hμ
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : (2 * (Real.pi : ℂ) * μ).re = 2 * Real.pi * μ.re := by
      simp [mul_assoc]
    rw [hre]
    exact mul_pos (mul_pos two_pos Real.pi_pos) hμ
  have hden_log : DifferentiableOn ℂ (fun μ : ℂ ↦ Complex.log (2 * (Real.pi : ℂ) * μ)) S :=
    (differentiable_id.const_mul (2 * (Real.pi : ℂ))).differentiableOn.clog hden_slit
  have hden : DifferentiableOn ℂ
      (fun μ : ℂ ↦ Complex.exp (Complex.log (2 * (Real.pi : ℂ) * μ) / 2)) S :=
    (hden_log.div_const 2).cexp
  have hphase_slit : ∀ μ ∈ S, (phaseParam x : ℂ) * μ ∈ Complex.slitPlane := by
    intro μ hμ
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : ((phaseParam x : ℂ) * μ).re = phaseParam x * μ.re := by simp
    rw [hre]
    exact mul_pos (phaseParam_pos hx) hμ
  have hphase : DifferentiableOn ℂ (fun μ : ℂ ↦ phaseFnComplex μ x) S := by
    have hlog : DifferentiableOn ℂ (fun μ : ℂ ↦ Complex.log ((phaseParam x : ℂ) * μ)) S :=
      (differentiable_id.const_mul (phaseParam x : ℂ)).differentiableOn.clog hphase_slit
    refine ((differentiableOn_id.mul hlog).add_const ((Real.pi / 4 : ℝ) : ℂ)).congr fun μ _ ↦ ?_
    dsimp only [Pi.mul_apply, id_eq]
    rw [phaseFnComplex_def]
  have hexp_phase : DifferentiableOn ℂ
      (fun μ : ℂ ↦ Complex.exp (-Complex.I * phaseFnComplex μ x)) S :=
    (hphase.const_mul (-Complex.I)).cexp
  refine ((hnum.div hden fun μ _ ↦ Complex.exp_ne_zero _).mul hexp_phase).congr fun μ _ ↦ ?_
  dsimp only [Pi.mul_apply, Pi.div_apply]
  rw [besselPrefactor_def]

/-! ### Sectorial argument bound, logarithm shift, and algebraic prefactor identity -/

/-- On the sector `{μ : ℂ | 0 < μ.re ∧ |μ.im| ≤ μ.re / 2}`, the rotated variable `s = I * μ`
satisfies `|s.arg| ≤ 2 * π / 3`. -/
theorem abs_arg_I_mul_le {μ : ℂ} (hre : 0 < μ.re) (him : |μ.im| ≤ μ.re / 2) :
    |(Complex.I * μ).arg| ≤ 2 * Real.pi / 3 := by
  set s : ℂ := Complex.I * μ
  have hs_im : 0 < s.im := by simpa [s] using hre
  have hs_re : s.re = -μ.im := by simp [s]
  have hsn_eq : ‖s‖ = ‖μ‖ := by simp [s]
  have hnorm_pos : 0 < ‖s‖ := by
    rw [hsn_eq]
    exact lt_of_lt_of_le hre (Complex.re_le_norm μ)
  have harg_nonneg : 0 ≤ s.arg := Complex.arg_nonneg_iff.mpr hs_im.le
  have harg_eq : s.arg = Real.arccos (s.re / ‖s‖) := Complex.arg_of_im_pos hs_im
  have hs_re_ge : -(‖s‖ / 2) ≤ s.re := by
    have him_le : μ.im ≤ μ.re / 2 := (abs_le.mp him).2
    have hre_norm : μ.re ≤ ‖s‖ := by
      rw [hsn_eq]
      exact Complex.re_le_norm μ
    linarith
  have hdiv_ge : -(1 / 2 : ℝ) ≤ s.re / ‖s‖ := by
    rw [le_div_iff₀ hnorm_pos]
    linarith
  have hcos_eq : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have harccos_eq : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 :=
    Real.arccos_eq_of_eq_cos (by positivity) (by linarith [Real.pi_pos]) hcos_eq.symm
  rw [abs_of_nonneg harg_nonneg, harg_eq, ← harccos_eq]
  exact Real.arccos_le_arccos hdiv_ge

/-- Principal logarithm identity `log (I * μ) = log μ + (π / 2) * I` on the right half-plane
`0 < μ.re`. -/
theorem log_I_mul {μ : ℂ} (hre : 0 < μ.re) :
    Complex.log (Complex.I * μ) = Complex.log μ + (Real.pi / 2 : ℝ) * Complex.I := by
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have harg : |μ.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have hmem : Complex.I.arg + μ.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Complex.arg_I]
    obtain ⟨h1, h2⟩ := abs_lt.mp harg
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [Complex.log_mul Complex.I_ne_zero hμ0 hmem, Complex.log_I, add_comm]
  push_cast
  ring

/-- Exact algebraic prefactor identity relating
`(x / 2)^{I μ} / (I μ * exp (stirlingApprox 0 (I μ)))` to `besselPrefactor μ x` for `0 < x` and
`0 < μ.re`. -/
theorem cpow_div_exp_stirlingApprox_zero_div {x : ℝ} (hx : 0 < x) {μ : ℂ} (hre : 0 < μ.re) :
    ((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.exp (Complex.stirlingApprox 0 (Complex.I * μ)) /
        (Complex.I * μ) =
      besselPrefactor μ x := by
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hre
    exact lt_irrefl 0 hre
  have hs0 : Complex.I * μ ≠ 0 := mul_ne_zero Complex.I_ne_zero hμ0
  have hx2_pos : 0 < x / 2 := half_pos hx
  have hx2_ne : (x : ℂ) / 2 ≠ 0 := by
    rw [show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_ne_zero]
    exact hx2_pos.ne'
  have hcpow : ((x : ℂ) / 2) ^ (Complex.I * μ) =
      Complex.exp ((Real.log (x / 2) : ℂ) * (Complex.I * μ)) := by
    rw [Complex.cpow_def_of_ne_zero hx2_ne,
      show (x : ℂ) / 2 = ((x / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hx2_pos.le]
  have hs_exp : Complex.I * μ = Complex.exp (Complex.log (Complex.I * μ)) :=
    (Complex.exp_log hs0).symm
  have hlog_pi : Complex.log (2 * (Real.pi : ℂ) * μ) =
      (Real.log (2 * Real.pi) : ℂ) + Complex.log μ := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    rw [show 2 * (Real.pi : ℂ) * μ = ((2 * Real.pi : ℝ) : ℂ) * μ by push_cast; ring]
    exact Complex.log_ofReal_mul h2pi_pos hμ0
  have hlog_phase : Complex.log ((phaseParam x : ℂ) * μ) =
      (-1 - Real.log (x / 2) : ℝ) + Complex.log μ := by
    rw [Complex.log_ofReal_mul (phaseParam_pos hx) hμ0]
    have hparam_log : Real.log (phaseParam x) = -1 - Real.log (x / 2) := by
      rw [phaseParam_def]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hdiv : 2 / (Real.exp 1 * x) = (Real.exp 1 * (x / 2))⁻¹ := by
        field_simp [hx.ne', he]
      rw [hdiv, Real.log_inv, Real.log_mul he hx2_pos.ne', Real.log_exp]
      ring
    rw [hparam_log]
  rw [hcpow]
  conv_lhs => arg 2; rw [hs_exp]
  rw [div_div, ← Complex.exp_add, ← Complex.exp_sub, besselPrefactor_def]
  conv_rhs => rw [← Complex.exp_sub, ← Complex.exp_add]
  rw [Complex.stirlingApprox_zero, log_I_mul hre, hlog_pi, phaseFnComplex_def, hlog_phase]
  congr 1
  push_cast
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    (Real.log (x / 2) : ℂ) * (Complex.I * μ) -
        (((Complex.I * μ - 1 / 2) * (Complex.log μ + (Real.pi : ℂ) / 2 * Complex.I) -
            Complex.I * μ + (Real.log (2 * Real.pi) : ℂ) / 2) +
          (Complex.log μ + (Real.pi : ℂ) / 2 * Complex.I))
        = (Real.log (x / 2) : ℂ) * Complex.I * μ -
            (Complex.I * μ * Complex.log μ + (Complex.I * Complex.I) * ((Real.pi : ℂ) / 2 * μ) +
              Complex.log μ / 2 + (Real.pi : ℂ) / 4 * Complex.I - Complex.I * μ +
              (Real.log (2 * Real.pi) : ℂ) / 2) := by
          ring
    _ = (Real.log (x / 2) : ℂ) * Complex.I * μ -
          (Complex.I * μ * Complex.log μ - (Real.pi : ℂ) / 2 * μ + Complex.log μ / 2 +
            (Real.pi : ℂ) / 4 * Complex.I - Complex.I * μ + (Real.log (2 * Real.pi) : ℂ) / 2) := by
          rw [hI2]
          ring
    _ = (Real.pi : ℂ) * μ / 2 - ((Real.log (2 * Real.pi) : ℂ) + Complex.log μ) / 2 +
          -Complex.I *
            (μ * ((-1 - (Real.log (x / 2) : ℂ)) + Complex.log μ) + (Real.pi : ℂ) / 4) := by
          ring

/-! ### Bernoulli evaluations and truncated exponential remainder -/

private lemma bernoulli_three : _root_.bernoulli 3 = 0 :=
  _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)

private lemma bernoulli_four : _root_.bernoulli 4 = -1 / 30 := by
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide), _root_.bernoulli'_four]

private lemma bernoulli_five : _root_.bernoulli 5 = 0 :=
  _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)

private lemma bernoulli_six : _root_.bernoulli 6 = 1 / 42 := by
  have hsum := _root_.sum_bernoulli 7
  have hif : (if (7 : ℕ) = 1 then (1 : ℚ) else 0) = 0 := by decide
  rw [hif] at hsum
  iterate 6 rw [Finset.sum_range_succ] at hsum
  rw [Finset.sum_range_one] at hsum
  have hc0 : (Nat.choose 7 0 : ℚ) = 1 := by norm_num
  have hc1 : (Nat.choose 7 1 : ℚ) = 7 := by norm_num
  have hc2 : (Nat.choose 7 2 : ℚ) = 21 := by decide
  have hc3 : (Nat.choose 7 3 : ℚ) = 35 := by decide
  have hc4 : (Nat.choose 7 4 : ℚ) = 35 := by decide
  have hc5 : (Nat.choose 7 5 : ℚ) = 21 := by decide
  have hc6 : (Nat.choose 7 6 : ℚ) = 7 := by norm_num
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, _root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two, bernoulli_three, bernoulli_four, bernoulli_five] at hsum
  linarith

private lemma bernoulli_seven : _root_.bernoulli 7 = 0 :=
  _root_.bernoulli_eq_zero_of_odd (by decide) (by decide)

private lemma bernoulli_eight : _root_.bernoulli 8 = -1 / 30 := by
  have hsum := _root_.sum_bernoulli 9
  have hif : (if (9 : ℕ) = 1 then (1 : ℚ) else 0) = 0 := by decide
  rw [hif] at hsum
  iterate 8 rw [Finset.sum_range_succ] at hsum
  rw [Finset.sum_range_one] at hsum
  have hc0 : (Nat.choose 9 0 : ℚ) = 1 := by norm_num
  have hc1 : (Nat.choose 9 1 : ℚ) = 9 := by norm_num
  have hc2 : (Nat.choose 9 2 : ℚ) = 36 := by decide
  have hc3 : (Nat.choose 9 3 : ℚ) = 84 := by decide
  have hc4 : (Nat.choose 9 4 : ℚ) = 126 := by decide
  have hc5 : (Nat.choose 9 5 : ℚ) = 126 := by decide
  have hc6 : (Nat.choose 9 6 : ℚ) = 84 := by decide
  have hc7 : (Nat.choose 9 7 : ℚ) = 36 := by decide
  have hc8 : (Nat.choose 9 8 : ℚ) = 9 := by norm_num
  rw [hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, _root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two, bernoulli_three, bernoulli_four, bernoulli_five, bernoulli_six,
    bernoulli_seven] at hsum
  linarith

private def stirlingPolyNeg (w : ℂ) : ℂ :=
  (-1 / 12 : ℂ) * w + (1 / 360 : ℂ) * w ^ 3 + (-1 / 1260 : ℂ) * w ^ 5 + (1 / 1680 : ℂ) * w ^ 7

private lemma neg_stirlingApprox_seven_sub_zero (s : ℂ) :
    -(Complex.stirlingApprox 7 s - Complex.stirlingApprox 0 s) = stirlingPolyNeg s⁻¹ := by
  have h7 := Complex.stirlingApprox_two_mul_sub_one_eq_sum_range 4 s
  rw [show 2 * 4 - 1 = 7 by rfl, ← Complex.stirlingApprox_zero s] at h7
  rw [h7, add_sub_cancel_left]
  iterate 3 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  rw [show 2 * (0 + 1) = 2 by rfl, show 2 * (1 + 1) = 4 by rfl,
    show 2 * (2 + 1) = 6 by rfl, show 2 * (3 + 1) = 8 by rfl]
  rw [_root_.bernoulli_two, bernoulli_four, bernoulli_six, bernoulli_eight]
  simp only [Rat.cast_div, Rat.cast_inv, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat,
    Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  rw [stirlingPolyNeg]
  ring

private lemma norm_pow_le_norm_of_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖w‖ ^ k ≤ ‖w‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add, pow_one]
  exact mul_le_of_le_one_left (norm_nonneg w) (pow_le_one₀ (norm_nonneg w) hw)

private lemma norm_pow_le_one {x : ℂ} (hx : ‖x‖ ≤ 1) (k : ℕ) : ‖x ^ k‖ ≤ 1 := by
  rw [Complex.norm_pow]
  exact pow_le_one₀ (norm_nonneg x) hx

private lemma norm_mul_le_of_le_one {a b : ℂ} {M : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ 1) :
    ‖a * b‖ ≤ M := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg a) hb).trans ha

private lemma norm_mul_le_one {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
  norm_mul_le_of_le_one ha hb

private lemma norm_add_le_of_le {a b : ℂ} {M N : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ N) :
    ‖a + b‖ ≤ M + N :=
  (norm_add_le a b).trans (add_le_add ha hb)

private lemma norm_mul_ofNat_le (n : ℕ) [n.AtLeastTwo] {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖(no_index (OfNat.ofNat n) : ℂ) * x‖ ≤ (no_index (OfNat.ofNat n) : ℝ) := by
  have hn : (0 : ℝ) ≤ (OfNat.ofNat n : ℝ) := by
    rw [← Complex.norm_ofNat (n := n)]
    exact norm_nonneg _
  rw [norm_mul, Complex.norm_ofNat]
  exact mul_le_of_le_one_right hn hx

private lemma norm_neg_one_div_12 : ‖(-1 / 12 : ℂ)‖ ≤ 1 / 4 := by
  rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; norm_num

private lemma norm_one_div_360 : ‖(1 / 360 : ℂ)‖ ≤ 1 / 4 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num

private lemma norm_neg_one_div_1260 : ‖(-1 / 1260 : ℂ)‖ ≤ 1 / 4 := by
  rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; norm_num

private lemma norm_one_div_1680 : ‖(1 / 1680 : ℂ)‖ ≤ 1 / 4 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num

private lemma norm_stirlingPolyNeg_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖stirlingPolyNeg w‖ ≤ (7 / 80 : ℝ) * ‖w‖ := by
  have hw3 : ‖w‖ ^ 3 ≤ ‖w‖ := norm_pow_le_norm_of_le_one hw (by norm_num)
  have hw5 : ‖w‖ ^ 5 ≤ ‖w‖ := norm_pow_le_norm_of_le_one hw (by norm_num)
  have hw7 : ‖w‖ ^ 7 ≤ ‖w‖ := norm_pow_le_norm_of_le_one hw (by norm_num)
  have h1 : ‖(-1 / 12 : ℂ) * w‖ = (1 / 12 : ℝ) * ‖w‖ := by
    rw [norm_mul, norm_div, norm_neg, norm_one, Complex.norm_ofNat]
  have h3 : ‖(1 / 360 : ℂ) * w ^ 3‖ ≤ (1 / 360 : ℝ) * ‖w‖ := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_pow]
    exact mul_le_mul_of_nonneg_left hw3 (by norm_num)
  have h5 : ‖(-1 / 1260 : ℂ) * w ^ 5‖ ≤ (1 / 1260 : ℝ) * ‖w‖ := by
    rw [norm_mul, norm_div, norm_neg, norm_one, Complex.norm_ofNat, Complex.norm_pow]
    exact mul_le_mul_of_nonneg_left hw5 (by norm_num)
  have h7 : ‖(1 / 1680 : ℂ) * w ^ 7‖ ≤ (1 / 1680 : ℝ) * ‖w‖ := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat, Complex.norm_pow]
    exact mul_le_mul_of_nonneg_left hw7 (by norm_num)
  rw [stirlingPolyNeg]
  calc
    ‖(-1 / 12 : ℂ) * w + (1 / 360 : ℂ) * w ^ 3 + (-1 / 1260 : ℂ) * w ^ 5 +
          (1 / 1680 : ℂ) * w ^ 7‖
        ≤ ‖(-1 / 12 : ℂ) * w + (1 / 360 : ℂ) * w ^ 3 + (-1 / 1260 : ℂ) * w ^ 5‖ +
            ‖(1 / 1680 : ℂ) * w ^ 7‖ := norm_add_le _ _
    _ ≤ ‖(-1 / 12 : ℂ) * w + (1 / 360 : ℂ) * w ^ 3‖ + ‖(-1 / 1260 : ℂ) * w ^ 5‖ +
          ‖(1 / 1680 : ℂ) * w ^ 7‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖(-1 / 12 : ℂ) * w‖ + ‖(1 / 360 : ℂ) * w ^ 3‖ + ‖(-1 / 1260 : ℂ) * w ^ 5‖ +
          ‖(1 / 1680 : ℂ) * w ^ 7‖ := by gcongr; exact norm_add_le _ _
    _ ≤ (1 / 12 : ℝ) * ‖w‖ + (1 / 360 : ℝ) * ‖w‖ + (1 / 1260 : ℝ) * ‖w‖ +
          (1 / 1680 : ℝ) * ‖w‖ := by linarith
    _ = (7 / 80 : ℝ) * ‖w‖ := by ring

private lemma exists_stirlingPolyNeg_pow_two {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ t : ℂ, ‖t‖ ≤ 5 ∧
      stirlingPolyNeg w ^ 2 =
        (1 / 144 : ℂ) * w ^ 2 + (-1 / 2160 : ℂ) * w ^ 4 + (127 / 907200 : ℂ) * w ^ 6 +
          w ^ 7 * t := by
  let a5 : ℂ := (-1 / 12 : ℂ) * w + (1 / 360 : ℂ) * w ^ 3 + (-1 / 1260 : ℂ) * w ^ 5
  let t : ℂ := (-1 / 226800 : ℂ) * w + (1 / 1587600 : ℂ) * w ^ 3 +
    2 * a5 * (1 / 1680 : ℂ) + (1 / 1680 : ℂ) ^ 2 * w ^ 7
  refine ⟨t, ?_, ?_⟩
  · have ha5 : ‖a5‖ ≤ 1 := by
      have h1 : ‖(-1 / 12 : ℂ) * w‖ ≤ 1 / 4 :=
        (norm_mul_le_of_le_one norm_neg_one_div_12 hw)
      have h2 : ‖(1 / 360 : ℂ) * w ^ 3‖ ≤ 1 / 4 :=
        norm_mul_le_of_le_one norm_one_div_360 (norm_pow_le_one hw 3)
      have h3 : ‖(-1 / 1260 : ℂ) * w ^ 5‖ ≤ 1 / 4 :=
        norm_mul_le_of_le_one norm_neg_one_div_1260 (norm_pow_le_one hw 5)
      exact (norm_add_le_of_le (norm_add_le_of_le h1 h2) h3).trans (by norm_num)
    have hc1 : ‖(-1 / 226800 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; norm_num
    have hc2 : ‖(1 / 1587600 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
    have hc4 : ‖(1 / 1680 : ℂ)‖ ≤ 1 := norm_one_div_1680.trans (by norm_num)
    have ht1 : ‖(-1 / 226800 : ℂ) * w‖ ≤ 1 := norm_mul_le_one hc1 hw
    have ht2 : ‖(1 / 1587600 : ℂ) * w ^ 3‖ ≤ 1 :=
      norm_mul_le_one hc2 (norm_pow_le_one hw 3)
    have ht3 : ‖2 * a5 * (1 / 1680 : ℂ)‖ ≤ 2 :=
      norm_mul_le_of_le_one (norm_mul_ofNat_le 2 ha5) hc4
    have ht4 : ‖(1 / 1680 : ℂ) ^ 2 * w ^ 7‖ ≤ 1 :=
      norm_mul_le_one (norm_pow_le_one hc4 2) (norm_pow_le_one hw 7)
    exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ht1 ht2) ht3) ht4).trans
      (by norm_num)
  · have hsplit : stirlingPolyNeg w = a5 + (1 / 1680 : ℂ) * w ^ 7 := by
      rw [stirlingPolyNeg]
    have ha5_sq : a5 ^ 2 = (1 / 144 : ℂ) * w ^ 2 + (-1 / 2160 : ℂ) * w ^ 4 +
        (127 / 907200 : ℂ) * w ^ 6 +
        w ^ 7 * ((-1 / 226800 : ℂ) * w + (1 / 1587600 : ℂ) * w ^ 3) := by
      dsimp only [a5]
      ring
    rw [hsplit]
    dsimp only [t]
    linear_combination ha5_sq

private lemma exists_stirlingPolyNeg_pow_three {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ t : ℂ, ‖t‖ ≤ 9 ∧
      stirlingPolyNeg w ^ 3 =
        (-1 / 1728 : ℂ) * w ^ 3 + (1 / 17280 : ℂ) * w ^ 5 + w ^ 7 * t := by
  let q3 : ℂ := (-1 / 12 : ℂ) + (1 / 360 : ℂ) * w ^ 2
  let a3 : ℂ := w * q3
  let u : ℂ := (-1 / 1260 : ℂ) + (1 / 1680 : ℂ) * w ^ 2
  let t : ℂ := (-1 / 518400 : ℂ) + (1 / 46656000 : ℂ) * w ^ 2 +
    3 * q3 ^ 2 * u + 3 * a3 * w ^ 3 * u ^ 2 + w ^ 8 * u ^ 3
  refine ⟨t, ?_, ?_⟩
  · have hq3 : ‖q3‖ ≤ 1 :=
      (norm_add_le_of_le norm_neg_one_div_12
        (norm_mul_le_of_le_one norm_one_div_360 (norm_pow_le_one hw 2))).trans (by norm_num)
    have ha3 : ‖a3‖ ≤ 1 := norm_mul_le_one hw hq3
    have hu : ‖u‖ ≤ 1 :=
      (norm_add_le_of_le norm_neg_one_div_1260
        (norm_mul_le_of_le_one norm_one_div_1680 (norm_pow_le_one hw 2))).trans (by norm_num)
    have ht1 : ‖(-1 / 518400 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_neg, norm_one, Complex.norm_ofNat]; norm_num
    have hc2 : ‖(1 / 46656000 : ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num
    have ht2 : ‖(1 / 46656000 : ℂ) * w ^ 2‖ ≤ 1 :=
      norm_mul_le_one hc2 (norm_pow_le_one hw 2)
    have ht3 : ‖3 * q3 ^ 2 * u‖ ≤ 3 :=
      norm_mul_le_of_le_one (norm_mul_ofNat_le 3 (norm_pow_le_one hq3 2)) hu
    have ht4 : ‖3 * a3 * w ^ 3 * u ^ 2‖ ≤ 3 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 3 ha3)
        (norm_pow_le_one hw 3)) (norm_pow_le_one hu 2)
    have ht5 : ‖w ^ 8 * u ^ 3‖ ≤ 1 :=
      norm_mul_le_one (norm_pow_le_one hw 8) (norm_pow_le_one hu 3)
    exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le ht1 ht2) ht3) ht4) ht5).trans (by norm_num)
  · have hsplit : stirlingPolyNeg w = a3 + w ^ 5 * u := by
      rw [stirlingPolyNeg]
      dsimp only [a3, q3, u]
      ring
    have ha3_cu : a3 ^ 3 = (-1 / 1728 : ℂ) * w ^ 3 + (1 / 17280 : ℂ) * w ^ 5 +
        w ^ 7 * ((-1 / 518400 : ℂ) + (1 / 46656000 : ℂ) * w ^ 2) := by
      dsimp only [a3, q3]
      ring
    rw [hsplit]
    dsimp only [t]
    calc
      (a3 + w ^ 5 * u) ^ 3
          = a3 ^ 3 + 3 * (w * q3) ^ 2 * (w ^ 5 * u) + 3 * a3 * (w ^ 5 * u) ^ 2 +
              (w ^ 5 * u) ^ 3 := by ring
      _ = (-1 / 1728 : ℂ) * w ^ 3 + (1 / 17280 : ℂ) * w ^ 5 +
            w ^ 7 * ((-1 / 518400 : ℂ) + (1 / 46656000 : ℂ) * w ^ 2 + 3 * q3 ^ 2 * u +
              3 * a3 * w ^ 3 * u ^ 2 + w ^ 8 * u ^ 3) := by
            linear_combination ha3_cu

private lemma exists_stirlingPolyNeg_pow_four {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ t : ℂ, ‖t‖ ≤ 26 ∧
      stirlingPolyNeg w ^ 4 =
        (1 / 20736 : ℂ) * w ^ 4 + (-1 / 155520 : ℂ) * w ^ 6 + w ^ 7 * t := by
  let q3 : ℂ := (-1 / 12 : ℂ) + (1 / 360 : ℂ) * w ^ 2
  let a3 : ℂ := w * q3
  let u : ℂ := (-1 / 1260 : ℂ) + (1 / 1680 : ℂ) * w ^ 2
  let p : ℂ := 6 * (-1 / 12 : ℂ) ^ 2 * (1 / 360 : ℂ) ^ 2 +
    4 * (-1 / 12 : ℂ) * (1 / 360 : ℂ) ^ 3 * w ^ 2 + (1 / 360 : ℂ) ^ 4 * w ^ 4
  let t : ℂ := w * p + 4 * w * q3 ^ 3 * u + 6 * q3 ^ 2 * w ^ 5 * u ^ 2 +
    4 * a3 * w ^ 8 * u ^ 3 + w ^ 13 * u ^ 4
  refine ⟨t, ?_, ?_⟩
  · have hc12 : ‖(-1 / 12 : ℂ)‖ ≤ 1 := norm_neg_one_div_12.trans (by norm_num)
    have hc360 : ‖(1 / 360 : ℂ)‖ ≤ 1 := norm_one_div_360.trans (by norm_num)
    have hq3 : ‖q3‖ ≤ 1 :=
      (norm_add_le_of_le norm_neg_one_div_12
        (norm_mul_le_of_le_one norm_one_div_360 (norm_pow_le_one hw 2))).trans (by norm_num)
    have ha3 : ‖a3‖ ≤ 1 := norm_mul_le_one hw hq3
    have hu : ‖u‖ ≤ 1 :=
      (norm_add_le_of_le norm_neg_one_div_1260
        (norm_mul_le_of_le_one norm_one_div_1680 (norm_pow_le_one hw 2))).trans (by norm_num)
    have hp : ‖p‖ ≤ 11 := by
      have hp1 : ‖6 * (-1 / 12 : ℂ) ^ 2 * (1 / 360 : ℂ) ^ 2‖ ≤ 6 :=
        norm_mul_le_of_le_one (norm_mul_ofNat_le 6 (norm_pow_le_one hc12 2))
          (norm_pow_le_one hc360 2)
      have hp2 : ‖4 * (-1 / 12 : ℂ) * (1 / 360 : ℂ) ^ 3 * w ^ 2‖ ≤ 4 :=
        norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 4 hc12)
          (norm_pow_le_one hc360 3)) (norm_pow_le_one hw 2)
      have hp3 : ‖(1 / 360 : ℂ) ^ 4 * w ^ 4‖ ≤ 1 :=
        norm_mul_le_one (norm_pow_le_one hc360 4) (norm_pow_le_one hw 4)
      exact (norm_add_le_of_le (norm_add_le_of_le hp1 hp2) hp3).trans (by norm_num)
    have ht1 : ‖w * p‖ ≤ 11 := by
      rw [mul_comm]
      exact norm_mul_le_of_le_one hp hw
    have ht2 : ‖4 * w * q3 ^ 3 * u‖ ≤ 4 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 4 hw)
        (norm_pow_le_one hq3 3)) hu
    have ht3 : ‖6 * q3 ^ 2 * w ^ 5 * u ^ 2‖ ≤ 6 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 6
        (norm_pow_le_one hq3 2)) (norm_pow_le_one hw 5)) (norm_pow_le_one hu 2)
    have ht4 : ‖4 * a3 * w ^ 8 * u ^ 3‖ ≤ 4 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 4 ha3)
        (norm_pow_le_one hw 8)) (norm_pow_le_one hu 3)
    have ht5 : ‖w ^ 13 * u ^ 4‖ ≤ 1 :=
      norm_mul_le_one (norm_pow_le_one hw 13) (norm_pow_le_one hu 4)
    exact (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le ht1 ht2) ht3) ht4) ht5).trans (by norm_num)
  · have hsplit : stirlingPolyNeg w = a3 + w ^ 5 * u := by
      rw [stirlingPolyNeg]
      dsimp only [a3, q3, u]
      ring
    have ha3_four : a3 ^ 4 = (1 / 20736 : ℂ) * w ^ 4 + (-1 / 155520 : ℂ) * w ^ 6 +
        w ^ 7 * (w * p) := by
      dsimp only [a3, q3, p]
      ring
    rw [hsplit]
    dsimp only [t]
    calc
      (a3 + w ^ 5 * u) ^ 4
          = a3 ^ 4 + 4 * (w * q3) ^ 3 * (w ^ 5 * u) + 6 * (w * q3) ^ 2 * (w ^ 5 * u) ^ 2 +
              4 * a3 * (w ^ 5 * u) ^ 3 + (w ^ 5 * u) ^ 4 := by ring
      _ = (1 / 20736 : ℂ) * w ^ 4 + (-1 / 155520 : ℂ) * w ^ 6 +
            w ^ 7 * (w * p + 4 * w * q3 ^ 3 * u + 6 * q3 ^ 2 * w ^ 5 * u ^ 2 +
              4 * a3 * w ^ 8 * u ^ 3 + w ^ 13 * u ^ 4) := by
            linear_combination ha3_four

private lemma norm_v_le_one {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(1 / 360 : ℂ) + (-1 / 1260 : ℂ) * w ^ 2 + (1 / 1680 : ℂ) * w ^ 4‖ ≤ 1 := by
  have h1 : ‖(1 / 360 : ℂ)‖ ≤ 1 / 4 := norm_one_div_360
  have h2 : ‖(-1 / 1260 : ℂ) * w ^ 2‖ ≤ 1 / 4 :=
    norm_mul_le_of_le_one norm_neg_one_div_1260 (norm_pow_le_one hw 2)
  have h3 : ‖(1 / 1680 : ℂ) * w ^ 4‖ ≤ 1 / 4 :=
    norm_mul_le_of_le_one norm_one_div_1680 (norm_pow_le_one hw 4)
  exact (norm_add_le_of_le (norm_add_le_of_le h1 h2) h3).trans (by norm_num)

private lemma exists_stirlingPolyNeg_pow_five {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ t : ℂ, ‖t‖ ≤ 31 ∧
      stirlingPolyNeg w ^ 5 = (-1 / 248832 : ℂ) * w ^ 5 + w ^ 7 * t := by
  let v : ℂ := (1 / 360 : ℂ) + (-1 / 1260 : ℂ) * w ^ 2 + (1 / 1680 : ℂ) * w ^ 4
  let s5 : ℂ := 5 * (-1 / 12 : ℂ) ^ 4 + 10 * (-1 / 12 : ℂ) ^ 3 * w ^ 2 * v +
    10 * (-1 / 12 : ℂ) ^ 2 * w ^ 4 * v ^ 2 + 5 * (-1 / 12 : ℂ) * w ^ 6 * v ^ 3 + w ^ 8 * v ^ 4
  refine ⟨v * s5, ?_, ?_⟩
  · have hc12 : ‖(-1 / 12 : ℂ)‖ ≤ 1 := norm_neg_one_div_12.trans (by norm_num)
    have hv : ‖v‖ ≤ 1 := norm_v_le_one hw
    have ha : ‖5 * (-1 / 12 : ℂ) ^ 4‖ ≤ 5 :=
      norm_mul_ofNat_le 5 (norm_pow_le_one hc12 4)
    have hb : ‖10 * (-1 / 12 : ℂ) ^ 3 * w ^ 2 * v‖ ≤ 10 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 10
        (norm_pow_le_one hc12 3)) (norm_pow_le_one hw 2)) hv
    have hc : ‖10 * (-1 / 12 : ℂ) ^ 2 * w ^ 4 * v ^ 2‖ ≤ 10 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 10
        (norm_pow_le_one hc12 2)) (norm_pow_le_one hw 4)) (norm_pow_le_one hv 2)
    have hd : ‖5 * (-1 / 12 : ℂ) * w ^ 6 * v ^ 3‖ ≤ 5 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 5 hc12)
        (norm_pow_le_one hw 6)) (norm_pow_le_one hv 3)
    have he : ‖w ^ 8 * v ^ 4‖ ≤ 1 :=
      norm_mul_le_one (norm_pow_le_one hw 8) (norm_pow_le_one hv 4)
    have hs5 : ‖s5‖ ≤ 31 :=
      (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
        (norm_add_le_of_le ha hb) hc) hd) he).trans (by norm_num)
    rw [mul_comm]
    exact norm_mul_le_of_le_one hs5 hv
  · have hsplit : stirlingPolyNeg w = (-1 / 12 : ℂ) * w + w ^ 3 * v := by
      rw [stirlingPolyNeg]
      dsimp only [v]
      ring
    rw [hsplit]
    dsimp only [s5]
    ring

private lemma exists_stirlingPolyNeg_pow_six {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ∃ t : ℂ, ‖t‖ ≤ 63 ∧
      stirlingPolyNeg w ^ 6 = (1 / 2985984 : ℂ) * w ^ 6 + w ^ 7 * t := by
  let v : ℂ := (1 / 360 : ℂ) + (-1 / 1260 : ℂ) * w ^ 2 + (1 / 1680 : ℂ) * w ^ 4
  let s6 : ℂ := 6 * (-1 / 12 : ℂ) ^ 5 + 15 * (-1 / 12 : ℂ) ^ 4 * w ^ 2 * v +
    20 * (-1 / 12 : ℂ) ^ 3 * w ^ 4 * v ^ 2 + 15 * (-1 / 12 : ℂ) ^ 2 * w ^ 6 * v ^ 3 +
    6 * (-1 / 12 : ℂ) * w ^ 8 * v ^ 4 + w ^ 10 * v ^ 5
  refine ⟨w * v * s6, ?_, ?_⟩
  · have hc12 : ‖(-1 / 12 : ℂ)‖ ≤ 1 := norm_neg_one_div_12.trans (by norm_num)
    have hv : ‖v‖ ≤ 1 := norm_v_le_one hw
    have ha : ‖6 * (-1 / 12 : ℂ) ^ 5‖ ≤ 6 :=
      norm_mul_ofNat_le 6 (norm_pow_le_one hc12 5)
    have hb : ‖15 * (-1 / 12 : ℂ) ^ 4 * w ^ 2 * v‖ ≤ 15 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 15
        (norm_pow_le_one hc12 4)) (norm_pow_le_one hw 2)) hv
    have hc : ‖20 * (-1 / 12 : ℂ) ^ 3 * w ^ 4 * v ^ 2‖ ≤ 20 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 20
        (norm_pow_le_one hc12 3)) (norm_pow_le_one hw 4)) (norm_pow_le_one hv 2)
    have hd : ‖15 * (-1 / 12 : ℂ) ^ 2 * w ^ 6 * v ^ 3‖ ≤ 15 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 15
        (norm_pow_le_one hc12 2)) (norm_pow_le_one hw 6)) (norm_pow_le_one hv 3)
    have he : ‖6 * (-1 / 12 : ℂ) * w ^ 8 * v ^ 4‖ ≤ 6 :=
      norm_mul_le_of_le_one (norm_mul_le_of_le_one (norm_mul_ofNat_le 6 hc12)
        (norm_pow_le_one hw 8)) (norm_pow_le_one hv 4)
    have hf : ‖w ^ 10 * v ^ 5‖ ≤ 1 :=
      norm_mul_le_one (norm_pow_le_one hw 10) (norm_pow_le_one hv 5)
    have hs6 : ‖s6‖ ≤ 63 :=
      (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
        (norm_add_le_of_le ha hb) hc) hd) he) hf).trans (by norm_num)
    rw [mul_comm (w * v) s6]
    exact norm_mul_le_of_le_one hs6 (norm_mul_le_one hw hv)
  · have hsplit : stirlingPolyNeg w = (-1 / 12 : ℂ) * w + w ^ 3 * v := by
      rw [stirlingPolyNeg]
      dsimp only [v]
      ring
    rw [hsplit]
    dsimp only [s6]
    ring

private lemma exists_tail_sum_stirlingPolyNeg :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 ≤ ‖s‖ →
      ‖(∑ m ∈ Finset.range 7, stirlingPolyNeg s⁻¹ ^ m / (m.factorial : ℂ)) -
          stirlingInvSum 6 s‖ ≤
        C / ‖s‖ ^ 7 := by
  refine ⟨7, by norm_num, fun s hs ↦ ?_⟩
  set w : ℂ := s⁻¹
  have hw : ‖w‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hs
  let t1 : ℂ := 1 / 1680
  have ht1 : ‖t1‖ ≤ 1 := norm_one_div_1680.trans (by norm_num)
  have hA1 : stirlingPolyNeg w =
      (-1 / 12 : ℂ) * w + (1 / 360 : ℂ) * w ^ 3 + (-1 / 1260 : ℂ) * w ^ 5 + w ^ 7 * t1 := by
    rw [stirlingPolyNeg]
    dsimp only [t1]
    ring
  obtain ⟨t2, ht2, hA2⟩ := exists_stirlingPolyNeg_pow_two hw
  obtain ⟨t3, ht3, hA3⟩ := exists_stirlingPolyNeg_pow_three hw
  obtain ⟨t4, ht4, hA4⟩ := exists_stirlingPolyNeg_pow_four hw
  obtain ⟨t5, ht5, hA5⟩ := exists_stirlingPolyNeg_pow_five hw
  obtain ⟨t6, ht6, hA6⟩ := exists_stirlingPolyNeg_pow_six hw
  have hsum_eq :
      (∑ m ∈ Finset.range 7, stirlingPolyNeg w ^ m / (m.factorial : ℂ)) - stirlingInvSum 6 s =
        w ^ 7 * (t1 + t2 / 2 + t3 / 6 + t4 / 24 + t5 / 120 + t6 / 720) := by
    iterate 6 rw [Finset.sum_range_succ]
    rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, stirlingInvSum_six]
    have hfac1 : ((Nat.factorial 1 : ℕ) : ℂ) = 1 := by norm_num
    have hfac2 : ((Nat.factorial 2 : ℕ) : ℂ) = 2 := by norm_num
    have hfac3 : ((Nat.factorial 3 : ℕ) : ℂ) = 6 := by norm_num
    have hfac4 : ((Nat.factorial 4 : ℕ) : ℂ) = 24 := by norm_num
    have hfac5 : ((Nat.factorial 5 : ℕ) : ℂ) = 120 := by norm_num
    have hfac6 : ((Nat.factorial 6 : ℕ) : ℂ) = 720 := by norm_num
    rw [hfac1, hfac2, hfac3, hfac4, hfac5, hfac6, hA6, hA5, hA4, hA3, hA2, hA1]
    have hdiv : ∀ (c : ℂ) (k : ℕ), c / s ^ k = c * w ^ k := fun c k ↦ by
      rw [div_eq_mul_inv, ← inv_pow]
    have hdiv1 : ∀ c : ℂ, c / s = c * w := fun c ↦ div_eq_mul_inv c s
    simp only [hdiv, hdiv1]
    ring
  have hd2 : ‖t2 / 2‖ ≤ 5 / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ht2 (by norm_num)
  have hd3 : ‖t3 / 6‖ ≤ 9 / 6 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ht3 (by norm_num)
  have hd4 : ‖t4 / 24‖ ≤ 26 / 24 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ht4 (by norm_num)
  have hd5 : ‖t5 / 120‖ ≤ 31 / 120 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ht5 (by norm_num)
  have hd6 : ‖t6 / 720‖ ≤ 63 / 720 := by
    rw [norm_div, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_right ht6 (by norm_num)
  have htail_le : ‖t1 + t2 / 2 + t3 / 6 + t4 / 24 + t5 / 120 + t6 / 720‖ ≤ 7 :=
    (norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_add_le_of_le ht1 hd2) hd3) hd4) hd5) hd6).trans (by norm_num)
  rw [hsum_eq, norm_mul, Complex.norm_pow, show ‖w‖ = (‖s‖)⁻¹ from norm_inv s,
    inv_pow, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right htail_le (pow_nonneg (norm_nonneg s) 7)

/-! ### Inverse-Gamma sectorial asymptotic expansion to order `O(‖μ‖⁻⁷)` -/

/-- Relative inverse-Gamma sectorial Stirling expansion to order `O(‖μ‖⁻⁷)` on
`{μ : ℂ | 0 < μ.re ∧ |μ.im| ≤ μ.re / 2}` for `0 < x`. -/
theorem exists_norm_cpow_div_Gamma_div_besselPrefactor_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re → |μ.im| ≤ μ.re / 2 →
        ‖((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) /
            besselPrefactor μ x -
          stirlingInvSum 6 (Complex.I * μ)‖ ≤
          C / ‖μ‖ ^ 7 := by
  have hδ_pos : (0 : ℝ) < Real.pi / 4 := by positivity
  have hδ_pi : Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  set K : ℝ := Complex.stirlingSectorConst 8 (Real.pi / 4)
  have hK : 0 ≤ K := Complex.stirlingSectorConst_nonneg 8 hδ_pos hδ_pi
  obtain ⟨Ctail, hCtail, htail⟩ := exists_tail_sum_stirlingPolyNeg
  refine ⟨max 2 (K + 1), le_max_left _ _, 6 * K + 1 + Ctail, by positivity,
    fun μ hR hre him ↦ ?_⟩
  set s : ℂ := Complex.I * μ
  have hs_norm : ‖s‖ = ‖μ‖ := by simp [s]
  have hμ_ge2 : 2 ≤ ‖μ‖ := (le_max_left 2 (K + 1)).trans hR
  have hμ_ge1 : 1 ≤ ‖μ‖ := by linarith
  have hs_ge1 : 1 ≤ ‖s‖ := by rwa [hs_norm]
  have hμ_pos : 0 < ‖μ‖ := by linarith
  have hs0 : s ≠ 0 := by
    rw [← norm_pos_iff, hs_norm]
    exact hμ_pos
  have hs_arg_two_thirds : |s.arg| ≤ 2 * Real.pi / 3 := abs_arg_I_mul_le hre him
  have hs_arg : |s.arg| ≤ Real.pi - Real.pi / 4 := by
    linarith [Real.pi_pos, hs_arg_two_thirds]
  have hs_im : 0 < s.im := by simpa [s] using hre
  have hslit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hs_im.ne')
  let A : ℂ := -(Complex.stirlingApprox 7 s - Complex.stirlingApprox 0 s)
  let R : ℂ := -(TauCeti.logGamma s - Complex.stirlingApprox 7 s)
  have hA_eq : A = stirlingPolyNeg s⁻¹ := by
    dsimp only [A]
    exact neg_stirlingApprox_seven_sub_zero s
  have hw_le1 : ‖s⁻¹‖ ≤ 1 := by
    rw [norm_inv, hs_norm]
    exact inv_le_one_of_one_le₀ hμ_ge1
  have hA_le : ‖A‖ ≤ (7 / 80 : ℝ) * ‖μ‖⁻¹ := by
    rw [hA_eq]
    simpa [norm_inv, hs_norm] using norm_stirlingPolyNeg_le hw_le1
  have hA_le1 : ‖A‖ ≤ 1 := by
    have hinv : ‖μ‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hμ_ge1
    linarith
  have hexpA_le : ‖Complex.exp A‖ ≤ 3 := by
    have h1 : ‖Complex.exp A‖ ≤ Real.exp ‖A‖ := Complex.norm_exp_le_exp_norm A
    have h2 : Real.exp ‖A‖ ≤ Real.exp 1 := Real.exp_le_exp.mpr hA_le1
    linarith [Real.exp_one_lt_three]
  have hR_le : ‖R‖ ≤ K / ‖μ‖ ^ 8 := by
    dsimp only [R]
    rw [norm_neg, ← hs_norm]
    have h := Complex.norm_logGamma_sub_stirlingApprox_even_le (M := 4) (by omega)
      hδ_pos hδ_pi hs_arg hs0
    simpa only [show 2 * 4 - 1 = 7 by rfl, show 2 * 4 = 8 by rfl] using h
  have hR_le1 : ‖R‖ ≤ 1 := by
    have hK_le : K ≤ ‖μ‖ := by linarith [(le_max_right 2 (K + 1)).trans hR]
    have hpow_ge : ‖μ‖ ≤ ‖μ‖ ^ 8 := le_self_pow₀ hμ_ge1 (by norm_num)
    have hpow_pos : 0 < ‖μ‖ ^ 8 := pow_pos hμ_pos 8
    exact hR_le.trans ((div_le_one hpow_pos).mpr (hK_le.trans hpow_ge))
  have hexpR_sub_one : ‖Complex.exp R - 1‖ ≤ 2 * K / ‖μ‖ ^ 7 := by
    have h1 : ‖Complex.exp R - 1‖ ≤ 2 * ‖R‖ := Complex.norm_exp_sub_one_le hR_le1
    have hpow78 : ‖μ‖ ^ 7 ≤ ‖μ‖ ^ 8 := pow_le_pow_right₀ hμ_ge1 (by norm_num)
    have hpow7_pos : 0 < ‖μ‖ ^ 7 := pow_pos hμ_pos 7
    have h2 : K / ‖μ‖ ^ 8 ≤ K / ‖μ‖ ^ 7 := div_le_div_of_nonneg_left hK hpow7_pos hpow78
    calc
      ‖Complex.exp R - 1‖ ≤ 2 * ‖R‖ := h1
      _ ≤ 2 * (K / ‖μ‖ ^ 8) := mul_le_mul_of_nonneg_left hR_le (by norm_num)
      _ ≤ 2 * (K / ‖μ‖ ^ 7) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 2 * K / ‖μ‖ ^ 7 := by ring
  have hexpA_bound :
      ‖Complex.exp A - ∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)‖ ≤ 1 / ‖μ‖ ^ 7 := by
    have hb := Complex.exp_bound hA_le1 (n := 7) (by norm_num)
    have hfac : ((Nat.succ 7 : ℝ) * ((Nat.factorial 7 : ℝ) * (7 : ℕ))⁻¹) ≤ 1 := by
      have h7 : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
      rw [h7]
      norm_num
    have hA7 : ‖A‖ ^ 7 ≤ (1 / ‖μ‖) ^ 7 := by
      refine pow_le_pow_left₀ (norm_nonneg A) ?_ 7
      rw [one_div]
      linarith [inv_nonneg.mpr hμ_pos.le]
    have h1pow : (1 / ‖μ‖) ^ 7 = 1 / ‖μ‖ ^ 7 := by
      rw [div_pow, one_pow]
    calc
      ‖Complex.exp A - ∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)‖
          ≤ ‖A‖ ^ 7 * ((Nat.succ 7 : ℝ) * ((Nat.factorial 7 : ℝ) * (7 : ℕ))⁻¹) := hb
      _ ≤ ‖A‖ ^ 7 * 1 := mul_le_mul_of_nonneg_left hfac (pow_nonneg (norm_nonneg A) 7)
      _ = ‖A‖ ^ 7 := mul_one _
      _ ≤ 1 / ‖μ‖ ^ 7 := h1pow ▸ hA7
  have htail_bound :
      ‖(∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)) - stirlingInvSum 6 s‖ ≤
        Ctail / ‖μ‖ ^ 7 := by
    rw [hA_eq, ← hs_norm]
    exact htail s hs_ge1
  have hGamma : Complex.Gamma (1 + s) =
      s * (Complex.exp (Complex.stirlingApprox 0 s) / Complex.exp (A + R)) := by
    have hlogG : TauCeti.logGamma s = Complex.stirlingApprox 0 s - (A + R) := by
      dsimp only [A, R]
      ring
    rw [add_comm 1 s, Complex.Gamma_add_one s hs0, ← TauCeti.exp_logGamma hslit, hlogG,
      Complex.exp_sub]
  have hP_ne : ((x : ℂ) / 2) ^ s ≠ 0 := by
    have hx2_ne : (x : ℂ) / 2 ≠ 0 :=
      div_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne') two_ne_zero
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl hx2_ne)
  have hE0_ne : Complex.exp (Complex.stirlingApprox 0 s) ≠ 0 := Complex.exp_ne_zero _
  have hpre : ((x : ℂ) / 2) ^ s / Complex.exp (Complex.stirlingApprox 0 s) / s =
      besselPrefactor μ x :=
    cpow_div_exp_stirlingApprox_zero_div hx hre
  have hratio : ((x : ℂ) / 2) ^ s / Complex.Gamma (1 + s) / besselPrefactor μ x =
      Complex.exp A * Complex.exp R := by
    rw [hGamma, ← hpre, ← Complex.exp_add]
    field_simp [hP_ne, hs0, hE0_ne, Complex.exp_ne_zero]
  rw [hratio]
  have hdecomp : Complex.exp A * Complex.exp R - stirlingInvSum 6 s =
      Complex.exp A * (Complex.exp R - 1) +
        (Complex.exp A - ∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)) +
        ((∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)) - stirlingInvSum 6 s) := by
    ring
  have hp1 : ‖Complex.exp A * (Complex.exp R - 1)‖ ≤ 6 * K / ‖μ‖ ^ 7 := by
    rw [norm_mul]
    calc
      ‖Complex.exp A‖ * ‖Complex.exp R - 1‖ ≤ 3 * (2 * K / ‖μ‖ ^ 7) :=
          mul_le_mul hexpA_le hexpR_sub_one (norm_nonneg _) (by norm_num)
      _ = 6 * K / ‖μ‖ ^ 7 := by ring
  rw [hdecomp]
  calc
    ‖Complex.exp A * (Complex.exp R - 1) +
          (Complex.exp A - ∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)) +
          ((∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)) - stirlingInvSum 6 s)‖
        ≤ ‖Complex.exp A * (Complex.exp R - 1) +
            (Complex.exp A - ∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ))‖ +
            ‖(∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)) - stirlingInvSum 6 s‖ :=
          norm_add_le _ _
    _ ≤ ‖Complex.exp A * (Complex.exp R - 1)‖ +
          ‖Complex.exp A - ∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)‖ +
          ‖(∑ m ∈ Finset.range 7, A ^ m / (m.factorial : ℂ)) - stirlingInvSum 6 s‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ 6 * K / ‖μ‖ ^ 7 + 1 / ‖μ‖ ^ 7 + Ctail / ‖μ‖ ^ 7 :=
          add_le_add (add_le_add hp1 hexpA_bound) htail_bound
    _ = (6 * K + 1 + Ctail) / ‖μ‖ ^ 7 := by ring

/-- Absolute inverse-Gamma sectorial Stirling expansion to order `O(‖μ‖⁻⁷)` on
`{μ : ℂ | 0 < μ.re ∧ |μ.im| ≤ μ.re / 2}` for `0 < x`. -/
theorem exists_norm_cpow_div_Gamma_sub_besselPrefactor_mul_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re → |μ.im| ≤ μ.re / 2 →
        ‖((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) -
            besselPrefactor μ x * stirlingInvSum 6 (Complex.I * μ)‖ ≤
          C * ‖besselPrefactor μ x‖ / ‖μ‖ ^ 7 := by
  obtain ⟨R₀, hR₀, C, hC, hbound⟩ := exists_norm_cpow_div_Gamma_div_besselPrefactor_sub_le hx
  refine ⟨R₀, hR₀, C, hC, fun μ hR hre him ↦ ?_⟩
  have hpre : besselPrefactor μ x ≠ 0 := besselPrefactor_ne_zero
  have hmul :
      ((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) -
          besselPrefactor μ x * stirlingInvSum 6 (Complex.I * μ) =
        besselPrefactor μ x *
          (((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) /
              besselPrefactor μ x -
            stirlingInvSum 6 (Complex.I * μ)) := by
    field_simp [hpre]
  rw [hmul, norm_mul]
  calc
    ‖besselPrefactor μ x‖ *
        ‖((x : ℂ) / 2) ^ (Complex.I * μ) / Complex.Gamma (1 + Complex.I * μ) /
            besselPrefactor μ x -
          stirlingInvSum 6 (Complex.I * μ)‖
        ≤ ‖besselPrefactor μ x‖ * (C / ‖μ‖ ^ 7) :=
          mul_le_mul_of_nonneg_left (hbound μ hR hre him) (norm_nonneg _)
    _ = C * ‖besselPrefactor μ x‖ / ‖μ‖ ^ 7 := by ring

end Papers.arxiv_2204_09306

end
