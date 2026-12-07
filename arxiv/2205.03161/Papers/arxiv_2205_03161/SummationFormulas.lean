module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: S. A. Dar, M. Kamarujjama, and R. B. Paris,
"A note on a generalisation of a definite integral involving the Bessel function of the first kind",
arXiv:2205.03161 (v1), https://arxiv.org/abs/2205.03161v1. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2205_03161.FourierSpecializations

/-!
# Closed-Form Infinite Summation Formulas (Section 5)

This module formalizes Section 5 (`(5.1)`--`(5.8)`) of S. A. Dar, M. Kamarujjama, and
R. B. Paris, `arXiv:2205.03161v1`, specializing $\Theta(k) = k!$, $\eta = m + 1$, $y = \pi n$,
and $b = c = 2\pi$ in `(4.1)`--`(4.6)` to obtain infinite Fox--Wright series representations for
Ramanujan's Bose--Einstein integrals $\phi_C(m, n)$ and $\phi_S(m, n)$ (`(5.1)`--`(5.6)`) and
evaluating two infinite ${}_1\Psi_1$ sums in closed form at $m = 1$ (`(5.7)`--`(5.8)`).

## Main declarations

* `ramanujanCosineIntegral_eq_foxWright` (`(5.1)`, $0 < n < 2$,
  $\mathrm{Re}(m) > 0$) and `ramanujanSineIntegral_eq_foxWright` (`(5.2)`,
  $0 < n < 2$, $\mathrm{Re}(m) > -1$): representations of $\phi_C(m, n)$ and $\phi_S(m, n)$ as
  infinite sums of ${}_1\Psi_1$ functions.
* `boseEinsteinFoxWrightCosine_eq_foxWright` (`(5.3)`),
  `boseEinsteinFoxWrightSine_eq_foxWright` (`(5.4)`),
  `boseEinsteinHypergeometricCosine_eq_foxWright` (`(5.5)`), and
  `boseEinsteinHypergeometricSine_eq_foxWright` (`(5.6)`): specializations of
  `(4.3)`--`(4.6)` at $\eta = m + 1$, $y = \pi n$, and $b = c = 2\pi$ (retaining the required $k!$
  denominator from the power-series definitions of ${}_r\Psi_s$ and ${}_rF_s$).
* `tsum_foxWright_two_two_half_one` (`(5.7)`) and
  `tsum_foxWright_three_two_three_halves_one` (`(5.8)`): closed-form evaluations for
  $0 < |n| < 2$ of
  $\sum_{k=0}^\infty (1 + k)^{-2}\,{}_1\Psi_1[(2, 2); (1/2, 1) \mid -n^2 / (16(1 + k)^2)]$ and
  $\sum_{k=0}^\infty (1 + k)^{-3}\,{}_1\Psi_1[(3, 2); (3/2, 1) \mid -n^2 / (16(1 + k)^2)]$.
* `counterexample_boseEinsteinFoxWrightCosine_missing_factorial`,
  `not_summable_foxWrightTerm_five_seven_at_three`, and
  `not_summable_foxWrightTerm_five_eight_at_three`: counterexamples documenting the omitted $k!$
  denominator in `(5.3)`--`(5.6)` and the divergence at $n = 3$ ($|n| > 2$) contrary to the remark
  *"where $n$ is free to be chosen"* on line 332.

## Source correspondence

* `main.tex` (`arXiv:2205.03161v1`, Section 5):
  `(5.1)`--`(5.8)` (lines 287--333). Note that the unnumbered left-hand side display of
  `(5.6)` on line 319 prints
  `${}_rF_s[(\alpha_j, A_j)_{1,r}; (\beta_j, B_j)_{1,s} \mid e^{-2\pi x}]$` with dummy $A_j, B_j$
  parameters alongside ${}_rF_s$; the mathematical kernel is the ordinary generalized
  hypergeometric function ${}_rF_s[(\alpha_j)_{1,r}; (\beta_j)_{1,s} \mid e^{-2\pi x}]$ as in
  `(5.5)` (line 314) and the right-hand side of `(5.6)` (line 321).

## Formalization Notes

* `arXiv:2205.03161v1`, Section 5, `(5.3)`--`(5.6)` (lines 306, 311, 314--321): when
  copying the right-hand sides from `(5.1)`--`(5.2)` (where $\Theta(k) = k!$ canceled the $k!$
  denominator of `(4.1)`--`(4.2)`), the preprint omitted the $k!$ factor in the denominator of
  `(5.3)`--`(5.6)`, and in `(5.5)`--`(5.6)` (lines 314--321) also repeated the square-bracket
  ${}_rF_s[\dots]$ layout and spurious $\Gamma$ prefix $\Gamma(\alpha_j)_k / \Gamma(\beta_j)_k$
  from `(4.5)`--`(4.6)`. Because ${}_r\Psi_s[\dots \mid e^{-2\pi x}]$ and
  ${}_rF_s[\dots \mid e^{-2\pi x}]$ each carry $1 / k!$ in their $k$-th power-series term, the
  true right-hand sides retain $k!$ in the denominator and the bare Pochhammer ratio
  $(\alpha_j)_k / (\beta_j)_k$ (`counterexample_boseEinsteinFoxWrightCosine_missing_factorial`
  witnesses the strict inequality at $r = s = 0, m = 1, n = 1$).
* `arXiv:2205.03161v1`, Section 5, `(5.7)`--`(5.8)`, line 332: the prose following
  `(5.7)` and `(5.8)` states *"where $n$ is free to be chosen"*. Because `(5.7)` and `(5.8)` arise
  from `(4.1)` and `(4.2)` at $y = \pi n$ and $b = c = 2\pi$, the Fourier derivation requires
  $0 < n < 2$ (extending by evenness to $0 < |n| < 2$, with $n \ne 0$ for the
  $1 / (\pi n^2)$ and $1 / (\sqrt{\pi}\,n)$ terms). For $|n| > 2$ (such as $n = 3$), even the
  $k = 0$ Fox--Wright series ${}_1\Psi_1[(2, 2); (1/2, 1) \mid -n^2/16]$ and
  ${}_1\Psi_1[(3, 2); (3/2, 1) \mid -n^2/16]$ diverge because $\Delta = -1$ and the radius of
  convergence is $\rho = 1/4 < 9/16$ (`not_summable_foxWrightTerm_five_seven_at_three` and
  `not_summable_foxWrightTerm_five_eight_at_three`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Topology

namespace Papers.arxiv_2205_03161

/-! ### Part 1: Shared Rescaling Helpers and Geometric-Series Interchange -/

section Helpers

private lemma cpow_ne_zero_of_ne_zero {z : ℂ} (hz : z ≠ 0) (w : ℂ) : z ^ w ≠ 0 := by
  intro h0
  exact hz ((Complex.cpow_eq_zero_iff z w).mp h0).1

private lemma two_pi_add_mul_two_pi (k : ℕ) :
    ((2 * Real.pi : ℝ) : ℂ) + (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      (2 * (Real.pi : ℂ)) * ((k : ℂ) + 1) := by
  push_cast; ring

private lemma neg_pi_n_sq_div_four_two_pi (n : ℝ) (k : ℕ) :
    -(((Real.pi * n : ℝ) : ℂ) ^ 2) /
        (4 * (((2 * Real.pi : ℝ) : ℂ) + (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) ^ 2) =
      -((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hk1 : (1 + (k : ℂ)) ≠ 0 := by
    simpa [add_comm] using Nat.cast_add_one_ne_zero (R := ℂ) k
  rw [two_pi_add_mul_two_pi]
  push_cast
  field_simp [hpi, hk1]
  ring

private lemma rescale_boseEinstein_cosine_series {m : ℂ} {n : ℝ} {c : ℕ → ℂ} {I : ℂ}
    (hI : (Real.sqrt (2 / Real.pi) : ℂ) * I =
      (Real.sqrt 2 : ℂ) *
        ∑' k : ℕ, c k *
          (1 / (((2 * Real.pi : ℝ) : ℂ) + (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) ^ (m + 1)) *
          Complex.genWright 1 1 ![m + 1] ![2] ![1 / 2] ![1]
            (-(((Real.pi * n : ℝ) : ℂ) ^ 2) /
              (4 * (((2 * Real.pi : ℝ) : ℂ) + (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) ^ 2))) :
    I = ((Real.sqrt Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1)) *
      ∑' k : ℕ, c k * (1 / ((k : ℂ) + 1) ^ (m + 1)) *
        Complex.genWright 1 1 ![m + 1] ![2] ![1 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) := by
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpow2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1) ≠ 0 :=
    cpow_ne_zero_of_ne_zero h2pi_ne (m + 1)
  have hmul := congrArg (fun z : ℂ ↦ (Real.sqrt (Real.pi / 2) : ℂ) * z) hI
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
    show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero],
    Real.sqrt_one, Complex.ofReal_one, one_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (by positivity), show Real.pi / 2 * 2 = Real.pi by ring] at hmul
  rw [hmul,
    show (Real.sqrt Real.pi : ℂ) =
      ((Real.sqrt Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1)) *
        ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1) by rw [div_mul_cancel₀ _ hpow2pi_ne],
    mul_assoc, ← tsum_mul_left, div_mul_cancel₀ _ hpow2pi_ne]
  congr 1; refine tsum_congr fun k ↦ ?_
  have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by
    simpa [add_comm] using Nat.cast_add_one_ne_zero (R := ℂ) k
  have hpowk_ne : ((k : ℂ) + 1) ^ (m + 1) ≠ 0 := cpow_ne_zero_of_ne_zero hk1_ne (m + 1)
  rw [neg_pi_n_sq_div_four_two_pi, two_pi_add_mul_two_pi,
    show (2 * (Real.pi : ℂ)) * ((k : ℂ) + 1) =
      ((2 * Real.pi : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  push_cast
  field_simp [hpow2pi_ne, hpowk_ne]

private lemma rescale_boseEinstein_sine_series {m : ℂ} {n : ℝ} {c : ℕ → ℂ} {I : ℂ}
    (hI : (Real.sqrt (2 / Real.pi) : ℂ) * I =
      (((Real.pi * n : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) *
        ∑' k : ℕ, c k *
          (1 / (((2 * Real.pi : ℝ) : ℂ) + (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) ^ (m + 1 + 1)) *
          Complex.genWright 1 1 ![m + 1 + 1] ![2] ![3 / 2] ![1]
            (-(((Real.pi * n : ℝ) : ℂ) ^ 2) /
              (4 * (((2 * Real.pi : ℝ) : ℂ) + (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) ^ 2))) :
    I = ((Real.sqrt Real.pi : ℂ) * (n : ℂ) / (4 * ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1))) *
      ∑' k : ℕ, c k * (1 / ((k : ℂ) + 1) ^ (m + 2)) *
        Complex.genWright 1 1 ![m + 2] ![2] ![3 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) := by
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpow1_ne : ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1) ≠ 0 :=
    cpow_ne_zero_of_ne_zero h2pi_ne (m + 1)
  have hpow2_ne : ((2 * Real.pi : ℝ) : ℂ) ^ (m + 2) ≠ 0 :=
    cpow_ne_zero_of_ne_zero h2pi_ne (m + 2)
  have hmul := congrArg (fun z : ℂ ↦ (Real.sqrt (Real.pi / 2) : ℂ) * z) hI
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
    show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp [Real.pi_ne_zero],
    Real.sqrt_one, Complex.ofReal_one, one_mul, ← mul_assoc] at hmul
  have hsqrt_id : (Real.sqrt (Real.pi / 2) : ℂ) * (((Real.pi * n : ℝ) : ℂ) / (Real.sqrt 2 : ℂ)) =
      ((Real.sqrt Real.pi : ℂ) * (n : ℂ) / (4 * ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1))) *
        ((2 * Real.pi : ℝ) : ℂ) ^ (m + 2) := by
    have hsq : (Real.sqrt (Real.pi / 2) : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity),
        show Real.pi / 2 * 2 = Real.pi by ring]
    have h2sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
    rw [show m + 2 = (m + 1) + 1 by ring, Complex.cpow_add _ _ h2pi_ne, Complex.cpow_one]
    push_cast
    field_simp [hpow1_ne, h2pi_ne, h2_ne, hpi_ne]
    have hpow : ((Real.pi : ℂ) * 2) ^ (m + 1 + 1) =
        ((Real.pi : ℂ) * 2) ^ m * (((Real.pi : ℂ) * 2) * ((Real.pi : ℂ) * 2)) := by
      rw [Complex.cpow_add _ _ (mul_ne_zero hpi_ne two_ne_zero),
        Complex.cpow_add _ _ (mul_ne_zero hpi_ne two_ne_zero), Complex.cpow_one, mul_assoc]
    rw [hpow, ← hsq]
    calc (Real.sqrt (Real.pi / 2) : ℂ) * (Real.pi : ℂ) ^ 2 * (n : ℂ) * 4 * 2 *
          ((Real.pi : ℂ) * 2) ^ m
        = (Real.sqrt (Real.pi / 2) : ℂ) * (n : ℂ) * 2 *
            (((Real.pi : ℂ) * 2) ^ m * (((Real.pi : ℂ) * 2) * ((Real.pi : ℂ) * 2))) := by ring
      _ = (Real.sqrt (Real.pi / 2) : ℂ) * (n : ℂ) * (Real.sqrt 2 : ℂ) ^ 2 *
            (((Real.pi : ℂ) * 2) ^ m * (((Real.pi : ℂ) * 2) * ((Real.pi : ℂ) * 2))) := by
          rw [h2sq]
      _ = (n : ℂ) * (Real.sqrt 2 : ℂ) * ((Real.sqrt (Real.pi / 2) : ℂ) * (Real.sqrt 2 : ℂ)) *
            (((Real.pi : ℂ) * 2) ^ m * (((Real.pi : ℂ) * 2) * ((Real.pi : ℂ) * 2))) := by ring
  rw [hmul, hsqrt_id, mul_assoc, ← tsum_mul_left]
  congr 1; refine tsum_congr fun k ↦ ?_
  have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by
    simpa [add_comm] using Nat.cast_add_one_ne_zero (R := ℂ) k
  have hpowk_ne : ((k : ℂ) + 1) ^ (m + 2) ≠ 0 := cpow_ne_zero_of_ne_zero hk1_ne (m + 2)
  rw [show m + 1 + 1 = m + 2 by ring, neg_pi_n_sq_div_four_two_pi, two_pi_add_mul_two_pi,
    show (2 * (Real.pi : ℂ)) * ((k : ℂ) + 1) =
      ((2 * Real.pi : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  push_cast
  field_simp [hpow2_ne, hpowk_ne]

private lemma hasSum_boseEinstein_trig {m : ℂ} {p C : ℝ} (hp : 0 < m.re + p)
    {trig : ℝ → ℝ} (htrig_meas : Measurable trig)
    (htrig_bdd : ∀ x : ℝ, 0 < x → x ^ m.re * ‖trig x‖ ≤ C * x ^ (m.re + p)) :
    HasSum
      (fun k : ℕ ↦
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ m * Complex.exp (-(2 * (Real.pi : ℂ) * ((k : ℂ) + 1)) * (x : ℂ)) *
            (trig x : ℂ))
      (∫ x in Set.Ioi (0 : ℝ),
        ((x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) * (trig x : ℂ)) := by
  let F : ℕ → ℝ → ℂ := fun k x ↦
    (x : ℂ) ^ m * Complex.exp (-(2 * (Real.pi : ℂ) * ((k : ℂ) + 1)) * (x : ℂ)) * (trig x : ℂ)
  let G : ℕ → ℝ → ℝ := fun k x ↦
    C * x ^ (m.re + p) * Real.exp (-(2 * Real.pi * ((k : ℝ) + 1) * x))
  let B : ℝ → ℝ := fun x ↦ C * (x ^ (m.re + p) / (Real.exp (2 * Real.pi * x) - 1))
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hB_int : IntegrableOn B (Set.Ioi 0) := by
    have hcos : IntegrableOn (fun x : ℝ ↦
        ‖(x : ℂ) ^ ((((m.re + p : ℝ) : ℂ) + 1) - 1) * Complex.cos (0 * (x : ℂ)) /
          (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (x : ℂ)) - 1)‖) (Set.Ioi 0) :=
      (integrableOn_cpow_mul_cos_div_exp_sub_one_Ioi (a := ((2 * Real.pi : ℝ) : ℂ)) (b := 0)
        (μ := ((m.re + p : ℝ) : ℂ) + 1) (by simpa using h2pi) (by simp; linarith)).norm
    refine IntegrableOn.congr_fun (hcos.const_mul C) (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only [B]
    have hexp_pos : 0 < Real.exp (2 * Real.pi * x) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos h2pi hx))
    rw [add_sub_cancel_right, zero_mul, Complex.cos_zero, mul_one,
      norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.ofReal_re,
      show Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (x : ℂ)) - 1 =
        ((Real.exp (2 * Real.pi * x) - 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hexp_pos]
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict (Set.Ioi (0 : ℝ))) := fun k ↦
    Measurable.aestronglyMeasurable
      ((((Complex.continuous_ofReal.measurable).pow_const m).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).mul
        (Complex.continuous_ofReal.measurable.comp htrig_meas))
  have hF_bound : ∀ k : ℕ, ∀ᵐ x ∂volume.restrict (Set.Ioi (0 : ℝ)), ‖F k x‖ ≤ G k x := by
    intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    dsimp only [F, G]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_exp,
      Complex.norm_real]
    have hre : (-(2 * (Real.pi : ℂ) * ((k : ℂ) + 1)) * (x : ℂ)).re =
        -(2 * Real.pi * ((k : ℝ) + 1) * x) := by simp
    rw [hre, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (htrig_bdd x hx) (Real.exp_pos _).le
  have hG_sum : ∀ x ∈ Set.Ioi (0 : ℝ), HasSum (fun k : ℕ ↦ G k x) (B x) := by
    intro x (hx : 0 < x)
    have hnorm : ‖Real.exp (-2 * Real.pi * x)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_lt_one_iff.mpr (by nlinarith)
    have hg := (hasSum_geometric_of_norm_lt_one hnorm).mul_left
      (C * x ^ (m.re + p) * Real.exp (-2 * Real.pi * x))
    have hrhs : C * x ^ (m.re + p) * Real.exp (-2 * Real.pi * x) *
          (1 - Real.exp (-2 * Real.pi * x))⁻¹ = B x := by
      dsimp only [B]
      have hexp_pos : 0 < Real.exp (2 * Real.pi * x) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos h2pi hx))
      have hden1 : 1 - Real.exp (-2 * Real.pi * x) ≠ 0 := by
        linarith [Real.exp_lt_one_iff.mpr (show -2 * Real.pi * x < 0 by nlinarith)]
      have hprod : Real.exp (-2 * Real.pi * x) * Real.exp (2 * Real.pi * x) = 1 := by
        rw [← Real.exp_add, show -2 * Real.pi * x + 2 * Real.pi * x = 0 by ring, Real.exp_zero]
      have hdiv : (1 - Real.exp (-2 * Real.pi * x))⁻¹ =
          Real.exp (2 * Real.pi * x) / (Real.exp (2 * Real.pi * x) - 1) := by
        rw [inv_eq_one_div, div_eq_div_iff hden1 hexp_pos.ne', one_mul, mul_sub, mul_one,
          mul_comm (Real.exp (2 * Real.pi * x)), hprod]
      rw [hdiv, mul_assoc (C * x ^ (m.re + p)), mul_div_assoc', hprod, one_div,
        mul_assoc C, ← div_eq_mul_inv]
    rw [hrhs] at hg
    refine hg.congr_fun fun k ↦ ?_
    dsimp only [G]
    rw [← Real.exp_nat_mul, mul_assoc (C * x ^ (m.re + p)), ← Real.exp_add]
    congr 2; ring
  have hF_sum : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasSum (fun k : ℕ ↦ F k x)
        (((x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) * (trig x : ℂ)) := by
    intro x (hx : 0 < x)
    have hnorm : ‖Complex.exp (-(2 * (Real.pi : ℂ) * (x : ℂ)))‖ < 1 := by
      rw [Complex.norm_exp, show (-(2 * (Real.pi : ℂ) * (x : ℂ))).re = -(2 * Real.pi * x) by simp]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos h2pi hx))
    have hg := ((hasSum_geometric_of_norm_lt_one hnorm).mul_left
      ((x : ℂ) ^ m * Complex.exp (-(2 * (Real.pi : ℂ) * (x : ℂ))))).mul_right (trig x : ℂ)
    have hrhs : (x : ℂ) ^ m * Complex.exp (-(2 * (Real.pi : ℂ) * (x : ℂ))) *
          (1 - Complex.exp (-(2 * (Real.pi : ℂ) * (x : ℂ))))⁻¹ * (trig x : ℂ) =
        ((x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1)) * (trig x : ℂ) := by
      have hexp_pos : 0 < Real.exp (2 * Real.pi * x) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos h2pi hx))
      have hden1 : 1 - Complex.exp (-(2 * (Real.pi : ℂ) * (x : ℂ))) ≠ 0 := by
        intro h0
        have heq : Complex.exp (-(2 * (Real.pi : ℂ) * (x : ℂ))) = 1 := (sub_eq_zero.mp h0).symm
        rw [heq, norm_one] at hnorm
        exact lt_irrefl _ hnorm
      have hden2 : Complex.exp (2 * Real.pi * x) - 1 ≠ 0 := by
        rw [show Complex.exp (2 * Real.pi * x) - 1 =
          ((Real.exp (2 * Real.pi * x) - 1 : ℝ) : ℂ) by push_cast; rfl]
        exact Complex.ofReal_ne_zero.mpr hexp_pos.ne'
      have h1 : (1 - Complex.exp (-(2 * (Real.pi : ℂ) * (x : ℂ)))) *
          Complex.exp (2 * Real.pi * x) = Complex.exp (2 * Real.pi * x) - 1 := by
        rw [sub_mul, one_mul, ← Complex.exp_add]
        have harg : -(2 * (Real.pi : ℂ) * (x : ℂ)) + 2 * (Real.pi : ℂ) * (x : ℂ) = 0 := by ring
        rw [harg, Complex.exp_zero]
      have hprod : Complex.exp (-(2 * (Real.pi : ℂ) * (x : ℂ))) *
          Complex.exp (2 * Real.pi * x) = 1 := by
        rw [← Complex.exp_add]
        have harg : -(2 * (Real.pi : ℂ) * (x : ℂ)) + 2 * (Real.pi : ℂ) * (x : ℂ) = 0 := by ring
        rw [harg, Complex.exp_zero]
      have hdiv : (1 - Complex.exp (-(2 * (Real.pi : ℂ) * (x : ℂ))))⁻¹ =
          Complex.exp (2 * Real.pi * x) / (Complex.exp (2 * Real.pi * x) - 1) := by
        rw [inv_eq_one_div, div_eq_div_iff hden1 hden2, one_mul]
        linear_combination -h1
      rw [hdiv, ← mul_div_assoc, mul_assoc (_ ^ m), hprod, mul_one]
    rw [hrhs] at hg
    refine hg.congr_fun fun k ↦ ?_
    dsimp only [F]
    simp only [mul_assoc, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 3; ring
  have hB_eq : IntegrableOn (fun x ↦ ∑' k : ℕ, G k x) (Set.Ioi 0) :=
    hB_int.congr_fun (fun x hx ↦ (hG_sum x hx).tsum_eq.symm) measurableSet_Ioi
  exact MeasureTheory.hasSum_integral_of_dominated_convergence G hF_meas hF_bound
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ (hG_sum x hx).summable) hB_eq
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ hF_sum x hx)

private lemma summable_factorial_div_factorial_mul_two_pi {σ : ℝ} (hσ : 1 < σ) :
    Summable fun k : ℕ ↦
      ‖(k.factorial : ℂ)‖ /
        ((k.factorial : ℝ) *
          (((2 * Real.pi : ℝ) : ℂ).re + (k : ℝ) * ((2 * Real.pi : ℝ) : ℂ).re) ^ σ) := by
  have hs : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ σ := by
    have h0 := (Real.summable_one_div_nat_add_rpow 1 σ).mpr hσ
    refine h0.congr fun k ↦ by rw [abs_of_pos (by positivity), one_div]
  refine (hs.mul_left (((2 * Real.pi) ^ σ)⁻¹)).congr fun k ↦ ?_
  rw [← div_div, ← Complex.norm_natCast k.factorial, ← norm_div,
    div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), norm_one,
    show ((2 * Real.pi : ℝ) : ℂ).re + (k : ℝ) * ((2 * Real.pi : ℝ) : ℂ).re =
      (2 * Real.pi) * ((k : ℝ) + 1) by simp; ring,
    Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (by positivity),
    one_div, one_div, mul_inv]

end Helpers

/-! ### Part 2: Bose--Einstein Fox--Wright Expansions `(5.1)`--`(5.6)` -/

section BoseEinsteinExpansions

/-- **Equation `(5.1)`**: for $0 < n < 2$ and $\mathrm{Re}(m) > 0$,
$$\int_0^\infty \frac{x^m \cos(\pi n x)}{e^{2\pi x} - 1}\,dx =
  \sum_{k=0}^\infty \int_0^\infty x^m e^{-2\pi x (1 + k)} \cos(\pi n x)\,dx =
  \frac{\sqrt{\pi}}{(2\pi)^{m+1}} \sum_{k=0}^\infty \frac{1}{(k + 1)^{m+1}}
  \,{}_1\Psi_1\left[\begin{array}{c}(m+1, 2)\\(1/2, 1)\end{array}\middle|
  -\frac{n^2}{16(1 + k)^2}\right].$$ -/
theorem ramanujanCosineIntegral_eq_foxWright {m : ℂ} {n : ℝ} (hm : 0 < m.re)
    (hn0 : 0 < n) (hn2 : n < 2) :
    ramanujanCosineIntegral m (n : ℂ) =
      ∑' k : ℕ, ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ) * (1 + (k : ℂ))) *
          Complex.cos ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ)) ∧
    ramanujanCosineIntegral m (n : ℂ) =
      ((Real.sqrt Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1)) *
        ∑' k : ℕ, (1 / ((k : ℂ) + 1) ^ (m + 1)) *
          Complex.genWright 1 1 ![m + 1] ![2] ![1 / 2] ![1]
            (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) := by
  have hsum_int := hasSum_boseEinstein_trig (p := 0) (C := 1) (by simpa using hm)
    (trig := fun x ↦ Real.cos (Real.pi * n * x))
    (Real.continuous_cos.measurable.comp (by fun_prop))
    fun x hx ↦ by
      rw [add_zero, one_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hx.le _) (Real.abs_cos_le_one _)
  have h1 : ramanujanCosineIntegral m (n : ℂ) =
      ∑' k : ℕ, ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ) * (1 + (k : ℂ))) *
          Complex.cos ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ)) := by
    rw [ramanujanCosineIntegral_def]
    have hcongr :
        (∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1) *
            Complex.cos (Real.pi * (n : ℂ) * x)) =
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1) *
            (Real.cos (Real.pi * n * x) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.ofReal_cos]; congr 1; push_cast; rfl
    rw [hcongr, ← hsum_int.tsum_eq]
    refine tsum_congr fun k ↦ setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    congr 1
    · congr 2; ring
    · rw [Complex.ofReal_cos]; congr 1; push_cast; ring
  refine ⟨h1, ?_⟩
  have h41 := fourierCosineSeries1_eq_foxWright
    (Θ := fun k : ℕ ↦ (k.factorial : ℂ)) (η := m + 1)
    (b := ((2 * Real.pi : ℝ) : ℂ)) (c := ((2 * Real.pi : ℝ) : ℂ)) (y := Real.pi * n)
    (mul_pos Real.pi_pos hn0)
    (by simp only [Complex.ofReal_re]; nlinarith [Real.pi_pos])
    (by simp only [Complex.ofReal_re]; positivity)
    (by simp only [Complex.add_re, Complex.one_re]; linarith)
    (by
      rw [show (m + 1).re = m.re + 1 by simp]
      exact summable_factorial_div_factorial_mul_two_pi (σ := m.re + 1) (by linarith))
  simp_rw [show ∀ k : ℕ, (k.factorial : ℂ) / (k.factorial : ℂ) = 1 from
    fun k ↦ div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))] at h41
  have hbridge : (Real.sqrt (2 / Real.pi) : ℂ) * ramanujanCosineIntegral m (n : ℂ) =
      fourierCosineSeries1 (fun k : ℕ ↦ (k.factorial : ℂ)) (m + 1)
        ((2 * Real.pi : ℝ) : ℂ) ((2 * Real.pi : ℝ) : ℂ) (Real.pi * n) := by
    rw [h1, fourierCosineSeries1_def]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul,
      fourierCosineTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [add_sub_cancel_right, Complex.ofReal_cos]
    congr 1
    · congr 2; push_cast; ring
    · congr 1; push_cast; ring
  simpa only [one_mul] using rescale_boseEinstein_cosine_series (hbridge.trans h41)

/-- **Equation `(5.2)`**: for $0 < n < 2$ and $\mathrm{Re}(m) > -1$,
$$\int_0^\infty \frac{x^m \sin(\pi n x)}{e^{2\pi x} - 1}\,dx =
  \sum_{k=0}^\infty \int_0^\infty x^m e^{-2\pi x (1 + k)} \sin(\pi n x)\,dx =
  \frac{\sqrt{\pi}\,n}{4(2\pi)^{m+1}} \sum_{k=0}^\infty \frac{1}{(k + 1)^{m+2}}
  \,{}_1\Psi_1\left[\begin{array}{c}(m+2, 2)\\(3/2, 1)\end{array}\middle|
  -\frac{n^2}{16(1 + k)^2}\right].$$ -/
theorem ramanujanSineIntegral_eq_foxWright {m : ℂ} {n : ℝ} (hm : -1 < m.re)
    (hn0 : 0 < n) (hn2 : n < 2) :
    ramanujanSineIntegral m (n : ℂ) =
      ∑' k : ℕ, ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ) * (1 + (k : ℂ))) *
          Complex.sin ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ)) ∧
    ramanujanSineIntegral m (n : ℂ) =
      ((Real.sqrt Real.pi : ℂ) * (n : ℂ) / (4 * ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1))) *
        ∑' k : ℕ, (1 / ((k : ℂ) + 1) ^ (m + 2)) *
          Complex.genWright 1 1 ![m + 2] ![2] ![3 / 2] ![1]
            (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) := by
  have hsum_int := hasSum_boseEinstein_trig (p := 1) (C := max |Real.pi * n| 1) (by linarith)
    (trig := fun x ↦ Real.sin (Real.pi * n * x))
    (Real.continuous_sin.measurable.comp (by fun_prop))
    fun x hx ↦ by
      rw [Real.norm_eq_abs, Real.rpow_add hx, Real.rpow_one]
      rcases le_total x 1 with hx1 | hx1
      · have hsin : |Real.sin (Real.pi * n * x)| ≤ max |Real.pi * n| 1 * x := by
          calc |Real.sin (Real.pi * n * x)|
              ≤ |Real.pi * n * x| := Real.abs_sin_le_abs
            _ = |Real.pi * n| * x := by rw [abs_mul, abs_of_pos hx]
            _ ≤ max |Real.pi * n| 1 * x := by gcongr; exact le_max_left _ _
        calc x ^ m.re * |Real.sin (Real.pi * n * x)|
            ≤ x ^ m.re * (max |Real.pi * n| 1 * x) :=
              mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hx.le _)
          _ = max |Real.pi * n| 1 * (x ^ m.re * x) := by ring
      · have hsin : |Real.sin (Real.pi * n * x)| ≤ max |Real.pi * n| 1 :=
          (Real.abs_sin_le_one _).trans (le_max_right _ _)
        calc x ^ m.re * |Real.sin (Real.pi * n * x)|
            ≤ x ^ m.re * max |Real.pi * n| 1 :=
              mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg hx.le _)
          _ = max |Real.pi * n| 1 * (x ^ m.re * 1) := by ring
          _ ≤ max |Real.pi * n| 1 * (x ^ m.re * x) := by gcongr
  have h1 : ramanujanSineIntegral m (n : ℂ) =
      ∑' k : ℕ, ∫ x in Set.Ioi (0 : ℝ),
        (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ) * (1 + (k : ℂ))) *
          Complex.sin ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ)) := by
    rw [ramanujanSineIntegral_def]
    have hcongr :
        (∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1) *
            Complex.sin (Real.pi * (n : ℂ) * x)) =
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ m / (Complex.exp (2 * Real.pi * x) - 1) *
            (Real.sin (Real.pi * n * x) : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [Complex.ofReal_sin]; congr 1; push_cast; rfl
    rw [hcongr, ← hsum_int.tsum_eq]
    refine tsum_congr fun k ↦ setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    congr 1
    · congr 2; ring
    · rw [Complex.ofReal_sin]; congr 1; push_cast; ring
  refine ⟨h1, ?_⟩
  have h42 := fourierSineSeries1_eq_foxWright
    (Θ := fun k : ℕ ↦ (k.factorial : ℂ)) (η := m + 1)
    (b := ((2 * Real.pi : ℝ) : ℂ)) (c := ((2 * Real.pi : ℝ) : ℂ)) (y := Real.pi * n)
    (mul_pos Real.pi_pos hn0)
    (by simp only [Complex.ofReal_re]; nlinarith [Real.pi_pos])
    (by simp only [Complex.ofReal_re]; positivity)
    (by simp only [Complex.add_re, Complex.one_re]; linarith)
    (by
      rw [show (m + 1).re + 1 = m.re + 2 by simp; ring]
      exact summable_factorial_div_factorial_mul_two_pi (σ := m.re + 2) (by linarith))
  simp_rw [show ∀ k : ℕ, (k.factorial : ℂ) / (k.factorial : ℂ) = 1 from
    fun k ↦ div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))] at h42
  have hbridge : (Real.sqrt (2 / Real.pi) : ℂ) * ramanujanSineIntegral m (n : ℂ) =
      fourierSineSeries1 (fun k : ℕ ↦ (k.factorial : ℂ)) (m + 1)
        ((2 * Real.pi : ℝ) : ℂ) ((2 * Real.pi : ℝ) : ℂ) (Real.pi * n) := by
    rw [h1, fourierSineSeries1_def]
    congr 1; refine tsum_congr fun k ↦ ?_
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul,
      fourierSineTransform_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [add_sub_cancel_right, Complex.ofReal_sin]
    congr 1
    · congr 2; push_cast; ring
    · congr 1; push_cast; ring
  simpa only [one_mul] using rescale_boseEinstein_sine_series (hbridge.trans h42)

/-- **Equation `(5.3)`**: for $0 < n < 2$, $\mathrm{Re}(m) > -1$, and admissible
Fox--Wright parameters $(\alpha_j, A_j), (\beta_j, B_j)$,
$$\int_0^\infty x^m e^{-2\pi x} \,{}_r\Psi_s\left[\begin{array}{c}(\alpha_j, A_j)_{1,r}\\
  (\beta_j, B_j)_{1,s}\end{array}\middle| e^{-2\pi x}\right] \cos(\pi n x)\,dx =
  \frac{\sqrt{\pi}}{(2\pi)^{m+1}} \sum_{k=0}^\infty
  \frac{\prod_{j=1}^r \Gamma(\alpha_j + k A_j)}{k! \prod_{j=1}^s \Gamma(\beta_j + k B_j)}
  \frac{1}{(k + 1)^{m+1}} \,{}_1\Psi_1\left[\begin{array}{c}(m+1, 2)\\(1/2, 1)\end{array}
  \middle|-\frac{n^2}{16(1 + k)^2}\right].$$ -/
theorem boseEinsteinFoxWrightCosine_eq_foxWright {r s : ℕ} (α : Fin r → ℂ) {A : Fin r → ℝ}
    (β : Fin s → ℂ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {m : ℂ} {n : ℝ} (hm : -1 < m.re) (hn0 : 0 < n) (hn2 : n < 2)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (Complex.genWrightExcess α β + (m + 1)).re)) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ)) *
        Complex.genWright r s α A β B (Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ))) *
        Complex.cos ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ)) =
      ((Real.sqrt Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1)) *
        ∑' k : ℕ, (((∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
            ((k.factorial : ℂ) * ∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))) *
          (1 / ((k : ℂ) + 1) ^ (m + 1)) *
          Complex.genWright 1 1 ![m + 1] ![2] ![1 / 2] ![1]
            (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) := by
  have h43 := fourierCosineFoxWright2_eq_foxWright α β hA hB (η := m + 1)
    (b := ((2 * Real.pi : ℝ) : ℂ)) (c := ((2 * Real.pi : ℝ) : ℂ)) (y := Real.pi * n)
    (mul_pos Real.pi_pos hn0) (by simp only [Complex.ofReal_re]; nlinarith [Real.pi_pos])
    (by simp only [Complex.ofReal_re]; positivity)
    (by simp only [Complex.add_re, Complex.one_re]; linarith) hconv
  have hbridge : (Real.sqrt (2 / Real.pi) : ℂ) *
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ)) *
        Complex.genWright r s α A β B (Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ))) *
        Complex.cos ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ))) =
      fourierCosineFoxWright2 α A β B (m + 1)
        ((2 * Real.pi : ℝ) : ℂ) ((2 * Real.pi : ℝ) : ℂ) (Real.pi * n) := by
    rw [fourierCosineFoxWright2_def, fourierCosineTransform_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [add_sub_cancel_right, Complex.ofReal_cos]
    congr 1
    · congr 2
      · congr 2; push_cast; ring
      · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  exact rescale_boseEinstein_cosine_series (hbridge.trans h43)

/-- **Equation `(5.4)`**: for $0 < n < 2$, $\mathrm{Re}(m) > -2$, and admissible
Fox--Wright parameters $(\alpha_j, A_j), (\beta_j, B_j)$,
$$\int_0^\infty x^m e^{-2\pi x} \,{}_r\Psi_s\left[\begin{array}{c}(\alpha_j, A_j)_{1,r}\\
  (\beta_j, B_j)_{1,s}\end{array}\middle| e^{-2\pi x}\right] \sin(\pi n x)\,dx =
  \frac{\sqrt{\pi}\,n}{4(2\pi)^{m+1}} \sum_{k=0}^\infty
  \frac{\prod_{j=1}^r \Gamma(\alpha_j + k A_j)}{k! \prod_{j=1}^s \Gamma(\beta_j + k B_j)}
  \frac{1}{(k + 1)^{m+2}} \,{}_1\Psi_1\left[\begin{array}{c}(m+2, 2)\\(3/2, 1)\end{array}
  \middle|-\frac{n^2}{16(1 + k)^2}\right].$$ -/
theorem boseEinsteinFoxWrightSine_eq_foxWright {r s : ℕ} (α : Fin r → ℂ) {A : Fin r → ℝ}
    (β : Fin s → ℂ) {B : Fin s → ℝ} (hA : ∀ i, 0 ≤ A i) (hB : ∀ j, 0 ≤ B j)
    {m : ℂ} {n : ℝ} (hm : -2 < m.re) (hn0 : 0 < n) (hn2 : n < 2)
    (hconv : -1 < Complex.genWrightDelta A B ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 < Complex.genWrightRadius A B) ∨
      (Complex.genWrightDelta A B = -1 ∧ 1 ≤ Complex.genWrightRadius A B ∧
        (∀ i, 0 < A i) ∧ (∀ j, 0 < B j) ∧
        1 / 2 < (Complex.genWrightExcess α β + (m + 2)).re)) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ)) *
        Complex.genWright r s α A β B (Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ))) *
        Complex.sin ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ)) =
      ((Real.sqrt Real.pi : ℂ) * (n : ℂ) / (4 * ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1))) *
        ∑' k : ℕ, (((∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
            ((k.factorial : ℂ) * ∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))) *
          (1 / ((k : ℂ) + 1) ^ (m + 2)) *
          Complex.genWright 1 1 ![m + 2] ![2] ![3 / 2] ![1]
            (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) := by
  have hy : 0 < Real.pi * n := mul_pos Real.pi_pos hn0
  have hb : Real.pi * n < ((2 * Real.pi : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]; nlinarith [Real.pi_pos]
  have hc : 0 < ((2 * Real.pi : ℝ) : ℂ).re := by simp only [Complex.ofReal_re]; positivity
  have hη : -1 < (m + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have h44 := fourierSineFoxWright2_eq_foxWright α β hA hB (η := m + 1)
    (b := ((2 * Real.pi : ℝ) : ℂ)) (c := ((2 * Real.pi : ℝ) : ℂ)) (y := Real.pi * n) hy hb hc hη
    (by simpa only [show (m + 1) + 1 = m + 2 by ring] using hconv)
  have hbridge : (Real.sqrt (2 / Real.pi) : ℂ) *
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ)) *
        Complex.genWright r s α A β B (Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ))) *
        Complex.sin ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ))) =
      fourierSineFoxWright2 α A β B (m + 1)
        ((2 * Real.pi : ℝ) : ℂ) ((2 * Real.pi : ℝ) : ℂ) (Real.pi * n) := by
    rw [fourierSineFoxWright2_def, fourierSineTransform_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [add_sub_cancel_right, Complex.ofReal_sin]
    congr 1
    · congr 2
      · congr 2; push_cast; ring
      · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  exact rescale_boseEinstein_sine_series (hbridge.trans h44)

/-- **Equation `(5.5)`**: for $0 < n < 2$, $\mathrm{Re}(m) > -1$, non-pole
denominators $\beta_j \notin -\mathbb{N}$, and $r \le s$ or
$r = s + 1$ with $\mathrm{Re}(\sum \beta_j - \sum \alpha_i + m + 1) > 0$,
$$\int_0^\infty x^m e^{-2\pi x} \,{}_rF_s\left[\begin{array}{c}(\alpha_j)_{1,r}\\
  (\beta_j)_{1,s}\end{array}\middle| e^{-2\pi x}\right] \cos(\pi n x)\,dx =
  \frac{\sqrt{\pi}}{(2\pi)^{m+1}} \sum_{k=0}^\infty
  \frac{\prod_{j=1}^r (\alpha_j)_k}{k! \prod_{j=1}^s (\beta_j)_k}
  \frac{1}{(k + 1)^{m+1}} \,{}_1\Psi_1\left[\begin{array}{c}(m+1, 2)\\(1/2, 1)\end{array}
  \middle|-\frac{n^2}{16(1 + k)^2}\right].$$ -/
theorem boseEinsteinHypergeometricCosine_eq_foxWright {r s : ℕ} (α : Fin r → ℂ) {β : Fin s → ℂ}
    (hβ : ∀ j (l : ℕ), β j ≠ -(l : ℂ)) {m : ℂ} {n : ℝ} (hm : -1 < m.re) (hn0 : 0 < n) (hn2 : n < 2)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < ((∑ j, β j) - (∑ i, α i) + (m + 1)).re)) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ)) *
        Hypergeometric.generalized α β (Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ))) *
        Complex.cos ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ)) =
      ((Real.sqrt Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1)) *
        ∑' k : ℕ, (((∏ i, (ascPochhammer ℂ k).eval (α i)) /
            ((k.factorial : ℂ) * ∏ j, (ascPochhammer ℂ k).eval (β j))) *
          (1 / ((k : ℂ) + 1) ^ (m + 1)) *
          Complex.genWright 1 1 ![m + 1] ![2] ![1 / 2] ![1]
            (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) := by
  have hy : 0 < Real.pi * n := mul_pos Real.pi_pos hn0
  have hb : Real.pi * n < ((2 * Real.pi : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]; nlinarith [Real.pi_pos]
  have hc : 0 < ((2 * Real.pi : ℝ) : ℂ).re := by simp only [Complex.ofReal_re]; positivity
  have hη : 0 < (m + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have h45 := fourierCosineHypergeometric3_eq_foxWright α hβ (η := m + 1)
    (b := ((2 * Real.pi : ℝ) : ℂ)) (c := ((2 * Real.pi : ℝ) : ℂ)) (y := Real.pi * n)
    hy hb hc hη hconv
  have hbridge : (Real.sqrt (2 / Real.pi) : ℂ) *
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ)) *
        Hypergeometric.generalized α β (Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ))) *
        Complex.cos ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ))) =
      fourierCosineHypergeometric3 α β (m + 1)
        ((2 * Real.pi : ℝ) : ℂ) ((2 * Real.pi : ℝ) : ℂ) (Real.pi * n) := by
    rw [fourierCosineHypergeometric3_def, fourierCosineTransform_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [add_sub_cancel_right, Complex.ofReal_cos]
    congr 1
    · congr 2
      · congr 2; push_cast; ring
      · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  exact rescale_boseEinstein_cosine_series (hbridge.trans h45)

/-- **Equation `(5.6)`**: for $0 < n < 2$, $\mathrm{Re}(m) > -2$, non-pole
denominators $\beta_j \notin -\mathbb{N}$, and $r \le s$ or
$r = s + 1$ with $\mathrm{Re}(\sum \beta_j - \sum \alpha_i + m + 2) > 0$,
$$\int_0^\infty x^m e^{-2\pi x} \,{}_rF_s\left[\begin{array}{c}(\alpha_j)_{1,r}\\
  (\beta_j)_{1,s}\end{array}\middle| e^{-2\pi x}\right] \sin(\pi n x)\,dx =
  \frac{\sqrt{\pi}\,n}{4(2\pi)^{m+1}} \sum_{k=0}^\infty
  \frac{\prod_{j=1}^r (\alpha_j)_k}{k! \prod_{j=1}^s (\beta_j)_k}
  \frac{1}{(k + 1)^{m+2}} \,{}_1\Psi_1\left[\begin{array}{c}(m+2, 2)\\(3/2, 1)\end{array}
  \middle|-\frac{n^2}{16(1 + k)^2}\right].$$ -/
theorem boseEinsteinHypergeometricSine_eq_foxWright {r s : ℕ} (α : Fin r → ℂ) {β : Fin s → ℂ}
    (hβ : ∀ j (l : ℕ), β j ≠ -(l : ℂ)) {m : ℂ} {n : ℝ} (hm : -2 < m.re) (hn0 : 0 < n) (hn2 : n < 2)
    (hconv : r ≤ s ∨ (r = s + 1 ∧ 0 < ((∑ j, β j) - (∑ i, α i) + (m + 2)).re)) :
    ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ)) *
        Hypergeometric.generalized α β (Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ))) *
        Complex.sin ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ)) =
      ((Real.sqrt Real.pi : ℂ) * (n : ℂ) / (4 * ((2 * Real.pi : ℝ) : ℂ) ^ (m + 1))) *
        ∑' k : ℕ, (((∏ i, (ascPochhammer ℂ k).eval (α i)) /
            ((k.factorial : ℂ) * ∏ j, (ascPochhammer ℂ k).eval (β j))) *
          (1 / ((k : ℂ) + 1) ^ (m + 2)) *
          Complex.genWright 1 1 ![m + 2] ![2] ![3 / 2] ![1]
            (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) := by
  have hy : 0 < Real.pi * n := mul_pos Real.pi_pos hn0
  have hb : Real.pi * n < ((2 * Real.pi : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]; nlinarith [Real.pi_pos]
  have hc : 0 < ((2 * Real.pi : ℝ) : ℂ).re := by simp only [Complex.ofReal_re]; positivity
  have hη : -1 < (m + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  have h46 := fourierSineHypergeometric3_eq_foxWright α hβ (η := m + 1)
    (b := ((2 * Real.pi : ℝ) : ℂ)) (c := ((2 * Real.pi : ℝ) : ℂ)) (y := Real.pi * n) hy hb hc hη
    (by simpa only [show (m + 1) + 1 = m + 2 by ring] using hconv)
  have hbridge : (Real.sqrt (2 / Real.pi) : ℂ) *
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ m * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ)) *
        Hypergeometric.generalized α β (Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ))) *
        Complex.sin ((Real.pi : ℂ) * (n : ℂ) * (x : ℂ))) =
      fourierSineHypergeometric3 α β (m + 1)
        ((2 * Real.pi : ℝ) : ℂ) ((2 * Real.pi : ℝ) : ℂ) (Real.pi * n) := by
    rw [fourierSineHypergeometric3_def, fourierSineTransform_def]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [add_sub_cancel_right, Complex.ofReal_sin]
    congr 1
    · congr 2
      · congr 2; push_cast; ring
      · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  exact rescale_boseEinstein_sine_series (hbridge.trans h46)

end BoseEinsteinExpansions

/-! ### Part 3: Closed-Form Infinite Fox--Wright Sums `(5.7)`--`(5.8)` and Counterexamples -/

section ClosedFormSums

private lemma tsum_foxWright_two_two_half_one_pos {n : ℝ} (hn0 : 0 < n) (hn2 : n < 2) :
    ∑' k : ℕ, (1 / (1 + (k : ℂ)) ^ 2) *
        Complex.genWright 1 1 ![2] ![2] ![1 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) =
      (Real.sqrt Real.pi : ℂ) *
        (2 / ((Real.pi : ℂ) * (n : ℂ) ^ 2) +
          (Real.pi : ℂ) / (1 - Complex.cosh ((Real.pi : ℂ) * (n : ℂ)))) := by
  have h51 := (ramanujanCosineIntegral_eq_foxWright (m := 1) (by simp) hn0 hn2).2
  have h17a := ramanujanCosineIntegral_one (Complex.ofReal_ne_zero.mpr hn0.ne') (by simp)
  rw [h51] at h17a
  have hsqrt_pi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt_sq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have h2pi_pow : ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) + 1) = 4 * (Real.pi : ℂ) ^ 2 := by
    rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring
  have hsum_eq :
      (∑' k : ℕ, (1 / ((k : ℂ) + 1) ^ ((1 : ℂ) + 1)) *
        Complex.genWright 1 1 ![(1 : ℂ) + 1] ![2] ![1 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) =
      (∑' k : ℕ, (1 / (1 + (k : ℂ)) ^ 2) *
        Complex.genWright 1 1 ![2] ![2] ![1 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) := by
    refine tsum_congr fun k ↦ ?_
    rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, add_comm (k : ℂ) 1]
    rfl
  rw [h2pi_pow, hsum_eq] at h17a
  have hmul := congrArg (fun z : ℂ ↦ (4 * (Real.pi : ℂ) ^ 2 / (Real.sqrt Real.pi : ℂ)) * z) h17a
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [← mul_assoc, div_mul_div_comm, mul_comm (4 * (Real.pi : ℂ) ^ 2),
    div_self (mul_ne_zero hsqrt_pi_ne (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi_ne))),
    one_mul] at hmul
  rw [hmul, ← hsqrt_sq]
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0.ne'
  have hcosh_ne : 1 - Complex.cosh ((Real.pi : ℂ) * (n : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_ne_zero]
    have hsinh_ne : Real.sinh (Real.pi * n) ≠ 0 := by
      rw [Real.sinh_eq]
      intro h0
      have hexp : Real.exp (Real.pi * n) = Real.exp (-(Real.pi * n)) := by linarith
      have hinj := Real.exp_injective hexp
      nlinarith [Real.pi_pos]
    have hsq := Real.cosh_sq_sub_sinh_sq (Real.pi * n)
    have hpos := Real.cosh_pos (Real.pi * n)
    nlinarith [sq_pos_of_ne_zero hsinh_ne]
  field_simp [hsqrt_pi_ne, hn_ne, hcosh_ne]
  ring

/-- **Equation `(5.7)`**: for $0 < |n| < 2$ ($n \ne 0$ and $|n| < 2$),
$$\sum_{k=0}^\infty \frac{1}{(1 + k)^2} \,{}_1\Psi_1\left[\begin{array}{c}(2, 2)\\(1/2, 1)
  \end{array}\middle|-\frac{n^2}{16(1 + k)^2}\right] =
  \sqrt{\pi}\left(\frac{2}{\pi n^2} + \frac{\pi}{1 - \cosh(\pi n)}\right).$$ -/
theorem tsum_foxWright_two_two_half_one {n : ℝ} (hn0 : n ≠ 0) (hn2 : |n| < 2) :
    ∑' k : ℕ, (1 / (1 + (k : ℂ)) ^ 2) *
        Complex.genWright 1 1 ![2] ![2] ![1 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) =
      (Real.sqrt Real.pi : ℂ) *
        (2 / ((Real.pi : ℂ) * (n : ℂ) ^ 2) +
          (Real.pi : ℂ) / (1 - Complex.cosh ((Real.pi : ℂ) * (n : ℂ)))) := by
  rcases lt_or_gt_of_ne hn0 with hn_neg | hn_pos
  · have h := tsum_foxWright_two_two_half_one_pos (neg_pos.mpr hn_neg)
      (by linarith [(abs_lt.mp hn2).1])
    simp only [Complex.ofReal_neg, neg_sq, mul_neg, Complex.cosh_neg] at h
    exact h
  · exact tsum_foxWright_two_two_half_one_pos hn_pos (abs_lt.mp hn2).2

private lemma tsum_foxWright_three_two_three_halves_one_pos {n : ℝ} (hn0 : 0 < n) (hn2 : n < 2) :
    ∑' k : ℕ, (1 / (1 + (k : ℂ)) ^ 3) *
        Complex.genWright 1 1 ![3] ![2] ![3 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) =
      (2 * Complex.I / ((Real.sqrt Real.pi : ℂ) * (n : ℂ))) *
        (deriv Complex.digamma (1 + (1 / 2 : ℂ) * Complex.I * (n : ℂ)) -
          deriv Complex.digamma (1 - (1 / 2 : ℂ) * Complex.I * (n : ℂ))) := by
  have h52 := (ramanujanSineIntegral_eq_foxWright (m := 1) (by norm_num) hn0 hn2).2
  have h17b := ramanujanSineIntegral_one_ofReal n
  rw [h52] at h17b
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_pi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0.ne'
  have hsqrt_sq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have h2pi_pow : ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) + 1) = 4 * (Real.pi : ℂ) ^ 2 := by
    rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring
  have hsum_eq :
      (∑' k : ℕ, (1 / ((k : ℂ) + 1) ^ ((1 : ℂ) + 2)) *
        Complex.genWright 1 1 ![(1 : ℂ) + 2] ![2] ![3 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) =
      (∑' k : ℕ, (1 / (1 + (k : ℂ)) ^ 3) *
        Complex.genWright 1 1 ![3] ![2] ![3 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) := by
    refine tsum_congr fun k ↦ ?_
    rw [show (1 : ℂ) + 2 = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, add_comm (k : ℂ) 1]
    rfl
  rw [h2pi_pow, hsum_eq] at h17b
  have hpref_ne : (Real.sqrt Real.pi : ℂ) * (n : ℂ) / (4 * (4 * (Real.pi : ℂ) ^ 2)) ≠ 0 :=
    div_ne_zero (mul_ne_zero hsqrt_pi_ne hn_ne)
      (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi_ne)))
  have hmul := congrArg (fun z : ℂ ↦
    ((Real.sqrt Real.pi : ℂ) * (n : ℂ) / (4 * (4 * (Real.pi : ℂ) ^ 2)))⁻¹ * z) h17b
  rw [inv_mul_cancel_left₀ hpref_ne] at hmul
  rw [hmul, ← hsqrt_sq,
    show 1 + Complex.I * (n : ℂ) / 2 = 1 + (1 / 2 : ℂ) * Complex.I * (n : ℂ) by ring,
    show 1 - Complex.I * (n : ℂ) / 2 = 1 - (1 / 2 : ℂ) * Complex.I * (n : ℂ) by ring]
  field_simp [hsqrt_pi_ne, hn_ne]
  ring

/-- **Equation `(5.8)`**: for $0 < |n| < 2$ ($n \ne 0$ and $|n| < 2$),
$$\sum_{k=0}^\infty \frac{1}{(1 + k)^3} \,{}_1\Psi_1\left[\begin{array}{c}(3, 2)\\(3/2, 1)
  \end{array}\middle|-\frac{n^2}{16(1 + k)^2}\right] =
  \frac{2 i}{\sqrt{\pi}\,n}
    \bigl(\psi'(1 + \tfrac{1}{2} i n) - \psi'(1 - \tfrac{1}{2} i n)\bigr).$$ -/
theorem tsum_foxWright_three_two_three_halves_one {n : ℝ} (hn0 : n ≠ 0) (hn2 : |n| < 2) :
    ∑' k : ℕ, (1 / (1 + (k : ℂ)) ^ 3) *
        Complex.genWright 1 1 ![3] ![2] ![3 / 2] ![1]
          (-((n : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) =
      (2 * Complex.I / ((Real.sqrt Real.pi : ℂ) * (n : ℂ))) *
        (deriv Complex.digamma (1 + (1 / 2 : ℂ) * Complex.I * (n : ℂ)) -
          deriv Complex.digamma (1 - (1 / 2 : ℂ) * Complex.I * (n : ℂ))) := by
  rcases lt_or_gt_of_ne hn0 with hn_neg | hn_pos
  · have h := tsum_foxWright_three_two_three_halves_one_pos (neg_pos.mpr hn_neg)
      (by linarith [(abs_lt.mp hn2).1])
    simp only [Complex.ofReal_neg, neg_sq, mul_neg] at h
    rw [h, show (1 + -((1 / 2 : ℂ) * Complex.I * (n : ℂ))) =
        1 - (1 / 2 : ℂ) * Complex.I * (n : ℂ) by ring,
      show (1 - -((1 / 2 : ℂ) * Complex.I * (n : ℂ))) =
        1 + (1 / 2 : ℂ) * Complex.I * (n : ℂ) by ring]
    ring
  · exact tsum_foxWright_three_two_three_halves_one_pos hn_pos (abs_lt.mp hn2).2

private lemma ofReal_five_seven_term (k : ℕ) :
    (((1 / ((k : ℝ) + 1) ^ 2) *
        Real.genWright 1 1 ![2] ![2] ![1 / 2] ![1] (-1 / (16 * (1 + (k : ℝ)) ^ 2)) : ℝ) : ℂ) =
      (1 / ((k : ℂ) + 1) ^ ((1 : ℂ) + 1)) *
        Complex.genWright 1 1 ![(1 : ℂ) + 1] ![2] ![1 / 2] ![1]
          (-((1 : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) := by
  rw [Complex.ofReal_mul, Complex.ofReal_genWright 1 1,
    show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    show ![(↑(2 : ℕ) : ℂ)] = (fun i : Fin 1 ↦ ((![2] i : ℝ) : ℂ)) by
      funext i; fin_cases i; norm_num,
    show ![(1 / 2 : ℂ)] = (fun j : Fin 1 ↦ ((![1 / 2] j : ℝ) : ℂ)) by
      funext j; fin_cases j; norm_num,
    show -((1 : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2) =
      ((-1 / (16 * (1 + (k : ℝ)) ^ 2) : ℝ) : ℂ) by push_cast; ring]
  push_cast; ring

/-- Counterexample for `(5.3)`: for $r = s = 0$, $m = 1$, and $n = 1 \in (0, 2)$,
the integral $\int_0^\infty x e^{-2\pi x} \,{}_0\Psi_0[-;- \mid e^{-2\pi x}] \cos(\pi x)\,dx$ is
strictly unequal to the preprint's printed sum omitting $1 / k!$ in the denominator (which equals
$\phi_C(1, 1)$ by `(5.1)`). -/
theorem counterexample_boseEinsteinFoxWrightCosine_missing_factorial :
    let α : Fin 0 → ℂ := ![]; let A : Fin 0 → ℝ := ![]
    let β : Fin 0 → ℂ := ![]; let B : Fin 0 → ℝ := ![]
    0 < (1 : ℝ) ∧ (1 : ℝ) < 2 ∧
      (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (1 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ)) *
          Complex.genWright 0 0 α A β B (Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ))) *
          Complex.cos ((Real.pi : ℂ) * (1 : ℂ) * (x : ℂ))) ≠
        ((Real.sqrt Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) + 1)) *
          ∑' k : ℕ, (((∏ i, Complex.Gamma (α i + (k : ℂ) * (A i : ℂ))) /
              (∏ j, Complex.Gamma (β j + (k : ℂ) * (B j : ℂ)))) *
            (1 / ((k : ℂ) + 1) ^ ((1 : ℂ) + 1)) *
            Complex.genWright 1 1 ![(1 : ℂ) + 1] ![2] ![1 / 2] ![1]
              (-((1 : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) := by
  dsimp only
  refine ⟨zero_lt_one, one_lt_two, fun heq ↦ ?_⟩
  have h51 := ramanujanCosineIntegral_eq_foxWright (m := 1) (n := 1)
    (by simp) zero_lt_one one_lt_two
  have h53 := boseEinsteinFoxWrightCosine_eq_foxWright
    (![] : Fin 0 → ℂ) (A := ![]) (![] : Fin 0 → ℂ) (B := ![])
    (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) (m := 1) (n := 1) (by norm_num)
    zero_lt_one one_lt_two
    (Or.inl (by rw [Complex.genWrightDelta_def]; norm_num))
  simp only [Complex.ofReal_one] at h51 h53
  have hrhs_eq :
      ((Real.sqrt Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) + 1)) *
        ∑' k : ℕ, (((∏ i : Fin 0, Complex.Gamma (![] i + (k : ℂ) * ((![] i : ℝ) : ℂ))) /
            (∏ j : Fin 0, Complex.Gamma (![] j + (k : ℂ) * ((![] j : ℝ) : ℂ)))) *
          (1 / ((k : ℂ) + 1) ^ ((1 : ℂ) + 1)) *
          Complex.genWright 1 1 ![(1 : ℂ) + 1] ![2] ![1 / 2] ![1]
            (-((1 : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) =
      ramanujanCosineIntegral 1 1 := by
    rw [h51.2]; congr 1; refine tsum_congr fun k ↦ ?_
    simp only [Fin.prod_univ_zero, div_one, one_mul]
  rw [hrhs_eq, h53, h51.2] at heq
  let a : ℕ → ℝ := fun k ↦
    (1 / ((k : ℝ) + 1) ^ 2) *
      Real.genWright 1 1 ![2] ![2] ![1 / 2] ![1] (-1 / (16 * (1 + (k : ℝ)) ^ 2))
  have ha_pos : ∀ k : ℕ, 0 < a k := fun k ↦ by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hint_k :
        (Real.sqrt Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) + 1) * (a k : ℂ) =
        ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (1 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ) * (1 + (k : ℂ))) *
            Complex.cos ((Real.pi : ℂ) * (1 : ℂ) * (x : ℂ)) := by
      have h41_k := (fourierCosineSeries1_eq_foxWright
        (Θ := fun j : ℕ ↦ if j = k then (k.factorial : ℂ) else 0) (η := (1 : ℂ) + 1)
        (b := ((2 * Real.pi : ℝ) : ℂ)) (c := ((2 * Real.pi : ℝ) : ℂ)) (y := Real.pi * 1)
        (by positivity) (by simp only [Complex.ofReal_re]; nlinarith [Real.pi_pos])
        (by simp only [Complex.ofReal_re]; positivity) (by norm_num)
        (summable_of_ne_finset_zero (s := {k}) fun j hj ↦ by
          simp [Finset.mem_singleton.not.mp hj]))
      rw [fourierCosineSeries1_def, tsum_eq_single k (fun j hj ↦ by simp [hj]),
        tsum_eq_single k (fun j hj ↦ by simp [hj])] at h41_k
      simp only [↓reduceIte] at h41_k
      have hres := rescale_boseEinstein_cosine_series (m := 1) (n := 1)
        (c := fun j ↦ if j = k then (k.factorial : ℂ) / (k.factorial : ℂ) else 0)
        (I := ∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (1 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ) * (1 + (k : ℂ))) *
            Complex.cos ((Real.pi : ℂ) * (1 : ℂ) * (x : ℂ)))
        (by
          have hcongr :
              (∫ x in Set.Ioi (0 : ℝ),
                (x : ℂ) ^ (1 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ) * (1 + (k : ℂ))) *
                  Complex.cos ((Real.pi : ℂ) * (1 : ℂ) * (x : ℂ))) =
              ∫ x in Set.Ioi (0 : ℝ),
                (x : ℂ) ^ (((1 : ℂ) + 1) - 1) *
                  Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) + (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) *
                    (x : ℂ)) *
                  (Real.cos (Real.pi * 1 * x) : ℂ) := by
            refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
            rw [show (1 : ℂ) + 1 - 1 = 1 by norm_num, Complex.ofReal_cos]
            congr 1
            · congr 2; push_cast; ring
            · congr 1; push_cast; ring
          rw [tsum_eq_single k (fun j hj ↦ by simp [hj]), hcongr]
          simp only [↓reduceIte]
          rw [fourierCosineTransform_def] at h41_k
          rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))] at h41_k ⊢
          simpa only [one_mul] using h41_k)
      rw [tsum_eq_single k (fun j hj ↦ by simp [hj])] at hres
      simp only [↓reduceIte] at hres
      rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul] at hres
      rw [ofReal_five_seven_term]; exact hres.symm
    have hcos_eval :
        (∫ x in Set.Ioi (0 : ℝ),
          (x : ℂ) ^ (1 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ) * (1 + (k : ℂ))) *
            Complex.cos ((Real.pi : ℂ) * (1 : ℂ) * (x : ℂ))) =
        ((((2 * Real.pi * ((k : ℝ) + 1)) ^ 2 + Real.pi ^ 2)⁻¹ *
          Real.cos (2 * Real.arctan (Real.pi / (2 * Real.pi * ((k : ℝ) + 1)))) : ℝ) : ℂ) := by
      have ha_re : 0 < ((2 * Real.pi * ((k : ℝ) + 1) : ℝ) : ℂ).re := by
        simp only [Complex.ofReal_re]; positivity
      have hfc := fourierCosineTransform_cpow_mul_exp (η := 2)
        (a := ((2 * Real.pi * ((k : ℝ) + 1) : ℝ) : ℂ)) (y := Real.pi) ha_re (by norm_num)
      rw [fourierCosineTransform_def] at hfc
      have hcongr :
          (∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) ^ (1 : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * (x : ℂ) * (1 + (k : ℂ))) *
              Complex.cos ((Real.pi : ℂ) * (1 : ℂ) * (x : ℂ))) =
          ∫ x in Set.Ioi (0 : ℝ),
            (x : ℂ) ^ ((2 : ℂ) - 1) *
              Complex.exp (-((2 * Real.pi * ((k : ℝ) + 1) : ℝ) : ℂ) * (x : ℂ)) *
              (Real.cos (Real.pi * x) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
        rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.ofReal_cos]
        congr 1
        · congr 2; push_cast; ring
        · congr 1; push_cast; ring
      have hG2 : Complex.Gamma 2 = 1 := by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero,
          Complex.Gamma_one, mul_one]
      rw [hcongr, hfc, hG2, one_mul, show -(2 : ℂ) / 2 = -1 by ring,
        Complex.cpow_neg_one, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
        ← Complex.ofReal_inv, ← Complex.ofReal_div, ← Complex.ofReal_arctan,
        show (2 : ℂ) * ((Real.arctan (Real.pi / (2 * Real.pi * ((k : ℝ) + 1))) : ℝ) : ℂ) =
          ((2 * Real.arctan (Real.pi / (2 * Real.pi * ((k : ℝ) + 1))) : ℝ) : ℂ) by
          push_cast; ring,
        ← Complex.ofReal_cos, Complex.ofReal_mul]
    rw [hcos_eval, show ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) + 1) = ((4 * Real.pi ^ 2 : ℝ) : ℂ) by
      rw [show (1 : ℂ) + 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; ring,
      ← Complex.ofReal_div, ← Complex.ofReal_mul] at hint_k
    have hreal := Complex.ofReal_injective hint_k
    have hrat_lt : Real.pi / (2 * Real.pi * ((k : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith [Real.pi_pos]
    have hcos_pos : 0 < Real.cos (2 * Real.arctan (Real.pi / (2 * Real.pi * ((k : ℝ) + 1)))) := by
      set u : ℝ := Real.pi / (2 * Real.pi * ((k : ℝ) + 1))
      have hu0 : 0 < u := by positivity
      rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + u ^ 2)]
      have hden : 0 < 1 + u ^ 2 := by positivity
      rw [show 2 * (1 / (1 + u ^ 2)) - 1 = (1 - u ^ 2) / (1 + u ^ 2) by field_simp [hden.ne']; ring]
      exact div_pos (by nlinarith) hden
    have hprod_pos : 0 < ((2 * Real.pi * ((k : ℝ) + 1)) ^ 2 + Real.pi ^ 2)⁻¹ *
        Real.cos (2 * Real.arctan (Real.pi / (2 * Real.pi * ((k : ℝ) + 1)))) :=
      mul_pos (inv_pos.mpr (by positivity)) hcos_pos
    rw [← hreal] at hprod_pos
    exact pos_of_mul_pos_right hprod_pos (by positivity)
  have hsum_a : Summable a := by
    have hΔ : Complex.genWrightDelta (![2] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) = -1 := by
      rw [Complex.genWrightDelta_def, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [Matrix.cons_val_zero]; norm_num
    have hρ : (1 / 16 : ℝ) < Complex.genWrightRadius (![2] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) := by
      rw [Complex.genWrightRadius_def, Fin.prod_univ_one, Fin.prod_univ_one]
      simp only [Matrix.cons_val_zero, Real.rpow_one, mul_one, Real.rpow_neg zero_le_two]
      norm_num
    have h16_norm : ‖(1 / 16 : ℂ)‖ = 1 / 16 := by
      rw [show (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num)]
    have hsum_maj : Summable fun ℓ : ℕ ↦
        ‖Complex.genWrightTerm ![2] ![2] ![1 / 2] ![1] (1 / 16 : ℂ) ℓ‖ :=
      Complex.summable_norm_genWrightTerm_of_delta_eq_neg_one ![2] ![1 / 2]
        (fun i ↦ by fin_cases i; norm_num) (fun j ↦ by fin_cases j; norm_num) hΔ
        (by rw [h16_norm]; exact hρ)
    let C : ℝ := ∑' ℓ : ℕ, ‖Complex.genWrightTerm ![2] ![2] ![1 / 2] ![1] (1 / 16 : ℂ) ℓ‖
    have hC_nonneg : 0 ≤ C := tsum_nonneg fun _ ↦ norm_nonneg _
    have hs_inv : Summable fun k : ℕ ↦ C * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have h0 := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
      exact (h0.congr fun k ↦ by rw [abs_of_pos (by positivity), Real.rpow_two]).mul_left C
    refine hs_inv.of_nonneg_of_le (fun k ↦ (ha_pos k).le) fun k ↦ ?_
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hfw_le :
        Real.genWright 1 1 ![2] ![2] ![1 / 2] ![1] (-1 / (16 * (1 + (k : ℝ)) ^ 2)) ≤ C := by
      have hre_eq :
          Real.genWright 1 1 ![2] ![2] ![1 / 2] ![1] (-1 / (16 * (1 + (k : ℝ)) ^ 2)) =
          (Complex.genWright 1 1 (fun i ↦ ((![2] i : ℝ) : ℂ)) ![2]
            (fun j ↦ ((![1 / 2] j : ℝ) : ℂ)) ![1]
            ((-1 / (16 * (1 + (k : ℝ)) ^ 2) : ℝ) : ℂ)).re := by
        rw [← Complex.ofReal_genWright 1 1, Complex.ofReal_re]
      rw [hre_eq]
      refine le_trans (Complex.re_le_norm _) ?_
      rw [show (fun i : Fin 1 ↦ ((![2] i : ℝ) : ℂ)) = ![(2 : ℂ)] by funext i; fin_cases i; norm_num,
        show (fun j : Fin 1 ↦ ((![1 / 2] j : ℝ) : ℂ)) = ![(1 / 2 : ℂ)] by
          funext j; fin_cases j; norm_num]
      let w : ℂ := ((-1 / (16 * (1 + (k : ℝ)) ^ 2) : ℝ) : ℂ)
      have hw : ‖w‖ ≤ 1 / 16 := by
        dsimp only [w]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_one,
          abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
      have hsum_w : Summable fun ℓ : ℕ ↦
          ‖Complex.genWrightTerm ![2] ![2] ![1 / 2] ![1] w ℓ‖ :=
        Complex.summable_norm_genWrightTerm_of_delta_eq_neg_one ![2] ![1 / 2]
          (fun i ↦ by fin_cases i; norm_num) (fun j ↦ by fin_cases j; norm_num) hΔ
          (hw.trans_lt hρ)
      rw [Complex.genWright_eq_tsum_genWrightTerm]
      refine (norm_tsum_le_tsum_norm hsum_w).trans (hsum_w.tsum_le_tsum (fun ℓ ↦ ?_) hsum_maj)
      simp_rw [Complex.genWrightTerm_def, norm_mul, norm_div, norm_pow, h16_norm]
      gcongr
    dsimp only [a]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hfw_le (by positivity)
  have hsum_div : Summable fun k : ℕ ↦ a k / (k.factorial : ℝ) :=
    hsum_a.of_nonneg_of_le (fun k ↦ div_nonneg (ha_pos k).le (Nat.cast_nonneg _)) fun k ↦
      div_le_self (ha_pos k).le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hlt : (∑' k : ℕ, a k / (k.factorial : ℝ)) < ∑' k : ℕ, a k :=
    hsum_div.tsum_lt_tsum (i := 2)
      (fun k ↦ div_le_self (ha_pos k).le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (div_lt_self (ha_pos 2) (by norm_num)) hsum_a
  have hpref_ne : (Real.sqrt Real.pi : ℂ) / ((2 * Real.pi : ℝ) : ℂ) ^ ((1 : ℂ) + 1) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne')
      (cpow_ne_zero_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) _)
  have hseries_eq := mul_left_cancel₀ hpref_ne heq
  have hcast_eq : ((∑' k : ℕ, a k / (k.factorial : ℝ) : ℝ) : ℂ) = ((∑' k : ℕ, a k : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, Complex.ofReal_tsum]
    calc (∑' k : ℕ, ((a k / (k.factorial : ℝ) : ℝ) : ℂ))
        = ∑' k : ℕ, (((∏ i : Fin 0, Complex.Gamma (![] i + (k : ℂ) * ((![] i : ℝ) : ℂ))) /
              ((k.factorial : ℂ) *
                ∏ j : Fin 0, Complex.Gamma (![] j + (k : ℂ) * ((![] j : ℝ) : ℂ)))) *
            (1 / ((k : ℂ) + 1) ^ ((1 : ℂ) + 1)) *
            Complex.genWright 1 1 ![(1 : ℂ) + 1] ![2] ![1 / 2] ![1]
              (-((1 : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2))) := by
          refine congrArg (tsum ·) (funext fun k ↦ ?_)
          dsimp only [a]
          rw [Complex.ofReal_div, Complex.ofReal_natCast, ofReal_five_seven_term]
          simp only [Fin.prod_univ_zero]
          ring
      _ = ∑' k : ℕ, (1 / ((k : ℂ) + 1) ^ ((1 : ℂ) + 1)) *
            Complex.genWright 1 1 ![(1 : ℂ) + 1] ![2] ![1 / 2] ![1]
              (-((1 : ℂ) ^ 2) / (16 * (1 + (k : ℂ)) ^ 2)) := hseries_eq
      _ = ∑' k : ℕ, ((a k : ℝ) : ℂ) :=
          congrArg (tsum ·) (funext fun k ↦ (ofReal_five_seven_term k).symm)
  exact hlt.ne (Complex.ofReal_injective hcast_eq)

private lemma not_summable_of_norm_mono {f : ℕ → ℂ} (hf0 : 0 < ‖f 0‖)
    (hstep : ∀ ℓ : ℕ, ‖f ℓ‖ ≤ ‖f (ℓ + 1)‖) : ¬ Summable f := by
  intro hs
  have htend : Tendsto (fun ℓ ↦ ‖f ℓ‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  have hge : ∀ ℓ : ℕ, ‖f 0‖ ≤ ‖f ℓ‖ := fun ℓ ↦ by
    induction ℓ with
    | zero => exact le_rfl
    | succ ℓ ih => exact ih.trans (hstep ℓ)
  exact not_le_of_gt hf0 (ge_of_tendsto' htend hge)

private lemma not_summable_foxWrightTerm_two_one_at_neg_nine_sixteenths {a₁ b₁ : ℝ}
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hbound : ∀ ℓ : ℕ, ((ℓ : ℝ) + b₁) * ((ℓ : ℝ) + 1) ≤
      (a₁ + 2 * (ℓ : ℝ) + 1) * (a₁ + 2 * (ℓ : ℝ)) * (9 / 16)) :
    ¬ Summable fun ℓ : ℕ ↦
      Complex.genWrightTerm ![(a₁ : ℂ)] ![2] ![(b₁ : ℂ)] ![1] (-((3 : ℂ) ^ 2) / 16) ℓ := by
  refine not_summable_of_norm_mono ?_ ?_
  · rw [Complex.genWrightTerm_def, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Nat.cast_zero, mul_zero, add_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one, norm_div]
    exact div_pos (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using ha₁)))
      (norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos (by simpa using hb₁)))
  · intro ℓ
    have hw : ‖-((3 : ℂ) ^ 2) / 16‖ = 9 / 16 := by
      rw [show -((3 : ℂ) ^ 2) / 16 = ((-9 / 16 : ℝ) : ℂ) by push_cast; norm_num,
        Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [Complex.genWrightTerm_def, Complex.genWrightTerm_def, Fin.prod_univ_one,
      Fin.prod_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
    simp only [Matrix.cons_val_zero, Complex.ofReal_ofNat, Complex.ofReal_one, one_mul,
      Nat.cast_add, Nat.cast_one, norm_div, norm_mul, norm_pow, hw]
    have hg1 : (a₁ : ℂ) + 2 * ((ℓ : ℂ) + 1) = ((a₁ : ℂ) + 2 * (ℓ : ℂ) + 1) + 1 := by ring
    have hg1_ne1 : (a₁ : ℂ) + 2 * (ℓ : ℂ) + 1 ≠ 0 := by
      have hre : ((a₁ : ℂ) + 2 * (ℓ : ℂ) + 1).re = a₁ + 2 * (ℓ : ℝ) + 1 := by simp
      intro h0; rw [h0, Complex.zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    have hg1_ne2 : (a₁ : ℂ) + 2 * (ℓ : ℂ) ≠ 0 := by
      have hre : ((a₁ : ℂ) + 2 * (ℓ : ℂ)).re = a₁ + 2 * (ℓ : ℝ) := by simp
      intro h0; rw [h0, Complex.zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    have hg2 : (b₁ : ℂ) + ((ℓ : ℂ) + 1) = ((b₁ : ℂ) + (ℓ : ℂ)) + 1 := by ring
    have hg2_ne : (b₁ : ℂ) + (ℓ : ℂ) ≠ 0 := by
      have hre : ((b₁ : ℂ) + (ℓ : ℂ)).re = b₁ + (ℓ : ℝ) := by simp
      intro h0; rw [h0, Complex.zero_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) ℓ]
    rw [hg1, Complex.Gamma_add_one _ hg1_ne1, Complex.Gamma_add_one _ hg1_ne2,
      hg2, Complex.Gamma_add_one _ hg2_ne, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    have hn1 : ‖(a₁ : ℂ) + 2 * (ℓ : ℂ) + 1‖ = a₁ + 2 * (ℓ : ℝ) + 1 := by
      rw [show (a₁ : ℂ) + 2 * (ℓ : ℂ) + 1 = ((a₁ + 2 * (ℓ : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hn2 : ‖(a₁ : ℂ) + 2 * (ℓ : ℂ)‖ = a₁ + 2 * (ℓ : ℝ) := by
      rw [show (a₁ : ℂ) + 2 * (ℓ : ℂ) = ((a₁ + 2 * (ℓ : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hd1 : ‖(b₁ : ℂ) + (ℓ : ℂ)‖ = (ℓ : ℝ) + b₁ := by
      rw [show (b₁ : ℂ) + (ℓ : ℂ) = (((ℓ : ℝ) + b₁ : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hd2 : ‖((ℓ : ℂ) + 1)‖ = (ℓ : ℝ) + 1 := by
      rw [show (ℓ : ℂ) + 1 = (((ℓ : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, hn1, hn2, hd1, hd2, Complex.norm_natCast]
    have hG1 : 0 ≤ ‖Complex.Gamma ((a₁ : ℂ) + 2 * (ℓ : ℂ))‖ := norm_nonneg _
    have hG2 : 0 < ‖Complex.Gamma ((b₁ : ℂ) + (ℓ : ℂ))‖ :=
      norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos
        (by simp; linarith [Nat.cast_nonneg (α := ℝ) ℓ]))
    have hfac : (0 : ℝ) < (ℓ.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ℓ)
    have hwp : (0 : ℝ) ≤ (9 / 16 : ℝ) ^ ℓ := by positivity
    have hratio : 1 ≤ ((a₁ + 2 * (ℓ : ℝ) + 1) * (a₁ + 2 * (ℓ : ℝ)) * (9 / 16)) /
        (((ℓ : ℝ) + b₁) * ((ℓ : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact hbound ℓ
    have hrew : (a₁ + 2 * (ℓ : ℝ) + 1) * ((a₁ + 2 * (ℓ : ℝ)) *
          ‖Complex.Gamma ((a₁ : ℂ) + 2 * (ℓ : ℂ))‖) /
        (((ℓ : ℝ) + b₁) * ‖Complex.Gamma ((b₁ : ℂ) + (ℓ : ℂ))‖) *
        ((9 / 16 : ℝ) ^ ℓ * (9 / 16) / (((ℓ : ℝ) + 1) * (ℓ.factorial : ℝ))) =
        (‖Complex.Gamma ((a₁ : ℂ) + 2 * (ℓ : ℂ))‖ /
          ‖Complex.Gamma ((b₁ : ℂ) + (ℓ : ℂ))‖ *
          ((9 / 16 : ℝ) ^ ℓ / (ℓ.factorial : ℝ))) *
          (((a₁ + 2 * (ℓ : ℝ) + 1) * (a₁ + 2 * (ℓ : ℝ)) * (9 / 16)) /
            (((ℓ : ℝ) + b₁) * ((ℓ : ℝ) + 1))) := by
      field_simp [hG2.ne', hfac.ne']
    rw [hrew]
    exact le_mul_of_one_le_right (by positivity) hratio

/-- Divergence witness for `(5.7)` at $n = 3$ ($|n| > 2$): the $k = 0$
Fox--Wright series ${}_1\Psi_1[(2, 2); (1/2, 1) \mid -9/16]$ has strictly increasing term norms
and therefore diverges, refuting the prose remark *"where $n$ is free to be chosen"* on line 332. -/
theorem not_summable_foxWrightTerm_five_seven_at_three :
    ¬ Summable fun ℓ : ℕ ↦
      Complex.genWrightTerm ![2] ![2] ![1 / 2] ![1] (-((3 : ℂ) ^ 2) / 16) ℓ := by
  simpa using not_summable_foxWrightTerm_two_one_at_neg_nine_sixteenths (a₁ := 2) (b₁ := 1 / 2)
    (by norm_num) (by norm_num) fun ℓ ↦ by
      have hk : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      nlinarith

/-- Divergence witness for `(5.8)` at $n = 3$ ($|n| > 2$): the $k = 0$
Fox--Wright series ${}_1\Psi_1[(3, 2); (3/2, 1) \mid -9/16]$ has strictly increasing term norms
and therefore diverges, refuting the prose remark *"where $n$ is free to be chosen"* on line 332. -/
theorem not_summable_foxWrightTerm_five_eight_at_three :
    ¬ Summable fun ℓ : ℕ ↦
      Complex.genWrightTerm ![3] ![2] ![3 / 2] ![1] (-((3 : ℂ) ^ 2) / 16) ℓ := by
  simpa using not_summable_foxWrightTerm_two_one_at_neg_nine_sixteenths (a₁ := 3) (b₁ := 3 / 2)
    (by norm_num) (by norm_num) fun ℓ ↦ by
      have hk : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
      nlinarith

end ClosedFormSums

end Papers.arxiv_2205_03161

end
