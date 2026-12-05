module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.RingTheory.Binomial

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import PaperLib.NumberTheory.SelbergDelange.HankelContour
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Contour Integral Estimates, Saddle-Point Arc Bounds, and Uniform Multichoose Asymptotics

This module formalizes, under standard Lean axioms, the complex-analytic contour integral
estimates, circular saddle-point arc bounds, Gaussian second-moment evaluation, and uniform complex
multichoose / Darboux convolution estimates used in the Selberg–Delange moment asymptotics and
small- and large-factor theorems over $\mathbb{F}_q[t]$ in Arghya Datta's `arXiv:2206.12743`:

1. **Clockwise Hankel contour integral of $w^z / (1 - w / n)^{n + 1}$**: branch-cut and unit-circle
   integrands (`clockwiseHankelUpperIntegrand`, `clockwiseHankelCircleIntegrand`,
   `clockwiseHankelLowerIntegrand`), total integral `clockwiseHankelPowIntegral`, exact branch-jump
   sine representation `clockwiseHankelPowIntegral_eq_sin_add_circle`, and uniform
   $O_{\delta, A}(1 / n)$ convergence to $-1 / \Gamma(-z)$ on $\|z\| \le A$ as $n \to \infty$
   (`exists_norm_clockwiseHankelPowIntegral_sub_neg_inv_Gamma_le`).
2. **Trigonometric and circular chord bounds**: $\cos t - 1 \le -t^2 / 5$ on $[-\pi, \pi]$ and
   $\|1 - e^{i t}\|^2 \le t^2$ (`cos_sub_one_le_neg_sq_div_five`, `norm_one_sub_exp_I_mul_sq_le`,
   `cos_sub_one_le_and_norm_one_sub_exp_I_mul_sq_le`).
3. **Cauchy circle arc estimates and monomial-power evaluations**: parametrization norm inequality
   `norm_circleIntegral_zero_le_arcIntegral`, exact Cauchy derivative evaluation
   `two_pi_I_inv_mul_circleIntegral_cpow_div_pow`, and the $O(r / \sqrt{r \log n})$ circular arc
   estimate `exists_circleArcIntegral_norm_cpow_sub_le` for $n \ge 2$ and $r > 0$.
4. **Gaussian second moment**: exact formula `integral_sq_mul_exp_neg_mul_sq` for $b > 0$ and
   uniform $O(k^{-3/2})$ estimate `exists_integral_sq_mul_exp_neg_le` for $k \ge 1$.
5. **Uniform complex multichoose and Darboux convolution bounds**: uniform $O(n^{\mathrm{Re}(z)-2})$
   remainder `exists_norm_multichoose_sub_cpow_mul_inv_Gamma_le` on closed disks (valid across all
   nonpositive integers), uniform $O(n^{\mathrm{Re}(z)-1})$ bound `exists_norm_multichoose_le`, and
   the Darboux Cauchy-convolution bound `exists_norm_sum_multichoose_sub_one_mul_le`.

## Main declarations

- `clockwiseHankelUpperIntegrand`, `clockwiseHankelCircleIntegrand`,
  `clockwiseHankelLowerIntegrand`, `clockwiseHankelPowIntegral`:
  clockwise Hankel contour integrands and truncated integral around $(-\infty, 0]$.
- `clockwiseHankelPowIntegral_eq_sin_add_circle`,
  `exists_norm_clockwiseHankelPowIntegral_sub_neg_inv_Gamma_le`:
  sine-jump representation and uniform $O_{\delta, A}(1 / n)$ asymptotic to $-(\Gamma(-z))^{-1}$.
- `cos_sub_one_le_neg_sq_div_five`, `norm_one_sub_exp_I_mul_sq_le`,
  `cos_sub_one_le_and_norm_one_sub_exp_I_mul_sq_le`:
  quadratic cosine upper bound on $[-\pi, \pi]$ and unit-circle chord bound.
- `norm_circleIntegral_zero_le_arcIntegral`, `two_pi_I_inv_mul_circleIntegral_cpow_div_pow`,
  `exists_circleArcIntegral_norm_cpow_sub_le`:
  circle-to-arc norm inequality, exact Cauchy evaluation of $(2\pi i)^{-1} \oint n^z / z^{k+1}\,dz$,
  and $O(r / \sqrt{r \log n})$ saddle-point arc bound.
- `integral_sq_mul_exp_neg_mul_sq`, `exists_integral_sq_mul_exp_neg_le`:
  exact second Gaussian moment $(\sqrt{\pi} / 2) b^{-3/2}$ and $O(k^{-3/2})$ bound.
- `exists_norm_multichoose_sub_cpow_mul_inv_Gamma_le`, `exists_norm_multichoose_le`,
  `exists_norm_sum_multichoose_sub_one_mul_le`:
  uniform complex multichoose asymptotics on closed disks and Darboux Cauchy-convolution bound.

## Source correspondence

- `main-6.tex` (`arXiv:2206.12743`), Figure `\label{A}` and Lemma
  `\label{l3}`: `clockwiseHankelUpperIntegrand`, `clockwiseHankelCircleIntegrand`,
  `clockwiseHankelLowerIntegrand`, `clockwiseHankelPowIntegral`,
  `clockwiseHankelPowIntegral_eq_sin_add_circle`,
  `exists_norm_clockwiseHankelPowIntegral_sub_neg_inv_Gamma_le`.
- `main-6.tex`, Subsection 2.1 and
  Appendix `\label{lf}`: `exists_norm_multichoose_sub_cpow_mul_inv_Gamma_le`,
  `exists_norm_multichoose_le`, `exists_norm_sum_multichoose_sub_one_mul_le`.
- `main-6.tex`, Lemma `\label{l15}` (Section 3 & Appendix
  `\label{le}`): `cos_sub_one_le_neg_sq_div_five`, `norm_one_sub_exp_I_mul_sq_le`,
  `cos_sub_one_le_and_norm_one_sub_exp_I_mul_sq_le`.
- `main-6.tex`, Lemma `\label{l16}` and Equations `\label{l59}`–(3.3)
  (Section 3 & Appendix `\label{le}`): `norm_circleIntegral_zero_le_arcIntegral`,
  `two_pi_I_inv_mul_circleIntegral_cpow_div_pow`, `exists_circleArcIntegral_norm_cpow_sub_le`.
- `main-6.tex`, Lemma `\label{l17}` (Section 3 & Appendix
  `\label{le}`): `integral_sq_mul_exp_neg_mul_sq`, `exists_integral_sq_mul_exp_neg_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology Interval

namespace Papers.arxiv_2206_12743

/-! ### Clockwise Hankel contour integrands, branch-jump formula, and $O(1 / n)$ Gamma limit -/

section Hankel

open Complex

/-- Upper-lip integrand $t^z e^{i \pi z} / (1 + t / n)^{n + 1}$ along $w = t e^{i\pi}$ traversed
clockwise from $t = n\delta$ to $t = 1$ ($dw = -dt$). -/
noncomputable def clockwiseHankelUpperIntegrand (n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  ((t : ℂ) ^ z * exp (I * π * z)) / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1)

/-- Clockwise unit-circle integrand $-i e^{i(1 + z)\theta} / (1 - e^{i\theta} / n)^{n + 1}$ for
$w = e^{i\theta}$ traversed from $\theta = \pi$ down to $\theta = -\pi$. -/
noncomputable def clockwiseHankelCircleIntegrand (n : ℕ) (z : ℂ) (θ : ℝ) : ℂ :=
  -(I * exp (I * (1 + z) * θ) / (1 - exp (I * θ) / (n : ℂ)) ^ (n + 1))

/-- Lower-lip integrand $-(t^z e^{-i \pi z} / (1 + t / n)^{n + 1})$ along $w = t e^{-i\pi}$
traversed clockwise from $t = 1$ to $t = n\delta$ ($dw = -dt$). -/
noncomputable def clockwiseHankelLowerIntegrand (n : ℕ) (z : ℂ) (t : ℝ) : ℂ :=
  -(((t : ℂ) ^ z * exp (-(I * π * z))) / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1))

/-- Clockwise truncated Hankel contour integral
$\frac{1}{2\pi i} \int_{\mathcal{H}} w^z (1 - w / n)^{-(n + 1)}\,dw$ of unit loop radius extending
along $(-\infty, -1]$ to $-n\delta$. -/
noncomputable def clockwiseHankelPowIntegral (δ : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ((∫ t in (1 : ℝ)..((n : ℝ) * δ), clockwiseHankelUpperIntegrand n z t) +
    (∫ θ in -π..π, clockwiseHankelCircleIntegrand n z θ) +
    (∫ t in (1 : ℝ)..((n : ℝ) * δ), clockwiseHankelLowerIntegrand n z t))

/-- Explicit formula for `clockwiseHankelUpperIntegrand`. -/
lemma clockwiseHankelUpperIntegrand_def (n : ℕ) (z : ℂ) (t : ℝ) :
    clockwiseHankelUpperIntegrand n z t =
      ((t : ℂ) ^ z * exp (I * π * z)) / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1) := by rfl

/-- Explicit formula for `clockwiseHankelCircleIntegrand`. -/
lemma clockwiseHankelCircleIntegrand_def (n : ℕ) (z : ℂ) (θ : ℝ) :
    clockwiseHankelCircleIntegrand n z θ =
      -(I * exp (I * (1 + z) * θ) / (1 - exp (I * θ) / (n : ℂ)) ^ (n + 1)) := by rfl

/-- Explicit formula for `clockwiseHankelLowerIntegrand`. -/
lemma clockwiseHankelLowerIntegrand_def (n : ℕ) (z : ℂ) (t : ℝ) :
    clockwiseHankelLowerIntegrand n z t =
      -(((t : ℂ) ^ z * exp (-(I * π * z))) / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1)) := by rfl

/-- Explicit formula for `clockwiseHankelPowIntegral`. -/
lemma clockwiseHankelPowIntegral_def (δ : ℝ) (n : ℕ) (z : ℂ) :
    clockwiseHankelPowIntegral δ n z =
      (2 * π * I)⁻¹ * ((∫ t in (1 : ℝ)..((n : ℝ) * δ), clockwiseHankelUpperIntegrand n z t) +
        (∫ θ in -π..π, clockwiseHankelCircleIntegrand n z θ) +
        (∫ t in (1 : ℝ)..((n : ℝ) * δ), clockwiseHankelLowerIntegrand n z t)) := by rfl

@[simp, grind =]
lemma clockwiseHankelUpperIntegrand_zero_right (n : ℕ) (t : ℝ) :
    clockwiseHankelUpperIntegrand n 0 t = ((1 + (t : ℂ) / (n : ℂ)) ^ (n + 1))⁻¹ := by
  simp [clockwiseHankelUpperIntegrand]

@[simp, grind =]
lemma clockwiseHankelLowerIntegrand_zero_right (n : ℕ) (t : ℝ) :
    clockwiseHankelLowerIntegrand n 0 t = -(((1 + (t : ℂ) / (n : ℂ)) ^ (n + 1))⁻¹) := by
  simp [clockwiseHankelLowerIntegrand]

@[simp, grind =]
lemma clockwiseHankelCircleIntegrand_zero_right (n : ℕ) (z : ℂ) :
    clockwiseHankelCircleIntegrand n z 0 = -(I / (1 - ((n : ℂ))⁻¹) ^ (n + 1)) := by
  simp [clockwiseHankelCircleIntegrand, div_eq_mul_inv]

private lemma exp_I_mul_sub_exp_neg_I_mul' (w : ℂ) :
    exp (I * w) - exp (-(I * w)) = 2 * I * sin w := by
  rw [Complex.sin, show -w * I = -(I * w) by ring, show w * I = I * w by ring]
  linear_combination -(exp (-(I * w)) - exp (I * w)) * I_mul_I

private lemma clockwiseHankelUpper_add_lower (n : ℕ) (z : ℂ) (t : ℝ) :
    clockwiseHankelUpperIntegrand n z t + clockwiseHankelLowerIntegrand n z t =
      2 * I * sin (π * z) * ((t : ℂ) ^ z / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1)) := by
  rw [clockwiseHankelUpperIntegrand, clockwiseHankelLowerIntegrand, ← sub_eq_add_neg, ← sub_div,
    ← mul_sub, mul_assoc I, exp_I_mul_sub_exp_neg_I_mul']
  ring

private lemma continuousOn_cpow_div_one_add_pow {M : ℝ} {n : ℕ} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (z : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ z / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1))
      (Set.uIcc 1 M) := by
  rw [Set.uIcc_of_le hM]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ((continuous_ofReal.continuousOn (s := Set.Icc 1 M)).cpow_const fun t ht ↦
    ofReal_mem_slitPlane.mpr (zero_lt_one.trans_le ht.1)).div (by fun_prop) fun t ht ↦ ?_
  apply pow_ne_zero
  have ht_pos : 0 < 1 + t / (n : ℝ) := by
    have ht0 : 0 ≤ t := zero_le_one.trans ht.1
    positivity
  intro hzero
  have hcast : ((1 + t / (n : ℝ) : ℝ) : ℂ) = 0 := by
    simpa [ofReal_add, ofReal_div, ofReal_natCast] using hzero
  exact ht_pos.ne' (ofReal_eq_zero.mp hcast)

/-- Branch-jump sine representation for `clockwiseHankelPowIntegral` whenever
$1 \le n \delta$: combining the upper and lower branch-cut rays produces a $\sin(\pi z) / \pi$
real integral minus the circular loop integral. -/
theorem clockwiseHankelPowIntegral_eq_sin_add_circle {δ : ℝ} {n : ℕ}
    (hnδ : 1 ≤ (n : ℝ) * δ) (z : ℂ) :
    clockwiseHankelPowIntegral δ n z =
      sin (π * z) / π *
          (∫ t in (1 : ℝ)..((n : ℝ) * δ),
            (t : ℂ) ^ z / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1)) -
        1 / (2 * π) *
          (∫ θ in -π..π,
            exp (I * (1 + z) * θ) / (1 - exp (I * θ) / (n : ℂ)) ^ (n + 1)) := by
  have hn : 1 ≤ n := by
    by_contra! h0
    interval_cases n
    norm_num at hnδ
  have hcont := continuousOn_cpow_div_one_add_pow hn hnδ z
  have h_up : IntervalIntegrable (clockwiseHankelUpperIntegrand n z) volume 1 ((n : ℝ) * δ) := by
    refine (hcont.mul (continuousOn_const (c := exp (I * π * z)))).intervalIntegrable.congr
      fun t _ ↦ ?_
    simp only [clockwiseHankelUpperIntegrand, Pi.mul_apply, div_mul_eq_mul_div]
  have h_lo : IntervalIntegrable (clockwiseHankelLowerIntegrand n z) volume 1 ((n : ℝ) * δ) := by
    refine (hcont.mul (continuousOn_const (c := exp (-(I * π * z))))).neg.intervalIntegrable.congr
      fun t _ ↦ ?_
    simp only [clockwiseHankelLowerIntegrand, Pi.neg_apply, Pi.mul_apply, div_mul_eq_mul_div]
  have hcirc : (∫ θ in -π..π, clockwiseHankelCircleIntegrand n z θ) =
      -I * ∫ θ in -π..π, exp (I * (1 + z) * θ) / (1 - exp (I * θ) / (n : ℂ)) ^ (n + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [clockwiseHankelCircleIntegrand]
      ring
  rw [clockwiseHankelPowIntegral, add_right_comm, ← intervalIntegral.integral_add h_up h_lo]
  simp_rw [clockwiseHankelUpper_add_lower, intervalIntegral.integral_const_mul, hcirc]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp
  ring

private lemma neg_hankelTruncIntegral_one_neg_eq {M : ℝ} (hM : 1 ≤ M) (z : ℂ) :
    -hankelTruncIntegral 1 M (-z) =
      sin (π * z) / π * (∫ t in (1 : ℝ)..M, (Real.exp (-t) : ℂ) * (t : ℂ) ^ z) -
        1 / (2 * π) * (∫ θ in -π..π, exp (exp (I * θ)) * exp (I * (1 + z) * θ)) := by
  rw [hankelTruncIntegral_eq_sin_add_circle zero_lt_one hM (-z)]
  simp only [mul_neg, sin_neg, neg_neg, ofReal_one, one_cpow, sub_neg_eq_add, one_mul]
  ring

private lemma norm_inv_one_sub_div_pow_sub_exp_le {n : ℕ} (hn : 4 ≤ n) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖((1 - w / (n : ℂ)) ^ (n + 1))⁻¹ - exp w‖ ≤ 5 * Real.exp 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set u : ℂ := -(w / (n : ℂ))
  have hu_norm : ‖u‖ = 1 / (n : ℝ) := by
    simp only [u, norm_neg, norm_div, hw, Complex.norm_natCast]
  have hu_half : ‖u‖ ≤ 1 / 2 := by
    rw [hu_norm, div_le_div_iff₀ hn_pos two_pos]
    linarith
  have hu_lt_one : ‖u‖ < 1 := lt_of_le_of_lt hu_half (by norm_num)
  have h1u : 1 - w / (n : ℂ) = 1 + u := by simp only [u, sub_eq_add_neg]
  have hslit : 1 + u ∈ slitPlane := mem_slitPlane_of_norm_lt_one hu_lt_one
  have hexp_pow : ((1 + u) ^ (n + 1))⁻¹ = exp (-(((n : ℂ) + 1) * log (1 + u))) := by
    conv_lhs => rw [← exp_log (slitPlane_ne_zero hslit)]
    rw [← exp_nat_mul, ← exp_neg, Nat.cast_add, Nat.cast_one]
  set Δ : ℂ := -(((n : ℂ) + 1) * log (1 + u)) - w
  have hΔ_decomp : Δ = -(n : ℂ) * (log (1 + u) - u) - log (1 + u) := by
    have hnu : -(n : ℂ) * u = w := by
      simp only [u]
      field_simp [hn_ne]
    simp only [Δ]
    linear_combination hnu
  have hlog_sub : ‖log (1 + u) - u‖ ≤ 1 / (n : ℝ) ^ 2 := by
    have h1 := norm_log_one_add_sub_self_le hu_lt_one
    have hinv : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    calc
      ‖log (1 + u) - u‖ ≤ ‖u‖ ^ 2 * (1 - ‖u‖)⁻¹ / 2 := h1
      _ ≤ ‖u‖ ^ 2 * 2 / 2 := by gcongr
      _ = 1 / (n : ℝ) ^ 2 := by rw [hu_norm]; ring
  have hlog_le : ‖log (1 + u)‖ ≤ (3 / 2) / (n : ℝ) :=
    (norm_log_one_add_half_le_self hu_half).trans_eq (by rw [hu_norm]; ring)
  have hΔ_norm : ‖Δ‖ ≤ (5 / 2) / (n : ℝ) := by
    rw [hΔ_decomp]
    have ht1 : ‖-(n : ℂ) * (log (1 + u) - u)‖ ≤ 1 / (n : ℝ) := by
      rw [norm_mul, norm_neg, Complex.norm_natCast]
      calc
        (n : ℝ) * ‖log (1 + u) - u‖ ≤ (n : ℝ) * (1 / (n : ℝ) ^ 2) := by gcongr
        _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
    calc
      ‖-(n : ℂ) * (log (1 + u) - u) - log (1 + u)‖ ≤
          1 / (n : ℝ) + (3 / 2) / (n : ℝ) := (norm_sub_le _ _).trans (add_le_add ht1 hlog_le)
      _ = (5 / 2) / (n : ℝ) := by ring
  have hΔ_le_one : ‖Δ‖ ≤ 1 := hΔ_norm.trans ((div_le_one hn_pos).mpr (by linarith))
  have hrew : exp (-(((n : ℂ) + 1) * log (1 + u))) - exp w = exp w * (exp Δ - 1) := by
    have hsum : w + Δ = -(((n : ℂ) + 1) * log (1 + u)) := by simp only [Δ]; ring
    rw [← hsum, exp_add]
    ring
  have hexpw : ‖exp w‖ ≤ Real.exp 1 := by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm w).trans_eq hw)
  rw [h1u, hexp_pow, hrew, norm_mul]
  calc
    ‖exp w‖ * ‖exp Δ - 1‖ ≤ Real.exp 1 * (2 * ‖Δ‖) :=
      mul_le_mul hexpw (norm_exp_sub_one_le hΔ_le_one) (norm_nonneg _) (by positivity)
    _ ≤ Real.exp 1 * (2 * ((5 / 2) / (n : ℝ))) := by gcongr
    _ = 5 * Real.exp 1 / (n : ℝ) := by ring

private lemma abs_exp_neg_sub_exp_neg_le {a b c : ℝ} (hca : c ≤ a) (hcb : c ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-c) * |a - b| := by
  rcases le_total a b with hab | hba
  · have hdiff_nonneg : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
      sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
    have h1 : 1 - Real.exp (a - b) ≤ b - a := by linarith [Real.add_one_le_exp (a - b)]
    have hfac : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [abs_of_nonneg hdiff_nonneg, hfac, abs_of_nonpos (by linarith), neg_sub]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h1
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (Real.exp_pos _).le
  · have hdiff_nonpos : Real.exp (-a) - Real.exp (-b) ≤ 0 :=
      sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))
    have h1 : 1 - Real.exp (b - a) ≤ a - b := by linarith [Real.add_one_le_exp (b - a)]
    have hfac : Real.exp (-b) - Real.exp (-a) = Real.exp (-b) * (1 - Real.exp (b - a)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2
      ring
    rw [abs_of_nonpos hdiff_nonpos, neg_sub, hfac, abs_of_nonneg (by linarith)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith)) h1
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (Real.exp_pos _).le

private lemma log_one_add_bounds_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ Real.log (1 + x) ∧ x - x ^ 2 ≤ Real.log (1 + x) ∧ Real.log (1 + x) ≤ x := by
  have hpos : 0 < 1 + x := by linarith
  have hup : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hinv : Real.log ((1 + x)⁻¹) ≤ (1 + x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have hlo1 : x / (1 + x) ≤ Real.log (1 + x) := by
    have halg : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    linarith
  have hsq : x ^ 2 / (1 + x) ≤ x ^ 2 := div_le_self (sq_nonneg x) (by linarith)
  have hlo2 : x - x ^ 2 ≤ x / (1 + x) := by
    have halg : x - x ^ 2 / (1 + x) = x / (1 + x) := by field_simp; ring
    linarith
  exact ⟨hlo1, hlo2.trans hlo1, hup⟩

private lemma abs_inv_one_add_div_pow_sub_exp_le {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht1 : 1 ≤ t) (htM : t ≤ (n : ℝ) * δ) :
    |((1 + t / (n : ℝ)) ^ (n + 1))⁻¹ - Real.exp (-t)| ≤
      Real.exp (-((1 + δ)⁻¹ * t)) * ((2 * t ^ 2 + t) / (n : ℝ)) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  set x : ℝ := t / (n : ℝ)
  have hx0 : 0 ≤ x := by positivity
  have hxδ : x ≤ δ := (div_le_iff₀ hn_pos).mpr (by linarith)
  obtain ⟨hlo1, hlo2, hup⟩ := log_one_add_bounds_of_nonneg hx0
  have hexp_pow : ((1 + x) ^ (n + 1))⁻¹ = Real.exp (-(((n : ℝ) + 1) * Real.log (1 + x))) := by
    conv_lhs => rw [← Real.exp_log (by positivity : 0 < 1 + x)]
    rw [← Real.exp_nat_mul, ← Real.exp_neg, Nat.cast_add, Nat.cast_one]
  set a : ℝ := ((n : ℝ) + 1) * Real.log (1 + x)
  have hca : (1 + δ)⁻¹ * t ≤ a := by
    have hx_div : x / (1 + δ) ≤ Real.log (1 + x) :=
      (div_le_div_of_nonneg_left hx0 (by positivity) (by linarith)).trans hlo1
    calc
      (1 + δ)⁻¹ * t = (n : ℝ) * (x / (1 + δ)) := by
        simp only [x]
        field_simp [hn_pos.ne']
      _ ≤ ((n : ℝ) + 1) * Real.log (1 + x) :=
        mul_le_mul (by linarith) hx_div (by positivity) (by positivity)
  have hcb : (1 + δ)⁻¹ * t ≤ t := by
    have hinv_le : (1 + δ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    nlinarith
  have hab_le : |a - t| ≤ (2 * t ^ 2 + t) / (n : ℝ) := by
    have hnx : (n : ℝ) * x = t := mul_div_cancel₀ t hn_pos.ne'
    have ha_up : a - t ≤ (2 * t ^ 2 + t) / (n : ℝ) := by
      have h1 : a ≤ ((n : ℝ) + 1) * x :=
        mul_le_mul_of_nonneg_left hup (by positivity)
      have h2 : x ≤ (2 * t ^ 2 + t) / (n : ℝ) := by
        simp only [x]
        exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
      linarith
    have ha_lo : -((2 * t ^ 2 + t) / (n : ℝ)) ≤ a - t := by
      have h1 : (n : ℝ) * x + x - (n : ℝ) * x ^ 2 - x ^ 2 ≤ a := by
        have hm := mul_le_mul_of_nonneg_left hlo2 (by positivity : 0 ≤ (n : ℝ) + 1)
        linarith
      have hx_sq : x ^ 2 ≤ t ^ 2 / (n : ℝ) := by
        simp only [x, div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg t) hn_pos (by nlinarith)
      have hnx_sq : (n : ℝ) * x ^ 2 = t ^ 2 / (n : ℝ) := by
        simp only [x, div_pow]
        field_simp [hn_pos.ne']
      have ht_div_nonneg : 0 ≤ t ^ 2 / (n : ℝ) + t / (n : ℝ) := by positivity
      have halg : (2 * t ^ 2 + t) / (n : ℝ) = 2 * (t ^ 2 / (n : ℝ)) + t / (n : ℝ) := by ring
      linarith
    exact abs_le.mpr ⟨ha_lo, ha_up⟩
  rw [show 1 + t / (n : ℝ) = 1 + x from rfl, hexp_pow]
  exact (abs_exp_neg_sub_exp_neg_le hca hcb).trans
    (mul_le_mul_of_nonneg_left hab_le (Real.exp_pos _).le)

private lemma ray_diff_integral_le {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n)
    (hnδ : 1 ≤ (n : ℝ) * δ) {z : ℂ} (hz : ‖z‖ ≤ A) :
    ‖∫ t in (1 : ℝ)..((n : ℝ) * δ),
        ((t : ℂ) ^ z / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1) -
          (Real.exp (-t) : ℂ) * (t : ℂ) ^ z)‖ ≤
      (2 * ((1 + δ)⁻¹) ^ (-(A + 3)) * Real.Gamma (A + 3) +
        ((1 + δ)⁻¹) ^ (-(A + 2)) * Real.Gamma (A + 2)) / (n : ℝ) := by
  set α : ℝ := (1 + δ)⁻¹
  have hα : 0 < α := inv_pos.mpr (by linarith)
  set dom : ℝ → ℝ := fun t ↦ (2 * t ^ (A + 2) + t ^ (A + 1)) * Real.exp (-(α * t))
  have hdom1 : IntegrableOn (fun t : ℝ ↦ t ^ (A + 2) * Real.exp (-(α * t))) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := A + 2) (b := α)
      (by linarith : -1 < A + 2) zero_lt_one hα
  have hdom2 : IntegrableOn (fun t : ℝ ↦ t ^ (A + 1) * Real.exp (-(α * t))) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := A + 1) (b := α)
      (by linarith : -1 < A + 1) zero_lt_one hα
  have hdom_int : IntegrableOn dom (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((hdom1.const_mul 2).add hdom2)
      (fun t _ ↦ by dsimp only [dom, Pi.add_apply]; ring) measurableSet_Ioi
  have hdom_ivl : IntervalIntegrable (fun t ↦ dom t / (n : ℝ)) volume 1 ((n : ℝ) * δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hnδ).mpr
      (hdom_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi zero_le_one)))).div_const _
  have hp2 : ∫ t in Set.Ioi (0 : ℝ), t ^ (A + 2) * Real.exp (-(α * t)) =
      α ^ (-(A + 3)) * Real.Gamma (A + 3) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < A + 3) hα
    rw [show A + 3 - 1 = A + 2 by ring, one_div, Real.inv_rpow hα.le,
      ← Real.rpow_neg hα.le] at h1
    exact h1
  have hp1 : ∫ t in Set.Ioi (0 : ℝ), t ^ (A + 1) * Real.exp (-(α * t)) =
      α ^ (-(A + 2)) * Real.Gamma (A + 2) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < A + 2) hα
    rw [show A + 2 - 1 = A + 1 by ring, one_div, Real.inv_rpow hα.le,
      ← Real.rpow_neg hα.le] at h1
    exact h1
  have hdom_val : ∫ t in Set.Ioi (0 : ℝ), dom t =
      2 * α ^ (-(A + 3)) * Real.Gamma (A + 3) + α ^ (-(A + 2)) * Real.Gamma (A + 2) := by
    have heq : EqOn dom (fun t ↦ 2 * (t ^ (A + 2) * Real.exp (-(α * t))) +
        t ^ (A + 1) * Real.exp (-(α * t))) (Set.Ioi 0) := fun t _ ↦ by dsimp only [dom]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_add (hdom1.const_mul 2) hdom2,
      integral_const_mul, hp2, hp1]
    ring
  refine (intervalIntegral.norm_integral_le_of_norm_le hnδ ?_ hdom_ivl).trans ?_
  · filter_upwards with t ht
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hcast : (t : ℂ) ^ z / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1) -
        (Real.exp (-t) : ℂ) * (t : ℂ) ^ z =
        ((((1 + t / (n : ℝ)) ^ (n + 1))⁻¹ - Real.exp (-t) : ℝ) : ℂ) * (t : ℂ) ^ z := by
      push_cast
      ring
    rw [hcast, norm_mul, norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hcpow_le : t ^ z.re ≤ t ^ A :=
      Real.rpow_le_rpow_of_exponent_le ht.1.le ((re_le_norm z).trans hz)
    have habs := abs_inv_one_add_div_pow_sub_exp_le hδ hn ht.1.le ht.2
    have hmul := mul_le_mul habs hcpow_le (Real.rpow_nonneg ht_pos.le _) (by positivity)
    refine hmul.trans_eq ?_
    have hr2 : t ^ (A + 2) = t ^ A * t ^ 2 := by rw [Real.rpow_add ht_pos, Real.rpow_two]
    have hr1 : t ^ (A + 1) = t ^ A * t := by rw [Real.rpow_add ht_pos, Real.rpow_one]
    dsimp only [dom]
    rw [hr2, hr1]
    ring
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_of_le hnδ, ← hdom_val]
    refine div_le_div_of_nonneg_right (setIntegral_mono_set hdom_int ?_
      (Eventually.of_forall fun t ht ↦ zero_lt_one.trans ht.1)) (Nat.cast_nonneg n)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    dsimp only [dom]
    positivity

/-- Uniform clockwise Hankel contour asymptotic: for any $A > 0$ and $\delta > 0$, there exists
$C > 0$ such that for all sufficiently large $n \in \mathbb{N}$ and all $z \in \mathbb{C}$ with
$\|z\| \le A$, the clockwise Hankel contour integral of $w^z (1 - w / n)^{-(n + 1)}$ satisfies
$\|I_{\mathcal{H}}(\delta, n; z) - (-1 / \Gamma(-z))\| \le C / n$. -/
theorem exists_norm_clockwiseHankelPowIntegral_sub_neg_inv_Gamma_le
    {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ C > 0, ∀ᶠ n : ℕ in Filter.atTop, ∀ z : ℂ, ‖z‖ ≤ A →
      ‖clockwiseHankelPowIntegral δ n z - (-(Complex.Gamma (-z))⁻¹)‖ ≤ C / (n : ℝ) := by
  obtain ⟨C₁, hC₁, hrem⟩ := exists_norm_inv_Gamma_sub_hankelTruncIntegral_le A hA.le
  set α : ℝ := (1 + δ)⁻¹
  have hα : 0 < α := inv_pos.mpr (by linarith)
  have hG3 : 0 < Real.Gamma (A + 3) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (A + 2) := Real.Gamma_pos_of_pos (by linarith)
  have hα3 : 0 < α ^ (-(A + 3)) := Real.rpow_pos_of_pos hα _
  have hα2 : 0 < α ^ (-(A + 2)) := Real.rpow_pos_of_pos hα _
  set Cray : ℝ := Real.exp (π * A) / π *
    (2 * α ^ (-(A + 3)) * Real.Gamma (A + 3) + α ^ (-(A + 2)) * Real.Gamma (A + 2))
  set Ccirc : ℝ := 5 * Real.exp (1 + (1 + A) * π)
  set Ctail : ℝ := C₁ * (2 / δ)
  set C : ℝ := Cray + Ccirc + Ctail
  have hC_pos : 0 < C := by
    dsimp only [C, Cray, Ccirc, Ctail]
    positivity
  refine ⟨C, hC_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 4, eventually_ge_atTop ⌈1 / δ⌉₊] with n hn4 hnδ_ceil z hz
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnδ : 1 ≤ (n : ℝ) * δ := by
    have h1 : 1 / δ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnδ_ceil)
    rwa [div_le_iff₀ hδ] at h1
  -- Step 1: Bound the truncated Hankel tail `‖(Gamma (-z))⁻¹ - hankelTruncIntegral 1 (nδ) (-z)‖`.
  have htail_exp : Real.exp (-((n : ℝ) * δ) / 2) ≤ (2 / δ) / (n : ℝ) := by
    have hx_pos : 0 < (n : ℝ) * δ / 2 := by positivity
    have hexp_ge : (n : ℝ) * δ / 2 ≤ Real.exp ((n : ℝ) * δ / 2) := by
      linarith [Real.add_one_le_exp ((n : ℝ) * δ / 2)]
    rw [show -((n : ℝ) * δ) / 2 = -((n : ℝ) * δ / 2) by ring, Real.exp_neg,
      show (2 / δ) / (n : ℝ) = ((n : ℝ) * δ / 2)⁻¹ by field_simp [hn_pos.ne', hδ.ne'] ]
    exact (inv_le_inv₀ (Real.exp_pos _) hx_pos).mpr hexp_ge
  have htail : ‖-hankelTruncIntegral 1 ((n : ℝ) * δ) (-z) - (-(Gamma (-z))⁻¹)‖ ≤
      Ctail / (n : ℝ) := by
    rw [neg_sub_neg]
    calc
      ‖(Gamma (-z))⁻¹ - hankelTruncIntegral 1 ((n : ℝ) * δ) (-z)‖ ≤
          C₁ * Real.exp (-((n : ℝ) * δ) / 2) :=
        hrem (-z) (by simpa using hz) 1 ((n : ℝ) * δ) zero_lt_one hnδ hnδ
      _ ≤ C₁ * ((2 / δ) / (n : ℝ)) := by gcongr
      _ = Ctail / (n : ℝ) := by dsimp only [Ctail]; ring
  -- Step 2: Compare `clockwiseHankelPowIntegral` with `-hankelTruncIntegral 1 (nδ) (-z)`.
  have hcont_ray1 := continuousOn_cpow_div_one_add_pow hn1 hnδ z
  have hcont_ray2 : ContinuousOn (fun t : ℝ ↦ (Real.exp (-t) : ℂ) * (t : ℂ) ^ z)
      (Set.uIcc 1 ((n : ℝ) * δ)) := by
    rw [Set.uIcc_of_le hnδ]
    exact (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn.mul
      ((continuous_ofReal.continuousOn (s := Set.Icc 1 ((n : ℝ) * δ))).cpow_const fun t ht ↦
        ofReal_mem_slitPlane.mpr (zero_lt_one.trans_le ht.1))
  have hcont_circ1 : Continuous
      (fun θ : ℝ ↦ exp (I * (1 + z) * θ) / (1 - exp (I * θ) / (n : ℂ)) ^ (n + 1)) := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun θ ↦ pow_ne_zero _ ?_
    intro h0
    have heq : exp (I * θ) / (n : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    have hnorm := congrArg norm heq
    rw [norm_div, mul_comm I, norm_exp_ofReal_mul_I, Complex.norm_natCast, norm_one] at hnorm
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hlt : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  have hcont_circ2 : Continuous (fun θ : ℝ ↦ exp (exp (I * θ)) * exp (I * (1 + z) * θ)) := by
    fun_prop
  have hsplit : clockwiseHankelPowIntegral δ n z - (-hankelTruncIntegral 1 ((n : ℝ) * δ) (-z)) =
      sin (π * z) / π * (∫ t in (1 : ℝ)..((n : ℝ) * δ),
        ((t : ℂ) ^ z / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1) - (Real.exp (-t) : ℂ) * (t : ℂ) ^ z)) -
      1 / (2 * π) * (∫ θ in -π..π,
        (((1 - exp (I * θ) / (n : ℂ)) ^ (n + 1))⁻¹ - exp (exp (I * θ))) *
          exp (I * (1 + z) * θ)) := by
    rw [clockwiseHankelPowIntegral_eq_sin_add_circle hnδ z,
      neg_hankelTruncIntegral_one_neg_eq hnδ z]
    have hr_sub := intervalIntegral.integral_sub (hcont_ray1.intervalIntegrable (μ := volume))
      (hcont_ray2.intervalIntegrable (μ := volume))
    have hc_sub := intervalIntegral.integral_sub
      (hcont_circ1.intervalIntegrable (μ := volume) (-π) π)
      (hcont_circ2.intervalIntegrable (μ := volume) (-π) π)
    have hc_congr : (∫ θ in -π..π,
        (exp (I * (1 + z) * θ) / (1 - exp (I * θ) / (n : ℂ)) ^ (n + 1) -
          exp (exp (I * θ)) * exp (I * (1 + z) * θ))) =
        ∫ θ in -π..π, (((1 - exp (I * θ) / (n : ℂ)) ^ (n + 1))⁻¹ - exp (exp (I * θ))) *
          exp (I * (1 + z) * θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring
    rw [← hc_congr, hc_sub, hr_sub]
    ring
  -- Step 3: Bound the ray difference and circle difference.
  have hsin_le : ‖sin (π * z) / π‖ ≤ Real.exp (π * A) / π := by
    rw [norm_div, Complex.norm_of_nonneg Real.pi_pos.le]
    refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
    rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
    have hw : ‖(π : ℂ) * z‖ ≤ π * A := by
      rw [norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
      exact mul_le_mul_of_nonneg_left hz Real.pi_pos.le
    have he1 : ‖exp (-(π * z) * I)‖ ≤ Real.exp (π * A) := by
      rw [norm_exp]
      exact Real.exp_le_exp.mpr ((re_le_norm _).trans (by simpa using hw))
    have he2 : ‖exp (π * z * I)‖ ≤ Real.exp (π * A) := by
      rw [norm_exp]
      exact Real.exp_le_exp.mpr ((re_le_norm _).trans (by simpa using hw))
    linarith [norm_sub_le (exp (-(π * z) * I)) (exp (π * z * I))]
  have hray : ‖sin (π * z) / π * ∫ t in (1 : ℝ)..((n : ℝ) * δ),
      ((t : ℂ) ^ z / (1 + (t : ℂ) / (n : ℂ)) ^ (n + 1) - (Real.exp (-t) : ℂ) * (t : ℂ) ^ z)‖ ≤
      Cray / (n : ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul hsin_le (ray_diff_integral_le hA hδ hn1 hnδ hz)
      (norm_nonneg _) (by positivity)).trans_eq (by dsimp only [Cray, α]; ring)
  have hcirc : ‖1 / (2 * (π : ℂ)) * ∫ θ in -π..π,
      (((1 - exp (I * θ) / (n : ℂ)) ^ (n + 1))⁻¹ - exp (exp (I * θ))) *
        exp (I * (1 + z) * θ)‖ ≤ Ccirc / (n : ℝ) := by
    have hpt : ∀ θ ∈ Ι (-π) π,
        ‖(((1 - exp (I * θ) / (n : ℂ)) ^ (n + 1))⁻¹ - exp (exp (I * θ))) *
          exp (I * (1 + z) * θ)‖ ≤ Ccirc / (n : ℝ) := by
      intro θ hθ
      rw [uIoc_of_le (by linarith [Real.pi_pos] : -π ≤ π)] at hθ
      have hθ_abs : |θ| ≤ π := abs_le.mpr ⟨hθ.1.le, hθ.2⟩
      have hw : ‖exp (I * θ)‖ = 1 := by rw [mul_comm I, norm_exp_ofReal_mul_I]
      have hb1 := norm_inv_one_sub_div_pow_sub_exp_le hn4 hw
      have hb2 : ‖exp (I * (1 + z) * θ)‖ ≤ Real.exp ((1 + A) * π) := by
        rw [norm_exp]
        refine Real.exp_le_exp.mpr ((re_le_norm _).trans ?_)
        rw [norm_mul, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
        have h1z : ‖1 + z‖ ≤ 1 + A := (norm_add_le 1 z).trans (by norm_num; linarith)
        exact mul_le_mul h1z hθ_abs (abs_nonneg θ) (by positivity)
      rw [norm_mul]
      exact (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)).trans_eq
        (by dsimp only [Ccirc]; rw [Real.exp_add]; ring)
    have hint := (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq
      (by rw [abs_of_nonneg (by linarith [Real.pi_pos] : 0 ≤ π - -π)])
    rw [norm_mul, norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_of_nonneg Real.pi_pos.le]
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp; ring)
  -- Step 4: Combine all three pieces.
  have hmain_diff : clockwiseHankelPowIntegral δ n z - (-(Gamma (-z))⁻¹) =
      (clockwiseHankelPowIntegral δ n z - (-hankelTruncIntegral 1 ((n : ℝ) * δ) (-z))) +
      (-hankelTruncIntegral 1 ((n : ℝ) * δ) (-z) - (-(Gamma (-z))⁻¹)) := by ring
  rw [hmain_diff, hsplit]
  calc
    ‖_‖ ≤ (Cray / (n : ℝ) + Ccirc / (n : ℝ)) + Ctail / (n : ℝ) :=
      (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hray hcirc)) htail)
    _ = C / (n : ℝ) := by dsimp only [C]; ring

end Hankel

/-! ### Trigonometric and circular chord inequalities -/

section TrigBounds

/-- On $[-\pi, \pi]$, $\cos t - 1 \le -t^2 / 5$. -/
theorem cos_sub_one_le_neg_sq_div_five {t : ℝ} (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.cos t - 1 ≤ -t ^ 2 / 5 := by
  have ht_abs : |t| ≤ π := abs_le.mpr ⟨ht.1, ht.2⟩
  have hu0 : 0 ≤ |t| / 2 := by positivity
  have hupi : |t| / 2 ≤ π / 2 := by linarith
  have hsin : |t| / π ≤ Real.sin (|t| / 2) := by
    have h := Real.mul_le_sin hu0 hupi
    have halg : 2 / π * (|t| / 2) = |t| / π := by field_simp [Real.pi_ne_zero]
    rwa [halg] at h
  have hsin_sq : t ^ 2 / π ^ 2 ≤ Real.sin (|t| / 2) ^ 2 := by
    have hsq := sq_le_sq' (by linarith [div_nonneg (abs_nonneg t) Real.pi_pos.le]) hsin
    rwa [div_pow, sq_abs] at hsq
  have hcos : 1 - Real.cos t = 2 * Real.sin (|t| / 2) ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq (|t| / 2)
    conv_lhs => rw [← Real.cos_abs t, show |t| = 2 * (|t| / 2) by ring, Real.cos_two_mul']
    linarith
  have hpi_sq : π ^ 2 ≤ 10 := by
    have hlt := Real.pi_lt_d2
    have hpos := Real.pi_pos
    nlinarith
  have hdiv : t ^ 2 / 5 ≤ 2 * (t ^ 2 / π ^ 2) := by
    rw [show 2 * (t ^ 2 / π ^ 2) = (2 * t ^ 2) / π ^ 2 by ring,
      div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) (sq_pos_of_pos Real.pi_pos)]
    nlinarith [sq_nonneg t]
  linarith

end TrigBounds

section CircleBounds

open Complex

/-- For every $t \in \mathbb{R}$, the squared unit-circle chord length satisfies
$\|1 - e^{i t}\|^2 \le t^2$. -/
theorem norm_one_sub_exp_I_mul_sq_le (t : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ^ 2 ≤ t ^ 2 := by
  have hexp : exp (I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
    rw [mul_comm I, exp_mul_I, ofReal_cos, ofReal_sin]
  have hnorm_sq : ‖(1 : ℂ) - exp (I * (t : ℂ))‖ ^ 2 = 4 * Real.sin (t / 2) ^ 2 := by
    rw [hexp, Complex.sq_norm, show (1 : ℂ) - ((Real.cos t : ℂ) + (Real.sin t : ℂ) * I) =
        ((1 - Real.cos t : ℝ) : ℂ) + ((-Real.sin t : ℝ) : ℂ) * I by push_cast; ring,
      normSq_add_mul_I]
    have hsc := Real.sin_sq_add_cos_sq t
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have hsc2 := Real.sin_sq_add_cos_sq (t / 2)
      conv_lhs => rw [show t = 2 * (t / 2) by ring, Real.cos_two_mul']
      linarith
    nlinarith
  have hsin_le : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 :=
    sq_le_sq.mpr Real.abs_sin_le_abs
  rw [hnorm_sq]
  nlinarith

/-- Combined cosine-drop and chord-length bounds on $[-\pi, \pi]$: $\cos t - 1 \le -t^2 / 5$ and
$\|1 - e^{i t}\|^2 \le t^2$. -/
theorem cos_sub_one_le_and_norm_one_sub_exp_I_mul_sq_le {t : ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) :
    Real.cos t - 1 ≤ -t ^ 2 / 5 ∧ ‖(1 : ℂ) - Complex.exp (Complex.I * t)‖ ^ 2 ≤ t ^ 2 :=
  ⟨cos_sub_one_le_neg_sq_div_five ht, norm_one_sub_exp_I_mul_sq_le t⟩

/-! ### Cauchy circle arc inequalities, monomial evaluations, and $O(r / \sqrt{r \log n})$ bound -/

/-- For $r > 0$ and $g : \mathbb{C} \to \mathbb{C}$ continuous on $\{z : \|z\| = r\}$, the circle
integral around $0$ satisfies
$\|\oint_{|z| = r} g(z)\,dz\| \le r \int_{-\pi}^{\pi} \|g(r e^{i\theta})\|\,d\theta$. -/
theorem norm_circleIntegral_zero_le_arcIntegral {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (Metric.sphere (0 : ℂ) r)) :
    ‖∮ z in C(0, r), g z‖ ≤
      r * ∫ θ in -Real.pi..Real.pi, ‖g ((r : ℂ) * Complex.exp (Complex.I * θ))‖ := by
  have hper : Function.Periodic (fun θ : ℝ ↦ deriv (circleMap 0 r) θ • g (circleMap 0 r θ))
      (2 * π) := by
    intro θ
    simp only [deriv_circleMap, (periodic_circleMap 0 r) θ]
  have hshift : (∮ z in C(0, r), g z) =
      ∫ θ in -π..π, deriv (circleMap 0 r) θ • g (circleMap 0 r θ) := by
    rw [circleIntegral, show (2 * π : ℝ) = 0 + 2 * π by ring,
      hper.intervalIntegral_add_eq 0 (-π), show -π + 2 * π = π by ring]
  have hmap_eq : ∀ θ : ℝ, circleMap 0 r θ = (r : ℂ) * exp (I * θ) := fun θ ↦ by
    simp only [circleMap, zero_add, mul_comm I]
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ r * ‖g ((r : ℂ) * exp (I * θ))‖) volume (-π) π := by
    have hcont : ContinuousOn (fun θ : ℝ ↦ r * ‖g (circleMap 0 r θ)‖) (Set.uIcc (-π) π) :=
      continuousOn_const.mul ((hg.comp (continuous_circleMap 0 r).continuousOn
        fun θ _ ↦ circleMap_mem_sphere 0 hr.le θ).norm)
    exact hcont.intervalIntegrable.congr fun θ _ ↦ by rw [hmap_eq]
  rw [hshift, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos]) ?_ hint
  refine Eventually.of_forall fun θ _ ↦ ?_
  rw [deriv_circleMap, smul_eq_mul, norm_mul, norm_mul, norm_circleMap_zero, abs_of_pos hr,
    norm_I, mul_one, hmap_eq]

private lemma iteratedDeriv_cexp_const_mul (c : ℂ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ exp (c * z)) = fun z : ℂ ↦ c ^ k * exp (c * z) := by
  induction k with
  | zero =>
    ext z
    simp
  | succ k ih =>
    ext z
    rw [iteratedDeriv_succ, ih]
    have hd : HasDerivAt (fun w : ℂ ↦ c ^ k * exp (c * w)) (c ^ (k + 1) * exp (c * z)) z := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
        simpa using (hasDerivAt_id z).const_mul c
      exact (hd1.cexp.const_mul (c ^ k)).congr_deriv (by rw [pow_succ]; ring)
    exact hd.deriv

/-- Exact Cauchy integral evaluation of $\frac{1}{2\pi i} \oint_{|z| = r} n^z z^{-(k + 1)}\,dz =
(\log n)^k / k!$ for every integer $n \ge 1$, $k \in \mathbb{N}$, and radius $r > 0$. -/
theorem two_pi_I_inv_mul_circleIntegral_cpow_div_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) {r : ℝ}
    (hr : 0 < r) :
    (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C(0, r), (n : ℂ) ^ z / z ^ (k + 1)) =
      (Real.log n : ℂ) ^ k / (k.factorial : ℂ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set c : ℂ := (Real.log n : ℂ)
  have hcpow_eq : ∀ z : ℂ, (n : ℂ) ^ z = exp (c * z) := fun z ↦ by
    rw [cpow_def_of_ne_zero hn_ne, ← ofReal_natCast, ← ofReal_log hn_pos.le]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ exp (c * z)) (Metric.closedBall 0 r) :=
    ((differentiable_id.const_mul c).cexp).differentiableOn
  have hcauchy := hdiff.circleIntegral_one_div_sub_center_pow_smul hr k
  have hcongr : (∮ z in C(0, r), (n : ℂ) ^ z / z ^ (k + 1)) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (k + 1)) • exp (c * z) :=
    circleIntegral.integral_congr hr.le fun z _ ↦ by
      simp only [hcpow_eq z, sub_zero, smul_eq_mul, one_div_mul_eq_div]
  rw [hcongr, hcauchy, iteratedDeriv_cexp_const_mul]
  dsimp only
  rw [mul_zero, exp_zero, mul_one, smul_eq_mul]
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (I : ℂ) ≠ 0 := I_ne_zero
  have hfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp

/-- Uniform circular saddle-point arc estimate: there exists $C > 0$ such that for all integers
$n \ge 2$ and all radii $r > 0$,
$r \int_{-\pi}^{\pi} \|n^{r e^{i\theta} - r}\|\,d\theta \le C r / \sqrt{r \log n}$. -/
theorem exists_circleArcIntegral_norm_cpow_sub_le :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ r : ℝ, 0 < r →
      r * (∫ θ in -Real.pi..Real.pi,
        ‖(n : ℂ) ^ ((r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ))‖) ≤
        C * (r / Real.sqrt (r * Real.log n)) := by
  refine ⟨Real.sqrt (5 * π), by positivity, fun n hn r hr ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  set b : ℝ := r * Real.log (n : ℝ) / 5
  have hb : 0 < b := by positivity
  have hre_formula : ∀ θ : ℝ, ((r : ℂ) * exp (I * θ) - (r : ℂ)).re = r * (Real.cos θ - 1) := by
    intro θ
    rw [mul_comm I, exp_mul_I]
    simp [sub_re, mul_re, cos_ofReal_re, sin_ofReal_im]
    ring
  have hcont_lhs : Continuous
      (fun θ : ℝ ↦ ‖(n : ℂ) ^ ((r : ℂ) * exp (I * θ) - (r : ℂ))‖) := by
    have heq : (fun θ : ℝ ↦ ‖(n : ℂ) ^ ((r : ℂ) * exp (I * θ) - (r : ℂ))‖) =
        fun θ : ℝ ↦ (n : ℝ) ^ (r * (Real.cos θ - 1)) := by
      ext θ
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, hre_formula θ]
    rw [heq]
    exact continuous_const.rpow (by fun_prop) fun _ ↦ Or.inl hn_pos.ne'
  have hcont_rhs : Continuous (fun θ : ℝ ↦ Real.exp (-b * θ ^ 2)) := by fun_prop
  have hmono : (∫ θ in -π..π, ‖(n : ℂ) ^ ((r : ℂ) * exp (I * θ) - (r : ℂ))‖) ≤
      ∫ θ in -π..π, Real.exp (-b * θ ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hcont_lhs.intervalIntegrable (-π) π) (hcont_rhs.intervalIntegrable (-π) π) fun θ hθ ↦ ?_
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [hre_formula θ]
    have hcos := cos_sub_one_le_neg_sq_div_five hθ
    have hmul := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ Real.log (n : ℝ) * r)
    linarith [show Real.log (n : ℝ) * r * (Real.cos θ - 1) =
        Real.log (n : ℝ) * (r * (Real.cos θ - 1)) by ring,
      show Real.log (n : ℝ) * r * (-θ ^ 2 / 5) = -b * θ ^ 2 by dsimp only [b]; ring]
  have hgauss : (∫ θ in -π..π, Real.exp (-b * θ ^ 2)) ≤ Real.sqrt (π / b) := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), ← integral_gaussian b]
    exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
      (Eventually.of_forall fun θ ↦ (Real.exp_pos _).le)
  have hsqrt : Real.sqrt (π / b) = Real.sqrt (5 * π) / Real.sqrt (r * Real.log (n : ℝ)) := by
    dsimp only [b]
    rw [show π / (r * Real.log (n : ℝ) / 5) = (5 * π) / (r * Real.log (n : ℝ)) by ring,
      Real.sqrt_div (by positivity)]
  calc
    r * ∫ θ in -π..π, ‖(n : ℂ) ^ ((r : ℂ) * exp (I * θ) - (r : ℂ))‖ ≤
        r * Real.sqrt (π / b) := mul_le_mul_of_nonneg_left (hmono.trans hgauss) hr.le
    _ = Real.sqrt (5 * π) * (r / Real.sqrt (r * Real.log (n : ℝ))) := by rw [hsqrt]; ring

end CircleBounds

/-! ### Exact Gaussian second moment and $O(k^{-3/2})$ estimate -/

section GaussianMoment

open Real

/-- For every $b > 0$, the second Gaussian moment over $\mathbb{R}$ equals
$\int_{-\infty}^{\infty} \theta^2 e^{-b \theta^2}\,d\theta = \frac{\sqrt{\pi}}{2} b^{-3/2}$. -/
theorem integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    (∫ θ : ℝ, θ ^ 2 * Real.exp (-b * θ ^ 2)) = Real.sqrt Real.pi / 2 * b ^ (-(3 / 2 : ℝ)) := by
  set f : ℝ → ℝ := fun θ ↦ θ ^ 2 * Real.exp (-b * θ ^ 2)
  have hf_int : Integrable f := by
    simpa [f] using integrable_rpow_mul_exp_neg_mul_sq hb (s := 2) (by norm_num)
  -- Split the even integral over `ℝ` into `2 * ∫ θ in Ioi 0, f θ`.
  have hf_neg : (∫ θ in Set.Iic (0 : ℝ), f θ) = ∫ θ in Set.Ioi (0 : ℝ), f θ := by
    have hcomp : ∫ θ in Set.Iic (0 : ℝ), f θ = ∫ θ in Set.Ioi (0 : ℝ), f (-θ) := by simp
    rw [hcomp]
    exact setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ by dsimp only [f]; ring_nf
  have hfull : (∫ θ : ℝ, f θ) = 2 * ∫ θ in Set.Ioi (0 : ℝ), f θ := by
    rw [← integral_add_compl measurableSet_Ioi hf_int, compl_Ioi, hf_neg, two_mul]
  -- Evaluate `∫_{0}^{∞} f θ` via the antiderivative `F θ = -(θ / (2b)) exp(-b θ²)`.
  set F : ℝ → ℝ := fun θ ↦ -(θ / (2 * b)) * Real.exp (-b * θ ^ 2)
  have hderiv : ∀ θ ∈ Set.Ici (0 : ℝ),
      HasDerivAt F (f θ - (2 * b)⁻¹ * Real.exp (-b * θ ^ 2)) θ := fun θ _ ↦ by
    have hd1 : HasDerivAt (fun x : ℝ ↦ -(x / (2 * b))) (-(2 * b)⁻¹) θ :=
      (((hasDerivAt_id θ).div_const (2 * b)).neg).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-b * x ^ 2))
        (Real.exp (-b * θ ^ 2) * (-2 * b * θ)) θ :=
      (((hasDerivAt_pow 2 θ).const_mul (-b)).congr_deriv (by ring)).exp
    refine (hd1.mul hd2).congr_deriv ?_
    dsimp only [f]
    field_simp [hb.ne']
    ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb 1
    have hexp0 : Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2) * x)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) tendsto_id)
      exact h1
    have hmul0 : Tendsto (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
      simpa using ho.trans_tendsto hexp0
    have hscaled := hmul0.const_mul (-(2 * b)⁻¹)
    rw [mul_zero] at hscaled
    exact hscaled.congr fun x ↦ by dsimp only [F]; ring
  have hdiff_int : IntegrableOn (fun θ ↦ f θ - (2 * b)⁻¹ * Real.exp (-b * θ ^ 2)) (Set.Ioi 0) :=
    hf_int.integrableOn.sub ((integrable_exp_neg_mul_sq hb).integrableOn.const_mul _)
  have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hdiff_int htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero, integral_sub hf_int.integrableOn
    ((integrable_exp_neg_mul_sq hb).integrableOn.const_mul _), sub_eq_zero,
    integral_const_mul, integral_gaussian_Ioi b] at hibp
  rw [hfull, hibp, Real.sqrt_div pi_pos.le,
    show b ^ (-(3 / 2 : ℝ)) = (b * Real.sqrt b)⁻¹ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hb.le (by norm_num),
        show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, Real.rpow_neg hb.le] ]
  field_simp [hb.ne', (Real.sqrt_pos.mpr hb).ne']

/-- Uniform scaled Gaussian second-moment bound: there exists $C > 0$ such that for every integer
$k \ge 1$, $\int_{-\infty}^{\infty} \theta^2 \exp(-k \theta^2 / 5)\,d\theta \le C k^{-3/2}$. -/
theorem exists_integral_sq_mul_exp_neg_le :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      (∫ θ : ℝ, θ ^ 2 * Real.exp (-(k : ℝ) * θ ^ 2 / 5)) ≤
        C * (k : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let C : ℝ := Real.sqrt π / 2 * (5 : ℝ) ^ (3 / 2 : ℝ)
  refine ⟨C, by dsimp only [C]; positivity, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hb : 0 < (k : ℝ) / 5 := by positivity
  have hcongr : (fun θ : ℝ ↦ θ ^ 2 * Real.exp (-(k : ℝ) * θ ^ 2 / 5)) =
      fun θ : ℝ ↦ θ ^ 2 * Real.exp (-((k : ℝ) / 5) * θ ^ 2) := by
    ext θ
    congr 2
    ring
  rw [hcongr, integral_sq_mul_exp_neg_mul_sq hb, Real.div_rpow hk_pos.le (by norm_num),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 5), div_inv_eq_mul]
  dsimp only [C]
  exact le_of_eq (by ring)

end GaussianMoment

/-! ### Uniform complex multichoose asymptotics and Darboux Cauchy-convolution bound -/

section Multichoose

open Complex

private lemma mul_inv_Gamma_add_one (w : ℂ) :
    w * (Gamma (w + 1))⁻¹ = (Gamma w)⁻¹ := by
  by_cases hneg : ∃ k : ℕ, w = -(k : ℂ)
  · rcases hneg with ⟨k, rfl⟩
    cases k with
    | zero => simp
    | succ k =>
      have hw1 : -(((k + 1 : ℕ) : ℂ)) + 1 = -(k : ℂ) := by push_cast; ring
      rw [Gamma_neg_nat_eq_zero, inv_zero, hw1, Gamma_neg_nat_eq_zero, inv_zero, mul_zero]
  · push Not at hneg
    have hw0 : w ≠ 0 := by simpa using hneg 0
    have hGw : Gamma w ≠ 0 := Gamma_ne_zero hneg
    rw [Gamma_add_one w hw0]
    field_simp [hw0, hGw]

private lemma prod_range_add_mul_inv_Gamma_add (z : ℂ) (M : ℕ) :
    (∏ j ∈ Finset.range M, (z + (j : ℂ))) * (Gamma (z + (M : ℂ)))⁻¹ = (Gamma z)⁻¹ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
      show z + ((M : ℂ) + 1) = (z + (M : ℂ)) + 1 by ring, mul_assoc,
      mul_inv_Gamma_add_one (z + (M : ℂ)), ih]

private lemma prod_range_add_eq_Gamma_div_of_re_pos {w : ℂ} (hw : 0 < w.re) (k : ℕ) :
    (∏ j ∈ Finset.range k, (w + (j : ℂ))) = Gamma (w + (k : ℂ)) * (Gamma w)⁻¹ := by
  have hGw : Gamma w ≠ 0 := Gamma_ne_zero_of_re_pos hw
  induction k with
  | zero =>
    simp only [Finset.prod_range_zero, Nat.cast_zero, add_zero, mul_inv_cancel₀ hGw]
  | succ k ih =>
    have hwk_re : 0 < (w + (k : ℂ)).re := by
      simp only [add_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hwk_ne : w + (k : ℂ) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_re] at hwk_re
      exact lt_irrefl 0 hwk_re
    rw [Finset.prod_range_succ, ih, Nat.cast_add, Nat.cast_one,
      show w + ((k : ℂ) + 1) = (w + (k : ℂ)) + 1 by ring, Gamma_add_one _ hwk_ne]
    ring

private lemma multichoose_eq_inv_Gamma_mul_ratio {M n : ℕ} (hMn : M ≤ n) {z : ℂ}
    (hzM : 0 < (z + (M : ℂ)).re) :
    Ring.multichoose z n =
      (Gamma z)⁻¹ * (Gamma ((n : ℂ) + z) / Gamma ((n : ℂ) + 1)) := by
  rw [Ring.multichoose_eq_prod_range_div_factorial]
  have hsplit : ∏ j ∈ Finset.range n, (z + (j : ℂ)) =
      (∏ j ∈ Finset.range M, (z + (j : ℂ))) *
        (∏ i ∈ Finset.range (n - M), ((z + (M : ℂ)) + (i : ℂ))) := by
    conv_lhs => rw [← Nat.add_sub_of_le hMn, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  have htail := prod_range_add_eq_Gamma_div_of_re_pos hzM (n - M)
  have hcast_n : z + (M : ℂ) + ((n - M : ℕ) : ℂ) = (n : ℂ) + z := by
    have h1 : (M : ℂ) + ((n - M : ℕ) : ℂ) = (n : ℂ) := by exact_mod_cast Nat.add_sub_of_le hMn
    linear_combination h1
  have hfac : (n.factorial : ℂ) = Gamma ((n : ℂ) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Gamma_nat_eq_factorial n).symm
  rw [hsplit, htail, hcast_n, hfac, ← prod_range_add_mul_inv_Gamma_add z M]
  ring

/-- Uniform complex multichoose asymptotic on closed disks (valid across all nonpositive integer
poles of $\Gamma$): for any $B \ge 0$, there exists $C > 0$ such that for every integer $n \ge 1$
and every $z \in \mathbb{C}$ with $\|z\| \le B$,
$\|\mathrm{multichoose}(z, n) - n^{z - 1} \Gamma(z)^{-1}\| \le C n^{\mathrm{Re}(z) - 2}$. -/
theorem exists_norm_multichoose_sub_cpow_mul_inv_Gamma_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, ‖z‖ ≤ B →
      ‖Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Complex.Gamma z)⁻¹‖ ≤
        C * (n : ℝ) ^ (z.re - 2) := by
  set R : ℝ := max B 1
  have hR : 0 ≤ R := le_max_of_le_left hB
  set M : ℕ := ⌊B⌋₊ + 1
  set N₀ : ℕ := max M (⌈8 + 6 * R ^ 2 + 2 * R⌉₊ + 1)
  have hK_compact : IsCompact (Metric.closedBall (0 : ℂ) B) := isCompact_closedBall 0 B
  obtain ⟨K₀, hK₀⟩ := hK_compact.exists_bound_of_continuousOn
    differentiable_one_div_Gamma.continuous.continuousOn
  set K₁ : ℝ := max K₀ 0
  have hK₁ : 0 ≤ K₁ := le_max_right K₀ 0
  -- Finite-prefix constant for `1 ≤ n < N₀` via compactness on `closedBall 0 B`.
  have hfin : ∀ n : ℕ, 1 ≤ n → ∃ b : ℝ, 0 ≤ b ∧ ∀ z : ℂ, ‖z‖ ≤ B →
      ‖Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Gamma z)⁻¹‖ * (n : ℝ) ^ (2 - z.re) ≤ b := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcont_mc : Continuous (fun z : ℂ ↦ Ring.multichoose z n) := by
      simp_rw [Ring.multichoose_eq_prod_range_div_factorial]
      fun_prop
    have hcont_cpow : Continuous (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) := by
      have heq : (fun z : ℂ ↦ (n : ℂ) ^ (z - 1)) =
          fun z : ℂ ↦ exp (log (n : ℂ) * (z - 1)) := by
        ext z
        exact cpow_def_of_ne_zero hn_ne (z - 1)
      rw [heq]
      fun_prop
    have hcont_g : Continuous
        (fun z : ℂ ↦ ‖Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Gamma z)⁻¹‖ *
          (n : ℝ) ^ (2 - z.re)) := by
      refine Continuous.mul ?_ ?_
      · exact (hcont_mc.sub (hcont_cpow.mul differentiable_one_div_Gamma.continuous)).norm
      · exact continuous_const.rpow (continuous_const.sub continuous_re)
          fun _ ↦ Or.inl hn_pos.ne'
    obtain ⟨b, hb⟩ := hK_compact.exists_bound_of_continuousOn hcont_g.continuousOn
    refine ⟨max b 0, le_max_right b 0, fun z hz ↦ ?_⟩
    have hmem : z ∈ Metric.closedBall (0 : ℂ) B := by simpa using hz
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hb z hmem).trans (le_max_left b 0))
  choose bFun hb_nonneg hb_bound using fun n : {n : ℕ // n ∈ Finset.Ico 1 N₀} ↦
    hfin n.1 (Finset.mem_Ico.mp n.2).1
  set Cfin : ℝ := ∑ n : {n : ℕ // n ∈ Finset.Ico 1 N₀}, bFun n
  have hCfin_nonneg : 0 ≤ Cfin := Finset.sum_nonneg fun n _ ↦ hb_nonneg n
  set C : ℝ := K₁ * (16 + 12 * R ^ 2 + 4 * R) + Cfin + 1
  refine ⟨C, by dsimp only [C]; positivity, fun n hn z hz ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rcases lt_or_ge n N₀ with hn_lt | hn_ge
  · -- Finite range `1 ≤ n < N₀`.
    have hmem : n ∈ Finset.Ico 1 N₀ := Finset.mem_Ico.mpr ⟨hn, hn_lt⟩
    let idx : {k : ℕ // k ∈ Finset.Ico 1 N₀} := ⟨n, hmem⟩
    have hle_sum : bFun idx ≤ Cfin :=
      Finset.single_le_sum (fun i _ ↦ hb_nonneg i) (Finset.mem_univ idx)
    have hb_z := (hb_bound idx z hz).trans hle_sum
    have hrpow_cancel : (n : ℝ) ^ (2 - z.re) * (n : ℝ) ^ (z.re - 2) = 1 := by
      rw [← Real.rpow_add hn_pos]
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hb_z (Real.rpow_nonneg hn_pos.le (z.re - 2))
    rw [mul_assoc, hrpow_cancel, mul_one] at hmul
    refine hmul.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _))
    dsimp only [C]
    linarith [show 0 ≤ K₁ * (16 + 12 * R ^ 2 + 4 * R) by positivity]
  · -- Asymptotic range `N₀ ≤ n`.
    have hMn : M ≤ n := (le_max_left _ _).trans hn_ge
    have hn_stirling : 8 + 6 * R ^ 2 + 2 * R ≤ (n : ℝ) := by
      have h1 : ⌈8 + 6 * R ^ 2 + 2 * R⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn_ge
      have h2 : (⌈8 + 6 * R ^ 2 + 2 * R⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
      exact (Nat.le_ceil _).trans h2
    have hzM : 0 < (z + (M : ℂ)).re := by
      have hB_lt : B < (M : ℝ) := by
        dsimp only [M]
        exact_mod_cast Nat.lt_floor_add_one B
      have hz_re : -B ≤ z.re := by
        have h1 := (abs_re_le_norm z).trans hz
        linarith [(abs_le.mp h1).1]
      simp only [add_re, natCast_re]
      linarith
    have hmc_eq := multichoose_eq_inv_Gamma_mul_ratio hMn hzM
    have hdiff : Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Gamma z)⁻¹ =
        (Gamma z)⁻¹ * (Gamma ((n : ℂ) + z) / Gamma ((n : ℂ) + 1) - (n : ℂ) ^ (z - 1)) := by
      rw [hmc_eq]
      ring
    have hzR : ‖z‖ ≤ R := hz.trans (le_max_left B 1)
    have h1R : ‖(1 : ℂ)‖ ≤ R := by rw [norm_one]; exact le_max_right B 1
    have hratio := PaperLib.Complex.norm_gamma_ratio_sub_cpow_le hR hn_stirling hzR h1R
    have hGz_le : ‖(Gamma z)⁻¹‖ ≤ K₁ := by
      have hmem : z ∈ Metric.closedBall (0 : ℂ) B := by simpa using hz
      exact (hK₀ z hmem).trans (le_max_left K₀ 0)
    have hcpow_div : ‖(n : ℂ) ^ (z - 1)‖ / (n : ℝ) = (n : ℝ) ^ (z.re - 2) := by
      rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, one_re,
        div_eq_mul_inv, ← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]
      congr 1
      ring
    rw [hdiff, norm_mul]
    calc
      ‖(Gamma z)⁻¹‖ * ‖Gamma ((n : ℂ) + z) / Gamma ((n : ℂ) + 1) - (n : ℂ) ^ (z - 1)‖ ≤
          K₁ * ((16 + 12 * R ^ 2 + 4 * R) * ‖(n : ℂ) ^ (z - 1)‖ / (n : ℝ)) :=
        mul_le_mul hGz_le hratio (norm_nonneg _) hK₁
      _ = K₁ * (16 + 12 * R ^ 2 + 4 * R) * (‖(n : ℂ) ^ (z - 1)‖ / (n : ℝ)) := by ring
      _ = K₁ * (16 + 12 * R ^ 2 + 4 * R) * (n : ℝ) ^ (z.re - 2) := by rw [hcpow_div]
      _ ≤ C * (n : ℝ) ^ (z.re - 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
        dsimp only [C]
        linarith

/-- Uniform complex multichoose upper bound on closed disks: for any $B \ge 0$, there exists
$C > 0$ such that for every integer $n \ge 1$ and every $z \in \mathbb{C}$ with $\|z\| \le B$,
$\|\mathrm{multichoose}(z, n)\| \le C n^{\mathrm{Re}(z) - 1}$. -/
theorem exists_norm_multichoose_le {B : ℝ} (hB : 0 ≤ B) :
    ∃ C > 0, ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, ‖z‖ ≤ B →
      ‖Ring.multichoose z n‖ ≤ C * (n : ℝ) ^ (z.re - 1) := by
  obtain ⟨C₁, hC₁, hsub⟩ := exists_norm_multichoose_sub_cpow_mul_inv_Gamma_le hB
  obtain ⟨K₀, hK₀⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    differentiable_one_div_Gamma.continuous.continuousOn
  set K₁ : ℝ := max K₀ 0
  set C : ℝ := C₁ + K₁ + 1
  refine ⟨C, by dsimp only [C, K₁]; positivity, fun n hn z hz ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have h1 := hsub n hn z hz
  have hGz : ‖(Gamma z)⁻¹‖ ≤ K₁ := by
    have hmem : z ∈ Metric.closedBall (0 : ℂ) B := by simpa using hz
    exact (hK₀ z hmem).trans (le_max_left K₀ 0)
  have hmain : ‖(n : ℂ) ^ (z - 1) * (Gamma z)⁻¹‖ ≤ K₁ * (n : ℝ) ^ (z.re - 1) := by
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, one_re, mul_comm]
    exact mul_le_mul_of_nonneg_right hGz (Real.rpow_nonneg hn_pos.le _)
  have hrpow : (n : ℝ) ^ (z.re - 2) ≤ (n : ℝ) ^ (z.re - 1) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have htri : ‖Ring.multichoose z n‖ ≤
      ‖Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Gamma z)⁻¹‖ +
        ‖(n : ℂ) ^ (z - 1) * (Gamma z)⁻¹‖ := by
    simpa using norm_add_le (Ring.multichoose z n - (n : ℂ) ^ (z - 1) * (Gamma z)⁻¹)
      ((n : ℂ) ^ (z - 1) * (Gamma z)⁻¹)
  calc
    ‖Ring.multichoose z n‖ ≤ C₁ * (n : ℝ) ^ (z.re - 2) + K₁ * (n : ℝ) ^ (z.re - 1) :=
      htri.trans (add_le_add h1 hmain)
    _ ≤ C₁ * (n : ℝ) ^ (z.re - 1) + K₁ * (n : ℝ) ^ (z.re - 1) := by gcongr
    _ ≤ C * (n : ℝ) ^ (z.re - 1) := by
      refine (by ring : _ = (C₁ + K₁) * (n : ℝ) ^ (z.re - 1)).trans_le ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
      dsimp only [C]
      linarith

private lemma exists_rpow_mul_pow_le_of_lt_one (s : ℝ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ K > 0, ∀ n : ℕ, (n : ℝ) ^ s * q ^ n ≤ K := by
  have htend : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ s * q ^ n) atTop (𝓝 0) := by
    rcases hq0.eq_or_lt with rfl | hq
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      simp [zero_pow hn]
    · have hb : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq hq1)
      have hexp := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (-Real.log q) hb).comp
        tendsto_natCast_atTop_atTop
      refine hexp.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply, neg_neg]
      rw [show Real.log q * (n : ℝ) = (n : ℝ) * Real.log q by ring,
        Real.exp_nat_mul, Real.exp_log hq]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let K : ℝ := 1 + ∑ n ∈ Finset.range N₁, (n : ℝ) ^ s * q ^ n
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ s * q ^ n := fun n ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s) (pow_nonneg hq0 n)
  have hsum_nonneg : 0 ≤ ∑ n ∈ Finset.range N₁, (n : ℝ) ^ s * q ^ n :=
    Finset.sum_nonneg fun n _ ↦ hterm_nonneg n
  refine ⟨K, by dsimp only [K]; linarith, fun n ↦ ?_⟩
  rcases lt_or_ge n N₁ with hn | hn
  · have hle := Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_range.mpr hn)
    dsimp only [K]
    linarith
  · have hle := (hN₁ n hn).le
    dsimp only [K]
    linarith

/-- Uniform Darboux Cauchy-convolution bound: given $B \ge 0$ and $0 \le \theta < 1$, there exists
$C > 0$ such that for every sequence $c : \mathbb{N} \to \mathbb{C}$ and $M \ge 0$ satisfying
$\|c_k\| \le M \theta^k$ for all $k \in \mathbb{N}$, and for every integer $n \ge 1$ and every
$z \in \mathbb{C}$ with $\|z\| \le B$,
$\|\sum_{m = 0}^n \mathrm{multichoose}(z - 1, m) c_{n - m}\| \le C M n^{\mathrm{Re}(z) - 2}$. -/
theorem exists_norm_sum_multichoose_sub_one_mul_le {B θ : ℝ} (hB : 0 ≤ B) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    ∃ C > 0, ∀ (c : ℕ → ℂ) (M : ℝ), 0 ≤ M → (∀ k : ℕ, ‖c k‖ ≤ M * θ ^ k) →
      ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, ‖z‖ ≤ B →
        ‖∑ m ∈ Finset.range (n + 1), Ring.multichoose (z - 1) m * c (n - m)‖ ≤
          C * M * (n : ℝ) ^ (z.re - 2) := by
  obtain ⟨C₁, hC₁, hmc⟩ := exists_norm_multichoose_le (by positivity : 0 ≤ B + 1)
  set q : ℝ := Real.sqrt θ
  have hq0 : 0 ≤ q := Real.sqrt_nonneg θ
  have hq1 : q < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hθ0 hθ1
  obtain ⟨K₀, hK₀, hdecay0⟩ := exists_rpow_mul_pow_le_of_lt_one (B + 2) hq0 hq1
  obtain ⟨K₁, hK₁, hdecay1⟩ := exists_rpow_mul_pow_le_of_lt_one (2 * B + 3) hq0 hq1
  set C : ℝ := K₀ + C₁ * K₁ + C₁ * (2 : ℝ) ^ (B + 2) * (1 - θ)⁻¹
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  refine ⟨C, by dsimp only [C]; positivity, fun c M hM hc n hn z hz ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
  have hz1 : ‖z - 1‖ ≤ B + 1 := (norm_sub_le z 1).trans (by norm_num; linarith)
  have hz_re_lo : -(B + 2) ≤ z.re - 2 := by
    have h1 := (abs_re_le_norm z).trans hz
    linarith [(abs_le.mp h1).1]
  have hz_re_hi : z.re - 2 ≤ B := by
    have h1 := (abs_re_le_norm z).trans hz
    linarith [(abs_le.mp h1).2]
  have hrpow_base : (n : ℝ) ^ (-(B + 2)) ≤ (n : ℝ) ^ (z.re - 2) :=
    Real.rpow_le_rpow_of_exponent_le hn1 hz_re_lo
  -- Separate `m = 0` from `m = j + 1` (`j ∈ range n`).
  rw [Finset.sum_range_succ']
  have hm0 : ‖Ring.multichoose (z - 1) 0 * c (n - 0)‖ ≤ K₀ * M * (n : ℝ) ^ (z.re - 2) := by
    have hmc0 : Ring.multichoose (z - 1) 0 = 1 := by
      simp [Ring.multichoose_eq_prod_range_div_factorial]
    rw [hmc0, one_mul, Nat.sub_zero]
    have hθ_le_q : θ ≤ q := by
      calc
        θ = q * q := (Real.mul_self_sqrt hθ0).symm
        _ ≤ 1 * q := mul_le_mul_of_nonneg_right hq1.le hq0
        _ = q := one_mul q
    have hpow_q : θ ^ n ≤ K₀ * (n : ℝ) ^ (-(B + 2)) := by
      have h1 : (n : ℝ) ^ (B + 2) * θ ^ n ≤ K₀ :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ0 hθ_le_q n)
          (Real.rpow_nonneg hn_pos.le _)).trans (hdecay0 n)
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn_pos.le (-(B + 2)))
      rwa [mul_right_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
    calc
      ‖c n‖ ≤ M * θ ^ n := hc n
      _ ≤ M * (K₀ * (n : ℝ) ^ (-(B + 2))) := mul_le_mul_of_nonneg_left hpow_q hM
      _ ≤ M * (K₀ * (n : ℝ) ^ (z.re - 2)) := by gcongr
      _ = K₀ * M * (n : ℝ) ^ (z.re - 2) := by ring
  -- Bound each `j ∈ range n` (`m = j + 1 ≥ 1`) by the sum of its small-`m` and large-`m` bounds.
  have hterm : ∀ j ∈ Finset.range n,
      ‖Ring.multichoose (z - 1) (j + 1) * c (n - (j + 1))‖ ≤
        C₁ * M * ((n : ℝ) ^ B * q ^ n) +
          C₁ * (2 : ℝ) ^ (B + 2) * M * (n : ℝ) ^ (z.re - 2) * θ ^ (n - (j + 1)) := by
    intro j hj
    set m : ℕ := j + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le j)
    have hmn : m ≤ n := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hm_rpow_mc : ‖Ring.multichoose (z - 1) m‖ ≤ C₁ * (m : ℝ) ^ (z.re - 2) := by
      simpa [sub_re, one_re, show z.re - 1 - 1 = z.re - 2 by ring] using hmc m hm1 (z - 1) hz1
    have hprod_le : ‖Ring.multichoose (z - 1) m * c (n - m)‖ ≤
        C₁ * (m : ℝ) ^ (z.re - 2) * (M * θ ^ (n - m)) := by
      rw [norm_mul]
      exact mul_le_mul hm_rpow_mc (hc (n - m)) (norm_nonneg _) (by positivity)
    rcases lt_or_ge (2 * m) n with hsmall | hlarge
    · -- Case `2 * m < n`: `2 * (n - m) ≥ n`, so `θ ^ (n - m) = q ^ (2 * (n - m)) ≤ q ^ n`.
      refine hprod_le.trans (le_add_of_le_of_nonneg ?_ (by positivity))
      have hm_le_nB : (m : ℝ) ^ (z.re - 2) ≤ (n : ℝ) ^ B := by
        rcases le_or_gt 0 (z.re - 2) with hnonneg | hneg
        · calc
            (m : ℝ) ^ (z.re - 2) ≤ (n : ℝ) ^ (z.re - 2) :=
              Real.rpow_le_rpow hm_pos.le (Nat.cast_le.mpr hmn) hnonneg
            _ ≤ (n : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hn1 hz_re_hi
        · calc
            (m : ℝ) ^ (z.re - 2) ≤ 1 :=
              Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hm1) hneg.le
            _ ≤ (n : ℝ) ^ B := Real.one_le_rpow hn1 hB
      have hq_pow : θ ^ (n - m) ≤ q ^ n := by
        have hq_sq : θ = q ^ 2 := (Real.sq_sqrt hθ0).symm
        rw [hq_sq, ← pow_mul]
        exact pow_le_pow_of_le_one hq0 hq1.le (by omega)
      calc
        C₁ * (m : ℝ) ^ (z.re - 2) * (M * θ ^ (n - m)) ≤ C₁ * (n : ℝ) ^ B * (M * q ^ n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm_le_nB hC₁.le)
            (mul_le_mul_of_nonneg_left hq_pow hM) (by positivity) (by positivity)
        _ = C₁ * M * ((n : ℝ) ^ B * q ^ n) := by ring
    · -- Case `n ≤ 2 * m`: `n / 2 ≤ m ≤ n`, so `m ^ (z.re - 2) ≤ 2 ^ (B + 2) * n ^ (z.re - 2)`.
      refine hprod_le.trans (le_add_of_nonneg_of_le (by positivity) ?_)
      have hm_rpow : (m : ℝ) ^ (z.re - 2) ≤ (2 : ℝ) ^ (B + 2) * (n : ℝ) ^ (z.re - 2) := by
        rcases le_or_gt 0 (z.re - 2) with hnonneg | hneg
        · calc
            (m : ℝ) ^ (z.re - 2) ≤ (n : ℝ) ^ (z.re - 2) :=
              Real.rpow_le_rpow hm_pos.le (Nat.cast_le.mpr hmn) hnonneg
            _ = 1 * (n : ℝ) ^ (z.re - 2) := (one_mul _).symm
            _ ≤ (2 : ℝ) ^ (B + 2) * (n : ℝ) ^ (z.re - 2) :=
              mul_le_mul_of_nonneg_right
                (Real.one_le_rpow (by norm_num) (by positivity)) (Real.rpow_nonneg hn_pos.le _)
        · have hnhalf : (n : ℝ) / 2 ≤ (m : ℝ) := by
            have h2m : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hlarge
            linarith
          have hdiv_rpow : ((n : ℝ) / 2) ^ (z.re - 2) =
              (2 : ℝ) ^ (2 - z.re) * (n : ℝ) ^ (z.re - 2) := by
            rw [Real.div_rpow hn_pos.le zero_le_two, div_eq_mul_inv,
              ← Real.rpow_neg zero_le_two, show -(z.re - 2) = 2 - z.re by ring, mul_comm]
          have h2_le : (2 : ℝ) ^ (2 - z.re) ≤ (2 : ℝ) ^ (B + 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          calc
            (m : ℝ) ^ (z.re - 2) ≤ ((n : ℝ) / 2) ^ (z.re - 2) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hnhalf hneg.le
            _ = (2 : ℝ) ^ (2 - z.re) * (n : ℝ) ^ (z.re - 2) := hdiv_rpow
            _ ≤ (2 : ℝ) ^ (B + 2) * (n : ℝ) ^ (z.re - 2) :=
              mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hn_pos.le _)
      calc
        C₁ * (m : ℝ) ^ (z.re - 2) * (M * θ ^ (n - m)) ≤
            C₁ * ((2 : ℝ) ^ (B + 2) * (n : ℝ) ^ (z.re - 2)) * (M * θ ^ (n - m)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_rpow hC₁.le) (by positivity)
        _ = C₁ * (2 : ℝ) ^ (B + 2) * M * (n : ℝ) ^ (z.re - 2) * θ ^ (n - m) := by ring
  -- Sum the two bounds over `j ∈ range n`.
  have hsum_small : (n : ℝ) * (C₁ * M * ((n : ℝ) ^ B * q ^ n)) ≤
      C₁ * K₁ * M * (n : ℝ) ^ (z.re - 2) := by
    have h1 : (n : ℝ) * ((n : ℝ) ^ B * q ^ n) ≤ K₁ * (n : ℝ) ^ (-(B + 2)) := by
      have heq : (n : ℝ) * ((n : ℝ) ^ B * q ^ n) * (n : ℝ) ^ (B + 2) =
          (n : ℝ) ^ (2 * B + 3) * q ^ n := by
        have hr1 : (n : ℝ) * (n : ℝ) ^ B = (n : ℝ) ^ (B + 1) := by
          rw [mul_comm, ← Real.rpow_add_one hn_pos.ne']
        calc
          (n : ℝ) * ((n : ℝ) ^ B * q ^ n) * (n : ℝ) ^ (B + 2) =
              ((n : ℝ) * (n : ℝ) ^ B * (n : ℝ) ^ (B + 2)) * q ^ n := by ring
          _ = (n : ℝ) ^ (2 * B + 3) * q ^ n := by
            rw [hr1, ← Real.rpow_add hn_pos]
            congr 2
            ring
      have h2 : (n : ℝ) * ((n : ℝ) ^ B * q ^ n) * (n : ℝ) ^ (B + 2) ≤ K₁ :=
        heq ▸ hdecay1 n
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hn_pos.le (-(B + 2)))
      rwa [mul_assoc, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul
    calc
      (n : ℝ) * (C₁ * M * ((n : ℝ) ^ B * q ^ n)) =
          C₁ * M * ((n : ℝ) * ((n : ℝ) ^ B * q ^ n)) := by ring
      _ ≤ C₁ * M * (K₁ * (n : ℝ) ^ (-(B + 2))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ C₁ * M * (K₁ * (n : ℝ) ^ (z.re - 2)) := by gcongr
      _ = C₁ * K₁ * M * (n : ℝ) ^ (z.re - 2) := by ring
  have hgeom_sum : ∑ j ∈ Finset.range n, θ ^ (n - (j + 1)) ≤ (1 - θ)⁻¹ := by
    have hrefl : ∑ j ∈ Finset.range n, θ ^ (n - (j + 1)) = ∑ k ∈ Finset.range n, θ ^ k := by
      rw [← Finset.sum_range_reflect (fun k ↦ θ ^ k) n]
      exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
    rw [hrefl, ← one_div, le_div_iff₀ h1θ]
    have hgs := geom_sum_mul θ n
    have hpow_nonneg : 0 ≤ θ ^ n := pow_nonneg hθ0 n
    linarith
  have hsum_j : ‖∑ j ∈ Finset.range n, Ring.multichoose (z - 1) (j + 1) * c (n - (j + 1))‖ ≤
      C₁ * K₁ * M * (n : ℝ) ^ (z.re - 2) +
        C₁ * (2 : ℝ) ^ (B + 2) * (1 - θ)⁻¹ * M * (n : ℝ) ^ (z.re - 2) := by
    calc
      ‖∑ j ∈ Finset.range n, Ring.multichoose (z - 1) (j + 1) * c (n - (j + 1))‖ ≤
          ∑ j ∈ Finset.range n, ‖Ring.multichoose (z - 1) (j + 1) * c (n - (j + 1))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range n,
          (C₁ * M * ((n : ℝ) ^ B * q ^ n) +
            C₁ * (2 : ℝ) ^ (B + 2) * M * (n : ℝ) ^ (z.re - 2) * θ ^ (n - (j + 1))) :=
        Finset.sum_le_sum hterm
      _ = (n : ℝ) * (C₁ * M * ((n : ℝ) ^ B * q ^ n)) +
          (C₁ * (2 : ℝ) ^ (B + 2) * M * (n : ℝ) ^ (z.re - 2)) *
            ∑ j ∈ Finset.range n, θ ^ (n - (j + 1)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
      _ ≤ C₁ * K₁ * M * (n : ℝ) ^ (z.re - 2) +
          (C₁ * (2 : ℝ) ^ (B + 2) * M * (n : ℝ) ^ (z.re - 2)) * (1 - θ)⁻¹ :=
        add_le_add hsum_small (mul_le_mul_of_nonneg_left hgeom_sum (by positivity))
      _ = C₁ * K₁ * M * (n : ℝ) ^ (z.re - 2) +
          C₁ * (2 : ℝ) ^ (B + 2) * (1 - θ)⁻¹ * M * (n : ℝ) ^ (z.re - 2) := by ring
  calc
    ‖(∑ j ∈ Finset.range n, Ring.multichoose (z - 1) (j + 1) * c (n - (j + 1))) +
        Ring.multichoose (z - 1) 0 * c (n - 0)‖ ≤
        (C₁ * K₁ * M * (n : ℝ) ^ (z.re - 2) +
          C₁ * (2 : ℝ) ^ (B + 2) * (1 - θ)⁻¹ * M * (n : ℝ) ^ (z.re - 2)) +
        K₀ * M * (n : ℝ) ^ (z.re - 2) := (norm_add_le _ _).trans (add_le_add hsum_j hm0)
    _ = C * M * (n : ℝ) ^ (z.re - 2) := by dsimp only [C]; ring

end Multichoose

end Papers.arxiv_2206_12743
