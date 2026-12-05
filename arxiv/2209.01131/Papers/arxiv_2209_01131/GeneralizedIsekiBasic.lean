module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maher Me'meh, Ali Saraeb, "A generalization
   of Iseki Formula and the transformation of $\theta_1(z, \tau)$", arXiv:2209.01131,
   https://arxiv.org/abs/2209.01131, DOI: https://doi.org/10.46298/hrj.2023.10912. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Generalized Iseki Functional Equation

Formalization of Section 2 (Generalization of Iseki's Formula, Eqs. 2–12) and the boundary
identity (Eq. 20) from Maher Me'meh and Ali Saraeb, *"A generalization of Iseki Formula and the
transformation of $\theta_1(z, \tau)$"*.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `isekiGenLambda` and `isekiGenG0`: the four-variable generalized Iseki series $\Lambda$ and
  Bernoulli polynomial correction $g_0$;
- `summable_isekiGenLambda_term`, `summable_isekiGenLambda_term_dual`, and
  `isekiGenLambda_eq_lambert`: convergence and Lambert-series expansion;
- `fourier_partial_fraction`, `fourier_partial_fraction_neg`, and `partial_fraction_kernel_decomp`:
  the Fourier partial-fraction expansion and algebraic kernel decomposition;
- `aeval_bernoulli_one`, `inv_re_pos`, `exp_neg_two_pi_re_lt_one`, `norm_exp_real_mul`,
  `continuous_cexp_const_mul`: helper identities;
- `theorem_1`: the generalized four-variable Iseki functional equation;
- `iseki_three_var_specialization`, `isekiGenLambda_boundary_eq_20`, and `theorem_1_nonvacuous`:
  the three-variable specialization at $\theta = 0$, the $\beta = 0, \alpha \to 1^-$ boundary
  identity, and an explicit non-vacuity witness.
-/

@[expose] public section

namespace Papers.arxiv_2209_01131

open scoped Topology
open Complex Filter MeasureTheory

/-! ### Section 1: Generalized Iseki Series and Bernoulli Correction (Eqs. 3–4) -/

/-- The four-variable generalized Iseki series
$$\Lambda(\alpha, \beta, w, \theta) = -\sum_{n=0}^{\infty} \Bigl(\log\bigl(1 - e^{2\pi i\theta}
e^{-2\pi((n+\alpha)w - i\beta)}\bigr) + \log\bigl(1 - e^{-2\pi i\theta}
e^{-2\pi((n+1-\alpha)w + i\beta)}\bigr)\Bigr)$$
of Me'meh–Saraeb (Eq. 3). Taking `θ : ℂ` accommodates both real `θ` on the left-hand side of
Theorem 1 and complex `-I * θ / w` on the right-hand side. -/
noncomputable def isekiGenLambda (α β : ℝ) (w : ℂ) (θ : ℂ) : ℂ :=
  -∑' n : ℕ,
    (Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * θ) *
      Complex.exp (-2 * Real.pi * (((n : ℂ) + α) * w - Complex.I * β))) +
     Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * θ) *
      Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - α) * w + Complex.I * β))))

/-- Defining equation for `isekiGenLambda`. -/
theorem isekiGenLambda_def (α β : ℝ) (w : ℂ) (θ : ℂ) :
    isekiGenLambda α β w θ =
      -∑' n : ℕ,
        (Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * θ) *
          Complex.exp (-2 * Real.pi * (((n : ℂ) + α) * w - Complex.I * β))) +
         Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * θ) *
          Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - α) * w + Complex.I * β)))) := rfl

/-- The Bernoulli polynomial correction term
$$g_0(\alpha, \beta, w, \theta) = \frac{\pi}{w} B_2(\beta + \theta) - \pi w B_2(\alpha)
+ 2\pi i B_1(\alpha) B_1(\beta + \theta)$$
of Me'meh–Saraeb (Eq. 4). -/
noncomputable def isekiGenG0 (α β : ℝ) (w : ℂ) (θ : ℂ) : ℂ :=
  (Real.pi : ℂ) / w * Polynomial.aeval ((β : ℂ) + θ) (Polynomial.bernoulli 2) -
    (Real.pi : ℂ) * w * Polynomial.aeval (α : ℂ) (Polynomial.bernoulli 2) +
    2 * Real.pi * Complex.I *
      Polynomial.aeval (α : ℂ) (Polynomial.bernoulli 1) *
      Polynomial.aeval ((β : ℂ) + θ) (Polynomial.bernoulli 1)

/-- Defining equation for `isekiGenG0`. -/
theorem isekiGenG0_def (α β : ℝ) (w : ℂ) (θ : ℂ) :
    isekiGenG0 α β w θ =
      (Real.pi : ℂ) / w * Polynomial.aeval ((β : ℂ) + θ) (Polynomial.bernoulli 2) -
        (Real.pi : ℂ) * w * Polynomial.aeval (α : ℂ) (Polynomial.bernoulli 2) +
        2 * Real.pi * Complex.I *
          Polynomial.aeval (α : ℂ) (Polynomial.bernoulli 1) *
          Polynomial.aeval ((β : ℂ) + θ) (Polynomial.bernoulli 1) := rfl

lemma aeval_bernoulli_one (z : ℂ) : Polynomial.aeval z (Polynomial.bernoulli 1) = z - 1 / 2 := by
  simp [Polynomial.bernoulli_one, sub_eq_add_neg]
lemma aeval_bernoulli_two (z : ℂ) :
    Polynomial.aeval z (Polynomial.bernoulli 2) = z ^ 2 - z + 1 / 6 := by
  have hb :
      Polynomial.bernoulli 2 = Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (1 / 6 : ℚ) := by
    rw [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hb2 : _root_.bernoulli 2 = (1 / 6 : ℚ) := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_two]
    simp only [bernoulli_zero, bernoulli_one, hb2, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.choose_self, Nat.cast_one, Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub, Nat.sub_self,
      Polynomial.monomial_zero_left]
    ext n; rcases n with _ | _ | _ | n <;> simp [Polynomial.coeff_monomial, Polynomial.coeff_X]
  rw [hb]; simp

/-! ### Section 2: Convergence and Lambert-Series Expansion (Eq. 8) -/

/-- Complex exponential character $e^{2\pi i z}$. -/
noncomputable def e2pi (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)
theorem e2pi_def (z : ℂ) : e2pi z = Complex.exp (2 * Real.pi * Complex.I * z) := rfl
lemma cexp_eq_of_eq {a b : ℂ} (h : a = b) : Complex.exp a = Complex.exp b :=
  congr_arg Complex.exp h
lemma e2pi_add (x y : ℂ) : e2pi (x + y) = e2pi x * e2pi y := by
   simp [e2pi, mul_add, Complex.exp_add]
private lemma e2pi_neg (x : ℂ) : e2pi (-x) = (e2pi x)⁻¹ := by simp [e2pi, mul_neg, Complex.exp_neg]
lemma e2pi_int (n : ℤ) : e2pi (n : ℂ) = 1 := by
  rw [show e2pi (n : ℂ) = Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) from
    cexp_eq_of_eq (by ring), Complex.exp_int_mul_two_pi_mul_I]
private lemma norm_e2pi_real (x : ℝ) : ‖e2pi (x : ℂ)‖ = 1 := by
  rw [show e2pi (x : ℂ) = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) from
    cexp_eq_of_eq (by push_cast; ring), Complex.norm_exp_ofReal_mul_I]
lemma norm_e2pi_real_mul (a b : ℝ) : ‖e2pi ((a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [← Complex.ofReal_mul]; exact norm_e2pi_real (a * b)
private lemma e2pi_one_sub (x : ℂ) : e2pi (1 - x) = e2pi (-x) := by
  rw [show (1 : ℂ) - x = (1 : ℤ) + (-x) by push_cast; ring, e2pi_add, e2pi_int, one_mul]
lemma ne_zero_of_im_ne {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := fun h0 => h (by simp [h0])
lemma ne_zero_of_re_ne {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := fun h0 => h (by simp [h0])
lemma inv_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
  rw [Complex.inv_re]; exact div_pos hw (Complex.normSq_pos.mpr (ne_zero_of_re_ne hw.ne'))
lemma exp_neg_two_pi_re_lt_one {w : ℂ} (hw : 0 < w.re) :
    Real.exp (-2 * Real.pi * w.re) < 1 := by
  rw [Real.exp_lt_one_iff]; linarith [show 0 < 2 * Real.pi * w.re by positivity]
lemma exp_term_left_eq (α β θ : ℝ) (w : ℂ) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) *
      Complex.exp (-2 * Real.pi * (((n : ℂ) + α) * w - Complex.I * β)) =
    e2pi ((β : ℂ) + θ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + α) * w) := by
  rw [← Complex.exp_add]; simp only [e2pi, ← Complex.exp_add]; exact cexp_eq_of_eq (by ring)
lemma exp_term_right_eq (α β θ : ℝ) (w : ℂ) (n : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) *
      Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - α) * w + Complex.I * β)) =
    e2pi (-((β : ℂ) + θ)) * Complex.exp (-2 * Real.pi * ((n : ℂ) + 1 - α) * w) := by
  rw [← Complex.exp_add]; simp only [e2pi, ← Complex.exp_add]; exact cexp_eq_of_eq (by ring)
lemma exp_dual_left_eq (α β θ : ℝ) (w : ℂ) (n : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (-Complex.I * (θ : ℂ) / w)) *
      Complex.exp (-2 * Real.pi * (((n : ℂ) + (1 - β : ℝ)) * w⁻¹ - Complex.I * α)) =
    e2pi (α : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + (1 - (β + θ) : ℝ)) * w⁻¹) := by
  rw [← Complex.exp_add]; simp only [e2pi, ← Complex.exp_add, div_eq_mul_inv]
  apply cexp_eq_of_eq; push_cast
  linear_combination -2 * (Real.pi : ℂ) * (θ : ℂ) * w⁻¹ * Complex.I_sq
lemma exp_dual_right_eq (α β θ : ℝ) (w : ℂ) (n : ℕ) :
    Complex.exp (-2 * Real.pi * Complex.I * (-Complex.I * (θ : ℂ) / w)) *
      Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - (1 - β : ℝ)) * w⁻¹ + Complex.I * α)) =
    e2pi (-(α : ℂ)) * Complex.exp (-2 * Real.pi * ((n : ℂ) + (β + θ : ℝ)) * w⁻¹) := by
  rw [← Complex.exp_add]; simp only [e2pi, ← Complex.exp_add, div_eq_mul_inv]
  apply cexp_eq_of_eq; push_cast
  linear_combination 2 * (Real.pi : ℂ) * (θ : ℂ) * w⁻¹ * Complex.I_sq
lemma norm_exp_real_mul (r : ℝ) (w : ℂ) :
    ‖Complex.exp ((r : ℂ) * w)‖ = Real.exp (r * w.re) := by
  rw [Complex.norm_exp, Complex.re_ofReal_mul]
private lemma norm_exp_shift_eq (x : ℝ) (w : ℂ) (n : ℕ) :
    ‖Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w)‖ = Real.exp (-2 * Real.pi * (n + x) * w.re) :=
      by
  rw [show -2 * (Real.pi : ℂ) * ((n : ℂ) + (x : ℂ)) * w =
    ((-2 * Real.pi * ((n : ℝ) + x) : ℝ) : ℂ) * w by push_cast; ring, norm_exp_real_mul]
private lemma norm_exp_nat_mul_neg (m : ℕ) (w : ℂ) :
    ‖Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)‖ =
      Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) := by simpa using norm_exp_shift_eq 1 w m
private lemma norm_exp_nat_mul_pos (m : ℕ) (w : ℂ) :
    ‖Complex.exp (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)‖ =
      Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) := by
  rw [show 2 * (Real.pi : ℂ) * ((m + 1 : ℕ) : ℂ) * w =
    ((2 * Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * w by push_cast; ring, norm_exp_real_mul]
lemma one_sub_exp_nat_neg_norm_ge {w : ℂ} (hw : 0 < w.re) (m : ℕ) :
    1 - Real.exp (-2 * Real.pi * w.re) ≤
      ‖1 - Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)‖ := by
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have h2piw : 0 < 2 * Real.pi * w.re := by positivity
  have hle : ‖Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)‖ ≤
      Real.exp (-2 * Real.pi * w.re) := by rw [norm_exp_nat_mul_neg, Real.exp_le_exp]; nlinarith
  have hsub := norm_sub_norm_le (1 : ℂ) (Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w))
  rw [norm_one] at hsub; linarith
lemma one_sub_exp_nat_pos_norm_ge {w : ℂ} (hw : 0 < w.re) (m : ℕ) :
    (1 - Real.exp (-2 * Real.pi * w.re)) * Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) ≤
      ‖1 - Complex.exp (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)‖ := by
  have h1 : (1 : ℝ) ≤ Real.exp (2 * Real.pi * (m : ℝ) * w.re) := Real.one_le_exp (by positivity)
  have heq :
      (1 - Real.exp (-2 * Real.pi * w.re)) * Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) =
      Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) - Real.exp (2 * Real.pi * (m : ℝ) * w.re) :=
        by
    rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; push_cast; ring
  have hsub := norm_sub_norm_le (Complex.exp (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)) (1 : ℂ)
  rw [norm_exp_nat_mul_pos, norm_one, norm_sub_rev] at hsub; linarith
private lemma norm_log_one_sub_le_of_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z)‖ ≤ ‖z‖ * (1 - ‖z‖)⁻¹ := by
  simpa [Complex.logTaylor_succ, Complex.logTaylor_zero, sub_eq_add_neg] using
    Complex.norm_log_sub_logTaylor_le 0 (z := -z) (by simpa using hz)
lemma slitPlane_one_sub_e2pi_exp_shift {x : ℝ} (hx : 0 < x) (γ : ℝ)
    {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    1 - e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w) ∈ Complex.slitPlane := by
  rw [sub_eq_add_neg]; apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg, norm_mul, norm_e2pi_real, one_mul, norm_exp_shift_eq, Real.exp_lt_one_iff]
  linarith [show 0 < 2 * Real.pi * ((n : ℝ) + x) * w.re by positivity]
lemma continuousAt_log_of_slitPlane {g : ℝ → ℂ} {x₀ : ℝ}
    (hg : ContinuousAt g x₀) (hs : g x₀ ∈ Complex.slitPlane) :
    ContinuousAt (fun x : ℝ => Complex.log (g x)) x₀ :=
  (Complex.hasDerivAt_log hs).continuousAt.comp hg
lemma continuous_log_of_slitPlane {α : Type*} [TopologicalSpace α] {g : α → ℂ}
    (hg : Continuous g) (hs : ∀ x, g x ∈ Complex.slitPlane) :
    Continuous (fun x => Complex.log (g x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (Complex.hasDerivAt_log (hs x)).continuousAt.comp hg.continuousAt
private lemma hasDerivAt_log_comp_real {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) (hs : g t ∈ Complex.slitPlane) :
    HasDerivAt (fun s : ℝ => Complex.log (g s)) ((g t)⁻¹ * g') t := by
  simpa [Function.comp_def] using (Complex.hasDerivAt_log hs).comp t hg
lemma norm_log_e2pi_exp_shift_le {c x : ℝ} (hc0 : 0 < c) (hcx : c ≤ x)
    (γ : ℝ) {w : ℂ} (hw : 0 < w.re) (n : ℕ) :
    ‖Complex.log (1 - e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w))‖ ≤
      Real.exp (-2 * Real.pi * c * w.re) * (1 - Real.exp (-2 * Real.pi * c * w.re))⁻¹ *
        Real.exp (-2 * Real.pi * w.re) ^ n := by
  set r0 : ℝ := Real.exp (-2 * Real.pi * c * w.re); set q : ℝ := Real.exp (-2 * Real.pi * w.re)
  have h2piw : 0 < 2 * Real.pi * w.re := by positivity
  have hr0_lt : r0 < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
  have hq0 : 0 ≤ q := Real.exp_nonneg _; have hq1 : q < 1 := exp_neg_two_pi_re_lt_one hw
  set z : ℂ := e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w)
  have hz_norm : ‖z‖ ≤ r0 * q ^ n := by
    simp only [z, norm_mul, norm_e2pi_real, one_mul, norm_exp_shift_eq, r0, q]
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]; nlinarith
  have hle_r0 : ‖z‖ ≤ r0 :=
    hz_norm.trans (mul_le_of_le_one_right (Real.exp_nonneg _) (pow_le_one₀ hq0 hq1.le))
  calc ‖Complex.log (1 - z)‖ ≤ ‖z‖ * (1 - ‖z‖)⁻¹ :=
        norm_log_one_sub_le_of_lt_one (lt_of_le_of_lt hle_r0 hr0_lt)
    _ ≤ (r0 * q ^ n) * (1 - r0)⁻¹ :=
        mul_le_mul hz_norm (inv_anti₀ (sub_pos.mpr hr0_lt) (sub_le_sub_left hle_r0 1))
          (inv_nonneg.mpr (sub_nonneg.mpr (le_trans hle_r0 hr0_lt.le)))
          (mul_nonneg (Real.exp_nonneg _) (pow_nonneg hq0 _))
    _ = r0 * (1 - r0)⁻¹ * q ^ n := by ring
lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (Complex.exp (c * (t : ℂ)) * c) t := by
  simpa [Function.comp_def] using
    (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c)
lemma continuous_cexp_const_mul (c : ℂ) :
    Continuous fun t : ℝ => Complex.exp (c * (t : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
lemma summable_log_exp_shift {x γ : ℝ} (hx : 0 < x) {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n : ℕ =>
      Complex.log (1 - e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w))) := by
  set r0 : ℝ := Real.exp (-2 * Real.pi * x * w.re)
  exact Summable.of_norm_bounded
    (g := fun n : ℕ => r0 * (1 - r0)⁻¹ * Real.exp (-2 * Real.pi * w.re) ^ n)
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) (exp_neg_two_pi_re_lt_one hw)).mul_left _)
    fun n => norm_log_e2pi_exp_shift_le hx le_rfl γ hw n

/-- Summability of the defining series of `isekiGenLambda α β w (θ : ℂ)` when `0 < α < 1`,
`0 < w.re`, and `θ : ℝ`. -/
theorem summable_isekiGenLambda_term {α β θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n : ℕ =>
      Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) *
        Complex.exp (-2 * Real.pi * (((n : ℂ) + α) * w - Complex.I * β))) +
      Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) *
        Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - α) * w + Complex.I * β)))) := by
  convert (summable_log_exp_shift (γ := β + θ) hα0 hw).add
    (summable_log_exp_shift (γ := -(β + θ)) (sub_pos.mpr hα1) hw) using 1; ext n
  rw [exp_term_left_eq, exp_term_right_eq, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_add]
  congr 4; exact cexp_eq_of_eq (by push_cast; ring)

/-- Summability of the dual series `isekiGenLambda (1 - β) α w⁻¹ (-Complex.I * (θ : ℂ) / w)` when
`0 < β + θ < 1` and `0 < w.re`. -/
theorem summable_isekiGenLambda_term_dual {α β θ : ℝ} (hβθ0 : 0 < β + θ) (hβθ1 : β + θ < 1)
    {w : ℂ} (hw : 0 < w.re) :
    Summable (fun n : ℕ =>
      Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (-Complex.I * (θ : ℂ) / w)) *
        Complex.exp (-2 * Real.pi * (((n : ℂ) + (1 - β : ℝ)) * w⁻¹ - Complex.I * α))) +
      Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (-Complex.I * (θ : ℂ) / w)) *
        Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - (1 - β : ℝ)) * w⁻¹ + Complex.I * α)))) := by
  have hw' := inv_re_pos hw
  convert (summable_log_exp_shift (γ := α) (sub_pos.mpr hβθ1) hw').add
    (summable_log_exp_shift (γ := -α) hβθ0 hw') using 1; ext n
  rw [exp_dual_left_eq, exp_dual_right_eq, Complex.ofReal_neg]

/-- Geometric Lambert-series summand $\frac{e^{-2\pi s(m+1)xw}}{1 - e^{-2\pi s(m+1)w}}$
for index $m \in \mathbb{N}$ (Eq. 8). -/
noncomputable def lambertRatio (s : ℂ) (x : ℝ) (w : ℂ) (m : ℕ) : ℂ :=
  Complex.exp (-s * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w) /
    (1 - Complex.exp (-s * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w))
theorem lambertRatio_def (s : ℂ) (x : ℝ) (w : ℂ) (m : ℕ) :
    lambertRatio s x w m = Complex.exp (-s * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w) /
      (1 - Complex.exp (-s * 2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)) := rfl
private lemma sum_log_exp_shift_eq_lambert {x γ : ℝ} (hx : 0 < x) {w : ℂ} (hw : 0 < w.re) :
    -∑' n : ℕ, Complex.log (1 - e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w)) =
      ∑' m : ℕ, e2pi (((m + 1 : ℕ) : ℂ) * (γ : ℂ)) / ((m + 1 : ℕ) : ℂ) *
        lambertRatio 1 x w m := by
  let f : ℕ × ℕ → ℂ := fun p =>
    (e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((p.1 : ℂ) + x) * w)) ^ (p.2 + 1) /
      ((p.2 + 1 : ℕ) : ℂ)
  set c : ℝ := min x 1; have hc0 : 0 < c := lt_min hx zero_lt_one
  set q : ℝ := Real.exp (-2 * Real.pi * c * w.re); have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := by
    rw [Real.exp_lt_one_iff]; linarith [show 0 < 2 * Real.pi * c * w.re by positivity]
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded (g := fun p : ℕ × ℕ => q ^ p.1 * q ^ (p.2 + 1))
      (Summable.mul_of_nonneg (summable_geometric_of_lt_one hq0 hq1)
        ((summable_geometric_of_lt_one hq0 hq1).comp_injective (add_left_injective 1))
        (fun _ => pow_nonneg hq0 _) (fun _ => pow_nonneg hq0 _)) fun p => ?_
    have hden : (1 : ℝ) ≤ ‖((p.2 + 1 : ℕ) : ℂ)‖ := by
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos p.2
    have h2piw : 0 < 2 * Real.pi * w.re := by positivity
    have hmul : c * ((p.1 : ℝ) + ((p.2 + 1 : ℕ) : ℝ)) ≤ ((p.2 + 1 : ℕ) : ℝ) * ((p.1 : ℝ) + x) := by
      have := min_le_left x 1; have := min_le_right x 1
      have : (1 : ℝ) ≤ ((p.2 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos p.2
      have : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1; nlinarith
    calc ‖f p‖ ≤ Real.exp (-2 * Real.pi * ((p.1 : ℝ) + x) * w.re) ^ (p.2 + 1) := by
          simp only [f, norm_div, norm_pow, norm_mul, norm_e2pi_real, one_mul, norm_exp_shift_eq]
          exact div_le_self (pow_nonneg (Real.exp_nonneg _) _) hden
      _ = Real.exp (-2 * Real.pi * (((p.2 + 1 : ℕ) : ℝ) * ((p.1 : ℝ) + x)) * w.re) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ q ^ p.1 * q ^ (p.2 + 1) := by
          simp only [q, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
          have := mul_le_mul_of_nonneg_left hmul h2piw.le; push_cast at this ⊢; linarith
  have hLHS :
      -∑' n : ℕ, Complex.log (1 - e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w)) =
      ∑' n : ℕ, ∑' m : ℕ, f (n, m) := by
    rw [← tsum_neg]; congr 1; ext n
    have hzn : ‖e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w)‖ < 1 := by
      rw [norm_mul, norm_e2pi_real, one_mul, norm_exp_shift_eq, Real.exp_lt_one_iff]
      linarith [show 0 < 2 * Real.pi * ((n : ℝ) + x) * w.re by positivity]
    simpa only [f, Nat.cast_add,
      Nat.cast_one] using (Complex.hasSum_taylorSeries_neg_log' hzn).tsum_eq.symm
  have hRHS : ∑' m : ℕ, ∑' n : ℕ, f (n, m) =
      ∑' m : ℕ, e2pi (((m + 1 : ℕ) : ℂ) * (γ : ℂ)) / ((m + 1 : ℕ) : ℂ) *
        lambertRatio 1 x w m := by
    congr 1; ext m; set r : ℂ := Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w)
    have hr : ‖r‖ < 1 := by
      simp only [r, norm_exp_nat_mul_neg, Real.exp_lt_one_iff]
      linarith [show 0 < 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re by positivity]
    have hterm : ∀ n : ℕ, f (n, m) = (e2pi (((m + 1 : ℕ) : ℂ) * (γ : ℂ)) / ((m + 1 : ℕ) : ℂ) *
        Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w)) * r ^ n := fun n => by
      have h1 : (e2pi (γ : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + x) * w)) ^ (m + 1) =
          e2pi (((m + 1 : ℕ) : ℂ) * (γ : ℂ)) *
            Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (x : ℂ) * w) * r ^ n := by
        simp only [e2pi, r, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [f, h1]; ring
    simp_rw [hterm]; rw [tsum_mul_left, (hasSum_geometric_of_norm_lt_one hr).tsum_eq]
    simp only [lambertRatio, r, neg_mul, one_mul]; ring
  rw [hLHS, ← hRHS]
  exact (hf_sum.tsum_comm' (fun n => hf_sum.comp_injective (Prod.mk_right_injective n))
    (fun m => hf_sum.comp_injective (Prod.mk_left_injective m))).symm

/-- Lambert-series expansion of `isekiGenLambda α β w (θ : ℂ)` (Me'meh–Saraeb, Eq. 8):
$$\Lambda(\alpha, \beta, w, \theta) = \sum_{m=1}^{\infty} \frac{e^{2\pi i m(\beta+\theta)}}{m}
\frac{e^{-2\pi m\alpha w}}{1 - e^{-2\pi m w}} - \sum_{m=1}^{\infty}
\frac{e^{-2\pi i m(\beta+\theta)}}{m} \frac{e^{2\pi m\alpha w}}{1 - e^{2\pi m w}}.$$ -/
theorem isekiGenLambda_eq_lambert {α β θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {w : ℂ} (hw : 0 < w.re) :
    isekiGenLambda α β w (θ : ℂ) =
      ∑' m : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * ((β : ℂ) + θ)) /
          ((m + 1 : ℕ) : ℂ) * (Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * α * w) /
            (1 - Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w))) -
      ∑' m : ℕ, Complex.exp (-2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * ((β : ℂ) + θ)) /
          ((m + 1 : ℕ) : ℂ) * (Complex.exp (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * α * w) /
            (1 - Complex.exp (2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w))) := by
  have h1 := summable_log_exp_shift (γ := β + θ) hα0 hw
  have h2 := summable_log_exp_shift (γ := -(β + θ)) (sub_pos.mpr hα1) hw
  rw [isekiGenLambda_def]
  have h2' : Summable (fun n : ℕ =>
      Complex.log (1 - e2pi ((-(β + θ) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * ((n : ℂ) + 1 - α) * w))) := by
    convert h2 using 2 with n; congr 3; exact cexp_eq_of_eq (by push_cast; ring)
  have hcongr :
      (fun n : ℕ =>
        Complex.log (1 - Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) *
          Complex.exp (-2 * Real.pi * (((n : ℂ) + α) * w - Complex.I * β))) +
        Complex.log (1 - Complex.exp (-2 * Real.pi * Complex.I * (θ : ℂ)) *
          Complex.exp (-2 * Real.pi * (((n : ℂ) + 1 - α) * w + Complex.I * β)))) =
      (fun n : ℕ =>
        Complex.log (1 - e2pi ((β + θ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * ((n : ℂ) + α) * w)) +
        Complex.log (1 - e2pi ((-(β + θ) : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * ((n : ℂ) + 1 - α) * w))) := by
    ext n
    rw [exp_term_left_eq, exp_term_right_eq, Complex.ofReal_add, Complex.ofReal_neg,
      Complex.ofReal_add]
  have h2_eq :
      -∑' n : ℕ, Complex.log (1 - e2pi ((-(β + θ) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * ((n : ℂ) + 1 - α) * w)) =
      -∑' n : ℕ, Complex.log (1 - e2pi ((-(β + θ) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * ((n : ℂ) + (1 - α : ℝ)) * w)) :=
    congr_arg Neg.neg (tsum_congr fun n => by congr 3; exact cexp_eq_of_eq (by push_cast; ring))
  rw [hcongr, h1.tsum_add h2', neg_add, h2_eq, sum_log_exp_shift_eq_lambert hα0 hw,
    sum_log_exp_shift_eq_lambert (sub_pos.mpr hα1) hw]
  have hpos_eq :
      (fun m : ℕ => e2pi (((m + 1 : ℕ) : ℂ) * ((β + θ : ℝ) : ℂ)) / ((m + 1 : ℕ) : ℂ) *
        lambertRatio 1 α w m) =
      fun m : ℕ => Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * ((β : ℂ) + θ)) /
        ((m + 1 : ℕ) : ℂ) * (Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * (α : ℂ) * w) /
          (1 - Complex.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℂ) * w))) :=
    funext fun m => by
      simp only [e2pi, lambertRatio, Complex.ofReal_add, neg_mul, one_mul]
      congr 2; exact cexp_eq_of_eq (by ring)
  rw [hpos_eq]; conv_rhs => rw [sub_eq_add_neg]
  congr 1; rw [← tsum_neg]; congr 1; ext m; rw [← neg_mul]
  set M : ℂ := ((m + 1 : ℕ) : ℂ)
  rw [show e2pi (M * (((-(β + θ) : ℝ) : ℂ))) =
    Complex.exp (-2 * Real.pi * Complex.I * M * ((β : ℂ) + θ)) from by
      simp only [e2pi]; exact cexp_eq_of_eq (by push_cast; ring)]
  have h1q : 0 < 1 - Real.exp (-2 * Real.pi * w.re) := sub_pos.mpr (exp_neg_two_pi_re_lt_one hw)
  have hden_ne : 1 - Complex.exp (2 * Real.pi * M * w) ≠ 0 := fun h0 => by
    have := one_sub_exp_nat_pos_norm_ge hw m; rw [h0, norm_zero] at this
    have : 0 < Real.exp (2 * Real.pi * ((m + 1 : ℕ) : ℝ) * w.re) := Real.exp_pos _; nlinarith
  have hden_ne' : 1 - Complex.exp (-2 * Real.pi * M * w) ≠ 0 := fun h0 => by
    have := one_sub_exp_nat_neg_norm_ge hw m; rw [h0, norm_zero] at this; linarith
  have hexp_ratio :
      lambertRatio 1 (1 - α) w m =
      -(Complex.exp (2 * Real.pi * M * (α : ℂ) * w) / (1 - Complex.exp (2 * Real.pi * M * w))) := by
    simp only [lambertRatio, neg_mul, one_mul]
    change Complex.exp (-(2 * Real.pi * M * ((1 - α : ℝ) : ℂ) * w)) /
      (1 - Complex.exp (-(2 * Real.pi * M * w))) = _
    rw [show -(2 * Real.pi * M * w) = -2 * Real.pi * M * w by ring, div_eq_iff hden_ne',
      neg_mul (Complex.exp _ / _), eq_neg_iff_add_eq_zero, div_mul_eq_mul_div]
    have hprod2 :
        Complex.exp (2 * Real.pi * M * (α : ℂ) * w) * (1 - Complex.exp (-2 * Real.pi * M * w)) =
        Complex.exp (2 * Real.pi * M * (α : ℂ) * w) -
          Complex.exp (-2 * Real.pi * M * ((1 - α : ℝ) : ℂ) * w) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; exact cexp_eq_of_eq (by push_cast; ring)
    rw [hprod2]; field_simp [hden_ne]; rw [mul_sub, ← Complex.exp_add]
    rw [show -(2 * Real.pi * M * ((1 - α : ℝ) : ℂ) * w) + 2 * Real.pi * M * w =
      2 * Real.pi * M * w * (α : ℂ) by push_cast; ring]; ring
  rw [hexp_ratio]; ring

/-! ### Section 3: Fourier Partial-Fraction Expansion & Kernel Decomposition (Eqs. 5–7) -/

/-- Algebraic kernel partial-fraction identity (Me'meh–Saraeb, Eq. 7):
$$\frac{1}{m(wmi - n)} = -\frac{1}{mn} + \frac{w}{n(ni + wm)}.$$ -/
theorem partial_fraction_kernel_decomp {m n w : ℂ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hw1 : w * m * Complex.I - n ≠ 0) (hw2 : n * Complex.I + w * m ≠ 0) :
    1 / (m * (w * m * Complex.I - n)) =
      -(1 / (m * n)) + w / (n * (n * Complex.I + w * m)) := by
  rw [neg_div', div_add_div _ _ (mul_ne_zero hm hn) (mul_ne_zero hn hw2),
    div_eq_div_iff (mul_ne_zero hm hw1) (mul_ne_zero (mul_ne_zero hm hn) (mul_ne_zero hn hw2))]
  ring_nf; simp only [Complex.I_sq]; ring

lemma one_sub_e2pi_mem_slitPlane {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - e2pi (x : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have heq : e2pi (x : ℂ) =
      (Real.cos (2 * Real.pi * x) : ℂ) + (Real.sin (2 * Real.pi * x) : ℂ) * Complex.I := by
    simp only [e2pi, show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) =
      ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
  by_cases hsin : Real.sin (2 * Real.pi * x) = 0
  · left
    have hre : (1 - e2pi (x : ℂ)).re = 1 - Real.cos (2 * Real.pi * x) := by
      rw [heq]; simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]; ring
    rw [hre]
    have hcos_sq : Real.cos (2 * Real.pi * x) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (2 * Real.pi * x); nlinarith
    have hcos_ne : Real.cos (2 * Real.pi * x) ≠ 1 := by
      intro hc1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp
        (show Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) = 1 by
          change e2pi (x : ℂ) = 1; rw [heq, hc1, hsin]; simp)
      have h1 : (2 * Real.pi * x : ℝ) = (k : ℝ) * (2 * Real.pi) :=
        Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero (by
          calc ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I * (x : ℂ) := by
                push_cast; ring
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
            _ = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring))
      have h2pi : 0 < 2 * Real.pi := by positivity
      rcases le_or_gt k 0 with hk0 | hk1
      · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0; nlinarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        nlinarith
    rcases sq_eq_one_iff.mp hcos_sq with h | h
    · exact absurd h hcos_ne
    · linarith
  · right
    have him : (1 - e2pi (x : ℂ)).im = -Real.sin (2 * Real.pi * x) := by
      rw [heq]; simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]; ring
    rw [him]; exact neg_ne_zero.mpr hsin

lemma one_sub_e2pi_neg_mem_slitPlane {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - e2pi (-(x : ℂ)) ∈ Complex.slitPlane := by
  have h1x := one_sub_e2pi_mem_slitPlane (sub_pos.mpr hx1) (sub_lt_self 1 hx0)
  rwa [← show e2pi ((1 - x : ℝ) : ℂ) = e2pi (-(x : ℂ)) by push_cast; exact e2pi_one_sub (x : ℂ)]

lemma log_one_sub_e2pi_sub_conj {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    -Complex.log (1 - e2pi (x : ℂ)) + Complex.log (1 - e2pi (-(x : ℂ))) =
      -2 * Real.pi * Complex.I * (bernoulliFun 1 x : ℂ) := by
  let f : ℝ → ℂ := fun t =>
    -Complex.log (1 - e2pi (t : ℂ)) + Complex.log (1 - e2pi (-(t : ℂ))) +
      2 * Real.pi * Complex.I * (bernoulliFun 1 t : ℂ)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f 0 t := fun t ⟨ht0, ht1⟩ => by
    have hslit1 := one_sub_e2pi_mem_slitPlane ht0 ht1
    have hslit2 := one_sub_e2pi_neg_mem_slitPlane ht0 ht1
    have he1 := hasDerivAt_cexp_const_mul (2 * Real.pi * Complex.I) t
    have he2 : HasDerivAt (fun s : ℝ => e2pi (-(s : ℂ)))
        (e2pi (-(t : ℂ)) * (-2 * Real.pi * Complex.I)) t := by
      have h1 : (fun s : ℝ => e2pi (-(s : ℂ))) =
          fun s : ℝ => Complex.exp ((-2 * Real.pi * Complex.I) * (s : ℂ)) :=
        funext fun s => by simp only [e2pi]; exact cexp_eq_of_eq (by ring)
      rw [h1]; exact (hasDerivAt_cexp_const_mul (-2 * Real.pi * Complex.I) t).congr_deriv
        (by simp only [e2pi]; exact congr_arg₂ (· * ·) (cexp_eq_of_eq (by ring)) rfl)
    have hlog1 : HasDerivAt (fun s : ℝ => -Complex.log (1 - e2pi (s : ℂ)))
        ((2 * Real.pi * Complex.I * e2pi (t : ℂ)) / (1 - e2pi (t : ℂ))) t :=
      (hasDerivAt_log_comp_real (he1.const_sub 1) hslit1).neg.congr_deriv
        (by dsimp only [e2pi]; ring)
    have hlog2 : HasDerivAt (fun s : ℝ => Complex.log (1 - e2pi (-(s : ℂ))))
        ((2 * Real.pi * Complex.I * e2pi (-(t : ℂ))) / (1 - e2pi (-(t : ℂ)))) t :=
      (hasDerivAt_log_comp_real (he2.const_sub 1) hslit2).congr_deriv
        (by dsimp only [e2pi]; ring)
    have hb1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * (bernoulliFun 1 s : ℂ))
        (2 * Real.pi * Complex.I) t := by
      have h1 : HasDerivAt (fun s : ℝ => (bernoulliFun 1 s : ℂ)) 1 t := by
        rw [show (fun s : ℝ => (bernoulliFun 1 s : ℂ)) = fun s : ℝ => (s : ℂ) - 1 / 2 from
          funext fun s => by rw [bernoulliFun_one]; push_cast; ring]
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (1 / 2 : ℂ)
      simpa using h1.const_mul (2 * Real.pi * Complex.I)
    have hne1 : 1 - e2pi (t : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit1
    have hne2 : 1 - (e2pi (t : ℂ))⁻¹ ≠ 0 := by
      rw [← e2pi_neg]; exact Complex.slitPlane_ne_zero hslit2
    have hzero : (2 * Real.pi * Complex.I * e2pi (t : ℂ)) / (1 - e2pi (t : ℂ)) +
        (2 * Real.pi * Complex.I * e2pi (-(t : ℂ))) / (1 - e2pi (-(t : ℂ))) +
        2 * Real.pi * Complex.I = 0 := by
      rw [e2pi_neg]; dsimp only [e2pi] at hne1 hne2 ⊢
      have hne1' : -1 + Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) ≠ 0 :=
        fun h => hne1 (by linear_combination -h)
      field_simp [hne1, hne1', hne2, Complex.exp_ne_zero _]
      rw [show (1 - Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))) /
          (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) - 1) = -1 from
        by rw [div_eq_iff (fun h => hne1 (by linear_combination -h))]; ring]; ring
    exact ((hlog1.add hlog2).add hb1).congr_deriv hzero
  have hftc : ∫ _ in (1 / 2 : ℝ)..x, (0 : ℂ) = f x - f (1 / 2) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hderiv s (by
      rw [Set.mem_uIcc] at hs; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith))
      intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hhalf : f (1 / 2) = 0 := by
    have he_half : e2pi ((1 / 2 : ℝ) : ℂ) = -1 := by
      simp only [e2pi, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    have he_neg_half : e2pi (-((1 / 2 : ℝ) : ℂ)) = -1 := by rw [e2pi_neg, he_half]; norm_num
    simp only [f, bernoulliFun_one, sub_self, Complex.ofReal_zero, mul_zero, add_zero]
    rw [he_half, he_neg_half]; ring
  have hfx : f x = 0 := by linear_combination -hftc + hhalf
  simp only [f] at hfx; linear_combination hfx

lemma summable_one_div_add_sq (M : ℕ) :
    Summable (fun k : ℕ => 1 / ((k + M : ℕ) : ℝ) ^ 2) := by
  simpa using (summable_nat_add_iff M (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)).mpr
    ((Real.summable_one_div_nat_pow (p := 2)).mpr (by decide))

lemma hasSum_one_div_pow_fourier_bernoulli {p : ℕ} (hp2 : 2 ≤ p)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum
      (fun k : ℕ =>
        (e2pi (((k + 1 : ℕ) : ℂ) * (x : ℂ)) +
          (-1 : ℂ) ^ p * e2pi (-(((k + 1 : ℕ) : ℂ) * (x : ℂ)))) / ((k + 1 : ℕ) : ℂ) ^ p)
      (-(2 * Real.pi * Complex.I) ^ p / (p.factorial : ℂ) * (bernoulliFun p x : ℂ)) := by
  have hz := (hasSum_one_div_pow_mul_fourier_mul_bernoulliFun hp2 ⟨hx0, hx1⟩).nat_add_neg
  have hz' : HasSum
      (fun n : ℕ => (1 : ℂ) / ((n : ℤ) : ℂ) ^ p * fourier (n : ℤ) (x : AddCircle (1 : ℝ)) +
        (1 : ℂ) / ((-((n : ℤ)) : ℤ) : ℂ) ^ p * fourier (-(n : ℤ)) (x : AddCircle (1 : ℝ)))
      ((-(2 * Real.pi * Complex.I) ^ p / (p.factorial : ℂ) * (bernoulliFun p x : ℂ)) +
        ∑ i ∈ Finset.range 1,
          ((1 : ℂ) / ((i : ℤ) : ℂ) ^ p * fourier (i : ℤ) (x : AddCircle (1 : ℝ)) +
           (1 : ℂ) / ((-((i : ℤ)) : ℤ) : ℂ) ^ p *
             fourier (-(i : ℤ)) (x : AddCircle (1 : ℝ)))) := by
    convert hz using 1; simp [show p ≠ 0 by omega]
  convert (hasSum_nat_add_iff 1).mpr hz' using 1
  ext k; rw [fourier_coe_apply, fourier_coe_apply]
  simp only [Int.cast_natCast, Int.cast_neg, Complex.ofReal_one, div_one, e2pi, add_div]
  refine congr_arg₂ (· + ·) ?_ ?_
  · rw [mul_comm (1 / _), one_div, div_eq_mul_inv]; congr 1; exact cexp_eq_of_eq (by ring)
  · have hinv : ((-1 : ℂ) ^ p)⁻¹ = (-1 : ℂ) ^ p := by rw [← inv_pow, inv_neg, inv_one]
    rw [mul_comm (1 / _), one_div, div_eq_mul_inv,
      show (-((k + 1 : ℕ) : ℂ)) = (-1 : ℂ) * ((k + 1 : ℕ) : ℂ) by ring,
      mul_pow, mul_inv, hinv, ← mul_assoc]
    congr 1; rw [mul_comm]; congr 1; exact cexp_eq_of_eq (by ring)

private lemma hasDerivAt_e2pi_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => e2pi (c * (s : ℂ)))
      (e2pi (c * (t : ℂ)) * (2 * Real.pi * Complex.I * c)) t := by
  have : (fun s : ℝ => e2pi (c * (s : ℂ))) =
      fun s : ℝ => Complex.exp ((2 * Real.pi * Complex.I * c) * (s : ℂ)) :=
    funext fun s => by simp only [e2pi]; exact cexp_eq_of_eq (by ring)
  rw [this]; convert hasDerivAt_cexp_const_mul (2 * Real.pi * Complex.I * c) t using 1
  simp only [e2pi]; congr 1; exact cexp_eq_of_eq (by ring)

private lemma continuous_e2pi_mul (c : ℂ) :
    Continuous (fun s : ℝ => e2pi (c * (s : ℂ))) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_e2pi_mul c t).continuousAt

private lemma tendsto_partial_sum_bernoulliFun_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range N,
        (e2pi (((k + 1 : ℕ) : ℂ) * (x : ℂ)) - e2pi (-(((k + 1 : ℕ) : ℂ) * (x : ℂ)))) /
          ((k + 1 : ℕ) : ℂ))
      atTop (𝓝 (-2 * Real.pi * Complex.I * (bernoulliFun 1 x : ℂ))) := by
  let a : ℝ := min (1 / 2) x; let b : ℝ := max (1 / 2) x
  have ha0 : 0 < a := lt_min (by norm_num) hx0
  have hb1 : b < 1 := max_lt (by norm_num) hx1
  have hab : a ≤ b := min_le_max
  have hsub_uIcc : Set.uIcc (1 / 2 : ℝ) x = Set.Icc a b := rfl
  let g : ℝ → ℂ := fun t => (e2pi (t : ℂ) - 1)⁻¹
  let g' : ℝ → ℂ := fun t => -(2 * Real.pi * Complex.I * e2pi (t : ℂ)) / (e2pi (t : ℂ) - 1) ^ 2
  have hg_ne : ∀ t ∈ Set.Icc a b, e2pi (t : ℂ) - 1 ≠ 0 := fun t ⟨ht1, ht2⟩ h0 =>
    Complex.slitPlane_ne_zero (one_sub_e2pi_mem_slitPlane (ha0.trans_le ht1) (ht2.trans_lt hb1))
      (by linear_combination -h0)
  have hg_deriv : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) x, HasDerivAt g (g' t) t := fun t ht => by
    rw [hsub_uIcc] at ht; have hne := hg_ne t ht
    have hd := (hasDerivAt_e2pi_mul 1 t).sub_const (1 : ℂ)
    simp only [one_mul, mul_comm (e2pi _)] at hd
    convert hd.inv hne using 1; simp only [g']; ring
  have h1 : Continuous (fun t : ℝ => e2pi (t : ℂ)) := by simpa using continuous_e2pi_mul 1
  have hg_cont : ContinuousOn g (Set.Icc a b) :=
    (Continuous.continuousOn (h1.sub continuous_const)).inv₀ hg_ne
  have hg'_cont : ContinuousOn g' (Set.Icc a b) :=
    (Continuous.continuousOn (continuous_const.mul h1).neg).div
      (Continuous.continuousOn ((h1.sub continuous_const).pow 2))
      fun t ht => pow_ne_zero 2 (hg_ne t ht)
  obtain ⟨Cg, hCg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  obtain ⟨Cg', hCg'⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'_cont
  have hCg0 : 0 ≤ Cg := (norm_nonneg (g a)).trans (hCg a ⟨le_rfl, hab⟩)
  have hCg'0 : 0 ≤ Cg' := (norm_nonneg (g' a)).trans (hCg' a ⟨le_rfl, hab⟩)
  have hosc : ∀ (m : ℤ), m ≠ 0 →
      ‖∫ t in (1 / 2 : ℝ)..x, e2pi ((m : ℂ) * (t : ℂ)) * g t‖ ≤
        (2 * Cg + Cg' * |x - 1 / 2|) / (2 * Real.pi * |(m : ℝ)|) := fun m hm => by
    set c : ℂ := 2 * Real.pi * Complex.I * (m : ℂ)
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_ne_zero.mpr hm]
    have hcnorm : ‖c‖ = 2 * Real.pi * |(m : ℝ)| := by
      simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]
    have he_deriv : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) x,
        HasDerivAt (fun s : ℝ => e2pi ((m : ℂ) * (s : ℂ)) / c * g s)
          (e2pi ((m : ℂ) * (t : ℂ)) * g t + e2pi ((m : ℂ) * (t : ℂ)) / c * g' t) t := fun t ht => by
      have hd1 := (hasDerivAt_e2pi_mul (m : ℂ) t).div_const c
      have hmul_c : 2 * Real.pi * Complex.I * (m : ℂ) = c := rfl
      rw [hmul_c, mul_div_cancel_right₀ _ hc] at hd1
      exact hd1.mul (hg_deriv t ht)
    have hint1 :
        IntervalIntegrable (fun t : ℝ => e2pi ((m : ℂ) * (t : ℂ)) * g t) volume (1 / 2) x :=
      ((Continuous.continuousOn (continuous_e2pi_mul (m : ℂ))).mul
        (hsub_uIcc ▸ hg_cont)).intervalIntegrable
    have hint2 :
        IntervalIntegrable (fun t : ℝ => e2pi ((m : ℂ) * (t : ℂ)) / c * g' t) volume (1 / 2) x :=
      (((Continuous.continuousOn (continuous_e2pi_mul (m : ℂ))).div_const c).mul
        (hsub_uIcc ▸ hg'_cont)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt he_deriv (hint1.add hint2)
    rw [intervalIntegral.integral_add hint1 hint2] at hftc
    have hval_eq : ∫ t in (1 / 2 : ℝ)..x, e2pi ((m : ℂ) * (t : ℂ)) * g t =
        (e2pi ((m : ℂ) * (x : ℂ)) / c * g x - e2pi ((m : ℂ) * ((1 / 2 : ℝ) : ℂ)) / c * g (1 / 2)) -
          ∫ t in (1 / 2 : ℝ)..x, e2pi ((m : ℂ) * (t : ℂ)) / c * g' t := by
      linear_combination hftc
    have hexp_norm : ∀ t : ℝ, ‖e2pi ((m : ℂ) * (t : ℂ))‖ = 1 := fun t => norm_e2pi_real_mul _ t
    have hb1 : ‖e2pi ((m : ℂ) * (x : ℂ)) / c * g x -
        e2pi ((m : ℂ) * ((1 / 2 : ℝ) : ℂ)) / c * g (1 / 2)‖ ≤ 2 * Cg / ‖c‖ := by
      have hx_mem : x ∈ Set.Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
      have hh_mem : (1 / 2 : ℝ) ∈ Set.Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
      calc _ ≤ ‖e2pi ((m : ℂ) * (x : ℂ)) / c * g x‖ +
              ‖e2pi ((m : ℂ) * ((1 / 2 : ℝ) : ℂ)) / c * g (1 / 2)‖ := norm_sub_le _ _
        _ = ‖g x‖ / ‖c‖ + ‖g (1 / 2)‖ / ‖c‖ := by
            simp only [div_eq_mul_inv, norm_mul, norm_inv, hexp_norm]; ring
        _ ≤ Cg / ‖c‖ + Cg / ‖c‖ := add_le_add
            (div_le_div_of_nonneg_right (hCg x hx_mem) (norm_nonneg _))
            (div_le_div_of_nonneg_right (hCg (1 / 2) hh_mem) (norm_nonneg _))
        _ = 2 * Cg / ‖c‖ := by ring
    have hb2 : ‖∫ t in (1 / 2 : ℝ)..x, e2pi ((m : ℂ) * (t : ℂ)) / c * g' t‖ ≤
        (Cg' / ‖c‖) * |x - 1 / 2| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      have ht' : t ∈ Set.Icc a b := hsub_uIcc ▸ Set.uIoc_subset_uIcc ht
      have hterm : ‖e2pi ((m : ℂ) * (t : ℂ)) / c * g' t‖ = ‖g' t‖ / ‖c‖ := by
        simp only [div_eq_mul_inv, norm_mul, norm_inv, hexp_norm]; ring
      rw [hterm]
      exact div_le_div_of_nonneg_right (hCg' t ht') (norm_nonneg _)
    rw [hval_eq, ← hcnorm]
    calc _ ≤ ‖e2pi ((m : ℂ) * (x : ℂ)) / c * g x -
              e2pi ((m : ℂ) * ((1 / 2 : ℝ) : ℂ)) / c * g (1 / 2)‖ +
            ‖∫ t in (1 / 2 : ℝ)..x, e2pi ((m : ℂ) * (t : ℂ)) / c * g' t‖ := norm_sub_le _ _
      _ ≤ 2 * Cg / ‖c‖ + (Cg' / ‖c‖) * |x - 1 / 2| := add_le_add hb1 hb2
      _ = (2 * Cg + Cg' * |x - 1 / 2|) / ‖c‖ := by ring
  let f : ℕ → ℝ → ℂ := fun N t =>
    ∑ k ∈ Finset.range N,
      (e2pi (((k + 1 : ℕ) : ℂ) * (t : ℂ)) - e2pi (-(((k + 1 : ℕ) : ℂ) * (t : ℂ)))) /
        ((k + 1 : ℕ) : ℂ) +
      2 * Real.pi * Complex.I * (bernoulliFun 1 t : ℂ)
  have hf_half : ∀ N : ℕ, f N (1 / 2) = 0 := fun N => by
    have he_half : e2pi ((1 / 2 : ℝ) : ℂ) = -1 := by
      simp only [e2pi, show 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    have hterm0 : ∀ k : ℕ,
        e2pi (((k + 1 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) -
          e2pi (-(((k + 1 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ))) = 0 := fun k => by
      have h1 : e2pi (((k + 1 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) = (-1 : ℂ) ^ (k + 1) := by
        simp only [e2pi] at he_half ⊢
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (((k + 1 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) =
          ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ)) by ring,
          Complex.exp_nat_mul, he_half]
      have h2 : e2pi (-(((k + 1 : ℕ) : ℂ) * ((1 / 2 : ℝ) : ℂ))) = (-1 : ℂ) ^ (k + 1) := by
        rw [e2pi_neg, h1, ← inv_pow, inv_neg, inv_one]
      rw [h1, h2, sub_self]
    simp_rw [f, hterm0]; simp [bernoulliFun_one]
  have hf_deriv : ∀ (N : ℕ), ∀ t ∈ Set.uIcc (1 / 2 : ℝ) x,
      HasDerivAt (f N)
        (2 * Real.pi * Complex.I *
          (e2pi (((N + 1 : ℕ) : ℂ) * (t : ℂ)) * g t - e2pi ((-N : ℤ) * (t : ℂ)) * g t)) t :=
    fun N t ht => by
      rw [hsub_uIcc] at ht
      have hne := hg_ne t ht
      have htel : (e2pi (t : ℂ) - 1) *
          (∑ k ∈ Finset.range N,
            (e2pi (((k + 1 : ℕ) : ℂ) * (t : ℂ)) + e2pi (-(((k + 1 : ℕ) : ℂ) * (t : ℂ)))) + 1) =
          e2pi (((N + 1 : ℕ) : ℂ) * (t : ℂ)) - e2pi ((-N : ℤ) * (t : ℂ)) := by
        induction N with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, zero_add, mul_one, Nat.cast_one, one_mul,
            Int.cast_neg]
          rw [show -((0 : ℕ) : ℤ) * (t : ℂ) = 0 by simp, show e2pi 0 = 1 from by simp [e2pi]]
        | succ N ih =>
          rw [Finset.sum_range_succ, add_right_comm, mul_add, ih]
          have hs1 : e2pi (t : ℂ) * e2pi (((N + 1 : ℕ) : ℂ) * (t : ℂ)) =
              e2pi (((N + 2 : ℕ) : ℂ) * (t : ℂ)) := by
            rw [← e2pi_add]; congr 1; push_cast; ring
          have hs2 : e2pi (t : ℂ) * e2pi (-(((N + 1 : ℕ) : ℂ) * (t : ℂ))) =
              e2pi ((-N : ℤ) * (t : ℂ)) := by
            rw [← e2pi_add]; congr 1; simp only [Int.cast_neg, Int.cast_natCast]; push_cast; ring
          have hs3 : e2pi (-(((N + 1 : ℕ) : ℂ) * (t : ℂ))) =
              e2pi ((-((N + 1 : ℕ) : ℤ) : ℤ) * (t : ℂ)) := by
            congr 1; simp only [Int.cast_neg, Int.cast_natCast]; ring
          rw [sub_mul, one_mul, mul_add, hs1, hs2, hs3]; ring
      have hsum_d : HasDerivAt (fun s : ℝ =>
          ∑ k ∈ Finset.range N,
            (e2pi (((k + 1 : ℕ) : ℂ) * (s : ℂ)) - e2pi (-(((k + 1 : ℕ) : ℂ) * (s : ℂ)))) /
              ((k + 1 : ℕ) : ℂ))
          (∑ k ∈ Finset.range N,
            2 * Real.pi * Complex.I *
              (e2pi (((k + 1 : ℕ) : ℂ) * (t : ℂ)) + e2pi (-(((k + 1 : ℕ) : ℂ) * (t : ℂ))))) t := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hM : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have h1 := hasDerivAt_e2pi_mul ((k + 1 : ℕ) : ℂ) t
        have h2 : HasDerivAt (fun s : ℝ => e2pi (-(((k + 1 : ℕ) : ℂ) * (s : ℂ))))
            (e2pi (-(((k + 1 : ℕ) : ℂ) * (t : ℂ))) *
              (2 * Real.pi * Complex.I * -((k + 1 : ℕ) : ℂ))) t := by
          simpa only [neg_mul] using hasDerivAt_e2pi_mul (-((k + 1 : ℕ) : ℂ)) t
        convert ((h1.sub h2).div_const ((k + 1 : ℕ) : ℂ)) using 1; field_simp [hM]; ring
      have hb1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * (bernoulliFun 1 s : ℂ))
          (2 * Real.pi * Complex.I) t := by
        have h1 : HasDerivAt (fun s : ℝ => (bernoulliFun 1 s : ℂ)) 1 t := by
          rw [show (fun s : ℝ => (bernoulliFun 1 s : ℂ)) = fun s : ℝ => (s : ℂ) - 1 / 2 from
            funext fun s => by rw [bernoulliFun_one]; push_cast; ring]
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).sub_const (1 / 2 : ℂ)
        simpa using h1.const_mul (2 * Real.pi * Complex.I)
      convert hsum_d.add hb1 using 1
      dsimp only [g]; rw [← Finset.mul_sum]; field_simp [hne]
      simp only [mul_comm (t : ℂ)] at htel ⊢; exact htel.symm
  have hf_lim : Tendsto (fun N : ℕ => f N x) atTop (𝓝 0) := by
    let K : ℝ := (2 * Cg + Cg' * |x - 1 / 2|) / (2 * Real.pi)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (g := fun N : ℕ => if N = 0 then 2 * Real.pi * (K + Cg * |x - 1 / 2|)
        else 2 * Real.pi * (2 * K) / (N : ℝ))
        (fun _ => norm_nonneg _) (fun N => ?_) ?_)
    · have hint1 :
          IntervalIntegrable (fun t : ℝ => e2pi (((N + 1 : ℕ) : ℂ) * (t : ℂ)) * g t)
            volume (1 / 2) x :=
        ((Continuous.continuousOn (continuous_e2pi_mul _)).mul
          (hsub_uIcc ▸ hg_cont)).intervalIntegrable
      have hint2 :
          IntervalIntegrable (fun t : ℝ => e2pi ((-N : ℤ) * (t : ℂ)) * g t) volume (1 / 2) x :=
        ((Continuous.continuousOn (continuous_e2pi_mul _)).mul
          (hsub_uIcc ▸ hg_cont)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (hf_deriv N)
        ((hint1.sub hint2).const_mul (2 * Real.pi * Complex.I))
      rw [hf_half N, sub_zero, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hint1 hint2] at hftc
      rw [← hftc, norm_mul, show ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi by
        simp [Real.norm_of_nonneg Real.pi_pos.le]]
      by_cases hN : N = 0
      · subst hN; simp only [Nat.zero_add, Nat.cast_one, one_mul, Int.cast_neg, ↓reduceIte]
        have h0_fn : (fun s : ℝ => e2pi (-((0 : ℕ) : ℤ) * (s : ℂ)) * g s) = g :=
          funext fun s => by simp [e2pi]
        rw [h0_fn]
        have b1 := hosc 1 one_ne_zero
        have b0 : ‖∫ t in (1 / 2 : ℝ)..x, g t‖ ≤ Cg * |x - 1 / 2| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun t ht =>
            hCg t (hsub_uIcc ▸ Set.uIoc_subset_uIcc ht)
        simp only [Int.cast_one, abs_one, mul_one, one_mul] at b1
        calc 2 * Real.pi * ‖(∫ t in (1 / 2 : ℝ)..x, e2pi (t : ℂ) * g t) -
              ∫ t in (1 / 2 : ℝ)..x, g t‖
            ≤ 2 * Real.pi * (‖∫ t in (1 / 2 : ℝ)..x, e2pi (t : ℂ) * g t‖ +
                ‖∫ t in (1 / 2 : ℝ)..x, g t‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
          _ ≤ 2 * Real.pi * ((2 * Cg + Cg' * |x - 1 / 2|) / (2 * Real.pi) + Cg * |x - 1 / 2|) := by
              gcongr
      · simp only [hN, ↓reduceIte]
        have b1 := hosc ((N + 1 : ℕ) : ℤ) (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero N))
        have b2 := hosc (-N : ℤ) (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr hN))
        simp only [Int.cast_natCast, Int.cast_neg, abs_neg, Nat.abs_cast] at b1 b2
        push_cast at b1 ⊢
        have hN1_le : (N : ℝ) ≤ (N : ℝ) + 1 := by linarith
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have b1' : ‖∫ t in (1 / 2 : ℝ)..x, e2pi (((N : ℂ) + 1) * (t : ℂ)) * g t‖ ≤
            (2 * Cg + Cg' * |x - 1 / 2|) / (2 * Real.pi * (N : ℝ)) :=
          b1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
        calc 2 * Real.pi * ‖(∫ t in (1 / 2 : ℝ)..x, e2pi (((N : ℂ) + 1) * (t : ℂ)) * g t) -
              ∫ t in (1 / 2 : ℝ)..x, e2pi (-(N : ℂ) * (t : ℂ)) * g t‖
            ≤ 2 * Real.pi * (‖∫ t in (1 / 2 : ℝ)..x, e2pi (((N : ℂ) + 1) * (t : ℂ)) * g t‖ +
                ‖∫ t in (1 / 2 : ℝ)..x, e2pi (-(N : ℂ) * (t : ℂ)) * g t‖) :=
              mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
          _ ≤ 2 * Real.pi * ((2 * Cg + Cg' * |x - 1 / 2|) / (2 * Real.pi * (N : ℝ)) +
                (2 * Cg + Cg' * |x - 1 / 2|) / (2 * Real.pi * (N : ℝ))) :=
              mul_le_mul_of_nonneg_left (add_le_add b1' b2) (by positivity)
          _ = 2 * Real.pi * (2 * K) / (N : ℝ) := by
              simp only [K]; field_simp [Real.pi_ne_zero, hN_pos.ne']; ring
    · have hlim := tendsto_one_div_atTop_nhds_zero_nat.const_mul (2 * Real.pi * (2 * K))
      rw [mul_zero] at hlim
      refine Tendsto.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩) hlim
      have hN0 : N ≠ 0 := by omega
      simp only [hN0, ↓reduceIte]; ring
  have hsub_eq : (fun N : ℕ =>
      ∑ k ∈ Finset.range N,
        (e2pi (((k + 1 : ℕ) : ℂ) * (x : ℂ)) - e2pi (-(((k + 1 : ℕ) : ℂ) * (x : ℂ)))) /
          ((k + 1 : ℕ) : ℂ)) =
      fun N : ℕ => f N x + (-2 * Real.pi * Complex.I * (bernoulliFun 1 x : ℂ)) :=
    funext fun N => by simp only [f]; ring
  rw [hsub_eq]; simpa using hf_lim.add_const (-2 * Real.pi * Complex.I * (bernoulliFun 1 x : ℂ))

/-- Symmetric positive-and-negative-frequency partial-fraction summand for index $k \in \mathbb{N}$
in the Fourier decomposition of $g_0(\alpha, \beta, w, \theta)$ (Eqs. 5–7). -/
noncomputable def pfPair (x : ℝ) (z : ℂ) (k : ℕ) : ℂ :=
  e2pi (((k + 1 : ℕ) : ℂ) * (x : ℂ)) /
      (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + z * Complex.I)) +
    e2pi (-(((k + 1 : ℕ) : ℂ) * (x : ℂ))) /
      (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) - z * Complex.I))

theorem pfPair_def (x : ℝ) (z : ℂ) (k : ℕ) : pfPair x z k =
  e2pi (((k + 1 : ℕ) : ℂ) * (x : ℂ)) /
      (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + z * Complex.I)) +
    e2pi (-(((k + 1 : ℕ) : ℂ) * (x : ℂ))) /
      (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) - z * Complex.I)) := rfl

private lemma fourier_coeff_exp_sub_linear {z : ℂ} (hz : z.re ≠ 0) :
    let g : ℝ → ℂ := fun t =>
      Complex.exp (2 * Real.pi * z * (t : ℂ)) - (Complex.exp (2 * Real.pi * z) - 1) * (t : ℂ)
    let G : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨AddCircle.liftIco 1 0 g, AddCircle.liftIco_zero_continuous (by simp [g])
        ((continuous_cexp_const_mul _).sub
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn⟩
    fourierCoeff G 0 =
      (Complex.exp (2 * Real.pi * z) - 1) / (2 * Real.pi * z) -
        (Complex.exp (2 * Real.pi * z) - 1) / 2 ∧
    ∀ n : ℤ, n ≠ 0 →
      fourierCoeff G n =
        (Complex.exp (2 * Real.pi * z) - 1) / (2 * Real.pi * Complex.I) *
          (z * Complex.I / ((n : ℂ) * ((n : ℂ) + z * Complex.I))) := by
  intro g G
  have h2piz : 2 * (Real.pi : ℂ) * z ≠ 0 := by simp [Real.pi_ne_zero, ne_zero_of_re_ne hz]
  have hg_cont : Continuous g :=
    (continuous_cexp_const_mul _).sub (continuous_const.mul Complex.continuous_ofReal)
  constructor
  · have hfc : fourierCoeff G 0 = ∫ t in (0 : ℝ)..1, g t := by
      change fourierCoeff (AddCircle.liftIco 1 0 g) 0 = _
      rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]; simp
    let F : ℝ → ℂ := fun t => Complex.exp (2 * Real.pi * z * (t : ℂ)) / (2 * Real.pi * z) -
      (Complex.exp (2 * Real.pi * z) - 1) * ((t : ℂ) ^ 2 / 2)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (g t) t := fun t _ => by
      have ht := Complex.ofRealCLM.hasDerivAt (x := t)
      have h1' := (hasDerivAt_cexp_const_mul (2 * Real.pi * z) t).div_const (2 * Real.pi * z)
      rw [mul_div_cancel_right₀ _ h2piz] at h1'
      have hp := (((hasDerivAt_pow 2 (t : ℂ)).comp t ht).div_const 2).const_mul
        (Complex.exp (2 * Real.pi * z) - 1)
      exact (h1'.sub hp).congr_deriv
        (by simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring)
    rw [hfc, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable 0 1)]
    simp [F]; ring
  · intro n hn
    have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have h2pin : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hnC]
    let c1 : ℂ := 2 * Real.pi * z - 2 * Real.pi * Complex.I * (n : ℂ)
    let c2 : ℂ := -2 * Real.pi * Complex.I * (n : ℂ)
    have hden_ne : c1 ≠ 0 := ne_zero_of_re_ne (by
      have : c1.re = 2 * Real.pi * z.re := by simp [c1, mul_assoc]
      rw [this]; exact mul_ne_zero (by positivity) hz)
    have hfc : fourierCoeff G n = ∫ t in (0 : ℝ)..1,
        (Complex.exp (c1 * (t : ℂ)) -
          (Complex.exp (2 * Real.pi * z) - 1) * ((t : ℂ) * Complex.exp (c2 * (t : ℂ)))) := by
      change fourierCoeff (AddCircle.liftIco 1 0 g) n = _
      rw [fourierCoeff_liftIco_eq, fourierCoeffOn_eq_integral]
      simp only [one_div, zero_add, sub_zero, inv_one, one_smul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [fourier_coe_apply]
      simp only [g, Int.cast_neg, smul_eq_mul, mul_sub, zero_add, sub_zero, Complex.ofReal_one,
        div_one]
      have h1 : Complex.exp (2 * Real.pi * Complex.I * -(n : ℂ) * (t : ℂ)) *
          Complex.exp (2 * Real.pi * z * (t : ℂ)) = Complex.exp (c1 * (t : ℂ)) := by
        rw [← Complex.exp_add]; exact cexp_eq_of_eq (by simp only [c1]; ring)
      have h2 : Complex.exp (2 * Real.pi * Complex.I * -(n : ℂ) * (t : ℂ)) *
          ((Complex.exp (2 * Real.pi * z) - 1) * (t : ℂ)) =
          (Complex.exp (2 * Real.pi * z) - 1) * ((t : ℂ) * Complex.exp (c2 * (t : ℂ))) := by
        rw [mul_comm (Complex.exp _), mul_assoc]; congr 2
        exact cexp_eq_of_eq (by simp only [c2]; ring)
      rw [h1, h2]
    let F : ℝ → ℂ := fun t => Complex.exp (c1 * (t : ℂ)) / c1 -
      (Complex.exp (2 * Real.pi * z) - 1) *
        ((t : ℂ) * Complex.exp (c2 * (t : ℂ)) / c2 - Complex.exp (c2 * (t : ℂ)) / c2 ^ 2)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Complex.exp (c1 * (t : ℂ)) -
          (Complex.exp (2 * Real.pi * z) - 1) * ((t : ℂ) * Complex.exp (c2 * (t : ℂ)))) t :=
      fun t _ => by
        have hd1 := (hasDerivAt_cexp_const_mul c1 t).div_const c1
        rw [mul_div_cancel_right₀ _ hden_ne] at hd1
        have he := hasDerivAt_cexp_const_mul c2 t
        have hd2 := (((Complex.ofRealCLM.hasDerivAt (x := t)).mul he).div_const c2 |>.sub
          (he.div_const (c2 ^ 2))).const_mul (Complex.exp (2 * Real.pi * z) - 1)
        exact (hd1.sub hd2).congr_deriv
          (by dsimp only [c2]; simp only [Complex.ofRealCLM_apply, Complex.ofReal_one];
              field_simp [h2pin]; ring)
    have hint_cont : Continuous fun t : ℝ => Complex.exp (c1 * (t : ℂ)) -
        (Complex.exp (2 * Real.pi * z) - 1) * ((t : ℂ) * Complex.exp (c2 * (t : ℂ))) :=
      (continuous_cexp_const_mul c1).sub
        (continuous_const.mul (Complex.continuous_ofReal.mul (continuous_cexp_const_mul c2)))
    rw [hfc, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hint_cont.intervalIntegrable 0 1)]
    have hexp_c2 : Complex.exp c2 = 1 := by
      rw [show c2 = (-n : ℤ) * (2 * Real.pi * Complex.I) by simp only [c2, Int.cast_neg]; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hexp_c1 : Complex.exp c1 = Complex.exp (2 * Real.pi * z) := by
      rw [show c1 = 2 * Real.pi * z + c2 by simp only [c1, c2]; ring,
        Complex.exp_add, hexp_c2, mul_one]
    have hn_zi : (n : ℂ) + z * Complex.I ≠ 0 := ne_zero_of_im_ne (by simpa using hz)
    have hc1_eq : c1 = -2 * Real.pi * Complex.I * ((n : ℂ) + z * Complex.I) := by
      simp only [c1]; linear_combination 2 * (Real.pi : ℂ) * z * Complex.I_sq
    have hsub : F 1 - F 0 = (Complex.exp (2 * Real.pi * z) - 1) * (1 / c1 - 1 / c2) := by
      simp only [F, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        hexp_c1, hexp_c2]; ring
    rw [hsub, hc1_eq]; dsimp only [c2]; field_simp [h2pin, hnC, hn_zi]; ring

private lemma norm_nat_add_unit_mul_I_ge (z : ℂ) {s : ℝ} (hs : s = 1 ∨ s = -1) (k : ℕ) :
    ((k + Nat.ceil (2 * ‖z‖) + 1 : ℕ) : ℝ) / 2 ≤
      ‖((k + Nat.ceil (2 * ‖z‖) + 1 : ℕ) : ℂ) + (s : ℂ) * z * Complex.I‖ := by
  set R : ℕ := Nat.ceil (2 * ‖z‖)
  have hM_ge : 2 * ‖z‖ ≤ ((k + R + 1 : ℕ) : ℝ) := by
    have : 2 * ‖z‖ ≤ (R : ℝ) := Nat.le_ceil _
    have : (R : ℝ) ≤ ((k + R + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : R ≤ k + R + 1)
    linarith
  have hsz : ‖(s : ℂ) * z * Complex.I‖ = ‖z‖ := by rcases hs with rfl | rfl <;> simp
  calc ((k + R + 1 : ℕ) : ℝ) / 2 ≤ ((k + R + 1 : ℕ) : ℝ) - ‖z‖ := by linarith
    _ = ‖((k + R + 1 : ℕ) : ℂ)‖ - ‖(s : ℂ) * z * Complex.I‖ := by rw [Complex.norm_natCast, hsz]
    _ ≤ ‖((k + R + 1 : ℕ) : ℂ) + (s : ℂ) * z * Complex.I‖ := by
        simpa using norm_sub_norm_le ((k + R + 1 : ℕ) : ℂ) (-((s : ℂ) * z * Complex.I))

lemma fourier_partial_fraction_kernel {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    {z : ℂ} (hz : z.re ≠ 0) :
    Complex.exp (2 * Real.pi * z * (x : ℂ)) / (1 - Complex.exp (2 * Real.pi * z)) +
        1 / (2 * Real.pi * z) + (bernoulliFun 1 x : ℂ) =
      -(z / (2 * Real.pi)) * ∑' k : ℕ, pfPair x z k := by
  let g : ℝ → ℂ := fun t =>
    Complex.exp (2 * Real.pi * z * (t : ℂ)) - (Complex.exp (2 * Real.pi * z) - 1) * (t : ℂ)
  let G : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨AddCircle.liftIco 1 0 g, AddCircle.liftIco_zero_continuous (by simp [g])
      ((continuous_cexp_const_mul _).sub
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn⟩
  obtain ⟨hfc0, hfcn⟩ := fourier_coeff_exp_sub_linear hz
  have hbound_side : ∀ (s : ℝ), s = 1 ∨ s = -1 →
      Summable (fun k : ℕ =>
        ‖(Complex.exp (2 * Real.pi * z) - 1) / (2 * Real.pi * Complex.I) *
          (z * Complex.I /
            (((k + 1 : ℕ) : ℂ) * (((k + 1 : ℕ) : ℂ) + (s : ℂ) * z * Complex.I)))‖) := by
    intro s hs; set R : ℕ := Nat.ceil (2 * ‖z‖); rw [← summable_nat_add_iff R]
    set C0 : ℝ := ‖(Complex.exp (2 * Real.pi * z) - 1) / (2 * Real.pi * Complex.I)‖ * (2 * ‖z‖)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_one_div_add_sq (R + 1)).mul_left C0)
    have hden_ge := norm_nat_add_unit_mul_I_ge z hs k
    have hk_pos : (0 : ℝ) < ((k + R + 1 : ℕ) : ℝ) := by positivity
    calc ‖(Complex.exp (2 * Real.pi * z) - 1) / (2 * Real.pi * Complex.I) *
          (z * Complex.I /
            (((k + R + 1 : ℕ) : ℂ) * (((k + R + 1 : ℕ) : ℂ) + (s : ℂ) * z * Complex.I)))‖
        = ‖(Complex.exp (2 * Real.pi * z) - 1) / (2 * Real.pi * Complex.I)‖ *
            (‖z‖ / (((k + R + 1 : ℕ) : ℝ) *
              ‖((k + R + 1 : ℕ) : ℂ) + (s : ℂ) * z * Complex.I‖)) := by
          simp only [norm_mul, norm_div, Complex.norm_I, mul_one, Complex.norm_natCast]
      _ ≤ ‖(Complex.exp (2 * Real.pi * z) - 1) / (2 * Real.pi * Complex.I)‖ *
            (‖z‖ / (((k + R + 1 : ℕ) : ℝ) * (((k + R + 1 : ℕ) : ℝ) / 2))) := by gcongr
      _ = C0 * (1 / ((k + (R + 1) : ℕ) : ℝ) ^ 2) := by
          rw [show ((k + R + 1 : ℕ) : ℝ) = ((k + (R + 1) : ℕ) : ℝ) by push_cast; ring]
          simp only [C0]; field_simp [hk_pos.ne']
  have hsum_fc : Summable (fun n : ℤ => fourierCoeff G n) := by
    rw [summable_int_iff_summable_nat_and_neg]; constructor
    · rw [← summable_nat_add_iff 1]
      refine Summable.of_norm ((hbound_side 1 (Or.inl rfl)).congr fun k => ?_)
      rw [hfcn ((k + 1 : ℕ) : ℤ) (by omega)]; congr 1; simp [Int.cast_natCast]
    · rw [← summable_nat_add_iff 1]
      refine Summable.of_norm ((hbound_side (-1) (Or.inr rfl)).congr fun k => ?_)
      rw [hfcn (-((k + 1 : ℕ) : ℤ)) (by omega)]
      simp only [Int.cast_neg, Int.cast_natCast, Complex.ofReal_neg, Complex.ofReal_one]; congr 3
      ring
  have hpoint := has_pointwise_sum_fourier_series_of_summable hsum_fc (x : AddCircle (1 : ℝ))
  change HasSum _ (AddCircle.liftIco 1 0 g x) at hpoint
  rw [AddCircle.liftIco_coe_apply (f := g) (a := (0 : ℝ)) (p := 1)
    (by rw [zero_add]; exact ⟨hx0.le, hx1⟩)] at hpoint
  have hnat_neg := hpoint.nat_add_neg; rw [add_comm] at hnat_neg
  have hcoeff_simp : (Complex.exp (2 * Real.pi * z) - 1) / (2 * Real.pi * Complex.I) *
      (z * Complex.I) = (Complex.exp (2 * Real.pi * z) - 1) * (z / (2 * Real.pi)) := by
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hpair_eq : ∀ k : ℕ,
      fourierCoeff G ((k + 1 : ℕ) : ℤ) • fourier ((k + 1 : ℕ) : ℤ) (x : AddCircle (1 : ℝ)) +
        fourierCoeff G (-(((k + 1 : ℕ) : ℕ) : ℤ)) •
          fourier (-(((k + 1 : ℕ) : ℕ) : ℤ)) (x : AddCircle (1 : ℝ)) =
      (Complex.exp (2 * Real.pi * z) - 1) * (z / (2 * Real.pi)) * pfPair x z k := fun k => by
    rw [hfcn _ (by omega), hfcn _ (by omega), smul_eq_mul, smul_eq_mul,
      fourier_coe_apply, fourier_coe_apply]
    simp only [pfPair, Int.cast_natCast, Int.cast_neg, Complex.ofReal_one, div_one, e2pi]
    rw [cexp_eq_of_eq (show 2 * (Real.pi : ℂ) * Complex.I * ((k + 1 : ℕ) : ℂ) * (x : ℂ) =
          2 * Real.pi * Complex.I * (((k + 1 : ℕ) : ℂ) * (x : ℂ)) by ring),
        cexp_eq_of_eq (show 2 * (Real.pi : ℂ) * Complex.I * (-(((k + 1 : ℕ) : ℂ))) * (x : ℂ) =
          2 * Real.pi * Complex.I * (-(((k + 1 : ℕ) : ℂ) * (x : ℂ))) by ring), ← hcoeff_simp]; ring
  have hsum_k : HasSum (fun k : ℕ =>
      (Complex.exp (2 * Real.pi * z) - 1) * (z / (2 * Real.pi)) * pfPair x z k)
      (g x - fourierCoeff G 0) := by
    have hnat_neg' : HasSum (fun n : ℕ =>
        fourierCoeff G (n : ℤ) • fourier (n : ℤ) (x : AddCircle (1 : ℝ)) +
          fourierCoeff G (-(n : ℤ)) • fourier (-(n : ℤ)) (x : AddCircle (1 : ℝ)))
        ((g x - fourierCoeff G 0) +
          ∑ i ∈ Finset.range 1,
            (fourierCoeff G (i : ℤ) • fourier (i : ℤ) (x : AddCircle (1 : ℝ)) +
              fourierCoeff G (-(i : ℤ)) • fourier (-(i : ℤ)) (x : AddCircle (1 : ℝ)))) := by
      convert hnat_neg using 1
      simp only [Finset.sum_range_one, Nat.cast_zero, fourier_zero, smul_eq_mul, mul_one, neg_zero]
      ring
    convert (hasSum_nat_add_iff 1).mpr hnat_neg' using 1; ext k; exact (hpair_eq k).symm
  have hexp_ne : Complex.exp (2 * Real.pi * z) - 1 ≠ 0 := by
    intro h0
    have hnorm : ‖Complex.exp (2 * Real.pi * z)‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at hnorm
    have hre : (2 * (Real.pi : ℂ) * z).re = 2 * Real.pi * z.re := by simp [mul_assoc]
    rw [hre] at hnorm; exact hz (mul_eq_zero.mp hnorm |>.resolve_left (by positivity))
  have h1_exp_ne : 1 - Complex.exp (2 * Real.pi * z) ≠ 0 :=
    fun h0 => hexp_ne (by linear_combination -h0)
  have hlin : (Complex.exp (2 * Real.pi * z) - 1) *
      (Complex.exp (2 * Real.pi * z * (x : ℂ)) / (1 - Complex.exp (2 * Real.pi * z)) +
        1 / (2 * Real.pi * z) + (bernoulliFun 1 x : ℂ)) =
      -(g x - fourierCoeff G 0) := by
    have hratio : (Complex.exp (2 * Real.pi * z) - 1) *
        (Complex.exp (2 * Real.pi * z * (x : ℂ)) / (1 - Complex.exp (2 * Real.pi * z))) =
        -Complex.exp (2 * Real.pi * z * (x : ℂ)) := by
      rw [mul_div_assoc', div_eq_iff h1_exp_ne]; ring
    simp only [g, bernoulliFun_one]; rw [hfc0, mul_add, mul_add, hratio]; push_cast; ring
  rw [hsum_k.tsum_eq.symm, tsum_mul_left] at hlin
  apply mul_left_cancel₀ hexp_ne; rw [hlin]; ring

private lemma summable_kernel_pair {x : ℝ} {z : ℂ} (_hz : z.re ≠ 0) :
    Summable (pfPair x z) := by
  set R : ℕ := Nat.ceil (2 * ‖z‖); rw [← summable_nat_add_iff R]
  refine Summable.of_norm_bounded (g := fun k : ℕ => 4 * (1 / ((k + (R + 1) : ℕ) : ℝ) ^ 2))
    ((summable_one_div_add_sq (R + 1)).mul_left 4) fun k => ?_
  have hden1 : ((k + R + 1 : ℕ) : ℝ) / 2 ≤ ‖((k + R + 1 : ℕ) : ℂ) + z * Complex.I‖ := by
    simpa using norm_nat_add_unit_mul_I_ge z (Or.inl rfl) k
  have hden2 : ((k + R + 1 : ℕ) : ℝ) / 2 ≤ ‖((k + R + 1 : ℕ) : ℂ) - z * Complex.I‖ := by
    simpa [sub_eq_add_neg] using norm_nat_add_unit_mul_I_ge z (Or.inr rfl) k
  have hk_pos : (0 : ℝ) < ((k + R + 1 : ℕ) : ℝ) := by positivity
  have hnum1 : ‖e2pi (((k + R + 1 : ℕ) : ℂ) * (x : ℂ))‖ = 1 :=
    norm_e2pi_real_mul ((k + R + 1 : ℕ) : ℝ) x
  have hnum2 : ‖e2pi (-(((k + R + 1 : ℕ) : ℂ) * (x : ℂ)))‖ = 1 := by
    rw [show -(((k + R + 1 : ℕ) : ℂ) * (x : ℂ)) = ((-((k + R + 1 : ℕ) : ℝ)) : ℝ) * (x : ℂ) by
      push_cast; ring]; exact norm_e2pi_real_mul _ x
  calc ‖pfPair x z (k + R)‖
      ≤ 1 / (((k + R + 1 : ℕ) : ℝ) * (((k + R + 1 : ℕ) : ℝ) / 2)) +
        1 / (((k + R + 1 : ℕ) : ℝ) * (((k + R + 1 : ℕ) : ℝ) / 2)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          (simp only [norm_div, norm_mul, hnum1, hnum2, Complex.norm_natCast]; gcongr)
    _ = 4 * (1 / ((k + (R + 1) : ℕ) : ℝ) ^ 2) := by
        rw [show ((k + R + 1 : ℕ) : ℝ) = ((k + (R + 1) : ℕ) : ℝ) by push_cast; ring]
        field_simp [hk_pos.ne']; ring

/-- Fourier partial-fraction identity (Me'meh–Saraeb, Eq. 5):
$$\frac{e^{2\pi m\alpha w}}{1 - e^{2\pi m w}} + \frac{1}{2\pi w m}
= \frac{1}{2\pi i} \sum_{\substack{n=-\infty \\ n \neq 0}}^{\infty}
  \frac{e^{2\pi i\alpha n}}{w m i + n}$$
interpreted via symmetric partial sums $\sum_{n=-N}^N$ (`SummationFilter.symmetricIcc ℤ`). -/
theorem fourier_partial_fraction {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (hw : 0 < w.re) {m : ℤ} (hm : m ≠ 0) :
    HasSum (fun n : ℤ =>
        if n = 0 then 0
        else Complex.exp (2 * Real.pi * Complex.I * α * n) / (w * m * Complex.I + n))
      (2 * Real.pi * Complex.I *
        (Complex.exp (2 * Real.pi * m * α * w) / (1 - Complex.exp (2 * Real.pi * m * w)) +
          1 / (2 * Real.pi * w * m)))
      (SummationFilter.symmetricIcc ℤ) := by
  rw [SummationFilter.hasSum_symmetricIcc_iff]
  set z : ℂ := w * (m : ℂ)
  have hz : z.re ≠ 0 := by
    rw [show z.re = w.re * (m : ℝ) by simp [z, Complex.mul_re]]
    exact mul_ne_zero hw.ne' (Int.cast_ne_zero.mpr hm)
  have hzI : z * Complex.I ≠ 0 := mul_ne_zero (ne_zero_of_re_ne hz) Complex.I_ne_zero
  have hpf := fourier_partial_fraction_kernel hα0 hα1 hz
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N,
        (if n = 0 then 0
         else Complex.exp (2 * Real.pi * Complex.I * α * n) / (w * m * Complex.I + n)) =
      ∑ k ∈ Finset.range N,
        (e2pi (((k + 1 : ℕ) : ℂ) * (α : ℂ)) - e2pi (-(((k + 1 : ℕ) : ℂ) * (α : ℂ)))) /
          ((k + 1 : ℕ) : ℂ) -
      z * Complex.I * ∑ k ∈ Finset.range N, pfPair α z k := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      have hIcc_succ : Finset.Icc (-((N + 1 : ℕ) : ℤ)) (N + 1 : ℕ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_succ, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      set u : ℂ := ((N + 1 : ℕ) : ℂ); set v : ℂ := w * (m : ℂ) * Complex.I
      have hN1 : u ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
      have huv_p : u + v ≠ 0 := ne_zero_of_im_ne (by simpa [u, v, z] using hz)
      have huv_m : u - v ≠ 0 := ne_zero_of_im_ne (by simpa [u, v, z] using hz)
      have hpair :
          Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * (-((N + 1 : ℕ) : ℤ) : ℤ)) /
              (w * (m : ℂ) * Complex.I + (-((N + 1 : ℕ) : ℤ) : ℤ)) +
            Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * ((N + 1 : ℕ) : ℤ)) /
              (w * (m : ℂ) * Complex.I + ((N + 1 : ℕ) : ℤ)) =
          (e2pi (u * (α : ℂ)) - e2pi (-(u * (α : ℂ)))) / u - z * Complex.I * pfPair α z N := by
        simp only [pfPair, e2pi, Int.cast_neg]
        rw [cexp_eq_of_eq (show 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) *
              -(((N + 1 : ℕ) : ℤ) : ℂ) = 2 * Real.pi * Complex.I * -(u * (α : ℂ)) by
              simp only [u]; push_cast; ring),
            cexp_eq_of_eq (show 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) *
              (((N + 1 : ℕ) : ℤ) : ℂ) = 2 * Real.pi * Complex.I * (u * (α : ℂ)) by
              simp only [u]; push_cast; ring),
            show w * (m : ℂ) * Complex.I + -(((N + 1 : ℕ) : ℤ) : ℂ) = -(u - v) by
              simp only [u, v, Int.cast_natCast]; ring,
            show w * (m : ℂ) * Complex.I + (((N + 1 : ℕ) : ℤ) : ℂ) = u + v by
              simp only [u, v, Int.cast_natCast]; ring]
        set ep := Complex.exp (2 * Real.pi * Complex.I * (u * (α : ℂ)))
        set em := Complex.exp (2 * Real.pi * Complex.I * -(u * (α : ℂ)))
        have hp_alg : ep / (u + v) = ep / u - v * (ep / (u * (u + v))) := by
          field_simp [hN1, huv_p]; ring
        have hm_alg : em / -(u - v) = -em / u - v * (em / (u * (u - v))) := by
          field_simp [hN1, huv_m]; ring
        rw [hp_alg, hm_alg]; simp only [v, z, u]; ring
      linear_combination hpair
  rw [funext hpartial]
  have htot := (tendsto_partial_sum_bernoulliFun_one hα0 hα1).sub
    ((summable_kernel_pair (x := α) hz).hasSum.tendsto_sum_nat.const_mul (z * Complex.I))
  have hpf' : Complex.exp (2 * Real.pi * z * (α : ℂ)) / (1 - Complex.exp (2 * Real.pi * z)) +
      1 / (2 * Real.pi * z) =
      -(bernoulliFun 1 α : ℂ) - (z / (2 * Real.pi)) * ∑' k : ℕ, pfPair α z k := by
    linear_combination hpf
  have hlim_eq : -2 * Real.pi * Complex.I * (bernoulliFun 1 α : ℂ) -
        z * Complex.I * ∑' k : ℕ, pfPair α z k =
      2 * Real.pi * Complex.I *
        (Complex.exp (2 * Real.pi * m * α * w) / (1 - Complex.exp (2 * Real.pi * m * w)) +
          1 / (2 * Real.pi * w * m)) := by
    rw [show 2 * (Real.pi : ℂ) * (m : ℂ) * (α : ℂ) * w = 2 * Real.pi * z * (α : ℂ) by
          simp only [z]; ring,
        show 2 * (Real.pi : ℂ) * (m : ℂ) * w = 2 * Real.pi * z by simp only [z]; ring,
        show 2 * (Real.pi : ℂ) * w * (m : ℂ) = 2 * Real.pi * z by simp only [z]; ring, hpf']
    field_simp [hzI, Real.pi_ne_zero, Complex.I_ne_zero]
  rwa [hlim_eq] at htot

/-- Negative-frequency Fourier partial-fraction identity (Me'meh–Saraeb, Eq. 6):
$$\frac{e^{-2\pi m\alpha w^{-1}}}{1 - e^{-2\pi m w^{-1}}} - \frac{1}{2\pi w^{-1} m}
= -\frac{1}{2\pi i} \sum_{\substack{n=-\infty \\ n \neq 0}}^{\infty}
  \frac{e^{2\pi i\alpha n}}{w^{-1} m i - n}.$$ -/
theorem fourier_partial_fraction_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {w : ℂ} (hw : 0 < w.re) {m : ℤ} (hm : m ≠ 0) :
    HasSum (fun n : ℤ =>
        if n = 0 then 0
        else Complex.exp (2 * Real.pi * Complex.I * α * n) / (w⁻¹ * m * Complex.I - n))
      (-(2 * Real.pi * Complex.I *
        (Complex.exp (-2 * Real.pi * m * α * w⁻¹) / (1 - Complex.exp (-2 * Real.pi * m * w⁻¹)) -
          1 / (2 * Real.pi * w⁻¹ * m))))
      (SummationFilter.symmetricIcc ℤ) := by
  have hw' := inv_re_pos hw
  have h := (fourier_partial_fraction hα0 hα1 hw' (neg_ne_zero.mpr hm)).neg
  have h1 : HasSum (fun n : ℤ =>
        if n = 0 then 0
        else Complex.exp (2 * Real.pi * Complex.I * α * n) / (w⁻¹ * m * Complex.I - n))
      (-(2 * Real.pi * Complex.I *
        (Complex.exp (2 * Real.pi * ((-m : ℤ) : ℂ) * α * w⁻¹) /
            (1 - Complex.exp (2 * Real.pi * ((-m : ℤ) : ℂ) * w⁻¹)) +
          1 / (2 * Real.pi * w⁻¹ * ((-m : ℤ) : ℂ)))))
      (SummationFilter.symmetricIcc ℤ) := by
    refine h.congr_fun fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      have hd1 : w⁻¹ * ((-m : ℤ) : ℂ) * Complex.I + (n : ℂ) ≠ 0 := ne_zero_of_im_ne (by
        simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, sub_zero, Int.cast_neg, Complex.neg_re, Complex.neg_im,
          Complex.intCast_re, Complex.intCast_im, neg_zero]
        exact mul_ne_zero hw'.ne' (neg_ne_zero.mpr (Int.cast_ne_zero.mpr hm)))
      have hd2 : w⁻¹ * (m : ℂ) * Complex.I - (n : ℂ) ≠ 0 := ne_zero_of_im_ne (by
        simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, sub_zero, Complex.intCast_re, Complex.intCast_im]
        exact mul_ne_zero hw'.ne' (Int.cast_ne_zero.mpr hm))
      rw [← neg_div, div_eq_div_iff hd2 hd1]; simp only [Int.cast_neg]; ring
  convert h1 using 2; simp only [Int.cast_neg, mul_neg, neg_mul, div_neg, sub_eq_add_neg]


end Papers.arxiv_2209_01131
