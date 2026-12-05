module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lautzenheiser, "A Note on Fourier
   Eigenfunctions in Four Dimensions", arXiv:2208.14534, https://arxiv.org/abs/2208.14534.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.LemniscaticMoment
public import PaperLib.NumberTheory.ModularForms.RamanujanTau
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Jacobi Theta Functions, Sign Radius, and the Modular Discriminant

This module formalizes the foundational modular and analytic ingredients from Sections 1 and 2 of
Daniel Lautzenheiser's *A Note on Fourier Eigenfunctions in Four Dimensions* (`arXiv:2208.14534`):

1. **Sign radius** `signRadius` of a real-valued function on a normed additive commutative group,
   together with its basic lower/upper bound API.
2. **Jacobi theta functions** `theta2`, `theta3`, and `theta4` on the upper half-plane
   $\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$, their `HasSum` series expansions, and
   holomorphy.
3. **Modular transformations** of $\Theta_2, \Theta_3, \Theta_4$ (and their 4th and 12th powers)
   under $S : z \mapsto -1/z$ and $T : z \mapsto z + 1$ (and $z \mapsto z + 2$).
4. **Real-valuedness and strict positivity** of $\Theta_2(it), \Theta_3(it), \Theta_4(it)$ on the
   positive imaginary axis $t > 0$.
5. **Jacobi's fourth-power identity** $\Theta_3(z)^4 = \Theta_2(z)^4 + \Theta_4(z)^4$ on the upper
   half-plane, proved via parity duplication on the imaginary axis and analytic continuation.
6. **$q$-expansions at $i\infty$** of $\Theta_2^4, \Theta_3^4, \Theta_4^4$ and
   $\Theta_2^{12}, \Theta_3^{12}, \Theta_4^{12}$, both as `Asymptotics.IsBigO` statements at
   `UpperHalfPlane.atImInfty` and as explicit quantitative bounds for $\mathrm{Im}(z) \ge 1$.
7. **The modular discriminant** $\Delta$, connecting Mathlib's `ModularForm.discriminant` (and an
   upper-half-plane extension `discriminantC`) to its infinite product, $\eta^{24}$, Ramanujan's
   $\tau$-series, $(E_4^3 - E_6^2)/1728$, strict positivity on the positive imaginary axis, and
   quantitative $q$-expansion bounds.

## Main declarations

- `Papers.«arxiv-2208.14534».signRadius`, `signRadius_def`, `bddBelow_signRadiusSet`,
  `signRadius_nonneg`, `signRadius_le`, `le_signRadius_of_neg`, `lt_signRadius_of_exists_neg`
- `Papers.«arxiv-2208.14534».theta2`, `theta3`, `theta4`, `theta2_hasSum`, `theta3_hasSum`,
  `theta4_hasSum`, `differentiableOn_theta2`, `differentiableOn_theta3`, `differentiableOn_theta4`
- `Papers.«arxiv-2208.14534».theta2_neg_one_div`, `theta3_neg_one_div`, `theta4_neg_one_div`,
  `theta2_add_one`, `theta3_add_one`, `theta4_add_one`, and 4th/12th power variants
- `Papers.«arxiv-2208.14534».theta2_I_mul_pos`, `theta3_I_mul_pos`, `theta4_I_mul_pos`
- `Papers.«arxiv-2208.14534».jacobi_theta_fourth_pow_identity`
- `Papers.«arxiv-2208.14534».qHalf`, `qParam`, quantitative bounds `norm_theta2_pow_four_sub_le`,
  `norm_theta3_pow_four_sub_le`, `norm_theta4_pow_four_sub_le`, and `IsBigO` asymptotics
- `Papers.«arxiv-2208.14534».discriminantC`, `discriminant_eq_q_prod`, `discriminant_eq_eta_pow`,
  `discriminant_hasSum_ramanujanTau`, `discriminant_eq_E₄_cube_sub_E₆_sq`,
  `discriminant_I_mul_pos`, `discriminant_qExpansion_asymptotic`,
  `norm_discriminant_div_qParam_sub_le`, `norm_discriminant_ge_of_one_le_im`

## Source correspondence

- `modularv4.tex`, Section 1 (sign radius) and Section 2 (Jacobi
  theta functions, modular transformations, $q$-expansions, Jacobi identity, and $\Delta$).
-/

@[expose] public section

open Complex Filter Set Topology
open scoped Real UpperHalfPlane

namespace Papers.arxiv_2208_14534

/-! ### 1. Sign Radius -/

/-- The sign radius of a real-valued function $f : E \to \mathbb{R}$ on a normed space, defined as
$r_f = \inf \{ M \ge 0 \mid \forall x \in E,\ \|x\| \ge M \implies f(x) \ge 0 \}$. -/
noncomputable def signRadius {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) : ℝ :=
  sInf { M : ℝ | 0 ≤ M ∧ ∀ x : E, M ≤ ‖x‖ → 0 ≤ f x }

/-- Definitional unfolding of `signRadius`. -/
lemma signRadius_def {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) :
    signRadius f = sInf { M : ℝ | 0 ≤ M ∧ ∀ x : E, M ≤ ‖x‖ → 0 ≤ f x } := rfl

/-- The set defining `signRadius f` is bounded below by `0`. -/
theorem bddBelow_signRadiusSet {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) :
    BddBelow { M : ℝ | 0 ≤ M ∧ ∀ x : E, M ≤ ‖x‖ → 0 ≤ f x } := ⟨0, fun _ hM ↦ hM.1⟩

/-- The sign radius of any function is nonnegative. -/
theorem signRadius_nonneg {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) :
    0 ≤ signRadius f := by
  rw [signRadius_def]
  rcases ({ M : ℝ | 0 ≤ M ∧ ∀ x : E, M ≤ ‖x‖ → 0 ≤ f x }).eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h fun _ hM ↦ hM.1

/-- If $M \ge 0$ and $f(x) \ge 0$ for all $\|x\| \ge M$, then `signRadius f ≤ M`. -/
theorem signRadius_le {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : E, M ≤ ‖x‖ → 0 ≤ f x) : signRadius f ≤ M :=
  csInf_le (bddBelow_signRadiusSet f) ⟨hM0, hM⟩

/-- If $f(x) < 0$ and the defining set of `signRadius f` is nonempty, then `‖x‖ ≤ signRadius f`. -/
theorem le_signRadius_of_neg {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) {x : E}
    (hne : { M : ℝ | 0 ≤ M ∧ ∀ y : E, M ≤ ‖y‖ → 0 ≤ f y }.Nonempty)
    (hx : f x < 0) : ‖x‖ ≤ signRadius f := by
  rw [signRadius_def]; refine le_csInf hne fun M hM ↦ ?_
  by_contra! hlt; exact absurd (hM.2 x hlt.le) (not_le_of_gt hx)

/-- If there exists $x$ with $r < \|x\|$ and $f(x) < 0$ (and the defining set is nonempty), then
$r < \mathrm{signRadius}(f)$. -/
theorem lt_signRadius_of_exists_neg {E : Type*} [NormedAddCommGroup E] (f : E → ℝ) {r : ℝ}
    (hne : { M : ℝ | 0 ≤ M ∧ ∀ x : E, M ≤ ‖x‖ → 0 ≤ f x }.Nonempty)
    (h : ∃ x : E, r < ‖x‖ ∧ f x < 0) : r < signRadius f := by
  obtain ⟨x, hrx, hfx⟩ := h; exact hrx.trans_le (le_signRadius_of_neg f hne hfx)

/-! ### 2. Jacobi Theta Functions $\Theta_2, \Theta_3, \Theta_4$ on $\mathbb{C}$ -/

/-- Jacobi's theta function $\Theta_2(z) = \sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 z}$. -/
noncomputable def theta2 (z : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * z / 4) * jacobiTheta₂ (z / 2) z

/-- Jacobi's theta function $\Theta_3(z) = \sum_{n \in \mathbb{Z}} e^{\pi i n^2 z}$. -/
noncomputable def theta3 (z : ℂ) : ℂ := jacobiTheta₂ 0 z

/-- Jacobi's theta function $\Theta_4(z) = \sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i n^2 z}$. -/
noncomputable def theta4 (z : ℂ) : ℂ := jacobiTheta₂ (1 / 2) z

/-- Definitional unfolding of `theta2`. -/
lemma theta2_def (z : ℂ) :
    theta2 z = Complex.exp (Real.pi * Complex.I * z / 4) * jacobiTheta₂ (z / 2) z := rfl

/-- Definitional unfolding of `theta3`. -/
lemma theta3_def (z : ℂ) : theta3 z = jacobiTheta₂ 0 z := rfl

/-- Definitional unfolding of `theta4`. -/
lemma theta4_def (z : ℂ) : theta4 z = jacobiTheta₂ (1 / 2) z := rfl

/-- Bridge between `theta3` and Mathlib's one-variable `jacobiTheta`. -/
lemma theta3_eq_jacobiTheta (z : ℂ) : theta3 z = jacobiTheta z :=
  (jacobiTheta_eq_jacobiTheta₂ z).symm

/-- Series expansion $\Theta_2(z) = \sum_{n \in \mathbb{Z}} e^{\pi i (n + 1/2)^2 z}$ for
$\mathrm{Im}(z) > 0$. -/
theorem theta2_hasSum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℤ ↦ Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * z))
      (theta2 z) := by
  rw [theta2_def]
  refine ((hasSum_jacobiTheta₂_term (z / 2) hz).mul_left
    (Complex.exp (Real.pi * Complex.I * z / 4))).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]; congr 1; ring

/-- Series expansion $\Theta_3(z) = \sum_{n \in \mathbb{Z}} e^{\pi i n^2 z}$ for
$\mathrm{Im}(z) > 0$. -/
theorem theta3_hasSum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℤ ↦ Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z)) (theta3 z) := by
  rw [theta3_def]
  refine (hasSum_jacobiTheta₂_term 0 hz).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term]; congr 1; ring

/-- Series expansion $\Theta_4(z) = \sum_{n \in \mathbb{Z}} (-1)^n e^{\pi i n^2 z}$ for
$\mathrm{Im}(z) > 0$. -/
theorem theta4_hasSum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℤ ↦ (-1 : ℂ) ^ n * Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z))
      (theta4 z) := by
  rw [theta4_def]
  refine (hasSum_jacobiTheta₂_term (1 / 2) hz).congr_fun fun n ↦ ?_
  rw [jacobiTheta₂_term, show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2) +
      (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * z =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * z by
    ring, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- Complex differentiability of `theta2` at any point in the upper half-plane. -/
theorem differentiableAt_theta2 {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ theta2 z := by
  change DifferentiableAt ℂ
    (fun w : ℂ ↦ Complex.exp (Real.pi * Complex.I * w / 4) * jacobiTheta₂ (w / 2) w) z
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (Real.pi * Complex.I * w / 4)) z := by
    fun_prop
  exact h1.mul (DifferentiableAt.comp (f := fun w : ℂ ↦ (w / 2, w)) z
    (hasFDerivAt_jacobiTheta₂ (z / 2) hz).differentiableAt
    ((differentiableAt_id.div_const (2 : ℂ)).prodMk differentiableAt_id))

/-- Complex differentiability of `theta3` at any point in the upper half-plane. -/
theorem differentiableAt_theta3 {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ theta3 z := by
  change DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta₂ 0 w) z
  exact (hasFDerivAt_jacobiTheta₂ 0 hz).differentiableAt.comp z
    ((differentiableAt_const (0 : ℂ)).prodMk differentiableAt_id)

/-- Complex differentiability of `theta4` at any point in the upper half-plane. -/
theorem differentiableAt_theta4 {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ theta4 z := by
  change DifferentiableAt ℂ (fun w : ℂ ↦ jacobiTheta₂ (1 / 2) w) z
  exact (hasFDerivAt_jacobiTheta₂ (1 / 2) hz).differentiableAt.comp z
    ((differentiableAt_const (1 / 2 : ℂ)).prodMk differentiableAt_id)

/-- `theta2` is holomorphic on the upper half-plane
$\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$. -/
theorem differentiableOn_theta2 : DifferentiableOn ℂ theta2 {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (differentiableAt_theta2 hz).differentiableWithinAt

/-- `theta3` is holomorphic on the upper half-plane
$\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$. -/
theorem differentiableOn_theta3 : DifferentiableOn ℂ theta3 {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (differentiableAt_theta3 hz).differentiableWithinAt

/-- `theta4` is holomorphic on the upper half-plane
$\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$. -/
theorem differentiableOn_theta4 : DifferentiableOn ℂ theta4 {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (differentiableAt_theta4 hz).differentiableWithinAt

/-! ### 3. Modular Transformations of $\Theta_2, \Theta_3, \Theta_4$ -/

private lemma neg_I_mul_ne_zero {z : ℂ} (hz : 0 < z.im) : -Complex.I * z ≠ 0 := by
  intro h; have hre := congrArg Complex.re h
  simp only [neg_mul, neg_re, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, neg_neg,
    zero_re] at hre
  linarith

private lemma cpow_half_ne_zero {z : ℂ} (hz : 0 < z.im) :
    (-Complex.I * z) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl (neg_I_mul_ne_zero hz)

/-- For $\mathrm{Im}(z) > 0$, $((-i z)^{1/2})^4 = -z^2$. -/
theorem cpow_half_pow_four {z : ℂ} (hz : 0 < z.im) :
    ((-Complex.I * z) ^ (1 / 2 : ℂ)) ^ 4 = -z ^ 2 := by
  have hw : -Complex.I * z ≠ 0 := neg_I_mul_ne_zero hz
  have hsq : ((-Complex.I * z) ^ (1 / 2 : ℂ)) ^ 2 = -Complex.I * z := by
    rw [Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * (Complex.log (-Complex.I * z) * (1 / 2 : ℂ)) =
        Complex.log (-Complex.I * z) by push_cast; ring, Complex.exp_log hw]
  rw [show ((-Complex.I * z) ^ (1 / 2 : ℂ)) ^ 4 = (((-Complex.I * z) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 by
    ring, hsq]
  calc (-Complex.I * z) ^ 2 = Complex.I ^ 2 * z ^ 2 := by ring
    _ = -z ^ 2 := by rw [Complex.I_sq, neg_one_mul]

/-- For $\mathrm{Im}(z) > 0$, $((-i z)^{1/2})^{12} = -z^6$. -/
theorem cpow_half_pow_twelve {z : ℂ} (hz : 0 < z.im) :
    ((-Complex.I * z) ^ (1 / 2 : ℂ)) ^ 12 = -z ^ 6 := by
  rw [show ((-Complex.I * z) ^ (1 / 2 : ℂ)) ^ 12 = (((-Complex.I * z) ^ (1 / 2 : ℂ)) ^ 4) ^ 3 by
    ring, cpow_half_pow_four hz]; ring

/-- Modular $S$-transformation $\Theta_2(-1/z) = (-i z)^{1/2} \Theta_4(z)$ for
$\mathrm{Im}(z) > 0$. -/
theorem theta2_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    theta2 (-1 / z) = (-Complex.I * z) ^ (1 / 2 : ℂ) * theta4 z := by
  have hfe := jacobiTheta₂_functional_equation (1 / 2) z
  rw [← theta4_def] at hfe
  have hne : (-Complex.I * z) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hz
  have harg2 : jacobiTheta₂ ((1 / 2 : ℂ) / z) (-1 / z) =
      jacobiTheta₂ ((-1 / z) / 2) (-1 / z) := by rw [← jacobiTheta₂_neg_left]; congr 1; ring
  rw [show -(Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) ^ 2 / z =
      Real.pi * Complex.I * (-1 / z) / 4 by ring, harg2] at hfe
  rw [hfe, ← mul_assoc, ← mul_assoc, mul_one_div, div_self hne, one_mul, theta2_def]

/-- Modular $S$-transformation $\Theta_3(-1/z) = (-i z)^{1/2} \Theta_3(z)$ for
$\mathrm{Im}(z) > 0$. -/
theorem theta3_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    theta3 (-1 / z) = (-Complex.I * z) ^ (1 / 2 : ℂ) * theta3 z := by
  have hfe := jacobiTheta₂_functional_equation 0 z
  have hne : (-Complex.I * z) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hz
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    Complex.exp_zero, mul_one, ← theta3_def] at hfe
  rw [hfe, ← mul_assoc, mul_one_div, div_self hne, one_mul]

/-- Modular $S$-transformation $\Theta_4(-1/z) = (-i z)^{1/2} \Theta_2(z)$ for
$\mathrm{Im}(z) > 0$. -/
theorem theta4_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    theta4 (-1 / z) = (-Complex.I * z) ^ (1 / 2 : ℂ) * theta2 z := by
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl 0 hz
  have hfe := jacobiTheta₂_functional_equation (z / 2) z
  have hne : (-Complex.I * z) ^ (1 / 2 : ℂ) ≠ 0 := cpow_half_ne_zero hz
  rw [show -(Real.pi : ℂ) * Complex.I * (z / 2) ^ 2 / z =
      -(Real.pi * Complex.I * z / 4) by field_simp; ring,
    show (z / 2) / z = (1 / 2 : ℂ) by field_simp, ← theta4_def] at hfe
  calc theta4 (-1 / z)
      = ((-Complex.I * z) ^ (1 / 2 : ℂ) / (-Complex.I * z) ^ (1 / 2 : ℂ)) *
          Complex.exp (Real.pi * Complex.I * z / 4 + -(Real.pi * Complex.I * z / 4)) *
          theta4 (-1 / z) := by
        rw [div_self hne, add_neg_cancel, Complex.exp_zero, one_mul, one_mul]
    _ = (-Complex.I * z) ^ (1 / 2 : ℂ) *
          (Complex.exp (Real.pi * Complex.I * z / 4) *
            (1 / (-Complex.I * z) ^ (1 / 2 : ℂ) *
              Complex.exp (-(Real.pi * Complex.I * z / 4)) * theta4 (-1 / z))) := by
        rw [Complex.exp_add]; ring
    _ = (-Complex.I * z) ^ (1 / 2 : ℂ) * theta2 z := by rw [← hfe, ← theta2_def]

/-- Fourth-power modular $S$-transformation $\Theta_2(-1/z)^4 = -z^2 \Theta_4(z)^4$. -/
theorem theta2_neg_one_div_pow_four {z : ℂ} (hz : 0 < z.im) :
    theta2 (-1 / z) ^ 4 = -z ^ 2 * theta4 z ^ 4 := by
  rw [theta2_neg_one_div hz, mul_pow, cpow_half_pow_four hz]

/-- Fourth-power modular $S$-transformation $\Theta_3(-1/z)^4 = -z^2 \Theta_3(z)^4$. -/
theorem theta3_neg_one_div_pow_four {z : ℂ} (hz : 0 < z.im) :
    theta3 (-1 / z) ^ 4 = -z ^ 2 * theta3 z ^ 4 := by
  rw [theta3_neg_one_div hz, mul_pow, cpow_half_pow_four hz]

/-- Fourth-power modular $S$-transformation $\Theta_4(-1/z)^4 = -z^2 \Theta_2(z)^4$. -/
theorem theta4_neg_one_div_pow_four {z : ℂ} (hz : 0 < z.im) :
    theta4 (-1 / z) ^ 4 = -z ^ 2 * theta2 z ^ 4 := by
  rw [theta4_neg_one_div hz, mul_pow, cpow_half_pow_four hz]

/-- Twelfth-power modular $S$-transformation $\Theta_2(-1/z)^{12} = -z^6 \Theta_4(z)^{12}$. -/
theorem theta2_neg_one_div_pow_twelve {z : ℂ} (hz : 0 < z.im) :
    theta2 (-1 / z) ^ 12 = -z ^ 6 * theta4 z ^ 12 := by
  rw [theta2_neg_one_div hz, mul_pow, cpow_half_pow_twelve hz]

/-- Twelfth-power modular $S$-transformation $\Theta_3(-1/z)^{12} = -z^6 \Theta_3(z)^{12}$. -/
theorem theta3_neg_one_div_pow_twelve {z : ℂ} (hz : 0 < z.im) :
    theta3 (-1 / z) ^ 12 = -z ^ 6 * theta3 z ^ 12 := by
  rw [theta3_neg_one_div hz, mul_pow, cpow_half_pow_twelve hz]

/-- Twelfth-power modular $S$-transformation $\Theta_4(-1/z)^{12} = -z^6 \Theta_2(z)^{12}$. -/
theorem theta4_neg_one_div_pow_twelve {z : ℂ} (hz : 0 < z.im) :
    theta4 (-1 / z) ^ 12 = -z ^ 6 * theta2 z ^ 12 := by
  rw [theta4_neg_one_div hz, mul_pow, cpow_half_pow_twelve hz]

private lemma cexp_pi_I_mul_even {k : ℤ} (hk : Even k) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (k : ℂ)) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  rw [show (Real.pi : ℂ) * Complex.I * ((m + m : ℤ) : ℂ) =
      (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

/-- Modular $T$-transformation $\Theta_2(z + 1) = e^{i\pi/4} \Theta_2(z)$. -/
theorem theta2_add_one (z : ℂ) :
    theta2 (z + 1) = Complex.exp (Complex.I * Real.pi / 4) * theta2 z := by
  rw [theta2_def, theta2_def]
  have hper : jacobiTheta₂ ((z + 1) / 2) (z + 1) = jacobiTheta₂ (z / 2) z := by
    refine tsum_congr fun n ↦ ?_
    rw [jacobiTheta₂_term, jacobiTheta₂_term,
      show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((z + 1) / 2) +
          (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (z + 1) =
          (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (z / 2) +
            (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * z) +
            (Real.pi : ℂ) * Complex.I * ((n * (n + 1) : ℤ) : ℂ) by push_cast; ring,
      Complex.exp_add, cexp_pi_I_mul_even (Int.even_mul_succ_self n), mul_one]
  rw [hper, show (Real.pi : ℂ) * Complex.I * (z + 1) / 4 =
      Complex.I * (Real.pi : ℂ) / 4 + (Real.pi : ℂ) * Complex.I * z / 4 by ring,
    Complex.exp_add, mul_assoc]

/-- Modular $T$-transformation $\Theta_3(z + 1) = \Theta_4(z)$. -/
theorem theta3_add_one (z : ℂ) : theta3 (z + 1) = theta4 z := by
  rw [theta3_def, theta4_def]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * 0 +
        (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (z + 1) =
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2) +
          (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * z) +
          (Real.pi : ℂ) * Complex.I * ((n * (n - 1) : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, cexp_pi_I_mul_even (Int.even_mul_pred_self n), mul_one]

/-- Modular $T$-transformation $\Theta_4(z + 1) = \Theta_3(z)$. -/
theorem theta4_add_one (z : ℂ) : theta4 (z + 1) = theta3 z := by
  rw [theta4_def, theta3_def]
  refine tsum_congr fun n ↦ ?_
  rw [jacobiTheta₂_term, jacobiTheta₂_term,
    show 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (1 / 2) +
        (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * (z + 1) =
        (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * 0 +
          (Real.pi : ℂ) * Complex.I * (n : ℂ) ^ 2 * z) +
          (Real.pi : ℂ) * Complex.I * ((n * (n + 1) : ℤ) : ℂ) by push_cast; ring,
    Complex.exp_add, cexp_pi_I_mul_even (Int.even_mul_succ_self n), mul_one]

private lemma cexp_I_pi_div_four_pow_four :
    Complex.exp (Complex.I * Real.pi / 4) ^ 4 = -1 := by
  rw [← Complex.exp_nat_mul, show ((4 : ℕ) : ℂ) * (Complex.I * (Real.pi : ℂ) / 4) =
    (Real.pi : ℂ) * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

/-- Fourth-power $T$-transformation $\Theta_2(z + 1)^4 = -\Theta_2(z)^4$. -/
theorem theta2_add_one_pow_four (z : ℂ) : theta2 (z + 1) ^ 4 = -theta2 z ^ 4 := by
  rw [theta2_add_one, mul_pow, cexp_I_pi_div_four_pow_four, neg_one_mul]

/-- Twelfth-power $T$-transformation $\Theta_2(z + 1)^{12} = -\Theta_2(z)^{12}$. -/
theorem theta2_add_one_pow_twelve (z : ℂ) : theta2 (z + 1) ^ 12 = -theta2 z ^ 12 := by
  rw [show theta2 (z + 1) ^ 12 = (theta2 (z + 1) ^ 4) ^ 3 by ring, theta2_add_one_pow_four]; ring

/-- Twelfth-power $T$-transformation $\Theta_3(z + 1)^{12} = \Theta_4(z)^{12}$. -/
theorem theta3_add_one_pow_twelve (z : ℂ) : theta3 (z + 1) ^ 12 = theta4 z ^ 12 := by
  rw [theta3_add_one]

/-- Twelfth-power $T$-transformation $\Theta_4(z + 1)^{12} = \Theta_3(z)^{12}$. -/
theorem theta4_add_one_pow_twelve (z : ℂ) : theta4 (z + 1) ^ 12 = theta3 z ^ 12 := by
  rw [theta4_add_one]

/-- Periodicity $\Theta_2(z + 2)^4 = \Theta_2(z)^4$. -/
theorem theta2_add_two_pow_four (z : ℂ) : theta2 (z + 2) ^ 4 = theta2 z ^ 4 := by
  rw [show z + 2 = (z + 1) + 1 by ring, theta2_add_one_pow_four, theta2_add_one_pow_four, neg_neg]

/-- Periodicity $\Theta_2(z + 2)^{12} = \Theta_2(z)^{12}$. -/
theorem theta2_add_two_pow_twelve (z : ℂ) : theta2 (z + 2) ^ 12 = theta2 z ^ 12 := by
  rw [show z + 2 = (z + 1) + 1 by ring, theta2_add_one_pow_twelve, theta2_add_one_pow_twelve,
    neg_neg]

/-- Periodicity $\Theta_3(z + 2) = \Theta_3(z)$. -/
theorem theta3_add_two (z : ℂ) : theta3 (z + 2) = theta3 z := by
  rw [show z + 2 = (z + 1) + 1 by ring, theta3_add_one, theta4_add_one]

/-- Periodicity $\Theta_4(z + 2) = \Theta_4(z)$. -/
theorem theta4_add_two (z : ℂ) : theta4 (z + 2) = theta4 z := by
  rw [show z + 2 = (z + 1) + 1 by ring, theta4_add_one, theta3_add_one]

/-! ### 4. Real-Valuedness and Positivity on the Imaginary Axis $z = i t$ ($t > 0$) -/

/-- On the positive imaginary axis $z = i t$ ($t > 0$), `theta3 (I * t)` coincides with
`Real.jacobiTheta₃ t` coerced to $\mathbb{C}$. -/
theorem theta3_I_mul_eq_ofReal {t : ℝ} (ht : 0 < t) :
    theta3 (Complex.I * t) = (Real.jacobiTheta₃ t : ℂ) := by
  rw [theta3_eq_jacobiTheta, Real.ofReal_jacobiTheta₃ ht]

/-- On the imaginary axis $z = i t$, `theta4 (I * t)` coincides with `Real.jacobiTheta₄ t` coerced
to $\mathbb{C}$. -/
theorem theta4_I_mul_eq_ofReal (t : ℝ) :
    theta4 (Complex.I * t) = (Real.jacobiTheta₄ t : ℂ) := by
  rw [← theta3_add_one, theta3_eq_jacobiTheta, add_comm, Real.ofReal_jacobiTheta₄ t]

private lemma cexp_theta2_I_mul (n : ℤ) (t : ℝ) :
    Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (Complex.I * (t : ℂ))) =
      ((Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * t) : ℝ) : ℂ) := by
  have hexp : (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * (Complex.I * (t : ℂ)) =
      ((-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * t : ℝ) : ℂ) := by
    push_cast; linear_combination (Real.pi : ℂ) * ((n : ℂ) + 1 / 2) ^ 2 * (t : ℂ) * Complex.I_sq
  rw [hexp, ← Complex.ofReal_exp]

private lemma summable_exp_neg_pi_mul_add_half_sq (t : ℝ) (ht : 0 < t) :
    Summable fun n : ℤ ↦ Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * t) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simp [ht]
  refine (Complex.reCLM.summable (theta2_hasSum him).summable).congr fun n ↦ ?_
  change (Complex.exp (Real.pi * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 *
    (Complex.I * (t : ℂ)))).re = Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * t)
  rw [cexp_theta2_I_mul, Complex.ofReal_re]

/-- On the positive imaginary axis $z = i t$ ($t > 0$), `theta2 (I * t)` is the coercion to
$\mathbb{C}$ of the positive real series $\sum_{n \in \mathbb{Z}} e^{-\pi (n + 1/2)^2 t}$. -/
theorem theta2_I_mul_eq_ofReal {t : ℝ} (ht : 0 < t) :
    theta2 (Complex.I * t) =
      ((∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * t) : ℝ) : ℂ) := by
  have him : 0 < (Complex.I * (t : ℂ)).im := by simp [ht]
  rw [Complex.ofReal_tsum]
  exact (theta2_hasSum him).tsum_eq.symm.trans (tsum_congr fun n ↦ cexp_theta2_I_mul n t)

/-- For every $t > 0$, $\Theta_2(i t)$ is a strictly positive real number. -/
theorem theta2_I_mul_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ theta2 (Complex.I * t) = r :=
  ⟨∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * t),
    (summable_exp_neg_pi_mul_add_half_sq t ht).tsum_pos
      (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _),
    theta2_I_mul_eq_ofReal ht⟩

/-- For every $t > 0$, $\Theta_3(i t)$ is a strictly positive real number. -/
theorem theta3_I_mul_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ theta3 (Complex.I * t) = r :=
  ⟨Real.jacobiTheta₃ t, Real.jacobiTheta₃_pos ht, theta3_I_mul_eq_ofReal ht⟩

/-- For every $t > 0$, $\Theta_4(i t)$ is a strictly positive real number. -/
theorem theta4_I_mul_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ theta4 (Complex.I * t) = r :=
  ⟨Real.jacobiTheta₄ t, Real.jacobiTheta₄_pos ht, theta4_I_mul_eq_ofReal t⟩

/-- For every $t > 0$, $\mathrm{Re}(\Theta_2(i t)) > 0$. -/
theorem theta2_I_mul_re_pos {t : ℝ} (ht : 0 < t) : 0 < (theta2 (Complex.I * t)).re := by
  obtain ⟨r, hr, h⟩ := theta2_I_mul_pos ht; rw [h]; exact hr

/-- For every $t > 0$, $\mathrm{Im}(\Theta_2(i t)) = 0$. -/
theorem theta2_I_mul_im {t : ℝ} (ht : 0 < t) : (theta2 (Complex.I * t)).im = 0 := by
  obtain ⟨r, _, h⟩ := theta2_I_mul_pos ht; rw [h]; rfl

/-- For every $t > 0$, $\mathrm{Im}(\Theta_3(i t)) = 0$. -/
theorem theta3_I_mul_im {t : ℝ} (ht : 0 < t) : (theta3 (Complex.I * t)).im = 0 := by
  rw [theta3_I_mul_eq_ofReal ht]; rfl

/-- For every $t > 0$, $\mathrm{Im}(\Theta_4(i t)) = 0$. -/
theorem theta4_I_mul_im (t : ℝ) : (theta4 (Complex.I * t)).im = 0 := by
  rw [theta4_I_mul_eq_ofReal t]; rfl

/-! ### 5. Jacobi's Fourth-Power Identity $\Theta_3(z)^4 = \Theta_2(z)^4 + \Theta_4(z)^4$ -/

private def intProdParityEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | .inl (u, v) => (u + v, u - v)
    | .inr (u, v) => (u + v + 1, u - v)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then
      .inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
    else
      .inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  left_inv
    | .inl (u, v) => by
      have hmod : (u + v + (u - v)) % 2 = 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inl.injEq, Prod.mk.injEq]; omega
    | .inr (u, v) => by
      have hmod : (u + v + 1 + (u - v)) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte, Sum.inr.injEq, Prod.mk.injEq]; omega
  right_inv
    | (m, n) => by
      by_cases hmod : (m + n) % 2 = 0
      · simp only [hmod, ↓reduceIte, Prod.mk.injEq]; omega
      · simp only [hmod, ↓reduceIte, Prod.mk.injEq]; omega

private lemma tsum_int_prod_parity {F : ℤ × ℤ → ℝ} (hF : Summable F) :
    ∑' p : ℤ × ℤ, F p =
      (∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q))) +
        ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q)) := by
  have hcomp : Summable (F ∘ intProdParityEquiv) :=
    (Equiv.summable_iff intProdParityEquiv).mpr hF
  rw [← intProdParityEquiv.tsum_eq F]
  exact Summable.tsum_sum (hcomp.comp_injective Sum.inl_injective)
    (hcomp.comp_injective Sum.inr_injective)

private lemma summable_norm_exp_neg_pi_mul_sq {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ ↦ ‖Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)‖ := by
  simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using
    Real.summable_exp_neg_pi_mul_sq_int ht

private lemma summable_norm_exp_neg_pi_mul_add_half_sq {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℤ ↦ ‖Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * t)‖ := by
  simpa only [Real.norm_of_nonneg (Real.exp_pos _).le] using
    summable_exp_neg_pi_mul_add_half_sq t ht

private lemma theta2_re_eq_tsum {t : ℝ} (ht : 0 < t) :
    (theta2 (Complex.I * t)).re =
      ∑' n : ℤ, Real.exp (-Real.pi * ((n : ℝ) + 1 / 2) ^ 2 * t) := by
  rw [theta2_I_mul_eq_ofReal ht, Complex.ofReal_re]

private lemma jacobiTheta₃_sq_sub_jacobiTheta₄_sq_div_two {t : ℝ} (ht : 0 < t) :
    (Real.jacobiTheta₃ t ^ 2 - Real.jacobiTheta₄ t ^ 2) / 2 =
      (theta2 (Complex.I * ((2 * t : ℝ) : ℂ))).re ^ 2 := by
  have h3 := summable_norm_exp_neg_pi_mul_sq ht
  have h4 : Summable fun n : ℤ ↦ ‖(-1 : ℝ) ^ n * Real.exp (-Real.pi * (n : ℝ) ^ 2 * t)‖ :=
    h3.congr fun n ↦ by simp [norm_mul, norm_zpow]
  have h2 := summable_norm_exp_neg_pi_mul_add_half_sq (mul_pos two_pos ht)
  have h3p := summable_mul_of_summable_norm h3 h3
  have h4p := summable_mul_of_summable_norm h4 h4
  let F : ℤ × ℤ → ℝ := fun p ↦
    (Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * t) * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * t) -
      ((-1 : ℝ) ^ p.1 * Real.exp (-Real.pi * (p.1 : ℝ) ^ 2 * t)) *
        ((-1 : ℝ) ^ p.2 * Real.exp (-Real.pi * (p.2 : ℝ) ^ 2 * t))) / 2
  have hlhs : (Real.jacobiTheta₃ t ^ 2 - Real.jacobiTheta₄ t ^ 2) / 2 = ∑' p : ℤ × ℤ, F p := by
    rw [sq, sq, Real.jacobiTheta₃_def, Real.jacobiTheta₄_def,
      tsum_mul_tsum_of_summable_norm h3 h3, tsum_mul_tsum_of_summable_norm h4 h4,
      ← h3p.tsum_sub h4p, ← tsum_div_const]
  have heven : ∑' q : ℤ × ℤ, F (intProdParityEquiv (.inl q)) = 0 := by
    rw [← tsum_zero]; refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [F, intProdParityEquiv, Equiv.coe_fn_mk]
    have hpow : (-1 : ℝ) ^ (u + v) * (-1 : ℝ) ^ (u - v) = 1 := by
      rw [← zpow_add₀ (by norm_num), show u + v + (u - v) = 2 * u by ring, zpow_mul]; norm_num
    linear_combination
      -(Real.exp (-Real.pi * ((u + v : ℤ) : ℝ) ^ 2 * t) *
        Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * t) / 2) * hpow
  have hodd : (∑' q : ℤ × ℤ, F (intProdParityEquiv (.inr q))) =
      (theta2 (Complex.I * ((2 * t : ℝ) : ℂ))).re ^ 2 := by
    rw [sq, theta2_re_eq_tsum (mul_pos two_pos ht), tsum_mul_tsum_of_summable_norm h2 h2]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    have hF : F (intProdParityEquiv (.inr (u, v))) =
        (1 - (-1 : ℝ) ^ (u + v + 1) * (-1 : ℝ) ^ (u - v)) / 2 *
          (Real.exp (-Real.pi * ((u + v + 1 : ℤ) : ℝ) ^ 2 * t) *
            Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * t)) := by
      simp only [F, intProdParityEquiv, Equiv.coe_fn_mk]; ring
    have hpow : (-1 : ℝ) ^ (u + v + 1) * (-1 : ℝ) ^ (u - v) = -1 := by
      rw [← zpow_add₀ (by norm_num), show u + v + 1 + (u - v) = 2 * u + 1 by ring,
        zpow_add₀ (by norm_num), zpow_mul]; norm_num
    have hexp : Real.exp (-Real.pi * ((u + v + 1 : ℤ) : ℝ) ^ 2 * t) *
          Real.exp (-Real.pi * ((u - v : ℤ) : ℝ) ^ 2 * t) =
        Real.exp (-Real.pi * ((u : ℝ) + 1 / 2) ^ 2 * (2 * t)) *
          Real.exp (-Real.pi * ((v : ℝ) + 1 / 2) ^ 2 * (2 * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hF, hpow, hexp]; norm_num
  rw [hlhs, tsum_int_prod_parity ((h3p.sub h4p).div_const 2), heven, hodd, zero_add]

private lemma theta2_re_sq_eq_two_mul {t : ℝ} (ht : 0 < t) :
    (theta2 (Complex.I * t)).re ^ 2 =
      2 * (theta2 (Complex.I * ((2 * t : ℝ) : ℂ))).re * Real.jacobiTheta₃ (2 * t) := by
  have h1 := summable_norm_exp_neg_pi_mul_add_half_sq ht
  have h2a := summable_norm_exp_neg_pi_mul_add_half_sq (mul_pos two_pos ht)
  have h2b := summable_norm_exp_neg_pi_mul_sq (mul_pos two_pos ht)
  let G : ℤ × ℤ → ℝ := fun p ↦
    Real.exp (-Real.pi * ((p.1 : ℝ) + 1 / 2) ^ 2 * t) *
      Real.exp (-Real.pi * ((p.2 : ℝ) + 1 / 2) ^ 2 * t)
  have hlhs : (theta2 (Complex.I * t)).re ^ 2 = ∑' p : ℤ × ℤ, G p := by
    rw [sq, theta2_re_eq_tsum ht]; exact tsum_mul_tsum_of_summable_norm h1 h1
  have heven : (∑' q : ℤ × ℤ, G (intProdParityEquiv (.inl q))) =
      (theta2 (Complex.I * ((2 * t : ℝ) : ℂ))).re * Real.jacobiTheta₃ (2 * t) := by
    rw [theta2_re_eq_tsum (mul_pos two_pos ht), Real.jacobiTheta₃_def,
      tsum_mul_tsum_of_summable_norm h2a h2b]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [G, intProdParityEquiv, Equiv.coe_fn_mk, ← Real.exp_add]; congr 1; push_cast; ring
  have hodd : (∑' q : ℤ × ℤ, G (intProdParityEquiv (.inr q))) =
      (theta2 (Complex.I * ((2 * t : ℝ) : ℂ))).re * Real.jacobiTheta₃ (2 * t) := by
    let shift : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun q ↦ (q.1 - 1, q.2)
        invFun := fun q ↦ (q.1 + 1, q.2)
        left_inv := fun ⟨u, v⟩ ↦ by change (u - 1 + 1, v) = (u, v); simp
        right_inv := fun ⟨u, v⟩ ↦ by change (u + 1 - 1, v) = (u, v); simp }
    rw [← shift.tsum_eq (fun q ↦ G (intProdParityEquiv (.inr q))),
      mul_comm, Real.jacobiTheta₃_def, theta2_re_eq_tsum (mul_pos two_pos ht),
      tsum_mul_tsum_of_summable_norm h2b h2a]
    refine tsum_congr fun ⟨u, v⟩ ↦ ?_
    simp only [G, intProdParityEquiv, shift, Equiv.coe_fn_mk, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [hlhs, tsum_int_prod_parity (summable_mul_of_summable_norm h1 h1), heven, hodd, ← two_mul,
    mul_assoc]

private lemma jacobi_theta_fourth_pow_identity_I_mul {t : ℝ} (ht : 0 < t) :
    theta3 (Complex.I * t) ^ 4 = theta2 (Complex.I * t) ^ 4 + theta4 (Complex.I * t) ^ 4 := by
  rw [theta3_I_mul_eq_ofReal ht, theta4_I_mul_eq_ofReal t, theta2_I_mul_eq_ofReal ht,
    ← theta2_re_eq_tsum ht]
  norm_cast
  have hplus := Real.jacobiTheta₃_sq_add_jacobiTheta₄_sq_div_two ht
  have hminus := jacobiTheta₃_sq_sub_jacobiTheta₄_sq_div_two ht
  have hprod := theta2_re_sq_eq_two_mul ht
  set a := Real.jacobiTheta₃ t
  set b := Real.jacobiTheta₄ t
  set c := (theta2 (Complex.I * t)).re
  set a2 := Real.jacobiTheta₃ (2 * t)
  set c2 := (theta2 (Complex.I * ((2 * t : ℝ) : ℂ))).re
  have hab : a ^ 4 - b ^ 4 = (a ^ 2 + b ^ 2) * (a ^ 2 - b ^ 2) := by ring
  have h1 : a ^ 2 + b ^ 2 = 2 * a2 ^ 2 := by linear_combination 2 * hplus
  have h2 : a ^ 2 - b ^ 2 = 2 * c2 ^ 2 := by linear_combination 2 * hminus
  have h3 : 4 * a2 ^ 2 * c2 ^ 2 = c ^ 4 := by
    rw [show 4 * a2 ^ 2 * c2 ^ 2 = (2 * c2 * a2) ^ 2 by ring, ← hprod]; ring
  linear_combination hab + (a ^ 2 - b ^ 2) * h1 + (2 * a2 ^ 2) * h2 + h3

/-- **Jacobi's fourth-power identity**: for every $z$ in the upper half-plane,
$\Theta_3(z)^4 = \Theta_2(z)^4 + \Theta_4(z)^4$. -/
theorem jacobi_theta_fourth_pow_identity {z : ℂ} (hz : 0 < z.im) :
    theta3 z ^ 4 = theta2 z ^ 4 + theta4 z ^ 4 := by
  let U : Set ℂ := {w : ℂ | 0 < w.im}
  have hU_open : IsOpen U := continuous_im.isOpen_preimage _ isOpen_Ioi
  have hU_pre : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have hI_mem : Complex.I ∈ U := by simp [U]
  let f : ℂ → ℂ := fun w ↦ theta3 w ^ 4
  let g : ℂ → ℂ := fun w ↦ theta2 w ^ 4 + theta4 w ^ 4
  have hf : AnalyticOnNhd ℂ f U := (differentiableOn_theta3.fun_pow 4).analyticOnNhd hU_open
  have hg : AnalyticOnNhd ℂ g U :=
    ((differentiableOn_theta2.fun_pow 4).add (differentiableOn_theta4.fun_pow 4)).analyticOnNhd
      hU_open
  have hclos : Complex.I ∈ closure ({w | f w = g w} \ {Complex.I}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := 1 + ε / 2
    have ht : 0 < t := by positivity
    refine ⟨Complex.I * (t : ℂ), ⟨jacobi_theta_fourth_pow_identity_I_mul ht, ?_⟩, ?_⟩
    · intro h
      have him := congrArg Complex.im h
      simp only [mul_im, I_re, zero_mul, I_im, ofReal_re, one_mul, zero_add, ofReal_im, t] at him
      linarith
    · rw [Complex.dist_eq, norm_sub_rev]
      have hsub : Complex.I * (t : ℂ) - Complex.I = Complex.I * ((ε / 2 : ℝ) : ℂ) := by
        simp only [t, ofReal_add, ofReal_one]; ring
      rw [hsub, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
  exact hf.eqOn_of_preconnected_of_mem_closure hg hU_pre hI_mem hclos hz

/-! ### 6. $q$-Expansions of $\Theta_2^4, \Theta_3^4, \Theta_4^4$ and 12th Powers at $i\infty$ -/

/-- The half-period nome $q^{1/2} = e^{\pi i z}$. -/
noncomputable def qHalf (z : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * z)

/-- The modular nome $q = e^{2\pi i z}$. -/
noncomputable def qParam (z : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * z)

/-- Definitional unfolding of `qHalf`. -/
lemma qHalf_def (z : ℂ) : qHalf z = Complex.exp (Real.pi * Complex.I * z) := rfl

/-- Definitional unfolding of `qParam`. -/
lemma qParam_def (z : ℂ) : qParam z = Complex.exp (2 * Real.pi * Complex.I * z) := rfl

/-- Squaring `qHalf z` yields `qParam z`. -/
lemma qHalf_sq (z : ℂ) : qHalf z ^ 2 = qParam z := by
  rw [qHalf_def, qParam_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Bridge between `qParam` and Mathlib's `Function.Periodic.qParam 1`. -/
lemma qParam_eq_periodic_qParam (z : ℂ) : qParam z = Function.Periodic.qParam 1 z := by
  rw [qParam_def, Function.Periodic.qParam]; simp

/-- Norm of `qHalf z`: $\|e^{\pi i z}\| = e^{-\pi \mathrm{Im}(z)}$. -/
lemma norm_qHalf (z : ℂ) : ‖qHalf z‖ = Real.exp (-Real.pi * z.im) := by
  rw [qHalf_def, Complex.norm_exp]
  congr 1
  rw [show (Real.pi : ℂ) * Complex.I * z = ((Real.pi : ℝ) : ℂ) * (z * Complex.I) by ring,
    Complex.re_ofReal_mul, Complex.mul_I_re]
  ring

/-- Norm of `qParam z`: $\|e^{2\pi i z}\| = e^{-2\pi \mathrm{Im}(z)}$. -/
lemma norm_qParam (z : ℂ) : ‖qParam z‖ = Real.exp (-2 * Real.pi * z.im) := by
  rw [← qHalf_sq, norm_pow, norm_qHalf, ← Real.exp_nat_mul]; congr 1; push_cast; ring

/-- Under $z \mapsto z + 1$, `qHalf` negates: `qHalf (z + 1) = -qHalf z`. -/
lemma qHalf_add_one (z : ℂ) : qHalf (z + 1) = -qHalf z := by
  rw [qHalf_def, qHalf_def, show (Real.pi : ℂ) * Complex.I * (z + 1) =
      (Real.pi : ℂ) * Complex.I * z + (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- Under $z \mapsto z + 1$, `qParam` is invariant: `qParam (z + 1) = qParam z`. -/
lemma qParam_add_one (z : ℂ) : qParam (z + 1) = qParam z := by
  rw [← qHalf_sq, ← qHalf_sq, qHalf_add_one, neg_sq]

/-- On the imaginary axis $z = i t$, `qHalf (I * t) = Real.exp (-Real.pi * t)`. -/
lemma qHalf_I_mul (t : ℝ) : qHalf (Complex.I * t) = (Real.exp (-Real.pi * t) : ℂ) := by
  have hexp : (Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ)) =
      ((-Real.pi * t : ℝ) : ℂ) := by
    push_cast; linear_combination (Real.pi : ℂ) * (t : ℂ) * Complex.I_sq
  rw [qHalf_def, hexp, ← Complex.ofReal_exp]

/-- On the imaginary axis $z = i t$, `qParam (I * t) = Real.exp (-2 * Real.pi * t)`. -/
lemma qParam_I_mul (t : ℝ) : qParam (Complex.I * t) = (Real.exp (-2 * Real.pi * t) : ℂ) := by
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (Complex.I * (t : ℂ)) =
      ((-2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; linear_combination 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I_sq
  rw [qParam_def, hexp, ← Complex.ofReal_exp]

private lemma norm_qHalf_lt_one {z : ℂ} (hz : 0 < z.im) : ‖qHalf z‖ < 1 := by
  rw [norm_qHalf, Real.exp_lt_one_iff]; nlinarith [Real.pi_pos]

private lemma norm_qHalf_le_quarter {z : ℂ} (hz : 1 ≤ z.im) : ‖qHalf z‖ ≤ 1 / 4 := by
  rw [norm_qHalf]
  have hexp3 : (4 : ℝ) < Real.exp 3 := by
    linarith [Real.add_one_lt_exp (by norm_num : (3 : ℝ) ≠ 0)]
  have hpi : 3 ≤ Real.pi * z.im := by nlinarith [Real.pi_gt_three]
  rw [show -Real.pi * z.im = -(Real.pi * z.im) by ring, Real.exp_neg]
  exact (inv_anti₀ (Real.exp_pos 3) (Real.exp_le_exp.mpr hpi)).trans
    (by rw [one_div]; exact inv_anti₀ (by norm_num) hexp3.le)

private lemma norm_tsum_pow_le_geom {w : ℂ} (hw : ‖w‖ < 1) {f : ℕ → ℕ} {m : ℕ}
    (hf : ∀ k : ℕ, m + k ≤ f k) :
    Summable (fun k : ℕ ↦ w ^ f k) ∧ ‖∑' k : ℕ, w ^ f k‖ ≤ ‖w‖ ^ m / (1 - ‖w‖) := by
  have hgeom : Summable (fun k : ℕ ↦ ‖w‖ ^ m * ‖w‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left (‖w‖ ^ m)
  have hbd (k : ℕ) : ‖w ^ f k‖ ≤ ‖w‖ ^ m * ‖w‖ ^ k := by
    rw [norm_pow, ← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg w) hw.le (hf k)
  have hsum : Summable (fun k : ℕ ↦ w ^ f k) := hgeom.of_norm_bounded hbd
  refine ⟨hsum, (norm_tsum_le_tsum_norm hsum.norm).trans ?_⟩
  refine (hsum.norm.tsum_le_tsum hbd hgeom).trans_eq ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw, div_eq_mul_inv]

private lemma norm_pow_four_sub_le {a b : ℂ} {M δ : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hdiff : ‖a - b‖ ≤ δ) (hM : 0 ≤ M) : ‖a ^ 4 - b ^ 4‖ ≤ 4 * M ^ 3 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdiff
  rw [show a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) by ring, norm_mul]
  have hfac : ‖a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3‖ ≤ 4 * M ^ 3 := by
    grw [norm_add_le, norm_add_le, norm_add_le]; simp only [norm_mul, norm_pow]
    calc ‖a‖ ^ 3 + ‖a‖ ^ 2 * ‖b‖ + ‖a‖ * ‖b‖ ^ 2 + ‖b‖ ^ 3
        ≤ M ^ 3 + M ^ 2 * M + M * M ^ 2 + M ^ 3 := by gcongr
      _ = 4 * M ^ 3 := by ring
  exact (mul_le_mul hdiff hfac (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma norm_pow_three_sub_le {a b : ℂ} {M δ : ℝ} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M)
    (hdiff : ‖a - b‖ ≤ δ) (hM : 0 ≤ M) : ‖a ^ 3 - b ^ 3‖ ≤ 3 * M ^ 2 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdiff
  rw [show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, norm_mul]
  have hfac : ‖a ^ 2 + a * b + b ^ 2‖ ≤ 3 * M ^ 2 := by
    grw [norm_add_le, norm_add_le]; simp only [norm_mul, norm_pow]
    nlinarith [norm_nonneg a, norm_nonneg b]
  exact (mul_le_mul hdiff hfac (norm_nonneg _) (by positivity)).trans_eq (by ring)

private lemma theta2_series_split {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℕ ↦ 2 * Complex.exp (Real.pi * Complex.I * z / 4) *
      qHalf z ^ (n * (n + 1))) (theta2 z) := by
  refine (theta2_hasSum hz).nat_add_neg_add_one.congr_fun fun n ↦ ?_
  push_cast
  rw [show (-((n : ℂ) + 1) + 1 / 2) ^ 2 = ((n : ℂ) + 1 / 2) ^ 2 by ring, ← two_mul,
    show (Real.pi : ℂ) * Complex.I * ((n : ℂ) + 1 / 2) ^ 2 * z =
      (Real.pi : ℂ) * Complex.I * z / 4 + ((n * (n + 1) : ℕ) : ℂ) *
        ((Real.pi : ℂ) * Complex.I * z) by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul, ← qHalf_def]
  ring

/-- Quantitative $q$-expansion bound for $\Theta_2(z)^4$ when $\mathrm{Im}(z) \ge 1$:
$\|\Theta_2(z)^4 - (16 q^{1/2} + 64 q^{3/2})\| \le 688 \|q^{1/2}\|^5$. -/
theorem norm_theta2_pow_four_sub_le {z : ℂ} (hz : 1 ≤ z.im) :
    ‖theta2 z ^ 4 - (16 * qHalf z + 64 * qHalf z ^ 3)‖ ≤ 688 * ‖qHalf z‖ ^ 5 := by
  have hpos : 0 < z.im := by linarith
  have hwlt : ‖qHalf z‖ < 1 := norm_qHalf_lt_one hpos
  have hw4 : ‖qHalf z‖ ≤ 1 / 4 := norm_qHalf_le_quarter hz
  have hwnn : 0 ≤ ‖qHalf z‖ := norm_nonneg _
  have hshift := (hasSum_nat_add_iff' 2).mpr (theta2_series_split hpos)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, mul_one, Nat.reduceAdd, Nat.one_mul] at hshift
  have htsum := norm_tsum_pow_le_geom hwlt (f := fun k ↦ (k + 2) * (k + 3)) (m := 6)
    fun k ↦ by nlinarith
  set R : ℂ := ∑' k : ℕ, qHalf z ^ ((k + 2) * (k + 3))
  have htheta2 : theta2 z =
      2 * Complex.exp (Real.pi * Complex.I * z / 4) * (1 + qHalf z ^ 2 + R) := by
    have heq := hshift.unique (htsum.1.hasSum.mul_left _)
    rw [← sub_add_cancel (theta2 z) (2 * Complex.exp (Real.pi * Complex.I * z / 4) +
      2 * Complex.exp (Real.pi * Complex.I * z / 4) * qHalf z ^ 2), heq]; ring
  have h4e : (2 * Complex.exp (Real.pi * Complex.I * z / 4)) ^ 4 = 16 * qHalf z := by
    rw [mul_pow, ← Complex.exp_nat_mul,
      show ((4 : ℕ) : ℂ) * ((Real.pi : ℂ) * Complex.I * z / 4) =
        (Real.pi : ℂ) * Complex.I * z by push_cast; ring, ← qHalf_def]
    norm_num
  have hRle : ‖R‖ ≤ 2 * ‖qHalf z‖ ^ 6 := by
    have h1 := htsum.2.trans
      (div_le_div_of_nonneg_left (pow_nonneg hwnn 6) (by norm_num) (by linarith : (3 : ℝ) / 4 ≤ _))
    linarith [pow_nonneg hwnn 6]
  have hR1 : ‖R‖ ≤ 1 := by nlinarith [pow_le_pow_left₀ hwnn hw4 6]
  have h1w : ‖1 + qHalf z ^ 2‖ ≤ 2 := by
    grw [norm_add_le]; simp only [norm_one, norm_pow]; nlinarith
  have h1wR : ‖1 + qHalf z ^ 2 + R‖ ≤ 3 := (norm_add_le _ _).trans (by linarith)
  have hpow4 : ‖(1 + qHalf z ^ 2 + R) ^ 4 - (1 + qHalf z ^ 2) ^ 4‖ ≤
      4 * (3 : ℝ) ^ 3 * (2 * ‖qHalf z‖ ^ 6) :=
    norm_pow_four_sub_le h1wR (h1w.trans (by norm_num))
      (by simpa [add_sub_cancel_left] using hRle) (by norm_num)
  have hpoly_bd : ‖qHalf z ^ 5 * (96 + 64 * qHalf z ^ 2 + 16 * qHalf z ^ 4)‖ ≤
      176 * ‖qHalf z‖ ^ 5 := by
    have hw1 : ‖qHalf z‖ ≤ 1 := by linarith
    rw [norm_mul, norm_pow]
    have hfac : ‖96 + 64 * qHalf z ^ 2 + 16 * qHalf z ^ 4‖ ≤ 176 := by
      grw [norm_add_le, norm_add_le]; simp only [norm_ofNat, norm_mul, norm_pow]
      calc 96 + 64 * ‖qHalf z‖ ^ 2 + 16 * ‖qHalf z‖ ^ 4
          ≤ 96 + 64 * 1 ^ 2 + 16 * 1 ^ 4 := by gcongr
        _ = 176 := by norm_num
    linarith [mul_le_mul_of_nonneg_left hfac (pow_nonneg hwnn 5)]
  rw [show theta2 z ^ 4 - (16 * qHalf z + 64 * qHalf z ^ 3) =
      16 * qHalf z * ((1 + qHalf z ^ 2 + R) ^ 4 - (1 + qHalf z ^ 2) ^ 4) +
        (16 * qHalf z * (1 + qHalf z ^ 2) ^ 4 - (16 * qHalf z + 64 * qHalf z ^ 3)) by
      rw [htheta2, mul_pow, h4e]; ring]
  grw [norm_add_le]
  have ht1 : ‖16 * qHalf z * ((1 + qHalf z ^ 2 + R) ^ 4 - (1 + qHalf z ^ 2) ^ 4)‖ ≤
      3456 * (‖qHalf z‖ ^ 2 * ‖qHalf z‖ ^ 5) := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    exact (mul_le_mul_of_nonneg_left hpow4 (by positivity)).trans_eq (by ring)
  have ht2 : ‖16 * qHalf z * (1 + qHalf z ^ 2) ^ 4 - (16 * qHalf z + 64 * qHalf z ^ 3)‖ ≤
      176 * ‖qHalf z‖ ^ 5 := by
    rw [show 16 * qHalf z * (1 + qHalf z ^ 2) ^ 4 - (16 * qHalf z + 64 * qHalf z ^ 3) =
        qHalf z ^ 5 * (96 + 64 * qHalf z ^ 2 + 16 * qHalf z ^ 4) by ring]
    exact hpoly_bd
  have hpow7 : ‖qHalf z‖ ^ 2 * ‖qHalf z‖ ^ 5 ≤ (1 / 4) ^ 2 * ‖qHalf z‖ ^ 5 := by gcongr
  linarith [pow_nonneg hwnn 5]

/-- Quantitative $q$-expansion bound for $\Theta_3(z)^4$ when $\mathrm{Im}(z) \ge 1$:
$\|\Theta_3(z)^4 - (1 + 8 q^{1/2} + 24 q + 32 q^{3/2} + 24 q^2)\| \le 540 \|q^{1/2}\|^5$. -/
theorem norm_theta3_pow_four_sub_le {z : ℂ} (hz : 1 ≤ z.im) :
    ‖theta3 z ^ 4 -
        (1 + 8 * qHalf z + 24 * qParam z + 32 * qHalf z ^ 3 + 24 * qParam z ^ 2)‖ ≤
      540 * ‖qHalf z‖ ^ 5 := by
  have hpos : 0 < z.im := by linarith
  have hwlt : ‖qHalf z‖ < 1 := norm_qHalf_lt_one hpos
  have hw4 : ‖qHalf z‖ ≤ 1 / 4 := norm_qHalf_le_quarter hz
  have hw1 : ‖qHalf z‖ ≤ 1 := by linarith
  have hwnn : 0 ≤ ‖qHalf z‖ := norm_nonneg _
  have hshift := (hasSum_nat_add_iff' 2).mpr (hasSum_nat_jacobiTheta hpos)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.cast_zero, one_pow, mul_one, Nat.cast_one, one_add_one_eq_two] at hshift
  have hpow_eq (m : ℕ) :
      Complex.exp (Real.pi * Complex.I * (m : ℂ) ^ 2 * z) = qHalf z ^ (m ^ 2) := by
    rw [qHalf_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have htsum := norm_tsum_pow_le_geom hwlt (f := fun k ↦ (k + 3) ^ 2) (m := 9)
    fun k ↦ by nlinarith
  set R : ℂ := ∑' k : ℕ, qHalf z ^ ((k + 3) ^ 2)
  have hRsum :
      HasSum (fun k : ℕ ↦ Complex.exp (Real.pi * Complex.I * ((k + 2 : ℕ) + 1 : ℂ) ^ 2 * z))
        R := by
    refine htsum.1.hasSum.congr_fun fun k ↦ ?_
    rw [show ((k + 2 : ℕ) + 1 : ℂ) = ((k + 3 : ℕ) : ℂ) by push_cast; ring, hpow_eq (k + 3)]
  have htheta3 : theta3 z = 1 + 2 * qHalf z + 2 * qHalf z ^ 4 + 2 * R := by
    have heq := hshift.unique hRsum
    rw [show Complex.exp ((Real.pi : ℂ) * Complex.I * z) = qHalf z by rw [qHalf_def],
      show Complex.exp ((Real.pi : ℂ) * Complex.I * 2 ^ 2 * z) = qHalf z ^ 4 by
        simpa using hpow_eq 2] at heq
    rw [theta3_eq_jacobiTheta,
      show jacobiTheta z = 1 + 2 * ((jacobiTheta z - 1) / 2) by ring,
      ← sub_add_cancel ((jacobiTheta z - 1) / 2) (qHalf z + qHalf z ^ 4), heq]
    ring
  have hRle : ‖R‖ ≤ 2 * ‖qHalf z‖ ^ 9 := by
    have h1 := htsum.2.trans
      (div_le_div_of_nonneg_left (pow_nonneg hwnn 9) (by norm_num) (by linarith : (3 : ℝ) / 4 ≤ _))
    linarith [pow_nonneg hwnn 9]
  have h2Rle : ‖2 * R‖ ≤ 4 * ‖qHalf z‖ ^ 9 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  have h2R1 : ‖2 * R‖ ≤ 1 := by nlinarith [pow_le_pow_left₀ hwnn hw4 9]
  set B : ℂ := 1 + 2 * qHalf z + 2 * qHalf z ^ 4
  have hB : ‖B‖ ≤ 2 := by
    grw [norm_add_le, norm_add_le]; simp only [norm_one, norm_mul, Complex.norm_ofNat, norm_pow]
    calc 1 + 2 * ‖qHalf z‖ + 2 * ‖qHalf z‖ ^ 4 ≤ 1 + 2 * (1 / 4) + 2 * (1 / 4) ^ 4 := by gcongr
      _ ≤ 2 := by norm_num
  have hBR : ‖B + 2 * R‖ ≤ 3 := (norm_add_le _ _).trans (by linarith)
  have hpow4 : ‖(B + 2 * R) ^ 4 - B ^ 4‖ ≤ 4 * (3 : ℝ) ^ 3 * (4 * ‖qHalf z‖ ^ 9) :=
    norm_pow_four_sub_le hBR (hB.trans (by norm_num))
      (by simpa [add_sub_cancel_left] using h2Rle) (by norm_num)
  set Q : ℂ :=
    48 + 96 * qHalf z + 64 * qHalf z ^ 2 + 24 * qHalf z ^ 3 + 96 * qHalf z ^ 4 +
      96 * qHalf z ^ 5 + 32 * qHalf z ^ 7 + 64 * qHalf z ^ 8 + 16 * qHalf z ^ 11
  have hpoly : B ^ 4 - (1 + 8 * qHalf z + 24 * qParam z + 32 * qHalf z ^ 3 + 24 * qParam z ^ 2) =
      qHalf z ^ 5 * Q := by rw [← qHalf_sq]; simp only [B, Q]; ring
  have hQ : ‖Q‖ ≤ 536 := by
    simp only [Q]
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le,
      norm_add_le, norm_add_le]
    simp only [norm_ofNat, norm_mul, norm_pow]
    calc 48 + 96 * ‖qHalf z‖ + 64 * ‖qHalf z‖ ^ 2 + 24 * ‖qHalf z‖ ^ 3 +
          96 * ‖qHalf z‖ ^ 4 + 96 * ‖qHalf z‖ ^ 5 + 32 * ‖qHalf z‖ ^ 7 +
          64 * ‖qHalf z‖ ^ 8 + 16 * ‖qHalf z‖ ^ 11
        ≤ 48 + 96 * 1 + 64 * 1 ^ 2 + 24 * 1 ^ 3 + 96 * 1 ^ 4 + 96 * 1 ^ 5 +
          32 * 1 ^ 7 + 64 * 1 ^ 8 + 16 * 1 ^ 11 := by gcongr
      _ = 536 := by norm_num
  rw [show theta3 z ^ 4 - (1 + 8 * qHalf z + 24 * qParam z + 32 * qHalf z ^ 3 + 24 * qParam z ^ 2) =
      ((B + 2 * R) ^ 4 - B ^ 4) +
        (B ^ 4 - (1 + 8 * qHalf z + 24 * qParam z + 32 * qHalf z ^ 3 + 24 * qParam z ^ 2)) by
      rw [htheta3]; simp only [B]; ring]
  grw [norm_add_le]
  have ht2 : ‖B ^ 4 - (1 + 8 * qHalf z + 24 * qParam z + 32 * qHalf z ^ 3 + 24 * qParam z ^ 2)‖ ≤
      ‖qHalf z‖ ^ 5 * 536 := by
    rw [hpoly, norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_left hQ (pow_nonneg hwnn 5)
  have hpow9 : ‖qHalf z‖ ^ 9 ≤ (1 / 4) ^ 4 * ‖qHalf z‖ ^ 5 := by
    rw [show ‖qHalf z‖ ^ 9 = ‖qHalf z‖ ^ 4 * ‖qHalf z‖ ^ 5 by ring]; gcongr
  linarith [pow_nonneg hwnn 5]

/-- Quantitative $q$-expansion bound for $\Theta_4(z)^4$ when $\mathrm{Im}(z) \ge 1$:
$\|\Theta_4(z)^4 - (1 - 8 q^{1/2} + 24 q - 32 q^{3/2} + 24 q^2)\| \le 540 \|q^{1/2}\|^5$. -/
theorem norm_theta4_pow_four_sub_le {z : ℂ} (hz : 1 ≤ z.im) :
    ‖theta4 z ^ 4 -
        (1 - 8 * qHalf z + 24 * qParam z - 32 * qHalf z ^ 3 + 24 * qParam z ^ 2)‖ ≤
      540 * ‖qHalf z‖ ^ 5 := by
  have h3 := norm_theta3_pow_four_sub_le (by simpa using hz : 1 ≤ (z + 1).im)
  rw [theta3_add_one, qHalf_add_one, qParam_add_one, norm_neg] at h3
  convert h3 using 2; ring

/-- Quantitative $q$-expansion bound for $\Theta_2(z)^{12}$ when $\mathrm{Im}(z) \ge 1$:
$\|\Theta_2(z)^{12} - 4096 q^{3/2}\| \le 582208 \|q^{1/2}\|^5$. -/
theorem norm_theta2_pow_twelve_sub_le {z : ℂ} (hz : 1 ≤ z.im) :
    ‖theta2 z ^ 12 - 4096 * qHalf z ^ 3‖ ≤ 582208 * ‖qHalf z‖ ^ 5 := by
  have hw4 : ‖qHalf z‖ ≤ 1 / 4 := norm_qHalf_le_quarter hz
  have hw1 : ‖qHalf z‖ ≤ 1 := by linarith
  have hwnn : 0 ≤ ‖qHalf z‖ := norm_nonneg _
  have hsub := norm_theta2_pow_four_sub_le hz
  set P : ℂ := 16 * qHalf z + 64 * qHalf z ^ 3
  have hP : ‖P‖ ≤ 5 := by
    dsimp only [P]; grw [norm_add_le]; simp only [norm_mul, norm_ofNat, norm_pow]
    calc 16 * ‖qHalf z‖ + 64 * ‖qHalf z‖ ^ 3 ≤ 16 * (1 / 4) + 64 * (1 / 4) ^ 3 := by gcongr
      _ = 5 := by norm_num
  have ht2 : ‖theta2 z ^ 4‖ ≤ 6 := by
    have herr : ‖theta2 z ^ 4 - P‖ ≤ 1 :=
      hsub.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hwnn hw4 5) (by norm_num)).trans
        (by norm_num))
    have h1 := norm_add_le (theta2 z ^ 4 - P) P; rw [sub_add_cancel] at h1; linarith
  have hpow3 : ‖(theta2 z ^ 4) ^ 3 - P ^ 3‖ ≤ 3 * (6 : ℝ) ^ 2 * (688 * ‖qHalf z‖ ^ 5) :=
    norm_pow_three_sub_le ht2 (hP.trans (by norm_num)) hsub (by norm_num)
  have hQ : ‖49152 + 196608 * qHalf z ^ 2 + 262144 * qHalf z ^ 4‖ ≤ 507904 := by
    grw [norm_add_le, norm_add_le]; simp only [norm_ofNat, norm_mul, norm_pow]
    calc 49152 + 196608 * ‖qHalf z‖ ^ 2 + 262144 * ‖qHalf z‖ ^ 4
        ≤ 49152 + 196608 * 1 ^ 2 + 262144 * 1 ^ 4 := by gcongr
      _ = 507904 := by norm_num
  rw [show theta2 z ^ 12 - 4096 * qHalf z ^ 3 =
      ((theta2 z ^ 4) ^ 3 - P ^ 3) + (P ^ 3 - 4096 * qHalf z ^ 3) by ring]
  grw [norm_add_le]
  have h2 : ‖P ^ 3 - 4096 * qHalf z ^ 3‖ ≤ ‖qHalf z‖ ^ 5 * 507904 := by
    rw [show P ^ 3 - 4096 * qHalf z ^ 3 =
        qHalf z ^ 5 * (49152 + 196608 * qHalf z ^ 2 + 262144 * qHalf z ^ 4) by dsimp [P]; ring,
      norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left hQ (pow_nonneg hwnn 5)
  linarith

/-- Quantitative $q$-expansion bound for $\Theta_3(z)^{12}$ when $\mathrm{Im}(z) \ge 1$:
$\|\Theta_3(z)^{12} - (1 + 24 q^{1/2} + 264 q + 1760 q^{3/2} + 7944 q^2)\| \le
774356 \|q^{1/2}\|^5$. -/
theorem norm_theta3_pow_twelve_sub_le {z : ℂ} (hz : 1 ≤ z.im) :
    ‖theta3 z ^ 12 -
        (1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2)‖ ≤
      774356 * ‖qHalf z‖ ^ 5 := by
  have hw4 : ‖qHalf z‖ ≤ 1 / 4 := norm_qHalf_le_quarter hz
  have hw1 : ‖qHalf z‖ ≤ 1 := by linarith
  have hwnn : 0 ≤ ‖qHalf z‖ := norm_nonneg _
  have hsub := norm_theta3_pow_four_sub_le hz
  set P : ℂ := 1 + 8 * qHalf z + 24 * qParam z + 32 * qHalf z ^ 3 + 24 * qParam z ^ 2
  have hP : ‖P‖ ≤ 6 := by
    dsimp only [P]; rw [← qHalf_sq]
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le]
    simp only [norm_one, norm_mul, norm_ofNat, norm_pow]
    calc 1 + 8 * ‖qHalf z‖ + 24 * ‖qHalf z‖ ^ 2 + 32 * ‖qHalf z‖ ^ 3 +
          24 * (‖qHalf z‖ ^ 2) ^ 2
        ≤ 1 + 8 * (1 / 4) + 24 * (1 / 4) ^ 2 + 32 * (1 / 4) ^ 3 + 24 * ((1 / 4) ^ 2) ^ 2 := by
          gcongr
      _ ≤ 6 := by norm_num
  have ht3 : ‖theta3 z ^ 4‖ ≤ 7 := by
    have herr : ‖theta3 z ^ 4 - P‖ ≤ 1 :=
      hsub.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hwnn hw4 5) (by norm_num)).trans
        (by norm_num))
    have h1 := norm_add_le (theta3 z ^ 4 - P) P; rw [sub_add_cancel] at h1; linarith
  have hpow3 : ‖(theta3 z ^ 4) ^ 3 - P ^ 3‖ ≤ 3 * (7 : ℝ) ^ 2 * (540 * ‖qHalf z‖ ^ 5) :=
    norm_pow_three_sub_le ht3 (hP.trans (by norm_num)) hsub (by norm_num)
  set Q : ℂ :=
    25728 + 61824 * qHalf z + 112128 * qHalf z ^ 2 + 153792 * qHalf z ^ 3 +
      157184 * qHalf z ^ 4 + 115200 * qHalf z ^ 5 + 55296 * qHalf z ^ 6 + 13824 * qHalf z ^ 7
  have hQ : ‖Q‖ ≤ 694976 := by
    simp only [Q]
    grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le,
      norm_add_le]
    simp only [norm_ofNat, norm_mul, norm_pow]
    calc 25728 + 61824 * ‖qHalf z‖ + 112128 * ‖qHalf z‖ ^ 2 + 153792 * ‖qHalf z‖ ^ 3 +
          157184 * ‖qHalf z‖ ^ 4 + 115200 * ‖qHalf z‖ ^ 5 + 55296 * ‖qHalf z‖ ^ 6 +
          13824 * ‖qHalf z‖ ^ 7
        ≤ 25728 + 61824 * 1 + 112128 * 1 ^ 2 + 153792 * 1 ^ 3 + 157184 * 1 ^ 4 +
          115200 * 1 ^ 5 + 55296 * 1 ^ 6 + 13824 * 1 ^ 7 := by gcongr
      _ = 694976 := by norm_num
  rw [show theta3 z ^ 12 -
      (1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2) =
      ((theta3 z ^ 4) ^ 3 - P ^ 3) + (P ^ 3 -
        (1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2)) by ring]
  grw [norm_add_le]
  have h2 : ‖P ^ 3 -
      (1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2)‖ ≤
      ‖qHalf z‖ ^ 5 * 694976 := by
    rw [show P ^ 3 - (1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 +
        7944 * qParam z ^ 2) = qHalf z ^ 5 * Q by dsimp [P, Q]; rw [← qHalf_sq]; ring,
      norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left hQ (pow_nonneg hwnn 5)
  linarith

/-- Quantitative $q$-expansion bound for $\Theta_4(z)^{12}$ when $\mathrm{Im}(z) \ge 1$:
$\|\Theta_4(z)^{12} - (1 - 24 q^{1/2} + 264 q - 1760 q^{3/2} + 7944 q^2)\| \le
774356 \|q^{1/2}\|^5$. -/
theorem norm_theta4_pow_twelve_sub_le {z : ℂ} (hz : 1 ≤ z.im) :
    ‖theta4 z ^ 12 -
        (1 - 24 * qHalf z + 264 * qParam z - 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2)‖ ≤
      774356 * ‖qHalf z‖ ^ 5 := by
  have h3 := norm_theta3_pow_twelve_sub_le (by simpa using hz : 1 ≤ (z + 1).im)
  rw [theta3_add_one, qHalf_add_one, qParam_add_one, norm_neg] at h3
  convert h3 using 2; ring

private lemma eventually_one_le_im_atImInfty :
    ∀ᶠ z : ℍ in UpperHalfPlane.atImInfty, 1 ≤ z.im :=
  (Filter.eventually_ge_atTop (1 : ℝ)).comap UpperHalfPlane.im

/-- Asymptotic $q$-expansion of $\Theta_2(z)^4$ at $i\infty$:
$\Theta_2(z)^4 = 16 q^{1/2} + 64 q^{3/2} + O(q^{5/2})$. -/
theorem theta2_pow_four_qExpansion_isBigO :
    (fun z : ℍ ↦ theta2 z ^ 4 - (16 * qHalf z + 64 * qHalf z ^ 3))
      =O[UpperHalfPlane.atImInfty] (fun z : ℍ ↦ qHalf z ^ 5) :=
  Asymptotics.IsBigO.of_bound 688 <| eventually_one_le_im_atImInfty.mono fun _ hz ↦ by
    simpa only [norm_pow] using norm_theta2_pow_four_sub_le hz

/-- Asymptotic $q$-expansion of $\Theta_3(z)^4$ at $i\infty$:
$\Theta_3(z)^4 = 1 + 8 q^{1/2} + 24 q + 32 q^{3/2} + 24 q^2 + O(q^{5/2})$. -/
theorem theta3_pow_four_qExpansion_isBigO :
    (fun z : ℍ ↦
        theta3 z ^ 4 - (1 + 8 * qHalf z + 24 * qParam z + 32 * qHalf z ^ 3 + 24 * qParam z ^ 2))
      =O[UpperHalfPlane.atImInfty] (fun z : ℍ ↦ qHalf z ^ 5) :=
  Asymptotics.IsBigO.of_bound 540 <| eventually_one_le_im_atImInfty.mono fun _ hz ↦ by
    simpa only [norm_pow] using norm_theta3_pow_four_sub_le hz

/-- Asymptotic $q$-expansion of $\Theta_4(z)^4$ at $i\infty$:
$\Theta_4(z)^4 = 1 - 8 q^{1/2} + 24 q - 32 q^{3/2} + 24 q^2 + O(q^{5/2})$. -/
theorem theta4_pow_four_qExpansion_isBigO :
    (fun z : ℍ ↦
        theta4 z ^ 4 - (1 - 8 * qHalf z + 24 * qParam z - 32 * qHalf z ^ 3 + 24 * qParam z ^ 2))
      =O[UpperHalfPlane.atImInfty] (fun z : ℍ ↦ qHalf z ^ 5) :=
  Asymptotics.IsBigO.of_bound 540 <| eventually_one_le_im_atImInfty.mono fun _ hz ↦ by
    simpa only [norm_pow] using norm_theta4_pow_four_sub_le hz

/-- Asymptotic $q$-expansion of $\Theta_2(z)^{12}$ at $i\infty$:
$\Theta_2(z)^{12} = 4096 q^{3/2} + O(q^{5/2})$. -/
theorem theta2_pow_twelve_qExpansion_isBigO :
    (fun z : ℍ ↦ theta2 z ^ 12 - 4096 * qHalf z ^ 3)
      =O[UpperHalfPlane.atImInfty] (fun z : ℍ ↦ qHalf z ^ 5) :=
  Asymptotics.IsBigO.of_bound 582208 <| eventually_one_le_im_atImInfty.mono fun _ hz ↦ by
    simpa only [norm_pow] using norm_theta2_pow_twelve_sub_le hz

/-- Asymptotic $q$-expansion of $\Theta_3(z)^{12}$ at $i\infty$:
$\Theta_3(z)^{12} = 1 + 24 q^{1/2} + 264 q + 1760 q^{3/2} + 7944 q^2 + O(q^{5/2})$. -/
theorem theta3_pow_twelve_qExpansion_isBigO :
    (fun z : ℍ ↦
        theta3 z ^ 12 -
          (1 + 24 * qHalf z + 264 * qParam z + 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2))
      =O[UpperHalfPlane.atImInfty] (fun z : ℍ ↦ qHalf z ^ 5) :=
  Asymptotics.IsBigO.of_bound 774356 <| eventually_one_le_im_atImInfty.mono fun _ hz ↦ by
    simpa only [norm_pow] using norm_theta3_pow_twelve_sub_le hz

/-- Asymptotic $q$-expansion of $\Theta_4(z)^{12}$ at $i\infty$:
$\Theta_4(z)^{12} = 1 - 24 q^{1/2} + 264 q - 1760 q^{3/2} + 7944 q^2 + O(q^{5/2})$. -/
theorem theta4_pow_twelve_qExpansion_isBigO :
    (fun z : ℍ ↦
        theta4 z ^ 12 -
          (1 - 24 * qHalf z + 264 * qParam z - 1760 * qHalf z ^ 3 + 7944 * qParam z ^ 2))
      =O[UpperHalfPlane.atImInfty] (fun z : ℍ ↦ qHalf z ^ 5) :=
  Asymptotics.IsBigO.of_bound 774356 <| eventually_one_le_im_atImInfty.mono fun _ hz ↦ by
    simpa only [norm_pow] using norm_theta4_pow_twelve_sub_le hz

/-! ### 7. Modular Discriminant $\Delta$ Representations & Positivity -/

/-- Extension of `ModularForm.discriminant` to $\mathbb{C}$ (vanishing outside the upper
half-plane). -/
noncomputable def discriminantC (z : ℂ) : ℂ :=
  if hz : 0 < z.im then ModularForm.discriminant ⟨z, hz⟩ else 0

/-- Definitional unfolding of `discriminantC`. -/
lemma discriminantC_def (z : ℂ) :
    discriminantC z = if hz : 0 < z.im then ModularForm.discriminant ⟨z, hz⟩ else 0 := rfl

/-- On the upper half-plane, `discriminantC z` agrees with `ModularForm.discriminant ⟨z, hz⟩`. -/
@[simp]
lemma discriminantC_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    discriminantC z = ModularForm.discriminant ⟨z, hz⟩ := by rw [discriminantC_def]; split_ifs; rfl

/-- `discriminantC` is nonvanishing on the upper half-plane. -/
theorem discriminantC_ne_zero {z : ℂ} (hz : 0 < z.im) : discriminantC z ≠ 0 := by
  rw [discriminantC_of_im_pos hz]; exact ModularForm.discriminant_ne_zero ⟨z, hz⟩

/-- Complex differentiability of `discriminantC` at any point in the upper half-plane. -/
theorem differentiableAt_discriminantC {z : ℂ} (hz : 0 < z.im) :
    DifferentiableAt ℂ discriminantC z := by
  have heta : DifferentiableAt ℂ (fun w : ℂ ↦ ModularForm.eta w ^ 24) z :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz).pow 24
  have hev : (fun w : ℂ ↦ ModularForm.eta w ^ 24) =ᶠ[𝓝 z] discriminantC := by
    filter_upwards [(continuous_im.isOpen_preimage _ isOpen_Ioi).mem_nhds hz] with w hw
    rw [discriminantC_of_im_pos hw]; rfl
  exact heta.congr_of_eventuallyEq hev.symm

/-- `discriminantC` is holomorphic on the upper half-plane
$\{z \in \mathbb{C} \mid \mathrm{Im}(z) > 0\}$. -/
theorem differentiableOn_discriminantC : DifferentiableOn ℂ discriminantC {z : ℂ | 0 < z.im} :=
  fun _ hz ↦ (differentiableAt_discriminantC hz).differentiableWithinAt

/-- Translation invariance $\Delta(z + 1) = \Delta(z)$ for $\mathrm{Im}(z) > 0$. -/
theorem discriminantC_add_one {z : ℂ} (hz : 0 < z.im) :
    discriminantC (z + 1) = discriminantC z := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  rw [discriminantC_of_im_pos hz1, discriminantC_of_im_pos hz,
    ModularForm.discriminant_eq_q_prod, ModularForm.discriminant_eq_q_prod]
  have hq : Function.Periodic.qParam 1 (z + 1) = Function.Periodic.qParam 1 z := by
    rw [← qParam_eq_periodic_qParam, ← qParam_eq_periodic_qParam, qParam_add_one]
  simp [ModularForm.eta_q, hq]

/-- Modular $S$-transformation $\Delta(-1/z) = z^{12} \Delta(z)$ for $\mathrm{Im}(z) > 0$. -/
theorem discriminantC_neg_one_div {z : ℂ} (hz : 0 < z.im) :
    discriminantC (-1 / z) = z ^ 12 * discriminantC z := by
  let w : ℍ := ⟨z, hz⟩
  have hz' : 0 < (-1 / z).im := by
    rw [show (-1 / z : ℂ) = (-(w : ℂ))⁻¹ by ring]; exact w.im_inv_neg_coe_pos
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hz; exact lt_irrefl 0 hz
  rw [discriminantC_of_im_pos hz', discriminantC_of_im_pos hz]
  have hS := congrArg (fun f : ℍ → ℂ ↦ f w) ModularForm.discriminant_S_invariant
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_S_smul, ModularGroup.denom_S] at hS
  have harg : ({ coe := (-(w : ℂ))⁻¹, coe_im_pos := w.im_inv_neg_coe_pos } : ℍ) =
      ⟨-1 / z, hz'⟩ := by ext; simp [w, neg_div, one_div]
  rw [harg] at hS
  have hS' : ModularForm.discriminant ⟨-1 / z, hz'⟩ * (z ^ 12)⁻¹ =
      ModularForm.discriminant ⟨z, hz⟩ := by simpa [w] using hS
  calc ModularForm.discriminant ⟨-1 / z, hz'⟩
      = (ModularForm.discriminant ⟨-1 / z, hz'⟩ * (z ^ 12)⁻¹) * z ^ 12 := by field_simp
    _ = z ^ 12 * ModularForm.discriminant ⟨z, hz⟩ := by rw [hS']; ring

/-- Infinite product formula $\Delta(z) = q \prod_{n=0}^{\infty} (1 - q^{n+1})^{24}$. -/
theorem discriminant_eq_q_prod (z : ℍ) :
    ModularForm.discriminant z =
      Function.Periodic.qParam 1 z * ∏' n, (1 - ModularForm.eta_q n z) ^ 24 :=
  ModularForm.discriminant_eq_q_prod z

/-- Dedekind eta power formula $\Delta(z) = \eta(z)^{24}$. -/
theorem discriminant_eq_eta_pow (z : ℍ) : ModularForm.discriminant z = ModularForm.eta z ^ 24 := rfl

/-- Ramanujan $\tau$-series expansion $\Delta(z) = \sum_{n=0}^{\infty} \tau(n) q^n$. -/
theorem discriminant_hasSum_ramanujanTau (z : ℍ) :
    HasSum (fun n ↦ (ModularForm.ramanujanTau n : ℂ) * Function.Periodic.qParam 1 z ^ n)
      (ModularForm.discriminant z) := by
  simpa only [smul_eq_mul] using ModularForm.hasSum_ramanujanTau_qParam z

/-- Eisenstein series representation $\Delta(z) = (E_4(z)^3 - E_6(z)^2) / 1728$. -/
theorem discriminant_eq_E₄_cube_sub_E₆_sq (z : ℍ) :
    ModularForm.discriminant z = (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) / 1728 :=
  ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq z

private lemma real_one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (m : ℕ) :
    1 - (1 - x) ^ m ≤ m * x := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hk0 : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
    have hk1 : (1 - x) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    push_cast; rw [pow_succ]; nlinarith

/-- Strict positivity $\Delta(i t) > 0$ on the positive imaginary axis $t > 0$. -/
theorem discriminant_I_mul_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ ModularForm.discriminant ⟨Complex.I * t, by simpa using ht⟩ = r := by
  let z : ℍ := ⟨Complex.I * t, by simpa using ht⟩
  let qR : ℝ := Real.exp (-2 * Real.pi * t)
  have hqR_pos : 0 < qR := Real.exp_pos _
  have hqR_lt : qR < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hq_eq : Function.Periodic.qParam 1 (z : ℂ) = (qR : ℂ) := by
    rw [← qParam_eq_periodic_qParam, qParam_I_mul t]
  let fR : ℕ → ℝ := fun n ↦ (1 - qR ^ (n + 1)) ^ 24
  have hmultR : Multipliable fR := by
    have h1add : Multipliable fun n : ℕ ↦ 1 + (fR n - 1) := by
      refine multipliable_one_add_of_summable (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (((summable_geometric_of_lt_one hqR_pos.le hqR_lt).mul_right qR).mul_left 24))
      have hqn : 0 ≤ qR ^ (n + 1) ∧ qR ^ (n + 1) ≤ 1 :=
        ⟨pow_nonneg hqR_pos.le _, pow_le_one₀ hqR_pos.le hqR_lt.le⟩
      have h1 : (1 - qR ^ (n + 1)) ^ 24 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have h2 := real_one_sub_pow_le_mul hqn.1 hqn.2 24
      dsimp only [fR]; rw [Real.norm_eq_abs, abs_of_nonpos (by linarith), pow_succ (qR : ℝ) n]
      rw [pow_succ (qR : ℝ) n] at h2; norm_num at h2; linarith
    simpa [add_sub_cancel] using h1add
  have htprod : ∏' n : ℕ, (1 - ModularForm.eta_q n z) ^ 24 = ((∏' n : ℕ, fR n : ℝ) : ℂ) := by
    refine HasProd.tprod_eq (by
      convert hmultR.hasProd.map Complex.ofRealHom Complex.continuous_ofReal using 1
      ext n; simp only [ModularForm.eta_q, hq_eq, fR, Function.comp_apply,
        Complex.ofRealHom_eq_coe, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one])
  let r : ℝ := qR * ∏' n : ℕ, fR n
  have hΔ : ModularForm.discriminant z = (r : ℂ) := by
    rw [discriminant_eq_q_prod z, hq_eq, htprod, Complex.ofReal_mul]
  exact ⟨r, lt_of_le_of_ne (mul_nonneg hqR_pos.le (tprod_nonneg fun _ ↦ by positivity))
    (fun h0 ↦ ModularForm.discriminant_ne_zero z (by rw [hΔ, ← h0, Complex.ofReal_zero])), hΔ⟩

/-- Strict positivity of `discriminantC (I * t)` for $t > 0$. -/
theorem discriminantC_I_mul_pos {t : ℝ} (ht : 0 < t) :
    ∃ r : ℝ, 0 < r ∧ discriminantC (Complex.I * t) = r := by
  obtain ⟨r, hr, hΔ⟩ := discriminant_I_mul_pos ht
  exact ⟨r, hr, (discriminantC_of_im_pos (by simpa using ht)).trans hΔ⟩

private lemma norm_one_sub_pow_24_tail_le {x : ℂ} (hx : 24 * ‖x‖ ≤ 1 / 2) (m : ℕ) (hm : m ≤ 25) :
    ‖(1 - x) ^ 24 - ∑ k ∈ Finset.range m, (Nat.choose 24 k : ℂ) * (-x) ^ k‖ ≤
      2 * (24 * ‖x‖) ^ m := by
  have hwnn : 0 ≤ ‖x‖ := norm_nonneg x
  have hpow : (1 - x) ^ 24 = ∑ k ∈ Finset.range 25, (Nat.choose 24 k : ℂ) * (-x) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    simp only [one_pow, mul_one, mul_comm _ (Nat.choose 24 _ : ℂ)]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  rw [hpow, hd, Finset.sum_range_add, add_sub_cancel_left]
  calc ‖∑ k ∈ Finset.range d, (Nat.choose 24 (m + k) : ℂ) * (-x) ^ (m + k)‖
      ≤ ∑ k ∈ Finset.range d, ‖(Nat.choose 24 (m + k) : ℂ) * (-x) ^ (m + k)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range d, (24 : ℝ) ^ (m + k) * ‖x‖ ^ (m + k) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [norm_mul, Complex.norm_natCast, norm_pow, norm_neg]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow 24 (m + k))
          (pow_nonneg hwnn _)
    _ = (24 * ‖x‖) ^ m * ∑ k ∈ Finset.range d, (24 * ‖x‖) ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ (24 * ‖x‖) ^ m * ∑ k ∈ Finset.range d, (1 / 2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by positivity) hx k)
          (pow_nonneg (by positivity) m)
    _ ≤ (24 * ‖x‖) ^ m * 2 :=
        mul_le_mul_of_nonneg_left (by simpa [one_div] using sum_geometric_two_le d)
          (pow_nonneg (by positivity) m)
    _ = 2 * (24 * ‖x‖) ^ m := by ring

private lemma norm_tprod_one_add_sub_one_le {a : ℕ → ℂ} (hm : Multipliable fun n ↦ 1 + a n)
    (hs : Summable fun n ↦ ‖a n‖) (hsum : ∑' n, ‖a n‖ ≤ 1 / 2) :
    ‖(∏' n, (1 + a n)) - 1‖ ≤ 2 * ∑' n, ‖a n‖ := by
  have hfin : ∀ s : Finset ℕ, ‖(∏ n ∈ s, (1 + a n)) - 1‖ ≤ (∏ n ∈ s, (1 + ‖a n‖)) - 1 := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert n s hn ih =>
      rw [Finset.prod_insert hn, Finset.prod_insert hn,
        show (1 + a n) * (∏ k ∈ s, (1 + a k)) - 1 =
          a n * ((∏ k ∈ s, (1 + a k)) - 1) + a n + ((∏ k ∈ s, (1 + a k)) - 1) by ring]
      grw [norm_add_le, norm_add_le, norm_mul, ih]; exact le_of_eq (by ring)
  have hrange (N : ℕ) : ‖(∏ n ∈ Finset.range N, (1 + a n)) - 1‖ ≤ 2 * ∑' n, ‖a n‖ := by
    have hprod : ∏ n ∈ Finset.range N, (1 + ‖a n‖) ≤ Real.exp (∑' n, ‖a n‖) := by
      calc ∏ n ∈ Finset.range N, (1 + ‖a n‖)
          ≤ ∏ n ∈ Finset.range N, Real.exp ‖a n‖ :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun n _ ↦
              (add_comm 1 ‖a n‖).symm ▸ Real.add_one_le_exp ‖a n‖
        _ = Real.exp (∑ n ∈ Finset.range N, ‖a n‖) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (∑' n, ‖a n‖) :=
            Real.exp_le_exp.mpr (hs.sum_le_tsum (Finset.range N) fun _ _ ↦ norm_nonneg _)
    have hexp : Real.exp (∑' n, ‖a n‖) - 1 ≤ 2 * ∑' n, ‖a n‖ := by
      have hts_nn : 0 ≤ ∑' n, ‖a n‖ := tsum_nonneg fun _ ↦ norm_nonneg _
      have hbd := Real.abs_exp_sub_one_le (by rw [abs_of_nonneg hts_nn]; linarith)
      rw [abs_of_nonneg hts_nn] at hbd; exact (le_abs_self _).trans hbd
    linarith [hfin (Finset.range N)]
  exact le_of_tendsto (hm.tendsto_prod_tprod_nat.sub tendsto_const_nhds).norm
    (Eventually.of_forall hrange)

private lemma norm_periodic_qParam_le_of_one_le_im {z : ℍ} (hz : 1 ≤ z.im) :
    ‖Function.Periodic.qParam 1 (z : ℂ)‖ ≤ 1 / 400 := by
  rw [← qParam_eq_periodic_qParam, norm_qParam]
  change Real.exp (-2 * Real.pi * z.im) ≤ 1 / 400
  have hexp2 : (155 / 21 : ℝ) ≤ Real.exp 2 :=
    (by norm_num [Finset.sum_range_succ, Nat.factorial] :
      (155 / 21 : ℝ) ≤ ∑ i ∈ Finset.range 8, (2 : ℝ) ^ i / (i.factorial : ℝ)).trans
      (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 8)
  have hexp6 : (400 : ℝ) ≤ Real.exp 6 := by
    calc (400 : ℝ) ≤ (155 / 21 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 2) ^ 3 := by gcongr
      _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
  have hpi : 6 ≤ 2 * Real.pi * z.im := by nlinarith [Real.pi_gt_three]
  rw [show -2 * Real.pi * z.im = -(2 * Real.pi * z.im) by ring, Real.exp_neg, one_div]
  exact (inv_anti₀ (Real.exp_pos 6) (Real.exp_le_exp.mpr hpi)).trans
    (inv_anti₀ (by norm_num) hexp6)

private lemma discriminant_factor_bound (q F₁ F₂ F₃ T : ℂ) (hq : ‖q‖ ≤ 1 / 400)
    (hE1 : ‖F₁ - (1 - 24 * q + 276 * q ^ 2)‖ ≤ 27648 * ‖q‖ ^ 3)
    (hE2 : ‖F₂ - (1 - 24 * q ^ 2)‖ ≤ 1152 * ‖q‖ ^ 4)
    (hE3 : ‖F₃ - 1‖ ≤ 48 * ‖q‖ ^ 3) (hT1 : ‖T - 1‖ ≤ 192 * ‖q‖ ^ 4) :
    ‖F₁ * F₂ * F₃ * T - (1 - 24 * q + 252 * q ^ 2)‖ ≤ 132864 * ‖q‖ ^ 3 := by
  have hqnn : 0 ≤ ‖q‖ := norm_nonneg q
  have hq3 : ‖q‖ ^ 3 ≤ (1 / 400) ^ 3 := pow_le_pow_left₀ hqnn hq 3
  have hq4 : ‖q‖ ^ 4 ≤ (1 / 400) ^ 4 := pow_le_pow_left₀ hqnn hq 4
  have hq4_le_q3 : ‖q‖ ^ 4 ≤ ‖q‖ ^ 3 := by
    rw [show ‖q‖ ^ 4 = ‖q‖ ^ 3 * ‖q‖ by ring]
    exact mul_le_of_le_one_right (pow_nonneg hqnn 3) (by linarith)
  set P₁ : ℂ := 1 - 24 * q + 276 * q ^ 2
  set P₂ : ℂ := 1 - 24 * q ^ 2
  set E₁ : ℂ := F₁ - P₁
  set E₂ : ℂ := F₂ - P₂
  set E₃ : ℂ := F₃ - 1
  have hP1 : ‖P₁‖ ≤ 2 := by
    dsimp only [P₁]; grw [norm_add_le, norm_sub_le]
    simp only [norm_one, norm_mul, norm_ofNat, norm_pow]
    calc 1 + 24 * ‖q‖ + 276 * ‖q‖ ^ 2 ≤ 1 + 24 * (1 / 400) + 276 * (1 / 400) ^ 2 := by gcongr
      _ ≤ 2 := by norm_num
  have hF1 : ‖F₁‖ ≤ 3 := by
    have h1 := norm_add_le P₁ E₁
    rw [show P₁ + E₁ = F₁ by simp only [P₁, E₁]; ring] at h1; linarith
  have hP2 : ‖P₂‖ ≤ 3 / 2 := by
    dsimp only [P₂]; grw [norm_sub_le]; simp only [norm_one, norm_mul, norm_ofNat, norm_pow]
    calc 1 + 24 * ‖q‖ ^ 2 ≤ 1 + 24 * (1 / 400) ^ 2 := by gcongr
      _ ≤ 3 / 2 := by norm_num
  have hF2 : ‖F₂‖ ≤ 2 := by
    have h1 := norm_add_le P₂ E₂
    rw [show P₂ + E₂ = F₂ by simp only [P₂, E₂]; ring] at h1; linarith
  have hP0 : ‖1 - 24 * q + 252 * q ^ 2‖ ≤ 2 := by
    grw [norm_add_le, norm_sub_le]; simp only [norm_one, norm_mul, norm_ofNat, norm_pow]
    calc 1 + 24 * ‖q‖ + 252 * ‖q‖ ^ 2 ≤ 1 + 24 * (1 / 400) + 252 * (1 / 400) ^ 2 := by gcongr
      _ ≤ 2 := by norm_num
  have hT2 : ‖T‖ ≤ 2 := by
    have h1 := norm_add_le (T - 1) 1; rw [sub_add_cancel, norm_one] at h1; linarith
  have hprod_bd : ‖F₁ * F₂ * F₃ - (1 - 24 * q + 252 * q ^ 2)‖ ≤ 66240 * ‖q‖ ^ 3 := by
    rw [show F₁ * F₂ * F₃ - (1 - 24 * q + 252 * q ^ 2) =
        q ^ 3 * (576 - 6624 * q) + E₁ * P₂ + F₁ * E₂ + F₁ * F₂ * E₃ by
      dsimp only [P₁, P₂, E₁, E₂, E₃]; ring]
    have ht1 : ‖q ^ 3 * (576 - 6624 * q)‖ ≤ 7200 * ‖q‖ ^ 3 := by
      have h576 : ‖576 - 6624 * q‖ ≤ 7200 := by
        grw [norm_sub_le]; simp only [norm_ofNat, norm_mul]; linarith
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_left h576 (pow_nonneg hqnn 3)).trans_eq (by ring)
    have ht2 : ‖E₁ * P₂‖ ≤ 55296 * ‖q‖ ^ 3 := by
      rw [norm_mul]; exact (mul_le_mul hE1 hP2 (norm_nonneg _) (by positivity)).trans
        (by linarith [pow_nonneg hqnn 3])
    have ht3 : ‖F₁ * E₂‖ ≤ 3456 * ‖q‖ ^ 3 := by
      rw [norm_mul]; have h1 := mul_le_mul hF1 hE2 (norm_nonneg _) (by positivity)
      nlinarith [pow_nonneg hqnn 3]
    have ht4 : ‖F₁ * F₂ * E₃‖ ≤ 288 * ‖q‖ ^ 3 := by
      rw [norm_mul, norm_mul]
      exact (by gcongr : ‖F₁‖ * ‖F₂‖ * ‖E₃‖ ≤ 3 * 2 * (48 * ‖q‖ ^ 3)).trans_eq (by ring)
    grw [norm_add_le, norm_add_le, norm_add_le]; linarith
  rw [show F₁ * F₂ * F₃ * T - (1 - 24 * q + 252 * q ^ 2) =
      (F₁ * F₂ * F₃ - (1 - 24 * q + 252 * q ^ 2)) * T +
        (1 - 24 * q + 252 * q ^ 2) * (T - 1) by ring]
  grw [norm_add_le, norm_mul, norm_mul]
  linarith [pow_nonneg hqnn 3,
    (by gcongr : ‖F₁ * F₂ * F₃ - (1 - 24 * q + 252 * q ^ 2)‖ * ‖T‖ ≤ 66240 * ‖q‖ ^ 3 * 2),
    (by gcongr : ‖1 - 24 * q + 252 * q ^ 2‖ * ‖T - 1‖ ≤ 2 * (192 * ‖q‖ ^ 4))]

private lemma discriminant_tail_bound_aux (q : ℂ) (hq400 : ‖q‖ ≤ 1 / 400)
    (b : ℕ → ℂ) (hb : ∀ n : ℕ, b n = (1 - q ^ (n + 3 + 1)) ^ 24) :
    ∃ T : ℂ, HasProd b T ∧ ‖T - 1‖ ≤ 192 * ‖q‖ ^ 4 := by
  have hq1 : ‖q‖ ≤ 1 := by linarith
  have hqnn : 0 ≤ ‖q‖ := norm_nonneg q
  let a : ℕ → ℂ := fun n ↦ b n - 1
  have ha_bd (n : ℕ) : ‖a n‖ ≤ (48 * ‖q‖ ^ 4) * ‖q‖ ^ n := by
    have hqn1 : ‖q‖ ^ (n + 3 + 1) ≤ 1 / 400 :=
      (pow_le_pow_of_le_one hqnn hq1 (by omega : 1 ≤ n + 3 + 1)).trans (by simpa using hq400)
    have h := norm_one_sub_pow_24_tail_le (x := q ^ (n + 3 + 1))
      (by rw [norm_pow]; linarith) 1 (by decide)
    simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      pow_one, norm_pow] at h
    dsimp only [a]; rw [hb n]; exact h.trans_eq (by ring)
  have hgeom : Summable fun n : ℕ ↦ (48 * ‖q‖ ^ 4) * ‖q‖ ^ n :=
    (summable_geometric_of_lt_one hqnn (by linarith)).mul_left _
  have hsa : Summable fun n : ℕ ↦ ‖a n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_bd hgeom
  have htsum_a : ∑' n : ℕ, ‖a n‖ ≤ 96 * ‖q‖ ^ 4 := by
    have hinv : (1 - ‖q‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h1 := hsa.tsum_le_tsum ha_bd hgeom
    rw [tsum_mul_left, tsum_geometric_of_lt_one hqnn (by linarith)] at h1
    nlinarith [pow_nonneg hqnn 4]
  have hq4 : ‖q‖ ^ 4 ≤ (1 / 400) ^ 4 := pow_le_pow_left₀ hqnn hq400 4
  have hmult_a : Multipliable fun n : ℕ ↦ 1 + a n := multipliable_one_add_of_summable hsa
  exact ⟨∏' n : ℕ, (1 + a n), hmult_a.hasProd.congr_fun fun n ↦ (add_sub_cancel 1 (b n)).symm,
    (norm_tprod_one_add_sub_one_le hmult_a hsa (by linarith)).trans (by linarith)⟩

private lemma discriminant_head_bound (q T : ℂ) (hq400 : ‖q‖ ≤ 1 / 400)
    (hT1 : ‖T - 1‖ ≤ 192 * ‖q‖ ^ 4) :
    ‖(1 - q) ^ 24 * (1 - q ^ 2) ^ 24 * (1 - q ^ 3) ^ 24 * T - (1 - 24 * q + 252 * q ^ 2)‖ ≤
      132864 * ‖q‖ ^ 3 := by
  have hqnn : 0 ≤ ‖q‖ := norm_nonneg q
  have hE1 : ‖(1 - q) ^ 24 - (1 - 24 * q + 276 * q ^ 2)‖ ≤ 27648 * ‖q‖ ^ 3 := by
    have h := norm_one_sub_pow_24_tail_le (x := q) (by linarith) 3 (by decide)
    rw [show ∑ k ∈ Finset.range 3, (Nat.choose 24 k : ℂ) * (-q) ^ k =
        1 - 24 * q + 276 * q ^ 2 by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show Nat.choose 24 0 = 1 by decide, show Nat.choose 24 1 = 24 by decide,
        show Nat.choose 24 2 = 276 by decide]
      push_cast; ring] at h
    exact h.trans_eq (by ring)
  have hE2 : ‖(1 - q ^ 2) ^ 24 - (1 - 24 * q ^ 2)‖ ≤ 1152 * ‖q‖ ^ 4 := by
    have h := norm_one_sub_pow_24_tail_le (x := q ^ 2) (by rw [norm_pow]; nlinarith) 2 (by decide)
    rw [show ∑ k ∈ Finset.range 2, (Nat.choose 24 k : ℂ) * (-(q ^ 2)) ^ k = 1 - 24 * q ^ 2 by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      rw [show Nat.choose 24 0 = 1 by decide, show Nat.choose 24 1 = 24 by decide]
      push_cast; ring, norm_pow] at h
    exact h.trans_eq (by ring)
  have hE3 : ‖(1 - q ^ 3) ^ 24 - 1‖ ≤ 48 * ‖q‖ ^ 3 := by
    have hq3 : ‖q‖ ^ 3 ≤ (1 / 400) ^ 3 := pow_le_pow_left₀ hqnn hq400 3
    have h := norm_one_sub_pow_24_tail_le (x := q ^ 3) (by rw [norm_pow]; linarith) 1 (by decide)
    rw [show ∑ k ∈ Finset.range 1, (Nat.choose 24 k : ℂ) * (-(q ^ 3)) ^ k = 1 by
        simp only [Finset.sum_range_one, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one],
      norm_pow, pow_one] at h
    exact h.trans_eq (by ring)
  exact discriminant_factor_bound q ((1 - q) ^ 24) ((1 - q ^ 2) ^ 24) ((1 - q ^ 3) ^ 24)
    T hq400 hE1 hE2 hE3 hT1

private lemma discriminant_tprod_div_sub_le (q : ℂ) (hq400 : ‖q‖ ≤ 1 / 400) :
    ‖(∏' n : ℕ, (1 - q ^ (n + 1)) ^ 24) - (1 - 24 * q + 252 * q ^ 2)‖ ≤
      132864 * ‖q‖ ^ 3 := by
  obtain ⟨T, hT_prod, hT1⟩ :=
    discriminant_tail_bound_aux q hq400 (fun n ↦ (1 - q ^ (n + 3 + 1)) ^ 24) (fun _ ↦ rfl)
  have hfin : ∏ i ∈ Finset.range 3, (1 - q ^ (i + 1)) ^ 24 =
      (1 - q) ^ 24 * (1 - q ^ 2) ^ 24 * (1 - q ^ 3) ^ 24 := by
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, pow_one, Nat.reduceAdd]
  rw [hT_prod.prod_range_mul.tprod_eq, hfin]
  exact discriminant_head_bound q T hq400 hT1

/-- Explicit quantitative $q$-expansion bound for $\Delta(z) / q$ when $\mathrm{Im}(z) \ge 1$:
$\|\Delta(z) / q - (1 - 24 q + 252 q^2)\| \le 132864 \|q\|^3$. -/
theorem norm_discriminant_div_qParam_sub_le {z : ℍ} (hz : 1 ≤ z.im) :
    ‖ModularForm.discriminant z / Function.Periodic.qParam 1 z -
        (1 - 24 * Function.Periodic.qParam 1 z + 252 * Function.Periodic.qParam 1 z ^ 2)‖ ≤
      132864 * ‖Function.Periodic.qParam 1 z‖ ^ 3 := by
  have hq0 : Function.Periodic.qParam 1 (z : ℂ) ≠ 0 :=
    Function.Periodic.qParam_ne_zero (z : ℂ)
  rw [show ModularForm.discriminant z / Function.Periodic.qParam 1 z =
      ∏' n : ℕ, (1 - Function.Periodic.qParam 1 (z : ℂ) ^ (n + 1)) ^ 24 by
    rw [discriminant_eq_q_prod z, mul_div_cancel_left₀ _ hq0]]
  exact discriminant_tprod_div_sub_le _ (norm_periodic_qParam_le_of_one_le_im hz)

/-- Explicit lower bound $\|\Delta(z)\| \ge \frac{1}{2} e^{-2\pi \mathrm{Im}(z)}$ for all
$z \in \mathbb{H}$ with $\mathrm{Im}(z) \ge 1$. -/
theorem norm_discriminant_ge_of_one_le_im {z : ℍ} (hz : 1 ≤ z.im) :
    1 / 2 * Real.exp (-2 * Real.pi * z.im) ≤ ‖ModularForm.discriminant z‖ := by
  set q : ℂ := Function.Periodic.qParam 1 (z : ℂ)
  have hq0 : q ≠ 0 := Function.Periodic.qParam_ne_zero (z : ℂ)
  have hq400 : ‖q‖ ≤ 1 / 400 := norm_periodic_qParam_le_of_one_le_im hz
  have hqnn : 0 ≤ ‖q‖ := norm_nonneg q
  have herr : ‖ModularForm.discriminant z / q - (1 - 24 * q + 252 * q ^ 2)‖ ≤ 1 / 4 := by
    have hq3 : ‖q‖ ^ 3 ≤ (1 / 400) ^ 3 := pow_le_pow_left₀ hqnn hq400 3
    linarith [norm_discriminant_div_qParam_sub_le hz]
  have hP0_ge : 3 / 4 ≤ ‖1 - 24 * q + 252 * q ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (24 * q - 252 * q ^ 2)
    rw [show (1 : ℂ) - (24 * q - 252 * q ^ 2) = 1 - 24 * q + 252 * q ^ 2 by ring, norm_one] at htri
    have htail : ‖24 * q - 252 * q ^ 2‖ ≤ 1 / 4 := by
      grw [norm_sub_le]; simp only [norm_mul, norm_ofNat, norm_pow]; nlinarith
    linarith
  have hdiv_ge : 1 / 2 ≤ ‖ModularForm.discriminant z / q‖ :=
    by linarith [norm_sub_norm_le (1 - 24 * q + 252 * q ^ 2) (ModularForm.discriminant z / q),
      norm_sub_rev (1 - 24 * q + 252 * q ^ 2) (ModularForm.discriminant z / q)]
  rw [show Real.exp (-2 * Real.pi * z.im) = ‖q‖ by
      dsimp only [q]; rw [← qParam_eq_periodic_qParam, norm_qParam]; rfl,
    ← div_mul_cancel₀ (ModularForm.discriminant z) hq0, norm_mul]
  exact mul_le_mul_of_nonneg_right hdiv_ge hqnn

/-- Asymptotic $q$-expansion of $\Delta(z)$ at $i\infty$:
$\Delta(z) = q - 24 q^2 + 252 q^3 + O(q^4)$. -/
theorem discriminant_qExpansion_asymptotic :
    (fun z : ℍ ↦ ModularForm.discriminant z - (Function.Periodic.qParam 1 z -
        24 * Function.Periodic.qParam 1 z ^ 2 + 252 * Function.Periodic.qParam 1 z ^ 3))
      =O[UpperHalfPlane.atImInfty] (fun z : ℍ ↦ Function.Periodic.qParam 1 z ^ 4) :=
  Asymptotics.IsBigO.of_bound 132864 <| eventually_one_le_im_atImInfty.mono fun z hz ↦ by
    set q : ℂ := Function.Periodic.qParam 1 (z : ℂ)
    have hq0 : q ≠ 0 := Function.Periodic.qParam_ne_zero (z : ℂ)
    rw [show ModularForm.discriminant z - (q - 24 * q ^ 2 + 252 * q ^ 3) =
        (ModularForm.discriminant z / q - (1 - 24 * q + 252 * q ^ 2)) * q by field_simp,
      norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_right (norm_discriminant_div_qParam_sub_le hz)
      (norm_nonneg q)).trans_eq (by ring)

end Papers.arxiv_2208_14534
