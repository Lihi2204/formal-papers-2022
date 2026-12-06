module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basem Aref Frasin, "Partial sums of
   generalized Rabotnov function", arXiv:2210.14294, https://arxiv.org/abs/2210.14294. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14294.PartialSumBounds

/-!
# Special Cases of the Partial-Sum Inequalities (Corollaries 3.1–3.4)

Formalizes Section 3 (`\section{Special cases}`, Corollaries 3.1–3.4) of Frasin
(`arXiv:2210.14294`), specializing Theorems 2.1 and 2.2 at $m = 0$, $\gamma = 1$ to four of the
elementary functions in Remark 1.1:

1. **Corollary 3.1** ($\alpha = 0, \beta = -1/3$, $\mathbb{R}_{0, -1/3, 1}(z) = z e^{-z/3}$):
   lower bounds $3/5$, $5/7$, $0$, and $1/2$ on $\mathfrak{U} = B(0, 1)$.
2. **Corollary 3.2** ($\alpha = 1, \beta = 1/2$,
   $\mathbb{R}_{1, 1/2, 1}(z) = \sqrt{2z}\sinh\sqrt{z/2}$): lower bounds $5/7$, $7/9$, $1/3$, and
   $3/5$ on $\mathfrak{U} \setminus \{0\}$.
3. **Corollary 3.3** ($\alpha = 1, \beta = -1/4$,
   $\mathbb{R}_{1, -1/4, 1}(z) = 2\sqrt{z}\sin(\sqrt{z}/2)$): lower bounds $13/15$, $15/17$, $5/7$,
   and $7/9$ on $\mathfrak{U} \setminus \{0\}$.
4. **Corollary 3.4** ($\alpha = 1, \beta = 1$,
   $\mathbb{R}_{1, 1, 1}(z) = \sqrt{z}\sinh\sqrt{z}$): lower bound $1/3$ for
   $\mathrm{Re}(\sinh\sqrt{z}/\sqrt{z})$, together with a disproof of the paper's second display
   inequality $\mathrm{Re}(\sqrt{z}\mathrm{sech}\sqrt{z}) \ge 3/5$ (falsified at $z = 1/16
   \in \mathfrak{U} \setminus \{0\}$) and the sharp repaired inequality
   $\mathrm{Re}(\sqrt{z}\mathrm{csch}\sqrt{z}) \ge 3/5$.

## Main declarations

- `Papers.arxiv_2210_14294.re_exp_neg_div_three_ge`,
  `Papers.arxiv_2210_14294.re_exp_div_three_ge`,
  `Papers.arxiv_2210_14294.re_deriv_normGenRabotnov_zero_neg_one_third_one_ge`,
  `Papers.arxiv_2210_14294.re_inv_deriv_normGenRabotnov_zero_neg_one_third_one_ge`:
  Corollary 3.1.
- `Papers.arxiv_2210_14294.re_sinh_div_ge_five_sevenths`,
  `Papers.arxiv_2210_14294.re_div_sinh_ge_seven_ninths`,
  `Papers.arxiv_2210_14294.re_half_cosh_add_sinh_div_ge_one_third`,
  `Papers.arxiv_2210_14294.re_half_cosh_add_sinh_div_cpow_ge_one_third`,
  `Papers.arxiv_2210_14294.re_inv_half_cosh_add_sinh_div_ge_three_fifths`,
  `Papers.arxiv_2210_14294.re_inv_half_cosh_add_sinh_div_cpow_ge_three_fifths`: Corollary 3.2.
- `Papers.arxiv_2210_14294.re_sin_div_ge_thirteen_fifteenths`,
  `Papers.arxiv_2210_14294.re_div_sin_ge_fifteen_seventeenths`,
  `Papers.arxiv_2210_14294.re_half_cos_add_sin_div_ge_five_sevenths`,
  `Papers.arxiv_2210_14294.re_half_cos_add_sin_div_cpow_ge_five_sevenths`,
  `Papers.arxiv_2210_14294.re_inv_half_cos_add_sin_div_ge_seven_ninths`,
  `Papers.arxiv_2210_14294.re_inv_half_cos_add_sin_div_cpow_ge_seven_ninths`: Corollary 3.3.
- `Papers.arxiv_2210_14294.re_sinh_cpow_div_cpow_ge_one_third`,
  `Papers.arxiv_2210_14294.not_forall_re_cpow_mul_sech_cpow_ge_three_fifths`,
  `Papers.arxiv_2210_14294.re_cpow_mul_csch_cpow_ge_three_fifths`: Corollary 3.4 and erratum
  repair.

## Source correspondence

In `main.tex` (`arXiv:2210.14294`, Section 3):

- Corollary 3.1 (lines 685–716): `re_exp_neg_div_three_ge`, `re_exp_div_three_ge`,
  `re_deriv_normGenRabotnov_zero_neg_one_third_one_ge`,
  `re_inv_deriv_normGenRabotnov_zero_neg_one_third_one_ge`.
- Corollary 3.2 (lines 717–749): `re_sinh_div_ge_five_sevenths`,
  `re_sinh_cpow_ge_five_sevenths`, `re_div_sinh_ge_seven_ninths`,
  `re_cpow_mul_csch_ge_seven_ninths`, `re_half_cosh_add_sinh_div_ge_one_third`,
  `re_half_cosh_add_sinh_div_cpow_ge_one_third`,
  `re_inv_half_cosh_add_sinh_div_ge_three_fifths`,
  `re_inv_half_cosh_add_sinh_div_cpow_ge_three_fifths`.
- Corollary 3.3 (lines 750–784): `re_sin_div_ge_thirteen_fifteenths`,
  `re_sin_cpow_ge_thirteen_fifteenths`, `re_div_sin_ge_fifteen_seventeenths`,
  `re_cpow_mul_csc_ge_fifteen_seventeenths`, `re_half_cos_add_sin_div_ge_five_sevenths`,
  `re_half_cos_add_sin_div_cpow_ge_five_sevenths`,
  `re_inv_half_cos_add_sin_div_ge_seven_ninths`,
  `re_inv_half_cos_add_sin_div_cpow_ge_seven_ninths`.
- Corollary 3.4 (lines 785–802): `re_sinh_div_ge_one_third`,
  `re_sinh_cpow_div_cpow_ge_one_third`, `not_forall_re_cpow_mul_sech_cpow_ge_three_fifths`,
  `re_div_sinh_ge_three_fifths`, `re_cpow_mul_csch_cpow_ge_three_fifths`.

## Formalization Notes

In `main.tex`, Section 3, Corollary 3.4 (line 800), the second
displayed inequality states $\mathrm{Re}\{\sqrt{z}\mathrm{sech}\sqrt{z}\} \ge \frac{3}{5}$ for
$z \in \mathfrak{U}$ instead of $\mathrm{Re}\{\sqrt{z}\mathrm{csch}\sqrt{z}\} \ge \frac{3}{5}$
(a typographical substitution of $\mathrm{sech} = 1/\cosh$ for
$\mathrm{csch} = 1/\sinh$).
Formalized counterexample in `not_forall_re_cpow_mul_sech_cpow_ge_three_fifths`
($z = 1/16 \in \mathfrak{U} \setminus \{0\}$) and sharp repaired inequality in
`re_cpow_mul_csch_cpow_ge_three_fifths`.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Nat Real

namespace Papers.arxiv_2210_14294

/-! ### Private Helpers -/

private lemma cpow_half_sq' (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (by norm_num), sq, mul_zero]
  · rw [Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add]
    have hexp : Complex.log z * ((1 : ℂ) / 2) + Complex.log z * ((1 : ℂ) / 2) = Complex.log z := by
      ring
    rw [hexp, Complex.exp_log hz]

private lemma cpow_half_ne_zero {z : ℂ} (hz : z ≠ 0) : z ^ ((1 : ℂ) / 2) ≠ 0 := by
  intro h0
  have hsq := cpow_half_sq' z
  rw [h0, sq, mul_zero] at hsq
  exact hz hsq.symm

private lemma two_mul_cpow_half {z : ℂ} (hz : z ≠ 0) :
    (2 * z) ^ ((1 : ℂ) / 2) = 2 * (z / 2) ^ ((1 : ℂ) / 2) := by
  have h4 : (2 : ℂ) * z = ((4 : ℝ) : ℂ) * (z / 2) := by push_cast; ring
  have hz2 : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  have h4z2 : ((4 : ℝ) : ℂ) * (z / 2) ≠ 0 := mul_ne_zero (by norm_num) hz2
  rw [h4, Complex.cpow_def_of_ne_zero h4z2,
    Complex.log_ofReal_mul (by norm_num : (0 : ℝ) < 4) hz2, add_mul, Complex.exp_add]
  have h4_eq : Complex.exp (((Real.log 4 : ℝ) : ℂ) * ((1 : ℂ) / 2)) = 2 := by
    calc Complex.exp (((Real.log 4 : ℝ) : ℂ) * ((1 : ℂ) / 2))
        = ((4 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) := by
          rw [Complex.cpow_def_of_ne_zero (by norm_num),
            Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)]
      _ = (((4 : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4)]; push_cast; rfl
      _ = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
  rw [h4_eq, ← Complex.cpow_def_of_ne_zero hz2]

private lemma hasDerivAt_sinh' (w : ℂ) : HasDerivAt Complex.sinh (Complex.cosh w) w := by
  have hfun : Complex.sinh = fun u : ℂ ↦ (Complex.exp u - Complex.exp (-u)) / 2 := rfl
  rw [hfun]
  have hd1 : HasDerivAt Complex.exp (Complex.exp w) w := Complex.hasDerivAt_exp w
  have hd2 : HasDerivAt (fun u : ℂ ↦ Complex.exp (-u)) (Complex.exp (-w) * (-1)) w :=
    (Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)
  convert (hd1.sub hd2).div_const (2 : ℂ) using 1
  change (Complex.exp w + Complex.exp (-w)) / 2 = (Complex.exp w - Complex.exp (-w) * -1) / 2
  ring

private lemma deriv_normGenRabotnov_zero_neg_one_third_one (z : ℂ) :
    deriv (normGenRabotnov 0 (-1 / 3) 1) z = -1 / 3 * Complex.exp (-z / 3) * (z - 3) := by
  have heq : normGenRabotnov 0 (-1 / 3) 1 = fun w ↦ w * Complex.exp (-w / 3) :=
    funext normGenRabotnov_zero_neg_one_third_one
  rw [heq]
  have hd_inner : HasDerivAt (fun w : ℂ ↦ -w / 3) (-1 / 3) z := by
    have h1 : (fun w : ℂ ↦ -w / 3) = fun w : ℂ ↦ (-1 / 3 : ℂ) * w := by ext w; ring
    rw [h1]
    simpa using (hasDerivAt_id z).const_mul (-1 / 3 : ℂ)
  have hd : HasDerivAt (fun w : ℂ ↦ w * Complex.exp (-w / 3))
      (1 * Complex.exp (-z / 3) + z * (Complex.exp (-z / 3) * (-1 / 3))) z :=
    (hasDerivAt_id z).mul (Complex.hasDerivAt_exp _ |>.comp z hd_inner)
  rw [hd.deriv]; ring

private lemma deriv_normGenRabotnov_one_half_one_sq {w : ℂ} (hw : w ≠ 0) :
    deriv (normGenRabotnov 1 (1 / 2) 1) (2 * w ^ 2) =
      (1 / 2 : ℂ) * Complex.cosh w + Complex.sinh w / (2 * w) := by
  have hdiff : Differentiable ℂ (normGenRabotnov 1 (1 / 2) 1) :=
    differentiable_normGenRabotnov (by norm_num)
  have hcomp : HasDerivAt (fun u : ℂ ↦ normGenRabotnov 1 (1 / 2) 1 (2 * u ^ 2))
      (deriv (normGenRabotnov 1 (1 / 2) 1) (2 * w ^ 2) * (2 * (2 * w ^ 1))) w := by
    have h_in : HasDerivAt (fun u : ℂ ↦ 2 * u ^ 2) (2 * (2 * w ^ 1)) w := by
      simpa using ((hasDerivAt_pow 2 w).const_mul (2 : ℂ))
    exact (hdiff (2 * w ^ 2)).hasDerivAt.comp w h_in
  have hfun : (fun u : ℂ ↦ normGenRabotnov 1 (1 / 2) 1 (2 * u ^ 2)) =
      fun u : ℂ ↦ 2 * u * Complex.sinh u := funext normGenRabotnov_one_half_one_sq
  have hrhs : HasDerivAt (fun u : ℂ ↦ 2 * u * Complex.sinh u)
      ((2 * 1) * Complex.sinh w + (2 * w) * Complex.cosh w) w :=
    ((hasDerivAt_id w).const_mul (2 : ℂ)).mul (hasDerivAt_sinh' w)
  rw [hfun] at hcomp
  have heq := hcomp.unique hrhs
  have h4w : (4 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw
  apply mul_right_cancel₀ h4w
  calc deriv (normGenRabotnov 1 (1 / 2) 1) (2 * w ^ 2) * (4 * w)
      = deriv (normGenRabotnov 1 (1 / 2) 1) (2 * w ^ 2) * (2 * (2 * w ^ 1)) := by ring
    _ = (2 * 1) * Complex.sinh w + (2 * w) * Complex.cosh w := heq
    _ = ((1 / 2 : ℂ) * Complex.cosh w + Complex.sinh w / (2 * w)) * (4 * w) := by
        field_simp [hw]; ring

private lemma deriv_normGenRabotnov_one_neg_quarter_one_sq {w : ℂ} (hw : w ≠ 0) :
    deriv (normGenRabotnov 1 (-1 / 4) 1) (4 * w ^ 2) =
      (1 / 2 : ℂ) * Complex.cos w + Complex.sin w / (2 * w) := by
  have hdiff : Differentiable ℂ (normGenRabotnov 1 (-1 / 4) 1) :=
    differentiable_normGenRabotnov (by norm_num)
  have hcomp : HasDerivAt (fun u : ℂ ↦ normGenRabotnov 1 (-1 / 4) 1 (4 * u ^ 2))
      (deriv (normGenRabotnov 1 (-1 / 4) 1) (4 * w ^ 2) * (4 * (2 * w ^ 1))) w := by
    have h_in : HasDerivAt (fun u : ℂ ↦ 4 * u ^ 2) (4 * (2 * w ^ 1)) w := by
      simpa using ((hasDerivAt_pow 2 w).const_mul (4 : ℂ))
    exact (hdiff (4 * w ^ 2)).hasDerivAt.comp w h_in
  have hfun : (fun u : ℂ ↦ normGenRabotnov 1 (-1 / 4) 1 (4 * u ^ 2)) =
      fun u : ℂ ↦ 4 * u * Complex.sin u := funext normGenRabotnov_one_neg_quarter_one_sq
  have hrhs : HasDerivAt (fun u : ℂ ↦ 4 * u * Complex.sin u)
      ((4 * 1) * Complex.sin w + (4 * w) * Complex.cos w) w :=
    ((hasDerivAt_id w).const_mul (4 : ℂ)).mul (Complex.hasDerivAt_sin w)
  rw [hfun] at hcomp
  have heq := hcomp.unique hrhs
  have h8w : (8 : ℂ) * w ≠ 0 := mul_ne_zero (by norm_num) hw
  apply mul_right_cancel₀ h8w
  calc deriv (normGenRabotnov 1 (-1 / 4) 1) (4 * w ^ 2) * (8 * w)
      = deriv (normGenRabotnov 1 (-1 / 4) 1) (4 * w ^ 2) * (4 * (2 * w ^ 1)) := by ring
    _ = (4 * 1) * Complex.sin w + (4 * w) * Complex.cos w := heq
    _ = ((1 / 2 : ℂ) * Complex.cos w + Complex.sin w / (2 * w)) * (8 * w) := by
        field_simp [hw]; ring

/-! ### Corollary 3.1 (`lines 685–716`): $m = 0, \gamma = 1, \alpha = 0, \beta = -1/3$ -/

/-- **Corollary 3.1(i)**: $\mathrm{Re}(e^{-z/3}) \ge \frac{3}{5}$ for all $z \in \mathfrak{U}$. -/
theorem re_exp_neg_div_three_ge {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    3 / 5 ≤ (Complex.exp (-z / 3)).re := by
  by_cases hz0 : z = 0
  · subst hz0; norm_num
  · have hβ : 3 * ‖(-1 / 3 : ℂ)‖ ≤ 2 * ((1 : ℝ) + 0) := by norm_num
    obtain ⟨_, hge⟩ := re_normGenRabotnov_div_partialSum_ge
      (α := 0) (γ := 1) le_rfl le_rfl (β := -1 / 3) hβ 0 hz hz0
    have h0 : ((0 : ℝ) : ℂ) = 0 := by norm_num
    have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
    have hga : 0 < ((1 : ℂ) + 0).re := by simp
    rw [h0, h1, normGenRabotnov_zero_neg_one_third_one,
      taylorPartialSum_normGenRabotnov_zero hga, mul_div_cancel_left₀ _ hz0] at hge
    have hnum : (2 * ((1 : ℝ) + 0) - 3 * ‖(-1 / 3 : ℂ)‖) /
        (2 * ((1 : ℝ) + 0) - ‖(-1 / 3 : ℂ)‖) = 3 / 5 := by norm_num
    rwa [hnum] at hge

/-- **Corollary 3.1(ii)**: $\mathrm{Re}(e^{z/3}) \ge \frac{5}{7}$ for all $z \in \mathfrak{U}$. -/
theorem re_exp_div_three_ge {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    5 / 7 ≤ (Complex.exp (z / 3)).re := by
  by_cases hz0 : z = 0
  · subst hz0; norm_num
  · have hβ : 3 * ‖(-1 / 3 : ℂ)‖ ≤ 2 * ((1 : ℝ) + 0) := by norm_num
    obtain ⟨_, hge⟩ := re_partialSum_div_normGenRabotnov_ge
      (α := 0) (γ := 1) le_rfl le_rfl (β := -1 / 3) hβ 0 hz hz0
    have h0 : ((0 : ℝ) : ℂ) = 0 := by norm_num
    have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
    have hga : 0 < ((1 : ℂ) + 0).re := by simp
    rw [h0, h1, normGenRabotnov_zero_neg_one_third_one,
      taylorPartialSum_normGenRabotnov_zero hga, div_mul_eq_div_div, div_self hz0,
      one_div, ← Complex.exp_neg, show -(-z / 3) = z / 3 by ring] at hge
    have hnum : (2 * ((1 : ℝ) + 0) - ‖(-1 / 3 : ℂ)‖) /
        (2 * ((1 : ℝ) + 0) + ‖(-1 / 3 : ℂ)‖) = 5 / 7 := by norm_num
    rwa [hnum] at hge

/-- **Corollary 3.1(iii)**: $\mathrm{Re}\bigl(-\frac{1}{3} e^{-z/3}(z - 3)\bigr) \ge 0$
for all $z \in \mathfrak{U}$. -/
theorem re_deriv_normGenRabotnov_zero_neg_one_third_one_ge
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    0 ≤ (-1 / 3 * Complex.exp (-z / 3) * (z - 3)).re := by
  have hβ : 3 * ‖(-1 / 3 : ℂ)‖ ≤ (1 : ℝ) + 0 := by norm_num
  obtain ⟨_, hge⟩ := re_deriv_normGenRabotnov_div_partialSum_ge
    (α := 0) (γ := 1) le_rfl le_rfl (β := -1 / 3) hβ 0 hz
  have h0 : ((0 : ℝ) : ℂ) = 0 := by norm_num
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 0).re := by simp
  have hp0 : Complex.maclaurinPartialSum (normGenRabotnov 0 (-1 / 3) 1) 2 = id :=
    funext (taylorPartialSum_normGenRabotnov_zero hga)
  rw [h0, h1, deriv_normGenRabotnov_zero_neg_one_third_one, hp0, deriv_id, div_one] at hge
  have hnum : ((1 : ℝ) + 0 - 3 * ‖(-1 / 3 : ℂ)‖) / ((1 : ℝ) + 0 - ‖(-1 / 3 : ℂ)‖) = 0 := by
    norm_num
  rwa [hnum] at hge

/-- **Corollary 3.1(iv)**: $\mathrm{Re}\bigl(-\frac{3 e^{z/3}}{z - 3}\bigr) \ge \frac{1}{2}$
for all $z \in \mathfrak{U}$. -/
theorem re_inv_deriv_normGenRabotnov_zero_neg_one_third_one_ge
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 / 2 ≤ (-3 * Complex.exp (z / 3) / (z - 3)).re := by
  have hβ : 3 * ‖(-1 / 3 : ℂ)‖ ≤ (1 : ℝ) + 0 := by norm_num
  obtain ⟨_, hge⟩ := re_deriv_partialSum_div_normGenRabotnov_ge
    (α := 0) (γ := 1) le_rfl le_rfl (β := -1 / 3) hβ 0 hz
  have h0 : ((0 : ℝ) : ℂ) = 0 := by norm_num
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 0).re := by simp
  have hp0 : Complex.maclaurinPartialSum (normGenRabotnov 0 (-1 / 3) 1) 2 = id :=
    funext (taylorPartialSum_normGenRabotnov_zero hga)
  rw [h0, h1, deriv_normGenRabotnov_zero_neg_one_third_one, hp0, deriv_id] at hge
  have hz3 : z - 3 ≠ 0 := by
    intro hsub
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h3 : z = 3 := sub_eq_zero.mp hsub
    rw [h3] at hz1
    norm_num at hz1
  have hinv : (1 : ℂ) / (-1 / 3 * Complex.exp (-z / 3) * (z - 3)) =
      -3 * Complex.exp (z / 3) / (z - 3) := by
    have hexp : Complex.exp (-(z / 3)) * Complex.exp (z / 3) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    have hexp_ne : Complex.exp (-z / 3) ≠ 0 := Complex.exp_ne_zero _
    field_simp [hz3, hexp_ne]
    linear_combination hexp
  have hnum : ((1 : ℝ) + 0 - ‖(-1 / 3 : ℂ)‖) / ((1 : ℝ) + 0 + ‖(-1 / 3 : ℂ)‖) = 1 / 2 := by
    norm_num
  rw [hinv, hnum] at hge
  exact hge

/-! ### Corollary 3.2 (`lines 717–749`): $m = 0, \gamma = 1, \alpha = 1, \beta = 1/2$ -/

/-- **Corollary 3.2(i)** (square-root coordinate $z = 2 w^2 \in \mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{\sinh w}{w}\bigr) \ge \frac{5}{7}$ whenever $w \ne 0$ and
$\|2 w^2\| < 1$. -/
theorem re_sinh_div_ge_five_sevenths {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖2 * w ^ 2‖ < 1) :
    5 / 7 ≤ (Complex.sinh w / w).re := by
  have hz : 2 * w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hz0 : 2 * w ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hw)
  have hβ : 3 * ‖(1 / 2 : ℂ)‖ ≤ 2 * ((1 : ℝ) + 1) := by norm_num
  obtain ⟨_, hge⟩ := re_normGenRabotnov_div_partialSum_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := 1 / 2) hβ 0 hz hz0
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  rw [h1, normGenRabotnov_one_half_one_sq,
    taylorPartialSum_normGenRabotnov_zero hga] at hge
  have hrat : 2 * w * Complex.sinh w / (2 * w ^ 2) = Complex.sinh w / w := by
    field_simp [hw]
  have hnum : (2 * ((1 : ℝ) + 1) - 3 * ‖(1 / 2 : ℂ)‖) /
      (2 * ((1 : ℝ) + 1) - ‖(1 / 2 : ℂ)‖) = 5 / 7 := by norm_num
  rwa [hrat, hnum] at hge

/-- **Corollary 3.2(i)** (principal square-root form on $\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{\sinh((z / 2)^{1/2})}{(z / 2)^{1/2}}\bigr) \ge \frac{5}{7}$. -/
theorem re_sinh_cpow_ge_five_sevenths {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    5 / 7 ≤ (Complex.sinh ((z / 2) ^ ((1 : ℂ) / 2)) / (z / 2) ^ ((1 : ℂ) / 2)).re := by
  set w : ℂ := (z / 2) ^ ((1 : ℂ) / 2)
  have hz_eq : 2 * w ^ 2 = z := by
    dsimp only [w]
    rw [cpow_half_sq']
    ring
  have hw : w ≠ 0 := cpow_half_ne_zero (div_ne_zero hz0 (by norm_num))
  have hw_ball : ‖2 * w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  exact re_sinh_div_ge_five_sevenths hw hw_ball

/-- **Corollary 3.2(ii)** (square-root coordinate $z = 2 w^2 \in \mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{w}{\sinh w}\bigr) \ge \frac{7}{9}$ whenever $w \ne 0$ and
$\|2 w^2\| < 1$. -/
theorem re_div_sinh_ge_seven_ninths {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖2 * w ^ 2‖ < 1) :
    7 / 9 ≤ (w / Complex.sinh w).re := by
  have hz : 2 * w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hz0 : 2 * w ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hw)
  have hβ : 3 * ‖(1 / 2 : ℂ)‖ ≤ 2 * ((1 : ℝ) + 1) := by norm_num
  obtain ⟨hne, hge⟩ := re_partialSum_div_normGenRabotnov_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := 1 / 2) hβ 0 hz hz0
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  rw [h1, normGenRabotnov_one_half_one_sq] at hne hge
  rw [taylorPartialSum_normGenRabotnov_zero hga] at hge
  have hsinh : Complex.sinh w ≠ 0 := fun hs ↦ hne (by simp [hs])
  have hrat : 2 * w ^ 2 / (2 * w * Complex.sinh w) = w / Complex.sinh w := by
    field_simp [hw, hsinh]
  have hnum : (2 * ((1 : ℝ) + 1) - ‖(1 / 2 : ℂ)‖) /
      (2 * ((1 : ℝ) + 1) + ‖(1 / 2 : ℂ)‖) = 7 / 9 := by norm_num
  rwa [hrat, hnum] at hge

/-- **Corollary 3.2(ii)** (principal square-root form on $\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl((z / 2)^{1/2} (\sinh((z / 2)^{1/2}))^{-1}\bigr) \ge \frac{7}{9}$. -/
theorem re_cpow_mul_csch_ge_seven_ninths {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    7 / 9 ≤ ((z / 2) ^ ((1 : ℂ) / 2) * (Complex.sinh ((z / 2) ^ ((1 : ℂ) / 2)))⁻¹).re := by
  set w : ℂ := (z / 2) ^ ((1 : ℂ) / 2)
  have hz_eq : 2 * w ^ 2 = z := by
    dsimp only [w]
    rw [cpow_half_sq']
    ring
  have hw : w ≠ 0 := cpow_half_ne_zero (div_ne_zero hz0 (by norm_num))
  have hw_ball : ‖2 * w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  simpa [div_eq_mul_inv] using re_div_sinh_ge_seven_ninths hw hw_ball

/-- **Corollary 3.2(iii)**:
$\mathrm{Re}\bigl(\frac{1}{2}\cosh w + \frac{\sinh w}{2 w}\bigr) \ge \frac{1}{3}$
whenever $w \ne 0$ and $\|2 w^2\| < 1$. -/
theorem re_half_cosh_add_sinh_div_ge_one_third {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖2 * w ^ 2‖ < 1) :
    1 / 3 ≤ ((1 / 2 : ℂ) * Complex.cosh w + Complex.sinh w / (2 * w)).re := by
  have hz : 2 * w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hβ : 3 * ‖(1 / 2 : ℂ)‖ ≤ (1 : ℝ) + 1 := by norm_num
  obtain ⟨_, hge⟩ := re_deriv_normGenRabotnov_div_partialSum_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := 1 / 2) hβ 0 hz
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  have hp0 : Complex.maclaurinPartialSum (normGenRabotnov 1 (1 / 2) 1) 2 = id :=
    funext (taylorPartialSum_normGenRabotnov_zero hga)
  rw [h1, deriv_normGenRabotnov_one_half_one_sq hw, hp0, deriv_id, div_one] at hge
  have hnum : ((1 : ℝ) + 1 - 3 * ‖(1 / 2 : ℂ)‖) / ((1 : ℝ) + 1 - ‖(1 / 2 : ℂ)‖) = 1 / 3 := by
    norm_num
  rwa [hnum] at hge

/-- **Corollary 3.2(iii)** (principal square-root form on $\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{1}{2}\cosh((z/2)^{1/2}) + \frac{\sinh((z/2)^{1/2})}{(2 z)^{1/2}}\bigr)
\ge \frac{1}{3}$. -/
theorem re_half_cosh_add_sinh_div_cpow_ge_one_third
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    1 / 3 ≤ ((1 / 2 : ℂ) * Complex.cosh ((z / 2) ^ ((1 : ℂ) / 2)) +
      Complex.sinh ((z / 2) ^ ((1 : ℂ) / 2)) / (2 * z) ^ ((1 : ℂ) / 2)).re := by
  set w : ℂ := (z / 2) ^ ((1 : ℂ) / 2)
  have hz_eq : 2 * w ^ 2 = z := by
    dsimp only [w]; rw [cpow_half_sq']; ring
  have hw : w ≠ 0 := cpow_half_ne_zero (div_ne_zero hz0 (by norm_num))
  have hw_ball : ‖2 * w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  rw [two_mul_cpow_half hz0]
  exact re_half_cosh_add_sinh_div_ge_one_third hw hw_ball

/-- **Corollary 3.2(iv)**:
$\mathrm{Re}\bigl(\bigl(\frac{1}{2}\cosh w + \frac{\sinh w}{2 w}\bigr)^{-1}\bigr) \ge \frac{3}{5}$
whenever $w \ne 0$ and $\|2 w^2\| < 1$. -/
theorem re_inv_half_cosh_add_sinh_div_ge_three_fifths
    {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖2 * w ^ 2‖ < 1) :
    3 / 5 ≤ (((1 / 2 : ℂ) * Complex.cosh w + Complex.sinh w / (2 * w))⁻¹).re := by
  have hz : 2 * w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hβ : 3 * ‖(1 / 2 : ℂ)‖ ≤ (1 : ℝ) + 1 := by norm_num
  obtain ⟨_, hge⟩ := re_deriv_partialSum_div_normGenRabotnov_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := 1 / 2) hβ 0 hz
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  have hp0 : Complex.maclaurinPartialSum (normGenRabotnov 1 (1 / 2) 1) 2 = id :=
    funext (taylorPartialSum_normGenRabotnov_zero hga)
  rw [h1, deriv_normGenRabotnov_one_half_one_sq hw, hp0, deriv_id] at hge
  have hnum : ((1 : ℝ) + 1 - ‖(1 / 2 : ℂ)‖) / ((1 : ℝ) + 1 + ‖(1 / 2 : ℂ)‖) = 3 / 5 := by
    norm_num
  rw [hnum, one_div] at hge
  exact hge

/-- **Corollary 3.2(iv)** (principal square-root form on $\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\bigl(\frac{1}{2}\cosh((z/2)^{1/2}) +
\frac{\sinh((z/2)^{1/2})}{(2 z)^{1/2}}\bigr)^{-1}\bigr) \ge \frac{3}{5}$. -/
theorem re_inv_half_cosh_add_sinh_div_cpow_ge_three_fifths
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    3 / 5 ≤ (((1 / 2 : ℂ) * Complex.cosh ((z / 2) ^ ((1 : ℂ) / 2)) +
      Complex.sinh ((z / 2) ^ ((1 : ℂ) / 2)) / (2 * z) ^ ((1 : ℂ) / 2))⁻¹).re := by
  set w : ℂ := (z / 2) ^ ((1 : ℂ) / 2)
  have hz_eq : 2 * w ^ 2 = z := by
    dsimp only [w]; rw [cpow_half_sq']; ring
  have hw : w ≠ 0 := cpow_half_ne_zero (div_ne_zero hz0 (by norm_num))
  have hw_ball : ‖2 * w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  rw [two_mul_cpow_half hz0]
  exact re_inv_half_cosh_add_sinh_div_ge_three_fifths hw hw_ball

/-! ### Corollary 3.3 (`lines 750–784`): $m = 0, \gamma = 1, \alpha = 1, \beta = -1/4$ -/

/-- **Corollary 3.3(i)** (square-root coordinate $z = 4 w^2 \in \mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{\sin w}{w}\bigr) \ge \frac{13}{15}$ whenever $w \ne 0$ and
$\|4 w^2\| < 1$. -/
theorem re_sin_div_ge_thirteen_fifteenths {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖4 * w ^ 2‖ < 1) :
    13 / 15 ≤ (Complex.sin w / w).re := by
  have hz : 4 * w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hz0 : 4 * w ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hw)
  have hβ : 3 * ‖(-1 / 4 : ℂ)‖ ≤ 2 * ((1 : ℝ) + 1) := by norm_num
  obtain ⟨_, hge⟩ := re_normGenRabotnov_div_partialSum_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := -1 / 4) hβ 0 hz hz0
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  rw [h1, normGenRabotnov_one_neg_quarter_one_sq,
    taylorPartialSum_normGenRabotnov_zero hga] at hge
  have hrat : 4 * w * Complex.sin w / (4 * w ^ 2) = Complex.sin w / w := by
    field_simp [hw]
  have hnum : (2 * ((1 : ℝ) + 1) - 3 * ‖(-1 / 4 : ℂ)‖) /
      (2 * ((1 : ℝ) + 1) - ‖(-1 / 4 : ℂ)‖) = 13 / 15 := by norm_num
  rwa [hrat, hnum] at hge

/-- **Corollary 3.3(i)** (principal square-root form on $\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{2}{z^{1/2}}\sin\frac{z^{1/2}}{2}\bigr) \ge \frac{13}{15}$. -/
theorem re_sin_cpow_ge_thirteen_fifteenths {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    13 / 15 ≤ (2 / z ^ ((1 : ℂ) / 2) * Complex.sin (z ^ ((1 : ℂ) / 2) / 2)).re := by
  set w : ℂ := z ^ ((1 : ℂ) / 2) / 2
  have hz_eq : 4 * w ^ 2 = z := by
    dsimp only [w]
    have hsq := cpow_half_sq' z
    linear_combination hsq
  have hw : w ≠ 0 := div_ne_zero (cpow_half_ne_zero hz0) (by norm_num)
  have hw_ball : ‖4 * w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  have heq : 2 / z ^ ((1 : ℂ) / 2) * Complex.sin (z ^ ((1 : ℂ) / 2) / 2) = Complex.sin w / w := by
    dsimp only [w]
    have hs : z ^ ((1 : ℂ) / 2) ≠ 0 := cpow_half_ne_zero hz0
    field_simp [hs]
  rw [heq]
  exact re_sin_div_ge_thirteen_fifteenths hw hw_ball

/-- **Corollary 3.3(ii)** (square-root coordinate $z = 4 w^2 \in \mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{w}{\sin w}\bigr) \ge \frac{15}{17}$ whenever $w \ne 0$ and
$\|4 w^2\| < 1$. -/
theorem re_div_sin_ge_fifteen_seventeenths {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖4 * w ^ 2‖ < 1) :
    15 / 17 ≤ (w / Complex.sin w).re := by
  have hz : 4 * w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hz0 : 4 * w ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hw)
  have hβ : 3 * ‖(-1 / 4 : ℂ)‖ ≤ 2 * ((1 : ℝ) + 1) := by norm_num
  obtain ⟨hne, hge⟩ := re_partialSum_div_normGenRabotnov_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := -1 / 4) hβ 0 hz hz0
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  rw [h1, normGenRabotnov_one_neg_quarter_one_sq] at hne hge
  rw [taylorPartialSum_normGenRabotnov_zero hga] at hge
  have hsin : Complex.sin w ≠ 0 := fun hs ↦ hne (by simp [hs])
  have hrat : 4 * w ^ 2 / (4 * w * Complex.sin w) = w / Complex.sin w := by
    field_simp [hw, hsin]
  have hnum : (2 * ((1 : ℝ) + 1) - ‖(-1 / 4 : ℂ)‖) /
      (2 * ((1 : ℝ) + 1) + ‖(-1 / 4 : ℂ)‖) = 15 / 17 := by norm_num
  rwa [hrat, hnum] at hge

/-- **Corollary 3.3(ii)** (principal square-root form on $\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{z^{1/2}}{2} \bigl(\sin\frac{z^{1/2}}{2}\bigr)^{-1}\bigr) \ge
\frac{15}{17}$. -/
theorem re_cpow_mul_csc_ge_fifteen_seventeenths
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    15 / 17 ≤ ((z ^ ((1 : ℂ) / 2) / 2) * (Complex.sin (z ^ ((1 : ℂ) / 2) / 2))⁻¹).re := by
  set w : ℂ := z ^ ((1 : ℂ) / 2) / 2
  have hz_eq : 4 * w ^ 2 = z := by
    dsimp only [w]
    have hsq := cpow_half_sq' z
    linear_combination hsq
  have hw : w ≠ 0 := div_ne_zero (cpow_half_ne_zero hz0) (by norm_num)
  have hw_ball : ‖4 * w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  simpa [div_eq_mul_inv] using re_div_sin_ge_fifteen_seventeenths hw hw_ball

/-- **Corollary 3.3(iii)**:
$\mathrm{Re}\bigl(\frac{1}{2}\cos w + \frac{\sin w}{2 w}\bigr) \ge \frac{5}{7}$
whenever $w \ne 0$ and $\|4 w^2\| < 1$. -/
theorem re_half_cos_add_sin_div_ge_five_sevenths {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖4 * w ^ 2‖ < 1) :
    5 / 7 ≤ ((1 / 2 : ℂ) * Complex.cos w + Complex.sin w / (2 * w)).re := by
  have hz : 4 * w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hβ : 3 * ‖(-1 / 4 : ℂ)‖ ≤ (1 : ℝ) + 1 := by norm_num
  obtain ⟨_, hge⟩ := re_deriv_normGenRabotnov_div_partialSum_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := -1 / 4) hβ 0 hz
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  have hp0 : Complex.maclaurinPartialSum (normGenRabotnov 1 (-1 / 4) 1) 2 = id :=
    funext (taylorPartialSum_normGenRabotnov_zero hga)
  rw [h1, deriv_normGenRabotnov_one_neg_quarter_one_sq hw, hp0, deriv_id, div_one] at hge
  have hnum : ((1 : ℝ) + 1 - 3 * ‖(-1 / 4 : ℂ)‖) / ((1 : ℝ) + 1 - ‖(-1 / 4 : ℂ)‖) = 5 / 7 := by
    norm_num
  rwa [hnum] at hge

/-- **Corollary 3.3(iii)** (principal square-root form on $\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{1}{2}\cos\frac{z^{1/2}}{2} +
\frac{\sin(z^{1/2}/2)}{z^{1/2}}\bigr) \ge \frac{5}{7}$. -/
theorem re_half_cos_add_sin_div_cpow_ge_five_sevenths
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    5 / 7 ≤ ((1 / 2 : ℂ) * Complex.cos (z ^ ((1 : ℂ) / 2) / 2) +
      Complex.sin (z ^ ((1 : ℂ) / 2) / 2) / z ^ ((1 : ℂ) / 2)).re := by
  set w : ℂ := z ^ ((1 : ℂ) / 2) / 2
  have hz_eq : 4 * w ^ 2 = z := by
    dsimp only [w]; have hsq := cpow_half_sq' z; linear_combination hsq
  have hw : w ≠ 0 := div_ne_zero (cpow_half_ne_zero hz0) (by norm_num)
  have hw_ball : ‖4 * w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  have hw2 : 2 * w = z ^ ((1 : ℂ) / 2) := by dsimp only [w]; ring
  rw [← hw2]
  exact re_half_cos_add_sin_div_ge_five_sevenths hw hw_ball

/-- **Corollary 3.3(iv)**:
$\mathrm{Re}\bigl(\bigl(\frac{1}{2}\cos w + \frac{\sin w}{2 w}\bigr)^{-1}\bigr) \ge \frac{7}{9}$
whenever $w \ne 0$ and $\|4 w^2\| < 1$. -/
theorem re_inv_half_cos_add_sin_div_ge_seven_ninths
    {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖4 * w ^ 2‖ < 1) :
    7 / 9 ≤ (((1 / 2 : ℂ) * Complex.cos w + Complex.sin w / (2 * w))⁻¹).re := by
  have hz : 4 * w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hβ : 3 * ‖(-1 / 4 : ℂ)‖ ≤ (1 : ℝ) + 1 := by norm_num
  obtain ⟨_, hge⟩ := re_deriv_partialSum_div_normGenRabotnov_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := -1 / 4) hβ 0 hz
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  have hp0 : Complex.maclaurinPartialSum (normGenRabotnov 1 (-1 / 4) 1) 2 = id :=
    funext (taylorPartialSum_normGenRabotnov_zero hga)
  rw [h1, deriv_normGenRabotnov_one_neg_quarter_one_sq hw, hp0, deriv_id, one_div] at hge
  have hnum : ((1 : ℝ) + 1 - ‖(-1 / 4 : ℂ)‖) / ((1 : ℝ) + 1 + ‖(-1 / 4 : ℂ)‖) = 7 / 9 := by
    norm_num
  rwa [hnum] at hge

/-- **Corollary 3.3(iv)** (principal square-root form on $\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\bigl(\frac{1}{2}\cos\frac{z^{1/2}}{2} +
\frac{\sin(z^{1/2}/2)}{z^{1/2}}\bigr)^{-1}\bigr) \ge \frac{7}{9}$. -/
theorem re_inv_half_cos_add_sin_div_cpow_ge_seven_ninths
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    7 / 9 ≤ (((1 / 2 : ℂ) * Complex.cos (z ^ ((1 : ℂ) / 2) / 2) +
      Complex.sin (z ^ ((1 : ℂ) / 2) / 2) / z ^ ((1 : ℂ) / 2))⁻¹).re := by
  set w : ℂ := z ^ ((1 : ℂ) / 2) / 2
  have hz_eq : 4 * w ^ 2 = z := by
    dsimp only [w]; have hsq := cpow_half_sq' z; linear_combination hsq
  have hw : w ≠ 0 := div_ne_zero (cpow_half_ne_zero hz0) (by norm_num)
  have hw_ball : ‖4 * w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  have hw2 : 2 * w = z ^ ((1 : ℂ) / 2) := by dsimp only [w]; ring
  rw [← hw2]
  exact re_inv_half_cos_add_sin_div_ge_seven_ninths hw hw_ball

/-! ### Corollary 3.4 (`lines 785–802`): $m = 0, \gamma = 1, \alpha = 1, \beta = 1$,
Counterexample & Repair -/

/-- **Corollary 3.4(i)** (square-root coordinate $z = w^2 \in \mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{\sinh w}{w}\bigr) \ge \frac{1}{3}$ whenever $w \ne 0$ and $\|w^2\| < 1$. -/
theorem re_sinh_div_ge_one_third {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖w ^ 2‖ < 1) :
    1 / 3 ≤ (Complex.sinh w / w).re := by
  have hz : w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hz0 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hβ : 3 * ‖(1 : ℂ)‖ ≤ 2 * ((1 : ℝ) + 1) := by norm_num
  obtain ⟨_, hge⟩ := re_normGenRabotnov_div_partialSum_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := 1) hβ 0 hz hz0
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  rw [h1, normGenRabotnov_one_one_one_sq,
    taylorPartialSum_normGenRabotnov_zero hga] at hge
  have hrat : w * Complex.sinh w / w ^ 2 = Complex.sinh w / w := by
    field_simp [hw]
  have hnum : (2 * ((1 : ℝ) + 1) - 3 * ‖(1 : ℂ)‖) /
      (2 * ((1 : ℝ) + 1) - ‖(1 : ℂ)‖) = 1 / 3 := by norm_num
  rwa [hrat, hnum] at hge

/-- **Corollary 3.4(i)** (principal square-root form on $\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\frac{\sinh(z^{1/2})}{z^{1/2}}\bigr) \ge \frac{1}{3}$. -/
theorem re_sinh_cpow_div_cpow_ge_one_third {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    1 / 3 ≤ (Complex.sinh (z ^ ((1 : ℂ) / 2)) / z ^ ((1 : ℂ) / 2)).re := by
  set w : ℂ := z ^ ((1 : ℂ) / 2)
  have hz_eq : w ^ 2 = z := cpow_half_sq' z
  have hw : w ≠ 0 := cpow_half_ne_zero hz0
  have hw_ball : ‖w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  exact re_sinh_div_ge_one_third hw hw_ball

/-- **Counterexample to the second display inequality of Corollary 3.4** (`line 800`):
$\mathrm{Re}\bigl(\sqrt{z}\mathrm{sech}\sqrt{z}\bigr) \ge \frac{3}{5}$ fails on
$\mathfrak{U} \setminus \{0\}$; specifically, at
$z = \frac{1}{16} \in \mathfrak{U} \setminus \{0\}$,
$\sqrt{z}\mathrm{sech}\sqrt{z} = \frac{1}{4\cosh(1/4)} \le \frac{1}{4} < \frac{3}{5}$. -/
theorem not_forall_re_cpow_mul_sech_cpow_ge_three_fifths :
    ¬ ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
      3 / 5 ≤ (z ^ ((1 : ℂ) / 2) * (Complex.cosh (z ^ ((1 : ℂ) / 2)))⁻¹).re := by
  intro h
  have hz_mem : ((1 / 16 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]
    norm_num
  have hz_ne : ((1 / 16 : ℝ) : ℂ) ≠ 0 := by norm_num
  have h16 := h ((1 / 16 : ℝ) : ℂ) hz_mem hz_ne
  set w : ℂ := ((1 / 16 : ℝ) : ℂ) ^ ((1 : ℂ) / 2)
  have hw_sq : w ^ 2 = ((1 / 4 : ℝ) : ℂ) ^ 2 := by
    calc w ^ 2 = ((1 / 16 : ℝ) : ℂ) := cpow_half_sq' _
      _ = ((1 / 4 : ℝ) : ℂ) ^ 2 := by norm_num
  have hcosh : (1 : ℝ) ≤ Real.cosh (1 / 4) := by
    rw [Real.cosh_eq]
    have h1 := Real.add_one_le_exp (1 / 4 : ℝ)
    have h2 := Real.add_one_le_exp (-(1 / 4 : ℝ))
    linarith
  have hdiv_le : (1 / 4 : ℝ) * (Real.cosh (1 / 4))⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv]
    exact div_le_self (by norm_num) hcosh
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw_sq with hw_pos | hw_neg
  · rw [hw_pos, ← Complex.ofReal_cosh, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re] at h16
    linarith
  · rw [hw_neg, ← Complex.ofReal_neg, ← Complex.ofReal_cosh, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re, Real.cosh_neg] at h16
    have hpos : 0 ≤ (1 / 4 : ℝ) * (Real.cosh (1 / 4))⁻¹ := by positivity
    have hneg_eq : -(1 / 4 : ℝ) * (Real.cosh (1 / 4))⁻¹ =
        -((1 / 4 : ℝ) * (Real.cosh (1 / 4))⁻¹) := by ring
    linarith

/-- **Sharp repaired Corollary 3.4(ii)** (square-root coordinate $z = w^2 \in
\mathfrak{U} \setminus \{0\}$): replacing $\mathrm{sech}$ by $\mathrm{csch} =
1 / \sinh$, $\mathrm{Re}\bigl(\frac{w}{\sinh w}\bigr) \ge \frac{3}{5}$ whenever $w \ne 0$ and
$\|w^2\| < 1$. -/
theorem re_div_sinh_ge_three_fifths {w : ℂ} (hw : w ≠ 0) (hw_ball : ‖w ^ 2‖ < 1) :
    3 / 5 ≤ (w / Complex.sinh w).re := by
  have hz : w ^ 2 ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hw_ball
  have hz0 : w ^ 2 ≠ 0 := pow_ne_zero 2 hw
  have hβ : 3 * ‖(1 : ℂ)‖ ≤ 2 * ((1 : ℝ) + 1) := by norm_num
  obtain ⟨hne, hge⟩ := re_partialSum_div_normGenRabotnov_ge
    (α := 1) (γ := 1) zero_le_one le_rfl (β := 1) hβ 0 hz hz0
  have h1 : ((1 : ℝ) : ℂ) = 1 := by norm_num
  have hga : 0 < ((1 : ℂ) + 1).re := by norm_num
  rw [h1, normGenRabotnov_one_one_one_sq] at hne hge
  rw [taylorPartialSum_normGenRabotnov_zero hga] at hge
  have hsinh : Complex.sinh w ≠ 0 := fun hs ↦ hne (by simp [hs])
  have hrat : w ^ 2 / (w * Complex.sinh w) = w / Complex.sinh w := by
    field_simp [hw, hsinh]
  have hnum : (2 * ((1 : ℝ) + 1) - ‖(1 : ℂ)‖) /
      (2 * ((1 : ℝ) + 1) + ‖(1 : ℂ)‖) = 3 / 5 := by norm_num
  rwa [hrat, hnum] at hge

/-- **Sharp repaired Corollary 3.4(ii)** (principal square-root form on
$\mathfrak{U} \setminus \{0\}$):
$\mathrm{Re}\bigl(\sqrt{z}\mathrm{csch}\sqrt{z}\bigr) =
\mathrm{Re}\bigl(z^{1/2} (\sinh(z^{1/2}))^{-1}\bigr) \ge \frac{3}{5}$. -/
theorem re_cpow_mul_csch_cpow_ge_three_fifths
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    3 / 5 ≤ (z ^ ((1 : ℂ) / 2) * (Complex.sinh (z ^ ((1 : ℂ) / 2)))⁻¹).re := by
  set w : ℂ := z ^ ((1 : ℂ) / 2)
  have hz_eq : w ^ 2 = z := cpow_half_sq' z
  have hw : w ≠ 0 := cpow_half_ne_zero hz0
  have hw_ball : ‖w ^ 2‖ < 1 := by rw [hz_eq]; exact mem_ball_zero_iff.mp hz
  simpa [div_eq_mul_inv] using re_div_sinh_ge_three_fifths hw hw_ball

end Papers.arxiv_2210_14294
