module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiumin Ren, Wei Zhang, "Averages of
   exponential twists of the von Mangoldt function", arXiv:2203.12168,
   https://arxiv.org/abs/2203.12168, DOI: https://doi.org/10.1017/S0004972722000430. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Chebyshev

/-!
# Vinogradov's Exponential Twist Sum of the von Mangoldt Function

This module defines the dyadic exponential sum
$$S(k, x, \theta) := \sum_{x < n \le 2x} \Lambda(n)\,e(k \alpha n^\theta)$$
studied in Section 1 of Ren and Zhang (`arXiv:2203.12168`), stated on Mathlib's von Mangoldt
function `ArithmeticFunction.vonMangoldt` (`Λ`) and the standard $1$-periodic additive character
`CircleMethod.stdExp` ($e(z) = e^{2\pi i z}$).

We establish the exact dyadic summation-index characterization $x < n \le 2x$ for $x \ge 0$,
degenerate-parameter evaluations at $\alpha = 0$, $k = 0$, and $x \le 0$ in terms of Chebyshev's
summatory function `Chebyshev.psi`, triangle-inequality upper bounds, and an explicit nonvanishing
lower bound $\|S(k, 2, \theta)\| \ge \log(3/2) > 0$ at $x = 2$.

## Main declarations

- `Papers.arxiv_2203_12168.vinogradovTwistSum`,
  `Papers.arxiv_2203_12168.vinogradovTwistSum_def`: Vinogradov's exponential twist sum
  $S(k, x, \theta) = \sum_{x < n \le 2x} \Lambda(n)\,e(k \alpha n^\theta)$ with frequency scale
  $\alpha \in \mathbb{R}$.
- `Papers.arxiv_2203_12168.mem_Ioc_floor_two_mul_iff`: exact equivalence
  $n \in (\lfloor x \rfloor_+, \lfloor 2x \rfloor_+] \iff x < n \le 2x$ for $x \ge 0$.
- `Papers.arxiv_2203_12168.vinogradovTwistSum_zero_alpha`,
  `Papers.arxiv_2203_12168.vinogradovTwistSum_zero_k`,
  `Papers.arxiv_2203_12168.vinogradovTwistSum_of_nonpos`: exact evaluations at $\alpha = 0$,
  $k = 0$, and $x \le 0$.
- `Papers.arxiv_2203_12168.norm_vinogradovTwistSum_le_psi_sub`,
  `Papers.arxiv_2203_12168.norm_vinogradovTwistSum_le_psi_two_mul`: triangle-inequality bounds by
  $\psi(2x) - \psi(x)$ and $\psi(2x)$.
- `Papers.arxiv_2203_12168.vinogradovTwistSum_two`,
  `Papers.arxiv_2203_12168.log_three_halves_le_norm_vinogradovTwistSum_two`,
  `Papers.arxiv_2203_12168.vinogradovTwistSum_two_ne_zero`: explicit evaluation and uniform
  positive lower bound at $x = 2$.

## Source correspondence

- `main.tex` (lines 61--67, display equation for $S(k, x, \theta)$):
  `vinogradovTwistSum`, `vinogradovTwistSum_def`, `mem_Ioc_floor_two_mul_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_12168

open Finset CircleMethod
open scoped ArithmeticFunction

/-- Vinogradov's exponential twist sum of the von Mangoldt function over the dyadic interval
$(x, 2x]$:
$$S(k, x, \theta) := \sum_{x < n \le 2x} \Lambda(n)\,e(k \alpha n^\theta),$$
where $\alpha \in \mathbb{R}$ is the fixed frequency parameter, $k \in \mathbb{N}$ and
$x \in \mathbb{R}$ are the main parameters, $\theta \in \mathbb{R}$ is the exponent, $\Lambda$ is
`ArithmeticFunction.vonMangoldt`, and $e(z) = e^{2\pi i z}$ is `CircleMethod.stdExp`. -/
noncomputable def vinogradovTwistSum (α : ℝ) (k : ℕ) (x θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
    (Λ n : ℂ) * stdExp ((k : ℝ) * α * (n : ℝ) ^ θ)

/-- Definitional expansion of `vinogradovTwistSum`. -/
theorem vinogradovTwistSum_def (α : ℝ) (k : ℕ) (x θ : ℝ) :
    vinogradovTwistSum α k x θ =
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊,
        (Λ n : ℂ) * stdExp ((k : ℝ) * α * (n : ℝ) ^ θ) := by
  rfl

/-- For every $x \ge 0$ and $n \in \mathbb{N}$, membership in `Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊` is
equivalent to the real inequality $x < n \le 2x$. -/
theorem mem_Ioc_floor_two_mul_iff {x : ℝ} (hx : 0 ≤ x) {n : ℕ} :
    n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ 2 * x := by
  rw [Finset.mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith)]

private lemma psi_two_mul_sub_psi_eq_sum {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi (2 * x) - Chebyshev.psi x =
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊, Λ n := by
  have hle : ⌊x⌋₊ ≤ ⌊2 * x⌋₊ := Nat.floor_mono (by linarith)
  simp only [Chebyshev.psi]
  have hunion : Finset.Ioc 0 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊ = Finset.Ioc 0 ⌊2 * x⌋₊ :=
    Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle
  have hdisj : Disjoint (Finset.Ioc 0 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊) :=
    Finset.Ioc_disjoint_Ioc_of_le le_rfl
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]

/-- For $x \le 0$, the dyadic summation range $(\lfloor x \rfloor_+, \lfloor 2x \rfloor_+]$ is
empty and `vinogradovTwistSum` vanishes. -/
theorem vinogradovTwistSum_of_nonpos (α : ℝ) (k : ℕ) {x : ℝ} (hx : x ≤ 0) (θ : ℝ) :
    vinogradovTwistSum α k x θ = 0 := by
  rw [vinogradovTwistSum_def, Nat.floor_of_nonpos hx, Nat.floor_of_nonpos (by linarith)]
  simp

/-- At frequency $\alpha = 0$ and $x \ge 0$, the exponential twist trivializes and
$S(k, x, \theta) = \psi(2x) - \psi(x)$. -/
@[simp]
theorem vinogradovTwistSum_zero_alpha (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    vinogradovTwistSum 0 k x θ = ((Chebyshev.psi (2 * x) - Chebyshev.psi x : ℝ) : ℂ) := by
  rw [vinogradovTwistSum_def, psi_two_mul_sub_psi_eq_sum hx, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

/-- At $k = 0$ and $x \ge 0$, the exponential twist trivializes and
$S(0, x, \theta) = \psi(2x) - \psi(x)$. -/
@[simp]
theorem vinogradovTwistSum_zero_k (α : ℝ) {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    vinogradovTwistSum α 0 x θ = ((Chebyshev.psi (2 * x) - Chebyshev.psi x : ℝ) : ℂ) := by
  rw [vinogradovTwistSum_def, psi_two_mul_sub_psi_eq_sum hx, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp

/-- Triangle-inequality bound $\|S(k, x, \theta)\| \le \psi(2x) - \psi(x)$ for $x \ge 0$. -/
theorem norm_vinogradovTwistSum_le_psi_sub (α : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    ‖vinogradovTwistSum α k x θ‖ ≤ Chebyshev.psi (2 * x) - Chebyshev.psi x := by
  rw [vinogradovTwistSum_def, psi_two_mul_sub_psi_eq_sum hx]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- Coarse triangle-inequality bound $\|S(k, x, \theta)\| \le \psi(2x)$ for $x \ge 0$. -/
theorem norm_vinogradovTwistSum_le_psi_two_mul (α : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (θ : ℝ) :
    ‖vinogradovTwistSum α k x θ‖ ≤ Chebyshev.psi (2 * x) := by
  refine (norm_vinogradovTwistSum_le_psi_sub α k hx θ).trans ?_
  linarith [Chebyshev.psi_nonneg x]

/-- Explicit two-term evaluation of $S(k, 2, \theta)$ over $n \in \{3, 4\}$. -/
theorem vinogradovTwistSum_two (α : ℝ) (k : ℕ) (θ : ℝ) :
    vinogradovTwistSum α k 2 θ =
      (Real.log 3 : ℂ) * stdExp ((k : ℝ) * α * (3 : ℝ) ^ θ) +
      (Real.log 2 : ℂ) * stdExp ((k : ℝ) * α * (4 : ℝ) ^ θ) := by
  rw [vinogradovTwistSum_def]
  have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hfl4 : ⌊(2 : ℝ) * 2⌋₊ = 4 := by norm_num
  have hIoc : Finset.Ioc 2 4 = {3, 4} := by decide
  rw [hfl2, hfl4, hIoc, Finset.sum_pair (by decide)]
  have hΛ3 : Λ 3 = Real.log 3 := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  have hΛ4 : Λ 4 = Real.log 2 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  rw [hΛ3, hΛ4]
  norm_num

/-- Uniform nonvanishing lower bound $\|S(k, 2, \theta)\| \ge \log(3/2)$ at $x = 2$. -/
theorem log_three_halves_le_norm_vinogradovTwistSum_two (α : ℝ) (k : ℕ) (θ : ℝ) :
    Real.log (3 / 2) ≤ ‖vinogradovTwistSum α k 2 θ‖ := by
  rw [vinogradovTwistSum_two]
  set u : ℂ := (Real.log 3 : ℂ) * stdExp ((k : ℝ) * α * (3 : ℝ) ^ θ)
  set v : ℂ := (Real.log 2 : ℂ) * stdExp ((k : ℝ) * α * (4 : ℝ) ^ θ)
  have hu : ‖u‖ = Real.log 3 := by
    dsimp only [u]
    rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
  have hv : ‖v‖ = Real.log 2 := by
    dsimp only [v]
    rw [norm_mul, norm_stdExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by norm_num))]
  have htri : ‖u‖ - ‖v‖ ≤ ‖u + v‖ := by
    have h := norm_sub_le (u + v) v
    rw [add_sub_cancel_right] at h
    linarith
  have hlog : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  linarith

/-- At $x = 2$, $S(k, 2, \theta)$ is nonzero for all $\alpha, k, \theta$. -/
theorem vinogradovTwistSum_two_ne_zero (α : ℝ) (k : ℕ) (θ : ℝ) :
    vinogradovTwistSum α k 2 θ ≠ 0 := by
  intro h0
  have hle := log_three_halves_le_norm_vinogradovTwistSum_two α k θ
  rw [h0, norm_zero] at hle
  have hpos : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  linarith

end Papers.arxiv_2203_12168
