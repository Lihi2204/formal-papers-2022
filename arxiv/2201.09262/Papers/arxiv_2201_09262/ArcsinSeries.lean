module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Lai, Cezar Lupu, Derek Orr, "Elementary
   proofs of Zagier’s formula for multiple zeta values and its odd variant", arXiv:2201.09262,
   https://arxiv.org/abs/2201.09262, DOI: https://doi.org/10.1090/proc/17128. Original paper
   copyright (c) 2022, 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2201_09262.ArcsinHarmonics

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Taylor Series of Even and Odd Integer Powers of Arcsine

This module formalizes the Taylor series expansions of all positive even and odd integer powers of
$\arcsin x$ on the closed interval $[-1, 1]$, expressing their coefficients in terms of central
binomial coefficients and the finite truncated multiple harmonic sums defined in
`Papers.arxiv_2201_09262.ArcsinHarmonics`.

## Main declarations

* **Taylor series of even and odd integer powers of `Real.arcsin` on `[-1, 1]`**:
  - `Papers.arxiv_2201_09262.hasSum_arcsin_pow_two_mul_div_factorial`,
    `Papers.arxiv_2201_09262.arcsin_pow_two_mul_div_factorial`,
    `Papers.arxiv_2201_09262.hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial`,
    `Papers.arxiv_2201_09262.two_mul_arcsin_pow_two_mul_add_two_div_factorial`,
    `Papers.arxiv_2201_09262.hasSum_arcsin_pow_two_mul_add_one_div_factorial`,
    `Papers.arxiv_2201_09262.arcsin_pow_two_mul_add_one_div_factorial`.
* **Divided-by-`x` power series expansions for nonzero arguments and `(0, 1]`**:
  - `Papers.arxiv_2201_09262.hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul`,
    `Papers.arxiv_2201_09262.two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul`,
    `Papers.arxiv_2201_09262.two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul_of_mem_Ioc`,
    `Papers.arxiv_2201_09262.hasSum_arcsin_pow_two_mul_add_one_div_factorial_mul`,
    `Papers.arxiv_2201_09262.arcsin_pow_two_mul_add_one_div_factorial_mul`,
    `Papers.arxiv_2201_09262.arcsin_pow_two_mul_add_one_div_factorial_mul_of_mem_Ioc`.

## Source correspondence

Corresponds to `main.tex`:
* `\label{Equation_Taylor_arcsin_even_powers}` (lines 284–286):
  `Papers.arxiv_2201_09262.hasSum_arcsin_pow_two_mul_div_factorial`,
  `Papers.arxiv_2201_09262.arcsin_pow_two_mul_div_factorial`.
* `\label{Equation_Taylor_arcsin_even_powers_a}` (lines 357–359, 372–375):
  `Papers.arxiv_2201_09262.hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial`,
  `Papers.arxiv_2201_09262.two_mul_arcsin_pow_two_mul_add_two_div_factorial`,
  `Papers.arxiv_2201_09262.hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul`,
  `Papers.arxiv_2201_09262.two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul`,
  `Papers.arxiv_2201_09262.two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul_of_mem_Ioc`.
* `\label{Equation_Taylor_arcsin_odd_powers}` (lines 446–448, 525, 536–538):
  `Papers.arxiv_2201_09262.hasSum_arcsin_pow_two_mul_add_one_div_factorial`,
  `Papers.arxiv_2201_09262.arcsin_pow_two_mul_add_one_div_factorial`,
  `Papers.arxiv_2201_09262.hasSum_arcsin_pow_two_mul_add_one_div_factorial_mul`,
  `Papers.arxiv_2201_09262.arcsin_pow_two_mul_add_one_div_factorial_mul`,
  `Papers.arxiv_2201_09262.arcsin_pow_two_mul_add_one_div_factorial_mul_of_mem_Ioc`.
-/

public section

namespace Papers.arxiv_2201_09262

section TaylorSeriesProofs

open Filter Real Set
open scoped Topology

private lemma summable_cubic_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℝ) :
    Summable fun n : ℕ ↦ M * ((n : ℝ) + 1) ^ 3 * r ^ n := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr0]
  have h := (((summable_pow_mul_geometric_of_norm_lt_one 3 hr).add
    ((summable_pow_mul_geometric_of_norm_lt_one 2 hr).mul_left 3)).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).mul_left 3)).add
    (summable_pow_mul_geometric_of_norm_lt_one 0 hr)
  exact (h.mul_left M).congr fun n ↦ by ring

private lemma summable_quad_even_add {d : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ n, |d n| ≤ C * ((n : ℝ) + 1) ^ 2) (q : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    Summable fun n : ℕ ↦ d n * x ^ (2 * n + q) := by
  have hx2_lt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
  refine Summable.of_norm_bounded
    (summable_cubic_mul_geom (sq_nonneg x) hx2_lt (C * |x| ^ q)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_add, pow_mul, ← abs_pow x 2,
    abs_of_nonneg (sq_nonneg x)]
  have hn_le : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
    have hn0 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact pow_le_pow_right₀ hn0 (by omega)
  calc
    |d n| * ((x ^ 2) ^ n * |x| ^ q)
      ≤ (C * ((n : ℝ) + 1) ^ 2) * ((x ^ 2) ^ n * |x| ^ q) :=
        mul_le_mul_of_nonneg_right (hd n) (by positivity)
    _ ≤ (C * ((n : ℝ) + 1) ^ 3) * ((x ^ 2) ^ n * |x| ^ q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le hC) (by positivity)
    _ = C * |x| ^ q * ((n : ℝ) + 1) ^ 3 * (x ^ 2) ^ n := by ring

private lemma hasDerivAt_tsum_even_add {d : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ n, |d n| ≤ C * ((n : ℝ) + 1) ^ 2) {q : ℕ} (hq : 1 ≤ q) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun z ↦ ∑' n : ℕ, d n * z ^ (2 * n + q))
      (∑' n : ℕ, ((2 * n + q : ℕ) : ℝ) * d n * x ^ (2 * n + q - 1)) x := by
  have hx_abs : |x| < 1 := abs_lt.mpr hx
  set ρ : ℝ := (|x| + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
  have hx_mem : x ∈ Ioo (-ρ) ρ := abs_lt.mp (by dsimp [ρ]; linarith)
  have h0_mem : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith, hρ_pos⟩
  have hρ2_lt : ρ ^ 2 < 1 := by nlinarith
  set M : ℝ := (2 + (q : ℝ)) * C
  have hu : Summable fun n : ℕ ↦ M * ((n : ℝ) + 1) ^ 3 * (ρ ^ 2) ^ n :=
    summable_cubic_mul_geom (sq_nonneg ρ) hρ2_lt M
  have hg_deriv : ∀ n : ℕ, ∀ y ∈ Ioo (-ρ) ρ,
      HasDerivAt (fun z ↦ d n * z ^ (2 * n + q))
        (((2 * n + q : ℕ) : ℝ) * d n * y ^ (2 * n + q - 1)) y := by
    intro n y _
    refine ((hasDerivAt_pow (2 * n + q) y).const_mul (d n)).congr_deriv ?_
    ring
  have hg_bound : ∀ n : ℕ, ∀ y ∈ Ioo (-ρ) ρ,
      ‖((2 * n + q : ℕ) : ℝ) * d n * y ^ (2 * n + q - 1)‖ ≤
        M * ((n : ℝ) + 1) ^ 3 * (ρ ^ 2) ^ n := by
    intro n y hy
    have hy_abs : |y| ≤ ρ := (abs_lt.mpr hy).le
    have hypow : |y| ^ (2 * n + q - 1) ≤ (ρ ^ 2) ^ n := by
      calc
        |y| ^ (2 * n + q - 1) ≤ ρ ^ (2 * n + q - 1) :=
          pow_le_pow_left₀ (abs_nonneg y) hy_abs _
        _ ≤ ρ ^ (2 * n) :=
          pow_le_pow_of_le_one hρ_pos.le hρ_lt.le (by omega)
        _ = (ρ ^ 2) ^ n := by rw [pow_mul]
    have hcoef : ((2 * n + q : ℕ) : ℝ) * |d n| ≤ M * ((n : ℝ) + 1) ^ 3 := by
      have h2nq : ((2 * n + q : ℕ) : ℝ) ≤ (2 + (q : ℝ)) * ((n : ℝ) + 1) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) q]
      calc
        ((2 * n + q : ℕ) : ℝ) * |d n|
          ≤ ((2 + (q : ℝ)) * ((n : ℝ) + 1)) * (C * ((n : ℝ) + 1) ^ 2) :=
            mul_le_mul h2nq (hd n) (abs_nonneg _) (by positivity)
        _ = M * ((n : ℝ) + 1) ^ 3 := by dsimp [M]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (2 * n + q))]
    exact mul_le_mul hcoef hypow (by positivity) (by dsimp [M]; positivity)
  have hg0 : Summable fun n : ℕ ↦ d n * (0 : ℝ) ^ (2 * n + q) := by
    have hzero : (fun n : ℕ ↦ d n * (0 : ℝ) ^ (2 * n + q)) = fun _ ↦ 0 := by
      ext n
      rw [zero_pow (by omega), mul_zero]
    rw [hzero]
    exact summable_zero
  exact hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg_bound h0_mem hg0 hx_mem

private lemma hasDerivAt_sqrt_one_sub_sq_mul {F' : ℝ → ℝ} {dF' x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hF' : HasDerivAt F' dF' x) :
    HasDerivAt (fun y ↦ √(1 - y ^ 2) * F' y)
      (((1 - x ^ 2) * dF' - x * F' x) / √(1 - x ^ 2)) x := by
  have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsqrt_pos : 0 < √(1 - x ^ 2) := sqrt_pos.mpr h1x2
  have hquad : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
    refine ((hasDerivAt_pow 2 x).const_sub 1).congr_deriv ?_
    ring
  have hsqrt_deriv : HasDerivAt (fun y : ℝ ↦ √(1 - y ^ 2)) (-x / √(1 - x ^ 2)) x := by
    refine (hquad.sqrt h1x2.ne').congr_deriv ?_
    field_simp [hsqrt_pos.ne']
  refine (hsqrt_deriv.mul hF').congr_deriv ?_
  have hsq : √(1 - x ^ 2) * √(1 - x ^ 2) = 1 - x ^ 2 := mul_self_sqrt h1x2.le
  field_simp [hsqrt_pos.ne']
  linear_combination dF' * hsq

private lemma eqOn_Ioo_of_sqrt_one_sub_sq_deriv {F G F' G' h : ℝ → ℝ}
    (hFG0 : F 0 = G 0) (hF'G'0 : F' 0 = G' 0)
    (hF : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt F (F' x) x)
    (hG : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt G (G' x) x)
    (hΦ : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y ↦ √(1 - y ^ 2) * F' y) (h x) x)
    (hΨ : ∀ x ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun y ↦ √(1 - y ^ 2) * G' y) (h x) x) :
    EqOn F G (Ioo (-1 : ℝ) 1) := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
  have hΦΨ_eq : EqOn (fun y ↦ √(1 - y ^ 2) * F' y) (fun y ↦ √(1 - y ^ 2) * G' y)
      (Ioo (-1 : ℝ) 1) := by
    refine isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun x hx ↦ (hΦ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hΨ x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by rw [(hΦ x hx).deriv, (hΨ x hx).deriv])
      h0 ?_
    rw [hF'G'0]
  have hF'G'_eq : EqOn F' G' (Ioo (-1 : ℝ) 1) := by
    intro x hx
    have hsqrt_pos : 0 < √(1 - x ^ 2) := sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
    exact mul_left_cancel₀ hsqrt_pos.ne' (hΦΨ_eq hx)
  exact isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
    (fun x hx ↦ (hF x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hG x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hF x hx).deriv, (hG x hx).deriv, hF'G'_eq hx])
    h0 hFG0

private noncomputable def scaledArcsinPow (c : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (c * arcsin x) ^ m / m.factorial

private lemma scaledArcsinPow_zero (c x : ℝ) : scaledArcsinPow c 0 x = 1 := by
  simp [scaledArcsinPow]

private lemma scaledArcsinPow_eval_zero (c : ℝ) (m : ℕ) :
    scaledArcsinPow c (m + 1) 0 = 0 := by
  simp [scaledArcsinPow]

private lemma hasDerivAt_scaledArcsinPow (c : ℝ) (m : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (scaledArcsinPow c (m + 1)) (c * scaledArcsinPow c m x / √(1 - x ^ 2)) x := by
  have harc : HasDerivAt (fun y ↦ c * arcsin y) (c * (1 / √(1 - x ^ 2))) x :=
    (hasDerivAt_arcsin hx.1.ne' hx.2.ne).const_mul c
  refine ((harc.pow (m + 1)).div_const (((m + 1).factorial : ℝ))).congr_deriv ?_
  rw [scaledArcsinPow, Nat.factorial_succ]
  have hm_ne : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  push_cast
  field_simp [hm_ne, hfac_ne]

private lemma hasDerivAt_sqrt_mul_scaledArcsinPow_deriv (c : ℝ) (m : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y ↦ √(1 - y ^ 2) * (c * scaledArcsinPow c (m + 1) y / √(1 - y ^ 2)))
      (c ^ 2 * scaledArcsinPow c m x / √(1 - x ^ 2)) x := by
  have hev : (fun y ↦ √(1 - y ^ 2) * (c * scaledArcsinPow c (m + 1) y / √(1 - y ^ 2))) =ᶠ[𝓝 x]
      fun y ↦ c * scaledArcsinPow c (m + 1) y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hsqrt_ne : √(1 - y ^ 2) ≠ 0 := (sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne'
    exact mul_div_cancel₀ _ hsqrt_ne
  refine ((hasDerivAt_scaledArcsinPow c m hx).const_mul c).congr_of_eventuallyEq hev
    |>.congr_deriv ?_
  ring

private noncomputable def evenSeries (a : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, evenArcsinCoeff a n * x ^ (2 * n + 2)

private noncomputable def evenSeriesDeriv (a : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n * x ^ (2 * n + 1)

private noncomputable def evenSeriesDeriv2 (a : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n) * x ^ (2 * n)

private lemma evenArcsinCoeff_le_two_pow_succ (a n : ℕ) :
    evenArcsinCoeff a n ≤ (2 : ℝ) ^ (a + 1) := by
  have h1 : 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num)
  calc
    evenArcsinCoeff a n ≤ (2 : ℝ) ^ (a + 1) * (1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)) :=
      evenArcsinCoeff_le_rpow a n
    _ ≤ (2 : ℝ) ^ (a + 1) * 1 :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg zero_le_two _)
    _ = (2 : ℝ) ^ (a + 1) := mul_one _

private lemma evenArcsinCoeff_quad_bound (a n : ℕ) :
    |evenArcsinCoeff a n| ≤ (2 : ℝ) ^ (a + 1) * ((n : ℝ) + 1) ^ 2 := by
  rw [abs_of_nonneg (evenArcsinCoeff_nonneg a n)]
  have hn_sq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    evenArcsinCoeff a n ≤ (2 : ℝ) ^ (a + 1) := evenArcsinCoeff_le_two_pow_succ a n
    _ = (2 : ℝ) ^ (a + 1) * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ (a + 1) * ((n : ℝ) + 1) ^ 2 :=
      mul_le_mul_of_nonneg_left hn_sq (pow_nonneg zero_le_two _)

private lemma evenArcsinCoeff_deriv_quad_bound (a n : ℕ) :
    |((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n| ≤ (2 : ℝ) ^ (a + 2) * ((n : ℝ) + 1) ^ 2 := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (evenArcsinCoeff_nonneg a n)]
  have hn : ((2 * n + 2 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    ((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n
      ≤ (2 * ((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (a + 1) :=
        mul_le_mul hn (evenArcsinCoeff_le_two_pow_succ a n)
          (evenArcsinCoeff_nonneg a n) (by positivity)
    _ = (2 : ℝ) ^ (a + 2) * ((n : ℝ) + 1) ^ 2 := by rw [pow_succ]; ring

private lemma evenArcsinCoeff_deriv2_quad_bound (a n : ℕ) :
    |((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n)| ≤
      (2 : ℝ) ^ (a + 3) * ((n : ℝ) + 1) ^ 2 := by
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (evenArcsinCoeff_nonneg a n)]
  have hn : ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ 2 := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n)
      = (((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ)) * evenArcsinCoeff a n := by ring
    _ ≤ (4 * ((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (a + 1) :=
        mul_le_mul hn (evenArcsinCoeff_le_two_pow_succ a n)
          (evenArcsinCoeff_nonneg a n) (by positivity)
    _ = (2 : ℝ) ^ (a + 3) * ((n : ℝ) + 1) ^ 2 := by
        rw [show a + 3 = a + 1 + 2 by omega, pow_add]
        ring

private lemma hasDerivAt_evenSeries (a : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (evenSeries a) (evenSeriesDeriv a x) x :=
  hasDerivAt_tsum_even_add (pow_nonneg zero_le_two _) (evenArcsinCoeff_quad_bound a) (by omega) hx

private lemma hasDerivAt_evenSeriesDeriv (a : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (evenSeriesDeriv a) (evenSeriesDeriv2 a x) x :=
  hasDerivAt_tsum_even_add (pow_nonneg zero_le_two _)
    (evenArcsinCoeff_deriv_quad_bound a) (by omega) hx

private lemma evenArcsinCoeff_recurrence_step (a n : ℕ) :
    ((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) * evenArcsinCoeff a (n + 1) -
      ((2 * n + 2 : ℕ) : ℝ) ^ 2 * evenArcsinCoeff a n =
      4 / centralBinomHalf (n + 1) *
        (evenArcsinHarmonic a (n + 2) - evenArcsinHarmonic a (n + 1)) := by
  rw [evenArcsinCoeff_eq_centralBinomHalf, evenArcsinCoeff_eq_centralBinomHalf]
  have hc1 : centralBinomHalf (n + 1) ≠ 0 := (centralBinomHalf_pos (n + 1)).ne'
  have hc2 : centralBinomHalf (n + 2) ≠ 0 := (centralBinomHalf_pos (n + 2)).ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hn2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  have hrec := two_mul_succ_mul_centralBinomHalf_succ (n + 1)
  have hratio : ((2 * n + 3 : ℕ) : ℝ) / centralBinomHalf (n + 2) =
      ((2 * n + 4 : ℕ) : ℝ) / centralBinomHalf (n + 1) := by
    rw [div_eq_div_iff hc2 hc1]
    push_cast at hrec ⊢
    linarith
  rw [show (n + 1 + 1 : ℕ) = n + 2 by omega]
  have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  have h1 : ((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) *
      (evenArcsinHarmonic a (n + 2) / (((n : ℝ) + 2) ^ 2 * centralBinomHalf (n + 2))) =
      4 / centralBinomHalf (n + 1) * evenArcsinHarmonic a (n + 2) := by
    calc
      ((2 * n + 4 : ℕ) : ℝ) * ((2 * n + 3 : ℕ) : ℝ) *
          (evenArcsinHarmonic a (n + 2) / (((n : ℝ) + 2) ^ 2 * centralBinomHalf (n + 2)))
        = (((2 * n + 4 : ℕ) : ℝ) / ((n : ℝ) + 2) ^ 2) *
            (((2 * n + 3 : ℕ) : ℝ) / centralBinomHalf (n + 2)) *
            evenArcsinHarmonic a (n + 2) := by
          field_simp [hc2, hn2]
      _ = (((2 * n + 4 : ℕ) : ℝ) / ((n : ℝ) + 2) ^ 2) *
            (((2 * n + 4 : ℕ) : ℝ) / centralBinomHalf (n + 1)) *
            evenArcsinHarmonic a (n + 2) := by rw [hratio]
      _ = 4 / centralBinomHalf (n + 1) * evenArcsinHarmonic a (n + 2) := by
          push_cast
          field_simp [hc1, hn2]
          ring
  have h2 : ((2 * n + 2 : ℕ) : ℝ) ^ 2 *
      (evenArcsinHarmonic a (n + 1) / (((n : ℝ) + 1) ^ 2 * centralBinomHalf (n + 1))) =
      4 / centralBinomHalf (n + 1) * evenArcsinHarmonic a (n + 1) := by
    push_cast
    field_simp [hc1, hn1]
    ring
  rw [h1, h2]
  ring

private lemma evenSeries_ode (a : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2) * evenSeriesDeriv2 a x - x * evenSeriesDeriv a x =
      2 * evenArcsinCoeff a 0 +
        ∑' n : ℕ, (4 / centralBinomHalf (n + 1) *
          (evenArcsinHarmonic a (n + 2) - evenArcsinHarmonic a (n + 1))) * x ^ (2 * n + 2) := by
  set f2 : ℕ → ℝ := fun n ↦
    ((2 * n + 1 : ℕ) : ℝ) * (((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n) * x ^ (2 * n)
  have hf2 : Summable f2 :=
    (summable_quad_even_add (pow_nonneg zero_le_two _)
      (evenArcsinCoeff_deriv2_quad_bound a) 0 hx).congr fun n ↦ by dsimp [f2]
  have hf1 : Summable fun n : ℕ ↦
      ((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n * x ^ (2 * n + 1) :=
    summable_quad_even_add (pow_nonneg zero_le_two _) (evenArcsinCoeff_deriv_quad_bound a) 1 hx
  have hf2_shift : Summable fun n : ℕ ↦ f2 (n + 1) := (summable_nat_add_iff 1).mpr hf2
  have hsplit : evenSeriesDeriv2 a x = 2 * evenArcsinCoeff a 0 + ∑' n : ℕ, f2 (n + 1) := by
    rw [evenSeriesDeriv2, hf2.tsum_eq_zero_add]
    congr 1
    dsimp [f2]
    norm_num
  have hsub_sum : Summable fun n : ℕ ↦ x ^ 2 * f2 n +
      x * (((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n * x ^ (2 * n + 1)) :=
    (hf2.mul_left (x ^ 2)).add (hf1.mul_left x)
  have hcomb : x ^ 2 * evenSeriesDeriv2 a x + x * evenSeriesDeriv a x =
      ∑' n : ℕ, (x ^ 2 * f2 n +
        x * (((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n * x ^ (2 * n + 1))) := by
    rw [evenSeriesDeriv2, evenSeriesDeriv, ← tsum_mul_left, ← tsum_mul_left,
      ← (hf2.mul_left (x ^ 2)).tsum_add (hf1.mul_left x)]
  calc
    (1 - x ^ 2) * evenSeriesDeriv2 a x - x * evenSeriesDeriv a x
      = evenSeriesDeriv2 a x - (x ^ 2 * evenSeriesDeriv2 a x + x * evenSeriesDeriv a x) := by ring
    _ = 2 * evenArcsinCoeff a 0 + (∑' n : ℕ, f2 (n + 1) -
        ∑' n : ℕ, (x ^ 2 * f2 n +
          x * (((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n * x ^ (2 * n + 1)))) := by
        rw [hcomb, hsplit]
        ring
    _ = 2 * evenArcsinCoeff a 0 + ∑' n : ℕ, (f2 (n + 1) -
        (x ^ 2 * f2 n + x * (((2 * n + 2 : ℕ) : ℝ) * evenArcsinCoeff a n * x ^ (2 * n + 1)))) := by
        rw [← hf2_shift.tsum_sub hsub_sum]
    _ = 2 * evenArcsinCoeff a 0 +
        ∑' n : ℕ, (4 / centralBinomHalf (n + 1) *
          (evenArcsinHarmonic a (n + 2) - evenArcsinHarmonic a (n + 1))) * x ^ (2 * n + 2) := by
        congr 1
        refine tsum_congr fun n ↦ ?_
        have hstep := evenArcsinCoeff_recurrence_step a n
        dsimp [f2]
        rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega,
          show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
          show 2 * (n + 1) = 2 * n + 2 by omega]
        have hxpow : x ^ 2 * x ^ (2 * n) = x ^ (2 * n + 2) := by rw [← pow_add, add_comm]
        have hxpow1 : x * x ^ (2 * n + 1) = x ^ (2 * n + 2) := (pow_succ' x (2 * n + 1)).symm
        push_cast at hstep ⊢
        linear_combination (x ^ (2 * n + 2)) * hstep -
          (2 * (n : ℝ) + 1) * (2 * (n : ℝ) + 2) * evenArcsinCoeff a n * hxpow -
          (2 * (n : ℝ) + 2) * evenArcsinCoeff a n * hxpow1

private lemma evenSeries_eval_zero (a : ℕ) : evenSeries a 0 = 0 := by
  simp [evenSeries]

private lemma evenSeriesDeriv_eval_zero (a : ℕ) : evenSeriesDeriv a 0 = 0 := by
  simp [evenSeriesDeriv]

private lemma evenSeries_eq_on_Ioo (a : ℕ) :
    EqOn (evenSeries a) (scaledArcsinPow 2 (2 * a + 2)) (Ioo (-1 : ℝ) 1) := by
  induction a with
  | zero =>
    refine eqOn_Ioo_of_sqrt_one_sub_sq_deriv
      (by rw [evenSeries_eval_zero, scaledArcsinPow_eval_zero])
      (by simp [evenSeriesDeriv_eval_zero, scaledArcsinPow_eval_zero])
      (fun x hx ↦ hasDerivAt_evenSeries 0 hx)
      (fun x hx ↦ hasDerivAt_scaledArcsinPow 2 1 hx)
      (h := fun x ↦ 4 / √(1 - x ^ 2))
      (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · refine (hasDerivAt_sqrt_one_sub_sq_mul hx (hasDerivAt_evenSeriesDeriv 0 hx)).congr_deriv ?_
      rw [evenSeries_ode 0 hx]
      have hc0 : evenArcsinCoeff 0 0 = 2 := by
        rw [evenArcsinCoeff_eq_centralBinomHalf, evenArcsinHarmonic_zero, centralBinomHalf_one]
        norm_num
      have htsum0 : (∑' n : ℕ, (4 / centralBinomHalf (n + 1) *
          (evenArcsinHarmonic 0 (n + 2) - evenArcsinHarmonic 0 (n + 1))) *
            x ^ (2 * n + 2)) = 0 := by
        simp [evenArcsinHarmonic_zero]
      rw [hc0, htsum0]
      ring
    · refine (hasDerivAt_sqrt_mul_scaledArcsinPow_deriv 2 0 hx).congr_deriv ?_
      rw [scaledArcsinPow_zero]
      ring
  | succ a ih =>
    refine eqOn_Ioo_of_sqrt_one_sub_sq_deriv
      (by rw [evenSeries_eval_zero, scaledArcsinPow_eval_zero])
      (by simp [evenSeriesDeriv_eval_zero, scaledArcsinPow_eval_zero])
      (fun x hx ↦ hasDerivAt_evenSeries (a + 1) hx)
      (fun x hx ↦ hasDerivAt_scaledArcsinPow 2 (2 * a + 3) hx)
      (h := fun x ↦ 4 * scaledArcsinPow 2 (2 * a + 2) x / √(1 - x ^ 2))
      (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · refine (hasDerivAt_sqrt_one_sub_sq_mul hx
        (hasDerivAt_evenSeriesDeriv (a + 1) hx)).congr_deriv ?_
      rw [evenSeries_ode (a + 1) hx]
      have hc0 : evenArcsinCoeff (a + 1) 0 = 0 := by
        rw [evenArcsinCoeff_eq_centralBinomHalf, evenArcsinHarmonic_succ_one, zero_div]
      have htsum : (∑' n : ℕ, (4 / centralBinomHalf (n + 1) *
          (evenArcsinHarmonic (a + 1) (n + 2) - evenArcsinHarmonic (a + 1) (n + 1))) *
            x ^ (2 * n + 2)) = 4 * evenSeries a x := by
        rw [evenSeries, ← tsum_mul_left]
        refine tsum_congr fun n ↦ ?_
        have hrec := evenArcsinHarmonic_succ_succ a (n := n + 1) (by omega)
        have hdiff : evenArcsinHarmonic (a + 1) (n + 2) - evenArcsinHarmonic (a + 1) (n + 1) =
            (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * evenArcsinHarmonic a (n + 1) := by linarith
        have hc1 : centralBinomHalf (n + 1) ≠ 0 := (centralBinomHalf_pos (n + 1)).ne'
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [hdiff, evenArcsinCoeff_eq_centralBinomHalf]
        push_cast
        field_simp [hc1, hn1]
      rw [hc0, htsum, ih hx]
      ring
    · refine (hasDerivAt_sqrt_mul_scaledArcsinPow_deriv 2 (2 * a + 2) hx).congr_deriv ?_
      ring

private lemma continuousOn_evenSeries (a : ℕ) :
    ContinuousOn (evenSeries a) (Icc (-1 : ℝ) 1) := by
  refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow _)).continuousOn)
    (summable_evenArcsinHarmonic_coeff a) fun n x hx ↦ ?_
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hxpow : |x ^ (2 * n + 2)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg x) hx_abs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (evenArcsinCoeff_nonneg a n)]
  calc
    evenArcsinCoeff a n * |x ^ (2 * n + 2)| ≤ evenArcsinCoeff a n * 1 :=
      mul_le_mul_of_nonneg_left hxpow (evenArcsinCoeff_nonneg a n)
    _ = (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
          evenArcsinHarmonic a (n + 1) := by rw [mul_one, evenArcsinCoeff_def]

private lemma evenSeries_eq_on_Icc (a : ℕ) :
    EqOn (evenSeries a) (scaledArcsinPow 2 (2 * a + 2)) (Icc (-1 : ℝ) 1) := by
  have hcont_rhs : ContinuousOn (scaledArcsinPow 2 (2 * a + 2)) (Icc (-1 : ℝ) 1) :=
    (((continuous_const.mul continuous_arcsin).pow _).div_const _).continuousOn
  exact (evenSeries_eq_on_Ioo a).of_subset_closure (continuousOn_evenSeries a) hcont_rhs
    Ioo_subset_Icc_self (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)).symm.subset

private noncomputable def oddSeries (r : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, oddArcsinCoeff r n * x ^ (2 * n + 1)

private noncomputable def oddSeriesDeriv (r : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ) * oddArcsinCoeff r n * x ^ (2 * n)

private noncomputable def oddSeriesDeriv2 (r : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((2 * n + 2 : ℕ) : ℝ) *
    (centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) * x ^ (2 * n + 1)

private lemma mul_oddArcsinCoeff_eq (r n : ℕ) :
    ((2 * n + 1 : ℕ) : ℝ) * oddArcsinCoeff r n = centralBinomHalf n * oddArcsinHarmonic r n := by
  rw [oddArcsinCoeff_eq_centralBinomHalf]
  have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hne]

private lemma oddArcsinCoeff_quad_bound (r n : ℕ) :
    |oddArcsinCoeff r n| ≤ (2 : ℝ) ^ r * ((n : ℝ) + 1) ^ 2 := by
  rw [abs_of_nonneg (oddArcsinCoeff_nonneg r n)]
  have h1 : 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have hle1 : 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by norm_num))
        (by positivity)
    exact hle1.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  exact (oddArcsinCoeff_le_rpow r n).trans
    (mul_le_mul_of_nonneg_left h1 (pow_nonneg zero_le_two _))

private lemma cbinom_mul_oddHarm_le_two_pow (r m : ℕ) :
    centralBinomHalf m * oddArcsinHarmonic r m ≤ (2 : ℝ) ^ r := by
  simpa using mul_le_mul (centralBinomHalf_le_one m) (oddArcsinHarmonic_le_two_pow r m)
    (oddArcsinHarmonic_nonneg r m) zero_le_one

private lemma cbinom_oddHarm_quad_bound (r n : ℕ) :
    |centralBinomHalf n * oddArcsinHarmonic r n| ≤ (2 : ℝ) ^ r * ((n : ℝ) + 1) ^ 2 := by
  rw [abs_mul, abs_of_pos (centralBinomHalf_pos n), abs_of_nonneg (oddArcsinHarmonic_nonneg r n)]
  exact (cbinom_mul_oddHarm_le_two_pow r n).trans (le_mul_of_one_le_right
    (pow_nonneg zero_le_two _) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))

private lemma cbinom_succ_oddHarm_quad_bound (r n : ℕ) :
    |centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)| ≤
      (2 : ℝ) ^ r * ((n : ℝ) + 1) ^ 2 := by
  rw [abs_mul, abs_of_pos (centralBinomHalf_pos (n + 1)),
    abs_of_nonneg (oddArcsinHarmonic_nonneg r (n + 1))]
  exact (cbinom_mul_oddHarm_le_two_pow r (n + 1)).trans (le_mul_of_one_le_right
    (pow_nonneg zero_le_two _) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))

private lemma oddSeriesDeriv2_quad_bound (r n : ℕ) :
    |((2 * n + 2 : ℕ) : ℝ) * (centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1))| ≤
      (2 : ℝ) ^ (r + 1) * ((n : ℝ) + 1) ^ 2 := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
    abs_of_pos (centralBinomHalf_pos (n + 1)), abs_of_nonneg (oddArcsinHarmonic_nonneg r (n + 1))]
  have hn : ((2 * n + 2 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hc0 : 0 ≤ centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1) :=
    mul_nonneg (centralBinomHalf_pos (n + 1)).le (oddArcsinHarmonic_nonneg r (n + 1))
  calc
    ((2 * n + 2 : ℕ) : ℝ) * (centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1))
      ≤ (2 * ((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ r :=
        mul_le_mul hn (cbinom_mul_oddHarm_le_two_pow r (n + 1)) hc0 (by positivity)
    _ = (2 : ℝ) ^ (r + 1) * ((n : ℝ) + 1) ^ 2 := by rw [pow_succ]; ring

private lemma hasDerivAt_oddSeries (r : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (oddSeries r) (oddSeriesDeriv r x) x :=
  hasDerivAt_tsum_even_add (pow_nonneg zero_le_two _) (oddArcsinCoeff_quad_bound r) (by omega) hx

private lemma oddSeriesDeriv_eq_split (r : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    oddSeriesDeriv r x = oddArcsinHarmonic r 0 +
      ∑' n : ℕ, (centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) * x ^ (2 * n + 2) := by
  have hsum : Summable fun n : ℕ ↦
      (centralBinomHalf n * oddArcsinHarmonic r n) * x ^ (2 * n) :=
    (summable_quad_even_add (pow_nonneg zero_le_two _) (cbinom_oddHarm_quad_bound r) 0 hx).congr
      fun n ↦ by ring
  have hcongr : oddSeriesDeriv r x =
      ∑' n : ℕ, (centralBinomHalf n * oddArcsinHarmonic r n) * x ^ (2 * n) := by
    rw [oddSeriesDeriv]
    exact tsum_congr fun n ↦ by rw [mul_oddArcsinCoeff_eq]
  rw [hcongr, hsum.tsum_eq_zero_add]
  congr 1
  simp [centralBinomHalf_zero]

private lemma hasDerivAt_oddSeriesDeriv (r : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (oddSeriesDeriv r) (oddSeriesDeriv2 r x) x := by
  have hev : oddSeriesDeriv r =ᶠ[𝓝 x] fun y ↦ oddArcsinHarmonic r 0 +
      ∑' n : ℕ, (centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) * y ^ (2 * n + 2) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact oddSeriesDeriv_eq_split r hy
  have hd := hasDerivAt_tsum_even_add (pow_nonneg zero_le_two _)
    (cbinom_succ_oddHarm_quad_bound r) (q := 2) (by omega) hx
  exact (hd.const_add (oddArcsinHarmonic r 0)).congr_of_eventuallyEq hev

private lemma oddSeries_ode (r : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (1 - x ^ 2) * oddSeriesDeriv2 r x - x * oddSeriesDeriv r x =
      ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n *
        (oddArcsinHarmonic r (n + 1) - oddArcsinHarmonic r n) * x ^ (2 * n + 1) := by
  set g2 : ℕ → ℝ := fun n ↦
    ((2 * n + 2 : ℕ) : ℝ) * (centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) *
      x ^ (2 * n + 1)
  have hg2 : Summable g2 :=
    summable_quad_even_add (pow_nonneg zero_le_two _) (oddSeriesDeriv2_quad_bound r) 1 hx
  have hg1_tail : Summable fun n : ℕ ↦
      (centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) * x ^ (2 * n + 2) :=
    summable_quad_even_add (pow_nonneg zero_le_two _) (cbinom_succ_oddHarm_quad_bound r) 2 hx
  set hseq : ℕ → ℝ := fun n ↦
    ((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n * oddArcsinHarmonic r n * x ^ (2 * n + 1)
  have hhseq_bound : ∀ n : ℕ,
      |((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n * oddArcsinHarmonic r n| ≤
        (2 : ℝ) ^ (r + 1) * ((n : ℝ) + 1) ^ 2 := by
    intro n
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (centralBinomHalf_pos n),
      abs_of_nonneg (oddArcsinHarmonic_nonneg r n)]
    have hn : ((2 * n + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hc0 : 0 ≤ centralBinomHalf n * oddArcsinHarmonic r n :=
      mul_nonneg (centralBinomHalf_pos n).le (oddArcsinHarmonic_nonneg r n)
    calc
      ((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n * oddArcsinHarmonic r n
        = ((2 * n + 1 : ℕ) : ℝ) * (centralBinomHalf n * oddArcsinHarmonic r n) := by ring
      _ ≤ (2 * ((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ r :=
          mul_le_mul hn (cbinom_mul_oddHarm_le_two_pow r n) hc0 (by positivity)
      _ = (2 : ℝ) ^ (r + 1) * ((n : ℝ) + 1) ^ 2 := by rw [pow_succ]; ring
  have hhseq : Summable hseq :=
    summable_quad_even_add (pow_nonneg zero_le_two _) hhseq_bound 1 hx
  have hcomb : x ^ 2 * oddSeriesDeriv2 r x + x * oddSeriesDeriv r x = ∑' n : ℕ, hseq n := by
    have htsum1 : x ^ 2 * oddSeriesDeriv2 r x = ∑' n : ℕ, x ^ 2 * g2 n := by
      rw [oddSeriesDeriv2, ← tsum_mul_left]
    have htsum2 : x * oddSeriesDeriv r x = x * oddArcsinHarmonic r 0 +
        ∑' n : ℕ, x * ((centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) *
          x ^ (2 * n + 2)) := by
      rw [oddSeriesDeriv_eq_split r hx, mul_add, ← tsum_mul_left]
    calc
      x ^ 2 * oddSeriesDeriv2 r x + x * oddSeriesDeriv r x
        = x * oddArcsinHarmonic r 0 +
            ((∑' n : ℕ, x ^ 2 * g2 n) +
              ∑' n : ℕ, x * ((centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) *
                x ^ (2 * n + 2))) := by
          rw [htsum1, htsum2]
          ring
      _ = x * oddArcsinHarmonic r 0 +
            ∑' n : ℕ, (x ^ 2 * g2 n +
              x * ((centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) *
                x ^ (2 * n + 2))) := by
          rw [← (hg2.mul_left (x ^ 2)).tsum_add (hg1_tail.mul_left x)]
      _ = ∑' n : ℕ, hseq n := by
          rw [hhseq.tsum_eq_zero_add]
          congr 1
          · dsimp [hseq]
            rw [Nat.cast_one, centralBinomHalf_zero]
            ring
          · refine tsum_congr fun n ↦ ?_
            dsimp [g2, hseq]
            rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
            have hxpow1 : x ^ 2 * x ^ (2 * n + 1) = x ^ (2 * n + 3) := by
              rw [← pow_add, show 2 + (2 * n + 1) = 2 * n + 3 by omega]
            have hxpow2 : x * x ^ (2 * n + 2) = x ^ (2 * n + 3) := (pow_succ' x (2 * n + 2)).symm
            push_cast
            linear_combination
              -((2 * (n : ℝ) + 2) * centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) *
                hxpow1 -
              (centralBinomHalf (n + 1) * oddArcsinHarmonic r (n + 1)) * hxpow2
  have hg2_eq : oddSeriesDeriv2 r x =
      ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n *
        oddArcsinHarmonic r (n + 1) * x ^ (2 * n + 1) := by
    rw [oddSeriesDeriv2]
    refine tsum_congr fun n ↦ ?_
    have hrec := two_mul_succ_mul_centralBinomHalf_succ n
    push_cast at hrec ⊢
    linear_combination oddArcsinHarmonic r (n + 1) * x ^ (2 * n + 1) * hrec
  have hg2_rew : Summable fun n : ℕ ↦
      ((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n *
        oddArcsinHarmonic r (n + 1) * x ^ (2 * n + 1) := by
    refine hg2.congr fun n ↦ ?_
    dsimp [g2]
    have hrec := two_mul_succ_mul_centralBinomHalf_succ n
    push_cast at hrec ⊢
    linear_combination oddArcsinHarmonic r (n + 1) * x ^ (2 * n + 1) * hrec
  calc
    (1 - x ^ 2) * oddSeriesDeriv2 r x - x * oddSeriesDeriv r x
      = oddSeriesDeriv2 r x - (x ^ 2 * oddSeriesDeriv2 r x + x * oddSeriesDeriv r x) := by ring
    _ = (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n *
          oddArcsinHarmonic r (n + 1) * x ^ (2 * n + 1)) - ∑' n : ℕ, hseq n := by
        rw [hcomb, hg2_eq]
    _ = ∑' n : ℕ, (((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n *
          oddArcsinHarmonic r (n + 1) * x ^ (2 * n + 1) - hseq n) :=
        (hg2_rew.tsum_sub hhseq).symm
    _ = ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n *
          (oddArcsinHarmonic r (n + 1) - oddArcsinHarmonic r n) * x ^ (2 * n + 1) := by
        refine tsum_congr fun n ↦ ?_
        dsimp [hseq]
        ring

private lemma oddSeries_eval_zero (r : ℕ) : oddSeries r 0 = 0 := by
  simp [oddSeries]

private lemma oddSeriesDeriv_eval_zero (r : ℕ) : oddSeriesDeriv r 0 = oddArcsinHarmonic r 0 := by
  rw [oddSeriesDeriv_eq_split r (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)]
  simp

private lemma oddSeries_eq_on_Ioo (r : ℕ) :
    EqOn (oddSeries r) (scaledArcsinPow 1 (2 * r + 1)) (Ioo (-1 : ℝ) 1) := by
  induction r with
  | zero =>
    refine eqOn_Ioo_of_sqrt_one_sub_sq_deriv
      (by rw [oddSeries_eval_zero, scaledArcsinPow_eval_zero])
      (by simp [oddSeriesDeriv_eval_zero, scaledArcsinPow_zero])
      (fun x hx ↦ hasDerivAt_oddSeries 0 hx)
      (fun x hx ↦ hasDerivAt_scaledArcsinPow 1 0 hx)
      (h := fun _ ↦ 0)
      (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · refine (hasDerivAt_sqrt_one_sub_sq_mul hx (hasDerivAt_oddSeriesDeriv 0 hx)).congr_deriv ?_
      rw [oddSeries_ode 0 hx]
      simp [oddArcsinHarmonic_zero]
    · have hev : (fun y ↦ √(1 - y ^ 2) * (1 * scaledArcsinPow 1 0 y / √(1 - y ^ 2))) =ᶠ[𝓝 x]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
        rw [scaledArcsinPow_zero, mul_one]
        exact mul_div_cancel₀ _ (sqrt_pos.mpr (by nlinarith [hy.1, hy.2])).ne'
      exact (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
  | succ r ih =>
    refine eqOn_Ioo_of_sqrt_one_sub_sq_deriv
      (by rw [oddSeries_eval_zero, scaledArcsinPow_eval_zero])
      (by simp [oddSeriesDeriv_eval_zero, scaledArcsinPow_eval_zero])
      (fun x hx ↦ hasDerivAt_oddSeries (r + 1) hx)
      (fun x hx ↦ hasDerivAt_scaledArcsinPow 1 (2 * r + 2) hx)
      (h := fun x ↦ scaledArcsinPow 1 (2 * r + 1) x / √(1 - x ^ 2))
      (fun x hx ↦ ?_)
      (fun x hx ↦ ?_)
    · refine (hasDerivAt_sqrt_one_sub_sq_mul hx
        (hasDerivAt_oddSeriesDeriv (r + 1) hx)).congr_deriv ?_
      rw [oddSeries_ode (r + 1) hx]
      have htsum : (∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ) * centralBinomHalf n *
          (oddArcsinHarmonic (r + 1) (n + 1) - oddArcsinHarmonic (r + 1) n) *
            x ^ (2 * n + 1)) = oddSeries r x := by
        rw [oddSeries]
        refine tsum_congr fun n ↦ ?_
        have hdiff : oddArcsinHarmonic (r + 1) (n + 1) - oddArcsinHarmonic (r + 1) n =
            (1 / (2 * (n : ℝ) + 1) ^ 2) * oddArcsinHarmonic r n := by
          linarith [oddArcsinHarmonic_succ_succ r n]
        rw [hdiff, oddArcsinCoeff_eq_centralBinomHalf]
        have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
      rw [htsum, ih hx]
    · refine (hasDerivAt_sqrt_mul_scaledArcsinPow_deriv 1 (2 * r + 1) hx).congr_deriv ?_
      ring

private lemma continuousOn_oddSeries (r : ℕ) :
    ContinuousOn (oddSeries r) (Icc (-1 : ℝ) 1) := by
  refine continuousOn_tsum (fun n ↦ (continuous_const.mul (continuous_pow _)).continuousOn)
    (summable_oddArcsinHarmonic_coeff r) fun n x hx ↦ ?_
  have hx_abs : |x| ≤ 1 := abs_le.mpr hx
  have hxpow : |x ^ (2 * n + 1)| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg x) hx_abs
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (oddArcsinCoeff_nonneg r n)]
  calc
    oddArcsinCoeff r n * |x ^ (2 * n + 1)| ≤ oddArcsinCoeff r n * 1 :=
      mul_le_mul_of_nonneg_left hxpow (oddArcsinCoeff_nonneg r n)
    _ = (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
          oddArcsinHarmonic r n := by rw [mul_one, oddArcsinCoeff_def]

private lemma oddSeries_eq_on_Icc (r : ℕ) :
    EqOn (oddSeries r) (scaledArcsinPow 1 (2 * r + 1)) (Icc (-1 : ℝ) 1) := by
  have hcont_rhs : ContinuousOn (scaledArcsinPow 1 (2 * r + 1)) (Icc (-1 : ℝ) 1) :=
    (((continuous_const.mul continuous_arcsin).pow _).div_const _).continuousOn
  exact (oddSeries_eq_on_Ioo r).of_subset_closure (continuousOn_oddSeries r) hcont_rhs
    Ioo_subset_Icc_self (closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)).symm.subset

/-- `HasSum` form of the Taylor series expansion of $(2 \arcsin x)^{2a + 2} / (2a + 2)!$ on
$[-1, 1]$ for any $a \in \mathbb{N}$. -/
theorem hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial (a : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        x ^ (2 * (n + 1)) * evenArcsinHarmonic a (n + 1))
      ((2 * Real.arcsin x) ^ (2 * a + 2) / (2 * a + 2).factorial) := by
  have hsum := (summable_evenArcsinHarmonic_series a hx).hasSum
  have heq : (∑' n : ℕ,
      (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        x ^ (2 * (n + 1)) * evenArcsinHarmonic a (n + 1)) = evenSeries a x := by
    rw [evenSeries]
    exact tsum_congr fun n ↦ by
      rw [evenArcsinCoeff_def, show 2 * (n + 1) = 2 * n + 2 by omega]
      ring
  rwa [heq, evenSeries_eq_on_Icc a hx, scaledArcsinPow] at hsum

/-- Exact `tsum` Taylor series expansion of $(2 \arcsin x)^{2a + 2} / (2a + 2)!$ on $[-1, 1]$
for any $a \in \mathbb{N}$. -/
theorem two_mul_arcsin_pow_two_mul_add_two_div_factorial (a : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (2 * Real.arcsin x) ^ (2 * a + 2) / (2 * a + 2).factorial =
      ∑' n : ℕ, (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        x ^ (2 * (n + 1)) * evenArcsinHarmonic a (n + 1) :=
  (hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial a hx).tsum_eq.symm

/-- `HasSum` form of the Taylor series expansion of $(\arcsin x)^{2r} / (2r)!$ on $[-1, 1]$ for
every positive integer $r \ge 1$. -/
theorem hasSum_arcsin_pow_two_mul_div_factorial {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦ (1 / (4 : ℝ) ^ r) *
      ((4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        x ^ (2 * (n + 1)) * evenArcsinHarmonic (r - 1) (n + 1)))
      ((Real.arcsin x) ^ (2 * r) / (2 * r).factorial) := by
  have h := (hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial (r - 1) hx).mul_left
    (1 / (4 : ℝ) ^ r)
  rw [show 2 * (r - 1) + 2 = 2 * r by omega] at h
  have hpow : (1 / (4 : ℝ) ^ r) * ((2 * arcsin x) ^ (2 * r) / (2 * r).factorial) =
      (arcsin x) ^ (2 * r) / (2 * r).factorial := by
    rw [mul_pow, show (2 : ℝ) ^ (2 * r) = (4 : ℝ) ^ r by rw [pow_mul]; norm_num]
    have h4 : (4 : ℝ) ^ r ≠ 0 := by positivity
    field_simp [h4]
  rwa [hpow] at h

/-- Exact `tsum` Taylor series expansion of $(\arcsin x)^{2r} / (2r)!$ on $[-1, 1]$ for every
positive integer $r \ge 1$. -/
theorem arcsin_pow_two_mul_div_factorial {r : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (Real.arcsin x) ^ (2 * r) / (2 * r).factorial =
      (1 / (4 : ℝ) ^ r) * ∑' n : ℕ,
        (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
          x ^ (2 * (n + 1)) * evenArcsinHarmonic (r - 1) (n + 1) := by
  rw [← tsum_mul_left]
  exact (hasSum_arcsin_pow_two_mul_div_factorial hr hx).tsum_eq.symm

/-- `HasSum` form of the Taylor series expansion of $(\arcsin x)^{2r + 1} / (2r + 1)!$ on
$[-1, 1]$ for any $r \in \mathbb{N}$. -/
theorem hasSum_arcsin_pow_two_mul_add_one_div_factorial (r : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun n : ℕ ↦
      (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
        x ^ (2 * n + 1) * oddArcsinHarmonic r n)
      ((Real.arcsin x) ^ (2 * r + 1) / (2 * r + 1).factorial) := by
  have hsum := (summable_oddArcsinHarmonic_series r hx).hasSum
  have heq : (∑' n : ℕ, (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
      x ^ (2 * n + 1) * oddArcsinHarmonic r n) = oddSeries r x := by
    rw [oddSeries]
    exact tsum_congr fun n ↦ by rw [oddArcsinCoeff_def]; ring
  rwa [heq, oddSeries_eq_on_Icc r hx, scaledArcsinPow, one_mul] at hsum

/-- Exact `tsum` Taylor series expansion of $(\arcsin x)^{2r + 1} / (2r + 1)!$ on $[-1, 1]$
for any $r \in \mathbb{N}$. -/
theorem arcsin_pow_two_mul_add_one_div_factorial (r : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (Real.arcsin x) ^ (2 * r + 1) / (2 * r + 1).factorial =
      ∑' n : ℕ, (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
        x ^ (2 * n + 1) * oddArcsinHarmonic r n :=
  (hasSum_arcsin_pow_two_mul_add_one_div_factorial r hx).tsum_eq.symm

/-- Divided-by-$x$ `HasSum` expansion of $(2 \arcsin x)^{2a + 2} / ((2a + 2)! \cdot x)$ for
$x \in [-1, 1]$ with $x \ne 0$. -/
theorem hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul (a : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦
      (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        x ^ (2 * n + 1) * evenArcsinHarmonic a (n + 1))
      ((2 * Real.arcsin x) ^ (2 * a + 2) / ((2 * a + 2).factorial * x)) := by
  have h := (hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial a hx).div_const x
  rw [div_div] at h
  refine h.congr_fun fun n ↦ ?_
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
  field_simp [hx0]
  ring

/-- Divided-by-$x$ `tsum` expansion of $(2 \arcsin x)^{2a + 2} / ((2a + 2)! \cdot x)$ for
$x \in [-1, 1]$ with $x \ne 0$. -/
theorem two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul (a : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    (2 * Real.arcsin x) ^ (2 * a + 2) / ((2 * a + 2).factorial * x) =
      ∑' n : ℕ, (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        x ^ (2 * n + 1) * evenArcsinHarmonic a (n + 1) :=
  (hasSum_two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul a hx hx0).tsum_eq.symm

/-- Divided-by-$x$ `tsum` expansion of $(2 \arcsin x)^{2a + 2} / ((2a + 2)! \cdot x)$ on the
half-open unit interval $x \in (0, 1]$. -/
theorem two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul_of_mem_Ioc (a : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (2 * Real.arcsin x) ^ (2 * a + 2) / ((2 * a + 2).factorial * x) =
      ∑' n : ℕ, (4 : ℝ) ^ (n + 1) / (((n + 1 : ℝ) ^ 2) * ((2 * (n + 1)).choose (n + 1) : ℝ)) *
        x ^ (2 * n + 1) * evenArcsinHarmonic a (n + 1) :=
  two_mul_arcsin_pow_two_mul_add_two_div_factorial_mul a ⟨by linarith [hx.1], hx.2⟩ hx.1.ne'

/-- Divided-by-$x$ `HasSum` expansion of $(\arcsin x)^{2r + 1} / ((2r + 1)! \cdot x)$ for
$x \in [-1, 1]$ with $x \ne 0$. -/
theorem hasSum_arcsin_pow_two_mul_add_one_div_factorial_mul (r : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦
      (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
        x ^ (2 * n) * oddArcsinHarmonic r n)
      ((Real.arcsin x) ^ (2 * r + 1) / ((2 * r + 1).factorial * x)) := by
  have h := (hasSum_arcsin_pow_two_mul_add_one_div_factorial r hx).div_const x
  rw [div_div] at h
  refine h.congr_fun fun n ↦ ?_
  rw [pow_succ]
  field_simp [hx0]

/-- Divided-by-$x$ `tsum` expansion of $(\arcsin x)^{2r + 1} / ((2r + 1)! \cdot x)$ for
$x \in [-1, 1]$ with $x \ne 0$. -/
theorem arcsin_pow_two_mul_add_one_div_factorial_mul (r : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hx0 : x ≠ 0) :
    (Real.arcsin x) ^ (2 * r + 1) / ((2 * r + 1).factorial * x) =
      ∑' n : ℕ, (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
        x ^ (2 * n) * oddArcsinHarmonic r n :=
  (hasSum_arcsin_pow_two_mul_add_one_div_factorial_mul r hx hx0).tsum_eq.symm

/-- Divided-by-$x$ `tsum` expansion of $(\arcsin x)^{2r + 1} / ((2r + 1)! \cdot x)$ on the
half-open unit interval $x \in (0, 1]$. -/
theorem arcsin_pow_two_mul_add_one_div_factorial_mul_of_mem_Ioc (r : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (Real.arcsin x) ^ (2 * r + 1) / ((2 * r + 1).factorial * x) =
      ∑' n : ℕ, (((2 * n).choose n : ℝ) / ((2 * (n : ℝ) + 1) * (4 : ℝ) ^ n)) *
        x ^ (2 * n) * oddArcsinHarmonic r n :=
  arcsin_pow_two_mul_add_one_div_factorial_mul r ⟨by linarith [hx.1], hx.2⟩ hx.1.ne'

end TaylorSeriesProofs

end Papers.arxiv_2201_09262
