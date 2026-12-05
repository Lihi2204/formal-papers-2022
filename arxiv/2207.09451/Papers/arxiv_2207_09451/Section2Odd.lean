module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Frontczak, Kalika Prasad, "Balancing
   polynomials, Fibonacci numbers and some new series for $\pi$", arXiv:2207.09451,
   https://arxiv.org/abs/2207.09451. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09451.Balancing
public import Papers.arxiv_2207_09451.ArctanLog
public import Papers.arxiv_2207_09451.Section2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.LinearCombination

/-!
# Section 2 (Part 2): Odd-Index Fibonacci and Lucas Series

Odd-indexed Fibonacci and Lucas arctangent series, quadratic convergence-threshold root analyses,
Castellanos' odd-index Fibonacci series for `\pi / 4`, additional odd-index Fibonacci series for
`\pi / 5`, `\pi / 6`, and `\pi / 12`, divergence counterexamples at `z = L_{2m + 1}` (both
non-summability and non-convergence of partial sums), and repaired convergent specializations at
`z = L_{2m + 2}` and `z = F_{2m + 3}`.

## Main declarations

* `hasSum_fib_odd_mul_odd_div_pow`, `tsum_fib_odd_mul_odd_div_pow`,
  `hasSum_fib_odd_mul_odd_div_pow_real`, `tsum_fib_odd_mul_odd_div_pow_real`,
  `hasSum_lucas_odd_mul_odd_div_pow`, `tsum_lucas_odd_mul_odd_div_pow`,
  `hasSum_lucas_odd_mul_odd_div_pow_real`, `tsum_lucas_odd_mul_odd_div_pow_real`: complex and real
  odd-indexed Fibonacci and Lucas arctangent series for `φ ^ (2m + 1) < ‖z‖` (resp. `< z`).
* `not_summable_fib_odd_mul_odd_div_lucas_odd_pow`,
  `not_summable_lucas_odd_mul_odd_div_lucas_odd_pow`,
  `not_tendsto_fib_odd_mul_odd_div_lucas_odd_pow`,
  `not_tendsto_lucas_odd_mul_odd_div_lucas_odd_pow`,
  `hasSum_fib_odd_mul_odd_div_lucas_succ_pow`, `tsum_fib_odd_mul_odd_div_lucas_succ_pow`,
  `hasSum_lucas_odd_mul_odd_div_lucas_succ_pow`, `tsum_lucas_odd_mul_odd_div_lucas_succ_pow`,
  `hasSum_fib_odd_mul_odd_div_fib_odd_add_two_pow`,
  `tsum_fib_odd_mul_odd_div_fib_odd_add_two_pow`,
  `hasSum_lucas_odd_mul_odd_div_fib_odd_add_two_pow`,
  `tsum_lucas_odd_mul_odd_div_fib_odd_add_two_pow`: divergence counterexamples at
  `z = L_{2m + 1}` and repaired convergent specializations at `z = L_{2m + 2}` and `z = F_{2m + 3}`.
* `roots_fib_odd_arctan_one`, `roots_lucas_odd_arctan_one_zero`,
  `roots_lucas_odd_arctan_one_pos`: quadratic convergence-threshold root bounds for odd-index
  Fibonacci and Lucas arctangent arguments.
* `hasSum_castellanos_odd_fib`, `tsum_castellanos_odd_fib`,
  `hasSum_castellanos_odd_fib_zero`, `tsum_castellanos_odd_fib_zero`,
  `hasSum_castellanos_odd_fib_zero_goldenRatio`, `tsum_castellanos_odd_fib_zero_goldenRatio`:
  Castellanos' odd-index Fibonacci series for `\pi / 4` and its `m = 0` golden-ratio forms.
* `hasSum_pi_div_twelve_fib_odd`, `tsum_pi_div_twelve_fib_odd`,
  `hasSum_pi_div_six_fib_odd`, `tsum_pi_div_six_fib_odd`,
  `hasSum_pi_div_five_fib_odd`, `tsum_pi_div_five_fib_odd`: odd-index Fibonacci series for
  `\pi / 12`, `\pi / 6`, and `\pi / 5`.

## Source correspondence

* `main.tex` (Section 1 `\label{cas}` and Section 2, Subsection 2.2,
  lines 320–386):
  * `\label{mainFib_odd}` and `\label{mainLuc_odd}` — `hasSum_fib_odd_mul_odd_div_pow`,
    `hasSum_lucas_odd_mul_odd_div_pow`, and `_real` forms.
  * Root analyses (`z ^ 2 - √5 * F_{2m + 1} * z - 1 = 0`, `z ^ 2 - L_{2m + 1} * z + 1 = 0`) and
    `\label{cas}` — `roots_fib_odd_arctan_one`, `roots_lucas_odd_arctan_one_zero`,
    `roots_lucas_odd_arctan_one_pos`, `hasSum_castellanos_odd_fib`,
    `hasSum_castellanos_odd_fib_zero`, and `hasSum_castellanos_odd_fib_zero_goldenRatio`.
  * Theorem 6 —
    `hasSum_pi_div_twelve_fib_odd`, `hasSum_pi_div_six_fib_odd`, and
    `hasSum_pi_div_five_fib_odd`.

## Formalization Notes

* In `main.tex` (Subsection 2.2, lines 338–346, Eqs. (26)–(27)),
  the two unlabeled specializations taking `z = L_{2m + 1}` in `\label{mainFib_odd}` and
  `\label{mainLuc_odd}` assert convergence of the alternating odd-index series divided by
  `L_{2m + 1} ^ (2n + 1)` to `1 / √5 * arctan (√5 * F_{4m + 2} / (L_{2m + 1} ^ 2 + 1))` and
  `arctan (L_{2m + 1} ^ 2 / (L_{2m + 1} ^ 2 - 1))`. Because `L_{2m + 1} < φ ^ (2m + 1)` for
  every `m : ℕ` (`lucas_odd_lt_goldenRatio_pow_odd`), `z = L_{2m + 1}` lies strictly inside the
  radius of divergence, so the terms do not tend to `0` and both series neither are summable
  (`not_summable_fib_odd_mul_odd_div_lucas_odd_pow`,
  `not_summable_lucas_odd_mul_odd_div_lucas_odd_pow`) nor have convergent partial sums
  (`not_tendsto_fib_odd_mul_odd_div_lucas_odd_pow`,
  `not_tendsto_lucas_odd_mul_odd_div_lucas_odd_pow`) for any `m : ℕ`; additionally, at `m = 0`
  (`L_1 = 1`) the expression `L_1 ^ 2 - 1` vanishes, and the signs `+ 1` and `- 1` in the
  arctangent denominators are swapped relative to `\label{mainFib_odd}` and `\label{mainLuc_odd}`.
  Replacing `z = L_{2m + 1}` with `z = L_{2m + 2}` or `z = F_{2m + 3}` (both strictly exceeding
  `φ ^ (2m + 1)`) and keeping the respective denominators `z ^ 2 - 1` and `z ^ 2 + 1` restores
  convergence for all `m : ℕ` (`hasSum_fib_odd_mul_odd_div_lucas_succ_pow`,
  `hasSum_lucas_odd_mul_odd_div_lucas_succ_pow`, `hasSum_fib_odd_mul_odd_div_fib_odd_add_two_pow`,
  `hasSum_lucas_odd_mul_odd_div_fib_odd_add_two_pow`).
-/

@[expose] public section

namespace Papers.arxiv_2207_09451

open scoped Real

private lemma sqrt_three_bounds : 1 < √3 ∧ √3 < 2 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

private lemma five_sub_two_sqrt_five_bounds : 0 < 5 - 2 * √5 ∧ 5 - 2 * √5 ≤ 1 := by
  have hlt : 2 * √5 < 5 := by
    have : (2 * √5) ^ 2 < 5 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  have hgt : 2 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-! ### Subsection 2.2: Odd-indexed Fibonacci and Lucas series, Castellanos' series, and
Theorem 6 -/

section OddFibLucas

private lemma two_mul_sqrt_fib_odd_div_six (m : ℕ) :
    2 * √(9 * (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) ^ 2 - 1) = Nat.lucas (2 * m + 1) := by
  have hx := (one_third_lt_sqrt_five_mul_fib_odd_div_six m).le
  have h1 := lambda1_sqrt_five_mul_fib_odd_div_six m
  have h2 : lambda2 (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) = Real.goldenRatio⁻¹ ^ (2 * m + 1) := by
    rw [← lambda1_inv hx, h1, inv_pow]
  have hsub := lambda1_sub_lambda2 (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ))
  rw [h1, h2, ← coe_lucas_eq_goldenRatio_odd m] at hsub; exact hsub.symm

/-- Complex arctangent series with odd-indexed Fibonacci coefficients `F_{(2m + 1)(2n + 1)}`,
valid for all `m : ℕ` and `φ ^ (2m + 1) < ‖z‖`. -/
theorem hasSum_fib_odd_mul_odd_div_pow (m : ℕ) {z : ℂ}
    (hz : Real.goldenRatio ^ (2 * m + 1) < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          ((Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℂ) / z ^ (2 * n + 1)))
      (1 / ↑√5 * Complex.arctan (↑√5 * ↑(Nat.fib (2 * m + 1)) * z / (z ^ 2 - 1))) := by
  have hx := one_third_lt_sqrt_five_mul_fib_odd_div_six m
  have hlam : |lambda1 (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ))| < ‖z‖ := by
    rw [lambda1_sqrt_five_mul_fib_odd_div_six, abs_of_pos (pow_pos Real.goldenRatio_pos _)]
    exact hz
  have hbase := (hasSum_lucasBalancingPoly_odd_div_pow hx hlam).mul_left (2 / (√5 : ℂ))
  have hs5 : (√5 : ℂ) ≠ 0 := by norm_cast; positivity
  have hlim : (2 / (√5 : ℂ)) * ((1 / 2 : ℂ) *
      Complex.arctan (6 * ↑(√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) * z / (z ^ 2 - 1))) =
      1 / ↑√5 * Complex.arctan (↑√5 * ↑(Nat.fib (2 * m + 1)) * z / (z ^ 2 - 1)) := by
    have h6 : (6 : ℂ) * ↑(√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) =
        ↑√5 * ↑(Nat.fib (2 * m + 1)) := by push_cast; ring
    rw [h6]; ring
  rw [hlim] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hev : (((lucasBalancingPoly ℝ (2 * n + 1)).eval
      (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) : ℝ) : ℂ) =
      ↑√5 / 2 * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℂ) := by
    exact_mod_cast eval_sqrt_five_div_six_fib_odd_lucasBalancingPoly m n
  rw [hev]; field_simp [hs5]

/-- `tsum` form of `hasSum_fib_odd_mul_odd_div_pow`. -/
theorem tsum_fib_odd_mul_odd_div_pow (m : ℕ) {z : ℂ}
    (hz : Real.goldenRatio ^ (2 * m + 1) < ‖z‖) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℂ) / z ^ (2 * n + 1)) =
      1 / ↑√5 * Complex.arctan (↑√5 * ↑(Nat.fib (2 * m + 1)) * z / (z ^ 2 - 1)) :=
  (hasSum_fib_odd_mul_odd_div_pow m hz).tsum_eq

/-- Real specialization of `hasSum_fib_odd_mul_odd_div_pow` for `φ ^ (2m + 1) < z`. -/
theorem hasSum_fib_odd_mul_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (2 * m + 1) < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) / z ^ (2 * n + 1)))
      (1 / √5 * Real.arctan (√5 * (Nat.fib (2 * m + 1) : ℝ) * z / (z ^ 2 - 1))) := by
  have hzc : Real.goldenRatio ^ (2 * m + 1) < ‖(z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ((pow_pos Real.goldenRatio_pos _).trans hz)]; exact hz
  refine real_hasSum_of_complex ?_
  have hc := hasSum_fib_odd_mul_odd_div_pow m hzc
  push_cast [Complex.ofReal_arctan] at hc ⊢; exact hc

/-- `tsum` form of `hasSum_fib_odd_mul_odd_div_pow_real`. -/
theorem tsum_fib_odd_mul_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (2 * m + 1) < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) / z ^ (2 * n + 1)) =
      1 / √5 * Real.arctan (√5 * (Nat.fib (2 * m + 1) : ℝ) * z / (z ^ 2 - 1)) :=
  (hasSum_fib_odd_mul_odd_div_pow_real m hz).tsum_eq

/-- Complex arctangent series with odd-indexed Lucas coefficients `L_{(2m + 1)(2n + 1)}`, valid
for all `m : ℕ` and `φ ^ (2m + 1) < ‖z‖`. -/
theorem hasSum_lucas_odd_mul_odd_div_pow (m : ℕ) {z : ℂ}
    (hz : Real.goldenRatio ^ (2 * m + 1) < ‖z‖) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ n / ↑(2 * n + 1) *
          ((Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℂ) / z ^ (2 * n + 1)))
      (Complex.arctan (↑(Nat.lucas (2 * m + 1)) * z / (z ^ 2 + 1))) := by
  have hx := one_third_lt_sqrt_five_mul_fib_odd_div_six m
  have hlam : |lambda1 (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ))| < ‖z‖ := by
    rw [lambda1_sqrt_five_mul_fib_odd_div_six, abs_of_pos (pow_pos Real.goldenRatio_pos _)]
    exact hz
  have hbase := (hasSum_balancingPoly_odd_div_pow hx hlam).mul_left (Nat.lucas (2 * m + 1) : ℂ)
  have hsq : 2 * ↑√(9 * (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) ^ 2 - 1) =
      (Nat.lucas (2 * m + 1) : ℂ) := by exact_mod_cast two_mul_sqrt_fib_odd_div_six m
  have hL_ne : (Nat.lucas (2 * m + 1) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.lucas_pos (2 * m + 1)).ne'
  have hlim : (Nat.lucas (2 * m + 1) : ℂ) *
      (1 / (2 * ↑√(9 * (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) ^ 2 - 1)) *
        Complex.arctan (2 * ↑√(9 * (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) ^ 2 - 1) * z /
          (z ^ 2 + 1))) =
      Complex.arctan (↑(Nat.lucas (2 * m + 1)) * z / (z ^ 2 + 1)) := by
    rw [hsq]; field_simp [hL_ne]
  rw [hlim] at hbase
  refine hbase.congr_fun fun n ↦ ?_
  have hevr : (balancingPoly ℝ (2 * n + 1)).eval (√5 / 6 * (Nat.fib (2 * m + 1) : ℝ)) =
      (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) / Nat.lucas (2 * m + 1) :=
    eval_sqrt_five_div_six_fib_odd_balancingPoly m n
  rw [hevr, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast]
  field_simp [hL_ne]

/-- `tsum` form of `hasSum_lucas_odd_mul_odd_div_pow`. -/
theorem tsum_lucas_odd_mul_odd_div_pow (m : ℕ) {z : ℂ}
    (hz : Real.goldenRatio ^ (2 * m + 1) < ‖z‖) :
    ∑' n : ℕ, (-1 : ℂ) ^ n / ↑(2 * n + 1) *
        ((Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℂ) / z ^ (2 * n + 1)) =
      Complex.arctan (↑(Nat.lucas (2 * m + 1)) * z / (z ^ 2 + 1)) :=
  (hasSum_lucas_odd_mul_odd_div_pow m hz).tsum_eq

/-- Real specialization of `hasSum_lucas_odd_mul_odd_div_pow` for `φ ^ (2m + 1) < z`. -/
theorem hasSum_lucas_odd_mul_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (2 * m + 1) < z) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) / z ^ (2 * n + 1)))
      (Real.arctan ((Nat.lucas (2 * m + 1) : ℝ) * z / (z ^ 2 + 1))) := by
  have hzc : Real.goldenRatio ^ (2 * m + 1) < ‖(z : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ((pow_pos Real.goldenRatio_pos _).trans hz)]; exact hz
  refine real_hasSum_of_complex ?_
  have hc := hasSum_lucas_odd_mul_odd_div_pow m hzc
  push_cast [Complex.ofReal_arctan] at hc ⊢; exact hc

/-- `tsum` form of `hasSum_lucas_odd_mul_odd_div_pow_real`. -/
theorem tsum_lucas_odd_mul_odd_div_pow_real (m : ℕ) {z : ℝ}
    (hz : Real.goldenRatio ^ (2 * m + 1) < z) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) / z ^ (2 * n + 1)) =
      Real.arctan ((Nat.lucas (2 * m + 1) : ℝ) * z / (z ^ 2 + 1)) :=
  (hasSum_lucas_odd_mul_odd_div_pow_real m hz).tsum_eq

private lemma eventually_nat_le_pow_of_one_lt {r : ℝ} (hr : 1 < r) :
    ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ≤ r ^ k := by
  set s := √r
  have hs : 1 < s := Real.lt_sqrt_of_sq_lt (by simpa using hr)
  set ε := s - 1
  have hε : 0 < ε := sub_pos.mpr hs
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / ε ^ 2)
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  have hbern : 1 + (k : ℝ) * ε ≤ s ^ k := by
    simpa [ε] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε) k
  have hsq1 : ((k : ℝ) * ε) ^ 2 ≤ (s ^ k) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsq2 : (s ^ k) ^ 2 = r ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul, Real.sq_sqrt (by linarith)]
  have hk_ge : 1 ≤ (k : ℝ) * ε ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε)).mp (hN.trans (by exact_mod_cast hk))
  have hmul : (k : ℝ) ≤ ((k : ℝ) * ε) ^ 2 := by nlinarith [show (0 : ℝ) ≤ k by positivity]
  linarith

private lemma not_tendsto_zero_odd_div_lucas_odd_of_bound (f : ℕ → ℝ) (m : ℕ) {c : ℝ}
    (hc : 0 < c) (hf_nn : ∀ n, 0 ≤ f n)
    (hbd : ∀ n, c * Real.goldenRatio ^ ((2 * m + 1) * (2 * n + 1)) ≤ f n) :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * f n / (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1))
      Filter.atTop (nhds 0) := by
  intro ht
  have htend : Filter.Tendsto (fun n ↦ |(-1 : ℝ) ^ n / ↑(2 * n + 1) * f n /
      (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1)|) Filter.atTop (nhds 0) := by
    simpa only [abs_zero] using ht.abs
  set r : ℝ := Real.goldenRatio ^ (2 * m + 1) / (Nat.lucas (2 * m + 1) : ℝ)
  have hL_pos : (0 : ℝ) < (Nat.lucas (2 * m + 1) : ℝ) := by
    exact_mod_cast Nat.lucas_pos (2 * m + 1)
  have hr : 1 < r := (one_lt_div hL_pos).mpr (lucas_odd_lt_goldenRatio_pow_odd m)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, ((2 * n + 1 : ℕ) : ℝ) ≤ r ^ (2 * n + 1) :=
    (Filter.tendsto_atTop_atTop.mpr fun b : ℕ ↦ ⟨b, fun a ha ↦ by omega⟩).eventually
      (eventually_nat_le_pow_of_one_lt hr)
  obtain ⟨n, hle, hlt⟩ := (hev2.and (htend.eventually (gt_mem_nhds hc))).exists
  have habs_eq :
      |(-1 : ℝ) ^ n / ↑(2 * n + 1) * f n / (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1)| =
      f n / (((2 * n + 1 : ℕ) : ℝ) * (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1)) := by
    rw [abs_div, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ)),
      abs_of_nonneg (hf_nn n), abs_of_pos (pow_pos hL_pos _)]
    ring
  have hpow_r : r ^ (2 * n + 1) =
      Real.goldenRatio ^ ((2 * m + 1) * (2 * n + 1)) /
        (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1) := by dsimp [r]; rw [div_pow, ← pow_mul]
  have hge : c ≤ f n / (((2 * n + 1 : ℕ) : ℝ) * (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1)) := by
    calc
      c = c * 1 := by ring
      _ ≤ c * (r ^ (2 * n + 1) / ((2 * n + 1 : ℕ) : ℝ)) := by
        gcongr; exact (one_le_div (by positivity)).mpr hle
      _ = (c * Real.goldenRatio ^ ((2 * m + 1) * (2 * n + 1))) /
          (((2 * n + 1 : ℕ) : ℝ) * (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1)) := by
        rw [hpow_r]; ring
      _ ≤ f n / (((2 * n + 1 : ℕ) : ℝ) * (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1)) :=
        div_le_div_of_nonneg_right (hbd n) (by positivity)
  rw [habs_eq] at hlt; linarith

private lemma not_tendsto_partialSum_odd_div_lucas_odd_of_bound (f : ℕ → ℝ) (m : ℕ) {c : ℝ}
    (hc : 0 < c) (hf_nn : ∀ n, 0 ≤ f n)
    (hbd : ∀ n, c * Real.goldenRatio ^ ((2 * m + 1) * (2 * n + 1)) ≤ f n) :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * f n / (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1))
      Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  refine not_tendsto_zero_odd_div_lucas_odd_of_bound f m hc hf_nn hbd ?_
  have hsub := (hL.comp (Filter.tendsto_add_atTop_nat 1)).sub hL
  simpa only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left, sub_self] using
    hsub

private lemma fib_odd_mul_odd_lower_bound (m n : ℕ) :
    (1 / √5) * Real.goldenRatio ^ ((2 * m + 1) * (2 * n + 1)) ≤
      (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) := by
  have hidx : (2 * m + 1) * (2 * n + 1) = 2 * (2 * m * n + m + n) + 1 := by ring
  have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
  have hodd : (-Real.goldenRatio⁻¹) ^ (2 * (2 * m * n + m + n) + 1) =
      -(Real.goldenRatio⁻¹ ^ (2 * (2 * m * n + m + n) + 1)) := by
    rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
  rw [hidx, Real.coe_fib_eq, hpsi, hodd, sub_neg_eq_add, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (pow_nonneg (inv_nonneg.mpr Real.goldenRatio_pos.le) _)) (by positivity)

private lemma lucas_odd_mul_odd_lower_bound (m n : ℕ) :
    (1 - Real.goldenRatio⁻¹ ^ 2) * Real.goldenRatio ^ ((2 * m + 1) * (2 * n + 1)) ≤
      (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) := by
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  set k : ℕ := 2 * m * n + m + n
  rw [show (2 * m + 1) * (2 * n + 1) = 2 * k + 1 by dsimp [k]; ring, coe_lucas_eq_goldenRatio_odd k]
  have hpow_le : Real.goldenRatio⁻¹ ^ (4 * k) ≤ 1 :=
    pow_le_one₀ (inv_nonneg.mpr Real.goldenRatio_pos.le) hinv_lt.le
  have h1 : Real.goldenRatio⁻¹ ^ (2 * k + 1) * Real.goldenRatio ^ (2 * k + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ Real.goldenRatio_pos.ne', one_pow]
  have h2 : Real.goldenRatio⁻¹ ^ (4 * k + 2) =
      Real.goldenRatio⁻¹ ^ 2 * Real.goldenRatio⁻¹ ^ (4 * k) := by rw [← pow_add, add_comm]
  have heq : Real.goldenRatio⁻¹ ^ (2 * k + 1) =
      Real.goldenRatio⁻¹ ^ 2 * Real.goldenRatio ^ (2 * k + 1) * Real.goldenRatio⁻¹ ^ (4 * k) :=
    calc Real.goldenRatio⁻¹ ^ (2 * k + 1)
        = Real.goldenRatio⁻¹ ^ (2 * k + 1) *
            (Real.goldenRatio⁻¹ ^ (2 * k + 1) * Real.goldenRatio ^ (2 * k + 1)) := by
          rw [h1, mul_one]
      _ = Real.goldenRatio⁻¹ ^ (4 * k + 2) * Real.goldenRatio ^ (2 * k + 1) := by
            rw [← mul_assoc, ← pow_add, show 2 * k + 1 + (2 * k + 1) = 4 * k + 2 by ring]
      _ = Real.goldenRatio⁻¹ ^ 2 * Real.goldenRatio ^ (2 * k + 1) *
            Real.goldenRatio⁻¹ ^ (4 * k) := by
            rw [h2, mul_assoc, mul_comm (Real.goldenRatio⁻¹ ^ (4 * k)), ← mul_assoc]
  have hinv_le : Real.goldenRatio⁻¹ ^ (2 * k + 1) ≤
      Real.goldenRatio⁻¹ ^ 2 * Real.goldenRatio ^ (2 * k + 1) :=
    heq ▸ mul_le_of_le_one_right (by positivity) hpow_le
  linarith

private lemma one_sub_goldenRatio_inv_sq_pos : 0 < 1 - Real.goldenRatio⁻¹ ^ 2 := by
  have hinv_lt : Real.goldenRatio⁻¹ < 1 := inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  have : Real.goldenRatio⁻¹ ^ 2 < 1 := by nlinarith [inv_pos.mpr Real.goldenRatio_pos]
  linarith

/-- Divergence counterexample at `z = L_{2m + 1}` for the odd-index Fibonacci series: because
`L_{2m + 1} < φ ^ (2m + 1)`, the terms do not tend to `0` and the series is not summable for any
`m : ℕ`. -/
theorem not_summable_fib_odd_mul_odd_div_lucas_odd_pow (m : ℕ) :
    ¬ Summable
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) /
          (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1)) :=
  fun hs ↦ not_tendsto_zero_odd_div_lucas_odd_of_bound
    (fun n ↦ (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ)) m (c := 1 / √5) (by positivity)
    (fun _ ↦ by positivity) (fib_odd_mul_odd_lower_bound m) hs.tendsto_atTop_zero

/-- Divergence counterexample at `z = L_{2m + 1}` for the odd-index Lucas series: because
`L_{2m + 1} < φ ^ (2m + 1)`, the terms do not tend to `0` and the series is not summable for any
`m : ℕ`. -/
theorem not_summable_lucas_odd_mul_odd_div_lucas_odd_pow (m : ℕ) :
    ¬ Summable
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) /
          (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1)) :=
  fun hs ↦ not_tendsto_zero_odd_div_lucas_odd_of_bound
    (fun n ↦ (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ)) m one_sub_goldenRatio_inv_sq_pos
    (fun _ ↦ by positivity) (lucas_odd_mul_odd_lower_bound m) hs.tendsto_atTop_zero

/-- Strengthened divergence counterexample at `z = L_{2m + 1}` for the odd-index Fibonacci series:
not even the partial sums converge in `ℝ` for any `m : ℕ`. -/
theorem not_tendsto_fib_odd_mul_odd_div_lucas_odd_pow (m : ℕ) :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) /
          (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1))
      Filter.atTop (nhds L) :=
  not_tendsto_partialSum_odd_div_lucas_odd_of_bound
    (fun n ↦ (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ)) m (c := 1 / √5) (by positivity)
    (fun _ ↦ by positivity) (fib_odd_mul_odd_lower_bound m)

/-- Strengthened divergence counterexample at `z = L_{2m + 1}` for the odd-index Lucas series:
not even the partial sums converge in `ℝ` for any `m : ℕ`. -/
theorem not_tendsto_lucas_odd_mul_odd_div_lucas_odd_pow (m : ℕ) :
    ¬ ∃ L : ℝ, Filter.Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) /
          (Nat.lucas (2 * m + 1) : ℝ) ^ (2 * n + 1))
      Filter.atTop (nhds L) :=
  not_tendsto_partialSum_odd_div_lucas_odd_of_bound
    (fun n ↦ (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ)) m one_sub_goldenRatio_inv_sq_pos
    (fun _ ↦ by positivity) (lucas_odd_mul_odd_lower_bound m)

/-- Repaired odd-index Fibonacci specialization at `z = L_{2m + 2} > φ ^ (2m + 1)`. -/
theorem hasSum_fib_odd_mul_odd_div_lucas_succ_pow (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) /
          (Nat.lucas (2 * m + 2) : ℝ) ^ (2 * n + 1))
      (1 / √5 *
        Real.arctan
          (√5 * (Nat.fib (2 * m + 1) : ℝ) * Nat.lucas (2 * m + 2) /
            ((Nat.lucas (2 * m + 2) : ℝ) ^ 2 - 1))) :=
  (hasSum_fib_odd_mul_odd_div_pow_real m (goldenRatio_pow_odd_lt_lucas_succ m)).congr_fun
    fun _ ↦ (mul_div_assoc' _ _ _).symm

/-- `tsum` form of `hasSum_fib_odd_mul_odd_div_lucas_succ_pow`. -/
theorem tsum_fib_odd_mul_odd_div_lucas_succ_pow (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) /
        (Nat.lucas (2 * m + 2) : ℝ) ^ (2 * n + 1) =
      1 / √5 *
        Real.arctan
          (√5 * (Nat.fib (2 * m + 1) : ℝ) * Nat.lucas (2 * m + 2) /
            ((Nat.lucas (2 * m + 2) : ℝ) ^ 2 - 1)) :=
  (hasSum_fib_odd_mul_odd_div_lucas_succ_pow m).tsum_eq

/-- Repaired odd-index Lucas specialization at `z = L_{2m + 2} > φ ^ (2m + 1)`. -/
theorem hasSum_lucas_odd_mul_odd_div_lucas_succ_pow (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) /
          (Nat.lucas (2 * m + 2) : ℝ) ^ (2 * n + 1))
      (Real.arctan
        ((Nat.lucas (2 * m + 1) : ℝ) * Nat.lucas (2 * m + 2) /
          ((Nat.lucas (2 * m + 2) : ℝ) ^ 2 + 1))) :=
  (hasSum_lucas_odd_mul_odd_div_pow_real m (goldenRatio_pow_odd_lt_lucas_succ m)).congr_fun
    fun _ ↦ (mul_div_assoc' _ _ _).symm

/-- `tsum` form of `hasSum_lucas_odd_mul_odd_div_lucas_succ_pow`. -/
theorem tsum_lucas_odd_mul_odd_div_lucas_succ_pow (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) /
        (Nat.lucas (2 * m + 2) : ℝ) ^ (2 * n + 1) =
      Real.arctan
        ((Nat.lucas (2 * m + 1) : ℝ) * Nat.lucas (2 * m + 2) /
          ((Nat.lucas (2 * m + 2) : ℝ) ^ 2 + 1)) :=
  (hasSum_lucas_odd_mul_odd_div_lucas_succ_pow m).tsum_eq

/-- Odd-index Fibonacci specialization at `z = F_{2m + 3} > φ ^ (2m + 1)`. -/
theorem hasSum_fib_odd_mul_odd_div_fib_odd_add_two_pow (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) /
          (Nat.fib (2 * m + 3) : ℝ) ^ (2 * n + 1))
      (1 / √5 *
        Real.arctan
          (√5 * (Nat.fib (2 * m + 1) : ℝ) * Nat.fib (2 * m + 3) /
            ((Nat.fib (2 * m + 3) : ℝ) ^ 2 - 1))) :=
  (hasSum_fib_odd_mul_odd_div_pow_real m (goldenRatio_pow_odd_lt_fib_odd_add_two m)).congr_fun
    fun _ ↦ (mul_div_assoc' _ _ _).symm

/-- `tsum` form of `hasSum_fib_odd_mul_odd_div_fib_odd_add_two_pow`. -/
theorem tsum_fib_odd_mul_odd_div_fib_odd_add_two_pow (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) /
        (Nat.fib (2 * m + 3) : ℝ) ^ (2 * n + 1) =
      1 / √5 *
        Real.arctan
          (√5 * (Nat.fib (2 * m + 1) : ℝ) * Nat.fib (2 * m + 3) /
            ((Nat.fib (2 * m + 3) : ℝ) ^ 2 - 1)) :=
  (hasSum_fib_odd_mul_odd_div_fib_odd_add_two_pow m).tsum_eq

/-- Odd-index Lucas specialization at `z = F_{2m + 3} > φ ^ (2m + 1)`. -/
theorem hasSum_lucas_odd_mul_odd_div_fib_odd_add_two_pow (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) /
          (Nat.fib (2 * m + 3) : ℝ) ^ (2 * n + 1))
      (Real.arctan
        ((Nat.lucas (2 * m + 1) : ℝ) * Nat.fib (2 * m + 3) /
          ((Nat.fib (2 * m + 3) : ℝ) ^ 2 + 1))) :=
  (hasSum_lucas_odd_mul_odd_div_pow_real m (goldenRatio_pow_odd_lt_fib_odd_add_two m)).congr_fun
    fun _ ↦ (mul_div_assoc' _ _ _).symm

/-- `tsum` form of `hasSum_lucas_odd_mul_odd_div_fib_odd_add_two_pow`. -/
theorem tsum_lucas_odd_mul_odd_div_fib_odd_add_two_pow (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.lucas ((2 * m + 1) * (2 * n + 1)) : ℝ) /
        (Nat.fib (2 * m + 3) : ℝ) ^ (2 * n + 1) =
      Real.arctan
        ((Nat.lucas (2 * m + 1) : ℝ) * Nat.fib (2 * m + 3) /
          ((Nat.fib (2 * m + 3) : ℝ) ^ 2 + 1)) :=
  (hasSum_lucas_odd_mul_odd_div_fib_odd_add_two_pow m).tsum_eq

private lemma two_mul_goldenRatio_pow_odd (m : ℕ) :
    2 * Real.goldenRatio ^ (2 * m + 1) =
      √5 * (Nat.fib (2 * m + 1) : ℝ) + (Nat.lucas (2 * m + 1) : ℝ) := by
  have hL := coe_lucas_eq_goldenRatio_odd m
  have hF : √5 * (Nat.fib (2 * m + 1) : ℝ) =
      Real.goldenRatio ^ (2 * m + 1) + Real.goldenRatio⁻¹ ^ (2 * m + 1) := by
    have hpsi : Real.goldenConj = -Real.goldenRatio⁻¹ := by linarith [Real.inv_goldenRatio]
    have hodd : (-Real.goldenRatio⁻¹) ^ (2 * m + 1) = -(Real.goldenRatio⁻¹ ^ (2 * m + 1)) := by
      rw [pow_succ, pow_mul, neg_sq, ← pow_mul, mul_neg, ← pow_succ]
    rw [Real.coe_fib_eq, hpsi, hodd, sub_neg_eq_add]
    have hs5 : √5 ≠ 0 := by positivity
    field_simp
  linarith

private lemma lucas_odd_sq_eq (m : ℕ) :
    (Nat.lucas (2 * m + 1) : ℝ) ^ 2 = 5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 - 4 := by
  have hr : (Nat.lucas (2 * m + 1) : ℝ) ^ 2 - 5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 =
      4 * (-1 : ℝ) ^ (2 * m + 1) := by
    exact_mod_cast Nat.lucas_sq_sub_five_mul_fib_sq (2 * m + 1)
  rw [pow_succ (-1 : ℝ), pow_mul (-1 : ℝ)] at hr; norm_num at hr; linarith

/-- For all `m : ℕ`, the roots of `z ^ 2 - √5 * F_{2m + 1} * z - 1 = 0` satisfy
`z₂ < φ ^ (2m + 1) < z₁`. -/
theorem roots_fib_odd_arctan_one (m : ℕ) :
    let z₁ := (√5 * (Nat.fib (2 * m + 1) : ℝ) + √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4)) / 2
    let z₂ := (√5 * (Nat.fib (2 * m + 1) : ℝ) - √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4)) / 2
    z₁ ^ 2 - √5 * (Nat.fib (2 * m + 1) : ℝ) * z₁ - 1 = 0 ∧
      z₂ ^ 2 - √5 * (Nat.fib (2 * m + 1) : ℝ) * z₂ - 1 = 0 ∧
      z₂ < Real.goldenRatio ^ (2 * m + 1) ∧ Real.goldenRatio ^ (2 * m + 1) < z₁ := by
  intro z₁ z₂
  set F : ℝ := ↑(Nat.fib (2 * m + 1))
  set L : ℝ := ↑(Nat.lucas (2 * m + 1))
  have hsq : √(5 * F ^ 2 + 4) ^ 2 = 5 * F ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnorm : L ^ 2 = 5 * F ^ 2 - 4 := lucas_odd_sq_eq m
  have hL_lt_sqrt : L < √(5 * F ^ 2 + 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ L)]; exact Real.sqrt_lt_sqrt (sq_nonneg L) (by linarith)
  have hF_lt_sqrt : √5 * F < √(5 * F ^ 2 + 4) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ √5 * F)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linear_combination F ^ 2 * hs5)
  have hphi_pos : 0 < Real.goldenRatio ^ (2 * m + 1) := pow_pos Real.goldenRatio_pos _
  have htwo_phi := two_mul_goldenRatio_pow_odd m
  refine ⟨by dsimp [z₁]; linear_combination (hsq - F ^ 2 * hs5) / 4,
    by dsimp [z₂]; linear_combination (hsq - F ^ 2 * hs5) / 4,
    by dsimp [z₂]; linarith, by dsimp [z₁]; linarith⟩

/-- For `m = 0`, `z ^ 2 - L_1 * z + 1 = 0` has no real roots, and every complex root has
modulus `1 < φ`. -/
theorem roots_lucas_odd_arctan_one_zero :
    (∀ x : ℝ, x ^ 2 - (Nat.lucas 1 : ℝ) * x + 1 ≠ 0) ∧
      ∀ z : ℂ, z ^ 2 - (Nat.lucas 1 : ℂ) * z + 1 = 0 → ‖z‖ = 1 ∧ ‖z‖ < Real.goldenRatio := by
  refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Nat.lucas_one, Nat.cast_one, one_mul] at hx; nlinarith
  · rw [Nat.lucas_one, Nat.cast_one, one_mul] at hz
    have hcube : z ^ 3 = -1 := by
      have hfac : z ^ 3 + 1 = (z + 1) * (z ^ 2 - z + 1) := by ring
      rw [hz, mul_zero] at hfac; exact eq_neg_of_add_eq_zero_left hfac
    have hnorm3 : ‖z‖ ^ 3 = 1 := by rw [← norm_pow, hcube, norm_neg, norm_one]
    have hnorm : ‖z‖ = 1 := by nlinarith [norm_nonneg z, sq_nonneg (‖z‖ - 1)]
    exact ⟨hnorm, hnorm ▸ Real.one_lt_goldenRatio⟩

/-- For `1 ≤ m`, both roots of `z ^ 2 - L_{2m + 1} * z + 1 = 0` satisfy
`0 < z₂ < z₁ < φ ^ (2m + 1)`. -/
theorem roots_lucas_odd_arctan_one_pos {m : ℕ} (hm : 1 ≤ m) :
    let z₁ := ((Nat.lucas (2 * m + 1) : ℝ) + √((Nat.lucas (2 * m + 1) : ℝ) ^ 2 - 4)) / 2
    let z₂ := ((Nat.lucas (2 * m + 1) : ℝ) - √((Nat.lucas (2 * m + 1) : ℝ) ^ 2 - 4)) / 2
    z₁ ^ 2 - (Nat.lucas (2 * m + 1) : ℝ) * z₁ + 1 = 0 ∧
      z₂ ^ 2 - (Nat.lucas (2 * m + 1) : ℝ) * z₂ + 1 = 0 ∧
      0 < z₂ ∧ z₂ < z₁ ∧ z₁ < Real.goldenRatio ^ (2 * m + 1) := by
  intro z₁ z₂
  set L : ℝ := ↑(Nat.lucas (2 * m + 1))
  have hL_ge : 4 ≤ L := by
    have h3 : Nat.lucas 3 = 4 := by
      rw [show (3 : ℕ) = 1 + 2 by rfl, Nat.lucas_add_two, Nat.lucas_one, Nat.lucas_two]
    have hL3 : 4 ≤ Nat.lucas (2 * m + 1) := by
      rcases eq_or_lt_of_le hm with rfl | hm1
      · exact h3.symm.le
      · have := Nat.lucas_strictMonoOn (by simp : 3 ∈ Set.Ici 1)
          (by simp : 2 * m + 1 ∈ Set.Ici 1) (by omega); omega
    dsimp [L]; exact_mod_cast hL3
  have hdisc_pos : 0 < L ^ 2 - 4 := by nlinarith
  have hsq : √(L ^ 2 - 4) ^ 2 = L ^ 2 - 4 := Real.sq_sqrt hdisc_pos.le
  have hsqrt_pos : 0 < √(L ^ 2 - 4) := Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_lt_L : √(L ^ 2 - 4) < L := by
    calc √(L ^ 2 - 4) < √(L ^ 2) := Real.sqrt_lt_sqrt hdisc_pos.le (by linarith)
      _ = L := Real.sqrt_sq (by linarith)
  have hL_lt_phi : L < Real.goldenRatio ^ (2 * m + 1) := lucas_odd_lt_goldenRatio_pow_odd m
  refine ⟨by dsimp [z₁]; linear_combination hsq / 4, by dsimp [z₂]; linear_combination hsq / 4,
    by dsimp [z₂]; linarith, by dsimp [z₁, z₂]; linarith, by dsimp [z₁]; linarith⟩

private lemma fib_odd_series_of_eq {t w θ : ℝ} (m : ℕ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hw : w = 2 * t / (√5 * (Nat.fib (2 * m + 1) : ℝ) +
      √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * t ^ 2)))
    (hθ : Real.arctan t = θ) :
    HasSum
      (fun n : ℕ ↦
        √5 * ((-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) *
          w ^ (2 * n + 1)))
      θ := by
  set F : ℝ := ↑(Nat.fib (2 * m + 1))
  set L : ℝ := ↑(Nat.lucas (2 * m + 1))
  set z : ℝ := (√5 * F + √(5 * F ^ 2 + 4 * t ^ 2)) / (2 * t)
  have hF_pos : 0 < F := by dsimp [F]; exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hnorm : L ^ 2 = 5 * F ^ 2 - 4 := lucas_odd_sq_eq m
  have hL_lt_sqrt : L < √(5 * F ^ 2 + 4 * t ^ 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ L)]
    exact Real.sqrt_lt_sqrt (sq_nonneg L) (by nlinarith)
  have htwo_phi := two_mul_goldenRatio_pow_odd m
  have hgz : Real.goldenRatio ^ (2 * m + 1) < z := by
    calc
      Real.goldenRatio ^ (2 * m + 1)
          = (√5 * F + L) / 2 := by linarith
      _ < (√5 * F + √(5 * F ^ 2 + 4 * t ^ 2)) / 2 := by linarith
      _ ≤ (√5 * F + √(5 * F ^ 2 + 4 * t ^ 2)) / (2 * t) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  have hz2m1 : z ^ 2 - 1 ≠ 0 := by
    have hz1 : 1 < z := (one_le_pow₀ Real.one_lt_goldenRatio.le).trans_lt hgz; nlinarith
  have hs5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hquad : t * z ^ 2 - √5 * F * z - t = 0 := by
    have hz_eq : 2 * t * z - √5 * F = √(5 * F ^ 2 + 4 * t ^ 2) := by
      dsimp [z]; field_simp [ht0.ne']; ring
    have hsq_z : (2 * t * z - √5 * F) ^ 2 = 5 * F ^ 2 + 4 * t ^ 2 := by
      rw [hz_eq, Real.sq_sqrt (by positivity)]
    exact (mul_eq_zero.mp (by linear_combination hsq_z - F ^ 2 * hs5 :
      4 * t * (t * z ^ 2 - √5 * F * z - t) = 0)).resolve_left (by positivity)
  have harg : √5 * F * z / (z ^ 2 - 1) = t := by rw [div_eq_iff hz2m1]; linarith
  have hw_eq : w = z⁻¹ := by rw [hw]; dsimp [z]; rw [inv_div]
  have hbase := (hasSum_fib_odd_mul_odd_div_pow_real m hgz).mul_left √5
  have hlim : √5 * (1 / √5 * Real.arctan (√5 * F * z / (z ^ 2 - 1))) = θ := by
    have hs5_ne : √5 ≠ 0 := by positivity
    rw [harg, hθ]; field_simp [hs5_ne]
  rw [hlim] at hbase
  exact hbase.congr_fun fun n ↦ by rw [hw_eq, inv_pow]; ring

/-- Castellanos' series for `π / 4` with odd-indexed Fibonacci coefficients for all `m : ℕ`. -/
theorem hasSum_castellanos_odd_fib (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.fib ((2 * n + 1) * (2 * m + 1)) : ℝ) / (5 : ℝ) ^ n) *
          (2 / ((Nat.fib (2 * m + 1) : ℝ) + √((Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 / 5))) ^
            (2 * n + 1))
      (π / 4) := by
  have h := fib_odd_series_of_eq m zero_lt_one le_rfl rfl Real.arctan_one
  refine h.congr_fun fun n ↦ ?_
  set F : ℝ := ↑(Nat.fib (2 * m + 1))
  have hs5 : √5 ≠ 0 := by positivity
  have hden : √5 * F + √(5 * F ^ 2 + 4 * 1 ^ 2) = √5 * (F + √(F ^ 2 + 4 / 5)) := by
    have hsqrt : √(5 * F ^ 2 + 4 * 1 ^ 2) = √5 * √(F ^ 2 + 4 / 5) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    rw [hsqrt]; ring
  have hfrac : 2 * 1 / (√5 * F + √(5 * F ^ 2 + 4 * 1 ^ 2)) =
      (2 / (F + √(F ^ 2 + 4 / 5))) / √5 := by rw [hden]; field_simp [hs5]
  have hpow5 : (√5 : ℝ) ^ (2 * n + 1) = (5 : ℝ) ^ n * √5 := by
    rw [pow_succ, pow_mul, Real.sq_sqrt (by norm_num)]
  have hpow : (2 * 1 / (√5 * F + √(5 * F ^ 2 + 4 * 1 ^ 2))) ^ (2 * n + 1) =
      (2 / (F + √(F ^ 2 + 4 / 5))) ^ (2 * n + 1) / ((5 : ℝ) ^ n * √5) := by
    rw [hfrac, div_pow, hpow5]
  rw [hpow, mul_comm (2 * n + 1) (2 * m + 1)]; field_simp [hs5]

/-- `tsum` form of `hasSum_castellanos_odd_fib`. -/
theorem tsum_castellanos_odd_fib (m : ℕ) :
    ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib ((2 * n + 1) * (2 * m + 1)) : ℝ) / (5 : ℝ) ^ n) *
        (2 / ((Nat.fib (2 * m + 1) : ℝ) + √((Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 / 5))) ^
          (2 * n + 1) =
      π / 4 :=
  (hasSum_castellanos_odd_fib m).tsum_eq

/-- Castellanos' `m = 0` series:
`√5 ∑ (-1) ^ n / (2n + 1) * F_{2n + 1} * (2 / (3 + √5)) ^ (2n + 1) = π / 4`. -/
theorem hasSum_castellanos_odd_fib_zero :
    HasSum
      (fun n : ℕ ↦
        √5 * ((-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib (2 * n + 1) : ℝ) *
          (2 / (3 + √5)) ^ (2 * n + 1)))
      (π / 4) := by
  have h := fib_odd_series_of_eq (w := 2 / (3 + √5)) 0 zero_lt_one le_rfl ?_ Real.arctan_one
  · exact h.congr_fun fun n ↦ by simp only [Nat.mul_zero, Nat.zero_add, one_mul]
  · simp only [Nat.mul_zero, Nat.zero_add, Nat.fib_one, Nat.cast_one, mul_one, one_pow]
    rw [show (5 : ℝ) + 4 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), add_comm]

/-- `tsum` form of `hasSum_castellanos_odd_fib_zero`. -/
theorem tsum_castellanos_odd_fib_zero :
    √5 * ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib (2 * n + 1) : ℝ) *
        (2 / (3 + √5)) ^ (2 * n + 1) =
      π / 4 := by
  rw [← tsum_mul_left]; exact hasSum_castellanos_odd_fib_zero.tsum_eq

/-- Golden-ratio form of Castellanos' `m = 0` series:
`√5 ∑ (-1) ^ n / (2n + 1) * F_{2n + 1} / φ ^ (4n + 2) = π / 4`. -/
theorem hasSum_castellanos_odd_fib_zero_goldenRatio :
    HasSum
      (fun n : ℕ ↦
        √5 * ((-1 : ℝ) ^ n / ↑(2 * n + 1) *
          ((Nat.fib (2 * n + 1) : ℝ) / Real.goldenRatio ^ (4 * n + 2))))
      (π / 4) := by
  refine hasSum_castellanos_odd_fib_zero.congr_fun fun n ↦ ?_
  have hphi2 : Real.goldenRatio ^ 2 = (3 + √5) / 2 := by
    have hsq := Real.goldenRatio_sq; rw [Real.goldenRatio] at hsq ⊢; linarith
  have hrat : 2 / (3 + √5) = (Real.goldenRatio ^ 2)⁻¹ := by rw [hphi2, inv_div]
  rw [hrat, inv_pow, ← pow_mul, show 2 * (2 * n + 1) = 4 * n + 2 by ring]; ring

/-- `tsum` form of `hasSum_castellanos_odd_fib_zero_goldenRatio`. -/
theorem tsum_castellanos_odd_fib_zero_goldenRatio :
    √5 * ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) *
        ((Nat.fib (2 * n + 1) : ℝ) / Real.goldenRatio ^ (4 * n + 2)) =
      π / 4 := by
  rw [← tsum_mul_left]; exact hasSum_castellanos_odd_fib_zero_goldenRatio.tsum_eq

/-- Series for `π / 12` with odd-indexed Fibonacci coefficients `F_{(2m + 1)(2n + 1)}`. -/
theorem hasSum_pi_div_twelve_fib_odd (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        √5 * ((-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) *
          (2 * (2 - √3) /
            (√5 * (Nat.fib (2 * m + 1) : ℝ) +
              √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2))) ^ (2 * n + 1)))
      (π / 12) :=
  fib_odd_series_of_eq m (by linarith [sqrt_three_bounds.2])
    (by linarith [sqrt_three_bounds.1]) rfl real_arctan_two_sub_sqrt_three

/-- `tsum` form of `hasSum_pi_div_twelve_fib_odd`. -/
theorem tsum_pi_div_twelve_fib_odd (m : ℕ) :
    √5 * ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) *
        (2 * (2 - √3) /
          (√5 * (Nat.fib (2 * m + 1) : ℝ) +
            √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (2 - √3) ^ 2))) ^ (2 * n + 1) =
      π / 12 := by
  rw [← tsum_mul_left]; exact (hasSum_pi_div_twelve_fib_odd m).tsum_eq

/-- Series for `π / 6` with odd-indexed Fibonacci coefficients `F_{(2m + 1)(2n + 1)}`. -/
theorem hasSum_pi_div_six_fib_odd (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        √5 * ((-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) *
          (2 /
            (√15 * (Nat.fib (2 * m + 1) : ℝ) +
              √(15 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4))) ^ (2 * n + 1)))
      (π / 6) := by
  set F : ℝ := ↑(Nat.fib (2 * m + 1))
  refine fib_odd_series_of_eq m (by positivity)
    (inv_le_one_of_one_le₀ sqrt_three_bounds.1.le) ?_ Real.arctan_inv_sqrt_three
  have hs3 : √3 ≠ 0 := by positivity
  have hmul : √3 * (√5 * F + √(5 * F ^ 2 + 4 * (√3)⁻¹ ^ 2)) =
      √15 * F + √(15 * F ^ 2 + 4) := by
    have hs35 : √3 * √5 = √15 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    have hsq : √3 * √(5 * F ^ 2 + 4 * (√3)⁻¹ ^ 2) = √(15 * F ^ 2 + 4) := by
      rw [← Real.sqrt_mul (by norm_num), inv_pow, Real.sq_sqrt (by norm_num)]; congr 1; ring
    linear_combination F * hs35 + hsq
  change 2 / (√15 * F + √(15 * F ^ 2 + 4)) =
    2 * (√3)⁻¹ / (√5 * F + √(5 * F ^ 2 + 4 * (√3)⁻¹ ^ 2))
  rw [div_eq_div_iff (by positivity) (by positivity), ← hmul]
  calc
    2 * (√5 * F + √(5 * F ^ 2 + 4 * (√3)⁻¹ ^ 2))
      = 2 * ((√3)⁻¹ * (√3 * (√5 * F + √(5 * F ^ 2 + 4 * (√3)⁻¹ ^ 2)))) := by
          rw [← mul_assoc (√3)⁻¹, inv_mul_cancel₀ hs3, one_mul]
    _ = 2 * (√3)⁻¹ * (√3 * (√5 * F + √(5 * F ^ 2 + 4 * (√3)⁻¹ ^ 2))) := by ring

/-- `tsum` form of `hasSum_pi_div_six_fib_odd`. -/
theorem tsum_pi_div_six_fib_odd (m : ℕ) :
    √5 * ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) *
        (2 /
          (√15 * (Nat.fib (2 * m + 1) : ℝ) +
            √(15 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4))) ^ (2 * n + 1) =
      π / 6 := by
  rw [← tsum_mul_left]; exact (hasSum_pi_div_six_fib_odd m).tsum_eq

/-- Series for `π / 5` with odd-indexed Fibonacci coefficients `F_{(2m + 1)(2n + 1)}`. -/
theorem hasSum_pi_div_five_fib_odd (m : ℕ) :
    HasSum
      (fun n : ℕ ↦
        √5 * ((-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) *
          (2 * √(5 - 2 * √5) /
            (√5 * (Nat.fib (2 * m + 1) : ℝ) +
              √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (5 - 2 * √5)))) ^ (2 * n + 1)))
      (π / 5) := by
  obtain ⟨h5_pos, h5_le⟩ := five_sub_two_sqrt_five_bounds
  refine fib_odd_series_of_eq m (Real.sqrt_pos.mpr h5_pos) (Real.sqrt_le_one.mpr h5_le) ?_
    real_arctan_sqrt_five_sub_two_sqrt_five
  rw [Real.sq_sqrt h5_pos.le]

/-- `tsum` form of `hasSum_pi_div_five_fib_odd`. -/
theorem tsum_pi_div_five_fib_odd (m : ℕ) :
    √5 * ∑' n : ℕ, (-1 : ℝ) ^ n / ↑(2 * n + 1) * (Nat.fib ((2 * m + 1) * (2 * n + 1)) : ℝ) *
        (2 * √(5 - 2 * √5) /
          (√5 * (Nat.fib (2 * m + 1) : ℝ) +
            √(5 * (Nat.fib (2 * m + 1) : ℝ) ^ 2 + 4 * (5 - 2 * √5)))) ^ (2 * n + 1) =
      π / 5 := by
  rw [← tsum_mul_left]; exact (hasSum_pi_div_five_fib_odd m).tsum_eq

end OddFibLucas

end Papers.arxiv_2207_09451
