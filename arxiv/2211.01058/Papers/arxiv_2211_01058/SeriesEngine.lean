module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Brier, David Naccache, Ofer
   Yifrach-Stav, "A Note on the Ramanujan Machine", arXiv:2211.01058,
   https://arxiv.org/abs/2211.01058. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.ZetaValues
import TauCeti.Analysis.SpecialFunctions.Gamma.GaussSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.TanhSeries

/-!
# Partial-Fraction and Special-Series Summation Engine

This module develops the real-valued infinite-series and special-function summation engine under
standard Lean axioms for evaluating partial-fraction decompositions of rational and
exponential-rational series arising from continued-fraction identities in
`Papers/arxiv-2211.01058/`.

## Main declarations

* **Real Riemann zeta values and shifted / odd-denominator sums**:
  `realZeta`, `realZeta_def`, `summable_inv_nat_add_one_pow`, `hasSum_realZeta`,
  `tsum_inv_nat_add_one_pow`, `riemannZeta_nat_eq_realZeta`, `hasSum_inv_nat_add_pow`,
  `hasSum_inv_nat_add_two_pow`, `hasSum_inv_nat_add_three_pow`,
  `hasSum_inv_two_mul_add_one_pow`, `hasSum_inv_two_mul_add_odd_pow`,
  `hasSum_inv_two_mul_add_three_pow`, `realZeta_two`, `realZeta_four`, `realZeta_six`,
  `realZeta_eight`, `realZeta_ten`, `realZeta_twelve`, `one_lt_realZeta_three`,
  `realZeta_three_lt_two`.
* **Catalan's constant and quarter-shifted square series**:
  `catalanConstant`, `catalanConstant_def`, `summable_catalanTerm`, `hasSum_catalanConstant`,
  `hasSum_inv_four_mul_add_one_sq`, `hasSum_inv_four_mul_add_three_sq`,
  `hasSum_inv_four_mul_add_four_mul_add_one_sq`,
  `hasSum_inv_four_mul_add_four_mul_add_three_sq`,
  `hasSum_inv_four_mul_add_five_sq`, `hasSum_inv_four_mul_add_seven_sq`.
* **Real Gauss digamma series, zero-residue partial fractions, and rational digamma values**:
  `hasSum_real_gaussSeries`, `hasSum_zero_residue_simple_poles`,
  `hasSum_zero_residue_linear_poles`, `hasSum_inv_add_sub_inv_add`,
  `hasSum_sub_succ_of_summable`, `hasSum_half_shift_linear_quad_sub`,
  `real_digamma_add_one_of_pos`, `real_digamma_nat_add_one`, `real_digamma_one_sub`,
  `real_digamma_two_mul`, `real_digamma_one_half`, `real_digamma_three_halves`,
  `real_digamma_one_quarter`, `real_digamma_three_quarters`, `real_digamma_five_quarters`,
  `real_digamma_seven_quarters`, `real_digamma_one_third`, `real_digamma_two_thirds`,
  `real_digamma_four_thirds`, `real_digamma_five_thirds`, `real_digamma_seven_thirds`.
* **Quadratic Mittag-Leffler series (`cot`, `coth`, `tanh`, `tan`)**:
  `hasSum_inv_nat_add_one_sq_sub_sq`, `hasSum_inv_nat_add_sq_sub_sq`,
  `hasSum_inv_nat_add_one_sq_add_sq`, `hasSum_inv_nat_add_sq_add_sq`,
  `hasSum_inv_nat_add_half_sq_add_sq`, `hasSum_inv_nat_add_half_shift_sq_add_sq`,
  `hasSum_inv_nat_add_three_halves_sq_add_sq`, `hasSum_inv_nat_add_half_sq_sub_sq`,
  `hasSum_inv_nat_add_half_shift_sq_sub_sq`, `hasSum_inv_nat_add_three_halves_sq_sub_sq`.
* **Exponential-logarithmic and inverse hyperbolic tangent series**:
  `hasSum_pow_two_mul_add_one_div_artanh`, `hasSum_exp_neg_div_nat_add_one`,
  `hasSum_exp_neg_div_nat_add`, `hasSum_exp_neg_div_nat_add_two`,
  `hasSum_exp_neg_div_two_mul_add_one`, `hasSum_exp_neg_div_two_mul_add_three`,
  `hasSum_exp_neg_div_two_mul_add_five`, `hasSum_exp_neg_div_two_mul_add_odd`.

## Source correspondence

* `main.tex` (Sections 2–4): closed-form series evaluations
  underlying the 50 continued-fraction identities of Section 3 and the parametric identity of
  Section 4.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2211_01058

/-! ### Real Riemann zeta values, shifted & odd-denominator sums, and `ζ(3)` bounds -/

/-- The real value $\zeta(k) = \mathrm{Re}\,\zeta_{\mathbb{C}}(k)$ of the Riemann zeta function at
a natural exponent $k$. For $k \ge 2$, this equals $\sum_{n=0}^{\infty} (n + 1)^{-k}$. -/
noncomputable def realZeta (k : ℕ) : ℝ :=
  (riemannZeta (k : ℂ)).re

/-- Definitional unfolding of `realZeta`. -/
theorem realZeta_def (k : ℕ) : realZeta k = (riemannZeta (k : ℂ)).re := by
  rfl

/-- For every integer exponent $k \ge 2$, the reciprocal power series $\sum_{n=0}^{\infty}
(n + 1)^{-k}$ is summable over $\mathbb{R}$. -/
theorem summable_inv_nat_add_one_pow {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ k) := by
  have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ k) :=
    Real.summable_one_div_nat_pow.mpr (by omega)
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hbase

/-- For $k \ge 2$, the standard $p$-series $\sum_{n=0}^{\infty} (n + 1)^{-k}$ converges to
`realZeta k`. -/
theorem hasSum_realZeta {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ k) (realZeta k) := by
  have hsum := (summable_inv_nat_add_one_pow hk).hasSum
  have hre : 1 < ((k : ℂ)).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]
    exact_mod_cast (by omega : 1 < k)
  have hzeta := zeta_eq_tsum_one_div_nat_add_one_cpow hre
  have hc : HasSum (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) ^ k : ℝ) : ℂ))
      ((∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ k : ℝ) : ℂ) :=
    Complex.hasSum_ofReal.mpr hsum
  have hterm : (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ (k : ℂ)) =
      (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) ^ k : ℝ) : ℂ)) := by
    ext n
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  rw [hterm, hc.tsum_eq] at hzeta
  have hval : realZeta k = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ k := by
    rw [realZeta_def, hzeta, Complex.ofReal_re]
  rwa [hval]

/-- Evaluation of $\sum_{n=0}^{\infty} (n + 1)^{-k}$ as `realZeta k` for $k \ge 2$. -/
theorem tsum_inv_nat_add_one_pow {k : ℕ} (hk : 2 ≤ k) :
    (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ k) = realZeta k :=
  (hasSum_realZeta hk).tsum_eq

/-- For $k \ge 2$, the complex Riemann zeta value $\zeta(k)$ lies on the real axis and equals the
coercion of `realZeta k`. -/
theorem riemannZeta_nat_eq_realZeta {k : ℕ} (hk : 2 ≤ k) :
    riemannZeta (k : ℂ) = (realZeta k : ℂ) := by
  have hre : 1 < ((k : ℂ)).re := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_re]
    exact_mod_cast (by omega : 1 < k)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hc : HasSum (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) ^ k : ℝ) : ℂ)) (realZeta k : ℂ) :=
    Complex.hasSum_ofReal.mpr (hasSum_realZeta hk)
  rw [← hc.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [Complex.cpow_natCast]
  push_cast
  rfl

/-- Shifted integer $p$-series: for $k \ge 2$ and any natural shift $r$,
$\sum_{n=0}^{\infty} (n + r + 1)^{-k} = \zeta(k) - \sum_{j=0}^{r-1} (j + 1)^{-k}$. -/
theorem hasSum_inv_nat_add_pow {k r : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + (r : ℝ) + 1) ^ k)
      (realZeta k - ∑ j ∈ Finset.range r, 1 / ((j : ℝ) + 1) ^ k) := by
  have h := (hasSum_nat_add_iff' r).mpr (hasSum_realZeta hk)
  convert h using 2 with n
  push_cast
  ring

/-- Shifted $p$-series starting at $n + 2$: $\sum_{n=0}^{\infty} (n + 2)^{-k} = \zeta(k) - 1$. -/
theorem hasSum_inv_nat_add_two_pow {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 2) ^ k) (realZeta k - 1) := by
  convert hasSum_inv_nat_add_pow (r := 1) hk using 1
  · ext n; norm_num; ring_nf
  · simp

/-- Shifted $p$-series starting at $n + 3$:
$\sum_{n=0}^{\infty} (n + 3)^{-k} = \zeta(k) - 1 - 2^{-k}$. -/
theorem hasSum_inv_nat_add_three_pow {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 3) ^ k) (realZeta k - 1 - 1 / (2 : ℝ) ^ k) := by
  convert hasSum_inv_nat_add_pow (r := 2) hk using 1
  · ext n; norm_num; ring_nf
  · simp [Finset.sum_range_succ]; ring

/-- Odd-denominator zeta series: for $k \ge 2$,
$\sum_{n=0}^{\infty} (2 n + 1)^{-k} = (1 - 2^{-k}) \zeta(k)$. -/
theorem hasSum_inv_two_mul_add_one_pow {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ k) ((1 - 1 / (2 : ℝ) ^ k) * realZeta k) := by
  let f : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1) ^ k
  have hf : HasSum f (realZeta k) := hasSum_realZeta hk
  have he_sum : Summable (fun n : ℕ ↦ f (2 * n)) :=
    hf.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have he : HasSum (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 1) ^ k) (∑' n : ℕ, f (2 * n)) := by
    convert he_sum.hasSum using 2 with n; simp [f]
  have ho : HasSum (fun n : ℕ ↦ f (2 * n + 1)) (1 / (2 : ℝ) ^ k * realZeta k) := by
    convert hf.mul_left (1 / (2 : ℝ) ^ k) using 2 with n
    simp only [f]
    have h2 : ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * ((n : ℝ) + 1) := by push_cast; ring
    rw [h2, mul_pow]; ring
  have hall : HasSum f ((∑' n : ℕ, f (2 * n)) + 1 / (2 : ℝ) ^ k * realZeta k) := by
    refine HasSum.even_add_odd ?_ ho
    convert he_sum.hasSum using 1
  have huniq := hall.unique hf
  convert he using 1
  linarith

/-- Shifted odd-denominator zeta series: for $k \ge 2$ and any natural shift $r$,
$\sum_{n=0}^{\infty} (2 n + 2 r + 1)^{-k} =
(1 - 2^{-k}) \zeta(k) - \sum_{j=0}^{r-1} (2 j + 1)^{-k}$. -/
theorem hasSum_inv_two_mul_add_odd_pow {k r : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + (2 * (r : ℝ) + 1)) ^ k)
      ((1 - 1 / (2 : ℝ) ^ k) * realZeta k -
        ∑ j ∈ Finset.range r, 1 / (2 * (j : ℝ) + 1) ^ k) := by
  have h := (hasSum_nat_add_iff' r).mpr (hasSum_inv_two_mul_add_one_pow hk)
  convert h using 2 with n
  push_cast
  ring

/-- Odd-denominator zeta series starting at $2 n + 3$:
$\sum_{n=0}^{\infty} (2 n + 3)^{-k} = (1 - 2^{-k}) \zeta(k) - 1$. -/
theorem hasSum_inv_two_mul_add_three_pow {k : ℕ} (hk : 2 ≤ k) :
    HasSum (fun n : ℕ ↦ 1 / (2 * (n : ℝ) + 3) ^ k)
      ((1 - 1 / (2 : ℝ) ^ k) * realZeta k - 1) := by
  convert hasSum_inv_two_mul_add_odd_pow (r := 1) hk using 1
  · ext n; norm_num
  · simp

private theorem bernoulli'_five_eq_zero : bernoulli' 5 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by decide)

private theorem bernoulli'_seven_eq_zero : bernoulli' 7 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨3, rfl⟩ (by decide)

private theorem bernoulli'_nine_eq_zero : bernoulli' 9 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨4, rfl⟩ (by decide)

private theorem bernoulli'_eleven_eq_zero : bernoulli' 11 = 0 :=
  bernoulli'_eq_zero_of_odd ⟨5, rfl⟩ (by decide)

private theorem bernoulli'_six_eq : bernoulli' 6 = 1 / 42 := by
  have h := sum_bernoulli' 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli'_zero,
    bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five_eq_zero,
    mul_zero, add_zero, show Nat.choose 7 0 = 1 by decide, show Nat.choose 7 1 = 7 by decide,
    show Nat.choose 7 2 = 21 by decide, show Nat.choose 7 4 = 35 by decide,
    show Nat.choose 7 6 = 7 by decide] at h
  norm_num at h; linarith

private theorem bernoulli'_eight_eq : bernoulli' 8 = -1 / 30 := by
  have h := sum_bernoulli' 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli'_zero,
    bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five_eq_zero,
    bernoulli'_six_eq, bernoulli'_seven_eq_zero, mul_zero, add_zero,
    show Nat.choose 9 0 = 1 by decide, show Nat.choose 9 1 = 9 by decide,
    show Nat.choose 9 2 = 36 by decide, show Nat.choose 9 4 = 126 by decide,
    show Nat.choose 9 6 = 84 by decide, show Nat.choose 9 8 = 9 by decide] at h
  norm_num at h; linarith

private theorem bernoulli'_ten_eq : bernoulli' 10 = 5 / 66 := by
  have h := sum_bernoulli' 11
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli'_zero,
    bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five_eq_zero,
    bernoulli'_six_eq, bernoulli'_seven_eq_zero, bernoulli'_eight_eq, bernoulli'_nine_eq_zero,
    mul_zero, add_zero, show Nat.choose 11 0 = 1 by decide, show Nat.choose 11 1 = 11 by decide,
    show Nat.choose 11 2 = 55 by decide, show Nat.choose 11 4 = 330 by decide,
    show Nat.choose 11 6 = 462 by decide, show Nat.choose 11 8 = 165 by decide,
    show Nat.choose 11 10 = 11 by decide] at h
  norm_num at h; linarith

private theorem bernoulli'_twelve_eq : bernoulli' 12 = -691 / 2730 := by
  have h := sum_bernoulli' 13
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli'_zero,
    bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five_eq_zero,
    bernoulli'_six_eq, bernoulli'_seven_eq_zero, bernoulli'_eight_eq, bernoulli'_nine_eq_zero,
    bernoulli'_ten_eq, bernoulli'_eleven_eq_zero, mul_zero, add_zero,
    show Nat.choose 13 0 = 1 by decide, show Nat.choose 13 1 = 13 by decide,
    show Nat.choose 13 2 = 78 by decide, show Nat.choose 13 4 = 715 by decide,
    show Nat.choose 13 6 = 1716 by decide, show Nat.choose 13 8 = 1287 by decide,
    show Nat.choose 13 10 = 286 by decide, show Nat.choose 13 12 = 13 by decide] at h
  norm_num at h; linarith

private theorem realZeta_two_mul {m : ℕ} (hm : m ≠ 0) :
    realZeta (2 * m) =
      (-1 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (2 * m - 1) * Real.pi ^ (2 * m) *
        (bernoulli (2 * m) : ℝ) / (Nat.factorial (2 * m) : ℝ) := by
  have hc := riemannZeta_two_mul_nat hm
  have hcast : ((2 * m : ℕ) : ℂ) = 2 * (m : ℂ) := by push_cast; ring
  rw [← hcast, riemannZeta_nat_eq_realZeta (by omega)] at hc
  apply Complex.ofReal_injective
  rw [hc]; push_cast; rfl

/-- Basel evaluation $\zeta(2) = \pi^2 / 6$. -/
@[simp, grind =]
theorem realZeta_two : realZeta 2 = Real.pi ^ 2 / 6 := by
  have h := realZeta_two_mul (m := 1) one_ne_zero
  simp only [Nat.mul_one, bernoulli_eq_bernoulli'_of_ne_one (by decide : (2 : ℕ) ≠ 1),
    bernoulli'_two, show Nat.factorial 2 = 2 by decide] at h
  rw [h]; push_cast; ring

/-- Exact evaluation $\zeta(4) = \pi^4 / 90$. -/
@[simp, grind =]
theorem realZeta_four : realZeta 4 = Real.pi ^ 4 / 90 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, realZeta_two_mul two_ne_zero,
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four,
    show Nat.factorial (2 * 2) = 24 by decide]
  push_cast; ring

/-- Exact evaluation $\zeta(6) = \pi^6 / 945$. -/
@[simp, grind =]
theorem realZeta_six : realZeta 6 = Real.pi ^ 6 / 945 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, realZeta_two_mul (by decide),
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_six_eq,
    show Nat.factorial (2 * 3) = 720 by decide]
  push_cast; ring

/-- Exact evaluation $\zeta(8) = \pi^8 / 9450$. -/
@[simp, grind =]
theorem realZeta_eight : realZeta 8 = Real.pi ^ 8 / 9450 := by
  rw [show (8 : ℕ) = 2 * 4 by rfl, realZeta_two_mul (by decide),
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_eight_eq,
    show Nat.factorial (2 * 4) = 40320 by decide]
  push_cast; ring

/-- Exact evaluation $\zeta(10) = \pi^{10} / 93555$. -/
@[simp, grind =]
theorem realZeta_ten : realZeta 10 = Real.pi ^ 10 / 93555 := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, realZeta_two_mul (by decide),
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_ten_eq,
    show Nat.factorial (2 * 5) = 3628800 by decide]
  push_cast; ring

/-- Exact evaluation $\zeta(12) = 691 \pi^{12} / 638512875$. -/
@[simp, grind =]
theorem realZeta_twelve : realZeta 12 = 691 * Real.pi ^ 12 / 638512875 := by
  rw [show (12 : ℕ) = 2 * 6 by rfl, realZeta_two_mul (by decide),
    bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_twelve_eq,
    show Nat.factorial (2 * 6) = 479001600 by decide]
  push_cast; ring

/-- Strict lower bound $1 < \zeta(3)$. -/
theorem one_lt_realZeta_three : 1 < realZeta 3 := by
  have hs := summable_inv_nat_add_one_pow (k := 3) (by decide)
  rw [← tsum_inv_nat_add_one_pow (by decide)]
  have hle : ∑ n ∈ Finset.range 2, 1 / ((n : ℝ) + 1) ^ 3 ≤
      ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
    hs.sum_le_tsum (Finset.range 2) (fun n _ ↦ by positivity)
  have hval : ∑ n ∈ Finset.range 2, 1 / ((n : ℝ) + 1) ^ 3 = 9 / 8 := by
    simp [Finset.sum_range_succ]; norm_num
  linarith

/-- Strict upper bound $\zeta(3) < 2$. -/
theorem realZeta_three_lt_two : realZeta 3 < 2 := by
  have h3 := hasSum_inv_nat_add_three_pow (k := 3) (by decide)
  have h2 := (hasSum_inv_nat_add_three_pow (k := 2) (by decide)).mul_left (1 / 3)
  have hle : (∑' n : ℕ, 1 / ((n : ℝ) + 3) ^ 3) ≤
      ∑' n : ℕ, 1 / 3 * (1 / ((n : ℝ) + 3) ^ 2) := by
    refine h3.summable.tsum_le_tsum (fun n ↦ ?_) h2.summable
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : ((n : ℝ) + 3) ^ 3 = ((n : ℝ) + 3) * (((n : ℝ) + 3) ^ 2) := by ring
    rw [hpow]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [h3.tsum_eq, h2.tsum_eq, realZeta_two] at hle
  nlinarith [Real.pi_pos, Real.pi_le_four]

/-! ### Catalan's constant and quarter-shift square series -/

/-- Catalan's constant $C = \sum_{n=0}^{\infty} (-1)^n / (2 n + 1)^2$. -/
noncomputable def catalanConstant : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2

/-- Definitional unfolding of `catalanConstant`. -/
theorem catalanConstant_def :
    catalanConstant = ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by
  rfl

/-- Absolute summability of the alternating series defining Catalan's constant. -/
theorem summable_catalanTerm :
    Summable (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) := by
  refine Summable.of_norm ?_
  have hodd := (hasSum_inv_two_mul_add_one_pow (k := 2) (by decide)).summable
  refine hodd.congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_div, abs_neg_one_pow, abs_of_pos hpos]

/-- `HasSum` form of the defining alternating series for `catalanConstant`. -/
theorem hasSum_catalanConstant :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2) catalanConstant := by
  rw [catalanConstant_def]
  exact summable_catalanTerm.hasSum

private theorem summable_inv_four_mul_add_one_sq :
    Summable (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 1) ^ 2) := by
  have hodd := (hasSum_inv_two_mul_add_one_pow (k := 2) (by decide)).summable
  have he := hodd.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  refine he.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; push_cast; ring_nf

private theorem summable_inv_four_mul_add_three_sq :
    Summable (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 3) ^ 2) := by
  have hodd := (hasSum_inv_two_mul_add_one_pow (k := 2) (by decide)).summable
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n + 1) := fun a b h ↦ by dsimp at h; omega
  have ho := hodd.comp_injective hinj
  refine ho.congr fun n ↦ ?_
  dsimp only [Function.comp_apply]; push_cast; ring_nf

private theorem four_mul_sq_pair :
    (∑' n : ℕ, 1 / (4 * (n : ℝ) + 1) ^ 2) + (∑' n : ℕ, 1 / (4 * (n : ℝ) + 3) ^ 2) =
      Real.pi ^ 2 / 8 ∧
    (∑' n : ℕ, 1 / (4 * (n : ℝ) + 1) ^ 2) - (∑' n : ℕ, 1 / (4 * (n : ℝ) + 3) ^ 2) =
      catalanConstant := by
  let g : ℕ → ℝ := fun m ↦ 1 / (2 * (m : ℝ) + 1) ^ 2
  let c : ℕ → ℝ := fun m ↦ (-1 : ℝ) ^ m / (2 * (m : ℝ) + 1) ^ 2
  have h1 := summable_inv_four_mul_add_one_sq.hasSum
  have h3 := summable_inv_four_mul_add_three_sq.hasSum
  have hg1 : HasSum (fun n : ℕ ↦ g (2 * n)) (∑' n : ℕ, 1 / (4 * (n : ℝ) + 1) ^ 2) :=
    h1.congr_fun fun n ↦ by simp only [g]; push_cast; ring
  have hg3 : HasSum (fun n : ℕ ↦ g (2 * n + 1)) (∑' n : ℕ, 1 / (4 * (n : ℝ) + 3) ^ 2) :=
    h3.congr_fun fun n ↦ by simp only [g]; push_cast; ring
  have hsum_all := hasSum_inv_two_mul_add_one_pow (k := 2) (by decide)
  rw [realZeta_two] at hsum_all
  have eq_sum := (hg1.even_add_odd hg3).unique hsum_all
  have hc1 : HasSum (fun n : ℕ ↦ c (2 * n)) (∑' n : ℕ, 1 / (4 * (n : ℝ) + 1) ^ 2) :=
    h1.congr_fun fun n ↦ by simp only [c, pow_mul, neg_one_sq, one_pow]; push_cast; ring
  have hc3 : HasSum (fun n : ℕ ↦ c (2 * n + 1)) (-(∑' n : ℕ, 1 / (4 * (n : ℝ) + 3) ^ 2)) :=
    h3.neg.congr_fun fun n ↦ by
      simp only [c, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]; push_cast; ring
  have eq_diff := (hc1.even_add_odd hc3).unique hasSum_catalanConstant
  exact ⟨by linarith, by linarith⟩

/-- Quarter-shifted square series $\sum_{n=0}^{\infty} (4 n + 1)^{-2} = \pi^2 / 16 + C / 2$. -/
theorem hasSum_inv_four_mul_add_one_sq :
    HasSum (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 / 16 + catalanConstant / 2) := by
  obtain ⟨hadd, hsub⟩ := four_mul_sq_pair
  convert summable_inv_four_mul_add_one_sq.hasSum using 1
  linarith

/-- Quarter-shifted square series $\sum_{n=0}^{\infty} (4 n + 3)^{-2} = \pi^2 / 16 - C / 2$. -/
theorem hasSum_inv_four_mul_add_three_sq :
    HasSum (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 3) ^ 2)
      (Real.pi ^ 2 / 16 - catalanConstant / 2) := by
  obtain ⟨hadd, hsub⟩ := four_mul_sq_pair
  convert summable_inv_four_mul_add_three_sq.hasSum using 1
  linarith

/-- General $r$-shifted $(4 n + 4 r + 1)^{-2}$ series in terms of $\pi^2$ and `catalanConstant`. -/
theorem hasSum_inv_four_mul_add_four_mul_add_one_sq (r : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 4 * (r : ℝ) + 1) ^ 2)
      (Real.pi ^ 2 / 16 + catalanConstant / 2 -
        ∑ j ∈ Finset.range r, 1 / (4 * (j : ℝ) + 1) ^ 2) := by
  have h := (hasSum_nat_add_iff' r).mpr hasSum_inv_four_mul_add_one_sq
  convert h using 2 with n; push_cast; ring

/-- General $r$-shifted $(4 n + 4 r + 3)^{-2}$ series in terms of $\pi^2$ and `catalanConstant`. -/
theorem hasSum_inv_four_mul_add_four_mul_add_three_sq (r : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 4 * (r : ℝ) + 3) ^ 2)
      (Real.pi ^ 2 / 16 - catalanConstant / 2 -
        ∑ j ∈ Finset.range r, 1 / (4 * (j : ℝ) + 3) ^ 2) := by
  have h := (hasSum_nat_add_iff' r).mpr hasSum_inv_four_mul_add_three_sq
  convert h using 2 with n; push_cast; ring

/-- Shifted quarter-square series $\sum_{n=0}^{\infty} (4 n + 5)^{-2} = \pi^2 / 16 + C / 2 - 1$. -/
theorem hasSum_inv_four_mul_add_five_sq :
    HasSum (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 5) ^ 2)
      (Real.pi ^ 2 / 16 + catalanConstant / 2 - 1) := by
  convert hasSum_inv_four_mul_add_four_mul_add_one_sq 1 using 1
  · ext n; norm_num; ring_nf
  · simp

/-- Shifted quarter-square series
$\sum_{n=0}^{\infty} (4 n + 7)^{-2} = \pi^2 / 16 - C / 2 - 1 / 9$. -/
theorem hasSum_inv_four_mul_add_seven_sq :
    HasSum (fun n : ℕ ↦ 1 / (4 * (n : ℝ) + 7) ^ 2)
      (Real.pi ^ 2 / 16 - catalanConstant / 2 - 1 / 9) := by
  convert hasSum_inv_four_mul_add_four_mul_add_three_sq 1 using 1
  · ext n; norm_num; ring_nf
  · simp; norm_num

/-! ### Real Gauss digamma series, zero-residue partial fractions & rational digamma values -/

/-- Real Gauss digamma series: for every $s \in \mathbb{R} \setminus \{0, -1, -2, \dots\}$,
$\sum_{n=0}^{\infty} \left(\frac{1}{n + 1} - \frac{1}{n + s}\right) = \psi(s) + \gamma$. -/
theorem hasSum_real_gaussSeries {s : ℝ} (hs : ∀ m : ℕ, s ≠ -(m : ℝ)) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + s))
      (Real.digamma s + Real.eulerMascheroniConstant) := by
  have hsC : ∀ m : ℕ, (s : ℂ) ≠ -(m : ℂ) := fun m hm ↦ hs m (by exact_mod_cast hm)
  have hc := (Complex.summable_gaussSeries (s : ℂ)).hasSum
  have heq := Complex.digamma_eq_gaussSeries hsC
  rw [Complex.digamma_ofReal] at heq
  have hval : ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((s : ℂ) + n)) =
      ((Real.digamma s + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    push_cast; linear_combination -heq
  rw [hval] at hc
  rw [← Complex.hasSum_ofReal]
  refine hc.congr_fun fun n ↦ ?_
  push_cast; rw [add_comm (s : ℂ) (n : ℂ)]

/-- **Zero-residue simple-pole partial-fraction summation theorem**: if $\sum_{i \in I} c_i = 0$
and no shift $s_i$ lies in $\{0, -1, -2, \dots\}$, then
$\sum_{n=0}^{\infty} \sum_{i \in I} \frac{c_i}{n + s_i} = -\sum_{i \in I} c_i \psi(s_i)$. -/
theorem hasSum_zero_residue_simple_poles {ι : Type*} (I : Finset ι) (c s : ι → ℝ)
    (hs : ∀ i ∈ I, ∀ m : ℕ, s i ≠ -(m : ℝ)) (hc : ∑ i ∈ I, c i = 0) :
    HasSum (fun n : ℕ ↦ ∑ i ∈ I, c i / ((n : ℝ) + s i))
      (-∑ i ∈ I, c i * Real.digamma (s i)) := by
  have hterm (i : ι) (hi : i ∈ I) :
      HasSum (fun n : ℕ ↦ -c i * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + s i)))
        (-c i * (Real.digamma (s i) + Real.eulerMascheroniConstant)) :=
    (hasSum_real_gaussSeries (hs i hi)).mul_left (-c i)
  have hsum := hasSum_sum hterm
  convert hsum using 1
  · ext n
    have hsplit :
        ∑ i ∈ I, -c i * (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + s i)) =
          -(∑ i ∈ I, c i) * (1 / ((n : ℝ) + 1)) + ∑ i ∈ I, c i / ((n : ℝ) + s i) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, hc, neg_zero, zero_mul, zero_add]
  · have hrhs :
        ∑ i ∈ I, -c i * (Real.digamma (s i) + Real.eulerMascheroniConstant) =
          -(∑ i ∈ I, c i * Real.digamma (s i)) -
            (∑ i ∈ I, c i) * Real.eulerMascheroniConstant := by
      rw [Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrhs, hc, zero_mul, sub_zero]

/-- **Zero-residue general linear-pole partial-fraction summation theorem**: if $a_i \ne 0$,
$a_i m + b_i \ne 0$ for all $m \in \mathbb{N}$, and $\sum_{i \in I} c_i / a_i = 0$, then
$\sum_{n=0}^{\infty} \sum_{i \in I} \frac{c_i}{a_i n + b_i} =
-\sum_{i \in I} \frac{c_i}{a_i} \psi(b_i / a_i)$. -/
theorem hasSum_zero_residue_linear_poles {ι : Type*} (I : Finset ι) (c a b : ι → ℝ)
    (ha : ∀ i ∈ I, a i ≠ 0) (hs : ∀ i ∈ I, ∀ m : ℕ, a i * (m : ℝ) + b i ≠ 0)
    (hc : ∑ i ∈ I, c i / a i = 0) :
    HasSum (fun n : ℕ ↦ ∑ i ∈ I, c i / (a i * (n : ℝ) + b i))
      (-∑ i ∈ I, (c i / a i) * Real.digamma (b i / a i)) := by
  have hs' : ∀ i ∈ I, ∀ m : ℕ, b i / a i ≠ -(m : ℝ) := by
    intro i hi m hm
    apply hs i hi m
    have hmul : b i = -(m : ℝ) * a i := (div_eq_iff (ha i hi)).mp hm
    linarith
  have h := hasSum_zero_residue_simple_poles I (fun i ↦ c i / a i) (fun i ↦ b i / a i) hs' hc
  refine h.congr_fun fun n ↦ Finset.sum_congr rfl fun i hi ↦ ?_
  rw [div_div, mul_add, mul_div_cancel₀ _ (ha i hi)]

/-- Two-pole difference series: for $s_1, s_2 \notin \{0, -1, -2, \dots\}$,
$\sum_{n=0}^{\infty} \left(\frac{1}{n + s_1} - \frac{1}{n + s_2}\right) =
\psi(s_2) - \psi(s_1)$. -/
theorem hasSum_inv_add_sub_inv_add {s₁ s₂ : ℝ}
    (hs₁ : ∀ m : ℕ, s₁ ≠ -(m : ℝ)) (hs₂ : ∀ m : ℕ, s₂ ≠ -(m : ℝ)) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + s₁) - 1 / ((n : ℝ) + s₂))
      (Real.digamma s₂ - Real.digamma s₁) := by
  convert (hasSum_real_gaussSeries hs₂).sub (hasSum_real_gaussSeries hs₁) using 1
  · ext n; ring
  · ring

/-- Telescoping summation lemma for summable first differences tending to zero at infinity. -/
theorem hasSum_sub_succ_of_summable {h : ℕ → ℝ}
    (hs : Summable (fun n : ℕ ↦ h n - h (n + 1))) (ht : Tendsto h atTop (𝓝 0)) :
    HasSum (fun n : ℕ ↦ h n - h (n + 1)) (h 0) := by
  rw [hs.hasSum_iff_tendsto_nat]
  have hpartial (N : ℕ) : ∑ n ∈ Finset.range N, (h n - h (n + 1)) = h 0 - h N := by
    simpa using Finset.sum_range_sub' h N
  simp_rw [hpartial]
  simpa using tendsto_const_nhds.sub ht

/-- Telescoping evaluation of the symmetric half-integer-shifted linear-over-quadratic difference
$\sum_{n=0}^{\infty} \left(\frac{n + 1/2}{(n + 1/2)^2 + s} -
\frac{n + 3/2}{(n + 3/2)^2 + s}\right) = \frac{1/2}{(1/2)^2 + s}$ for every real $s$ (away from
nonnegative half-integer square poles every denominator is nonzero; at a pole $s = -(m + 1/2)^2$
the two $1 / 0$ terms cancel under `0`-division). -/
theorem hasSum_half_shift_linear_quad_sub (s : ℝ) :
    HasSum (fun n : ℕ ↦
        ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1 / 2) ^ 2 + s) -
          ((n : ℝ) + 3 / 2) / (((n : ℝ) + 3 / 2) ^ 2 + s))
      ((1 / 2) / ((1 / 2 : ℝ) ^ 2 + s)) := by
  let h : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1 / 2) ^ 2 + s)
  have hsucc (n : ℕ) : h (n + 1) = ((n : ℝ) + 3 / 2) / (((n : ℝ) + 3 / 2) ^ 2 + s) := by
    simp only [h]; push_cast; ring_nf
  suffices HasSum (fun n : ℕ ↦ h n - h (n + 1)) (h 0) by
    convert this using 1
    · ext n; rw [hsucc]
    · simp [h]
  apply hasSum_sub_succ_of_summable
  · have hdom : Summable (fun n : ℕ ↦ (8 + 4 * |s|) * (1 / ((n : ℝ) + 1) ^ 2)) :=
      (summable_inv_nat_add_one_pow (k := 2) (by decide)).mul_left (8 + 4 * |s|)
    apply hdom.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (2 * ⌈|s|⌉₊ + 2)] with n hn
    have hnR : (2 : ℝ) * (⌈|s|⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hsle : |s| ≤ (⌈|s|⌉₊ : ℝ) := Nat.le_ceil |s|
    have hns : -|s| ≤ s := neg_abs_le s
    have hlow1 : ((n : ℝ) + 1) ^ 2 / 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 + s := by nlinarith
    have hlow2 : ((n : ℝ) + 1) ^ 2 / 2 ≤ ((n : ℝ) + 3 / 2) ^ 2 + s := by nlinarith
    have hd1 : 0 < ((n : ℝ) + 1 / 2) ^ 2 + s := lt_of_lt_of_le (by positivity) hlow1
    have hd2 : 0 < ((n : ℝ) + 3 / 2) ^ 2 + s := lt_of_lt_of_le (by positivity) hlow2
    rw [hsucc, Real.norm_eq_abs, div_sub_div _ _ hd1.ne' hd2.ne', abs_div,
      abs_of_pos (mul_pos hd1 hd2)]
    have hnum_eq :
        ((n : ℝ) + 1 / 2) * (((n : ℝ) + 3 / 2) ^ 2 + s) -
          (((n : ℝ) + 1 / 2) ^ 2 + s) * ((n : ℝ) + 3 / 2) =
        ((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) - s := by ring
    rw [hnum_eq, mul_one_div, div_le_div_iff₀ (mul_pos hd1 hd2) (by positivity)]
    have hnum_le :
        |((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) - s| ≤
          (2 + |s|) * ((n : ℝ) + 1) ^ 2 := by
      have hsl : s ≤ |s| := le_abs_self s
      rw [abs_le]
      exact ⟨by nlinarith [abs_nonneg s], by nlinarith [abs_nonneg s]⟩
    have hden_ge :
        ((n : ℝ) + 1) ^ 4 / 4 ≤
          (((n : ℝ) + 1 / 2) ^ 2 + s) * (((n : ℝ) + 3 / 2) ^ 2 + s) := by
      have hp := mul_le_mul hlow1 hlow2 (by positivity) hd1.le
      nlinarith
    have h1 :
        |((n : ℝ) + 1 / 2) * ((n : ℝ) + 3 / 2) - s| * ((n : ℝ) + 1) ^ 2 ≤
          (2 + |s|) * ((n : ℝ) + 1) ^ 4 := by nlinarith [sq_nonneg ((n : ℝ) + 1)]
    have h2 :
        (2 + |s|) * ((n : ℝ) + 1) ^ 4 ≤
          (8 + 4 * |s|) *
            ((((n : ℝ) + 1 / 2) ^ 2 + s) * (((n : ℝ) + 3 / 2) ^ 2 + s)) := by
      have hm := mul_le_mul_of_nonneg_left hden_ge (by positivity : 0 ≤ 8 + 4 * |s|)
      nlinarith [abs_nonneg s]
    exact h1.trans h2
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hmaj : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [eventually_ge_atTop (2 * ⌈|s|⌉₊ + 2)] with n hn
    have hnR : (2 : ℝ) * (⌈|s|⌉₊ : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hsle : |s| ≤ (⌈|s|⌉₊ : ℝ) := Nat.le_ceil |s|
    have hns : -|s| ≤ s := neg_abs_le s
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith [abs_nonneg s]
    have hd : ((n : ℝ) + 1 / 2) * ((n : ℝ) / 2) ≤ ((n : ℝ) + 1 / 2) ^ 2 + s := by
      nlinarith [abs_nonneg s]
    have hd_pos : 0 < ((n : ℝ) + 1 / 2) ^ 2 + s := lt_of_lt_of_le (by positivity) hd
    simp only [h, Real.norm_eq_abs]
    rw [abs_div, abs_of_pos (by positivity), abs_of_pos hd_pos, div_le_div_iff₀ hd_pos hn0]
    nlinarith

private theorem ofReal_cot (x : ℝ) : Complex.cot (x : ℂ) = (Real.cot x : ℂ) := by
  rw [Complex.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Complex.ofReal_div,
    Complex.ofReal_cos, Complex.ofReal_sin]

/-- Convenience recurrence $\psi(x + 1) = \psi(x) + 1 / x$ for positive real $x > 0$. -/
theorem real_digamma_add_one_of_pos {x : ℝ} (hx : 0 < x) :
    Real.digamma (x + 1) = Real.digamma x + 1 / x :=
  Real.digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Real digamma at positive integers: $\psi(n + 1) = H_n - \gamma$. -/
theorem real_digamma_nat_add_one (n : ℕ) :
    Real.digamma ((n : ℝ) + 1) = (harmonic n : ℝ) - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective
  push_cast
  simpa [← Complex.digamma_ofReal] using Complex.digamma_nat_add_one n

/-- Euler's reflection formula for real digamma: for $x \in \mathbb{R} \setminus \mathbb{Z}$,
$\psi(1 - x) = \psi(x) + \pi \cot(\pi x)$. -/
theorem real_digamma_one_sub {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    Real.digamma (1 - x) = Real.digamma x + Real.pi * Real.cot (Real.pi * x) := by
  have hxC : ∀ k : ℤ, (x : ℂ) ≠ (k : ℂ) := fun k hk ↦ hx k (by exact_mod_cast hk)
  apply Complex.ofReal_injective
  push_cast
  have hc := Complex.digamma_one_sub hxC
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.digamma_ofReal,
    Complex.digamma_ofReal, ← Complex.ofReal_mul, ofReal_cot] at hc
  exact_mod_cast hc

/-- Legendre's duplication formula for real digamma away from nonpositive half-integer poles. -/
theorem real_digamma_two_mul {x : ℝ} (hx : ∀ m : ℕ, 2 * x ≠ -(m : ℝ)) :
    Real.digamma (2 * x) =
      1 / 2 * (Real.digamma x + Real.digamma (x + 1 / 2)) + Real.log 2 := by
  have hxC : ∀ m : ℕ, 2 * (x : ℂ) ≠ -(m : ℂ) := fun m hm ↦ hx m (by exact_mod_cast hm)
  apply Complex.ofReal_injective
  have hc := Complex.digamma_two_mul hxC
  have h2x : (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) := by push_cast; ring
  have hxh : (x : ℂ) + 1 / 2 = ((x + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hlog2 : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by simp
  rw [h2x, hxh, Complex.digamma_ofReal, Complex.digamma_ofReal, Complex.digamma_ofReal,
    hlog2] at hc
  push_cast; exact hc

/-- Exact evaluation $\psi(1 / 2) = -2 \log 2 - \gamma$. -/
theorem real_digamma_one_half :
    Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective
  have hc := Complex.digamma_one_half
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  have hlog2 : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by simp
  rw [h12, Complex.digamma_ofReal, hlog2] at hc
  push_cast; exact hc

/-- Exact evaluation $\psi(3 / 2) = 2 - 2 \log 2 - \gamma$. -/
theorem real_digamma_three_halves :
    Real.digamma (3 / 2) = 2 - 2 * Real.log 2 - Real.eulerMascheroniConstant := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, real_digamma_add_one_of_pos (by norm_num),
    real_digamma_one_half]
  ring

private theorem quarter_digamma_pair :
    Real.digamma (1 / 4) + Real.digamma (3 / 4) =
      -6 * Real.log 2 - 2 * Real.eulerMascheroniConstant ∧
    Real.digamma (3 / 4) - Real.digamma (1 / 4) = Real.pi := by
  have hdup := real_digamma_two_mul (x := 1 / 4) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, real_digamma_one_half] at hdup
  have hrefl := real_digamma_one_sub (x := 1 / 4) fun k hk ↦ by
    have h4 : (1 : ℝ) = 4 * (k : ℝ) := by linarith
    have hZ : (1 : ℤ) = 4 * k := by exact_mod_cast h4
    omega
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
    show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cot_eq_cos_div_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four,
    div_self (by positivity : Real.sqrt 2 / 2 ≠ 0), mul_one] at hrefl
  exact ⟨by linarith, by linarith⟩

/-- Exact evaluation $\psi(1 / 4) = -\gamma - \pi / 2 - 3 \log 2$. -/
theorem real_digamma_one_quarter :
    Real.digamma (1 / 4) =
      -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 := by
  obtain ⟨hsum, hdiff⟩ := quarter_digamma_pair; linarith

/-- Exact evaluation $\psi(3 / 4) = -\gamma + \pi / 2 - 3 \log 2$. -/
theorem real_digamma_three_quarters :
    Real.digamma (3 / 4) =
      -Real.eulerMascheroniConstant + Real.pi / 2 - 3 * Real.log 2 := by
  obtain ⟨hsum, hdiff⟩ := quarter_digamma_pair; linarith

/-- Shifted evaluation $\psi(5 / 4) = 4 - \gamma - \pi / 2 - 3 \log 2$. -/
theorem real_digamma_five_quarters :
    Real.digamma (5 / 4) =
      4 - Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 := by
  rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, real_digamma_add_one_of_pos (by norm_num),
    real_digamma_one_quarter]
  ring

/-- Shifted evaluation $\psi(7 / 4) = 4 / 3 - \gamma + \pi / 2 - 3 \log 2$. -/
theorem real_digamma_seven_quarters :
    Real.digamma (7 / 4) =
      4 / 3 - Real.eulerMascheroniConstant + Real.pi / 2 - 3 * Real.log 2 := by
  rw [show (7 / 4 : ℝ) = 3 / 4 + 1 by norm_num, real_digamma_add_one_of_pos (by norm_num),
    real_digamma_three_quarters]
  ring

private theorem third_digamma_pair :
    Real.digamma (1 / 3) + Real.digamma (2 / 3) =
      -3 * Real.log 3 - 2 * Real.eulerMascheroniConstant ∧
    Real.digamma (2 / 3) - Real.digamma (1 / 3) = Real.pi / Real.sqrt 3 := by
  have hrefl := real_digamma_one_sub (x := 1 / 3) fun k hk ↦ by
    have h3 : (1 : ℝ) = 3 * (k : ℝ) := by linarith
    have hZ : (1 : ℤ) = 3 * k := by exact_mod_cast h3
    omega
  have hcot : Real.cot (Real.pi * (1 / 3 : ℝ)) = 1 / Real.sqrt 3 := by
    rw [show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.cot_eq_cos_div_sin,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    field_simp
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, hcot, mul_one_div] at hrefl
  have hg1 := hasSum_real_gaussSeries (s := 1 / 3) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hg2 := hasSum_real_gaussSeries (s := 2 / 3) fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hgauss := (hg1.add hg2).tendsto_sum_nat
  have hpartial (N : ℕ) :
      ∑ n ∈ Finset.range N,
          ((1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1 / 3)) +
            (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2 / 3))) =
        3 * ((harmonic N : ℝ) - (harmonic (3 * N) : ℝ)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h3N : 3 * (N + 1) = (3 * N + 2) + 1 := by omega
      rw [h3N, harmonic_succ, harmonic_succ, harmonic_succ, harmonic_succ]
      push_cast
      have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (N : ℝ) + 1 / 3 ≠ 0 := by positivity
      have h3 : (N : ℝ) + 2 / 3 ≠ 0 := by positivity
      have h4 : 3 * (N : ℝ) + 1 ≠ 0 := by positivity
      have h5 : 3 * (N : ℝ) + 2 ≠ 0 := by positivity
      have h6 : 3 * (N : ℝ) + 2 + 1 ≠ 0 := by positivity
      field_simp; ring
  simp_rw [hpartial] at hgauss
  have hlim :
      Tendsto (fun N : ℕ ↦ 3 * ((harmonic N : ℝ) - (harmonic (3 * N) : ℝ)))
        atTop (𝓝 (-3 * Real.log 3)) := by
    have htri : Tendsto (fun N : ℕ ↦ 3 * N) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ by dsimp; omega) tendsto_id
    have hdiff := (Real.tendsto_harmonic_sub_log.sub
      (Real.tendsto_harmonic_sub_log.comp htri)).sub_const (Real.log 3)
    have hlim0 :
        Tendsto (fun N : ℕ ↦ (harmonic N : ℝ) - (harmonic (3 * N) : ℝ))
          atTop (𝓝 (-Real.log 3)) := by
      rw [show Real.eulerMascheroniConstant - Real.eulerMascheroniConstant - Real.log 3 =
          -Real.log 3 by ring] at hdiff
      refine hdiff.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with N hN
      simp only [Function.comp_apply]
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr hN)]
      ring
    simpa [mul_neg] using hlim0.const_mul 3
  have heq := tendsto_nhds_unique hgauss hlim
  exact ⟨by linarith, by linarith⟩

/-- Exact evaluation $\psi(1 / 3) = -\gamma - \pi / (2 \sqrt{3}) - \frac{3}{2} \log 3$. -/
theorem real_digamma_one_third :
    Real.digamma (1 / 3) =
      -Real.eulerMascheroniConstant - Real.pi / (2 * Real.sqrt 3) - 3 / 2 * Real.log 3 := by
  obtain ⟨hsum, hdiff⟩ := third_digamma_pair
  have hdiv : (Real.pi / Real.sqrt 3) / 2 = Real.pi / (2 * Real.sqrt 3) := by ring
  linarith

/-- Exact evaluation $\psi(2 / 3) = -\gamma + \pi / (2 \sqrt{3}) - \frac{3}{2} \log 3$. -/
theorem real_digamma_two_thirds :
    Real.digamma (2 / 3) =
      -Real.eulerMascheroniConstant + Real.pi / (2 * Real.sqrt 3) - 3 / 2 * Real.log 3 := by
  obtain ⟨hsum, hdiff⟩ := third_digamma_pair
  have hdiv : (Real.pi / Real.sqrt 3) / 2 = Real.pi / (2 * Real.sqrt 3) := by ring
  linarith

/-- Shifted evaluation $\psi(4 / 3) = 3 - \gamma - \pi / (2 \sqrt{3}) - \frac{3}{2} \log 3$. -/
theorem real_digamma_four_thirds :
    Real.digamma (4 / 3) =
      3 - Real.eulerMascheroniConstant - Real.pi / (2 * Real.sqrt 3) - 3 / 2 * Real.log 3 := by
  rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, real_digamma_add_one_of_pos (by norm_num),
    real_digamma_one_third]
  ring

/-- Shifted evaluation $\psi(5 / 3) = 3 / 2 - \gamma + \pi / (2 \sqrt{3}) - \frac{3}{2} \log 3$. -/
theorem real_digamma_five_thirds :
    Real.digamma (5 / 3) =
      3 / 2 - Real.eulerMascheroniConstant + Real.pi / (2 * Real.sqrt 3) -
        3 / 2 * Real.log 3 := by
  rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, real_digamma_add_one_of_pos (by norm_num),
    real_digamma_two_thirds]
  ring

/-- Shifted evaluation
$\psi(7 / 3) = 15 / 4 - \gamma - \pi / (2 \sqrt{3}) - \frac{3}{2} \log 3$. -/
theorem real_digamma_seven_thirds :
    Real.digamma (7 / 3) =
      15 / 4 - Real.eulerMascheroniConstant - Real.pi / (2 * Real.sqrt 3) -
        3 / 2 * Real.log 3 := by
  rw [show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, real_digamma_add_one_of_pos (by norm_num),
    real_digamma_four_thirds]
  ring

/-! ### Quadratic Mittag-Leffler series (`cot`, `coth`, `tanh`, `tan`) -/

/-- Integer-shifted cotangent Mittag-Leffler series: for $a \ne 0$ and $a \notin \mathbb{Z}$,
$\sum_{n=0}^{\infty} \frac{1}{(n + 1)^2 - a^2} =
\frac{1}{2 a^2} - \frac{\pi \cot(\pi a)}{2 a}$. -/
theorem hasSum_inv_nat_add_one_sq_sub_sq {a : ℝ} (ha0 : a ≠ 0) (haZ : ∀ k : ℤ, a ≠ (k : ℝ)) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2 - a ^ 2))
      (1 / (2 * a ^ 2) - Real.pi * Real.cot (Real.pi * a) / (2 * a)) := by
  have hz : (a : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩; exact haZ k (by exact_mod_cast hk.symm)
  have hcot := (summable_cotTerm hz).hasSum
  rw [← cot_series_rep' hz] at hcot
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
  have hscaled := hcot.mul_left (-1 / (2 * (a : ℂ)))
  rw [← Complex.hasSum_ofReal]
  convert hscaled using 1
  · ext n
    have hsub : (a : ℂ) - ((n : ℂ) + 1) ≠ 0 := fun h0 ↦ by
      have hr := congrArg Complex.re h0; simp at hr
      exact haZ ((n : ℤ) + 1) (by push_cast; linarith)
    have hadd : (a : ℂ) + ((n : ℂ) + 1) ≠ 0 := fun h0 ↦ by
      have hr := congrArg Complex.re h0; simp at hr
      exact haZ (-((n : ℤ) + 1)) (by push_cast; linarith)
    have hsq : ((n : ℂ) + 1) ^ 2 - (a : ℂ) ^ 2 ≠ 0 := by
      rw [show ((n : ℂ) + 1) ^ 2 - (a : ℂ) ^ 2 =
        -(((a : ℂ) - ((n : ℂ) + 1)) * ((a : ℂ) + ((n : ℂ) + 1))) by ring, neg_ne_zero]
      exact mul_ne_zero hsub hadd
    simp only [cotTerm]; push_cast; field_simp; ring
  · rw [← Complex.ofReal_mul, ofReal_cot]; push_cast; field_simp; ring

private theorem cot_ofReal_mul_I (x : ℝ) :
    Complex.cot ((x : ℂ) * Complex.I) = -((Real.coth x : ℂ) * Complex.I) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Real.coth_def]
  by_cases hx : Real.sinh x = 0
  · simp [hx]
  · have hxC : (Real.sinh x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast
    field_simp [hxC, hI]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- General $r$-shifted cotangent Mittag-Leffler series starting at $(n + r + 1)^2 - a^2$. -/
theorem hasSum_inv_nat_add_sq_sub_sq (r : ℕ) {a : ℝ} (ha0 : a ≠ 0)
    (haZ : ∀ k : ℤ, a ≠ (k : ℝ)) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + (r : ℝ) + 1) ^ 2 - a ^ 2))
      (1 / (2 * a ^ 2) - Real.pi * Real.cot (Real.pi * a) / (2 * a) -
        ∑ j ∈ Finset.range r, 1 / (((j : ℝ) + 1) ^ 2 - a ^ 2)) := by
  have h := (hasSum_nat_add_iff' r).mpr (hasSum_inv_nat_add_one_sq_sub_sq ha0 haZ)
  convert h using 2 with n; push_cast; ring

/-- Integer-shifted hyperbolic cotangent Mittag-Leffler series: for $a \ne 0$,
$\sum_{n=0}^{\infty} \frac{1}{(n + 1)^2 + a^2} =
\frac{\pi \coth(\pi a)}{2 a} - \frac{1}{2 a^2}$. -/
theorem hasSum_inv_nat_add_one_sq_add_sq {a : ℝ} (ha : a ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1) ^ 2 + a ^ 2))
      (Real.pi * Real.coth (Real.pi * a) / (2 * a) - 1 / (2 * a ^ 2)) := by
  have hz : (a : ℂ) * Complex.I ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩; exact ha (by simpa using congrArg Complex.im hk.symm)
  have hcot := (summable_cotTerm hz).hasSum
  rw [← cot_series_rep' hz] at hcot
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hscaled := hcot.mul_left (Complex.I / (2 * (a : ℂ)))
  rw [← Complex.hasSum_ofReal]
  convert hscaled using 1
  · ext n
    have hsub : (a : ℂ) * Complex.I - ((n : ℂ) + 1) ≠ 0 := fun h0 ↦
      ha (by simpa using congrArg Complex.im h0)
    have hadd : (a : ℂ) * Complex.I + ((n : ℂ) + 1) ≠ 0 := fun h0 ↦
      ha (by simpa using congrArg Complex.im h0)
    have hsq : ((n : ℂ) + 1) ^ 2 + (a : ℂ) ^ 2 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 + a ^ 2).ne'
    simp only [cotTerm]; push_cast; field_simp
    linear_combination -((2 : ℂ) * a * ((n : ℂ) ^ 2 + 2 * n + 1)) * Complex.I_sq
  · have harg : (Real.pi : ℂ) * ((a : ℂ) * Complex.I) =
        ((Real.pi * a : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, cot_ofReal_mul_I]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast; field_simp
    rw [Complex.I_sq]
    ring

/-- General $r$-shifted hyperbolic cotangent Mittag-Leffler series starting at
$(n + r + 1)^2 + a^2$. -/
theorem hasSum_inv_nat_add_sq_add_sq (r : ℕ) {a : ℝ} (ha : a ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + (r : ℝ) + 1) ^ 2 + a ^ 2))
      (Real.pi * Real.coth (Real.pi * a) / (2 * a) - 1 / (2 * a ^ 2) -
        ∑ j ∈ Finset.range r, 1 / (((j : ℝ) + 1) ^ 2 + a ^ 2)) := by
  have h := (hasSum_nat_add_iff' r).mpr (hasSum_inv_nat_add_one_sq_add_sq ha)
  convert h using 2 with n; push_cast; ring

/-- Half-integer-shifted hyperbolic tangent Mittag-Leffler series: for $b \ne 0$,
$\sum_{n=0}^{\infty} \frac{1}{(n + 1 / 2)^2 + b^2} = \frac{\pi \tanh(\pi b)}{2 b}$. -/
theorem hasSum_inv_nat_add_half_sq_add_sq {b : ℝ} (hb : b ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1 / 2) ^ 2 + b ^ 2))
      (Real.pi * Real.tanh (Real.pi * b) / (2 * b)) := by
  have h := (TauCeti.hasSum_pi_div_two_mul_tanh (2 * b)).div_const b
  convert h using 1
  · ext n
    have hd : ((n : ℝ) + 1 / 2) ^ 2 + b ^ 2 ≠ 0 := by positivity
    have hd4 : (2 * b) ^ 2 + (2 * (n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  · rw [show Real.pi * (2 * b) / 2 = Real.pi * b by ring]; ring

/-- General $r$-shifted half-integer hyperbolic tangent series starting at
$(n + r + 1 / 2)^2 + b^2$. -/
theorem hasSum_inv_nat_add_half_shift_sq_add_sq (r : ℕ) {b : ℝ} (hb : b ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + (r : ℝ) + 1 / 2) ^ 2 + b ^ 2))
      (Real.pi * Real.tanh (Real.pi * b) / (2 * b) -
        ∑ j ∈ Finset.range r, 1 / (((j : ℝ) + 1 / 2) ^ 2 + b ^ 2)) := by
  have h := (hasSum_nat_add_iff' r).mpr (hasSum_inv_nat_add_half_sq_add_sq hb)
  convert h using 2 with n; push_cast; ring

/-- Shifted half-integer hyperbolic tangent series starting at $(n + 3 / 2)^2 + b^2$. -/
theorem hasSum_inv_nat_add_three_halves_sq_add_sq {b : ℝ} (hb : b ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 3 / 2) ^ 2 + b ^ 2))
      (Real.pi * Real.tanh (Real.pi * b) / (2 * b) - 1 / ((1 / 2 : ℝ) ^ 2 + b ^ 2)) := by
  convert hasSum_inv_nat_add_half_shift_sq_add_sq 1 hb using 1
  · ext n; norm_num; ring_nf
  · simp

/-- Half-integer-shifted tangent Mittag-Leffler series: for $b \ne 0$ and
$b \notin \mathbb{Z} + 1 / 2$,
$\sum_{n=0}^{\infty} \frac{1}{(n + 1 / 2)^2 - b^2} = \frac{\pi \tan(\pi b)}{2 b}$. -/
theorem hasSum_inv_nat_add_half_sq_sub_sq {b : ℝ} (hb : b ≠ 0)
    (hbZ : ∀ k : ℤ, b ≠ (k : ℝ) + 1 / 2) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 1 / 2) ^ 2 - b ^ 2))
      (Real.pi * Real.tan (Real.pi * b) / (2 * b)) := by
  have hs1Z : ∀ k : ℤ, (1 / 2 : ℝ) - b ≠ (k : ℝ) := fun k _ ↦ hbZ (-k) (by push_cast; linarith)
  have hs1 : ∀ m : ℕ, (1 / 2 : ℝ) - b ≠ -(m : ℝ) := fun m hm ↦ hs1Z (-(m : ℤ)) (by simpa using hm)
  have hs2 : ∀ m : ℕ, (1 / 2 : ℝ) + b ≠ -(m : ℝ) := fun m _ ↦
    hbZ (-(m : ℤ) - 1) (by push_cast; linarith)
  convert (hasSum_inv_add_sub_inv_add hs1 hs2).div_const (2 * b) using 1
  · ext n
    have hd1 : (n : ℝ) + (1 / 2 - b) ≠ 0 := fun _ ↦ hs1 n (by linarith)
    have hd2 : (n : ℝ) + (1 / 2 + b) ≠ 0 := fun _ ↦ hs2 n (by linarith)
    rw [div_sub_div _ _ hd1 hd2,
      show ((n : ℝ) + (1 / 2 - b)) * ((n : ℝ) + (1 / 2 + b)) =
        ((n : ℝ) + 1 / 2) ^ 2 - b ^ 2 by ring,
      show 1 * ((n : ℝ) + (1 / 2 + b)) - ((n : ℝ) + (1 / 2 - b)) * 1 = 2 * b by ring,
      div_div_cancel_left₀ (mul_ne_zero two_ne_zero hb), one_div]
  · have hrefl := real_digamma_one_sub hs1Z
    rw [show (1 : ℝ) - (1 / 2 - b) = 1 / 2 + b by ring] at hrefl
    rw [hrefl, show Real.pi * (1 / 2 - b) = Real.pi / 2 - Real.pi * b by ring,
      Real.cot_eq_cos_div_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
      ← Real.tan_eq_sin_div_cos]; ring

/-- General $r$-shifted half-integer tangent series starting at $(n + r + 1 / 2)^2 - b^2$. -/
theorem hasSum_inv_nat_add_half_shift_sq_sub_sq (r : ℕ) {b : ℝ} (hb : b ≠ 0)
    (hbZ : ∀ k : ℤ, b ≠ (k : ℝ) + 1 / 2) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + (r : ℝ) + 1 / 2) ^ 2 - b ^ 2))
      (Real.pi * Real.tan (Real.pi * b) / (2 * b) -
        ∑ j ∈ Finset.range r, 1 / (((j : ℝ) + 1 / 2) ^ 2 - b ^ 2)) := by
  convert ((hasSum_nat_add_iff' r).mpr (hasSum_inv_nat_add_half_sq_sub_sq hb hbZ)) using 2 with n
  push_cast; ring

/-- Shifted half-integer tangent series starting at $(n + 3 / 2)^2 - b^2$. -/
theorem hasSum_inv_nat_add_three_halves_sq_sub_sq {b : ℝ} (hb : b ≠ 0)
    (hbZ : ∀ k : ℤ, b ≠ (k : ℝ) + 1 / 2) :
    HasSum (fun n : ℕ ↦ 1 / (((n : ℝ) + 3 / 2) ^ 2 - b ^ 2))
      (Real.pi * Real.tan (Real.pi * b) / (2 * b) - 1 / ((1 / 2 : ℝ) ^ 2 - b ^ 2)) := by
  convert hasSum_inv_nat_add_half_shift_sq_sub_sq 1 hb hbZ using 1
  · ext n; norm_num; ring_nf
  · simp

/-! ### Exponential-logarithmic and `artanh` series -/

/-- Maclaurin series of `Real.artanh`: for $|x| < 1$,
$\sum_{n=0}^{\infty} \frac{x^{2 n + 1}}{2 n + 1} = \mathrm{artanh}(x)$. -/
theorem hasSum_pow_two_mul_add_one_div_artanh {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)) (Real.artanh x) := by
  obtain ⟨hxl, hxu⟩ := abs_lt.mp hx
  have hlog := (Real.hasSum_log_sub_log_of_abs_lt_one hx).div_const 2
  convert hlog using 1
  · ext n; ring
  · rw [Real.artanh_eq_half_log ⟨hxl.le, hxu.le⟩, Real.log_div (by linarith) (by linarith)]; ring

/-- Exponential-logarithmic series
$\sum_{n=0}^{\infty} \frac{e^{-n}}{n + 1} = e (1 - \log(e - 1))$. -/
theorem hasSum_exp_neg_div_nat_add_one :
    HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / ((n : ℝ) + 1))
      (Real.exp 1 * (1 - Real.log (Real.exp 1 - 1))) := by
  have hexp_lt : |Real.exp (-1)| < 1 := by rw [abs_of_pos (Real.exp_pos (-1))]; simp
  convert (Real.hasSum_pow_div_log_of_abs_lt_one hexp_lt).mul_left (Real.exp 1) using 1
  · ext n
    have hpow : Real.exp 1 * Real.exp (-1) ^ (n + 1) = Real.exp (-(n : ℝ)) := by
      rw [pow_succ', ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul,
        ← Real.exp_nat_mul]; ring_nf
    rw [← mul_div_assoc, hpow]
  · have he1 : 1 < Real.exp 1 := by simp
    rw [show 1 - Real.exp (-1) = (Real.exp 1 - 1) / Real.exp 1 by
      rw [Real.exp_neg, sub_div, div_self (Real.exp_pos 1).ne', one_div],
      Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp]; ring

/-- General $r$-shifted exponential-logarithmic series
$\sum_{n=0}^{\infty} \frac{e^{-n}}{n + r + 1} =
e^{r + 1} (1 - \log(e - 1)) - \sum_{j=0}^{r - 1} \frac{e^{r - j}}{j + 1}$. -/
theorem hasSum_exp_neg_div_nat_add (r : ℕ) :
    HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / ((n : ℝ) + (r : ℝ) + 1))
      (Real.exp ((r : ℝ) + 1) * (1 - Real.log (Real.exp 1 - 1)) -
        ∑ j ∈ Finset.range r, Real.exp ((r : ℝ) - (j : ℝ)) / ((j : ℝ) + 1)) := by
  convert (((hasSum_nat_add_iff' r).mpr hasSum_exp_neg_div_nat_add_one).mul_left
    (Real.exp (r : ℝ))) using 1
  · ext n; rw [← mul_div_assoc, ← Real.exp_add]; push_cast; ring_nf
  · have hsum_eq :
        ∑ j ∈ Finset.range r, Real.exp ((r : ℝ) - (j : ℝ)) / ((j : ℝ) + 1) =
          Real.exp (r : ℝ) * ∑ j ∈ Finset.range r, Real.exp (-(j : ℝ)) / ((j : ℝ) + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_div_assoc, ← Real.exp_add, sub_eq_add_neg]
    rw [Real.exp_add (r : ℝ) 1, hsum_eq]; ring

/-- Shifted exponential-logarithmic series starting at $n + 2$:
$\sum_{n=0}^{\infty} \frac{e^{-n}}{n + 2} = e (e (1 - \log(e - 1)) - 1)$. -/
theorem hasSum_exp_neg_div_nat_add_two :
    HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / ((n : ℝ) + 2))
      (Real.exp 1 * (Real.exp 1 * (1 - Real.log (Real.exp 1 - 1)) - 1)) := by
  convert hasSum_exp_neg_div_nat_add 1 using 1
  · ext n; norm_num; ring_nf
  · simp [Real.exp_add]; ring

/-- Odd-denominator exponential series
$\sum_{n=0}^{\infty} \frac{e^{-n}}{2 n + 1} = \sqrt{e}\,\mathrm{artanh}(1 / \sqrt{e})$. -/
theorem hasSum_exp_neg_div_two_mul_add_one :
    HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / (2 * (n : ℝ) + 1))
      (Real.sqrt (Real.exp 1) * Real.artanh (1 / Real.sqrt (Real.exp 1))) := by
  let x : ℝ := 1 / Real.sqrt (Real.exp 1)
  have hsqrt_gt : 1 < Real.sqrt (Real.exp 1) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (Real.exp 1) := Real.sqrt_lt_sqrt zero_le_one (by simp)
  have hx_abs : |x| < 1 := by
    rwa [abs_of_pos (by positivity : 0 < x), div_lt_one (by positivity)]
  convert (hasSum_pow_two_mul_add_one_div_artanh hx_abs).mul_left (Real.sqrt (Real.exp 1)) using 1
  ext n
  have hsq : x ^ 2 = Real.exp (-1) := by
    dsimp only [x]; rw [div_pow, one_pow, Real.sq_sqrt (Real.exp_pos 1).le, Real.exp_neg, one_div]
  have hpow : Real.sqrt (Real.exp 1) * x ^ (2 * n + 1) = Real.exp (-(n : ℝ)) := by
    rw [pow_add, pow_one, pow_mul, hsq, ← mul_assoc, mul_comm (Real.sqrt (Real.exp 1)),
      mul_assoc, mul_one_div_cancel (by positivity : Real.sqrt (Real.exp 1) ≠ 0), mul_one,
      ← Real.exp_nat_mul]; ring_nf
  rw [← mul_div_assoc, hpow]

/-- General $r$-shifted odd-denominator exponential series
$\sum_{n=0}^{\infty} \frac{e^{-n}}{2 n + 2 r + 1}$. -/
theorem hasSum_exp_neg_div_two_mul_add_odd (r : ℕ) :
    HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / (2 * (n : ℝ) + (2 * (r : ℝ) + 1)))
      (Real.exp (r : ℝ) *
          (Real.sqrt (Real.exp 1) * Real.artanh (1 / Real.sqrt (Real.exp 1)) -
            ∑ j ∈ Finset.range r, Real.exp (-(j : ℝ)) / (2 * (j : ℝ) + 1))) := by
  convert (((hasSum_nat_add_iff' r).mpr hasSum_exp_neg_div_two_mul_add_one).mul_left
    (Real.exp (r : ℝ))) using 1
  ext n; rw [← mul_div_assoc, ← Real.exp_add]; push_cast; ring_nf

/-- Shifted odd-denominator exponential series starting at $2 n + 3$:
$\sum_{n=0}^{\infty} \frac{e^{-n}}{2 n + 3} =
e \left(\sqrt{e}\,\mathrm{artanh}(1 / \sqrt{e}) - 1\right)$. -/
theorem hasSum_exp_neg_div_two_mul_add_three :
    HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / (2 * (n : ℝ) + 3))
      (Real.exp 1 * (Real.sqrt (Real.exp 1) * Real.artanh (1 / Real.sqrt (Real.exp 1)) - 1)) := by
  convert hasSum_exp_neg_div_two_mul_add_odd 1 using 1
  · ext n; norm_num
  · simp

/-- Shifted odd-denominator exponential series starting at $2 n + 5$:
$\sum_{n=0}^{\infty} \frac{e^{-n}}{2 n + 5} =
e \left(e \left(\sqrt{e}\,\mathrm{artanh}(1 / \sqrt{e}) - 1\right) - \frac{1}{3}\right)$. -/
theorem hasSum_exp_neg_div_two_mul_add_five :
    HasSum (fun n : ℕ ↦ Real.exp (-(n : ℝ)) / (2 * (n : ℝ) + 5))
      (Real.exp 1 * (Real.exp 1 *
          (Real.sqrt (Real.exp 1) * Real.artanh (1 / Real.sqrt (Real.exp 1)) - 1) - 1 / 3)) := by
  convert hasSum_exp_neg_div_two_mul_add_odd 2 using 1
  · ext n; norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, Real.exp_zero, Real.exp_neg]
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    field_simp [(Real.exp_pos 1).ne']; ring

end Papers.arxiv_2211_01058
