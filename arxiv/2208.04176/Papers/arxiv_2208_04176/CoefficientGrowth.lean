module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lloyd N. Trefethen, "Spectacularly large
   expansion coefficients in M\"untz's theorem", arXiv:2208.04176 (v1),
   https://arxiv.org/abs/2208.04176. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.AbsApprox
public import Papers.arxiv_2208_04176.Defs
public import Papers.arxiv_2208_04176.MuntzTheorem

/-!
# Exponential Coefficient Growth in Even-Power Müntz Approximation

This module formalizes Problem E, Theorem 2, Section 2's splitting proof, the errata disproof and
sharp repair of the coefficient lower bound, and the $\varepsilon = 10^{-6}$ headline
specialization of Lloyd N. Trefethen, *Spectacularly large expansion coefficients in Müntz's
theorem* (`arXiv:2208.04176v1`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2208_04176`:

* `pos_of_isEvenMuntzApprox`, `exists_isEvenMuntzApprox`, `isEvenMuntzApprox_one_div_two_zero`:
  automatic strict positivity $0 < \varepsilon$, existence of solutions for every $\varepsilon > 0$
  via Müntz's theorem, and the $\varepsilon = 1/2$ degree-$0$ boundary witness.
* `isEvenMuntzApprox_iff_abs_Icc`, `bestUniformError_absIcc_le_of_isEvenMuntzApprox`,
  `one_div_bernstein_lt_of_isEvenMuntzApprox`, `one_le_of_isEvenMuntzApprox_of_lt_half`,
  `one_div_twenty_mul_lt_of_isEvenMuntzApprox`: equivalence with $|x|$ on $[-1, 1]$ and
  Bernstein's degree lower bound $n > \frac{1}{20\varepsilon}$ for $\varepsilon < 1/2$.
* `isEvenMuntzApprox_nine_twentieths`, `maxAbsCoeff_nine_twentieths_lt`,
  `exists_counterexample_cbound_lt_half`, `not_forall_lt_maxAbsCoeff_of_lt_half`,
  `not_forall_lt_maxAbsCoeff_of_pos_lt_half`: explicit rational counterexample refuting
  $\max_k |c_k| > \frac{3}{4}\varepsilon 2^{1/(40\varepsilon)}$ at $\varepsilon = 9/20 < 1/2$.
* `sum_tail_abs_le_four_div_three`, `lt_maxAbsCoeff_two_pow_floor_of_le_one_div_eighty`,
  `lt_maxAbsCoeff_of_le_one_div_eighty`, `lt_maxAbsCoeff_of_isEvenMuntzApprox`,
  `evenMuntz_degree_and_coeff_bounds`: geometric tail bound on $[-1/2, 1/2]$, intermediate
  floor-exponent coefficient lower bound for $\varepsilon \le 1/80$, and sharp repaired exponential
  coefficient growth theorem for $\varepsilon \le 1/4$.
* `evenMuntz_bounds_ten_neg_six`, `exists_isEvenMuntzApprox_ten_neg_six`: concrete
  $\varepsilon = 10^{-6}$ bounds ($n > 50{,}000$ and $\max_k |c_k| > 10^{7500}$) with joint
  intended-domain existence.

## Source correspondence

* `p.tex` (`arXiv:2208.04176v1`):
  - `prob` (Problem E, lines 106–113): `pos_of_isEvenMuntzApprox`, `exists_isEvenMuntzApprox`,
    `isEvenMuntzApprox_one_div_two_zero`.
  - `prob2` (lines 150–156), line 164, `bern` (lines 167–172), and `Nbound` of `thm2`
    (lines 117–122): `isEvenMuntzApprox_iff_abs_Icc`,
    `bestUniformError_absIcc_le_of_isEvenMuntzApprox`, `one_div_bernstein_lt_of_isEvenMuntzApprox`,
    `one_le_of_isEvenMuntzApprox_of_lt_half`, `one_div_twenty_mul_lt_of_isEvenMuntzApprox`.
  - `parts` (lines 178–182), `pbound` (lines 193–197), lines 200 and 204, and `cbound` of `thm2`
    (lines 124–128): `sum_tail_abs_le_four_div_three`,
    `lt_maxAbsCoeff_two_pow_floor_of_le_one_div_eighty`, `lt_maxAbsCoeff_of_le_one_div_eighty`,
    `lt_maxAbsCoeff_of_isEvenMuntzApprox`, `evenMuntz_degree_and_coeff_bounds`.
  - Accuracy $\varepsilon = 10^{-6}$ headline example (lines 36–39, 139–140, `table` line 270):
    `evenMuntz_bounds_ten_neg_six`, `exists_isEvenMuntzApprox_ten_neg_six`.

## Formalization Notes

* **`thm2` / `cbound` (`p.tex` lines 117–128, 178–186)**: Theorem 2 states
  $\max_k |c_k| > 0.75\varepsilon 2^{1/(40\varepsilon)}$ under $\varepsilon < 1/2$. On lines 178–186
  (`parts`), the proof splits at $m = \lfloor 1/(80\varepsilon)\rfloor$ and invokes Bernstein's
  lower bound `bern` at degree $2m$, overlooking that `bern` requires $m \ge 1$ (which fails for
  $1/80 < \varepsilon < 1/2$, where $m = 0$). Disproved at $\varepsilon = 9/20$, $n = 1$,
  $c = (11/40, 11/40)$ (`not_forall_lt_maxAbsCoeff_of_lt_half`); repaired for $\varepsilon \le 1/80$
  (`lt_maxAbsCoeff_of_le_one_div_eighty`) and extended to $\varepsilon \le 1/4$
  (`evenMuntz_degree_and_coeff_bounds`).
* **`prob2` (`p.tex` line 153)**: Displays upper summation index $2n$ instead of $n$; formalized
  with upper index $n$ (`isEvenMuntzApprox_iff_abs_Icc`).
-/

public section

namespace Papers.arxiv_2208_04176

open Polynomial
open scoped Polynomial Real

/-! ### Positivity, existence, and $\varepsilon = 1/2$ boundary sharpness -/

/-- Every uniform even-power polynomial approximation of $x \mapsto x$ on $[0, 1]$ has strictly
positive error bound $0 < \varepsilon$, since no polynomial containing only even powers can agree
with $x$ identically on $[0, 1]$. -/
theorem pos_of_isEvenMuntzApprox {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsEvenMuntzApprox ε n c) : 0 < ε := by
  rw [isEvenMuntzApprox_iff] at hc
  have hε_nonneg : 0 ≤ ε := (abs_nonneg _).trans (hc 0 ⟨le_rfl, zero_le_one⟩)
  by_contra hnot
  have hε0 : ε = 0 := le_antisymm (not_lt.mp hnot) hε_nonneg
  let d : ℝ[X] := evenMuntzPoly c - Polynomial.X
  have hd_deg : d ∈ Polynomial.degreeLE ℝ (2 * n + 1 : ℕ) := by
    refine sub_mem ?_ ?_
    · exact Polynomial.degreeLE_mono (Nat.cast_le.mpr (Nat.le_succ (2 * n)))
        (evenMuntzPoly_mem_degreeLE c)
    · rw [Polynomial.mem_degreeLE, Polynomial.degree_X]
      exact_mod_cast Nat.succ_pos (2 * n)
  let x : Fin (2 * n + 2) → ℝ := fun j ↦ (j : ℝ) / (2 * (n : ℝ) + 2)
  have hden_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 := by positivity
  have hx_mem : ∀ j : Fin (2 * n + 2), x j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
    refine ⟨div_nonneg (Nat.cast_nonneg j) hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
    have hj : (j : ℕ) ≤ 2 * n + 2 := Nat.le_of_lt j.isLt
    exact_mod_cast hj
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    have hij' : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := (div_left_inj₀ hden_pos.ne').mp hij
    exact Fin.ext (Nat.cast_injective hij')
  have hd_eval : ∀ j ∈ (Finset.univ : Finset (Fin (2 * n + 2))), d.eval (x j) = 0 := by
    intro j _
    have hle := hc (x j) (hx_mem j)
    rw [hε0, ← eval_evenMuntzPoly] at hle
    have heq : x j - (evenMuntzPoly c).eval (x j) = 0 :=
      abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    simp only [d, Polynomial.eval_sub, Polynomial.eval_X]
    linarith
  have hd_lt : d.degree < (Finset.univ : Finset (Fin (2 * n + 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.mem_degreeLE.mp hd_deg).trans_lt (by norm_cast; omega)
  have hd_zero : d = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hx_inj.injOn hd_lt hd_eval
  have hcoeff1 : d.coeff 1 = -1 := by
    simp only [d, Polynomial.coeff_sub, Polynomial.coeff_X_one]
    have hodd := coeff_evenMuntzPoly_odd c 0
    norm_num at hodd ⊢
    exact hodd
  rw [hd_zero, Polynomial.coeff_zero] at hcoeff1
  norm_num at hcoeff1

/-- By Müntz's theorem for the even exponents $0, 2, 4, \dots$, for every $\varepsilon > 0$ there
exist $n \in \mathbb{N}$ and $c : \mathrm{Fin}(n + 1) \to \mathbb{R}$ satisfying
`IsEvenMuntzApprox ε n c`. -/
theorem exists_isEvenMuntzApprox {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ), IsEvenMuntzApprox ε n c := by
  obtain ⟨n, c, hc⟩ :=
    exists_even_pow_approx ⟨fun x ↦ x.1, continuous_subtype_val⟩ hε
  exact ⟨n, c, isEvenMuntzApprox_iff.mpr fun x hx ↦ hc ⟨x, hx⟩⟩

/-- At the boundary accuracy $\varepsilon = 1/2$, the constant polynomial $1/2$ ($n = 0$,
$c = (1/2)$) satisfies `IsEvenMuntzApprox (1 / 2) 0 ![1 / 2]`, witnessing sharpness of the
hypothesis $\varepsilon < 1/2$ for positive degree lower bounds. -/
theorem isEvenMuntzApprox_one_div_two_zero : IsEvenMuntzApprox (1 / 2) 0 ![1 / 2] := by
  rw [isEvenMuntzApprox_iff]
  intro x hx
  rw [Fin.sum_univ_one]
  simp only [Fin.isValue, Matrix.cons_val_zero, Fin.val_zero, mul_zero, pow_zero, mul_one, abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-! ### Equivalence with $|x|$ on $[-1, 1]$ and Bernstein's degree lower bound -/

private lemma pow_two_mul_eq_abs_pow (x : ℝ) (k : ℕ) :
    x ^ (2 * k) = |x| ^ (2 * k) := by
  rw [pow_mul, pow_mul, sq_abs]

/-- Uniform approximation of $x$ on $[0, 1]$ by $\sum_{k=0}^n c_k x^{2k}$ within $\varepsilon$ is
equivalent to uniform approximation of $|x|$ on $[-1, 1]$ by $\sum_{k=0}^n c_k x^{2k}$ within
$\varepsilon$. -/
theorem isEvenMuntzApprox_iff_abs_Icc {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ} :
    IsEvenMuntzApprox ε n c ↔
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x| - ∑ k : Fin (n + 1), c k * x ^ (2 * (k : ℕ)))| ≤ ε := by
  rw [isEvenMuntzApprox_iff]
  constructor
  · intro hc x hx
    have habs_mem : |x| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg x, abs_le.mpr hx⟩
    have h := hc |x| habs_mem
    have hsum : (∑ k : Fin (n + 1), c k * |x| ^ (2 * (k : ℕ))) =
        ∑ k : Fin (n + 1), c k * x ^ (2 * (k : ℕ)) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [← pow_two_mul_eq_abs_pow]
    rwa [hsum] at h
  · intro h x hx
    have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    simpa [abs_of_nonneg hx.1] using h x hx_mem

/-- Every tuple $c : \mathrm{Fin}(n + 1) \to \mathbb{R}$ satisfying `IsEvenMuntzApprox ε n c`
bounds the degree-$2n$ best uniform polynomial approximation error of $|x|$ on $[-1, 1]$ above by
$\varepsilon$. -/
theorem bestUniformError_absIcc_le_of_isEvenMuntzApprox {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsEvenMuntzApprox ε n c) :
    bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc ≤ ε := by
  have hε0 : 0 ≤ ε := (pos_of_isEvenMuntzApprox hc).le
  refine (bestUniformError_le_of_mem_degreeLE ContinuousMap.absIcc
    (evenMuntzPoly_mem_degreeLE c)).trans ?_
  refine (ContinuousMap.norm_le _ hε0).mpr fun x ↦ ?_
  simpa [Real.norm_eq_abs] using isEvenMuntzApprox_iff_abs_Icc.mp hc x.1 x.2

/-- Bernstein's quantitative lower bound transferred to even-power Müntz approximations: if
$1 \le n$ and `IsEvenMuntzApprox ε n c` holds, then
$\frac{1}{4(1 + \sqrt{2})(2n - 1)} < \varepsilon$. -/
theorem one_div_bernstein_lt_of_isEvenMuntzApprox {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hn : 1 ≤ n) (hc : IsEvenMuntzApprox ε n c) :
    1 / (4 * (1 + √2) * (2 * (n : ℝ) - 1)) < ε :=
  (lt_bestUniformError_absIcc_two_mul hn).trans_le
    (bestUniformError_absIcc_le_of_isEvenMuntzApprox hc)

/-- Any solution of `IsEvenMuntzApprox ε n c` with $\varepsilon < 1/2$ must have $1 \le n$. -/
theorem one_le_of_isEvenMuntzApprox_of_lt_half {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hε : ε < 1 / 2) (hc : IsEvenMuntzApprox ε n c) : 1 ≤ n := by
  by_contra! hn0
  have hn_eq : n = 0 := Nat.lt_one_iff.mp hn0
  subst hn_eq
  have herr := bestUniformError_absIcc_le_of_isEvenMuntzApprox hc
  rw [Nat.mul_zero, bestUniformError_absIcc_zero] at herr
  linarith

/-- **Degree growth lower bound for even-power Müntz approximation**: if $\varepsilon < 1/2$, then
every solution of `IsEvenMuntzApprox ε n c` satisfies $\frac{1}{20\varepsilon} < n$. -/
theorem one_div_twenty_mul_lt_of_isEvenMuntzApprox {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hε : ε < 1 / 2) (hc : IsEvenMuntzApprox ε n c) :
    1 / (20 * ε) < (n : ℝ) :=
  one_div_twenty_mul_lt_of_bestUniformError_absIcc_le
    (pos_of_isEvenMuntzApprox hc) hε (bestUniformError_absIcc_le_of_isEvenMuntzApprox hc)

/-! ### Explicit rational disproof of the unguarded $\varepsilon < 1/2$ coefficient bound -/

/-- The quadratic even polynomial $\frac{11}{40} + \frac{11}{40}x^2$ ($n = 1$,
$c = (11/40, 11/40)$) approximates $x$ on $[0, 1]$ within $\varepsilon = 9/20 < 1/2$. -/
theorem isEvenMuntzApprox_nine_twentieths :
    IsEvenMuntzApprox (9 / 20) 1 ![11 / 40, 11 / 40] := by
  rw [isEvenMuntzApprox_iff]
  intro x hx
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Fin.val_zero, mul_zero, pow_zero, mul_one,
    Matrix.cons_val_one, Fin.val_one, abs_le]
  constructor <;> nlinarith [hx.1, hx.2]

/-- At $\varepsilon = 9/20 < 1/2$ and $c = (11/40, 11/40)$, the maximum coefficient magnitude
$\max_k |c_k| = 11/40$ is strictly smaller than $\frac{3}{4}\varepsilon 2^{1/(40\varepsilon)}$. -/
theorem maxAbsCoeff_nine_twentieths_lt :
    maxAbsCoeff (![11 / 40, 11 / 40] : Fin 2 → ℝ) <
      (3 / 4 : ℝ) * (9 / 20) * (2 : ℝ) ^ (1 / (40 * (9 / 20 : ℝ))) := by
  have hmax : maxAbsCoeff (![11 / 40, 11 / 40] : Fin 2 → ℝ) ≤ 11 / 40 :=
    maxAbsCoeff_le_iff.mpr fun k ↦ by fin_cases k <;> norm_num
  have hrpow : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / (40 * (9 / 20 : ℝ))) :=
    Real.one_le_rpow (by norm_num) (by norm_num)
  linarith

/-- Existential counterexample showing that $\varepsilon < 1/2$ does not suffice for the lower
bound $\frac{3}{4}\varepsilon 2^{1/(40\varepsilon)} < \max_k |c_k|$. -/
theorem exists_counterexample_cbound_lt_half :
    ∃ (ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ),
      0 < ε ∧ ε < 1 / 2 ∧ IsEvenMuntzApprox ε n c ∧
        maxAbsCoeff c < (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (1 / (40 * ε)) :=
  ⟨9 / 20, 1, ![11 / 40, 11 / 40], by norm_num, by norm_num,
    isEvenMuntzApprox_nine_twentieths, maxAbsCoeff_nine_twentieths_lt⟩

/-- Negation of the unguarded coefficient lower bound quantified over all $\varepsilon < 1/2$. -/
theorem not_forall_lt_maxAbsCoeff_of_lt_half :
    ¬ ∀ (ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ),
      ε < 1 / 2 → IsEvenMuntzApprox ε n c →
        (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (1 / (40 * ε)) < maxAbsCoeff c := by
  intro h
  exact (lt_irrefl _)
    ((h (9 / 20) 1 ![11 / 40, 11 / 40] (by norm_num) isEvenMuntzApprox_nine_twentieths).trans
      maxAbsCoeff_nine_twentieths_lt)

/-- Negation of the unguarded coefficient lower bound quantified over all $0 < \varepsilon < 1/2$
(every solution of Problem E with $\varepsilon < 1/2$). -/
theorem not_forall_lt_maxAbsCoeff_of_pos_lt_half :
    ¬ ∀ (ε : ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ),
      0 < ε → ε < 1 / 2 → IsEvenMuntzApprox ε n c →
        (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (1 / (40 * ε)) < maxAbsCoeff c := by
  intro h
  exact (lt_irrefl _)
    ((h (9 / 20) 1 ![11 / 40, 11 / 40] (by norm_num) (by norm_num)
      isEvenMuntzApprox_nine_twentieths).trans maxAbsCoeff_nine_twentieths_lt)

/-! ### Geometric tail bound, splitting proof, and sharp $\varepsilon \le 1/4$ theorem -/

private lemma three_fourths_mul_sum_one_fourth_pow (K : ℕ) :
    (3 / 4 : ℝ) * ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j = 1 - (1 / 4 : ℝ) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma sum_one_fourth_pow_le_four_thirds (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 / 4 : ℝ) ^ j ≤ 4 / 3 := by
  have hpos : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
  linarith [three_fourths_mul_sum_one_fourth_pow K]

private lemma one_fourth_pow_eq_two_rpow_neg (k : ℕ) :
    (1 / 4 : ℝ) ^ k = (2 : ℝ) ^ (-(2 * (k : ℝ))) := by
  have hcast : 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, Real.rpow_neg zero_le_two, Real.rpow_natCast, pow_mul]
  norm_num
  rw [← inv_pow, one_div]

/-- **Geometric tail bound on $[-1/2, 1/2]$**: for any $c : \mathrm{Fin}(n + 1) \to \mathbb{R}$,
cutoff $m \in \mathbb{N}$, and $x \in [-1/2, 1/2]$,
$\sum_{k = m + 1}^n |c_k x^{2k}| \le \frac{4}{3} (\max_k |c_k|) 2^{-2(m + 1)}$. -/
theorem sum_tail_abs_le_four_div_three {n m : ℕ} (c : Fin (n + 1) → ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ m + 1 ≤ (k : ℕ)),
        |c k * x ^ (2 * (k : ℕ))|) ≤
      (4 / 3 : ℝ) * maxAbsCoeff c * (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1))) := by
  let S := Finset.univ.filter (fun k : Fin (n + 1) ↦ m + 1 ≤ (k : ℕ))
  have hx_abs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hterm : ∀ k ∈ S, |c k * x ^ (2 * (k : ℕ))| ≤ maxAbsCoeff c * (1 / 4 : ℝ) ^ (k : ℕ) := by
    intro k _
    rw [abs_mul, abs_pow, pow_mul]
    have hsq : |x| ^ 2 ≤ 1 / 4 := by
      calc |x| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx_abs 2
        _ = 1 / 4 := by norm_num
    exact mul_le_mul (abs_le_maxAbsCoeff c k)
      (pow_le_pow_left₀ (by positivity) hsq (k : ℕ)) (by positivity) (maxAbsCoeff_nonneg c)
  have hsum1 : (∑ k ∈ S, |c k * x ^ (2 * (k : ℕ))|) ≤
      maxAbsCoeff c * ∑ k ∈ S, (1 / 4 : ℝ) ^ (k : ℕ) :=
    (Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm
  let sh : Fin (n + 1) → ℕ := fun k ↦ (k : ℕ) - (m + 1)
  have hsplit : (∑ k ∈ S, (1 / 4 : ℝ) ^ (k : ℕ)) =
      (1 / 4 : ℝ) ^ (m + 1) * ∑ k ∈ S, (1 / 4 : ℝ) ^ sh k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hmk : m + 1 ≤ (k : ℕ) := (Finset.mem_filter.mp hk).2
    rw [← pow_add, show m + 1 + sh k = (k : ℕ) by dsimp [sh]; omega]
  have hinj : Set.InjOn sh S := fun k₁ hk₁ k₂ hk₂ heq ↦ by
    have h1 : m + 1 ≤ (k₁ : ℕ) := (Finset.mem_filter.mp hk₁).2
    have h2 : m + 1 ≤ (k₂ : ℕ) := (Finset.mem_filter.mp hk₂).2
    exact Fin.ext (by dsimp [sh] at heq; omega)
  have hsub : S.image sh ⊆ Finset.range (n + 1) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (by dsimp [sh]; omega)
  have hsum_sh : (∑ k ∈ S, (1 / 4 : ℝ) ^ sh k) ≤ 4 / 3 := by
    rw [← Finset.sum_image hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
      (sum_one_fourth_pow_le_four_thirds (n + 1))
  have hpow_eq : (1 / 4 : ℝ) ^ (m + 1) = (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1))) := by
    simpa [Nat.cast_add, Nat.cast_one] using one_fourth_pow_eq_two_rpow_neg (m + 1)
  calc (∑ k ∈ S, |c k * x ^ (2 * (k : ℕ))|)
      ≤ maxAbsCoeff c * ∑ k ∈ S, (1 / 4 : ℝ) ^ (k : ℕ) := hsum1
    _ = maxAbsCoeff c * ((1 / 4 : ℝ) ^ (m + 1) * ∑ k ∈ S, (1 / 4 : ℝ) ^ sh k) := by rw [hsplit]
    _ ≤ maxAbsCoeff c * ((1 / 4 : ℝ) ^ (m + 1) * (4 / 3)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_sh (by positivity)) (maxAbsCoeff_nonneg c)
    _ = (4 / 3 : ℝ) * maxAbsCoeff c * (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1))) := by
        rw [hpow_eq]; ring

/-- **Floor-exponent coefficient lower bound for $\varepsilon \le 1/80$**: every solution of
`IsEvenMuntzApprox ε n c` with $\varepsilon \le 1/80$ satisfies
$\frac{3}{4}\varepsilon 2^{2(\lfloor 1/(80\varepsilon)\rfloor + 1)} < \max_k |c_k|$. -/
theorem lt_maxAbsCoeff_two_pow_floor_of_le_one_div_eighty {ε : ℝ} {n : ℕ}
    {c : Fin (n + 1) → ℝ} (hε : ε ≤ 1 / 80) (hc : IsEvenMuntzApprox ε n c) :
    (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (2 * (⌊1 / (80 * ε)⌋₊ + 1)) < maxAbsCoeff c := by
  have hε0 : 0 < ε := pos_of_isEvenMuntzApprox hc
  let m : ℕ := ⌊1 / (80 * ε)⌋₊
  have hm_le : (m : ℝ) ≤ 1 / (80 * ε) := Nat.floor_le (by positivity)
  let S_head := Finset.univ.filter (fun k : Fin (n + 1) ↦ (k : ℕ) ≤ m)
  let p_head : ℝ[X] := ∑ k ∈ S_head, Polynomial.C (c k) * Polynomial.X ^ (2 * (k : ℕ))
  have hp_head : p_head ∈ Polynomial.degreeLE ℝ (2 * m : ℕ) := by
    refine Submodule.sum_mem _ fun k hk ↦ Polynomial.mem_degreeLE.mpr ?_
    have hkm : (k : ℕ) ≤ m := (Finset.mem_filter.mp hk).2
    refine (Polynomial.degree_C_mul_X_pow_le (2 * (k : ℕ)) (c k)).trans ?_
    exact Nat.cast_le.mpr (by omega)
  have herr_one : 4 * ε < bestUniformError (-1) 1 (2 * m) ContinuousMap.absIcc := by
    by_contra! hle4
    have hlt := one_div_twenty_mul_lt_of_bestUniformError_absIcc_le
      (by positivity : 0 < 4 * ε) (by linarith : 4 * ε < 1 / 2) hle4
    rw [show 20 * (4 * ε) = 80 * ε by ring] at hlt
    linarith
  have herr_half : 2 * ε <
      ‖ContinuousMap.absRadiusIcc (1 / 2) -
        p_head.toContinuousMapOn (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))‖ := by
    have hscale := bestUniformError_absRadiusIcc (r := 1 / 2) (by norm_num) (2 * m)
    have hle := bestUniformError_le_of_mem_degreeLE (n := 2 * m)
      (ContinuousMap.absRadiusIcc (1 / 2)) hp_head
    linarith
  have hex : ∃ y : Set.Icc (-(1 / 2 : ℝ)) (1 / 2), 2 * ε < |(|y.1| - p_head.eval y.1)| := by
    by_contra! hall
    have hnorm :
        ‖ContinuousMap.absRadiusIcc (1 / 2) -
          p_head.toContinuousMapOn (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))‖ ≤ 2 * ε := by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y ↦ ?_
      simpa [Real.norm_eq_abs] using hall y
    linarith
  obtain ⟨y, hy_gt⟩ := hex
  let x₀ : ℝ := y.1
  have hx₀_half : x₀ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [y.2.1], y.2.2⟩
  have hx₀_one : x₀ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [y.2.1], by linarith [y.2.2]⟩
  have hfull : |(|x₀| - ∑ k : Fin (n + 1), c k * x₀ ^ (2 * (k : ℕ)))| ≤ ε :=
    isEvenMuntzApprox_iff_abs_Icc.mp hc x₀ hx₀_one
  have hp_head_eval : p_head.eval x₀ = ∑ k ∈ S_head, c k * x₀ ^ (2 * (k : ℕ)) := by
    simp [p_head, Polynomial.eval_finsetSum]
  let S_tail := Finset.univ.filter (fun k : Fin (n + 1) ↦ m + 1 ≤ (k : ℕ))
  have hS_not : Finset.univ.filter (fun k : Fin (n + 1) ↦ ¬ (k : ℕ) ≤ m) = S_tail :=
    Finset.filter_congr fun k _ ↦ by omega
  have hsplit_sum : (∑ k : Fin (n + 1), c k * x₀ ^ (2 * (k : ℕ))) =
      (∑ k ∈ S_head, c k * x₀ ^ (2 * (k : ℕ))) + ∑ k ∈ S_tail, c k * x₀ ^ (2 * (k : ℕ)) := by
    rw [← hS_not]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (n + 1) ↦ (k : ℕ) ≤ m)
      (fun k ↦ c k * x₀ ^ (2 * (k : ℕ)))).symm
  have htail_gt : ε < |∑ k ∈ S_tail, c k * x₀ ^ (2 * (k : ℕ))| := by
    rw [hp_head_eval] at hy_gt
    rw [hsplit_sum] at hfull
    have htri := abs_add_le
      (|x₀| - ((∑ k ∈ S_head, c k * x₀ ^ (2 * (k : ℕ))) +
        ∑ k ∈ S_tail, c k * x₀ ^ (2 * (k : ℕ))))
      (∑ k ∈ S_tail, c k * x₀ ^ (2 * (k : ℕ)))
    have hsimp : (|x₀| - ((∑ k ∈ S_head, c k * x₀ ^ (2 * (k : ℕ))) +
        ∑ k ∈ S_tail, c k * x₀ ^ (2 * (k : ℕ)))) +
        (∑ k ∈ S_tail, c k * x₀ ^ (2 * (k : ℕ))) =
        |x₀| - ∑ k ∈ S_head, c k * x₀ ^ (2 * (k : ℕ)) := by ring
    rw [hsimp] at htri
    linarith
  have htail_le : |∑ k ∈ S_tail, c k * x₀ ^ (2 * (k : ℕ))| ≤
      (4 / 3 : ℝ) * maxAbsCoeff c * (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1))) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (sum_tail_abs_le_four_div_three c hx₀_half)
  have hineq : ε < (4 / 3 : ℝ) * maxAbsCoeff c * (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1))) :=
    htail_gt.trans_le htail_le
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * (m + 1)) := by positivity
  have hcancel : (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1))) * (2 : ℝ) ^ (2 * (m + 1)) = 1 := by
    have hcast : 2 * ((m : ℝ) + 1) = ((2 * (m + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_neg zero_le_two, Real.rpow_natCast]
    exact inv_mul_cancel₀ hpow_pos.ne'
  have hmul := mul_lt_mul_of_pos_right hineq (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hpow_pos)
  calc (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (2 * (m + 1))
      = ε * ((3 / 4 : ℝ) * (2 : ℝ) ^ (2 * (m + 1))) := by ring
    _ < ((4 / 3 : ℝ) * maxAbsCoeff c * (2 : ℝ) ^ (-(2 * ((m : ℝ) + 1)))) *
          ((3 / 4 : ℝ) * (2 : ℝ) ^ (2 * (m + 1))) := hmul
    _ = maxAbsCoeff c * ((2 : ℝ) ^ (-(2 * ((m : ℝ) + 1))) * (2 : ℝ) ^ (2 * (m + 1))) := by ring
    _ = maxAbsCoeff c := by rw [hcancel, mul_one]

/-- **Exponential coefficient lower bound for $\varepsilon \le 1/80$**: every solution of
`IsEvenMuntzApprox ε n c` with $\varepsilon \le 1/80$ satisfies
$\frac{3}{4}\varepsilon 2^{1/(40\varepsilon)} < \max_k |c_k|$. -/
theorem lt_maxAbsCoeff_of_le_one_div_eighty {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hε : ε ≤ 1 / 80) (hc : IsEvenMuntzApprox ε n c) :
    (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (1 / (40 * ε)) < maxAbsCoeff c := by
  have hε0 : 0 < ε := pos_of_isEvenMuntzApprox hc
  let m : ℕ := ⌊1 / (80 * ε)⌋₊
  have hexp : 1 / (40 * ε) < ((2 * (m + 1) : ℕ) : ℝ) := by
    have hfl : 1 / (80 * ε) < (m : ℝ) + 1 := Nat.lt_floor_add_one (1 / (80 * ε))
    have h2 : 1 / (40 * ε) = 2 * (1 / (80 * ε)) := by ring
    push_cast
    linarith
  have hrpow : (2 : ℝ) ^ (1 / (40 * ε)) < (2 : ℝ) ^ (2 * (m + 1)) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
  exact (mul_lt_mul_of_pos_left hrpow (by positivity : 0 < (3 / 4 : ℝ) * ε)).trans
    (lt_maxAbsCoeff_two_pow_floor_of_le_one_div_eighty hε hc)

private lemma sixteen_twenty_fifths_mul_sum_nine_twenty_fifths_pow (K : ℕ) :
    (16 / 25 : ℝ) * ∑ j ∈ Finset.range K, (9 / 25 : ℝ) ^ j = 1 - (9 / 25 : ℝ) ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private lemma sixteen_div_twenty_five_mul_lt_maxAbsCoeff {ε : ℝ} {n : ℕ}
    {c : Fin (n + 1) → ℝ} (hε : ε < 3 / 5) (hc : IsEvenMuntzApprox ε n c) :
    (16 / 25 : ℝ) * (3 / 5 - ε) < maxAbsCoeff c := by
  have heval := isEvenMuntzApprox_iff.mp hc (3 / 5) ⟨by norm_num, by norm_num⟩
  have hsub : 3 / 5 - ε ≤ ∑ k : Fin (n + 1), c k * (3 / 5 : ℝ) ^ (2 * (k : ℕ)) := by
    linarith [(abs_le.mp heval).2]
  have hsum_le : (∑ k : Fin (n + 1), c k * (3 / 5 : ℝ) ^ (2 * (k : ℕ))) ≤
      maxAbsCoeff c * ∑ j ∈ Finset.range (n + 1), (9 / 25 : ℝ) ^ j := by
    calc (∑ k : Fin (n + 1), c k * (3 / 5 : ℝ) ^ (2 * (k : ℕ)))
        ≤ ∑ k : Fin (n + 1), |c k * (3 / 5 : ℝ) ^ (2 * (k : ℕ))| :=
          Finset.sum_le_sum fun k _ ↦ le_abs_self _
      _ ≤ ∑ k : Fin (n + 1), maxAbsCoeff c * (9 / 25 : ℝ) ^ (k : ℕ) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (3 / 5 : ℝ) ^ (2 * (k : ℕ))),
            pow_mul, show (3 / 5 : ℝ) ^ 2 = 9 / 25 by norm_num]
          exact mul_le_mul_of_nonneg_right (abs_le_maxAbsCoeff c k) (by positivity)
      _ = maxAbsCoeff c * ∑ k : Fin (n + 1), (9 / 25 : ℝ) ^ (k : ℕ) := (Finset.mul_sum _ _ _).symm
      _ = maxAbsCoeff c * ∑ j ∈ Finset.range (n + 1), (9 / 25 : ℝ) ^ j := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ (9 / 25 : ℝ) ^ j) (n + 1)]
  have hmax_pos : 0 < maxAbsCoeff c := by
    by_contra hnot
    have hzero : maxAbsCoeff c = 0 := le_antisymm (not_lt.mp hnot) (maxAbsCoeff_nonneg c)
    rw [hzero, zero_mul] at hsum_le
    linarith
  have hgeom_lt : ∑ j ∈ Finset.range (n + 1), (9 / 25 : ℝ) ^ j < 25 / 16 := by
    have hrem : (0 : ℝ) < (9 / 25 : ℝ) ^ (n + 1) := by positivity
    linarith [sixteen_twenty_fifths_mul_sum_nine_twenty_fifths_pow (n + 1)]
  have hstrict : 3 / 5 - ε < (25 / 16 : ℝ) * maxAbsCoeff c := by
    calc 3 / 5 - ε
        ≤ maxAbsCoeff c * ∑ j ∈ Finset.range (n + 1), (9 / 25 : ℝ) ^ j := hsub.trans hsum_le
      _ < maxAbsCoeff c * (25 / 16) := mul_lt_mul_of_pos_left hgeom_lt hmax_pos
      _ = (25 / 16 : ℝ) * maxAbsCoeff c := mul_comm _ _
  linarith

private lemma two_rpow_one_div_lt {k : ℕ} (hk : k ≠ 0) {q : ℝ} (hq : 0 ≤ q)
    (hpow : (2 : ℝ) < q ^ k) :
    (2 : ℝ) ^ (1 / (k : ℝ)) < q := by
  by_contra! hle
  have hk_real : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have h2 : ((2 : ℝ) ^ (1 / (k : ℝ))) ^ k = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, one_div_mul_cancel hk_real, Real.rpow_one]
  have hq_le : q ^ k ≤ 2 := (pow_le_pow_left₀ hq hle k).trans_eq h2
  linarith

/-- **Exponential coefficient lower bound for $\varepsilon \le 1/4$**: every solution of
`IsEvenMuntzApprox ε n c` with $\varepsilon \le 1/4$ satisfies
$\frac{3}{4}\varepsilon 2^{1/(40\varepsilon)} < \max_k |c_k|$. -/
theorem lt_maxAbsCoeff_of_isEvenMuntzApprox {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hε : ε ≤ 1 / 4) (hc : IsEvenMuntzApprox ε n c) :
    (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (1 / (40 * ε)) < maxAbsCoeff c := by
  by_cases h80 : ε ≤ 1 / 80
  · exact lt_maxAbsCoeff_of_le_one_div_eighty h80 hc
  · push Not at h80
    have hε0 : 0 < ε := pos_of_isEvenMuntzApprox hc
    have hbase : (16 / 25 : ℝ) * (3 / 5 - ε) < maxAbsCoeff c :=
      sixteen_div_twenty_five_mul_lt_maxAbsCoeff (by linarith) hc
    by_cases h12 : ε ≤ 1 / 12
    · have hexp : 1 / (40 * ε) < (2 : ℝ) :=
        (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have hrpow : (2 : ℝ) ^ (1 / (40 * ε)) < 4 := by
        calc (2 : ℝ) ^ (1 / (40 * ε)) < (2 : ℝ) ^ (2 : ℝ) :=
              Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp
          _ = 4 := by norm_num
      have hlhs : (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (1 / (40 * ε)) < 1 / 4 := by nlinarith
      linarith
    · push Not at h12
      by_cases h7 : ε ≤ 1 / 7
      · have hexp : 1 / (40 * ε) < 1 / 2 :=
          (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
        have hrpow : (2 : ℝ) ^ (1 / (40 * ε)) < 3 / 2 :=
          (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp).trans
            (by simpa using two_rpow_one_div_lt (k := 2) (by decide) (by norm_num) (by norm_num))
        have hlhs : (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (1 / (40 * ε)) < 9 / 56 := by nlinarith
        linarith
      · push Not at h7
        have hexp : 1 / (40 * ε) < 1 / 5 :=
          (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
        have hrpow : (2 : ℝ) ^ (1 / (40 * ε)) < 7 / 6 :=
          (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp).trans
            (by simpa using two_rpow_one_div_lt (k := 5) (by decide) (by norm_num) (by norm_num))
        have hlhs : (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (1 / (40 * ε)) < 7 / 32 := by nlinarith
        linarith

/-- **Simultaneous degree and exponential coefficient growth for even-power Müntz approximation**:
if $\varepsilon \le 1/4$, then every solution of `IsEvenMuntzApprox ε n c` satisfies both
$\frac{1}{20\varepsilon} < n$ and
$\frac{3}{4}\varepsilon 2^{1/(40\varepsilon)} < \max_k |c_k|$. -/
theorem evenMuntz_degree_and_coeff_bounds {ε : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hε : ε ≤ 1 / 4) (hc : IsEvenMuntzApprox ε n c) :
    1 / (20 * ε) < (n : ℝ) ∧ (3 / 4 : ℝ) * ε * (2 : ℝ) ^ (1 / (40 * ε)) < maxAbsCoeff c :=
  ⟨one_div_twenty_mul_lt_of_isEvenMuntzApprox (by linarith) hc,
    lt_maxAbsCoeff_of_isEvenMuntzApprox hε hc⟩

/-! ### Concrete specialization at $\varepsilon = 10^{-6}$ -/

/-- Approximating $x \mapsto x$ on $[0, 1]$ to uniform accuracy $\varepsilon = 10^{-6}$ by an
even-power polynomial $\sum_{k=0}^n c_k x^{2k}$ unconditionally requires $n > 50{,}000$ (degree
$2n > 100{,}000$) and $\max_k |c_k| > 10^{7500}$. -/
theorem evenMuntz_bounds_ten_neg_six {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : IsEvenMuntzApprox ((10 : ℝ) ^ (-6 : ℤ)) n c) :
    50000 < n ∧ (10 : ℝ) ^ (7500 : ℕ) < maxAbsCoeff c := by
  obtain ⟨hdeg, hcoeff⟩ := evenMuntz_degree_and_coeff_bounds (by norm_num) hc
  refine ⟨?_, ?_⟩
  · rw [show 1 / (20 * (10 : ℝ) ^ (-6 : ℤ)) = (50000 : ℝ) by norm_num] at hdeg
    exact_mod_cast hdeg
  · rw [show 1 / (40 * (10 : ℝ) ^ (-6 : ℤ)) = ((25000 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at hcoeff
    have h103 : (10 : ℝ) ^ 31 ≤ (2 : ℝ) ^ 103 := by norm_num
    have h10 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
    have hpart1 : (10 : ℝ) ^ 7440 ≤ (2 : ℝ) ^ 24720 := by
      simpa [← pow_mul, show 31 * 240 = 7440 by omega, show 103 * 240 = 24720 by omega] using
        pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 31) h103 240
    have hpart2 : (10 : ℝ) ^ 84 ≤ (2 : ℝ) ^ 280 := by
      simpa [← pow_mul, show 3 * 28 = 84 by omega, show 10 * 28 = 280 by omega] using
        pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (10 : ℝ) ^ 3) h10 28
    have h25000 : (10 : ℝ) ^ 7524 ≤ (2 : ℝ) ^ 25000 := by
      simpa [← pow_add, show 7440 + 84 = 7524 by omega, show 24720 + 280 = 25000 by omega] using
        mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
    have hsplit : (10 : ℝ) ^ 7524 = (10 : ℝ) ^ 7500 * (10 : ℝ) ^ 24 := by
      rw [← pow_add, show 7500 + 24 = 7524 by omega]
    have hpref : (1 : ℝ) < (3 / 4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * (10 : ℝ) ^ 24 := by norm_num
    have hpos7500 : (0 : ℝ) < (10 : ℝ) ^ (7500 : ℕ) := by positivity
    calc (10 : ℝ) ^ (7500 : ℕ)
        = (10 : ℝ) ^ (7500 : ℕ) * 1 := (mul_one _).symm
      _ < (10 : ℝ) ^ (7500 : ℕ) * (((3 / 4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ)) * (10 : ℝ) ^ 24) :=
          mul_lt_mul_of_pos_left hpref hpos7500
      _ = ((3 / 4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ)) * ((10 : ℝ) ^ (7500 : ℕ) * (10 : ℝ) ^ 24) :=
          mul_left_comm _ _ _
      _ = (3 / 4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * (10 : ℝ) ^ 7524 := by rw [← hsplit]
      _ ≤ (3 / 4 : ℝ) * (10 : ℝ) ^ (-6 : ℤ) * (2 : ℝ) ^ 25000 :=
          mul_le_mul_of_nonneg_left h25000 (by positivity)
      _ < maxAbsCoeff c := hcoeff

/-- Joint intended-domain witness at $\varepsilon = 10^{-6}$: by Müntz's theorem there exists a
valid even-power polynomial approximation to $x$ on $[0, 1]$ within $10^{-6}$, and it satisfies
$50{,}000 < n$ and $10^{7500} < \max_k |c_k|$. -/
theorem exists_isEvenMuntzApprox_ten_neg_six :
    ∃ (n : ℕ) (c : Fin (n + 1) → ℝ),
      IsEvenMuntzApprox ((10 : ℝ) ^ (-6 : ℤ)) n c ∧
        50000 < n ∧ (10 : ℝ) ^ (7500 : ℕ) < maxAbsCoeff c := by
  obtain ⟨n, c, hc⟩ := exists_isEvenMuntzApprox (ε := (10 : ℝ) ^ (-6 : ℤ)) (by norm_num)
  exact ⟨n, c, hc, (evenMuntz_bounds_ten_neg_six hc).1, (evenMuntz_bounds_ten_neg_six hc).2⟩

end Papers.arxiv_2208_04176

end
