module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis, "A
   note on the multivariate generalization of a basic simple inequality", arXiv:2203.08313v2,
   https://arxiv.org/abs/2203.08313. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.CompletelyMonotone.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Data.Fin.Tuple.Sort

/-!
# Multivariate Exponential Inequality via Completely Monotone Functions and Divided Differences

This module formalizes the introductory setup and the analytic proof via completely monotone
functions and divided differences from Vasiliki Bitsouni and Nikolaos Gialelis, *A note on the
multivariate generalization of a basic simple inequality* (`arXiv:2203.08313v2`), in Lean with
standard axioms.

Given pairwise distinct nonnegative real numbers $x_1, \dots, x_n$ ($n \ge 1$), define the
Lagrange-type exponents
$$
  a_i = \frac{\prod_{j \ne i} x_j}{\prod_{j \ne i} (x_j - x_i)}.
$$
The multivariate generalization of $1 + x \le \mathrm{e}^x$ states that
$$
  \prod_{i = 1}^n (1 + x_i)^{a_i} \le \exp\!\left(\frac{1}{n} \prod_{i = 1}^n x_i\right),
$$
with equality if and only if $x_i = 0$ for some $i$. When all $x_i > 0$, taking logarithms and
dividing by $\prod_{i = 1}^n x_i$ reduces the strict inequality to
$$
  \sum_{i = 1}^n \frac{f(x_i)}{\prod_{j \ne i} (x_j - x_i)} < \frac{1}{n},
  \qquad f(x) = \frac{\ln(1 + x)}{x}.
$$
The left-hand side equals $(-1)^{n - 1} [x_1, \dots, x_n; f]$. Combining the Cauchy--Popoviciu
mean value theorem for divided differences on $C([m, M]) \cap C^{n - 1}((m, M))$ with the strict
complete monotonicity of $f(x) = \ln(1 + x) / x$ on $(0, \infty)$ and the boundary limit
$\lim_{x \to 0^+} (-1)^k f^{(k)}(x) = k! / (k + 1)$ yields the strict bound.

## Main declarations

* `Papers.arxiv_2203_08313.one_add_le_exp`, `Papers.arxiv_2203_08313.one_add_lt_exp`,
  `Papers.arxiv_2203_08313.one_add_eq_exp_iff`: the classical univariate inequality
  $1 + x \le \mathrm{e}^x$ for $x \ge 0$ and its strict and equality cases.
* `Papers.arxiv_2203_08313.multivariateExp`, `Papers.arxiv_2203_08313.multivariateExp_def`,
  `Papers.arxiv_2203_08313.multivariateExp_apply`,
  `Papers.arxiv_2203_08313.multivariateExp_fin_one`,
  `Papers.arxiv_2203_08313.prod_sub_erase_ne_zero`,
  `Papers.arxiv_2203_08313.multivariateExp_comp_equiv`,
  `Papers.arxiv_2203_08313.multivariateExp_const_mul`,
  `Papers.arxiv_2203_08313.multivariateExp_of_eq_zero_self`,
  `Papers.arxiv_2203_08313.multivariateExp_of_eq_zero_ne`: the multivariate exponent $a_i$ and
  its algebraic, permutation-invariance, scaling, and vanishing properties.
* `Papers.arxiv_2203_08313.nonExtensibility_two_neg_two`,
  `Papers.arxiv_2203_08313.nonExtensibility_zero_neg_one`,
  `Papers.arxiv_2203_08313.injective_one_neg_half`,
  `Papers.arxiv_2203_08313.one_add_pos_one_neg_half`,
  `Papers.arxiv_2203_08313.nonExtensibility_one_neg_half`,
  `Papers.arxiv_2203_08313.injective_neg_quarter_neg_half`,
  `Papers.arxiv_2203_08313.one_add_pos_neg_quarter_neg_half`,
  `Papers.arxiv_2203_08313.nonExtensibility_neg_quarter_neg_half`: planar obstructions showing
  that the multivariate inequality cannot be extended to $\mathbb{R}^2$.
* `Papers.arxiv_2203_08313.isCompletelyMonotoneOnIoi_iff_iteratedDeriv`,
  `Papers.arxiv_2203_08313.IsStrictlyCompletelyMonotoneOnIoi`,
  `Papers.arxiv_2203_08313.IsStrictlyCompletelyMonotoneOnIoi.strictMonoOn_signed_iteratedDeriv`,
  `Papers.arxiv_2203_08313.IsStrictlyCompletelyMonotoneOnIoi.strictAntiOn_signed_iteratedDeriv`:
  complete and strict complete monotonicity on $(0, \infty)$ and signed derivative monotonicity.
* `Papers.arxiv_2203_08313.logDiv`, `Papers.arxiv_2203_08313.logDiv_eq_integral`,
  `Papers.arxiv_2203_08313.contDiffOn_logDiv_Ioi`,
  `Papers.arxiv_2203_08313.signed_iteratedDeriv_logDiv_eq_integral`,
  `Papers.arxiv_2203_08313.signed_iteratedDeriv_logDiv_pos`,
  `Papers.arxiv_2203_08313.isStrictlyCompletelyMonotoneOnIoi_logDiv`,
  `Papers.arxiv_2203_08313.isCompletelyMonotoneOnIoi_logDiv`,
  `Papers.arxiv_2203_08313.tendsto_signed_iteratedDeriv_logDiv_nhdsGT_zero`,
  `Papers.arxiv_2203_08313.tendsto_signed_iteratedDeriv_logDiv_eq`: integral representation,
  iterated derivatives, strict complete monotonicity, and $0^+$ limits for $\ln(1 + x) / x$.
* `Papers.arxiv_2203_08313.dividedDiff_eq_sum_div`,
  `Papers.arxiv_2203_08313.exists_mem_Ioo_dividedDiff_eq`: ratio expansion of
  `Lagrange.dividedDiff` and the Cauchy--Popoviciu mean value theorem on
  $C([m, M]) \cap C^{n - 1}((m, M))$.
* `Papers.arxiv_2203_08313.sum_div_prod_sub_rev_eq_signed_dividedDiff`,
  `Papers.arxiv_2203_08313.prod_one_add_rpow_lt_exp_iff_sum_logDiv_lt`,
  `Papers.arxiv_2203_08313.sum_logDiv_div_prod_sub_lt_inv_nat`,
  `Papers.arxiv_2203_08313.prod_one_add_rpow_multivariateExp_lt_exp`,
  `Papers.arxiv_2203_08313.prod_one_add_rpow_multivariateExp_eq_exp_of_eq_zero`,
  `Papers.arxiv_2203_08313.prod_one_add_rpow_multivariateExp_le_exp`,
  `Papers.arxiv_2203_08313.prod_one_add_rpow_multivariateExp_eq_exp_iff`,
  `Papers.arxiv_2203_08313.prod_one_add_rpow_multivariateExp_lt_exp_one_two_three`,
  `Papers.arxiv_2203_08313.prod_one_add_rpow_multivariateExp_eq_exp_zero_two_three`:
  the divided-difference inequality, multivariate exponential inequalities, equality criterion,
  and three-variable benchmarks.

## Source correspondence

* `BG2022_arXiv_v2.tex` (`arXiv:2203.08313v2`):
  -  (Section 1):
    - : `one_add_lt_exp`, `one_add_le_exp`, `one_add_eq_exp_iff`.
    -  (exponent definition, multivariate inequality, $n = 1$ specialization, and
      equality characterization): `multivariateExp`, `multivariateExp_def`,
      `multivariateExp_apply`, `multivariateExp_fin_one`, `prod_sub_erase_ne_zero`,
      `multivariateExp_comp_equiv`, `multivariateExp_const_mul`,
      `multivariateExp_of_eq_zero_self`, `multivariateExp_of_eq_zero_ne`,
      `prod_one_add_rpow_multivariateExp_lt_exp`,
      `prod_one_add_rpow_multivariateExp_eq_exp_of_eq_zero`,
      `prod_one_add_rpow_multivariateExp_le_exp`,
      `prod_one_add_rpow_multivariateExp_eq_exp_iff`,
      `prod_one_add_rpow_multivariateExp_lt_exp_one_two_three`,
      `prod_one_add_rpow_multivariateExp_eq_exp_zero_two_three`.
    - Planar non-extensibility examples $(2, -2)$, $(0, -1)$, $(1, -1/2)$, $(-1/4, -1/2)$:
      `nonExtensibility_two_neg_two`, `nonExtensibility_zero_neg_one`,
      `injective_one_neg_half`, `one_add_pos_one_neg_half`, `nonExtensibility_one_neg_half`,
      `injective_neg_quarter_neg_half`, `one_add_pos_neg_quarter_neg_half`,
      `nonExtensibility_neg_quarter_neg_half`.
  - ,  (Section 3.1):
    -  (Definition 1): `isCompletelyMonotoneOnIoi_iff_iteratedDeriv`,
      `IsStrictlyCompletelyMonotoneOnIoi`, `isStrictlyCompletelyMonotoneOnIoi_def`,
      `isStrictlyCompletelyMonotoneOnIoi_iff`,
      `IsStrictlyCompletelyMonotoneOnIoi.isCompletelyMonotoneOnIoi`,
      `IsStrictlyCompletelyMonotoneOnIoi.strictMonoOn_signed_iteratedDeriv`,
      `IsStrictlyCompletelyMonotoneOnIoi.strictAntiOn_signed_iteratedDeriv`.
    - : `logDiv`, `logDiv_def`, `logDiv_apply`, `logDiv_eq_integral`,
      `contDiffOn_logDiv_Ioi`, `signed_iteratedDeriv_logDiv_eq_integral`,
      `signed_iteratedDeriv_logDiv_pos`, `isStrictlyCompletelyMonotoneOnIoi_logDiv`,
      `isCompletelyMonotoneOnIoi_logDiv`.
    - : `tendsto_signed_iteratedDeriv_logDiv_nhdsGT_zero`,
      `tendsto_signed_iteratedDeriv_logDiv_eq`.
    -  (Theorem 1): `dividedDiff_eq_sum_div`, `exists_mem_Ioo_dividedDiff_eq`.
  -  (Section 3.2):
    -  and deduction of :
      `sum_div_prod_sub_rev_eq_signed_dividedDiff`,
      `prod_one_add_rpow_lt_exp_iff_sum_logDiv_lt`,
      `sum_logDiv_div_prod_sub_lt_inv_nat`,
      `prod_one_add_rpow_multivariateExp_lt_exp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_08313

open Finset Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### Part 1: Basic Inequality, Multivariate Exponents, and Planar Non-Extensibility -/

/-- For every positive real number `x > 0`, the strict inequality `1 + x < exp x` holds. -/
theorem one_add_lt_exp {x : ℝ} (hx : 0 < x) : 1 + x < Real.exp x :=
  add_comm (1 : ℝ) x ▸ Real.add_one_lt_exp hx.ne'

/-- For every nonnegative real number `x ≥ 0`, the basic inequality `1 + x ≤ exp x` holds. -/
theorem one_add_le_exp {x : ℝ} (hx : 0 ≤ x) : 1 + x ≤ Real.exp x := by
  rcases hx.eq_or_lt with rfl | hx_pos; · simp
  exact (one_add_lt_exp hx_pos).le

/-- For a nonnegative real number `x ≥ 0`, equality `1 + x = exp x` holds if and only if `x = 0`. -/
theorem one_add_eq_exp_iff {x : ℝ} (hx : 0 ≤ x) : 1 + x = Real.exp x ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases hx.eq_or_lt with rfl | hx_pos; · rfl
  exact absurd h (one_add_lt_exp hx_pos).ne

/-- The multivariate Lagrange-type exponent
`a_i = (∏_{j ≠ i} x_j) / (∏_{j ≠ i} (x_j - x_i))` associated to a tuple `x : Fin n → ℝ` at
index `i : Fin n`. -/
noncomputable def multivariateExp {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∏ j ∈ Finset.univ.erase i, x j) / ∏ j ∈ Finset.univ.erase i, (x j - x i)

/-- Unapplied definitional unfolding for `multivariateExp`. -/
theorem multivariateExp_def {n : ℕ} : multivariateExp (n := n) = fun x i ↦
    (∏ j ∈ Finset.univ.erase i, x j) / ∏ j ∈ Finset.univ.erase i, (x j - x i) := rfl

/-- Pointwise evaluation formula for `multivariateExp`. -/
@[simp, grind =] theorem multivariateExp_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    multivariateExp x i =
      (∏ j ∈ Finset.univ.erase i, x j) / ∏ j ∈ Finset.univ.erase i, (x j - x i) := rfl

/-- For `n = 1`, the empty-product convention gives `multivariateExp x i = 1`. -/
@[simp high] theorem multivariateExp_fin_one (x : Fin 1 → ℝ) (i : Fin 1) :
    multivariateExp x i = 1 := by
  have hempty : (Finset.univ : Finset (Fin 1)).erase i = ∅ := by
    ext j; simp [Fin.eq_zero j, Fin.eq_zero i]
  rw [multivariateExp_apply, hempty]; simp

/-- When `x : Fin n → ℝ` is injective, the denominator product `∏_{j ≠ i} (x_j - x_i)` is
nonzero at every index `i`. -/
theorem prod_sub_erase_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x) (i : Fin n) :
    (∏ j ∈ Finset.univ.erase i, (x j - x i)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hj ↦
    sub_ne_zero.mpr (hx.ne (Finset.mem_erase.mp hj).1)

/-- Reindexing the tuple `x` along an equivalence `e : Fin m ≃ Fin n` transports
`multivariateExp` accordingly. -/
theorem multivariateExp_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (x : Fin n → ℝ) (i : Fin m) :
    multivariateExp (x ∘ e) i = multivariateExp x (e i) := by
  simp only [multivariateExp_apply, Function.comp_apply]
  congr 1 <;> exact Finset.prod_equiv e (by simp [e.injective.eq_iff]) (fun _ _ ↦ rfl)

/-- `multivariateExp` is invariant under scaling all coordinates by a nonzero real constant `c`. -/
theorem multivariateExp_const_mul {n : ℕ} {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) (i : Fin n) :
    multivariateExp (fun j ↦ c * x j) i = multivariateExp x i := by
  rw [multivariateExp_apply, multivariateExp_apply]
  have hnum : (∏ j ∈ Finset.univ.erase i, c * x j) =
      c ^ #(Finset.univ.erase i) * ∏ j ∈ Finset.univ.erase i, x j := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hden : (∏ j ∈ Finset.univ.erase i, (c * x j - c * x i)) =
      c ^ #(Finset.univ.erase i) * ∏ j ∈ Finset.univ.erase i, (x j - x i) := by
    have hsub : ∀ j : Fin n, c * x j - c * x i = c * (x j - x i) := fun j ↦ by ring
    simp_rw [hsub]; rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

/-- If `x : Fin n → ℝ` is injective and `x i = 0`, then `multivariateExp x i = 1`. -/
theorem multivariateExp_of_eq_zero_self {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {i : Fin n} (hi : x i = 0) :
    multivariateExp x i = 1 := by
  have hnum_eq : (∏ j ∈ Finset.univ.erase i, x j) = ∏ j ∈ Finset.univ.erase i, (x j - x i) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [hi, sub_zero]
  rw [multivariateExp_apply, hnum_eq, div_self (prod_sub_erase_ne_zero hx i)]

/-- If `x i₀ = 0`, then `multivariateExp x i = 0` at every other index `i ≠ i₀`. -/
theorem multivariateExp_of_eq_zero_ne {n : ℕ} {x : Fin n → ℝ} {i₀ i : Fin n} (hi₀ : x i₀ = 0)
    (hne : i ≠ i₀) :
    multivariateExp x i = 0 := by
  rw [multivariateExp_apply,
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₀⟩) hi₀, zero_div]

/-- Explicit formula for `multivariateExp` on `Fin 2` at index `0`. -/
private theorem multivariateExp_fin_two_zero (x : Fin 2 → ℝ) :
    multivariateExp x 0 = x 1 / (x 1 - x 0) := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  simp [multivariateExp_apply, herase]

/-- Explicit formula for `multivariateExp` on `Fin 2` at index `1`. -/
private theorem multivariateExp_fin_two_one (x : Fin 2 → ℝ) :
    multivariateExp x 1 = x 0 / (x 0 - x 1) := by
  have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp [multivariateExp_apply, herase]

/-- At `(x₁, x₂) = (2, -2)`, the second factor has negative base `1 + x₂ = -1 < 0` with half-integer
exponent `a₂ = 1 / 2`, so `(1 + x₂) ^ a₂` is not defined in the elementary real sense. -/
theorem nonExtensibility_two_neg_two :
    multivariateExp (![2, -2] : Fin 2 → ℝ) 1 = 1 / 2 ∧
      1 + (![2, -2] : Fin 2 → ℝ) 1 < 0 := by
  rw [multivariateExp_fin_two_one]; norm_num

/-- At `(x₁, x₂) = (0, -1)`, the second factor has vanishing base `1 + x₂ = 0` together with
vanishing exponent `a₂ = 0`, yielding the indeterminate `0 ^ 0` form. -/
theorem nonExtensibility_zero_neg_one :
    multivariateExp (![0, -1] : Fin 2 → ℝ) 1 = 0 ∧
      1 + (![0, -1] : Fin 2 → ℝ) 1 = 0 := by
  rw [multivariateExp_fin_two_one]; norm_num

/-- The planar pair `(1, -1/2)` has distinct coordinates. -/
theorem injective_one_neg_half :
    Function.Injective (![1, -(1 / 2 : ℝ)] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

/-- Both bases `1 + x_i` are strictly positive at `(x₁, x₂) = (1, -1/2)`. -/
theorem one_add_pos_one_neg_half :
    ∀ i : Fin 2, 0 < 1 + (![1, -(1 / 2 : ℝ)] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

/-- At `(x₁, x₂) = (1, -1/2)`, even though the entries are distinct and every base `1 + x_i` is
strictly positive, the multivariate inequality reverses strictly:
`exp (-1/4) < 2 ^ (-1/3)`. -/
theorem nonExtensibility_one_neg_half :
    Real.exp ((1 / (2 : ℝ)) * ∏ i : Fin 2, (![1, -(1 / 2 : ℝ)] : Fin 2 → ℝ) i) <
      ∏ i : Fin 2,
        (1 + (![1, -(1 / 2 : ℝ)] : Fin 2 → ℝ) i) ^
          multivariateExp (![1, -(1 / 2 : ℝ)] : Fin 2 → ℝ) i := by
  let x : Fin 2 → ℝ := ![1, -(1 / 2 : ℝ)]
  change Real.exp ((1 / (2 : ℝ)) * ∏ i : Fin 2, x i) <
    ∏ i : Fin 2, (1 + x i) ^ multivariateExp x i
  rw [Fin.prod_univ_two, Fin.prod_univ_two, multivariateExp_fin_two_zero,
    multivariateExp_fin_two_one]
  change Real.exp ((1 / (2 : ℝ)) * (1 * -(1 / 2 : ℝ))) <
    (1 + 1) ^ (-(1 / 2 : ℝ) / (-(1 / 2 : ℝ) - 1)) *
      (1 + -(1 / 2 : ℝ)) ^ ((1 : ℝ) / (1 - -(1 / 2 : ℝ)))
  have hexp_lhs : (1 / (2 : ℝ)) * (1 * -(1 / 2 : ℝ)) = -(1 / 4 : ℝ) := by norm_num
  have hrhs_eq : ((1 : ℝ) + 1) ^ (-(1 / 2 : ℝ) / (-(1 / 2 : ℝ) - 1)) *
      ((1 : ℝ) + -(1 / 2 : ℝ)) ^ ((1 : ℝ) / (1 - -(1 / 2 : ℝ))) = (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    have ha0 : -(1 / 2 : ℝ) / (-(1 / 2 : ℝ) - 1) = (1 / 3 : ℝ) := by norm_num
    have ha1 : (1 : ℝ) / (1 - -(1 / 2 : ℝ)) = (2 / 3 : ℝ) := by norm_num
    have hb0 : (1 : ℝ) + 1 = 2 := by norm_num
    have hb1 : (1 : ℝ) + -(1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [ha0, ha1, hb0, hb1, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [hexp_lhs, hrhs_eq]
  have hexp3 : (16 : ℝ) < Real.exp 3 :=
    (by norm_num [Finset.sum_range_succ, Nat.factorial] :
      (16 : ℝ) < ∑ k ∈ Finset.range 6, (3 : ℝ) ^ k / (k.factorial : ℝ)).trans_le
      (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 6)
  have hpow_lt : (Real.exp (-(1 / 4 : ℝ))) ^ (12 : ℕ) < ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ (12 : ℕ) := by
    rw [← Real.exp_nat_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have he1 : (12 : ℕ) * -(1 / 4 : ℝ) = -3 := by norm_num
    have he2 : -(1 / 3 : ℝ) * (12 : ℕ) = (-4 : ℝ) := by norm_num
    have h2_4 : (2 : ℝ) ^ (-4 : ℝ) = (16 : ℝ)⁻¹ := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    rw [he1, he2, Real.exp_neg, h2_4]
    exact inv_strictAnti₀ (by norm_num : (0 : ℝ) < 16) hexp3
  by_contra hle; push Not at hle
  linarith [pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hle 12]

/-- The planar pair `(-1/4, -1/2)` has distinct coordinates. -/
theorem injective_neg_quarter_neg_half :
    Function.Injective (![-(1 / 4 : ℝ), -(1 / 2 : ℝ)] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Both bases `1 + x_i` are strictly positive at `(x₁, x₂) = (-1/4, -1/2)`. -/
theorem one_add_pos_neg_quarter_neg_half :
    ∀ i : Fin 2, 0 < 1 + (![-(1 / 4 : ℝ), -(1 / 2 : ℝ)] : Fin 2 → ℝ) i := by
  intro i; fin_cases i <;> norm_num

/-- At `(x₁, x₂) = (-1/4, -1/2)`, both entries are negative with positive bases `1 + x_i > 0`,
and the multivariate inequality again reverses strictly: `exp (1/16) < 9/8`. -/
theorem nonExtensibility_neg_quarter_neg_half :
    Real.exp ((1 / (2 : ℝ)) * ∏ i : Fin 2, (![-(1 / 4 : ℝ), -(1 / 2 : ℝ)] : Fin 2 → ℝ) i) <
      ∏ i : Fin 2,
        (1 + (![-(1 / 4 : ℝ), -(1 / 2 : ℝ)] : Fin 2 → ℝ) i) ^
          multivariateExp (![-(1 / 4 : ℝ), -(1 / 2 : ℝ)] : Fin 2 → ℝ) i := by
  let x : Fin 2 → ℝ := ![-(1 / 4 : ℝ), -(1 / 2 : ℝ)]
  change Real.exp ((1 / (2 : ℝ)) * ∏ i : Fin 2, x i) <
    ∏ i : Fin 2, (1 + x i) ^ multivariateExp x i
  rw [Fin.prod_univ_two, Fin.prod_univ_two, multivariateExp_fin_two_zero,
    multivariateExp_fin_two_one]
  change Real.exp ((1 / (2 : ℝ)) * (-(1 / 4 : ℝ) * -(1 / 2 : ℝ))) <
    (1 + -(1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ) / (-(1 / 2 : ℝ) - -(1 / 4 : ℝ))) *
      (1 + -(1 / 2 : ℝ)) ^ (-(1 / 4 : ℝ) / (-(1 / 4 : ℝ) - -(1 / 2 : ℝ)))
  have hexp_lhs : (1 / (2 : ℝ)) * (-(1 / 4 : ℝ) * -(1 / 2 : ℝ)) = (1 / 16 : ℝ) := by norm_num
  have hrhs_val : (1 + -(1 / 4 : ℝ)) ^ (-(1 / 2 : ℝ) / (-(1 / 2 : ℝ) - -(1 / 4 : ℝ))) *
      (1 + -(1 / 2 : ℝ)) ^ (-(1 / 4 : ℝ) / (-(1 / 4 : ℝ) - -(1 / 2 : ℝ))) = (9 / 8 : ℝ) := by
    have ha0 : -(1 / 2 : ℝ) / (-(1 / 2 : ℝ) - -(1 / 4 : ℝ)) = (2 : ℝ) := by norm_num
    have ha1 : -(1 / 4 : ℝ) / (-(1 / 4 : ℝ) - -(1 / 2 : ℝ)) = (-1 : ℝ) := by norm_num
    rw [ha0, ha1]; norm_num
  rw [hexp_lhs, hrhs_val]
  have hpow_lt : (Real.exp (1 / 16 : ℝ)) ^ (16 : ℕ) < (9 / 8 : ℝ) ^ (16 : ℕ) := by
    rw [← Real.exp_nat_mul]
    have he1 : (16 : ℕ) * (1 / 16 : ℝ) = 1 := by norm_num
    rw [he1]; exact Real.exp_one_lt_d9.trans (by norm_num)
  by_contra hle; push Not at hle
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 8) hle 16]

/-! ### Part 2: Completely Monotone Functions, `logDiv`, and Boundary Limits -/

/-- If `g : ℝ → ℝ` is `C^m` on an open set `s` with `k < m`, then `iteratedDeriv k g` has ordinary
derivative `iteratedDeriv (k + 1) g x` at every `x ∈ s`. -/
private theorem hasDerivAt_iteratedDeriv_of_isOpen {s : Set ℝ} (hs : IsOpen s) {m : WithTop ℕ∞}
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ m g s) {k : ℕ} (hk : (k : WithTop ℕ∞) < m) {x : ℝ}
    (hx : x ∈ s) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k + 1) g x) x := by
  have hnhds : s ∈ 𝓝 x := hs.mem_nhds hx
  have hwithin : HasDerivAt (iteratedDerivWithin k g s) (iteratedDerivWithin (k + 1) g s x) x :=
    hg.hasDerivAt_iteratedDerivWithin hk hnhds
  rw [iteratedDerivWithin_of_isOpen hs hx] at hwithin
  refine hwithin.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with y hy
  exact (iteratedDerivWithin_of_isOpen hs hy).symm

/-- Complete monotonicity on `(0, ∞)` (`TauCeti.IsCompletelyMonotoneOnIoi`) is equivalent to
smoothness on `(0, ∞)` together with `0 ≤ (-1)^n f^{(n)}(x)` for all `n : ℕ` and `x > 0`. -/
theorem isCompletelyMonotoneOnIoi_iff_iteratedDeriv (f : ℝ → ℝ) :
    TauCeti.IsCompletelyMonotoneOnIoi f ↔ ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
      ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n f x := Iff.rfl

/-- Strict complete monotonicity on `(0, ∞)`: `f` is `C^∞` on `(0, ∞)` and its iterated derivatives
satisfy `0 < (-1)^n f^{(n)}(x)` for every `n : ℕ` and `x > 0`. -/
def IsStrictlyCompletelyMonotoneOnIoi (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧ ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 < (-1 : ℝ) ^ n * iteratedDeriv n f x

/-- Unapplied definitional unfolding for `IsStrictlyCompletelyMonotoneOnIoi`. -/
theorem isStrictlyCompletelyMonotoneOnIoi_def : IsStrictlyCompletelyMonotoneOnIoi = fun f ↦
    ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
      ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 < (-1 : ℝ) ^ n * iteratedDeriv n f x := rfl

/-- Unfolds `IsStrictlyCompletelyMonotoneOnIoi f` to smoothness on `(0, ∞)` and strict alternating
signs of iterated derivatives. -/
@[simp, grind =] theorem isStrictlyCompletelyMonotoneOnIoi_iff {f : ℝ → ℝ} :
    IsStrictlyCompletelyMonotoneOnIoi f ↔ ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
      ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 < (-1 : ℝ) ^ n * iteratedDeriv n f x := Iff.rfl

/-- Every strictly completely monotone function on `(0, ∞)` is completely monotone on `(0, ∞)`. -/
theorem IsStrictlyCompletelyMonotoneOnIoi.isCompletelyMonotoneOnIoi {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyMonotoneOnIoi f) : TauCeti.IsCompletelyMonotoneOnIoi f :=
  ⟨hf.1, fun n x hx ↦ (hf.2 n x hx).le⟩

/-- If `f` is strictly completely monotone on `(0, ∞)`, then `x ↦ (-1)^(n + 1) f^{(n)}(x)` is
strictly increasing on `(0, ∞)` for every `n : ℕ`. -/
theorem IsStrictlyCompletelyMonotoneOnIoi.strictMonoOn_signed_iteratedDeriv {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyMonotoneOnIoi f) (n : ℕ) :
    StrictMonoOn (fun x ↦ (-1 : ℝ) ^ (n + 1) * iteratedDeriv n f x) (Set.Ioi 0) := by
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ (-1 : ℝ) ^ (n + 1) * iteratedDeriv n f y)
        ((-1 : ℝ) ^ (n + 1) * iteratedDeriv (n + 1) f x) x := fun x hx ↦
    (hasDerivAt_iteratedDeriv_of_isOpen isOpen_Ioi hf.1
      (by exact_mod_cast ENat.natCast_lt_top n) hx).const_mul ((-1 : ℝ) ^ (n + 1))
  have hcont : ContinuousOn (fun x ↦ (-1 : ℝ) ^ (n + 1) * iteratedDeriv n f x) (Set.Ioi 0) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]; intro x hx; rw [(hderiv x hx).deriv]; exact hf.2 (n + 1) x hx

/-- If `f` is strictly completely monotone on `(0, ∞)`, then `x ↦ (-1)^n f^{(n)}(x)` is strictly
decreasing on `(0, ∞)` for every `n : ℕ`. -/
theorem IsStrictlyCompletelyMonotoneOnIoi.strictAntiOn_signed_iteratedDeriv {f : ℝ → ℝ}
    (hf : IsStrictlyCompletelyMonotoneOnIoi f) (n : ℕ) :
    StrictAntiOn (fun x ↦ (-1 : ℝ) ^ n * iteratedDeriv n f x) (Set.Ioi 0) := by
  have hneg := (hf.strictMonoOn_signed_iteratedDeriv n).neg
  have heq : (fun x ↦ -((-1 : ℝ) ^ (n + 1) * iteratedDeriv n f x)) =
      fun x ↦ (-1 : ℝ) ^ n * iteratedDeriv n f x := by ext x; ring
  rwa [heq] at hneg

/-- The logarithmic difference quotient `f(x) = log(1 + x) / x`. -/
noncomputable def logDiv (x : ℝ) : ℝ := Real.log (1 + x) / x

/-- Unapplied definitional unfolding for `logDiv`. -/
theorem logDiv_def : logDiv = fun x ↦ Real.log (1 + x) / x := rfl

/-- Pointwise evaluation formula for `logDiv`. -/
@[simp, grind =] theorem logDiv_apply (x : ℝ) : logDiv x = Real.log (1 + x) / x := rfl

/-- `logDiv` is smooth (`C^∞`) on `(0, ∞)`. -/
theorem contDiffOn_logDiv_Ioi : ContDiffOn ℝ ∞ logDiv (Set.Ioi 0) := by
  rw [logDiv_def]
  refine ContDiffOn.div ?_ contDiffOn_id (fun x hx ↦ (mem_Ioi.mp hx).ne')
  exact (contDiffOn_const.add contDiffOn_id).log fun x hx ↦ by
    simp only [id_eq]; linarith [mem_Ioi.mp hx]

/-- Continuity of the kernel `t ↦ t^n / (1 + t x)^(n + 1)` on `uIcc 0 1` for `x > 0`. -/
private theorem continuousOn_kernel (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun t : ℝ ↦ t ^ n / (1 + t * x) ^ (n + 1)) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  exact (Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
    fun t ht ↦ pow_ne_zero (n + 1) (by nlinarith [ht.1])

/-- For every `x > 0`, `log(1 + x) / x = ∫₀¹ (1 + t x)⁻¹ dt`. -/
theorem logDiv_eq_integral {x : ℝ} (hx : 0 < x) :
    logDiv x = ∫ t in (0 : ℝ)..1, (1 + t * x)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ Real.log (1 + s * x) / x) ((1 + t * x)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 + t * x := by nlinarith [ht.1]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s * x) x t := by
      simpa using ((hasDerivAt_id t).mul_const x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s * x) / x) ((x / (1 + t * x)) / x) t :=
      (h1.log hpos.ne').div_const x
    have hsimp : (x / (1 + t * x)) / x = (1 + t * x)⁻¹ := by
      rw [div_right_comm, div_self hx.ne', one_div]
    rwa [hsimp] at h2
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 + t * x)⁻¹) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact (Continuous.continuousOn (by fun_prop)).inv₀ fun t ht ↦ by nlinarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [logDiv_apply]

/-- Auxiliary kernel integral `I_n(x) = ∫₀¹ t^n / (1 + t x)^(n + 1) dt`. -/
private noncomputable def logDivKernelIntegral (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t ^ n / (1 + t * x) ^ (n + 1)

/-- Differentiation under the integral sign for `logDivKernelIntegral`: for every `n : ℕ` and
`x₀ > 0`, `I_n'(x₀) = -(n + 1) I_{n + 1}(x₀)`. -/
private theorem hasDerivAt_logDivKernelIntegral (n : ℕ) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (logDivKernelIntegral n)
      (-((n + 1 : ℝ) * logDivKernelIntegral (n + 1) x₀)) x₀ := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ n / (1 + t * x) ^ (n + 1)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -((n + 1 : ℝ) * (t ^ (n + 1) / (1 + t * x) ^ (n + 2)))
  have hs : Set.Ioi (0 : ℝ) ∈ 𝓝 x₀ := isOpen_Ioi.mem_nhds hx₀
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [hs] with x hx
    exact ((continuousOn_kernel n hx).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  have hF_int : IntervalIntegrable (F x₀) volume 0 1 :=
    (continuousOn_kernel n hx₀).intervalIntegrable
  have hF'_cont : ContinuousOn (F' x₀) (Set.uIcc 0 1) :=
    ContinuousOn.neg (continuousOn_const.mul (continuousOn_kernel (n + 1) hx₀))
  have hF'_meas : AEStronglyMeasurable (F' x₀) (volume.restrict (Set.uIoc 0 1)) :=
    (hF'_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ x ∈ Set.Ioi (0 : ℝ),
      ‖F' x t‖ ≤ (n + 1 : ℝ) := by
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hx_pos : 0 < x := hx
    have hden_ge : (1 : ℝ) ≤ (1 + t * x) ^ (n + 2) := one_le_pow₀ (by nlinarith [ht.1])
    have hnum_le : t ^ (n + 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hfrac_nonneg : 0 ≤ t ^ (n + 1) / (1 + t * x) ^ (n + 2) :=
      div_nonneg (pow_nonneg ht.1.le _) (by positivity)
    have hfrac_le : t ^ (n + 1) / (1 + t * x) ^ (n + 2) ≤ 1 :=
      div_le_one_of_le₀ (hnum_le.trans hden_ge) (by positivity)
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hfrac_nonneg)]
    nlinarith
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun y ↦ F y t) (F' x t) x := by
    refine Filter.Eventually.of_forall fun t ht x hx ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hx_pos : 0 < x := hx
    have hbase_pos : 0 < 1 + t * x := by nlinarith [ht.1]
    have hlin : HasDerivAt (fun y : ℝ ↦ 1 + t * y) t x := by
      simpa using ((hasDerivAt_id x).const_mul t).const_add (1 : ℝ)
    have hdiv := (hasDerivAt_const x (t ^ n)).div (hlin.pow (n + 1))
      (pow_ne_zero (n + 1) hbase_pos.ne')
    have hval_eq : (0 * (1 + t * x) ^ (n + 1) -
        t ^ n * (↑(n + 1) * (1 + t * x) ^ (n + 1 - 1) * t)) /
        ((1 + t * x) ^ (n + 1)) ^ 2 = F' x t := by
      dsimp only [F']
      rw [Nat.add_sub_cancel]
      have hne : 1 + t * x ≠ 0 := hbase_pos.ne'
      push_cast; field_simp; ring
    exact (hval_eq ▸ hdiv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2
  have hint_eq : (∫ t in (0 : ℝ)..1, F' x₀ t) =
      -((n + 1 : ℝ) * logDivKernelIntegral (n + 1) x₀) := by
    dsimp only [F', logDivKernelIntegral]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  rwa [hint_eq] at hmain

/-- Pointwise formula for the `n`-th iterated derivative of `logDiv` on `(0, ∞)`. -/
private theorem iteratedDeriv_logDiv_eq_signed_integral (n : ℕ) :
    ∀ {x : ℝ}, 0 < x →
      iteratedDeriv n logDiv x = (-1 : ℝ) ^ n * (n.factorial : ℝ) * logDivKernelIntegral n x := by
  induction n with
  | zero =>
    intro x hx
    rw [iteratedDeriv_zero, logDiv_eq_integral hx]
    simp [logDivKernelIntegral]
  | succ n ih =>
    intro x hx
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n logDiv =ᶠ[𝓝 x]
        fun y ↦ (-1 : ℝ) ^ n * (n.factorial : ℝ) * logDivKernelIntegral n y := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using ih hy
    have hd : HasDerivAt (iteratedDeriv n logDiv)
        ((-1 : ℝ) ^ n * (n.factorial : ℝ) *
          (-((n + 1 : ℝ) * logDivKernelIntegral (n + 1) x))) x :=
      ((hasDerivAt_logDivKernelIntegral n hx).const_mul
        ((-1 : ℝ) ^ n * (n.factorial : ℝ))).congr_of_eventuallyEq hev
    rw [hd.deriv, Nat.factorial_succ]; push_cast; ring

/-- Integral representation of the signed iterated derivatives of `logDiv`: for every `x > 0` and
`n : ℕ`, `(-1)^n f^{(n)}(x) = n! ∫₀¹ t^n / (1 + t x)^(n + 1) dt`. -/
theorem signed_iteratedDeriv_logDiv_eq_integral {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (-1 : ℝ) ^ n * iteratedDeriv n logDiv x =
      (n.factorial : ℝ) * ∫ t in (0 : ℝ)..1, t ^ n / (1 + t * x) ^ (n + 1) := by
  rw [iteratedDeriv_logDiv_eq_signed_integral n hx]
  have hsign : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (n.factorial : ℝ) * logDivKernelIntegral n x) =
      ((-1 : ℝ) * (-1 : ℝ)) ^ n * (n.factorial : ℝ) * logDivKernelIntegral n x := by
    rw [mul_pow]; ring
  rw [hsign]
  norm_num [logDivKernelIntegral]

/-- Every signed iterated derivative `(-1)^n f^{(n)}(x)` of `logDiv` is strictly positive on
`(0, ∞)`. -/
theorem signed_iteratedDeriv_logDiv_pos {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv n logDiv x := by
  rw [signed_iteratedDeriv_logDiv_eq_integral hx n]
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hint_pos : 0 < ∫ t in (0 : ℝ)..1, t ^ n / (1 + t * x) ^ (n + 1) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (continuousOn_kernel n hx).intervalIntegrable
      (fun t ht ↦ div_pos (pow_pos ht.1 n) (pow_pos (by nlinarith [ht.1]) (n + 1))) zero_lt_one
  exact mul_pos hfac hint_pos

/-- The function `logDiv(x) = log(1 + x) / x` is strictly completely monotone on `(0, ∞)`. -/
theorem isStrictlyCompletelyMonotoneOnIoi_logDiv :
    IsStrictlyCompletelyMonotoneOnIoi logDiv :=
  ⟨contDiffOn_logDiv_Ioi, fun n _ hx ↦ signed_iteratedDeriv_logDiv_pos hx n⟩

/-- The function `logDiv(x) = log(1 + x) / x` is completely monotone on `(0, ∞)` in the sense of
`TauCeti.IsCompletelyMonotoneOnIoi`. -/
theorem isCompletelyMonotoneOnIoi_logDiv :
    TauCeti.IsCompletelyMonotoneOnIoi logDiv :=
  isStrictlyCompletelyMonotoneOnIoi_logDiv.isCompletelyMonotoneOnIoi

/-- Right-hand limit of `(-1)^n f^{(n)}(x)` as `x → 0⁺` in integral form:
`lim_{x → 0⁺} (-1)^n (logDiv)^{(n)}(x) = n! ∫₀¹ t^n dt`. -/
theorem tendsto_signed_iteratedDeriv_logDiv_nhdsGT_zero (n : ℕ) :
    Filter.Tendsto (fun x ↦ (-1 : ℝ) ^ n * iteratedDeriv n logDiv x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((n.factorial : ℝ) * ∫ t in (0 : ℝ)..1, t ^ n)) := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ t ^ n / (1 + t * x) ^ (n + 1)
  have hF_meas : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      AEStronglyMeasurable (F x) (volume.restrict (Set.uIoc 0 1)) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact ((continuousOn_kernel n hx).mono Set.uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc
  have h_bound : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 → ‖F x t‖ ≤ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hden_ge : (1 : ℝ) ≤ (1 + t * x) ^ (n + 1) := one_le_pow₀ (by nlinarith [ht.1])
    have hnum_le : t ^ n ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hnonneg : 0 ≤ F x t := div_nonneg (pow_nonneg ht.1.le n) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact div_le_one_of_le₀ (hnum_le.trans hden_ge) (by positivity)
  have h_lim : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      Filter.Tendsto (fun x ↦ F x t) (nhdsWithin 0 (Set.Ioi 0)) (nhds (t ^ n)) := by
    refine Filter.Eventually.of_forall fun t _ ↦ ?_
    have hcont : ContinuousAt (fun x : ℝ ↦ F x t) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by simp)
      exact (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow (n + 1)
    have h0 : F 0 t = t ^ n := by simp [F]
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint_tendsto :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1 : ℝ))
      hF_meas h_bound intervalIntegrable_const h_lim
  have hmul := tendsto_const_nhds.mul hint_tendsto (a := (n.factorial : ℝ))
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (signed_iteratedDeriv_logDiv_eq_integral hx n).symm

/-- Closed-form right-hand limit `lim_{x → 0⁺} (-1)^n (logDiv)^{(n)}(x) = n! / (n + 1)`. -/
theorem tendsto_signed_iteratedDeriv_logDiv_eq (n : ℕ) :
    Filter.Tendsto (fun x ↦ (-1 : ℝ) ^ n * iteratedDeriv n logDiv x)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((n.factorial : ℝ) / (n + 1 : ℝ))) := by
  have hint_pow : (∫ t in (0 : ℝ)..1, t ^ n) = 1 / (n + 1 : ℝ) := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s ^ (n + 1) / (n + 1 : ℝ)) (t ^ n) t := by
      intro t _
      have hd := (hasDerivAt_pow (n + 1) t).div_const (n + 1 : ℝ)
      rw [Nat.add_sub_cancel] at hd
      have hsimp : ((n + 1 : ℕ) : ℝ) * t ^ n / (n + 1 : ℝ) = t ^ n := by
        push_cast; exact mul_div_cancel_left₀ (t ^ n) (by positivity)
      rwa [hsimp] at hd
    have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ n) volume 0 1 :=
      (continuous_pow n).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  have hval : (n.factorial : ℝ) * ∫ t in (0 : ℝ)..1, t ^ n = (n.factorial : ℝ) / (n + 1 : ℝ) := by
    rw [hint_pow, mul_one_div]
  rw [← hval]
  exact tendsto_signed_iteratedDeriv_logDiv_nhdsGT_zero n

/-! ### Part 3: Cauchy--Popoviciu Mean Value Theorem for Divided Differences -/

/-- Ratio-sum representation of `Lagrange.dividedDiff`:
`[x₁, ..., xₙ; f] = ∑ i, f (x i) / ∏_{j ≠ i} (x i - x j)`. -/
theorem dividedDiff_eq_sum_div {n : ℕ} (x : Fin n → ℝ) (f : ℝ → ℝ) :
    Lagrange.dividedDiff x f =
      ∑ i : Fin n, f (x i) / ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  rw [Lagrange.dividedDiff_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_eq_mul_inv, Finset.prod_inv_distrib]

/-- Permutation invariance of `Lagrange.dividedDiff` along any equivalence of node indices. -/
private theorem dividedDiff_comp_equiv {m n : ℕ} (e : Fin m ≃ Fin n) (x : Fin n → ℝ)
    (f : ℝ → ℝ) :
    Lagrange.dividedDiff (x ∘ e) f = Lagrange.dividedDiff x f := by
  simp only [Lagrange.dividedDiff_apply, Function.comp_apply]
  refine Finset.sum_equiv e (by simp) fun i _ ↦ ?_
  congr 1
  exact Finset.prod_equiv e (by simp [e.injective.eq_iff]) (fun _ _ ↦ rfl)

/-- Interior iterated Rolle's theorem on an open interval `(m, M)`: if `h : ℝ → ℝ` is `C^{r + k}`
on `(m, M)` and `iteratedDeriv r h` vanishes at `k + 1` strictly increasing points inside `(m, M)`,
then `iteratedDeriv (r + k) h` vanishes at some `x₀ ∈ (m, M)`. -/
private theorem exists_iteratedDeriv_eq_zero_on_Ioo {m M : ℝ} {h : ℝ → ℝ} :
    ∀ {k r : ℕ} {z : Fin (k + 1) → ℝ}, StrictMono z → (∀ i, z i ∈ Set.Ioo m M) →
      ContDiffOn ℝ (r + k : ℕ) h (Set.Ioo m M) → (∀ i, iteratedDeriv r h (z i) = 0) →
      ∃ x₀ ∈ Set.Ioo m M, iteratedDeriv (r + k) h x₀ = 0 := by
  intro k; induction k with
  | zero => intro r z _ hz _ hroots; exact ⟨z 0, hz 0, by simpa using hroots 0⟩
  | succ k ih =>
    intro r z hz_mono hz_mem hh hroots
    have hr_lt : ((r : ℕ) : WithTop ℕ∞) < ((r + (k + 1) : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.lt_add_of_pos_right (Nat.succ_pos k)
    have hderiv_at : ∀ t ∈ Set.Ioo m M,
        HasDerivAt (iteratedDeriv r h) (iteratedDeriv (r + 1) h t) t :=
      fun t ht ↦ hasDerivAt_iteratedDeriv_of_isOpen isOpen_Ioo hh hr_lt ht
    have hstep : ∀ i : Fin (k + 1),
        ∃ c ∈ Set.Ioo (z i.castSucc) (z i.succ), iteratedDeriv (r + 1) h c = 0 := fun i ↦ by
      have hsub_Ioo : Set.Icc (z i.castSucc) (z i.succ) ⊆ Set.Ioo m M := fun t ht ↦
        ⟨(hz_mem i.castSucc).1.trans_le ht.1, ht.2.trans_lt (hz_mem i.succ).2⟩
      have hcont : ContinuousOn (iteratedDeriv r h) (Set.Icc (z i.castSucc) (z i.succ)) :=
        fun t ht ↦ (hderiv_at t (hsub_Ioo ht)).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hc_zero⟩ := exists_deriv_eq_zero (hz_mono Fin.castSucc_lt_succ) hcont
        (by rw [hroots i.castSucc, hroots i.succ])
      rw [(hderiv_at c (hsub_Ioo (Set.Ioo_subset_Icc_self hc))).deriv] at hc_zero
      exact ⟨c, hc, hc_zero⟩
    choose z' hz' using hstep
    have hz'_mono : StrictMono z' := fun i j hij ↦
      ((hz' i).1.2.trans_le (hz_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
        (hz' j).1.1
    have hz'_mem : ∀ i : Fin (k + 1), z' i ∈ Set.Ioo m M := fun i ↦
      ⟨(hz_mem i.castSucc).1.trans (hz' i).1.1, (hz' i).1.2.trans (hz_mem i.succ).2⟩
    have hadd : (r + 1) + k = r + (k + 1) := by omega
    obtain ⟨x₀, hx₀, hx₀_zero⟩ := ih hz'_mono hz'_mem (hadd.symm ▸ hh) (fun i ↦ (hz' i).2)
    exact ⟨x₀, hx₀, hadd ▸ hx₀_zero⟩

/-- Cauchy--Popoviciu mean value theorem for divided differences: let `x : Fin n → ℝ` (`n ≥ 2`) be
pairwise distinct with minimum `m = sInf (Set.range x)` and maximum `M = sSup (Set.range x)`. If
`f` is continuous on `[m, M]` and `C^{n - 1}` on the open interval `(m, M)` (requiring no
differentiability at the endpoints `m` and `M`), then there exists `x₀ ∈ (m, M)` such that
`Lagrange.dividedDiff x f = f^{(n - 1)}(x₀) / (n - 1)!`. -/
theorem exists_mem_Ioo_dividedDiff_eq {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : Function.Injective x) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (sInf (Set.range x)) (sSup (Set.range x))))
    (hf_diff : ContDiffOn ℝ (n - 1 : ℕ) f
      (Set.Ioo (sInf (Set.range x)) (sSup (Set.range x)))) :
    ∃ x₀ ∈ Set.Ioo (sInf (Set.range x)) (sSup (Set.range x)),
      Lagrange.dividedDiff x f =
        iteratedDeriv (n - 1) f x₀ / ((n - 1).factorial : ℝ) := by
  classical
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm] at hK; subst hK
  let σ : Fin (K + 2) ≃ Fin (K + 2) := Tuple.sort x
  let y : Fin (K + 2) → ℝ := x ∘ σ
  have hy_mono : StrictMono y := Tuple.strictMono_comp_sort hx
  have hy_inj : Function.Injective y := hy_mono.injective
  have hm_eq : sInf (Set.range x) = y 0 := by
    rw [← Tuple.range_comp_sort x]
    exact IsLeast.csInf_eq ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact hy_mono.monotone (Fin.zero_le i)⟩
  have hM_eq : sSup (Set.range x) = y (Fin.last (K + 1)) := by
    rw [← Tuple.range_comp_sort x]
    exact IsGreatest.csSup_eq
      ⟨⟨Fin.last (K + 1), rfl⟩, by rintro _ ⟨i, rfl⟩; exact hy_mono.monotone (Fin.le_last i)⟩
  rw [hm_eq, hM_eq] at hf_cont hf_diff ⊢
  rw [← dividedDiff_comp_equiv σ x f]
  have hvs : Set.InjOn y (Finset.univ : Finset (Fin (K + 2))) := hy_inj.injOn
  let L : Polynomial ℝ := Lagrange.interpolate Finset.univ y (f ∘ y)
  have hL_deg_lt : L.degree < ↑(#(Finset.univ : Finset (Fin (K + 2)))) :=
    Lagrange.degree_interpolate_lt _ hvs
  have hL_natDeg : L.natDegree ≤ K + 1 := by
    rcases eq_or_ne L 0 with hL0 | hL0
    · rw [hL0]; simp
    · rw [Polynomial.degree_eq_natDegree hL0, Finset.card_univ, Fintype.card_fin,
        Nat.cast_lt] at hL_deg_lt
      exact Nat.le_of_lt_succ hL_deg_lt
  have hL_coeff : L.coeff (K + 1) = Lagrange.dividedDiff y f :=
    (Lagrange.dividedDiff_eq_coeff_interpolate hy_inj f).symm
  have h_iter_C : Polynomial.derivative^[K + 1] L =
      Polynomial.C (((K + 1).factorial : ℝ) * L.coeff (K + 1)) := by
    have hsub : L.natDegree - (K + 1) = 0 := Nat.sub_eq_zero_of_le hL_natDeg
    have hdeg : (Polynomial.derivative^[K + 1] L).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((Polynomial.natDegree_iterate_derivative L (K + 1)).trans hsub.le)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg, Polynomial.coeff_iterate_derivative, zero_add,
      Nat.descFactorial_self, nsmul_eq_mul]
  let g : ℝ → ℝ := fun t ↦ f t - L.eval t
  have hL_smooth : ContDiff ℝ (K + 1 : ℕ) (fun t : ℝ ↦ L.eval t) :=
    Lagrange.contDiff_polynomial_eval L (K + 1 : ℕ)
  have hg_cont : ContinuousOn g (Set.Icc (y 0) (y (Fin.last (K + 1)))) :=
    hf_cont.sub hL_smooth.continuous.continuousOn
  have hg_diff : ContDiffOn ℝ (K + 1 : ℕ) g (Set.Ioo (y 0) (y (Fin.last (K + 1)))) :=
    hf_diff.sub hL_smooth.contDiffOn
  have hg_roots : ∀ i : Fin (K + 2), g (y i) = 0 := fun i ↦ by
    dsimp only [g, L]
    rw [Lagrange.eval_interpolate_at_node (f ∘ y) hvs (Finset.mem_univ i), Function.comp_apply,
      sub_self]
  have hstep1 : ∀ i : Fin (K + 1),
      ∃ c ∈ Set.Ioo (y i.castSucc) (y i.succ), iteratedDeriv 1 g c = 0 := fun i ↦ by
    have hsub_Icc : Set.Icc (y i.castSucc) (y i.succ) ⊆ Set.Icc (y 0) (y (Fin.last (K + 1))) :=
      Set.Icc_subset_Icc (hy_mono.monotone (Fin.zero_le _)) (hy_mono.monotone (Fin.le_last _))
    obtain ⟨c, hc, hc_zero⟩ := exists_deriv_eq_zero (hy_mono Fin.castSucc_lt_succ)
      (hg_cont.mono hsub_Icc) (by rw [hg_roots i.castSucc, hg_roots i.succ])
    exact ⟨c, hc, by simpa [iteratedDeriv_one] using hc_zero⟩
  choose z₁ hz₁ using hstep1
  have hz₁_mono : StrictMono z₁ := fun i j hij ↦
    ((hz₁ i).1.2.trans_le (hy_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans
      (hz₁ j).1.1
  have hz₁_mem : ∀ i : Fin (K + 1), z₁ i ∈ Set.Ioo (y 0) (y (Fin.last (K + 1))) := fun i ↦
    ⟨(hy_mono.monotone (Fin.zero_le i.castSucc)).trans_lt (hz₁ i).1.1,
      (hz₁ i).1.2.trans_le (hy_mono.monotone (Fin.le_last i.succ))⟩
  have hg_diff' : ContDiffOn ℝ (1 + K : ℕ) g (Set.Ioo (y 0) (y (Fin.last (K + 1)))) := by
    simpa [Nat.add_comm 1 K] using hg_diff
  obtain ⟨x₀, hx₀, hx₀_zero⟩ :=
    exists_iteratedDeriv_eq_zero_on_Ioo hz₁_mono hz₁_mem hg_diff' (fun i ↦ (hz₁ i).2)
  rw [Nat.add_comm 1 K] at hx₀_zero
  refine ⟨x₀, hx₀, ?_⟩
  have hsub_deriv : iteratedDeriv (K + 1) g x₀ =
      iteratedDeriv (K + 1) f x₀ - iteratedDeriv (K + 1) (fun s : ℝ ↦ L.eval s) x₀ :=
    iteratedDeriv_fun_sub (hf_diff.contDiffAt (isOpen_Ioo.mem_nhds hx₀)) hL_smooth.contDiffAt
  rw [hsub_deriv, congrFun (Lagrange.iteratedDeriv_polynomial_eval L (K + 1)) x₀, h_iter_C,
    Polynomial.eval_C, hL_coeff, sub_eq_zero] at hx₀_zero
  have hfac_ne : (((K + 1).factorial : ℝ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (K + 1))
  change Lagrange.dividedDiff y f = iteratedDeriv (K + 1) f x₀ / ((K + 1).factorial : ℝ)
  rw [hx₀_zero, mul_div_cancel_left₀ _ hfac_ne]

/-! ### Part 4: Divided-Difference Bound, Multivariate Inequality, and Equality Case -/

/-- Reversing the sign of every factor `(x_j - x_i) = -(x_i - x_j)` identifies
`∑ i, f (x i) / ∏_{j ≠ i} (x_j - x_i)` with `(-1)^(n - 1) * Lagrange.dividedDiff x f` for `n > 0`.
-/
theorem sum_div_prod_sub_rev_eq_signed_dividedDiff {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (f : ℝ → ℝ) :
    (∑ i : Fin n, f (x i) / ∏ j ∈ Finset.univ.erase i, (x j - x i)) =
      (-1 : ℝ) ^ (n - 1) * Lagrange.dividedDiff x f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, dividedDiff_eq_sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard : #((Finset.univ : Finset (Fin m.succ)).erase i) = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.succ_sub_one]
  have hprod : (∏ j ∈ Finset.univ.erase i, (x j - x i)) =
      (-1 : ℝ) ^ m * ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
    have hsub : ∀ j : Fin m.succ, x j - x i = (-1 : ℝ) * (x i - x j) := fun j ↦ by ring
    simp_rw [hsub]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hsign_sq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
  have hinv_sign : ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m := inv_eq_of_mul_eq_one_right hsign_sq
  rw [hprod, div_mul_eq_div_div_swap, div_eq_mul_inv (f (x i) / _), hinv_sign, mul_comm]

/-- For pairwise distinct positive reals `x : Fin n → ℝ` (`n > 0`), the strict multivariate
exponential inequality `∏ i, (1 + x i) ^ a_i < exp ((1 / n) * ∏ i, x i)` is equivalent to the
divided-difference bound `∑ i, logDiv (x i) / ∏_{j ≠ i} (x_j - x_i) < 1 / n`. -/
theorem prod_one_add_rpow_lt_exp_iff_sum_logDiv_lt {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) <
        Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) ↔
      (∑ i : Fin n, logDiv (x i) / ∏ j ∈ Finset.univ.erase i, (x j - x i)) < (1 : ℝ) / n := by
  have hprod_exp : (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) =
      Real.exp (∑ i : Fin n, Real.log (1 + x i) * multivariateExp x i) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦
      Real.rpow_def_of_pos (by linarith [hx_pos i]) (multivariateExp x i)
  have hsum_eq : (∑ i : Fin n, Real.log (1 + x i) * multivariateExp x i) =
      (∏ k : Fin n, x k) *
        ∑ i : Fin n, logDiv (x i) / ∏ j ∈ Finset.univ.erase i, (x j - x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hden_ne : (∏ j ∈ Finset.univ.erase i, (x j - x i)) ≠ 0 :=
      prod_sub_erase_ne_zero hx_inj i
    have hxi_ne : x i ≠ 0 := (hx_pos i).ne'
    have hsplit : (∏ k : Fin n, x k) = x i * ∏ j ∈ Finset.univ.erase i, x j :=
      (Finset.mul_prod_erase Finset.univ x (Finset.mem_univ i)).symm
    refine (mul_left_inj' hden_ne).mp ?_
    rw [multivariateExp_apply, logDiv_apply, hsplit]
    field_simp [hden_ne, hxi_ne]
  have hP_pos : 0 < ∏ k : Fin n, x k := Finset.prod_pos fun k _ ↦ hx_pos k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hprod_exp, Real.exp_lt_exp, hsum_eq, one_div_mul_eq_div, lt_div_iff₀ hn_pos,
    lt_div_iff₀ hn_pos]
  constructor
  · intro hlt
    have hlt' : (∏ k : Fin n, x k) *
        ((∑ i : Fin n, logDiv (x i) / ∏ j ∈ Finset.univ.erase i, (x j - x i)) * (n : ℝ)) <
        (∏ k : Fin n, x k) * 1 := by linarith
    exact lt_of_mul_lt_mul_left hlt' hP_pos.le
  · intro hlt
    have hlt' := mul_lt_mul_of_pos_left hlt hP_pos
    linarith

/-- Strict upper bound for the signed `m`-th iterated derivative of `logDiv` by its right-hand
limit at `0⁺`: for every `m : ℕ` and `t > 0`,
`(-1)^m (logDiv)^{(m)}(t) < m! / (m + 1)`. -/
private theorem signed_iteratedDeriv_logDiv_lt_limit (m : ℕ) {t : ℝ} (ht : 0 < t) :
    (-1 : ℝ) ^ m * iteratedDeriv m logDiv t < (m.factorial : ℝ) / (m + 1 : ℝ) := by
  let g : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ m * iteratedDeriv m logDiv x
  have hanti : StrictAntiOn g (Set.Ioi 0) :=
    isStrictlyCompletelyMonotoneOnIoi_logDiv.strictAntiOn_signed_iteratedDeriv m
  have htend : Filter.Tendsto g (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((m.factorial : ℝ) / (m + 1 : ℝ))) :=
    tendsto_signed_iteratedDeriv_logDiv_eq m
  have hhalf_pos : 0 < t / 2 := half_pos ht
  have hgt : g t < g (t / 2) := hanti hhalf_pos ht (half_lt_self ht)
  have hev : ∀ᶠ y in nhdsWithin (0 : ℝ) (Set.Ioi 0), g (t / 2) ≤ g y := by
    filter_upwards [Ioo_mem_nhdsGT hhalf_pos] with y hy using (hanti hy.1 hhalf_pos hy.2).le
  exact hgt.trans_le (ge_of_tendsto htend hev)

/-- Divided-difference inequality for `logDiv`: for pairwise distinct positive reals
`x : Fin n → ℝ` (`n > 0`), `∑ i, logDiv (x i) / ∏_{j ≠ i} (x_j - x_i) < 1 / n`. -/
theorem sum_logDiv_div_prod_sub_lt_inv_nat {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    (∑ i : Fin n, logDiv (x i) / ∏ j ∈ Finset.univ.erase i, (x j - x i)) < (1 : ℝ) / n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rcases k with _ | k
  · -- Case `n = 1`: direct evaluation at `x 0 > 0`.
    have hempty : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
    rw [Fin.sum_univ_one, hempty, Finset.prod_empty, div_one]
    simpa [Nat.factorial] using signed_iteratedDeriv_logDiv_lt_limit 0 (hx_pos 0)
  · -- Case `n = k + 2 ≥ 2`: Cauchy--Popoviciu mean value theorem + strict antitonicity.
    let m_min : ℝ := sInf (Set.range x)
    let M_max : ℝ := sSup (Set.range x)
    have hm_eq : m_min = x (Tuple.sort x 0) := by
      dsimp only [m_min]
      rw [← Tuple.range_comp_sort x]
      exact IsLeast.csInf_eq
        ⟨⟨0, rfl⟩, by rintro _ ⟨i, rfl⟩; exact Tuple.monotone_sort x (Fin.zero_le i)⟩
    have hm_pos : 0 < m_min := hm_eq ▸ hx_pos (Tuple.sort x 0)
    have hIcc_sub : Set.Icc m_min M_max ⊆ Set.Ioi 0 := fun t ht ↦ hm_pos.trans_le ht.1
    have hIoo_sub : Set.Ioo m_min M_max ⊆ Set.Ioi 0 := fun t ht ↦ hm_pos.trans ht.1
    have hf_cont : ContinuousOn logDiv (Set.Icc m_min M_max) :=
      (contDiffOn_logDiv_Ioi.mono hIcc_sub).continuousOn
    have hf_diff : ContDiffOn ℝ ((k + 2) - 1 : ℕ) logDiv (Set.Ioo m_min M_max) :=
      (contDiffOn_logDiv_Ioi.mono hIoo_sub).of_le (by exact_mod_cast le_top)
    obtain ⟨x₀, hx₀_mem, hdiv⟩ :=
      exists_mem_Ioo_dividedDiff_eq (by omega : 2 ≤ k + 2) hx_inj hf_cont hf_diff
    have hx₀_pos : 0 < x₀ := hIoo_sub hx₀_mem
    rw [sum_div_prod_sub_rev_eq_signed_dividedDiff (Nat.succ_pos (k + 1)), hdiv]
    have hsub_idx : k + 2 - 1 = k + 1 := rfl
    rw [hsub_idx, ← mul_div_assoc]
    have hlt := signed_iteratedDeriv_logDiv_lt_limit (k + 1) hx₀_pos
    have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
    have hdiv_lt := div_lt_div_of_pos_right hlt hfac_pos
    have hrhs : (((k + 1).factorial : ℝ) / ((k + 1 : ℕ) + 1 : ℝ)) / ((k + 1).factorial : ℝ) =
        (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
      have hfac_ne : ((k + 1).factorial : ℝ) ≠ 0 := hfac_pos.ne'
      push_cast; field_simp [hfac_ne]; ring
    rwa [hrhs] at hdiv_lt

/-- Strict multivariate exponential inequality: for pairwise distinct positive real numbers
`x₁, ..., xₙ` (`n > 0`), `∏ i, (1 + x i) ^ a_i < exp ((1 / n) * ∏ i, x i)`. -/
theorem prod_one_add_rpow_multivariateExp_lt_exp {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx_pos : ∀ i, 0 < x i) :
    (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) <
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) :=
  (prod_one_add_rpow_lt_exp_iff_sum_logDiv_lt hn hx_inj hx_pos).mpr
    (sum_logDiv_div_prod_sub_lt_inv_nat hn hx_inj hx_pos)

/-- When `x : Fin n → ℝ` is injective and `x i₀ = 0` for some `i₀`, both sides of the multivariate
exponential inequality equal `1`, so equality holds. -/
theorem prod_one_add_rpow_multivariateExp_eq_exp_of_eq_zero {n : ℕ} {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) {i₀ : Fin n} (hi₀ : x i₀ = 0) :
    (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) =
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) := by
  have hrhs : Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) = 1 := by
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, mul_zero, Real.exp_zero]
  have hlhs : (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases h : i = i₀
    · subst h
      rw [multivariateExp_of_eq_zero_self hx_inj hi₀, hi₀, add_zero, Real.one_rpow]
    · rw [multivariateExp_of_eq_zero_ne hi₀ h, Real.rpow_zero]
  rw [hlhs, hrhs]

/-- Multivariate generalization of `1 + x ≤ exp x`: for pairwise distinct nonnegative real numbers
`x₁, ..., xₙ` (`n > 0`), `∏ i, (1 + x i) ^ a_i ≤ exp ((1 / n) * ∏ i, x i)`. -/
theorem prod_one_add_rpow_multivariateExp_le_exp {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx_nonneg : ∀ i, 0 ≤ x i) :
    (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) ≤
      Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) := by
  by_cases hzero : ∃ i : Fin n, x i = 0
  · obtain ⟨i₀, hi₀⟩ := hzero
    exact (prod_one_add_rpow_multivariateExp_eq_exp_of_eq_zero hx_inj hi₀).le
  · push Not at hzero
    have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦
      lt_of_le_of_ne (hx_nonneg i) (hzero i).symm
    exact (prod_one_add_rpow_multivariateExp_lt_exp hn hx_inj hx_pos).le

/-- Equality characterization for the multivariate exponential inequality: for pairwise distinct
nonnegative real numbers `x₁, ..., xₙ` (`n > 0`), equality
`∏ i, (1 + x i) ^ a_i = exp ((1 / n) * ∏ i, x i)` holds if and only if `x i = 0` for some `i`. -/
theorem prod_one_add_rpow_multivariateExp_eq_exp_iff {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_inj : Function.Injective x) (hx_nonneg : ∀ i, 0 ≤ x i) :
    (∏ i : Fin n, (1 + x i) ^ multivariateExp x i) =
        Real.exp ((1 / (n : ℝ)) * ∏ i : Fin n, x i) ↔
      ∃ i : Fin n, x i = 0 := by
  refine ⟨fun heq ↦ ?_, fun ⟨i₀, hi₀⟩ ↦
    prod_one_add_rpow_multivariateExp_eq_exp_of_eq_zero hx_inj hi₀⟩
  by_contra hno
  push Not at hno
  have hx_pos : ∀ i : Fin n, 0 < x i := fun i ↦
    lt_of_le_of_ne (hx_nonneg i) (hno i).symm
  exact absurd heq (prod_one_add_rpow_multivariateExp_lt_exp hn hx_inj hx_pos).ne

/-- Concrete three-variable strict benchmark on `![1, 2, 3] : Fin 3 → ℝ`. -/
theorem prod_one_add_rpow_multivariateExp_lt_exp_one_two_three :
    (∏ i : Fin 3, (1 + (![1, 2, 3] : Fin 3 → ℝ) i) ^
        multivariateExp (![1, 2, 3] : Fin 3 → ℝ) i) <
      Real.exp ((1 / (3 : ℝ)) * ∏ i : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) i) := by
  refine prod_one_add_rpow_multivariateExp_lt_exp (by decide) ?_ ?_
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i; fin_cases i <;> norm_num

/-- Concrete three-variable equality benchmark on `![0, 2, 3] : Fin 3 → ℝ`. -/
theorem prod_one_add_rpow_multivariateExp_eq_exp_zero_two_three :
    (∏ i : Fin 3, (1 + (![0, 2, 3] : Fin 3 → ℝ) i) ^
        multivariateExp (![0, 2, 3] : Fin 3 → ℝ) i) =
      Real.exp ((1 / (3 : ℝ)) * ∏ i : Fin 3, (![0, 2, 3] : Fin 3 → ℝ) i) := by
  have hinj : Function.Injective (![0, 2, 3] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hnonneg : ∀ i : Fin 3, 0 ≤ (![0, 2, 3] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  exact (prod_one_add_rpow_multivariateExp_eq_exp_iff (by decide) hinj hnonneg).mpr ⟨0, rfl⟩

end Papers.arxiv_2203_08313
