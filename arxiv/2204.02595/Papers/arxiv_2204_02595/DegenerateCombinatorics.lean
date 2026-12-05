module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, Hye Kyung Kim,
   "Normal ordering of degenerate integral powers of number operator and its applications",
   arXiv:2204.02595 (arXiv:2204.02595v1), https://arxiv.org/abs/2204.02595. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Degenerate Bell Numbers, Weyl Normal Ordering, and Dobiński Series

Algebraic, formal power-series, differential-operator, and real-analytic foundations for normal
ordering of degenerate integral powers of the number operator and its applications to degenerate
Stirling numbers of the second kind and degenerate Bell polynomials and numbers in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2204_02595.hasSum_degenerateExp_eq`,
  `Papers.arxiv_2204_02595.tsum_degenerateExp_eq`,
  `Papers.arxiv_2204_02595.hasSum_degenerateExp_one_eq`,
  `Papers.arxiv_2204_02595.tsum_degenerateExp_one_eq`,
  `Papers.arxiv_2204_02595.coeff_degExp_eq`,
  `Papers.arxiv_2204_02595.degenerateDescFactorial_zero_eq`,
  `Papers.arxiv_2204_02595.degenerateDescFactorial_one_eq`,
  `Papers.arxiv_2204_02595.degenerateDescFactorial_eq_prod`,
  `Papers.arxiv_2204_02595.degenerateDescFactorial_eq_sum_stirlingSecond`,
  `Papers.arxiv_2204_02595.descPochhammer_eval_zero`,
  `Papers.arxiv_2204_02595.descPochhammer_eval_eq_prod`,
  `Papers.arxiv_2204_02595.hasSum_degenerateBellPoly_eq`,
  `Papers.arxiv_2204_02595.tsum_degenerateBellPoly_eq`,
  `Papers.arxiv_2204_02595.exp_C_mul_degExp_sub_one_eq`,
  `Papers.arxiv_2204_02595.hasSum_degenerateBellNumber_eq`,
  `Papers.arxiv_2204_02595.tsum_degenerateBellNumber_eq`,
  `Papers.arxiv_2204_02595.exp_degExp_sub_one_eq`,
  `Papers.arxiv_2204_02595.degenerateBellPoly_eq_sum`: direct recalls of the degenerate
  exponential series, generalized and ordinary falling factorial products and Stirling basis
  expansions, and degenerate Bell polynomial and number generating series and expansions.
- `Papers.arxiv_2204_02595.degenerateBellNumber`: degenerate Bell numbers
  $\phi_{n,\lambda} = \phi_{n,\lambda}(1)$, specializations, row-sum expansions, and ring
  homomorphism naturality.
- `Papers.arxiv_2204_02595.degenerateDescFactorial_succ_shift`,
  `Papers.arxiv_2204_02595.tendsto_degenerateStirlingSecond_zero`,
  `Papers.arxiv_2204_02595.pow_eq_sum_stirlingSecond_descPochhammer`,
  `Papers.arxiv_2204_02595.degenerateStirlingSecond_succ_left`: falling-factorial shift identity,
  classical $\lambda \to 0$ limit, ordinary Stirling basis expansion, and triangular recurrence.
- `Papers.arxiv_2204_02595.hasSum_degenerateStirlingSecond_div_factorial`,
  `Papers.arxiv_2204_02595.hasSum_degenerateStirlingSecond_shift_div_factorial`,
  `Papers.arxiv_2204_02595.tsum_degenerateStirlingSecond_shift_div_factorial`,
  `Papers.arxiv_2204_02595.hasSum_subtype_ge_degenerateStirlingSecond_div_factorial`,
  `Papers.arxiv_2204_02595.tsum_subtype_ge_degenerateStirlingSecond_div_factorial`,
  `Papers.arxiv_2204_02595.hasSum_stirlingSecond_shift_div_factorial`,
  `Papers.arxiv_2204_02595.tsum_stirlingSecond_shift_div_factorial`,
  `Papers.arxiv_2204_02595.hasSum_subtype_ge_stirlingSecond_div_factorial`,
  `Papers.arxiv_2204_02595.tsum_subtype_ge_stirlingSecond_div_factorial`,
  `Papers.arxiv_2204_02595.inv_factorial_smul_degExp_sub_one_pow`,
  `Papers.arxiv_2204_02595.coeff_inv_factorial_smul_degExp_sub_one_pow`,
  `Papers.arxiv_2204_02595.inv_factorial_smul_exp_sub_one_pow`,
  `Papers.arxiv_2204_02595.tendsto_inv_factorial_mul_degenerateExp_sub_one_pow_zero`: convergent
  real and formal exponential generating series and $\lambda \to 0$ limits for degenerate and
  ordinary Stirling numbers of the second kind.
- `Papers.arxiv_2204_02595.weyl_pow_mul_pow_eq_aeval_descPochhammer`,
  `Papers.arxiv_2204_02595.weyl_number_pow_eq_sum_stirlingSecond`,
  `Papers.arxiv_2204_02595.weyl_degenerate_number_pow_eq_sum`,
  `Papers.arxiv_2204_02595.aeval_degenerateDescPochhammer_eq_prod`: normal ordering and falling
  factorial product expansion for Weyl pairs $a a^\dagger - a^\dagger a = 1$ in associative
  algebras.
- `Papers.arxiv_2204_02595.smoothRealSubmodule`, `Papers.arxiv_2204_02595.SmoothRealFun`,
  `Papers.arxiv_2204_02595.smoothDerivOp`, `Papers.arxiv_2204_02595.smoothMulXOp`,
  `Papers.arxiv_2204_02595.smoothDerivOp_comm_smoothMulXOp`,
  `Papers.arxiv_2204_02595.smoothMulXOp_pow_mul_smoothDerivOp_pow_apply`,
  `Papers.arxiv_2204_02595.aeval_smoothNumberOp_degenerateDescPochhammer_apply`,
  `Papers.arxiv_2204_02595.aeval_smoothNumberOp_degenerateDescPochhammer_apply_of_contDiff`,
  `Papers.arxiv_2204_02595.prod_smoothNumberOp_sub_apply`,
  `Papers.arxiv_2204_02595.aeval_smoothNumberOp_X_pow_apply`:
  differential realization of the canonical commutation relation on $C^\infty(\mathbb{R})$ and
  normal ordering of $(x \frac{\mathrm{d}}{\mathrm{d}x})_{n,\lambda}$ and
  $(x \frac{\mathrm{d}}{\mathrm{d}x})^k$.
- `Papers.arxiv_2204_02595.hasDerivAt_degenerateExp`,
  `Papers.arxiv_2204_02595.intervalIntegral_degenerateExp_one_sub`,
  `Papers.arxiv_2204_02595.derivative_degExp`,
  `Papers.arxiv_2204_02595.degenerateBellPoly_succ`,
  `Papers.arxiv_2204_02595.degenerateBellNumber_succ`: real and formal derivatives of the
  degenerate exponential, integral identity on $\{1 + \lambda t > 0\}$, and Bell recurrences.
- `Papers.arxiv_2204_02595.hasSum_pow_div_factorial_mul_degenerateDescFactorial`,
  `Papers.arxiv_2204_02595.degenerateBellPoly_eq_exp_neg_mul_tsum`,
  `Papers.arxiv_2204_02595.degenerateBellNumber_eq_inv_exp_one_mul_tsum`,
  `Papers.arxiv_2204_02595.hasSum_shift_pow_div_factorial_mul_degenerateDescFactorial`,
  `Papers.arxiv_2204_02595.degenerateBellPoly_eq_exp_neg_mul_tsum_shift`,
  `Papers.arxiv_2204_02595.hasSum_subtype_ge_one_pow_div_factorial_mul_degenerateDescFactorial`,
  `Papers.arxiv_2204_02595.degenerateBellPoly_eq_exp_neg_mul_tsum_subtype_ge_one`,
  `Papers.arxiv_2204_02595.degenerateBellNumber_eq_inv_exp_one_mul_tsum_shift`,
  `Papers.arxiv_2204_02595.degenerateBellNumber_eq_inv_exp_one_mul_tsum_subtype_ge_one`,
  `Papers.arxiv_2204_02595.not_summable_degenerateDescFactorial_two_one_div_factorial`:
  Dobiński-like series representations and radius-of-convergence sharpness witness.

## Source correspondence

Source file: `main.tex`:

- Section 1 (Eqs. (1)--(10)): `hasSum_degenerateExp_eq`, `tsum_degenerateExp_eq`,
  `hasSum_degenerateExp_one_eq`, `tsum_degenerateExp_one_eq`, `coeff_degExp_eq`,
  `degenerateDescFactorial_zero_eq`, `degenerateDescFactorial_one_eq`,
  `degenerateDescFactorial_eq_prod`,
  `degenerateDescFactorial_eq_sum_stirlingSecond`, `descPochhammer_eval_zero`,
  `descPochhammer_eval_eq_prod`, `hasSum_degenerateBellPoly_eq`, `tsum_degenerateBellPoly_eq`,
  `exp_C_mul_degExp_sub_one_eq`, `hasSum_degenerateBellNumber_eq`, `tsum_degenerateBellNumber_eq`,
  `exp_degExp_sub_one_eq`, `degenerateBellPoly_eq_sum`, `degenerateBellNumber`,
  `degenerateDescFactorial_succ_shift`, `tendsto_degenerateStirlingSecond_zero`,
  `pow_eq_sum_stirlingSecond_descPochhammer`, `hasSum_degenerateStirlingSecond_div_factorial`,
  `hasSum_degenerateStirlingSecond_shift_div_factorial`,
  `tsum_degenerateStirlingSecond_shift_div_factorial`,
  `hasSum_subtype_ge_degenerateStirlingSecond_div_factorial`,
  `tsum_subtype_ge_degenerateStirlingSecond_div_factorial`,
  `hasSum_stirlingSecond_shift_div_factorial`, `tsum_stirlingSecond_shift_div_factorial`,
  `hasSum_subtype_ge_stirlingSecond_div_factorial`, `tsum_subtype_ge_stirlingSecond_div_factorial`,
  `inv_factorial_smul_degExp_sub_one_pow`, `coeff_inv_factorial_smul_degExp_sub_one_pow`,
  `inv_factorial_smul_exp_sub_one_pow`, `tendsto_inv_factorial_mul_degenerateExp_sub_one_pow_zero`,
  `degenerateStirlingSecond_succ_left`, `weyl_number_pow_eq_sum_stirlingSecond`,
  `weyl_degenerate_number_pow_eq_sum`.
- Section 2 (Eqs. (19)--(20) and analytic/combinatorial engine for Eqs. (27)--(37)):
  `aeval_degenerateDescPochhammer_eq_prod`, `smoothRealSubmodule`, `SmoothRealFun`,
  `smoothDerivOp`, `smoothMulXOp`, `smoothDerivOp_comm_smoothMulXOp`,
  `aeval_smoothNumberOp_degenerateDescPochhammer_apply`, `prod_smoothNumberOp_sub_apply`,
  `aeval_smoothNumberOp_X_pow_apply`, `hasDerivAt_degenerateExp`,
  `intervalIntegral_degenerateExp_one_sub`, `derivative_degExp`, `degenerateBellPoly_succ`,
  `degenerateBellNumber_succ`, `hasSum_pow_div_factorial_mul_degenerateDescFactorial`,
  `degenerateBellPoly_eq_exp_neg_mul_tsum`,
  `degenerateBellPoly_eq_exp_neg_mul_tsum_subtype_ge_one`,
  `degenerateBellNumber_eq_inv_exp_one_mul_tsum_subtype_ge_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_02595

open Finset Polynomial
open scoped Topology PowerSeries ContDiff

/-! ### Degenerate Bell numbers and generating-series identities -/

section Section1

/-- Convergent Taylor expansion
$\sum_{k=0}^{\infty} (x)_{k,\lambda} \frac{t^k}{k!} = e_\lambda^x(t)$ for
$|\lambda t| < 1$, recalling `Real.hasSum_degenerateExp`. -/
theorem hasSum_degenerateExp_eq {lam x t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam x k * (t ^ k / (k.factorial : ℝ)))
      (Real.degenerateExp lam x t) :=
  Real.hasSum_degenerateExp ht

/-- `tsum` expansion $e_\lambda^x(t) = \sum_{k=0}^{\infty} (x)_{k,\lambda} \frac{t^k}{k!}$
for $|\lambda t| < 1$, recalling `Real.tsum_degenerateExp`. -/
theorem tsum_degenerateExp_eq {lam x t : ℝ} (ht : |lam * t| < 1) :
    Real.degenerateExp lam x t =
      ∑' k : ℕ, degenerateDescFactorial lam x k * (t ^ k / (k.factorial : ℝ)) :=
  Real.tsum_degenerateExp ht

/-- Specialization at $x = 1$:
$e_\lambda(t) = e_\lambda^1(t) = \sum_{k=0}^{\infty} (1)_{k,\lambda} \frac{t^k}{k!}$
for $|\lambda t| < 1$. -/
theorem tsum_degenerateExp_one_eq {lam t : ℝ} (ht : |lam * t| < 1) :
    Real.degenerateExp lam 1 t =
      ∑' k : ℕ, degenerateDescFactorial lam 1 k * (t ^ k / (k.factorial : ℝ)) :=
  Real.tsum_degenerateExp ht

/-- Specialization at $x = 1$: convergent Taylor expansion
$\sum_{k=0}^{\infty} (1)_{k,\lambda} \frac{t^k}{k!} = e_\lambda(t)$ for $|\lambda t| < 1$,
recalling `Real.hasSum_degenerateExp`. -/
theorem hasSum_degenerateExp_one_eq {lam t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam 1 k * (t ^ k / (k.factorial : ℝ)))
      (Real.degenerateExp lam 1 t) :=
  Real.hasSum_degenerateExp ht

/-- Formal power-series coefficient identity
$[X^k]\, e_\lambda^x(X) = \frac{1}{k!} (x)_{k,\lambda}$ over any commutative
$\mathbb{Q}$-algebra $R$, recalling `PowerSeries.coeff_degExp`. -/
theorem coeff_degExp_eq {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.degExp lam x) =
      (k.factorial : ℚ)⁻¹ • degenerateDescFactorial lam x k :=
  PowerSeries.coeff_degExp lam x k

/-- Zeroth generalized falling factorial $(x)_{0,\lambda} = 1$ over any commutative ring $A$,
recalling `degenerateDescFactorial_zero`. -/
theorem degenerateDescFactorial_zero_eq {A : Type*} [CommRing A] (lam x : A) :
    degenerateDescFactorial lam x 0 = 1 :=
  degenerateDescFactorial_zero lam x

/-- Product formula $(x)_{n,\lambda} = \prod_{k=0}^{n-1} (x - k\lambda)$ for generalized
falling factorials over any commutative ring $A$, recalling `degenerateDescFactorial_def`. -/
theorem degenerateDescFactorial_eq_prod {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x n = ∏ k ∈ Finset.range n, (x - (k : A) * lam) :=
  degenerateDescFactorial_def lam x n

/-- First generalized falling factorial $(x)_{1,\lambda} = x$ over any commutative ring $A$,
recalling `degenerateDescFactorial_one`. -/
theorem degenerateDescFactorial_one_eq {A : Type*} [CommRing A] (lam x : A) :
    degenerateDescFactorial lam x 1 = x :=
  degenerateDescFactorial_one lam x

/-- Falling-factorial basis expansion
$(x)_{n,\lambda} = \sum_{k=0}^n S_{2,\lambda}(n, k) (x)_k$ over any commutative ring $A$,
recalling `degenerateDescFactorial_eq_sum_degenerateStirlingSecond`. -/
theorem degenerateDescFactorial_eq_sum_stirlingSecond {A : Type*} [CommRing A] (lam x : A)
    (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (descPochhammer A k).eval x :=
  degenerateDescFactorial_eq_sum_degenerateStirlingSecond lam x n

/-- Zeroth falling factorial polynomial evaluation $(x)_0 = 1$ over any commutative ring $A$. -/
theorem descPochhammer_eval_zero {A : Type*} [CommRing A] (x : A) :
    (descPochhammer A 0).eval x = 1 := by
  simp

/-- Product formula $(x)_n = \prod_{k=0}^{n-1} (x - k)$ for falling factorial polynomials over
any commutative ring $A$. -/
theorem descPochhammer_eval_eq_prod {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    (descPochhammer A n).eval x = ∏ k ∈ Finset.range n, (x - (k : A)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_natCast, ih, Finset.prod_range_succ]

/-- The $n$-th degenerate Bell number $\phi_{n,\lambda} = \phi_{n,\lambda}(1)$ in a commutative
ring $A$, obtained by evaluating the degenerate Bell polynomial at $x = 1$. -/
def degenerateBellNumber {A : Type*} [CommRing A] (lam : A) (n : ℕ) : A :=
  degenerateBellPoly lam 1 n

/-- Definitional unfolding of `degenerateBellNumber` as `degenerateBellPoly lam 1 n`. -/
theorem degenerateBellNumber_def {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degenerateBellNumber lam n = degenerateBellPoly lam 1 n := rfl

/-- Zeroth degenerate Bell number $\phi_{0,\lambda} = 1$. -/
@[simp, grind =]
theorem degenerateBellNumber_zero {A : Type*} [CommRing A] (lam : A) :
    degenerateBellNumber lam 0 = 1 := by simp [degenerateBellNumber_def]

/-- First degenerate Bell number $\phi_{1,\lambda} = 1$. -/
@[simp, grind =]
theorem degenerateBellNumber_one {A : Type*} [CommRing A] (lam : A) :
    degenerateBellNumber lam 1 = 1 := by simp [degenerateBellNumber_def]

/-- Row-sum representation $\phi_{n,\lambda} = \sum_{k=0}^n S_{2,\lambda}(n, k)$ of the degenerate
Bell numbers in terms of the degenerate Stirling numbers of the second kind. -/
theorem degenerateBellNumber_eq_sum {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degenerateBellNumber lam n =
      ∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam n k := by
  simp [degenerateBellNumber_def, degenerateBellPoly_def]

/-- At $\lambda = 0$, the degenerate Bell number reduces to the classical Bell number row sum
$\phi_{n,0} = \sum_{k=0}^n S_2(n, k)$. -/
theorem degenerateBellNumber_zero_left {A : Type*} [CommRing A] (n : ℕ) :
    degenerateBellNumber (0 : A) n = ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : A) := by
  simp [degenerateBellNumber_eq_sum]

/-- At $\lambda = 1$, every degenerate Bell number equals $1$: $\phi_{n,1} = 1$. -/
@[simp, grind =]
theorem degenerateBellNumber_one_left {A : Type*} [CommRing A] (n : ℕ) :
    degenerateBellNumber (1 : A) n = 1 := by simp [degenerateBellNumber_def]

/-- Ring homomorphisms preserve degenerate Bell numbers. -/
theorem map_degenerateBellNumber {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (lam : A) (n : ℕ) :
    f (degenerateBellNumber lam n) = degenerateBellNumber (f lam) n := by
  simp [degenerateBellNumber_def, RingHom.map_degenerateBellPoly]

private lemma degenerateDescFactorial_succ_shift_nat {A : Type*} [CommRing A] (lam x : A) :
    ∀ m : ℕ, degenerateDescFactorial lam x (m + 1) = x * degenerateDescFactorial lam (x - lam) m
  | 0 => by simp
  | m + 1 => by
    rw [degenerateDescFactorial_succ lam x (m + 1),
      degenerateDescFactorial_succ_shift_nat lam x m,
      degenerateDescFactorial_succ lam (x - lam) m]
    push_cast; ring

/-- First-factor shift identity $(x)_{k,\lambda} = x (x - \lambda)_{k - 1, \lambda}$ for
generalized falling factorials of positive order $k \ge 1$. -/
theorem degenerateDescFactorial_succ_shift {A : Type*} [CommRing A] (lam x : A) {k : ℕ}
    (hk : 1 ≤ k) :
    degenerateDescFactorial lam x k = x * degenerateDescFactorial lam (x - lam) (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using degenerateDescFactorial_succ_shift_nat lam x m

/-- Classical limit $\lim_{\lambda \to 0} S_{2,\lambda}(n, k) = S_2(n, k)$ for the real degenerate
Stirling numbers of the second kind. -/
theorem tendsto_degenerateStirlingSecond_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degenerateStirlingSecond lam n k) (𝓝 0)
      (𝓝 (n.stirlingSecond k : ℝ)) := by
  have hcont : Continuous (fun lam : ℝ ↦ degenerateStirlingSecond lam n k) := by
    simp only [degenerateStirlingSecond_def, degenerateStirlingFirst_def]; fun_prop
  simpa [degenerateStirlingSecond_zero_left] using hcont.tendsto 0

/-- Falling-factorial basis expansion $x^n = \sum_{k=0}^n S_2(n, k) (x)_k$ of ordinary powers over
any commutative ring $A$. -/
theorem pow_eq_sum_stirlingSecond_descPochhammer {A : Type*} [CommRing A] (x : A) (n : ℕ) :
    x ^ n = ∑ k ∈ Finset.range (n + 1), (n.stirlingSecond k : A) * (descPochhammer A k).eval x := by
  simpa using degenerateDescFactorial_eq_sum_degenerateStirlingSecond (0 : A) x n

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} S_{2,\lambda}(n, k) \frac{t^n}{n!} = \frac{1}{k!}(e_\lambda(t) - 1)^k$
for all $\lambda, t \in \mathbb{R}$ with $|\lambda t| < 1$ and all $k \in \mathbb{N}$. -/
theorem hasSum_degenerateStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hdegpow : ∀ j : ℕ, (Real.degenerateExp lam 1 t) ^ j = Real.degenerateExp lam (j : ℝ) t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hbin : (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp lam (j : ℝ) t := by
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hdegpow]; ring
  have hsum : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ))))
      ((Real.degenerateExp lam 1 t - 1) ^ k) := by
    rw [hbin]; exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp ht).mul_left _
  have hterm : (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ ↦ (k.factorial : ℝ) *
        (degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ))) := by
    funext n; simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← factorial_mul_degenerateStirlingSecond_eq_sum lam n k, mul_assoc]
  rw [hterm] at hsum
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

/-- Unshifted `tsum` identity
$\frac{1}{k!}(e_\lambda(t) - 1)^k = \sum_{n=0}^{\infty} S_{2,\lambda}(n, k) \frac{t^n}{n!}$
for $|\lambda t| < 1$. -/
theorem tsum_degenerateStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    1 / (k.factorial : ℝ) * (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑' n : ℕ, degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)) := by
  rw [one_div_mul_eq_div]
  exact (hasSum_degenerateStirlingSecond_div_factorial lam k ht).tsum_eq.symm

/-- Shifted convergent real exponential generating series
$\sum_{m=0}^{\infty} S_{2,\lambda}(m + k, k) \frac{t^{m + k}}{(m + k)!}
= \frac{1}{k!}(e_\lambda(t) - 1)^k$ for $|\lambda t| < 1$. -/
theorem hasSum_degenerateStirlingSecond_shift_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun m : ℕ ↦
        degenerateStirlingSecond lam (m + k) k * (t ^ (m + k) / ((m + k).factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  have hvanish : ∑ n ∈ Finset.range k,
      degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [degenerateStirlingSecond_eq_zero_of_lt lam (Finset.mem_range.mp hn), zero_mul]
  simpa [hvanish] using
    (hasSum_nat_add_iff' k).mpr (hasSum_degenerateStirlingSecond_div_factorial lam k ht)

/-- Shifted `tsum` identity
$\frac{1}{k!}(e_\lambda(t) - 1)^k = \sum_{m=0}^{\infty} S_{2,\lambda}(m + k, k)
\frac{t^{m + k}}{(m + k)!}$ for $|\lambda t| < 1$. -/
theorem tsum_degenerateStirlingSecond_shift_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    1 / (k.factorial : ℝ) * (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑' m : ℕ,
        degenerateStirlingSecond lam (m + k) k * (t ^ (m + k) / ((m + k).factorial : ℝ)) := by
  rw [one_div_mul_eq_div]
  exact (hasSum_degenerateStirlingSecond_shift_div_factorial lam k ht).tsum_eq.symm

private def natGeEquiv (k : ℕ) : ℕ ≃ {n : ℕ // k ≤ n} where
  toFun m := ⟨m + k, Nat.le_add_left k m⟩
  invFun n := (n : ℕ) - k
  left_inv m := Nat.add_sub_cancel m k
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.2)

/-- Tail-subtype convergent real exponential generating series
$\sum_{n \ge k} S_{2,\lambda}(n, k) \frac{t^n}{n!} = \frac{1}{k!}(e_\lambda(t) - 1)^k$
indexed over `{n : ℕ // k ≤ n}` for $|\lambda t| < 1$. -/
theorem hasSum_subtype_ge_degenerateStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : {n : ℕ // k ≤ n} ↦
        degenerateStirlingSecond lam (n : ℕ) k * (t ^ (n : ℕ) / ((n : ℕ).factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  rw [← (natGeEquiv k).hasSum_iff]
  exact hasSum_degenerateStirlingSecond_shift_div_factorial lam k ht

/-- Tail-subtype `tsum` identity
$\frac{1}{k!}(e_\lambda(t) - 1)^k = \sum_{n \ge k} S_{2,\lambda}(n, k) \frac{t^n}{n!}$
indexed over `{n : ℕ // k ≤ n}` for $|\lambda t| < 1$. -/
theorem tsum_subtype_ge_degenerateStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    1 / (k.factorial : ℝ) * (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑' n : {n : ℕ // k ≤ n},
        degenerateStirlingSecond lam (n : ℕ) k * (t ^ (n : ℕ) / ((n : ℕ).factorial : ℝ)) := by
  rw [one_div_mul_eq_div]
  exact (hasSum_subtype_ge_degenerateStirlingSecond_div_factorial lam k ht).tsum_eq.symm

/-- Unconditional shifted convergent exponential generating series
$\sum_{m=0}^{\infty} S_2(m + k, k) \frac{t^{m + k}}{(m + k)!} = \frac{1}{k!}(e^t - 1)^k$
for ordinary Stirling numbers of the second kind across all $t \in \mathbb{R}$. -/
theorem hasSum_stirlingSecond_shift_div_factorial (k : ℕ) (t : ℝ) :
    HasSum (fun m : ℕ ↦ ((m + k).stirlingSecond k : ℝ) * (t ^ (m + k) / ((m + k).factorial : ℝ)))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
  have ht : |(0 : ℝ) * t| < 1 := by simp
  simpa using hasSum_degenerateStirlingSecond_shift_div_factorial 0 k ht

/-- Unconditional shifted `tsum` identity
$\frac{1}{k!}(e^t - 1)^k = \sum_{m=0}^{\infty} S_2(m + k, k) \frac{t^{m + k}}{(m + k)!}$
for all $t \in \mathbb{R}$. -/
theorem tsum_stirlingSecond_shift_div_factorial (k : ℕ) (t : ℝ) :
    1 / (k.factorial : ℝ) * (Real.exp t - 1) ^ k =
      ∑' m : ℕ, ((m + k).stirlingSecond k : ℝ) * (t ^ (m + k) / ((m + k).factorial : ℝ)) := by
  rw [one_div_mul_eq_div]
  exact (hasSum_stirlingSecond_shift_div_factorial k t).tsum_eq.symm

/-- Unconditional tail-subtype convergent exponential generating series
$\sum_{n \ge k} S_2(n, k) \frac{t^n}{n!} = \frac{1}{k!}(e^t - 1)^k$
indexed over `{n : ℕ // k ≤ n}` for all $t \in \mathbb{R}$. -/
theorem hasSum_subtype_ge_stirlingSecond_div_factorial (k : ℕ) (t : ℝ) :
    HasSum (fun n : {n : ℕ // k ≤ n} ↦
        ((n : ℕ).stirlingSecond k : ℝ) * (t ^ (n : ℕ) / ((n : ℕ).factorial : ℝ)))
      ((Real.exp t - 1) ^ k / (k.factorial : ℝ)) := by
  rw [← (natGeEquiv k).hasSum_iff]
  exact hasSum_stirlingSecond_shift_div_factorial k t

/-- Unconditional tail-subtype `tsum` identity
$\frac{1}{k!}(e^t - 1)^k = \sum_{n \ge k} S_2(n, k) \frac{t^n}{n!}$
indexed over `{n : ℕ // k ≤ n}` for all $t \in \mathbb{R}$. -/
theorem tsum_subtype_ge_stirlingSecond_div_factorial (k : ℕ) (t : ℝ) :
    1 / (k.factorial : ℝ) * (Real.exp t - 1) ^ k =
      ∑' n : {n : ℕ // k ≤ n},
        ((n : ℕ).stirlingSecond k : ℝ) * (t ^ (n : ℕ) / ((n : ℕ).factorial : ℝ)) := by
  rw [one_div_mul_eq_div]
  exact (hasSum_subtype_ge_stirlingSecond_div_factorial k t).tsum_eq.symm

/-- Formal power-series identity
$\frac{1}{k!}(e_\lambda(X) - 1)^k = \sum_{n=0}^{\infty} S_{2,\lambda}(n, k) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$, recalling
`PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul`. -/
theorem inv_factorial_smul_degExp_sub_one_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k =
      PowerSeries.degStirlingSecondPow R lam k :=
  (PowerSeries.degStirlingSecondPow_eq_inv_factorial_smul lam k).symm

/-- Coefficient identity
$[X^n]\, \frac{1}{k!}(e_\lambda(X) - 1)^k = \frac{1}{n!} S_{2,\lambda}(n, k)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem coeff_inv_factorial_smul_degExp_sub_one_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (k n : ℕ) :
    PowerSeries.coeff n
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateStirlingSecond lam n k := by
  rw [inv_factorial_smul_degExp_sub_one_pow, PowerSeries.coeff_degStirlingSecondPow]

/-- Classical formal power-series identity
$\frac{1}{k!}(e^X - 1)^k = \sum_{n=0}^{\infty} S_2(n, k) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$, specializing $\lambda = 0$. -/
theorem inv_factorial_smul_exp_sub_one_pow {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.exp R - 1) ^ k =
      PowerSeries.stirlingSecondPow R k := by
  have h := inv_factorial_smul_degExp_sub_one_pow (0 : R) k
  rwa [PowerSeries.degExp_zero_left, PowerSeries.rescale_one,
    PowerSeries.degStirlingSecondPow_zero_left] at h

/-- Classical limit
$\lim_{\lambda \to 0} \frac{1}{k!}(e_\lambda(t) - 1)^k = \frac{1}{k!}(e^t - 1)^k$
for all $k \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem tendsto_inv_factorial_mul_degenerateExp_sub_one_pow_zero (k : ℕ) (t : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ 1 / (k.factorial : ℝ) * (Real.degenerateExp lam 1 t - 1) ^ k)
      (𝓝 0) (𝓝 (1 / (k.factorial : ℝ) * (Real.exp t - 1) ^ k)) := by
  have h0 : Filter.Tendsto (fun lam : ℝ ↦ Real.degenerateExp lam 1 t) (𝓝 0) (𝓝 (Real.exp t)) := by
    simpa only [one_mul] using Real.tendsto_degenerateExp_zero 1 t
  exact ((h0.sub_const 1).pow k).const_mul (1 / (k.factorial : ℝ))

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} \phi_{n,\lambda}(x) \frac{t^n}{n!} =
\exp\!\bigl(x (e_\lambda(t) - 1)\bigr)$ for $|\lambda t| < 1$, recalling
`Real.hasSum_degenerateBellPoly`. -/
theorem hasSum_degenerateBellPoly_eq {lam : ℝ} (x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (x * (Real.degenerateExp lam 1 t - 1))) :=
  Real.hasSum_degenerateBellPoly x ht

/-- `tsum` exponential generating series
$\exp\!\bigl(x (e_\lambda(t) - 1)\bigr) = \sum_{n=0}^{\infty} \phi_{n,\lambda}(x) \frac{t^n}{n!}$
for $|\lambda t| < 1$, recalling `Real.tsum_degenerateBellPoly`. -/
theorem tsum_degenerateBellPoly_eq {lam : ℝ} (x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    Real.exp (x * (Real.degenerateExp lam 1 t - 1)) =
      ∑' n : ℕ, degenerateBellPoly lam x n * (t ^ n / (n.factorial : ℝ)) :=
  Real.tsum_degenerateBellPoly x ht

/-- Formal exponential generating series
$\exp\!\bigl(x (e_\lambda(X) - 1)\bigr) = \sum_{n=0}^{\infty} \phi_{n,\lambda}(x) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$, recalling
`PowerSeries.exp_C_mul_degExp_sub_one`. -/
theorem exp_C_mul_degExp_sub_one_eq {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (PowerSeries.exp R).subst (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateBellPoly lam x n :=
  PowerSeries.exp_C_mul_degExp_sub_one lam x

/-- Specialization at $x = 1$: convergent real exponential generating series
$\sum_{n=0}^{\infty} \phi_{n,\lambda} \frac{t^n}{n!} = \exp(e_\lambda(t) - 1)$
for $|\lambda t| < 1$. -/
theorem hasSum_degenerateBellNumber_eq {lam t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateBellNumber lam n * (t ^ n / (n.factorial : ℝ)))
      (Real.exp (Real.degenerateExp lam 1 t - 1)) := by
  simpa [degenerateBellNumber_def] using Real.hasSum_degenerateBellPoly (1 : ℝ) ht

/-- Specialization at $x = 1$: `tsum` exponential generating series
$\exp(e_\lambda(t) - 1) = \sum_{n=0}^{\infty} \phi_{n,\lambda} \frac{t^n}{n!}$
for $|\lambda t| < 1$. -/
theorem tsum_degenerateBellNumber_eq {lam t : ℝ} (ht : |lam * t| < 1) :
    Real.exp (Real.degenerateExp lam 1 t - 1) =
      ∑' n : ℕ, degenerateBellNumber lam n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_degenerateBellNumber_eq ht).tsum_eq.symm

/-- Specialization at $x = 1$: formal exponential generating series
$\exp(e_\lambda(X) - 1) = \sum_{n=0}^{\infty} \phi_{n,\lambda} \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem exp_degExp_sub_one_eq {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    (PowerSeries.exp R).subst (PowerSeries.degExp lam 1 - 1) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateBellNumber lam n := by
  simpa [degenerateBellNumber_def] using PowerSeries.exp_C_mul_degExp_sub_one lam (1 : R)

/-- Polynomial expansion $\phi_{n,\lambda}(x) = \sum_{k=0}^n S_{2,\lambda}(n, k) x^k$ of the
degenerate Bell polynomials over any commutative ring $A$, recalling `degenerateBellPoly_def`. -/
theorem degenerateBellPoly_eq_sum {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    degenerateBellPoly lam x n =
      ∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam n k * x ^ k :=
  degenerateBellPoly_def lam x n

/-- Triangular recurrence
$S_{2,\lambda}(n + 1, k) = S_{2,\lambda}(n, k - 1) + (k - n\lambda) S_{2,\lambda}(n, k)$
for degenerate Stirling numbers of the second kind for all $k \ge 1$. -/
theorem degenerateStirlingSecond_succ_left {A : Type*} [CommRing A] (lam : A) (n : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    degenerateStirlingSecond lam (n + 1) k =
      degenerateStirlingSecond lam n (k - 1) +
        ((k : A) - (n : A) * lam) * degenerateStirlingSecond lam n k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.cast_add] using degenerateStirlingSecond_succ_succ lam n m

end Section1

/-! ### General Weyl-pair normal ordering and smooth differential realization -/

section WeylAndSmooth

private lemma weyl_pow_comm_left {B : Type*} [Ring B] {a aDag : B}
    (hcomm : a * aDag - aDag * a = 1) :
    ∀ l : ℕ, a ^ (l + 1) * aDag = aDag * a ^ (l + 1) + ((l + 1 : ℕ) : B) * a ^ l
  | 0 => by simpa [add_comm] using eq_add_of_sub_eq hcomm
  | l + 1 => by
    have ha : a * aDag = aDag * a + 1 := by simpa [add_comm] using eq_add_of_sub_eq hcomm
    have ih := weyl_pow_comm_left hcomm l
    calc
      a ^ (l + 2) * aDag = a * (a ^ (l + 1) * aDag) := by rw [pow_succ', mul_assoc]
      _ = a * (aDag * a ^ (l + 1) + ((l + 1 : ℕ) : B) * a ^ l) := by rw [ih]
      _ = (a * aDag) * a ^ (l + 1) + a * (((l + 1 : ℕ) : B) * a ^ l) := by rw [mul_add, mul_assoc]
      _ = aDag * a ^ (l + 2) + ((l + 2 : ℕ) : B) * a ^ (l + 1) := by
        have hcast : a * (((l + 1 : ℕ) : B) * a ^ l) = ((l + 1 : ℕ) : B) * a ^ (l + 1) := by
          rw [← mul_assoc, ← Nat.cast_comm, mul_assoc, ← pow_succ']
        rw [ha, add_mul, one_mul, mul_assoc, ← pow_succ', hcast, add_assoc,
          show a ^ (l + 1) + ((l + 1 : ℕ) : B) * a ^ (l + 1) =
            ((l + 2 : ℕ) : B) * a ^ (l + 1) by push_cast; noncomm_ring]

/-- Normal-ordered falling-factorial identity $(a^\dagger)^l a^l = (a^\dagger a)_l$ for any
elements $a, a^\dagger$ of an associative $R$-algebra $B$ satisfying
$a a^\dagger - a^\dagger a = 1$. -/
theorem weyl_pow_mul_pow_eq_aeval_descPochhammer {R : Type*} [CommRing R] {B : Type*} [Ring B]
    [Algebra R B] {a aDag : B} (hcomm : a * aDag - aDag * a = 1) (l : ℕ) :
    aDag ^ l * a ^ l = Polynomial.aeval (aDag * a) (descPochhammer R l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [descPochhammer_succ_right, map_mul, map_sub, Polynomial.aeval_X, map_natCast, ← ih]
    cases l with
    | zero => simp
    | succ m =>
      have hw : aDag * a ^ (m + 1) = a ^ (m + 1) * aDag - ((m + 1 : ℕ) : B) * a ^ m :=
        eq_sub_of_add_eq (weyl_pow_comm_left hcomm m).symm
      calc
        aDag ^ (m + 2) * a ^ (m + 2)
            = aDag ^ (m + 1) * (aDag * a ^ (m + 1)) * a := by
              rw [pow_succ aDag (m + 1), pow_succ a (m + 1)]; simp only [mul_assoc]
        _ = aDag ^ (m + 1) * (a ^ (m + 1) * aDag - ((m + 1 : ℕ) : B) * a ^ m) * a := by rw [hw]
        _ = aDag ^ (m + 1) * a ^ (m + 1) * (aDag * a - ((m + 1 : ℕ) : B)) := by
              have hc : aDag ^ (m + 1) * (((m + 1 : ℕ) : B) * a ^ m) * a =
                  aDag ^ (m + 1) * a ^ (m + 1) * ((m + 1 : ℕ) : B) := by
                calc
                  aDag ^ (m + 1) * (((m + 1 : ℕ) : B) * a ^ m) * a
                      = (aDag ^ (m + 1) * ((m + 1 : ℕ) : B)) * (a ^ m * a) := by
                        simp only [mul_assoc]
                  _ = ((m + 1 : ℕ) : B) * aDag ^ (m + 1) * a ^ (m + 1) := by
                        rw [Nat.cast_comm, ← pow_succ]
                  _ = aDag ^ (m + 1) * a ^ (m + 1) * ((m + 1 : ℕ) : B) := by
                        rw [mul_assoc, ← Nat.cast_comm]
              rw [mul_sub, sub_mul, mul_sub]; simp only [mul_assoc] at hc ⊢; rw [hc]

/-- Normal ordering of ordinary integral powers of the number operator:
$(a^\dagger a)^k = \sum_{l=0}^k S_2(k, l) (a^\dagger)^l a^l$ for any Weyl pair satisfying
$a a^\dagger - a^\dagger a = 1$. -/
theorem weyl_number_pow_eq_sum_stirlingSecond {B : Type*} [Ring B] {a aDag : B}
    (hcomm : a * aDag - aDag * a = 1) (k : ℕ) :
    (aDag * a) ^ k = ∑ l ∈ Finset.range (k + 1), (k.stirlingSecond l : B) * (aDag ^ l * a ^ l) := by
  have h := congrArg (Polynomial.aeval (R := ℤ) (aDag * a))
    (X_pow_eq_sum_stirlingSecond_descPochhammer ℤ k)
  rw [map_pow, Polynomial.aeval_X, map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [map_smul, ← weyl_pow_mul_pow_eq_aeval_descPochhammer (R := ℤ) hcomm l,
    ← Int.cast_smul_eq_zsmul B, Int.cast_natCast, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- Normal ordering of degenerate integral powers of the number operator:
$(a^\dagger a)_{k,\lambda} = \sum_{l=0}^k S_{2,\lambda}(k, l) (a^\dagger)^l a^l$ for any Weyl pair
satisfying $a a^\dagger - a^\dagger a = 1$ in an $R$-algebra $B$. -/
theorem weyl_degenerate_number_pow_eq_sum {R : Type*} [CommRing R] {B : Type*} [Ring B]
    [Algebra R B] {a aDag : B} (hcomm : a * aDag - aDag * a = 1) (lam : R) (k : ℕ) :
    Polynomial.aeval (aDag * a) (degenerateDescPochhammer R lam k) =
      ∑ l ∈ Finset.range (k + 1),
        algebraMap R B (degenerateStirlingSecond lam k l) * (aDag ^ l * a ^ l) := by
  rw [degenerateDescPochhammer_eq_sum_degenerateStirlingSecond, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_mul, Polynomial.aeval_C, ← weyl_pow_mul_pow_eq_aeval_descPochhammer (R := R) hcomm l]

/-- Product expansion
$(T)_{n,\lambda} = \prod_{j=0}^{n-1} (T - j \lambda)$ for `Polynomial.aeval T` applied to
`degenerateDescPochhammer R lam n` in any (possibly noncommutative) associative $R$-algebra $B$. -/
theorem aeval_degenerateDescPochhammer_eq_prod {R : Type*} [CommRing R] {B : Type*} [Ring B]
    [Algebra R B] (T : B) (lam : R) (n : ℕ) :
    Polynomial.aeval T (degenerateDescPochhammer R lam n) =
      ((List.range n).map fun j : ℕ ↦ T - algebraMap R B ((j : R) * lam)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, map_mul, ih, List.range_succ, List.map_append,
      List.map_singleton, List.prod_append, List.prod_singleton, map_sub, Polynomial.aeval_X,
      Polynomial.aeval_C]

/-- The $\mathbb{R}$-submodule $C^\infty(\mathbb{R}, \mathbb{R}) \subseteq (\mathbb{R} \to
\mathbb{R})$ of smooth real-valued functions on $\mathbb{R}$. -/
def smoothRealSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {f : ℝ → ℝ | ContDiff ℝ ∞ f}
  zero_mem' := by rw [Set.mem_ofPred_eq]; exact contDiff_const
  add_mem' hf hg := by rw [Set.mem_ofPred_eq] at hf hg ⊢; exact hf.add hg
  smul_mem' c _ hf := by rw [Set.mem_ofPred_eq] at hf ⊢; exact hf.const_smul c

/-- Carrier characterization of `smoothRealSubmodule`. -/
theorem smoothRealSubmodule_def :
    (smoothRealSubmodule : Set (ℝ → ℝ)) = {f : ℝ → ℝ | ContDiff ℝ ∞ f} := rfl

/-- Membership in `smoothRealSubmodule` is `ContDiff ℝ ∞`. -/
@[simp, grind =]
theorem mem_smoothRealSubmodule {f : ℝ → ℝ} :
    f ∈ smoothRealSubmodule ↔ ContDiff ℝ ∞ f := Iff.rfl

/-- The real vector space $C^\infty(\mathbb{R}, \mathbb{R})$ of smooth real-valued functions on
$\mathbb{R}$, realized as the subtype of `smoothRealSubmodule`. -/
abbrev SmoothRealFun : Type := smoothRealSubmodule

/-- The differentiation operator $\frac{\mathrm{d}}{\mathrm{d}x}$ as an $\mathbb{R}$-linear
endomorphism of `SmoothRealFun`. -/
noncomputable def smoothDerivOp : Module.End ℝ SmoothRealFun where
  toFun f := ⟨deriv (f : ℝ → ℝ),
    mem_smoothRealSubmodule.mpr (contDiff_infty_iff_deriv.mp (mem_smoothRealSubmodule.mp f.2)).2⟩
  map_add' f g := by
    exact Subtype.ext <| funext fun x ↦
      deriv_add ((contDiff_infty_iff_deriv.mp (mem_smoothRealSubmodule.mp f.2)).1 x)
        ((contDiff_infty_iff_deriv.mp (mem_smoothRealSubmodule.mp g.2)).1 x)
  map_smul' c f := by
    exact Subtype.ext <| funext fun x ↦
      deriv_const_smul c ((contDiff_infty_iff_deriv.mp (mem_smoothRealSubmodule.mp f.2)).1 x)

/-- Definitional characterization of `smoothDerivOp` on underlying functions. -/
theorem smoothDerivOp_def (f : SmoothRealFun) :
    (smoothDerivOp f : ℝ → ℝ) = deriv (f : ℝ → ℝ) := by ext x; rfl

/-- Pointwise evaluation of `smoothDerivOp`. -/
@[simp, grind =]
theorem smoothDerivOp_apply (f : SmoothRealFun) (x : ℝ) :
    (smoothDerivOp f : ℝ → ℝ) x = deriv (f : ℝ → ℝ) x :=
  congrFun (smoothDerivOp_def f) x

/-- The coordinate multiplication operator $(M_x f)(x) = x f(x)$ as an $\mathbb{R}$-linear
endomorphism of `SmoothRealFun`. -/
def smoothMulXOp : Module.End ℝ SmoothRealFun where
  toFun f := ⟨fun x ↦ x * (f : ℝ → ℝ) x,
    mem_smoothRealSubmodule.mpr (contDiff_id.mul (mem_smoothRealSubmodule.mp f.2))⟩
  map_add' f g := by
    exact Subtype.ext <| funext fun x ↦ mul_add x ((f : ℝ → ℝ) x) ((g : ℝ → ℝ) x)
  map_smul' c f := by
    exact Subtype.ext <| funext fun x ↦ by
      change x * (c * (f : ℝ → ℝ) x) = c * (x * (f : ℝ → ℝ) x); ring

/-- Definitional characterization of `smoothMulXOp` on underlying functions. -/
theorem smoothMulXOp_def (f : SmoothRealFun) :
    (smoothMulXOp f : ℝ → ℝ) = fun x ↦ x * (f : ℝ → ℝ) x := rfl

/-- Pointwise evaluation of `smoothMulXOp`. -/
@[simp, grind =]
theorem smoothMulXOp_apply (f : SmoothRealFun) (x : ℝ) :
    (smoothMulXOp f : ℝ → ℝ) x = x * (f : ℝ → ℝ) x := rfl

/-- Canonical bosonic commutation relation
$[\frac{\mathrm{d}}{\mathrm{d}x}, M_x] = \frac{\mathrm{d}}{\mathrm{d}x} M_x - M_x
\frac{\mathrm{d}}{\mathrm{d}x} = 1$ in `Module.End ℝ SmoothRealFun`. -/
theorem smoothDerivOp_comm_smoothMulXOp :
    smoothDerivOp * smoothMulXOp - smoothMulXOp * smoothDerivOp = 1 := by
  ext f : 1; apply Subtype.ext; funext x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, Submodule.coe_sub, Pi.sub_apply,
    smoothDerivOp_apply, smoothMulXOp_def, one_apply_eq_self]
  have hd : HasDerivAt (fun y : ℝ ↦ y * (f : ℝ → ℝ) y)
      (1 * (f : ℝ → ℝ) x + x * deriv (f : ℝ → ℝ) x) x :=
    (hasDerivAt_id x).mul
      (((contDiff_infty_iff_deriv.mp (mem_smoothRealSubmodule.mp f.2)).1 x).hasDerivAt)
  rw [hd.deriv]; ring

private lemma smoothDerivOp_pow_coe :
    ∀ (k : ℕ) (f : SmoothRealFun), ((smoothDerivOp ^ k) f : ℝ → ℝ) = deriv^[k] (f : ℝ → ℝ)
  | 0, _ => rfl
  | k + 1, f => by
    rw [pow_succ', mul_apply_eq_comp, smoothDerivOp_def, smoothDerivOp_pow_coe k f,
      Function.iterate_succ_apply']

private lemma smoothMulXOp_pow_apply :
    ∀ (k : ℕ) (f : SmoothRealFun) (x : ℝ), ((smoothMulXOp ^ k) f : ℝ → ℝ) x = x ^ k * (f : ℝ → ℝ) x
  | 0, _, _ => by simp
  | k + 1, f, x => by
    rw [pow_succ', mul_apply_eq_comp, smoothMulXOp_apply, smoothMulXOp_pow_apply k f x, pow_succ']
    ring

/-- Normal-ordered differential monomial action
$((M_x^k (\frac{\mathrm{d}}{\mathrm{d}x})^k) f)(x) = x^k (\frac{\mathrm{d}}{\mathrm{d}x})^k f(x)$
for every smooth function $f \in C^\infty(\mathbb{R}, \mathbb{R})$ and $k \in \mathbb{N}$. -/
@[grind =]
theorem smoothMulXOp_pow_mul_smoothDerivOp_pow_apply (k : ℕ) (f : SmoothRealFun) (x : ℝ) :
    ((smoothMulXOp ^ k * smoothDerivOp ^ k) f : ℝ → ℝ) x =
      x ^ k * (deriv^[k] (f : ℝ → ℝ) x) := by
  rw [mul_apply_eq_comp, smoothMulXOp_pow_apply, smoothDerivOp_pow_coe]

private lemma coe_finsetSum_end_apply {ι : Type*} (s : Finset ι)
    (T : ι → Module.End ℝ SmoothRealFun) (f : SmoothRealFun) (x : ℝ) :
    ((∑ i ∈ s, T i) f : ℝ → ℝ) x = ∑ i ∈ s, (T i f : ℝ → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, LinearMap.add_apply, Submodule.coe_add,
      Pi.add_apply, ih]

/-- Normal-ordered differential expansion
$(x \frac{\mathrm{d}}{\mathrm{d}x})_{n,\lambda} f(x) = \sum_{k=1}^n S_{2,\lambda}(n, k) x^k
(\frac{\mathrm{d}}{\mathrm{d}x})^k f(x)$ for every $f \in C^\infty(\mathbb{R}, \mathbb{R})$ and
every positive integer $n \ge 1$. -/
theorem aeval_smoothNumberOp_degenerateDescPochhammer_apply (lam : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (f : SmoothRealFun) (x : ℝ) :
    (Polynomial.aeval (smoothMulXOp * smoothDerivOp) (degenerateDescPochhammer ℝ lam n) f :
        ℝ → ℝ) x =
      ∑ k ∈ Finset.Icc 1 n, degenerateStirlingSecond lam n k * x ^ k *
        (deriv^[k] (f : ℝ → ℝ) x) := by
  rw [weyl_degenerate_number_pow_eq_sum smoothDerivOp_comm_smoothMulXOp lam n,
    coe_finsetSum_end_apply]
  have hsub : Finset.Icc 1 n ⊆ Finset.range (n + 1) := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
  symm
  refine (Finset.sum_subset hsub fun k hk hnot ↦ ?_).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  · have hk0 : k = 0 := by
      rw [Finset.mem_range] at hk; rw [Finset.mem_Icc, not_and_or] at hnot; omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    subst hk0; simp
  · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      smoothMulXOp_pow_mul_smoothDerivOp_pow_apply, mul_assoc]

/-- Bare-function wrapper for the normal-ordered differential identity
$(x \frac{\mathrm{d}}{\mathrm{d}x})_{n,\lambda} f(x) = \sum_{k=1}^n S_{2,\lambda}(n, k) x^k
(\frac{\mathrm{d}}{\mathrm{d}x})^k f(x)$ taking any $f : \mathbb{R} \to \mathbb{R}$ satisfying
`ContDiff ℝ ∞ f` and $n \ge 1$. -/
theorem aeval_smoothNumberOp_degenerateDescPochhammer_apply_of_contDiff (lam : ℝ) {n : ℕ}
    (hn : 1 ≤ n) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    (Polynomial.aeval (smoothMulXOp * smoothDerivOp) (degenerateDescPochhammer ℝ lam n)
        ⟨f, mem_smoothRealSubmodule.mpr hf⟩ : ℝ → ℝ) x =
      ∑ k ∈ Finset.Icc 1 n, degenerateStirlingSecond lam n k * x ^ k * (deriv^[k] f x) :=
  aeval_smoothNumberOp_degenerateDescPochhammer_apply lam hn ⟨f, mem_smoothRealSubmodule.mpr hf⟩ x

/-- Normal-ordered differential product formula (Eq. (19)):
$\bigl(\prod_{j=0}^{n-1} (x \frac{\mathrm{d}}{\mathrm{d}x} - j\lambda)\bigr) f(x) =
\sum_{k=1}^n S_{2,\lambda}(n, k) x^k (\frac{\mathrm{d}}{\mathrm{d}x})^k f(x)$
for every $f \in C^\infty(\mathbb{R}, \mathbb{R})$ and every positive integer $n \ge 1$. -/
theorem prod_smoothNumberOp_sub_apply (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) (f : SmoothRealFun)
    (x : ℝ) :
    (((List.range n).map fun j : ℕ ↦ smoothMulXOp * smoothDerivOp - ((j : ℝ) * lam) • 1).prod f :
        ℝ → ℝ) x =
      ∑ k ∈ Finset.Icc 1 n, degenerateStirlingSecond lam n k * x ^ k *
        (deriv^[k] (f : ℝ → ℝ) x) := by
  have hprod :
      ((List.range n).map fun j : ℕ ↦ smoothMulXOp * smoothDerivOp - ((j : ℝ) * lam) • 1).prod =
        Polynomial.aeval (smoothMulXOp * smoothDerivOp) (degenerateDescPochhammer ℝ lam n) := by
    rw [aeval_degenerateDescPochhammer_eq_prod]
    simp only [Algebra.algebraMap_eq_smul_one]
  rw [hprod, aeval_smoothNumberOp_degenerateDescPochhammer_apply lam hn f x]

/-- Ordinary normal-ordered differential power expansion
$(x \frac{\mathrm{d}}{\mathrm{d}x})^k f(x) = \sum_{l=0}^k S_2(k, l) x^l
(\frac{\mathrm{d}}{\mathrm{d}x})^l f(x)$ for every $f \in C^\infty(\mathbb{R}, \mathbb{R})$ and
every $k \in \mathbb{N}$. -/
theorem aeval_smoothNumberOp_X_pow_apply (k : ℕ) (f : SmoothRealFun) (x : ℝ) :
    (((smoothMulXOp * smoothDerivOp) ^ k) f : ℝ → ℝ) x =
      ∑ l ∈ Finset.range (k + 1), (k.stirlingSecond l : ℝ) * x ^ l *
        (deriv^[l] (f : ℝ → ℝ) x) := by
  rw [weyl_number_pow_eq_sum_stirlingSecond smoothDerivOp_comm_smoothMulXOp k,
    coe_finsetSum_end_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ, LinearMap.smul_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, smoothMulXOp_pow_mul_smoothDerivOp_pow_apply, mul_assoc]

end WeylAndSmooth

/-! ### Degenerate exponential calculus, Bell recurrences, and Dobiński series -/

section CalculusAndDobinski

/-- Time derivative $\frac{\mathrm{d}}{\mathrm{d}t} e_\lambda^x(t) = x\, e_\lambda^{x - \lambda}(t)$
of the real degenerate exponential on the open half-line $1 + \lambda t > 0$. -/
theorem hasDerivAt_degenerateExp {lam : ℝ} (x : ℝ) {t : ℝ} (hpos : 0 < 1 + lam * t) :
    HasDerivAt (Real.degenerateExp lam x) (x * Real.degenerateExp lam (x - lam) t) t := by
  by_cases hlam : lam = 0
  · subst hlam
    have hfun0 : Real.degenerateExp 0 x = fun s : ℝ ↦ Real.exp (x * s) :=
      funext (Real.degenerateExp_zero_left x)
    rw [hfun0, sub_zero, Real.degenerateExp_zero_left]
    have hlin : HasDerivAt (fun s : ℝ ↦ x * s) x t := by simpa using (hasDerivAt_id t).const_mul x
    simpa [mul_comm] using hlin.exp
  · have hfun : Real.degenerateExp lam x = fun s : ℝ ↦ (1 + lam * s) ^ (x / lam) :=
      funext (Real.degenerateExp_of_ne_zero hlam x)
    rw [hfun, Real.degenerateExp_of_ne_zero hlam]
    have hg : HasDerivAt (fun s : ℝ ↦ 1 + lam * s) lam t := by
      simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
    have hrpow := hg.rpow_const (p := x / lam) (Or.inl hpos.ne')
    have hval : lam * (x / lam) * (1 + lam * t) ^ (x / lam - 1) =
        x * (1 + lam * t) ^ ((x - lam) / lam) := by
      rw [show x / lam - 1 = (x - lam) / lam by rw [sub_div, div_self hlam], mul_div_cancel₀ x hlam]
    rwa [hval] at hrpow

private lemma one_add_mul_pos_of_mem_uIcc {lam t s : ℝ} (hpos : 0 < 1 + lam * t)
    (hs : s ∈ Set.uIcc 0 t) : 0 < 1 + lam * s := by
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht, Set.mem_Icc] at hs
    rcases le_total 0 lam with hlam | hlam <;> nlinarith
  · rw [Set.uIcc_of_ge ht, Set.mem_Icc] at hs
    rcases le_total 0 lam with hlam | hlam <;> nlinarith

/-- Fundamental-theorem-of-calculus identity
$\int_0^t e_\lambda^{1 - \lambda}(s)\, \mathrm{d}s = e_\lambda(t) - 1$ whenever
$1 + \lambda t > 0$. -/
theorem intervalIntegral_degenerateExp_one_sub {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    ∫ s in (0 : ℝ)..t, Real.degenerateExp lam (1 - lam) s = Real.degenerateExp lam 1 t - 1 := by
  have hderiv : ∀ s ∈ Set.uIcc 0 t,
      HasDerivAt (Real.degenerateExp lam 1) (Real.degenerateExp lam (1 - lam) s) s := fun s hs ↦ by
    simpa using hasDerivAt_degenerateExp 1 (one_add_mul_pos_of_mem_uIcc hpos hs)
  have hcont : ContinuousOn (Real.degenerateExp lam (1 - lam)) (Set.uIcc 0 t) := fun s hs ↦
    (hasDerivAt_degenerateExp (1 - lam)
      (one_add_mul_pos_of_mem_uIcc hpos hs)).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
    Real.degenerateExp_zero_arg]

/-- Formal power-series derivative
$\frac{\mathrm{d}}{\mathrm{d}X} e_\lambda^x(X) = x\, e_\lambda^{x - \lambda}(X)$ over any
commutative $\mathbb{Q}$-algebra $R$. -/
theorem derivative_degExp {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    PowerSeries.derivative (PowerSeries.degExp lam x) =
      x • PowerSeries.degExp lam (x - lam) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degExp, PowerSeries.coeff_smul,
    PowerSeries.coeff_degExp, degenerateDescFactorial_succ_shift_nat lam x n]
  simp only [Algebra.smul_def]
  have hfac : algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * ((n : R) + 1) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have hq : (((n + 1).factorial : ℚ)⁻¹) * ((n : ℚ) + 1) = (n.factorial : ℚ)⁻¹ := by
      rw [Nat.factorial_succ]; push_cast; field_simp [hn1]
    rw [show ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) by simp, ← map_mul, hq]
  linear_combination x * degenerateDescFactorial lam (x - lam) n * hfac

private lemma degenerateBellPoly_succ_ratAlg {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (k : ℕ) :
    degenerateBellPoly lam x (k + 1) =
      x * ∑ l ∈ Finset.range (k + 1),
        (k.choose l : R) * degenerateDescFactorial lam (1 - lam) (k - l) *
          degenerateBellPoly lam x l := by
  let u : R⟦X⟧ := PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)
  let F : R⟦X⟧ := PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateBellPoly lam x n
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hF : (PowerSeries.exp R).subst u = F := PowerSeries.exp_C_mul_degExp_sub_one lam x
  have hderiv : PowerSeries.derivative F =
      PowerSeries.C x * (F * PowerSeries.degExp lam (1 - lam)) := by
    rw [← hF, PowerSeries.derivative_subst hu, PowerSeries.derivative_exp, hF]
    have hdu : PowerSeries.derivative u = PowerSeries.C x * PowerSeries.degExp lam (1 - lam) := by
      dsimp only [u]
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, map_sub,
        PowerSeries.derivative_one, sub_zero, derivative_degExp, one_smul, smul_eq_mul]
    rw [hdu]; ring
  have hc := congrArg (fun f : R⟦X⟧ ↦ (k.factorial : R) * PowerSeries.coeff k f) hderiv
  have hlhs : (k.factorial : R) * PowerSeries.coeff k (PowerSeries.derivative F) =
      degenerateBellPoly lam x (k + 1) := by
    dsimp only [F]
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    have hq : (k.factorial : R) * algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) * ((k : R) + 1) =
        1 := by
      have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
      have h1 : (k.factorial : ℚ) * (1 / ((k + 1).factorial : ℚ)) * ((k : ℚ) + 1) = 1 := by
        rw [Nat.factorial_succ]; push_cast; field_simp [hk0, hk1]
      rw [← map_natCast (algebraMap ℚ R) k.factorial,
        show ((k : R) + 1) = algebraMap ℚ R ((k : ℚ) + 1) by simp, ← map_mul, ← map_mul, h1,
        map_one]
    linear_combination degenerateBellPoly lam x (k + 1) * hq
  have hrhs : (k.factorial : R) *
        PowerSeries.coeff k (PowerSeries.C x * (F * PowerSeries.degExp lam (1 - lam))) =
      x * ∑ l ∈ Finset.range (k + 1),
        (k.choose l : R) * degenerateDescFactorial lam (1 - lam) (k - l) *
          degenerateBellPoly lam x l := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_left_comm (k.factorial : R) x,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    dsimp only [F]
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_degExp, Algebra.smul_def]
    have hch : (k.factorial : R) * algebraMap ℚ R (1 / (l.factorial : ℚ)) *
          algebraMap ℚ R (((k - l).factorial : ℚ)⁻¹) = (k.choose l : R) := by
      have hl0 : (l.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
      have hkl0 : ((k - l).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - l))
      have hident : (k.choose l : ℚ) * (l.factorial : ℚ) * ((k - l).factorial : ℚ) =
          (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlk
      have hq : (k.factorial : ℚ) * (1 / (l.factorial : ℚ)) * (((k - l).factorial : ℚ)⁻¹) =
          (k.choose l : ℚ) := by field_simp [hl0, hkl0]; linarith
      rw [← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, ← map_mul, hq, map_natCast]
    linear_combination
      degenerateDescFactorial lam (1 - lam) (k - l) * degenerateBellPoly lam x l * hch
  exact hlhs.symm.trans (hc.trans hrhs)

/-- Binomial recurrence
$\phi_{k + 1, \lambda}(x) = x \sum_{l=0}^k \binom{k}{l} (1 - \lambda)_{k - l, \lambda}
\phi_{l, \lambda}(x)$ for degenerate Bell polynomials over any commutative ring $A$. -/
theorem degenerateBellPoly_succ {A : Type*} [CommRing A] (lam x : A) (k : ℕ) :
    degenerateBellPoly lam x (k + 1) =
      x * ∑ l ∈ Finset.range (k + 1),
        (k.choose l : A) * degenerateDescFactorial lam (1 - lam) (k - l) *
          degenerateBellPoly lam x l := by
  let ι : Polynomial (Polynomial ℤ) →+* Polynomial (Polynomial ℚ) :=
    Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom ℚ))
  have hι_inj : Function.Injective ι :=
    Polynomial.map_injective _ (Polynomial.map_injective _ Int.cast_injective)
  let lam₀ : Polynomial (Polynomial ℤ) := Polynomial.C Polynomial.X
  let x₀ : Polynomial (Polynomial ℤ) := Polynomial.X
  have huniv : degenerateBellPoly lam₀ x₀ (k + 1) =
      x₀ * ∑ l ∈ Finset.range (k + 1),
        (k.choose l : Polynomial (Polynomial ℤ)) *
          degenerateDescFactorial lam₀ (1 - lam₀) (k - l) * degenerateBellPoly lam₀ x₀ l := by
    apply hι_inj
    simpa only [RingHom.map_degenerateBellPoly, map_mul, map_sum, map_natCast,
      RingHom.map_degenerateDescFactorial, map_sub, map_one] using
      degenerateBellPoly_succ_ratAlg (ι lam₀) (ι x₀) k
  let ev : Polynomial (Polynomial ℤ) →+* A :=
    Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (Int.castRingHom A) lam) x
  have hev := congrArg ev huniv
  simpa only [RingHom.map_degenerateBellPoly, map_mul, map_sum, map_natCast,
    RingHom.map_degenerateDescFactorial, map_sub, map_one,
    show ev lam₀ = lam by simp [ev, lam₀], show ev x₀ = x by simp [ev, x₀]] using hev

/-- Binomial recurrence
$\phi_{k + 1, \lambda} = \sum_{l=0}^k \binom{k}{l} (1 - \lambda)_{k - l, \lambda} \phi_{l, \lambda}$
for degenerate Bell numbers over any commutative ring $A$. -/
theorem degenerateBellNumber_succ {A : Type*} [CommRing A] (lam : A) (k : ℕ) :
    degenerateBellNumber lam (k + 1) =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : A) * degenerateDescFactorial lam (1 - lam) (k - l) *
          degenerateBellNumber lam l := by
  simpa [degenerateBellNumber_def] using degenerateBellPoly_succ lam 1 k

private lemma hasSum_pow_div_factorial_mul_descFactorial (x : ℝ) (l : ℕ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ) * (n.descFactorial l : ℝ))
      (Real.exp x * x ^ l) := by
  have hexp := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at hexp
  let g : ℕ → ℝ := fun n ↦ x ^ n / (n.factorial : ℝ) * (n.descFactorial l : ℝ)
  have hshift : HasSum (fun m : ℕ ↦ g (m + l)) (Real.exp x * x ^ l) := by
    refine (hexp.mul_right (x ^ l)).congr_fun fun m ↦ ?_
    dsimp only [g]
    have hfac : (m.factorial : ℝ) * ((m + l).descFactorial l : ℝ) = ((m + l).factorial : ℝ) := by
      have hnat := Nat.factorial_mul_descFactorial (Nat.le_add_left l m)
      rw [Nat.add_sub_cancel] at hnat
      exact_mod_cast hnat
    have hd0 : ((m + l).descFactorial l : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (Nat.le_add_left l m)))
    have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [pow_add, ← hfac]; field_simp [hd0, hm0]
  have hvanish : ∑ n ∈ Finset.range l, g n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      dsimp only [g]; rw [Nat.descFactorial_of_lt (Finset.mem_range.mp hn), Nat.cast_zero, mul_zero]
  have hshift' : HasSum (fun m : ℕ ↦ g (m + l))
      (Real.exp x * x ^ l - ∑ n ∈ Finset.range l, g n) := by rwa [hvanish, sub_zero]
  exact (hasSum_nat_add_iff' (f := g) l).mp hshift'

/-- Unconditional convergent Dobiński-type series
$\sum_{n=0}^{\infty} \frac{x^n}{n!} (n)_{k,\lambda} = e^x \phi_{k,\lambda}(x)$
for degenerate Bell polynomials across all $\lambda, x \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem hasSum_pow_div_factorial_mul_degenerateDescFactorial (lam x : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ) * degenerateDescFactorial lam (n : ℝ) k)
      (Real.exp x * degenerateBellPoly lam x k) := by
  have hsum : HasSum (fun n : ℕ ↦ ∑ l ∈ Finset.range (k + 1),
        degenerateStirlingSecond lam k l *
          (x ^ n / (n.factorial : ℝ) * (n.descFactorial l : ℝ)))
      (∑ l ∈ Finset.range (k + 1), degenerateStirlingSecond lam k l * (Real.exp x * x ^ l)) :=
    hasSum_sum fun l _ ↦ (hasSum_pow_div_factorial_mul_descFactorial x l).mul_left _
  have hlim : ∑ l ∈ Finset.range (k + 1),
        degenerateStirlingSecond lam k l * (Real.exp x * x ^ l) =
      Real.exp x * degenerateBellPoly lam x k := by
    rw [degenerateBellPoly_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hlim] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [degenerateDescFactorial_eq_sum_degenerateStirlingSecond lam (n : ℝ) k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [descPochhammer_eval_eq_descFactorial]; ring

/-- Dobiński-like formula
$\phi_{k,\lambda}(x) = e^{-x} \sum_{n=0}^{\infty} \frac{x^n}{n!} (n)_{k,\lambda}$
for degenerate Bell polynomials across all $\lambda, x \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem degenerateBellPoly_eq_exp_neg_mul_tsum (lam x : ℝ) (k : ℕ) :
    degenerateBellPoly lam x k =
      Real.exp (-x) *
        ∑' n : ℕ, x ^ n / (n.factorial : ℝ) * degenerateDescFactorial lam (n : ℝ) k := by
  rw [(hasSum_pow_div_factorial_mul_degenerateDescFactorial lam x k).tsum_eq, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Convergent Dobiński-type series
$\sum_{n=0}^{\infty} \frac{1}{n!} (n)_{k,\lambda} = e\, \phi_{k,\lambda}$
for degenerate Bell numbers across all $\lambda \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem hasSum_inv_factorial_mul_degenerateDescFactorial (lam : ℝ) (k : ℕ) :
    HasSum (fun n : ℕ ↦ 1 / (n.factorial : ℝ) * degenerateDescFactorial lam (n : ℝ) k)
      (Real.exp 1 * degenerateBellNumber lam k) := by
  simpa [degenerateBellNumber_def] using
    hasSum_pow_div_factorial_mul_degenerateDescFactorial lam 1 k

/-- Dobiński-like formula
$\phi_{k,\lambda} = \frac{1}{e} \sum_{n=0}^{\infty} \frac{1}{n!} (n)_{k,\lambda}$
for degenerate Bell numbers across all $\lambda \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem degenerateBellNumber_eq_inv_exp_one_mul_tsum (lam : ℝ) (k : ℕ) :
    degenerateBellNumber lam k =
      1 / Real.exp 1 *
        ∑' n : ℕ, 1 / (n.factorial : ℝ) * degenerateDescFactorial lam (n : ℝ) k := by
  rw [(hasSum_inv_factorial_mul_degenerateDescFactorial lam k).tsum_eq, ← mul_assoc,
    one_div_mul_cancel (Real.exp_ne_zero 1), one_mul]

/-- Shifted convergent Dobiński-type series
$\sum_{m=0}^{\infty} \frac{x^{m + 1}}{m!} (m + 1 - \lambda)_{k - 1, \lambda}
= e^x \phi_{k,\lambda}(x)$ for all $\lambda, x \in \mathbb{R}$ and $k \ge 1$. -/
theorem hasSum_shift_pow_div_factorial_mul_degenerateDescFactorial (lam x : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦
        x ^ (m + 1) / (m.factorial : ℝ) *
          degenerateDescFactorial lam ((m + 1 : ℝ) - lam) (k - 1))
      (Real.exp x * degenerateBellPoly lam x k) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hshift := (hasSum_nat_add_iff' 1).mpr
    (hasSum_pow_div_factorial_mul_degenerateDescFactorial lam x (r + 1))
  simp only [Finset.sum_range_one, Nat.cast_zero, degenerateDescFactorial_zero_arg_succ, mul_zero,
    sub_zero] at hshift
  refine hshift.congr_fun fun m ↦ ?_
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  rw [degenerateDescFactorial_succ_shift_nat lam ((m + 1 : ℕ) : ℝ) r, Nat.factorial_succ]
  push_cast; field_simp [hm0, hm1]

/-- Shifted Dobiński-like formula
$\phi_{k,\lambda}(x) = e^{-x} \sum_{m=0}^{\infty} \frac{x^{m + 1}}{m!}
(m + 1 - \lambda)_{k - 1, \lambda}$ for degenerate Bell polynomials when $k \ge 1$. -/
theorem degenerateBellPoly_eq_exp_neg_mul_tsum_shift (lam x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    degenerateBellPoly lam x k =
      Real.exp (-x) * ∑' m : ℕ,
        x ^ (m + 1) / (m.factorial : ℝ) *
          degenerateDescFactorial lam ((m + 1 : ℝ) - lam) (k - 1) := by
  rw [(hasSum_shift_pow_div_factorial_mul_degenerateDescFactorial lam x hk).tsum_eq, ← mul_assoc,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Subtype-indexed convergent Dobiński-type series
$\sum_{n \ge 1} \frac{x^n}{(n - 1)!} (n - \lambda)_{k - 1, \lambda} = e^x \phi_{k,\lambda}(x)$
over `{n : ℕ // 1 ≤ n}` for all $\lambda, x \in \mathbb{R}$ and $k \ge 1$. -/
theorem hasSum_subtype_ge_one_pow_div_factorial_mul_degenerateDescFactorial (lam x : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    HasSum (fun n : {n : ℕ // 1 ≤ n} ↦
        x ^ (n : ℕ) / (((n : ℕ) - 1).factorial : ℝ) *
          degenerateDescFactorial lam (((n : ℕ) : ℝ) - lam) (k - 1))
      (Real.exp x * degenerateBellPoly lam x k) := by
  rw [← (natGeEquiv 1).hasSum_iff]
  refine (hasSum_shift_pow_div_factorial_mul_degenerateDescFactorial lam x hk).congr_fun fun m ↦ ?_
  simp [natGeEquiv]

/-- Subtype-indexed Dobiński-like formula
$\phi_{k,\lambda}(x) = e^{-x} \sum_{n \ge 1} \frac{x^n}{(n - 1)!} (n - \lambda)_{k - 1, \lambda}$
over `{n : ℕ // 1 ≤ n}` for all $\lambda, x \in \mathbb{R}$ and $k \ge 1$. -/
theorem degenerateBellPoly_eq_exp_neg_mul_tsum_subtype_ge_one (lam x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    degenerateBellPoly lam x k =
      Real.exp (-x) * ∑' n : {n : ℕ // 1 ≤ n},
        x ^ (n : ℕ) / (((n : ℕ) - 1).factorial : ℝ) *
          degenerateDescFactorial lam (((n : ℕ) : ℝ) - lam) (k - 1) := by
  rw [(hasSum_subtype_ge_one_pow_div_factorial_mul_degenerateDescFactorial lam x hk).tsum_eq,
    ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Shifted convergent Dobiński-type series
$\sum_{m=0}^{\infty} \frac{1}{m!} (m + 1 - \lambda)_{k - 1, \lambda} = e\, \phi_{k,\lambda}$
for degenerate Bell numbers when $k \ge 1$. -/
theorem hasSum_shift_inv_factorial_mul_degenerateDescFactorial (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    HasSum (fun m : ℕ ↦
        1 / (m.factorial : ℝ) * degenerateDescFactorial lam ((m + 1 : ℝ) - lam) (k - 1))
      (Real.exp 1 * degenerateBellNumber lam k) := by
  simpa [degenerateBellNumber_def] using
    hasSum_shift_pow_div_factorial_mul_degenerateDescFactorial lam 1 hk

/-- Shifted Dobiński-like formula
$\phi_{k,\lambda} = \frac{1}{e} \sum_{m=0}^{\infty} \frac{1}{m!}
(m + 1 - \lambda)_{k - 1, \lambda}$ for degenerate Bell numbers when $k \ge 1$. -/
theorem degenerateBellNumber_eq_inv_exp_one_mul_tsum_shift (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    degenerateBellNumber lam k =
      1 / Real.exp 1 * ∑' m : ℕ,
        1 / (m.factorial : ℝ) * degenerateDescFactorial lam ((m + 1 : ℝ) - lam) (k - 1) := by
  rw [(hasSum_shift_inv_factorial_mul_degenerateDescFactorial lam hk).tsum_eq, ← mul_assoc,
    one_div_mul_cancel (Real.exp_ne_zero 1), one_mul]

/-- Subtype-indexed convergent Dobiński-type series
$\sum_{n \ge 1} \frac{1}{(n - 1)!} (n - \lambda)_{k - 1, \lambda} = e\, \phi_{k,\lambda}$
over `{n : ℕ // 1 ≤ n}` for degenerate Bell numbers when $k \ge 1$. -/
theorem hasSum_subtype_ge_one_inv_factorial_mul_degenerateDescFactorial (lam : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    HasSum (fun n : {n : ℕ // 1 ≤ n} ↦
        1 / (((n : ℕ) - 1).factorial : ℝ) *
          degenerateDescFactorial lam (((n : ℕ) : ℝ) - lam) (k - 1))
      (Real.exp 1 * degenerateBellNumber lam k) := by
  simpa [degenerateBellNumber_def] using
    hasSum_subtype_ge_one_pow_div_factorial_mul_degenerateDescFactorial lam 1 hk

/-- Subtype-indexed Dobiński-like formula
$\phi_{k,\lambda} = \frac{1}{e} \sum_{n \ge 1} \frac{1}{(n - 1)!} (n - \lambda)_{k - 1, \lambda}$
over `{n : ℕ // 1 ≤ n}` for degenerate Bell numbers when $k \ge 1$. -/
theorem degenerateBellNumber_eq_inv_exp_one_mul_tsum_subtype_ge_one (lam : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    degenerateBellNumber lam k =
      1 / Real.exp 1 * ∑' n : {n : ℕ // 1 ≤ n},
        1 / (((n : ℕ) - 1).factorial : ℝ) *
          degenerateDescFactorial lam (((n : ℕ) : ℝ) - lam) (k - 1) := by
  rw [(hasSum_subtype_ge_one_inv_factorial_mul_degenerateDescFactorial lam hk).tsum_eq,
    ← mul_assoc, one_div_mul_cancel (Real.exp_ne_zero 1), one_mul]

/-- Radius-of-convergence sharpness witness: at $\lambda = 2$ and $t = 1$ (where
$|\lambda t| = 2 \ge 1$), the degenerate exponential Taylor series
$\sum_{k=0}^{\infty} (1)_{k, 2} \frac{1^k}{k!}$ diverges. -/
theorem not_summable_degenerateDescFactorial_two_one_div_factorial :
    ¬ Summable (fun k : ℕ ↦
        degenerateDescFactorial (2 : ℝ) 1 k * ((1 : ℝ) ^ k / (k.factorial : ℝ))) := by
  intro hsum
  let a : ℕ → ℝ := fun k ↦
    degenerateDescFactorial (2 : ℝ) 1 k * ((1 : ℝ) ^ k / (k.factorial : ℝ))
  have hlow : ∀ m : ℕ, (1 / 2 : ℝ) ≤ |a (m + 2)| := by
    intro m
    induction m with
    | zero => dsimp only [a]; norm_num [degenerateDescFactorial_two, Nat.factorial]
    | succ m ih =>
      have hstep : a (m + 3) =
          a (m + 2) * ((1 - ((m + 2 : ℕ) : ℝ) * 2) / (((m + 2 : ℕ) : ℝ) + 1)) := by
        dsimp only [a]; simp only [one_pow]
        have hf0 : ((m + 2).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 2))
        have hm1 : (((m + 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
        rw [show m + 3 = (m + 2) + 1 from rfl, degenerateDescFactorial_succ, Nat.factorial_succ]
        push_cast; field_simp [hf0, hm1]
      have hratio : 1 ≤ |1 - ((m + 2 : ℕ) : ℝ) * 2| / (((m + 2 : ℕ) : ℝ) + 1) := by
        have hneg : 1 - ((m + 2 : ℕ) : ℝ) * 2 ≤ 0 := by push_cast; linarith
        have hden : 0 < ((m + 2 : ℕ) : ℝ) + 1 := by positivity
        rw [abs_of_nonpos hneg, one_le_div hden]; push_cast; linarith
      rw [show m + 1 + 2 = m + 3 by omega, hstep, abs_mul, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) + 1)]
      calc
        (1 / 2 : ℝ) = (1 / 2 : ℝ) * 1 := by ring
        _ ≤ |a (m + 2)| * (|1 - ((m + 2 : ℕ) : ℝ) * 2| / (((m + 2 : ℕ) : ℝ) + 1)) :=
          mul_le_mul ih hratio zero_le_one (abs_nonneg _)
  have htend : Filter.Tendsto (fun m : ℕ ↦ |a (m + 2)|) Filter.atTop (𝓝 0) := by
    have hn := (hsum : Summable a).norm.tendsto_atTop_zero
    exact (hn.congr fun k ↦ Real.norm_eq_abs (a k)).comp (Filter.tendsto_add_atTop_nat 2)
  have hle : (1 / 2 : ℝ) ≤ 0 := ge_of_tendsto' htend hlow
  norm_num at hle

/-- Concrete benchmark evaluation witness on $\mathbb{R}$ and $C^\infty(\mathbb{R}, \mathbb{R})$:
exhibits explicit values of degenerate Bell numbers ($\phi_{2,2} = 0$, $\phi_{2,0} = 2$,
$\phi_{3,2} = 1$), verifies the normal-ordered differential operator $(x \frac{\mathrm{d}}
{\mathrm{d}x})_{2,2}$ on $e^x$ at $x = 1$, and witnesses non-triviality of `SmoothRealFun`. -/
theorem exists_degenerateCombinatorics_witness :
    degenerateBellNumber (2 : ℝ) 2 = 0 ∧
      degenerateBellNumber (0 : ℝ) 2 = 2 ∧
      degenerateBellNumber (2 : ℝ) 3 = 1 ∧
      (Polynomial.aeval (smoothMulXOp * smoothDerivOp) (degenerateDescPochhammer ℝ 2 2)
          ⟨Real.exp, mem_smoothRealSubmodule.mpr Real.contDiff_exp⟩ : ℝ → ℝ) 1 = 0 ∧
      ∃ f : SmoothRealFun, f ≠ 0 ∧
        (Polynomial.aeval (smoothMulXOp * smoothDerivOp) (degenerateDescPochhammer ℝ 2 2)
            f : ℝ → ℝ) 1 = 0 := by
  have hb22 : degenerateBellNumber (2 : ℝ) 2 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, degenerateBellNumber_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; norm_num
  have hb02 : degenerateBellNumber (0 : ℝ) 2 = 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, degenerateBellNumber_succ, Finset.sum_range_succ,
      Finset.sum_range_one]; norm_num
  have hb23 : degenerateBellNumber (2 : ℝ) 3 = 1 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, degenerateBellNumber_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one, hb22, mul_zero, add_zero,
      degenerateDescFactorial_two]; norm_num
  let f : SmoothRealFun := ⟨Real.exp, mem_smoothRealSubmodule.mpr Real.contDiff_exp⟩
  have hf_ne : f ≠ 0 := by
    intro hf0
    have h0 : (f : ℝ → ℝ) 0 = 1 := Real.exp_zero
    have h0' : (f : ℝ → ℝ) 0 = 0 := congrArg (fun g : SmoothRealFun ↦ (g : ℝ → ℝ) 0) hf0
    linarith
  have hf_op :
      (Polynomial.aeval (smoothMulXOp * smoothDerivOp) (degenerateDescPochhammer ℝ 2 2)
          f : ℝ → ℝ) 1 = 0 := by
    rw [aeval_smoothNumberOp_degenerateDescPochhammer_apply_of_contDiff 2 (by decide : 1 ≤ 2)
      Real.exp Real.contDiff_exp 1]
    have hexp1 : deriv^[1] Real.exp 1 = Real.exp 1 := by simp [Real.deriv_exp]
    have hexp2 : deriv^[2] Real.exp 1 = Real.exp 1 := by
      simp [Function.iterate_succ_apply', Real.deriv_exp]
    have hs21 : degenerateStirlingSecond (2 : ℝ) 2 1 = -1 := by
      have h := degenerateStirlingSecond_succ_succ (2 : ℝ) 1 0; norm_num at h; exact h
    have hs22 : degenerateStirlingSecond (2 : ℝ) 2 2 = 1 := degenerateStirlingSecond_self 2 2
    have hicc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
    rw [hicc, Finset.sum_pair (by decide), hs21, hs22, hexp1, hexp2]; ring
  exact ⟨hb22, hb02, hb23, hf_op, f, hf_ne, hf_op⟩

end CalculusAndDobinski

end Papers.arxiv_2204_02595
