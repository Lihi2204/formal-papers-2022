module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   involving degenerate Stirling numbers associated with several degenerate polynomials and
   numbers", arXiv:2205.01928, https://arxiv.org/abs/2205.01928, DOI:
   https://doi.org/10.1134/S1061920823010041. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2205_01928.DegenerateStirling

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degenerate Fubini Polynomials and Stirling Log-Sum Identities (Kim--Kim Theorems 13--15, Cor. 16)

Formalization of classical and degenerate Fubini polynomials $F_n(x)$ and $F_{n, \lambda}(x)$,
their exponential generating functions, integral and differential recurrences (Theorems 13 and 14
and the remark following Theorem 14), geometric-Pochhammer infinite series (eqs. (65)--(67)),
Theorem 15, and Corollary 16 from Sections 1--2 (eqs. (8)--(9), (17)--(18), (62)--(71)) of
Taekyun Kim and Dae San Kim, *"Some identities involving degenerate Stirling numbers associated
with several degenerate polynomials and numbers"* (`arXiv:2205.01928`).

## Main declarations

- `Papers.arxiv_2205_01928.degFubiniPoly`, `Papers.arxiv_2205_01928.fubiniPoly`,
  `Papers.arxiv_2205_01928.eval_degFubiniPoly`, `Papers.arxiv_2205_01928.eval_fubiniPoly`,
  `Papers.arxiv_2205_01928.degFubiniPoly_zero_left`,
  `Papers.arxiv_2205_01928.tendsto_eval_degFubiniPoly_zero`,
  `Papers.arxiv_2205_01928.degFubiniPoly_generating_function`,
  `Papers.arxiv_2205_01928.fubiniPoly_generating_function`: classical and degenerate Fubini
  polynomials, classical limit $\lambda \to 0$, and exponential generating functions.
- `Papers.arxiv_2205_01928.integral_eval_degFubiniPoly_div`,
  `Papers.arxiv_2205_01928.one_add_mul_eval_degFubiniPoly`,
  `Papers.arxiv_2205_01928.integral_eval_degFubiniPoly_succ_add`,
  `Papers.arxiv_2205_01928.degFubiniPoly_succ_eq_derivative`,
  `Papers.arxiv_2205_01928.eval_degFubiniPoly_succ_eq_deriv`,
  `Papers.arxiv_2205_01928.sum_stirlingSecond_mul_pred_factorial_add`: Theorems 13 and 14 and
  the remark following Theorem 14.
- `Papers.arxiv_2205_01928.hasSum_pow_mul_degenerateDescFactorial`,
  `Papers.arxiv_2205_01928.one_div_one_sub_mul_eval_degFubiniPoly_eq_tsum`,
  `Papers.arxiv_2205_01928.hasSum_degenerateDescFactorial_mul_half_pow_succ`,
  `Papers.arxiv_2205_01928.eval_one_degFubiniPoly_eq_tsum`: geometric-Pochhammer infinite series
  for $F_{n, \lambda}(x / (1 - x))$ and $F_{n, \lambda}(1)$.
- `Papers.arxiv_2205_01928.one_add_X_mul_logOneAddSeries_sub_X`,
  `Papers.arxiv_2205_01928.X_mul_degExp_sub_degExp_add_one`,
  `Papers.arxiv_2205_01928.sum_degLogCoeff_mul_stirlingSecond`,
  `Papers.arxiv_2205_01928.sum_degenerateDescFactorial_inv_mul_stirlingSecond`,
  `Papers.arxiv_2205_01928.sum_neg_one_pow_factorial_mul_stirlingSecond`,
  `Papers.arxiv_2205_01928.exists_degFubini_witness`: Theorem 15, Corollary 16, and
  non-vacuity/sharpness witness.

## Source correspondence (`main.tex`)

- Eqs. (8)--(9): `fubiniPoly`, `eval_fubiniPoly`,
  `fubiniPoly_generating_function`, `fubiniPoly_generating_function_subst`.
- Eqs. (17)--(18): `degFubiniPoly`, `eval_degFubiniPoly`,
  `degFubiniPoly_zero_left`, `degFubiniPoly_generating_function`,
  `degFubiniPoly_generating_function_subst`.
- Eq. (62) & Theorem 13: `integral_eval_degFubiniPoly_div`,
  `one_add_mul_eval_degFubiniPoly`, `integral_eval_degFubiniPoly_succ_add`.
- Theorem 14 (eqs. (63)--(64), , ): `degFubiniPoly_succ_eq_derivative`,
  `eval_degFubiniPoly_succ_eq_deriv`.
- Remark after Theorem 14 (lines 561--567): `sum_stirlingSecond_mul_pred_factorial_add`.
- Eqs. (65)--(67):
  `hasSum_pow_mul_degenerateDescFactorial`, `one_div_one_sub_mul_eval_degFubiniPoly_eq_tsum`,
  `hasSum_degenerateDescFactorial_mul_half_pow_succ`, `eval_one_degFubiniPoly_eq_tsum`.
- Eqs. (68)--(71) (--), Theorem 15, & Corollary 16:
  `one_add_X_mul_logOneAddSeries_sub_X`, `X_mul_degExp_sub_degExp_add_one`,
  `sum_degLogCoeff_mul_stirlingSecond`, `sum_degenerateDescFactorial_inv_mul_stirlingSecond`,
  `sum_neg_one_pow_factorial_mul_stirlingSecond`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01928

open Finset Polynomial
open scoped Topology PowerSeries intervalIntegral

/-! ### Private algebraic and analytic helpers -/

section PrivateHelpers

private lemma sum_range_eq_sum_Icc_one_fub {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range m, f (j + 1) = ∑ k ∈ Finset.Icc 1 m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos m)]

private lemma sum_range_succ_eq_sum_Icc_one_fub {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → M) (hf0 : f 0 = 0) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Finset.sum_range_succ', hf0, add_zero, sum_range_eq_sum_Icc_one_fub]

private lemma inv_factorial_rat_smul_mul_factorial_fub {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) : (n.factorial : ℚ)⁻¹ • ((n.factorial : R) * x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma factorial_mul_inv_factorial_rat_smul_fub {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) : (n.factorial : R) * ((n.factorial : ℚ)⁻¹ • x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma descPochhammer_eval_natCast_fub {A : Type*} [CommRing A] (j k : ℕ) :
    (descPochhammer A j).eval (k : A) = (k.descFactorial j : A) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih]
    by_cases hjk : j ≤ k
    · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hjk, mul_comm]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hjk),
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]

private lemma continuous_stirlingSecond_fub (n k : ℕ) :
    Continuous (fun lam : ℝ ↦ stirlingSecond lam n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa [stirlingSecond_zero_zero] using continuous_const
    | succ k => simpa [stirlingSecond_zero_succ] using continuous_const
  | succ n ih =>
    cases k with
    | zero => simpa [stirlingSecond_succ_zero] using continuous_const
    | succ k =>
      simp only [stirlingSecond_succ_succ]
      exact (ih k).add
        ((continuous_const.sub (continuous_const.mul continuous_id)).mul (ih (k + 1)))

private lemma integral_eval_div_of_coeff_zero_fub (P : ℝ[X]) (n : ℕ) (c : ℕ → ℝ)
    (hP : P = ∑ k ∈ Finset.range (n + 1), C (c k) * X ^ k) (hc0 : c 0 = 0) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, P.eval t / t) = ∑ k ∈ Finset.Icc 1 n, c k * (x ^ k / (k : ℝ)) := by
  set Q : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 n, c k * t ^ (k - 1)
  set G : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 n, c k * (t ^ k / (k : ℝ))
  have hne0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by
    rw [MeasureTheory.ae_iff]; simp
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) x → P.eval t / t = Q t := by
    filter_upwards [hne0] with t ht _
    rw [hP, Polynomial.eval_finsetSum]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [sum_range_succ_eq_sum_Icc_one_fub n _ (by simp [hc0]), Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ ht]
  have hcongr : (∫ t in (0 : ℝ)..x, P.eval t / t) = ∫ t in (0 : ℝ)..x, Q t :=
    intervalIntegral.integral_congr_ae hae
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt G (Q t) t := fun t _ ↦ by
    dsimp only [G, Q]
    refine HasDerivAt.fun_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp := ((hasDerivAt_pow k t).div_const (k : ℝ)).const_mul (c k)
    exact hp.congr_deriv (by field_simp [hk0])
  have hint : IntervalIntegrable Q MeasureTheory.volume (0 : ℝ) x := by
    refine Continuous.intervalIntegrable ?_ 0 x
    exact continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_pow (k - 1))
  have hG0 : G 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hk1 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [zero_pow hk1]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hG0, sub_zero]

end PrivateHelpers

/-! ### Classical and degenerate Fubini polynomials (eqs. (8), (9), (17), (18)) -/

section FubiniAndDegFubini

variable {A : Type*} [CommRing A]

/-- Degenerate Fubini polynomial
$F_{n, \lambda}(X) = \sum_{k=0}^n S_{2, \lambda}(n, k)\, k!\, X^k \in A[X]$ over a commutative
ring $A$ (eqs. (17)--(18)). -/
noncomputable def degFubiniPoly (lam : A) (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C (stirlingSecond lam n k * (k.factorial : A)) * X ^ k

/-- Unfolding identity for `degFubiniPoly`. -/
theorem degFubiniPoly_def (lam : A) (n : ℕ) :
    degFubiniPoly lam n =
      ∑ k ∈ Finset.range (n + 1), C (stirlingSecond lam n k * (k.factorial : A)) * X ^ k := rfl

@[simp, grind =] theorem degFubiniPoly_zero (lam : A) : degFubiniPoly lam 0 = 1 := by
  simp [degFubiniPoly_def]

@[simp, grind =] theorem degFubiniPoly_one (lam : A) : degFubiniPoly lam 1 = X := by
  rw [degFubiniPoly_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

@[simp, grind =] theorem coeff_degFubiniPoly (lam : A) (n k : ℕ) :
    (degFubiniPoly lam n).coeff k = stirlingSecond lam n k * (k.factorial : A) := by
  rw [degFubiniPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · rw [stirlingSecond_eq_zero_of_lt lam (by omega), zero_mul]

/-- **Eq. (18)**: explicit Stirling expansion
$F_{n, \lambda}(x) = \sum_{k=0}^n S_{2, \lambda}(n, k)\, k!\, x^k$ for all $n \in \mathbb{N}$. -/
theorem eval_degFubiniPoly (lam x : A) (n : ℕ) :
    (degFubiniPoly lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), stirlingSecond lam n k * (k.factorial : A) * x ^ k := by
  simp [degFubiniPoly_def, Polynomial.eval_finsetSum]

/-- Positive-index evaluation $F_{n, \lambda}(x) = \sum_{k=1}^n S_{2, \lambda}(n, k)\, k!\, x^k$
for $n \ge 1$. -/
theorem eval_degFubiniPoly_of_pos (lam x : A) {n : ℕ} (hn : 1 ≤ n) :
    (degFubiniPoly lam n).eval x =
      ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (k.factorial : A) * x ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [eval_degFubiniPoly]
  exact sum_range_succ_eq_sum_Icc_one_fub (m + 1) _ (by simp)

/-- Ring homomorphisms commute with `degFubiniPoly`. -/
@[simp] theorem map_degFubiniPoly {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (n : ℕ) :
    (degFubiniPoly lam n).map f = degFubiniPoly (f lam) n := by
  rw [degFubiniPoly_def, degFubiniPoly_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul,
      map_natCast, map_stirlingSecond]

end FubiniAndDegFubini

section FubiniPoly

variable (A : Type*) [CommRing A]

/-- Classical Fubini polynomial $F_n(X) = \sum_{k=0}^n S_2(n, k)\, k!\, X^k \in A[X]$ over a
commutative ring $A$ (eqs. (8)--(9)). -/
noncomputable def fubiniPoly (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C ((Nat.stirlingSecond n k : A) * (k.factorial : A)) * X ^ k

/-- Unfolding identity for `fubiniPoly`. -/
theorem fubiniPoly_def (n : ℕ) :
    fubiniPoly A n =
      ∑ k ∈ Finset.range (n + 1), C ((Nat.stirlingSecond n k : A) * (k.factorial : A)) * X ^ k :=
  rfl

@[simp, grind =] theorem fubiniPoly_zero : fubiniPoly A 0 = 1 := by simp [fubiniPoly_def]

@[simp, grind =] theorem fubiniPoly_one : fubiniPoly A 1 = X := by
  rw [fubiniPoly_def, Finset.sum_range_succ, Finset.sum_range_one]; simp [Nat.stirlingSecond_self]

@[simp, grind =] theorem coeff_fubiniPoly (n k : ℕ) :
    (fubiniPoly A n).coeff k = (Nat.stirlingSecond n k : A) * (k.factorial : A) := by
  rw [fubiniPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)]

variable {A}

/-- **Eq. (9)**: explicit Stirling expansion $F_n(x) = \sum_{k=0}^n S_2(n, k)\, k!\, x^k$ for all
$n \in \mathbb{N}$. -/
theorem eval_fubiniPoly (x : A) (n : ℕ) :
    (fubiniPoly A n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : A) * (k.factorial : A) * x ^ k := by
  simp [fubiniPoly_def, Polynomial.eval_finsetSum]

/-- Ring homomorphisms commute with `fubiniPoly`. -/
@[simp] theorem map_fubiniPoly {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ) :
    (fubiniPoly A n).map f = fubiniPoly B n := by
  simp [fubiniPoly_def, Polynomial.map_sum]

/-- Classical specialization $F_{n, 0}(X) = F_n(X)$. -/
@[simp] theorem degFubiniPoly_zero_left (n : ℕ) : degFubiniPoly (0 : A) n = fubiniPoly A n := by
  simp [degFubiniPoly_def, fubiniPoly_def]

end FubiniPoly

/-! ### Generating functions, Theorems 13 and 14, and infinite series (eqs. (62)--(67)) -/

section FubiniIdentities

/-- Classical limit $\lim_{\lambda \to 0} F_{n, \lambda}(x) = F_n(x)$ on $\mathbb{R}$. -/
theorem tendsto_eval_degFubiniPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degFubiniPoly lam n).eval x) (𝓝 0)
      (𝓝 ((fubiniPoly ℝ n).eval x)) := by
  have hc : Continuous (fun lam : ℝ ↦ (degFubiniPoly lam n).eval x) := by
    simp_rw [eval_degFubiniPoly]
    exact continuous_finsetSum _ fun k _ ↦
      ((continuous_stirlingSecond_fub n k).mul continuous_const).mul continuous_const
  simpa [degFubiniPoly_zero_left] using hc.tendsto 0

/-- **Eq. (17)** (formal substitution form): over any commutative $\mathbb{Q}$-algebra $R$,
$\bigl(\frac{1}{1 - X}\bigr)\bigl(x (e_\lambda(X) - 1)\bigr) =
\sum_{n=0}^\infty F_{n, \lambda}(x) \frac{X^n}{n!}$. -/
theorem degFubiniPoly_generating_function_subst {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) :
    (PowerSeries.invOneSubPow R 1 : R⟦X⟧).subst
        (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (degFubiniPoly lam n).eval x := by
  have hE : PowerSeries.HasSubst (PowerSeries.degExp lam 1 - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hcx : PowerSeries.HasSubst (x • (PowerSeries.X : R⟦X⟧)) := PowerSeries.HasSubst.smul_X' x
  have hcomp :
      (PowerSeries.invOneSubPow R 1 : R⟦X⟧).subst
          (PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) =
        (PowerSeries.rescale x (PowerSeries.invOneSubPow R 1 : R⟦X⟧)).subst
          (PowerSeries.degExp lam 1 - 1) := by
    rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hcx hE,
      PowerSeries.subst_smul hE, PowerSeries.subst_X hE, PowerSeries.smul_eq_C_mul]
  have hinv1 : (PowerSeries.invOneSubPow R 1 : R⟦X⟧) = PowerSeries.mk 1 := by
    ext m; simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
  rw [hcomp]
  ext n
  rw [PowerSeries.coeff_mk, ← inv_factorial_rat_smul_mul_factorial_fub n (PowerSeries.coeff n _),
    factorial_mul_coeff_subst_degExp_sub_one, eval_degFubiniPoly]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hinv1, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, Pi.one_apply, mul_one]; ring

/-- **Eq. (17)** (multiplicative inverse form): over any commutative $\mathbb{Q}$-algebra $R$,
$\bigl(1 - x (e_\lambda(X) - 1)\bigr) \sum_{n=0}^\infty F_{n, \lambda}(x) \frac{X^n}{n!} = 1$. -/
theorem degFubiniPoly_generating_function {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (1 - PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)) *
        (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (degFubiniPoly lam n).eval x) = 1 := by
  set u : R⟦X⟧ := PowerSeries.C x * (PowerSeries.degExp lam 1 - 1)
  have hu : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [u])
  have hunit : (1 - PowerSeries.X : R⟦X⟧) * (PowerSeries.invOneSubPow R 1 : R⟦X⟧) = 1 := by
    have h := (PowerSeries.invOneSubPow R 1).inv_val
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at h
  have hsub := congrArg (PowerSeries.subst u) hunit
  rw [PowerSeries.subst_mul hu, PowerSeries.subst_sub hu, ← PowerSeries.coe_substAlgHom hu,
    map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hu] at hsub
  rwa [← degFubiniPoly_generating_function_subst]

/-- **Eq. (8)** (formal substitution form): over any commutative $\mathbb{Q}$-algebra $R$,
$\bigl(\frac{1}{1 - X}\bigr)\bigl(x (e^X - 1)\bigr) = \sum_{n=0}^\infty F_n(x) \frac{X^n}{n!}$. -/
theorem fubiniPoly_generating_function_subst {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.invOneSubPow R 1 : R⟦X⟧).subst (PowerSeries.C x * (PowerSeries.exp R - 1)) =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (fubiniPoly R n).eval x := by
  simpa using degFubiniPoly_generating_function_subst (0 : R) x

/-- **Eq. (8)** (multiplicative inverse form): over any commutative $\mathbb{Q}$-algebra $R$,
$\bigl(1 - x (e^X - 1)\bigr) \sum_{n=0}^\infty F_n(x) \frac{X^n}{n!} = 1$. -/
theorem fubiniPoly_generating_function {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (1 - PowerSeries.C x * (PowerSeries.exp R - 1)) *
        (PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (fubiniPoly R n).eval x) = 1 := by
  simpa using degFubiniPoly_generating_function (0 : R) x

/-- **Eq. (62)**: for $n \ge 1$ and $\lambda, x \in \mathbb{R}$,
$\int_0^x \frac{F_{n, \lambda}(t)}{t}\, dt = \sum_{k=1}^n S_{2, \lambda}(n, k)\, (k - 1)!\, x^k$. -/
theorem integral_eval_degFubiniPoly_div (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..x, (degFubiniPoly lam n).eval t / t) =
      ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * ((k - 1).factorial : ℝ) * x ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [integral_eval_div_of_coeff_zero_fub (degFubiniPoly lam (m + 1)) (m + 1)
    (fun k ↦ stirlingSecond lam (m + 1) k * (k.factorial : ℝ))
    (degFubiniPoly_def lam (m + 1)) (by simp) x]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; field_simp [hj1]

/-- **Theorem 13** (first identity): for $n \ge 1$ over any commutative ring $A$,
$(1 + x) F_{n, \lambda}(x) = \sum_{k=1}^{n+1} S_{2, \lambda}(n + 1, k) (k - 1)! x^k +
n\lambda \sum_{k=1}^n S_{2, \lambda}(n, k) (k - 1)! x^k$. -/
theorem one_add_mul_eval_degFubiniPoly {A : Type*} [CommRing A] (lam x : A) {n : ℕ} (hn : 1 ≤ n) :
    (1 + x) * (degFubiniPoly lam n).eval x =
      ∑ k ∈ Finset.Icc 1 (n + 1), stirlingSecond lam (n + 1) k * ((k - 1).factorial : A) * x ^ k +
        (n : A) * lam *
          ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * ((k - 1).factorial : A) * x ^ k := by
  have hshift1 :
      ∑ k ∈ Finset.Icc 1 (n + 1),
          stirlingSecond lam (n + 1) k * ((k - 1).factorial : A) * x ^ k =
        ∑ j ∈ Finset.range (n + 1),
          stirlingSecond lam (n + 1) (j + 1) * (j.factorial : A) * x ^ (j + 1) := by
    rw [← sum_range_eq_sum_Icc_one_fub]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel]
  have hsplit :
      ∑ j ∈ Finset.range (n + 1),
          stirlingSecond lam (n + 1) (j + 1) * (j.factorial : A) * x ^ (j + 1) =
        x * (degFubiniPoly lam n).eval x +
          (∑ j ∈ Finset.range (n + 1),
            stirlingSecond lam n (j + 1) * ((j + 1).factorial : A) * x ^ (j + 1)) -
          (n : A) * lam *
            ∑ j ∈ Finset.range (n + 1),
              stirlingSecond lam n (j + 1) * (j.factorial : A) * x ^ (j + 1) := by
    have hterm : ∀ j ∈ Finset.range (n + 1),
        stirlingSecond lam (n + 1) (j + 1) * (j.factorial : A) * x ^ (j + 1) =
          x * (stirlingSecond lam n j * (j.factorial : A) * x ^ j) +
            stirlingSecond lam n (j + 1) * ((j + 1).factorial : A) * x ^ (j + 1) -
            (n : A) * lam * (stirlingSecond lam n (j + 1) * (j.factorial : A) * x ^ (j + 1)) := by
      intro j _
      rw [stirlingSecond_succ_succ, pow_succ x j, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← eval_degFubiniPoly, ← Finset.mul_sum]
  have hmid :
      ∑ j ∈ Finset.range (n + 1),
          stirlingSecond lam n (j + 1) * ((j + 1).factorial : A) * x ^ (j + 1) =
        (degFubiniPoly lam n).eval x := by
    rw [Finset.sum_range_succ, stirlingSecond_eq_zero_of_lt lam n.lt_succ_self, zero_mul, zero_mul,
      add_zero, eval_degFubiniPoly_of_pos lam x hn,
      sum_range_eq_sum_Icc_one_fub n (fun k ↦ stirlingSecond lam n k * (k.factorial : A) * x ^ k)]
  have hlast :
      ∑ j ∈ Finset.range (n + 1),
          stirlingSecond lam n (j + 1) * (j.factorial : A) * x ^ (j + 1) =
        ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * ((k - 1).factorial : A) * x ^ k := by
    rw [Finset.sum_range_succ, stirlingSecond_eq_zero_of_lt lam n.lt_succ_self, zero_mul, zero_mul,
      add_zero, ← sum_range_eq_sum_Icc_one_fub]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Nat.add_sub_cancel]
  rw [hshift1, hsplit, hmid, hlast]; ring

/-- **Theorem 13** (second identity, integral form on $\mathbb{R}$): for $n \ge 1$ and
$\lambda, x \in \mathbb{R}$,
$\int_0^x \frac{F_{n+1, \lambda}(t)}{t}\, dt + n\lambda \int_0^x \frac{F_{n, \lambda}(t)}{t}\, dt
= (1 + x) F_{n, \lambda}(x)$. -/
theorem integral_eval_degFubiniPoly_succ_add (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..x, (degFubiniPoly lam (n + 1)).eval t / t) +
      (n : ℝ) * lam * (∫ t in (0 : ℝ)..x, (degFubiniPoly lam n).eval t / t) =
      (1 + x) * (degFubiniPoly lam n).eval x := by
  rw [integral_eval_degFubiniPoly_div lam x (Nat.le_succ_of_le hn),
    integral_eval_degFubiniPoly_div lam x hn, ← one_add_mul_eval_degFubiniPoly lam x hn]

/-- **Theorem 14** (polynomial form, eqs. (63)--(64)): for all $n \in \mathbb{N}$ over any
commutative ring $A$,
$F_{n+1, \lambda}(X) = (X - n\lambda) F_{n, \lambda}(X) + (X + X^2) F'_{n, \lambda}(X)$. -/
theorem degFubiniPoly_succ_eq_derivative {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degFubiniPoly lam (n + 1) =
      (X - C ((n : A) * lam)) * degFubiniPoly lam n +
        (X + X ^ 2) * Polynomial.derivative (degFubiniPoly lam n) := by
  ext k
  rw [sub_mul, add_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_add]
  cases k with
  | zero =>
    rw [coeff_degFubiniPoly, stirlingSecond_succ_zero, zero_mul, Polynomial.coeff_X_mul_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero, sq, mul_assoc X X,
      Polynomial.coeff_X_mul_zero, add_zero, add_zero, zero_sub, coeff_degFubiniPoly]
    cases n with
    | zero => simp
    | succ m => simp
  | succ k =>
    rw [coeff_degFubiniPoly, stirlingSecond_succ_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative, coeff_degFubiniPoly, coeff_degFubiniPoly]
    cases k with
    | zero =>
      rw [sq, mul_assoc X X, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul_zero]; ring
    | succ m =>
      rw [sq, mul_assoc X X, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul,
        Polynomial.coeff_derivative, coeff_degFubiniPoly, Nat.factorial_succ (m + 1), Nat.cast_mul]
      push_cast; ring

/-- **Theorem 14** (real `deriv` form): for all $n \in \mathbb{N}$ and $\lambda, x \in \mathbb{R}$,
$F_{n+1, \lambda}(x) = (x - n\lambda) F_{n, \lambda}(x) + (x + x^2) F'_{n, \lambda}(x)$. -/
theorem eval_degFubiniPoly_succ_eq_deriv (lam x : ℝ) (n : ℕ) :
    (degFubiniPoly lam (n + 1)).eval x =
      (x - (n : ℝ) * lam) * (degFubiniPoly lam n).eval x +
        (x + x ^ 2) * deriv (fun y ↦ (degFubiniPoly lam n).eval y) x := by
  simpa [Polynomial.deriv] using congrArg (Polynomial.eval x)
    (degFubiniPoly_succ_eq_derivative lam n)

/-- **Remark after Theorem 14**: for all $n \in \mathbb{N}$ over any commutative ring $A$,
$\sum_{k=1}^{n+1} S_{2, \lambda}(n + 1, k) (k - 1)! + n\lambda \sum_{k=1}^n S_{2, \lambda}(n, k)
(k - 1)!$ equals $1$ if $n = 0$ and $2 F_{n, \lambda}(1)$ if $n \ge 1$. -/
theorem sum_stirlingSecond_mul_pred_factorial_add {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), stirlingSecond lam (n + 1) k * ((k - 1).factorial : A) +
        (n : A) * lam *
          ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * ((k - 1).factorial : A) =
      if n = 0 then 1 else 2 * (degFubiniPoly lam n).eval 1 := by
  cases n with
  | zero => simp
  | succ m =>
    have h := (one_add_mul_eval_degFubiniPoly lam (1 : A) (Nat.succ_pos m)).symm
    simpa [one_add_one_eq_two] using h

/-- **Eq. (66)** (`HasSum` form): for $\lambda, x \in \mathbb{R}$ with $|x| < 1$ and
$n \in \mathbb{N}$,
$\sum_{k=0}^\infty x^k (k)_{n, \lambda} = \frac{1}{1 - x} F_{n, \lambda}\!\left(\frac{x}{1 -
x}\right)$. -/
theorem hasSum_pow_mul_degenerateDescFactorial (lam : ℝ) {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ x ^ k * degenerateDescFactorial lam (k : ℝ) n)
      (1 / (1 - x) * (degFubiniPoly lam n).eval (x / (1 - x))) := by
  have hx1 : 1 - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hnorm : ‖x‖ < 1 := by rwa [Real.norm_eq_abs]
  have hgeom : ∀ j : ℕ,
      HasSum (fun k : ℕ ↦ (descPochhammer ℝ j).eval (k : ℝ) * x ^ k)
        ((j.factorial : ℝ) * x ^ j / (1 - x) ^ (j + 1)) := fun j ↦ by
    have h := hasSum_descFactorial_mul_geometric_of_norm_lt_one' (R := ℝ) j hnorm
    have hlim_j :
        (j.factorial : ℝ) * x ^ j * (Ring.inverse (1 - x)) ^ (j + 1) =
          (j.factorial : ℝ) * x ^ j / (1 - x) ^ (j + 1) := by
      rw [Ring.inverse_eq_inv', inv_pow, div_eq_mul_inv]
    rw [hlim_j] at h
    exact h.congr_fun fun k ↦ by rw [descPochhammer_eval_natCast_fub]
  have hsum :
      HasSum (fun k : ℕ ↦
          ∑ j ∈ Finset.range (n + 1),
            stirlingSecond lam n j * ((descPochhammer ℝ j).eval (k : ℝ) * x ^ k))
        (∑ j ∈ Finset.range (n + 1),
          stirlingSecond lam n j * ((j.factorial : ℝ) * x ^ j / (1 - x) ^ (j + 1))) :=
    hasSum_sum fun j _ ↦ (hgeom j).mul_left (stirlingSecond lam n j)
  have hlim :
      (∑ j ∈ Finset.range (n + 1),
          stirlingSecond lam n j * ((j.factorial : ℝ) * x ^ j / (1 - x) ^ (j + 1))) =
        1 / (1 - x) * (degFubiniPoly lam n).eval (x / (1 - x)) := by
    rw [eval_degFubiniPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow, pow_succ' (1 - x) j]; field_simp [hx1]
  rw [hlim] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← degenerateDescFactorial_eq_sum_stirlingSecond, mul_comm]

/-- **Eq. (66)** (`tsum` form): for $\lambda, x \in \mathbb{R}$ with $|x| < 1$ and
$n \in \mathbb{N}$,
$\frac{1}{1 - x} F_{n, \lambda}\!\left(\frac{x}{1 - x}\right) =
\sum_{k=0}^\infty x^k (k)_{n, \lambda}$. -/
theorem one_div_one_sub_mul_eval_degFubiniPoly_eq_tsum (lam : ℝ) {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    1 / (1 - x) * (degFubiniPoly lam n).eval (x / (1 - x)) =
      ∑' k : ℕ, x ^ k * degenerateDescFactorial lam (k : ℝ) n :=
  (hasSum_pow_mul_degenerateDescFactorial lam hx n).tsum_eq.symm

/-- **Eq. (67)** (`HasSum` form): for all $\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$,
$\sum_{k=0}^\infty (k)_{n, \lambda} \left(\frac{1}{2}\right)^{k + 1} = F_{n, \lambda}(1)$. -/
theorem hasSum_degenerateDescFactorial_mul_half_pow_succ (lam : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam (k : ℝ) n * (1 / 2 : ℝ) ^ (k + 1))
      ((degFubiniPoly lam n).eval 1) := by
  have h := (hasSum_pow_mul_degenerateDescFactorial lam
    (show |(1 / 2 : ℝ)| < 1 by norm_num) n).mul_right (1 / 2 : ℝ)
  have hlim :
      1 / (1 - (1 / 2 : ℝ)) * (degFubiniPoly lam n).eval ((1 / 2 : ℝ) / (1 - 1 / 2)) * (1 / 2) =
        (degFubiniPoly lam n).eval 1 := by
    have harg : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    rw [harg]; ring
  rw [hlim] at h
  exact h.congr_fun fun k ↦ by rw [pow_succ]; ring

/-- **Eq. (67)** (`tsum` form): for all $\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$,
$F_{n, \lambda}(1) = \sum_{k=0}^\infty (k)_{n, \lambda} \left(\frac{1}{2}\right)^{k + 1}$. -/
theorem eval_one_degFubiniPoly_eq_tsum (lam : ℝ) (n : ℕ) :
    (degFubiniPoly lam n).eval 1 =
      ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n * (1 / 2 : ℝ) ^ (k + 1) :=
  (hasSum_degenerateDescFactorial_mul_half_pow_succ lam n).tsum_eq.symm

end FubiniIdentities

/-! ### Theorem 15 and Corollary 16 (eqs. (68)--(71)) -/

section StirlingLogSumIdentity

/-- **Eqs. (68)--(69)**: over any commutative $\mathbb{Q}$-algebra $R$,
$(1 + X) \log_\lambda(1 + X) - X =
(1 + \lambda) \sum_{n=2}^\infty \mathrm{degLogCoeff}(\lambda, n - 1) \frac{X^n}{n!}$. -/
theorem one_add_X_mul_logOneAddSeries_sub_X {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    (1 + PowerSeries.X) * logOneAddSeries lam - PowerSeries.X =
      PowerSeries.C (1 + lam) *
        PowerSeries.mk fun n ↦
          if 2 ≤ n then (n.factorial : ℚ)⁻¹ • degLogCoeff lam (n - 1) else 0 := by
  ext n
  rcases n with _ | _ | m
  · simp
  · rw [map_sub, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      coeff_logOneAddSeries_zero, add_zero, PowerSeries.coeff_X, ite_eq_left rfl,
      coeff_logOneAddSeries_succ, degLogCoeff_succ, degenerateDescFactorial_zero,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    simp
  · rw [← inv_factorial_rat_smul_mul_factorial_fub (m + 2) (PowerSeries.coeff (m + 2) _),
      ← inv_factorial_rat_smul_mul_factorial_fub (m + 2) (PowerSeries.coeff (m + 2) (_ * _))]
    congr 1
    rw [map_sub, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X,
      ite_eq_right (by omega : m + 2 ≠ 1), sub_zero, coeff_logOneAddSeries_succ,
      coeff_logOneAddSeries_succ, mul_add, factorial_mul_inv_factorial_rat_smul_fub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ite_eq_left (by omega : 2 ≤ m + 2),
      mul_left_comm ((m + 2).factorial : R), factorial_mul_inv_factorial_rat_smul_fub]
    have h1 :
        ((m + 2).factorial : R) *
            (((m + 1).factorial : ℚ)⁻¹ • degLogCoeff lam (m + 1)) =
          ((m + 2 : ℕ) : R) * degLogCoeff lam (m + 1) := by
      rw [Nat.factorial_succ (m + 1), Nat.cast_mul, mul_assoc,
        factorial_mul_inv_factorial_rat_smul_fub]
    have h2 : degLogCoeff lam (m + 2) =
        degLogCoeff lam (m + 1) * (lam - 1 - (m : R)) := by
      rw [degLogCoeff_succ, degLogCoeff_succ, degenerateDescFactorial_succ, mul_one]
    rw [h1, h2, show m + 2 - 1 = m + 1 by omega]; push_cast; ring

/-- **Eq. (71)**: over any commutative $\mathbb{Q}$-algebra $R$,
$X e_\lambda(X) - e_\lambda(X) + 1 =
\sum_{n=2}^\infty (1 + \lambda) (n - 1) (1)_{n - 1, \lambda} \frac{X^n}{n!}$. -/
theorem X_mul_degExp_sub_degExp_add_one {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries.X * PowerSeries.degExp lam 1 - PowerSeries.degExp lam 1 + 1 =
      PowerSeries.C (1 + lam) *
        PowerSeries.mk fun n ↦
          if 2 ≤ n then
            (n.factorial : ℚ)⁻¹ • (((n - 1 : ℕ) : R) * degenerateDescFactorial lam 1 (n - 1))
          else 0 := by
  ext n
  rcases n with _ | _ | m
  · simp
  · rw [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degExp,
      PowerSeries.coeff_degExp, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero 0),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    simp
  · rw [← inv_factorial_rat_smul_mul_factorial_fub (m + 2) (PowerSeries.coeff (m + 2) _),
      ← inv_factorial_rat_smul_mul_factorial_fub (m + 2) (PowerSeries.coeff (m + 2) (_ * _))]
    congr 1
    rw [map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_degExp,
      PowerSeries.coeff_degExp, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero (m + 1)),
      add_zero, mul_sub, factorial_mul_inv_factorial_rat_smul_fub, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, ite_eq_left (by omega : 2 ≤ m + 2),
      mul_left_comm ((m + 2).factorial : R), factorial_mul_inv_factorial_rat_smul_fub]
    have h1 :
        ((m + 2).factorial : R) *
            (((m + 1).factorial : ℚ)⁻¹ • degenerateDescFactorial lam 1 (m + 1)) =
          ((m + 2 : ℕ) : R) * degenerateDescFactorial lam 1 (m + 1) := by
      rw [Nat.factorial_succ (m + 1), Nat.cast_mul, mul_assoc,
        factorial_mul_inv_factorial_rat_smul_fub]
    rw [h1, degenerateDescFactorial_succ lam 1 (m + 1), show m + 2 - 1 = m + 1 by omega]
    push_cast; ring

private lemma mul_one_add_lam_sum_degLogCoeff_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) {n : ℕ} (hn : 2 ≤ n) :
    (1 + lam) * ∑ k ∈ Finset.Icc 2 n, degLogCoeff lam (k - 1) * stirlingSecond lam n k =
      (1 + lam) * (((n - 1 : ℕ) : R) * degenerateDescFactorial lam 1 (n - 1)) := by
  set E : R⟦X⟧ := PowerSeries.degExp lam 1 - 1
  have hE : PowerSeries.HasSubst E := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [E])
  have hsub := congrArg (PowerSeries.subst E) (one_add_X_mul_logOneAddSeries_sub_X lam)
  rw [PowerSeries.subst_sub hE, PowerSeries.subst_mul hE, PowerSeries.subst_add hE,
    ← PowerSeries.coe_substAlgHom hE, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hE, logOneAddSeries_subst_degExp_sub_one, PowerSeries.subst_mul hE,
    PowerSeries.subst_C,
    show (MvPowerSeries.C (1 + lam) : R⟦X⟧) = PowerSeries.C (1 + lam) from rfl] at hsub
  have hLHS_eq : (1 + E) * PowerSeries.X - E =
      PowerSeries.X * PowerSeries.degExp lam 1 - PowerSeries.degExp lam 1 + 1 := by
    dsimp only [E]; ring
  rw [hLHS_eq, X_mul_degExp_sub_degExp_add_one] at hsub
  have hcoef := congrArg (fun f : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n f) hsub
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ite_eq_left hn,
    mul_left_comm (n.factorial : R), factorial_mul_inv_factorial_rat_smul_fub,
    PowerSeries.coeff_C_mul, mul_left_comm (n.factorial : R),
    factorial_mul_coeff_subst_degExp_sub_one] at hcoef
  rw [hcoef]; congr 1; symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 1)]
  simp only [PowerSeries.coeff_mk, show ¬ 2 ≤ 0 by omega, show ¬ 2 ≤ 1 by omega, ↓reduceIte,
    mul_zero, zero_mul, add_zero]
  refine Finset.sum_bij (fun j _ ↦ j + 2) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ heq; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [ite_eq_left (by omega : 2 ≤ j + 2), factorial_mul_inv_factorial_rat_smul_fub]

/-- **Theorem 15** (all-$\lambda$ polynomial form): for all $n \ge 2$ over any commutative ring $A$,
$\sum_{k=2}^n (\lambda - 1)_{k - 2} S_{2, \lambda}(n, k) = (n - 1) (1)_{n - 1, \lambda}$. -/
theorem sum_degLogCoeff_mul_stirlingSecond {A : Type*} [CommRing A] (lam : A) {n : ℕ}
    (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, degLogCoeff lam (k - 1) * stirlingSecond lam n k =
      ((n - 1 : ℕ) : A) * degenerateDescFactorial lam 1 (n - 1) := by
  have hne : (1 + (X : ℚ[X])) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) h0
    simp [Polynomial.coeff_one, Polynomial.coeff_X] at hc
  have hQ :
      ∑ k ∈ Finset.Icc 2 n,
          degLogCoeff (X : ℚ[X]) (k - 1) * stirlingSecond (X : ℚ[X]) n k =
        ((n - 1 : ℕ) : ℚ[X]) * degenerateDescFactorial (X : ℚ[X]) 1 (n - 1) :=
    mul_left_cancel₀ hne (mul_one_add_lam_sum_degLogCoeff_eq (X : ℚ[X]) hn)
  let iZQ : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hiZQ : Function.Injective iZQ := Polynomial.map_injective _ Int.cast_injective
  have hiZQ_X : iZQ (X : ℤ[X]) = (X : ℚ[X]) := by simp [iZQ]
  have hZ :
      ∑ k ∈ Finset.Icc 2 n,
          degLogCoeff (X : ℤ[X]) (k - 1) * stirlingSecond (X : ℤ[X]) n k =
        ((n - 1 : ℕ) : ℤ[X]) * degenerateDescFactorial (X : ℤ[X]) 1 (n - 1) := by
    apply hiZQ
    rw [map_sum, map_mul, map_natCast, RingHom.map_degenerateDescFactorial, map_one, hiZQ_X, ← hQ]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_mul, map_degLogCoeff, map_stirlingSecond, hiZQ_X]
  let evA : ℤ[X] →+* A := Polynomial.eval₂RingHom (Int.castRingHom A) lam
  have hevA_X : evA (X : ℤ[X]) = lam := by simp [evA]
  have hA := congrArg evA hZ
  rw [map_sum, map_mul, map_natCast, RingHom.map_degenerateDescFactorial, map_one, hevA_X] at hA
  rw [← hA]; symm
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_mul, map_degLogCoeff, map_stirlingSecond, hevA_X]

/-- **Theorem 15** (paper form): for $n \ge 2$ over any field $K$ with $\lambda \neq 0$,
$\sum_{k=2}^n (1)_{k - 1, 1 / \lambda}\, \lambda^{k - 2}\, S_{2, \lambda}(n, k) =
(n - 1) (1)_{n - 1, \lambda}$. -/
theorem sum_degenerateDescFactorial_inv_mul_stirlingSecond {K : Type*} [Field K] {lam : K}
    (hlam : lam ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n,
        degenerateDescFactorial lam⁻¹ 1 (k - 1) * lam ^ (k - 2) * stirlingSecond lam n k =
      ((n - 1 : ℕ) : K) * degenerateDescFactorial lam 1 (n - 1) := by
  rw [← sum_degLogCoeff_mul_stirlingSecond lam hn]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k - 1 := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [degLogCoeff_eq_pow_mul_descFactorial hlam hk1, show k - 1 - 1 = k - 2 by omega]; ring

/-- **Corollary 16**: for $n \ge 2$ over any commutative ring $A$,
$\sum_{k=2}^n (-1)^{k - 2} (k - 2)! S_2(n, k) = n - 1$. -/
theorem sum_neg_one_pow_factorial_mul_stirlingSecond {A : Type*} [CommRing A] {n : ℕ}
    (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n,
        (-1 : A) ^ (k - 2) * ((k - 2).factorial : A) * (Nat.stirlingSecond n k : A) =
      ((n - 1 : ℕ) : A) := by
  have h := sum_degLogCoeff_mul_stirlingSecond (0 : A) hn
  rw [degenerateDescFactorial_zero_left, one_pow, mul_one] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k - 1 := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [degLogCoeff_zero_left hk1, stirlingSecond_zero_left, show k - 1 - 1 = k - 2 by omega]

end StirlingLogSumIdentity

/-! ### Non-vacuity and sharpness witness -/

/-- Concrete non-vacuity and guard-sharpness witness on $\mathbb{Q}$, $\mathbb{Z}$, and
$\mathbb{R}$ verifying `degFubiniPoly`, `fubiniPoly`, Theorems 13, 14, and 15, Corollary 16, and
the sharpness of $\lambda \neq 0$ in `sum_degenerateDescFactorial_inv_mul_stirlingSecond` at
$\lambda = 0, n = 3$. -/
theorem exists_degFubini_witness :
    (degFubiniPoly (1 / 3 : ℚ) 3).eval (1 / 2) = 67 / 36 ∧
      (fubiniPoly ℚ 3).eval (1 / 2) = 11 / 4 ∧
      (∫ t in (0 : ℝ)..(1 / 2), (degFubiniPoly (1 / 3 : ℝ) 4).eval t / t) +
          (3 : ℝ) * (1 / 3) *
            (∫ t in (0 : ℝ)..(1 / 2), (degFubiniPoly (1 / 3 : ℝ) 3).eval t / t) =
        (1 + 1 / 2) * (degFubiniPoly (1 / 3 : ℝ) 3).eval (1 / 2) ∧
      (degFubiniPoly (1 / 3 : ℝ) 4).eval (1 / 2) =
        (1 / 2 - (3 : ℝ) * (1 / 3)) * (degFubiniPoly (1 / 3 : ℝ) 3).eval (1 / 2) +
          (1 / 2 + (1 / 2 : ℝ) ^ 2) *
            deriv (fun y ↦ (degFubiniPoly (1 / 3 : ℝ) 3).eval y) (1 / 2) ∧
      ∑ k ∈ Finset.Icc 2 3,
          degenerateDescFactorial (1 / 3 : ℚ)⁻¹ 1 (k - 1) * (1 / 3 : ℚ) ^ (k - 2) *
            stirlingSecond (1 / 3 : ℚ) 3 k = 4 / 3 ∧
      ∑ k ∈ Finset.Icc 2 3,
          (-1 : ℤ) ^ (k - 2) * ((k - 2).factorial : ℤ) * (Nat.stirlingSecond 3 k : ℤ) = 2 ∧
      ∑ k ∈ Finset.Icc 2 3,
          degenerateDescFactorial (0 : ℚ)⁻¹ 1 (k - 1) * (0 : ℚ) ^ (k - 2) *
            stirlingSecond (0 : ℚ) 3 k ≠
        ((3 - 1 : ℕ) : ℚ) * degenerateDescFactorial (0 : ℚ) 1 (3 - 1) := by
  have hs31 : stirlingSecond (1 / 3 : ℚ) 3 1 = 2 / 9 := by
    simp [stirlingSecond_succ_succ, stirlingSecond_succ_zero]; norm_num
  have hs32 : stirlingSecond (1 / 3 : ℚ) 3 2 = 2 := by
    simp [stirlingSecond_succ_succ, stirlingSecond_succ_zero]; norm_num
  have hdfub : (degFubiniPoly (1 / 3 : ℚ) 3).eval (1 / 2) = 67 / 36 := by
    rw [eval_degFubiniPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [stirlingSecond_succ_zero, stirlingSecond_self, hs31, hs32, Nat.factorial]; norm_num
  have hfub : (fubiniPoly ℚ 3).eval (1 / 2) = 11 / 4 := by
    rw [eval_fubiniPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp [Nat.stirlingSecond, Nat.factorial]; norm_num
  have hthm15 : ∑ k ∈ Finset.Icc 2 3,
      degenerateDescFactorial (1 / 3 : ℚ)⁻¹ 1 (k - 1) * (1 / 3 : ℚ) ^ (k - 2) *
        stirlingSecond (1 / 3 : ℚ) 3 k = 4 / 3 := by
    rw [sum_degenerateDescFactorial_inv_mul_stirlingSecond (by norm_num) (by omega)]
    norm_num [degenerateDescFactorial_two]
  have hsharp : ∑ k ∈ Finset.Icc 2 3,
      degenerateDescFactorial (0 : ℚ)⁻¹ 1 (k - 1) * (0 : ℚ) ^ (k - 2) *
        stirlingSecond (0 : ℚ) 3 k ≠
      ((3 - 1 : ℕ) : ℚ) * degenerateDescFactorial (0 : ℚ) 1 (3 - 1) := by
    rw [show Finset.Icc 2 3 = {2, 3} by decide]; simp [Nat.stirlingSecond]
  exact ⟨hdfub, hfub, integral_eval_degFubiniPoly_succ_add (1 / 3) (1 / 2) (by omega),
    eval_degFubiniPoly_succ_eq_deriv (1 / 3) (1 / 2) 3, hthm15,
    sum_neg_one_pow_factorial_mul_stirlingSecond (A := ℤ) (by omega), hsharp⟩

end Papers.arxiv_2205_01928
