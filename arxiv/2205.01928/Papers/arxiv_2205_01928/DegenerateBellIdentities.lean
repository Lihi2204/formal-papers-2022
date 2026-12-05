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
public import Papers.arxiv_2205_01928.DegenerateEulerAndBernoulli

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degenerate Bell Polynomials and Stirling--Bernoulli Identities (Kim--Kim Theorems 11--12)

Formalization of degenerate Bell polynomials $\phi_{n, \lambda}(x)$ and numbers
$\phi_{n, \lambda}$, their EGF (eq. (13)), Dobiński and shifted series (eqs. (49), (54)--(57)),
the iterated degenerate Euler operator (eq. (50)), Theorem 11 (eqs. (52)--(53)), Theorem 12
(eqs. (58)--(60)), the sharp $x = 1$ identity with a Case-1 erratum counterexample to the literal
$1/n!$ prefactor in eq. (509), and eq. (61) from Sections 1--2 (`lines 137--146`, `427--522`) of
Taekyun Kim and Dae San Kim, *"Some identities involving degenerate Stirling numbers associated with
several degenerate polynomials and numbers"* (`arXiv:2205.01928`).

## Source correspondence (`main.tex`)

- Eq. (13) (lines 137--146): `degBellPoly`, `degBellNumber`, `eval_degBellPoly`,
  `eval_degBellPoly_of_pos`, `degBellPoly_zero_left`, `degBellNumber_eq_sum`,
  `tendsto_eval_degBellPoly_zero`, `degBellPoly_generating_function`.
- Eqs. (49)--(50) (lines 427--435): `hasSum_degBellPoly_dobinski`,
  `eval_degBellPoly_eq_inv_exp_mul_tsum`, `eval_degBellPoly_eq_exp_neg_mul_tsum`,
  `degEulerDerivOp`, `degEulerDerivOp_pow`, `degEulerDerivOp_exp`,
  `eval_degBellPoly_eq_inv_exp_mul_degEulerDerivOp`,
  `eval_degBellPoly_eq_exp_neg_mul_degEulerDerivOp`.
- Theorem 11 & eqs. (52)--(57) (lines 441--482): `degBellPoly_succ_eq_derivative`,
  `degBellPoly_succ_eq_sum`, `eval_degBellPoly_succ_eq_sum`, `eval_degBellPoly_succ_eq_deriv`,
  `eval_degBellPoly_succ_eq_exp_neg_mul_tsum_shift`,
  `hasSum_degenerateDescFactorial_add_one_sub_lam`,
  `sum_stirlingSecond_mul_pow_pred_eq_exp_neg_mul_tsum`, `sum_degenerateDescFactorial_sub_lam_eq`,
  `hasSum_sum_degenerateDescFactorial_sub_lam`,
  `sum_stirlingSecond_mul_pow_div_eq_exp_neg_mul_tsum`, `deriv_sum_stirlingSecond_mul_pow_div`,
  `integral_eval_degBellPoly_div`.
- Eqs. (58)--(61) & Theorem 12 (lines 483--522): `degExp_sub_one_mul_sum_degExp`,
  `X_mul_sum_degExp_eq_sub_egf_degBernoulliPoly`, `sum_degExp_eq_egf_degBernoulliPoly`,
  `sum_Icc_degenerateDescFactorial_sub_lam_eq_sub`, `sum_Icc_degenerateDescFactorial_sub_lam`,
  `sum_C_stirlingSecond_mul_X_pow_eq_sum_degBellPoly`,
  `sum_stirlingSecond_mul_pow_smul_inv_eq_sum_degBellPoly`,
  `sum_stirlingSecond_mul_pow_div_eq_sum_degBellPoly`, `degBell_stirlingSecond_one_erratum`,
  `sum_stirlingSecond_smul_inv_eq_sum_degBellNumber`, `sum_stirlingSecond_div_eq_sum_degBellNumber`,
  `sum_stirlingSecond_mul_pow_smul_inv_sq_eq_sum_degBellPoly`,
  `sum_stirlingSecond_mul_pow_div_sq_eq_sum_degBellPoly`,
  `sum_stirlingSecond_mul_pow_div_sq_eq_integral`, `exists_degBell_witness`.

## Formalization Notes

- **Case 1 (repairable)**: `main.tex:509` writes $\frac{1}{n!}$ in the $x = 1$ case of Theorem 12
  instead of $\frac{1}{n}$, refuted at $n = 3, \lambda = 0$ ($\frac{17}{6} \ne \frac{17}{12}$,
  `degBell_stirlingSecond_one_erratum`) and repaired in
  `sum_stirlingSecond_smul_inv_eq_sum_degBellNumber` and
  `sum_stirlingSecond_div_eq_sum_degBellNumber`.
- **Minor typo**: `main.tex:486` (eq. (58)) writes $\beta_{p+1}(n+1-\lambda)$ omitting $,\lambda$.
-/

public section

namespace Papers.arxiv_2205_01928

open Finset Polynomial
open scoped Topology PowerSeries intervalIntegral

/-! ### Private algebraic and analytic helpers -/

section PrivateHelpers

private lemma sum_range_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range m, f (j + 1) = ∑ k ∈ Finset.Icc 1 m, f k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos m)]

private lemma sum_range_succ_eq_sum_Icc_one {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M)
    (hf0 : f 0 = 0) : ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc 1 n, f k := by
  rw [Finset.sum_range_succ', hf0, add_zero, sum_range_eq_sum_Icc_one]

private lemma inv_factorial_rat_smul_mul_factorial {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) : (n.factorial : ℚ)⁻¹ • ((n.factorial : R) * x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma factorial_mul_inv_factorial_rat_smul {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : R) : (n.factorial : R) * ((n.factorial : ℚ)⁻¹ • x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma degenerateDescFactorial_succ_shift {A : Type*} [CommRing A] (lam x : A) (p : ℕ) :
    degenerateDescFactorial lam x (p + 1) = x * degenerateDescFactorial lam (x - lam) p := by
  rw [degenerateDescFactorial_def, degenerateDescFactorial_def, Finset.prod_range_succ',
    Nat.cast_zero, zero_mul, sub_zero, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.cast_succ]; ring

private lemma descPochhammer_eval_natCast {A : Type*} [CommRing A] (j k : ℕ) :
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

private lemma descFactorial_mul_factorial (n k : ℕ) (hkn : k ≤ n) :
    n.descFactorial k * (n - k).factorial = n.factorial := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hkn; clear hkn
  rw [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, Nat.succ_descFactorial_succ, Nat.factorial_succ, mul_assoc, ih]

private lemma continuous_stirlingSecond (n k : ℕ) :
    Continuous (fun lam : ℝ ↦ stirlingSecond lam n k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [continuous_const]
  | succ n ih =>
    cases k with
    | zero => simp [continuous_const]
    | succ k =>
      simp only [stirlingSecond_succ_succ]
      exact (ih k).add ((continuous_const.sub (continuous_const.mul continuous_id)).mul (ih _))

private lemma hasSum_descPochhammer_mul_pow_div_factorial (x : ℝ) (j : ℕ) :
    HasSum (fun k : ℕ ↦ (descPochhammer ℝ j).eval (k : ℝ) * (x ^ k / (k.factorial : ℝ)))
      (Real.exp x * x ^ j) := by
  rw [← hasSum_nat_add_iff' j]
  have hzero : ∑ k ∈ Finset.range j,
      (descPochhammer ℝ j).eval (k : ℝ) * (x ^ k / (k.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [descPochhammer_eval_natCast,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk), Nat.cast_zero, zero_mul]
  rw [hzero, sub_zero]
  have hexp : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  refine (hexp.mul_right (x ^ j)).congr_fun fun m ↦ ?_
  have hfac : ((m + j).descFactorial j : ℝ) * (m.factorial : ℝ) = ((m + j).factorial : ℝ) := by
    exact_mod_cast (by simpa [Nat.add_sub_cancel_right] using
      descFactorial_mul_factorial (m + j) j (Nat.le_add_left j m))
  have hm0 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmj0 : ((m + j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + j))
  rw [descPochhammer_eval_natCast, pow_add, ← hfac]; field_simp [hm0, hmj0]

private lemma hasSum_sum_descPochhammer_mul_pow_div_factorial {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (idx : ι → ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦
        ∑ k ∈ s, c k * ((descPochhammer ℝ (idx k)).eval (n : ℝ) * (x ^ n / (n.factorial : ℝ))))
      (Real.exp x * ∑ k ∈ s, c k * x ^ idx k) := by
  have h : HasSum (fun n : ℕ ↦ ∑ k ∈ s, c k *
        ((descPochhammer ℝ (idx k)).eval (n : ℝ) * (x ^ n / (n.factorial : ℝ))))
      (∑ k ∈ s, c k * (Real.exp x * x ^ idx k)) :=
    hasSum_sum fun k _ ↦ (hasSum_descPochhammer_mul_pow_div_factorial x (idx k)).mul_left (c k)
  simpa only [Finset.mul_sum, mul_left_comm (Real.exp x)] using h

private lemma integral_eval_div_of_coeff_zero (P : ℝ[X]) (n : ℕ) (c : ℕ → ℝ)
    (hP : P = ∑ k ∈ Finset.range (n + 1), C (c k) * X ^ k) (hc0 : c 0 = 0) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, P.eval t / t) = ∑ k ∈ Finset.Icc 1 n, c k * (x ^ k / (k : ℝ)) := by
  set Q : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 n, c k * t ^ (k - 1)
  set G : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.Icc 1 n, c k * (t ^ k / (k : ℝ))
  have hne0 : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ≠ 0 := by rw [MeasureTheory.ae_iff]; simp
  have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) x → P.eval t / t = Q t := by
    filter_upwards [hne0] with t ht _
    rw [hP, Polynomial.eval_finsetSum]
    simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [sum_range_succ_eq_sum_Icc_one n _ (by simp [hc0]), Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ ht]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt G (Q t) t := fun t _ ↦
    HasDerivAt.fun_sum fun k hk ↦ by
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
      exact (((hasDerivAt_pow k t).div_const (k : ℝ)).const_mul (c k)).congr_deriv
        (by field_simp [hk0])
  have hint : IntervalIntegrable Q MeasureTheory.volume (0 : ℝ) x :=
    Continuous.intervalIntegrable (continuous_finsetSum _ fun k _ ↦
      continuous_const.mul (continuous_pow (k - 1))) 0 x
  have hG0 : G 0 = 0 := Finset.sum_eq_zero fun k hk ↦ by
    simp [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega : k ≠ 0)]
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hG0, sub_zero]

private lemma eval_map_C_X {B : Type*} [CommRing B] (p : B[X]) :
    (p.map (Polynomial.C (R := B))).eval (X : B[X]) = p := by
  rw [Polynomial.eval_map, Polynomial.eval₂_C_X]

private lemma coe_sum_poly {A ι : Type*} [CommRing A] (s : Finset ι) (f : ι → A[X]) :
    ((∑ i ∈ s, f i : A[X]) : A⟦X⟧) = ∑ i ∈ s, (f i : A⟦X⟧) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coe_zero]
  | insert _ _ h hi => simp [Finset.sum_insert h, Polynomial.coe_add, hi]

private lemma coe_X_pow_mul_exp {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) :
    ((X ^ k : R[X]) : R⟦X⟧) * PowerSeries.exp R =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (descPochhammer R k).eval (n : R) := by
  ext n
  rw [Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    descPochhammer_eval_natCast]
  split_ifs with hkn
  · rw [PowerSeries.coeff_exp, Algebra.smul_def, one_div,
      ← map_natCast (algebraMap ℚ R) (n.descFactorial k), ← map_mul]
    congr 1
    have hch : (n.descFactorial k : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
      exact_mod_cast descFactorial_mul_factorial n k hkn
    have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hnk0, hn0]; linarith
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hkn), Nat.cast_zero, smul_zero]

private lemma sum_range_choose_sub_self {A : Type*} [CommRing A] (m : ℕ) (f g : ℕ → A) :
    ∑ r ∈ Finset.range m, (m.choose r : A) * f r * g (m - r) =
      ∑ k ∈ Finset.Icc 1 m, (m.choose k : A) * f (m - k) * g k :=
  Finset.sum_bij (fun r _ ↦ m - r)
    (fun r hr ↦ by rw [Finset.mem_range] at hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun r₁ hr₁ r₂ hr₂ heq ↦ by rw [Finset.mem_range] at hr₁ hr₂; omega)
    (fun k hk ↦ by
      rw [Finset.mem_Icc] at hk
      exact ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun r hr ↦ by
      have hr_le : r ≤ m := le_of_lt (Finset.mem_range.mp hr)
      rw [Nat.sub_sub_self hr_le, Nat.choose_symm hr_le])

end PrivateHelpers

/-! ### Degenerate Bell polynomials and numbers (eq. (13)) -/

section DegBellPoly

variable {A : Type*} [CommRing A]

/-- Degenerate Bell polynomial $\phi_{n, \lambda}(X) = \sum_{k=0}^n S_{2, \lambda}(n, k) X^k
\in A[X]$ over a commutative ring $A$ (eq. (13)). -/
noncomputable def degBellPoly (lam : A) (n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C (stirlingSecond lam n k) * X ^ k

/-- Definitional unfolding of `degBellPoly`. -/
theorem degBellPoly_def (lam : A) (n : ℕ) :
    degBellPoly lam n = ∑ k ∈ Finset.range (n + 1), C (stirlingSecond lam n k) * X ^ k := by
  rfl

@[simp, grind =] theorem degBellPoly_zero (lam : A) : degBellPoly lam 0 = 1 := by
  simp [degBellPoly_def]

@[simp, grind =] theorem degBellPoly_one (lam : A) : degBellPoly lam 1 = X := by
  rw [degBellPoly_def, Finset.sum_range_succ, Finset.sum_range_one]; simp

@[simp, grind =] theorem coeff_degBellPoly (lam : A) (n k : ℕ) :
    (degBellPoly lam n).coeff k = stirlingSecond lam n k := by
  rw [degBellPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (stirlingSecond_eq_zero_of_lt lam (by omega)).symm

/-- Explicit Stirling evaluation $\phi_{n, \lambda}(x) = \sum_{k=0}^n S_{2, \lambda}(n, k) x^k$. -/
theorem eval_degBellPoly (lam x : A) (n : ℕ) :
    (degBellPoly lam n).eval x = ∑ k ∈ Finset.range (n + 1), stirlingSecond lam n k * x ^ k := by
  simp [degBellPoly_def, Polynomial.eval_finsetSum]

/-- Positive-index evaluation $\phi_{n, \lambda}(x) = \sum_{k=1}^n S_{2, \lambda}(n, k) x^k$ for
$n \ge 1$ (eq. (50)). -/
theorem eval_degBellPoly_of_pos (lam x : A) {n : ℕ} (hn : 1 ≤ n) :
    (degBellPoly lam n).eval x = ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * x ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [eval_degBellPoly]; exact sum_range_succ_eq_sum_Icc_one (m + 1) _ (by simp)

/-- Ring homomorphisms commute with `degBellPoly`. -/
@[simp] theorem map_degBellPoly {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (n : ℕ) :
    (degBellPoly lam n).map f = degBellPoly (f lam) n := by
  rw [degBellPoly_def, degBellPoly_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      map_stirlingSecond]

/-- Classical specialization at $\lambda = 0$ to the ordinary Bell polynomial. -/
theorem degBellPoly_zero_left (n : ℕ) :
    degBellPoly (0 : A) n =
      ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : A) * X ^ k := by
  simp [degBellPoly_def]

/-- Classical specialization of `eval_degBellPoly` at $\lambda = 0$. -/
theorem eval_degBellPoly_zero_left (x : A) (n : ℕ) :
    (degBellPoly (0 : A) n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : A) * x ^ k := by
  simp [eval_degBellPoly]

/-- Degenerate Bell number $\phi_{n, \lambda} = \phi_{n, \lambda}(1) \in A$ (eq. (13)). -/
noncomputable def degBellNumber (lam : A) (n : ℕ) : A := (degBellPoly lam n).eval 1

/-- Definitional unfolding of `degBellNumber`. -/
theorem degBellNumber_def (lam : A) (n : ℕ) :
    degBellNumber lam n = (degBellPoly lam n).eval 1 := by rfl

@[simp, grind =] theorem degBellNumber_zero (lam : A) : degBellNumber lam 0 = 1 := by
  simp [degBellNumber_def]

@[simp, grind =] theorem degBellNumber_one (lam : A) : degBellNumber lam 1 = 1 := by
  simp [degBellNumber_def]

/-- Row-sum formula $\phi_{n, \lambda} = \sum_{k=0}^n S_{2, \lambda}(n, k)$. -/
theorem degBellNumber_eq_sum (lam : A) (n : ℕ) :
    degBellNumber lam n = ∑ k ∈ Finset.range (n + 1), stirlingSecond lam n k := by
  simp [degBellNumber_def, eval_degBellPoly]

/-- Ring homomorphisms preserve degenerate Bell numbers. -/
@[simp] theorem map_degBellNumber {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (n : ℕ) :
    f (degBellNumber lam n) = degBellNumber (f lam) n := by
  simp [degBellNumber_eq_sum, map_sum, map_stirlingSecond]

/-- Classical specialization $\phi_{n, 0} = \sum_{k=0}^n S_2(n, k)$. -/
theorem degBellNumber_zero_left (n : ℕ) :
    degBellNumber (0 : A) n = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : A) := by
  simp [degBellNumber_eq_sum]

end DegBellPoly

/-- Classical limit $\lim_{\lambda \to 0} \phi_{n, \lambda}(x) = \sum_{k=0}^n S_2(n, k) x^k$ on
$\mathbb{R}$ (line 146). -/
theorem tendsto_eval_degBellPoly_zero (x : ℝ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degBellPoly lam n).eval x) (𝓝 0)
      (𝓝 (∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * x ^ k)) := by
  have hc : Continuous (fun lam : ℝ ↦ (degBellPoly lam n).eval x) := by
    simp_rw [eval_degBellPoly]
    exact continuous_finsetSum _ fun k _ ↦ (continuous_stirlingSecond n k).mul continuous_const
  simpa [eval_degBellPoly_zero_left] using hc.tendsto 0

/-- **Eq. (13)**: $e^{x (e_\lambda(X) - 1)} = \sum_{n=0}^\infty \phi_{n, \lambda}(x)
\frac{X^n}{n!}$ in $R\llbracket X \rrbracket$. -/
theorem degBellPoly_generating_function {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    (PowerSeries.rescale x (PowerSeries.exp R)).subst (PowerSeries.degExp lam 1 - 1) =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • (degBellPoly lam n).eval x := by
  ext n
  rw [PowerSeries.coeff_mk, ← inv_factorial_rat_smul_mul_factorial n (PowerSeries.coeff n _),
    factorial_mul_coeff_subst_degExp_sub_one, eval_degBellPoly]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, one_div, mul_comm (x ^ k),
    ← Algebra.smul_def, factorial_mul_inv_factorial_rat_smul, mul_comm]

/-! ### Theorem 11, Dobiński series (eq. (49)), Euler operator (eq. (50)), and eqs. (54)--(57) -/

section BellRecurrencesAndOperators

/-- **Theorem 11** (first identity, polynomial form, eq. (52)):
$\phi_{n+1, \lambda}(X) = X \phi_{n, \lambda}(X) + \bigl(X \phi'_{n, \lambda}(X) -
n\lambda \phi_{n, \lambda}(X)\bigr)$. -/
theorem degBellPoly_succ_eq_derivative {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degBellPoly lam (n + 1) =
      X * degBellPoly lam n +
        (X * Polynomial.derivative (degBellPoly lam n) -
          C ((n : A) * lam) * degBellPoly lam n) := by
  ext k; cases k with
  | zero =>
    simp only [coeff_degBellPoly, stirlingSecond_succ_zero, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul, zero_add,
      zero_sub]
    cases n <;> simp
  | succ k =>
    rw [coeff_degBellPoly, stirlingSecond_succ_succ, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      Polynomial.coeff_C_mul, coeff_degBellPoly, coeff_degBellPoly]
    ring

private lemma eval_degBellPoly_succ_eq_sum_ratAlg {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam x : R) (n : ℕ) :
    (degBellPoly lam (n + 1)).eval x =
      x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degenerateDescFactorial lam (1 - lam) (n - k) *
          (degBellPoly lam k).eval x := by
  set E : R⟦X⟧ := PowerSeries.degExp lam 1 - 1
  have hEs : PowerSeries.HasSubst E := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [E])
  have hF := degBellPoly_generating_function lam x
  have hd := congrArg (fun f : R⟦X⟧ ↦ (n.factorial : R) * PowerSeries.coeff n (d⁄dX f)) hF
  have hres : d⁄dX (PowerSeries.rescale x (PowerSeries.exp R)) =
      PowerSeries.C x * PowerSeries.rescale x (PowerSeries.exp R) := by
    rw [← PowerSeries.degExp_zero_left, derivative_degExp, sub_zero]
  have hdE : d⁄dX E = PowerSeries.degExp lam (1 - lam) := by
    dsimp only [E]; rw [map_sub, PowerSeries.derivative_one, sub_zero, derivative_degExp, map_one,
      one_mul]
  rw [PowerSeries.derivative_subst hEs, hres, PowerSeries.subst_mul hEs, PowerSeries.subst_C,
    show (MvPowerSeries.C x : R⟦X⟧) = PowerSeries.C x from rfl, hF, hdE] at hd
  have hLHS : (n.factorial : R) * PowerSeries.coeff n
        (d⁄dX (PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ • (degBellPoly lam m).eval x)) =
      (degBellPoly lam (n + 1)).eval x := by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    have h1 : ((n + 1).factorial : ℚ)⁻¹ • (degBellPoly lam (n + 1)).eval x * ((n : R) + 1) =
        (n.factorial : ℚ)⁻¹ • (degBellPoly lam (n + 1)).eval x := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_right_comm,
        show ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) by simp, ← map_mul, Nat.factorial_succ]
      congr 2; push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), (by positivity : (n : ℚ) + 1 ≠ 0)]
    rw [h1, factorial_mul_inv_factorial_rat_smul]
  rw [hLHS, mul_assoc (PowerSeries.C x), PowerSeries.coeff_C_mul, mul_left_comm (n.factorial : R),
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at hd
  rw [← hd]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def]
  have hchoose : (n.factorial : R) *
      (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - k).factorial : ℚ)⁻¹) =
        (n.choose k : R) := by
    rw [← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul, ← map_mul,
      ← map_natCast (algebraMap ℚ R) (n.choose k)]
    congr 1
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]; linarith
  linear_combination
    degenerateDescFactorial lam (1 - lam) (n - k) * (degBellPoly lam k).eval x * hchoose

/-- **Theorem 11** (second identity, polynomial form, eq. (53)):
$\phi_{n+1, \lambda}(X) = X \sum_{k=0}^n \binom{n}{k} (1 - \lambda)_{n - k, \lambda}
\phi_{k, \lambda}(X)$. -/
theorem degBellPoly_succ_eq_sum {A : Type*} [CommRing A] (lam : A) (n : ℕ) :
    degBellPoly lam (n + 1) =
      X * ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : A) * degenerateDescFactorial lam (1 - lam) (n - k)) *
          degBellPoly lam k := by
  have hQ : degBellPoly (X : ℚ[X]) (n + 1) = X * ∑ k ∈ Finset.range (n + 1),
      C ((n.choose k : ℚ[X]) *
          degenerateDescFactorial (X : ℚ[X]) (1 - (X : ℚ[X])) (n - k)) *
        degBellPoly (X : ℚ[X]) k := by
    have h := eval_degBellPoly_succ_eq_sum_ratAlg (R := (ℚ[X])[X]) (C (X : ℚ[X])) X n
    simp_rw [← map_degBellPoly (Polynomial.C (R := ℚ[X])), eval_map_C_X] at h
    rw [h]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [← map_one (Polynomial.C (R := ℚ[X])), ← map_sub,
      ← RingHom.map_degenerateDescFactorial (Polynomial.C (R := ℚ[X])),
      ← map_natCast (Polynomial.C (R := ℚ[X])) (n.choose k), ← map_mul]
  let iZQ : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hiZQ_X : iZQ (X : ℤ[X]) = (X : ℚ[X]) := by simp [iZQ]
  have hZ : degBellPoly (X : ℤ[X]) (n + 1) = X * ∑ k ∈ Finset.range (n + 1),
      C ((n.choose k : ℤ[X]) *
          degenerateDescFactorial (X : ℤ[X]) (1 - (X : ℤ[X])) (n - k)) *
        degBellPoly (X : ℤ[X]) k := by
    apply Polynomial.map_injective iZQ (Polynomial.map_injective _ Int.cast_injective)
    rw [map_degBellPoly, hiZQ_X, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sum, hQ]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, map_degBellPoly, hiZQ_X]; congr 1; congr 1
    rw [map_mul, map_natCast, RingHom.map_degenerateDescFactorial, map_sub, map_one, hiZQ_X]
  let evA : ℤ[X] →+* A := Polynomial.eval₂RingHom (Int.castRingHom A) lam
  have hevA_X : evA (X : ℤ[X]) = lam := by simp [evA]
  have hA := congrArg (Polynomial.map evA) hZ
  rw [map_degBellPoly, hevA_X, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_sum] at hA
  rw [hA]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, map_degBellPoly, hevA_X]; congr 1; congr 1
  rw [map_mul, map_natCast, RingHom.map_degenerateDescFactorial, map_sub, map_one, hevA_X]

/-- **Theorem 11** (second identity evaluated at $x \in A$). -/
theorem eval_degBellPoly_succ_eq_sum {A : Type*} [CommRing A] (lam x : A) (n : ℕ) :
    (degBellPoly lam (n + 1)).eval x =
      x * ∑ k ∈ Finset.range (n + 1),
        (n.choose k : A) * degenerateDescFactorial lam (1 - lam) (n - k) *
          (degBellPoly lam k).eval x := by
  simpa [Polynomial.eval_finsetSum, mul_assoc] using
    congrArg (Polynomial.eval x) (degBellPoly_succ_eq_sum lam n)

/-- **Theorem 11** (first identity on $\mathbb{R}$ with `deriv`, eq. (52)). -/
theorem eval_degBellPoly_succ_eq_deriv (lam x : ℝ) (n : ℕ) :
    (degBellPoly lam (n + 1)).eval x =
      x * (degBellPoly lam n).eval x +
        (x * deriv (fun y ↦ (degBellPoly lam n).eval y) x -
          (n : ℝ) * lam * (degBellPoly lam n).eval x) := by
  simpa [Polynomial.deriv] using
    congrArg (Polynomial.eval x) (degBellPoly_succ_eq_derivative lam n)

/-- **Eq. (49)** (Dobiński series on $\mathbb{R}$):
$\sum_{k=0}^\infty \frac{(k)_{n, \lambda}}{k!} x^k = e^x \phi_{n, \lambda}(x)$. -/
theorem hasSum_degBellPoly_dobinski (lam x : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ degenerateDescFactorial lam (k : ℝ) n * x ^ k / (k.factorial : ℝ))
      (Real.exp x * (degBellPoly lam n).eval x) := by
  have hsum := hasSum_sum_descPochhammer_mul_pow_div_factorial
    (Finset.range (n + 1)) (fun j ↦ stirlingSecond lam n j) (fun j ↦ j) x
  rw [← eval_degBellPoly] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← degenerateDescFactorial_eq_sum_stirlingSecond, mul_div_assoc]

/-- **Eq. (49)** (`tsum` form with $1 / e^x$). -/
theorem eval_degBellPoly_eq_inv_exp_mul_tsum (lam x : ℝ) (n : ℕ) :
    (degBellPoly lam n).eval x =
      1 / Real.exp x *
        ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n * x ^ k / (k.factorial : ℝ) := by
  rw [(hasSum_degBellPoly_dobinski lam x n).tsum_eq, one_div,
    inv_mul_cancel_left₀ (Real.exp_ne_zero x)]

/-- **Eq. (49)** (`tsum` form with $e^{-x}$). -/
theorem eval_degBellPoly_eq_exp_neg_mul_tsum (lam x : ℝ) (n : ℕ) :
    (degBellPoly lam n).eval x =
      Real.exp (-x) *
        ∑' k : ℕ, degenerateDescFactorial lam (k : ℝ) n * x ^ k / (k.factorial : ℝ) := by
  rw [Real.exp_neg, ← one_div, eval_degBellPoly_eq_inv_exp_mul_tsum]

/-- Iterated degenerate Euler differential operator $\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} =
\prod_{k=0}^{n-1} \bigl(x \frac{d}{dx} - k\lambda\bigr)$ (eqs. (49)--(50)). -/
noncomputable def degEulerDerivOp (lam : ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => fun x ↦
      x * deriv (degEulerDerivOp lam n f) x - (n : ℝ) * lam * degEulerDerivOp lam n f x

/-- Definitional unfolding of `degEulerDerivOp`. -/
theorem degEulerDerivOp_def (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) :
    degEulerDerivOp lam n f = match n with
      | 0 => f
      | m + 1 => fun x ↦
          x * deriv (degEulerDerivOp lam m f) x - (m : ℝ) * lam * degEulerDerivOp lam m f x := by
  cases n <;> rfl

@[simp, grind =] theorem degEulerDerivOp_zero (lam : ℝ) (f : ℝ → ℝ) :
    degEulerDerivOp lam 0 f = f := by rfl

/-- Successor recurrence for `degEulerDerivOp`. -/
theorem degEulerDerivOp_succ (lam : ℝ) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    degEulerDerivOp lam (n + 1) f x =
      x * deriv (degEulerDerivOp lam n f) x - (n : ℝ) * lam * degEulerDerivOp lam n f x := by rfl

/-- Eigenfunction action $\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} (x^k) = (k)_{n, \lambda} x^k$. -/
theorem degEulerDerivOp_pow (lam : ℝ) (n k : ℕ) :
    degEulerDerivOp lam n (fun y : ℝ ↦ y ^ k) =
      fun x : ℝ ↦ degenerateDescFactorial lam (k : ℝ) n * x ^ k := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    funext x; rw [degEulerDerivOp_succ, ih, degenerateDescFactorial_succ]
    cases k with
    | zero => simp only [Nat.cast_zero, pow_zero, mul_one, deriv_const]; ring
    | succ m =>
      have hd : HasDerivAt
          (fun y : ℝ ↦ degenerateDescFactorial lam ((m + 1 : ℕ) : ℝ) n * y ^ (m + 1))
          (degenerateDescFactorial lam ((m + 1 : ℕ) : ℝ) n * (((m + 1 : ℕ) : ℝ) * x ^ m)) x := by
        simpa using (hasDerivAt_pow (m + 1) x).const_mul
          (degenerateDescFactorial lam ((m + 1 : ℕ) : ℝ) n)
      rw [hd.deriv, pow_succ x m]; ring

/-- Exponential action $\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} e^x = e^x \phi_{n, \lambda}(x)$. -/
theorem degEulerDerivOp_exp (lam : ℝ) (n : ℕ) :
    degEulerDerivOp lam n Real.exp = fun x : ℝ ↦ Real.exp x * (degBellPoly lam n).eval x := by
  induction n with
  | zero => funext x; simp
  | succ n ih =>
    funext x; rw [degEulerDerivOp_succ, ih, eval_degBellPoly_succ_eq_deriv]
    have hd : HasDerivAt (fun y : ℝ ↦ Real.exp y * (degBellPoly lam n).eval y)
        (Real.exp x * (degBellPoly lam n).eval x +
          Real.exp x * (Polynomial.derivative (degBellPoly lam n)).eval x) x :=
      (Real.hasDerivAt_exp x).mul ((degBellPoly lam n).hasDerivAt x)
    rw [hd.deriv, Polynomial.deriv]; ring

/-- **Eq. (49)** (differential operator form): $\phi_{n, \lambda}(x) = \frac{1}{e^x}
\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} e^x$. -/
theorem eval_degBellPoly_eq_inv_exp_mul_degEulerDerivOp (lam x : ℝ) (n : ℕ) :
    (degBellPoly lam n).eval x = 1 / Real.exp x * degEulerDerivOp lam n Real.exp x := by
  rw [degEulerDerivOp_exp, one_div, inv_mul_cancel_left₀ (Real.exp_ne_zero x)]

/-- **Eq. (50)** (differential operator form): $\phi_{n, \lambda}(x) = e^{-x}
\bigl(x \frac{d}{dx}\bigr)_{n, \lambda} e^x$. -/
theorem eval_degBellPoly_eq_exp_neg_mul_degEulerDerivOp (lam x : ℝ) (n : ℕ) :
    (degBellPoly lam n).eval x = Real.exp (-x) * degEulerDerivOp lam n Real.exp x := by
  rw [Real.exp_neg, ← one_div, eval_degBellPoly_eq_inv_exp_mul_degEulerDerivOp]

private lemma degenerateDescFactorial_add_one_sub_lam_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (p n : ℕ) :
    degenerateDescFactorial lam ((n : R) + 1 - lam) p =
      ∑ k ∈ Finset.Icc 1 (p + 1),
        stirlingSecond lam (p + 1) k * (descPochhammer R (k - 1)).eval (n : R) := by
  have hmul :
      ((n : R) + 1) * degenerateDescFactorial lam ((n : R) + 1 - lam) p =
        ((n : R) + 1) * ∑ k ∈ Finset.Icc 1 (p + 1),
          stirlingSecond lam (p + 1) k * (descPochhammer R (k - 1)).eval (n : R) := by
    rw [← degenerateDescFactorial_succ_shift, degenerateDescFactorial_eq_sum_stirlingSecond,
      sum_range_succ_eq_sum_Icc_one (p + 1) _ (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [Nat.add_sub_cancel, mul_left_comm ((n : R) + 1), ← degenerateDescFactorial_one_left,
      ← degenerateDescFactorial_one_left, degenerateDescFactorial_succ_shift, add_sub_cancel_right]
  have hinv : algebraMap ℚ R (((n : ℚ) + 1)⁻¹) * ((n : R) + 1) = 1 := by
    rw [show ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) by simp, ← map_mul,
      inv_mul_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0), map_one]
  calc degenerateDescFactorial lam ((n : R) + 1 - lam) p
      = algebraMap ℚ R (((n : ℚ) + 1)⁻¹) * (((n : R) + 1) *
          degenerateDescFactorial lam ((n : R) + 1 - lam) p) := by rw [← mul_assoc, hinv, one_mul]
    _ = _ := by rw [hmul, ← mul_assoc, hinv, one_mul]

/-- **Eq. (55)** (`HasSum` form): $\sum_{n=0}^\infty (n + 1 - \lambda)_{p, \lambda}
\frac{x^n}{n!} = e^x \sum_{k=1}^{p+1} S_{2, \lambda}(p + 1, k) x^{k - 1}$. -/
theorem hasSum_degenerateDescFactorial_add_one_sub_lam (lam x : ℝ) (p : ℕ) :
    HasSum (fun n : ℕ ↦
        degenerateDescFactorial lam ((n : ℝ) + 1 - lam) p * (x ^ n / (n.factorial : ℝ)))
      (Real.exp x * ∑ k ∈ Finset.Icc 1 (p + 1), stirlingSecond lam (p + 1) k * x ^ (k - 1)) := by
  have hsum := hasSum_sum_descPochhammer_mul_pow_div_factorial
    (Finset.Icc 1 (p + 1)) (fun k ↦ stirlingSecond lam (p + 1) k) (fun k ↦ k - 1) x
  refine hsum.congr_fun fun n ↦ ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul, ← degenerateDescFactorial_add_one_sub_lam_eq]

/-- **Eq. (55)** (`tsum` form): $\sum_{k=1}^{p+1} S_{2, \lambda}(p + 1, k) x^{k - 1} =
e^{-x} \sum_{n=0}^\infty (n + 1 - \lambda)_{p, \lambda} \frac{x^n}{n!}$. -/
theorem sum_stirlingSecond_mul_pow_pred_eq_exp_neg_mul_tsum (lam x : ℝ) (p : ℕ) :
    ∑ k ∈ Finset.Icc 1 (p + 1), stirlingSecond lam (p + 1) k * x ^ (k - 1) =
      Real.exp (-x) *
        ∑' n : ℕ,
          degenerateDescFactorial lam ((n : ℝ) + 1 - lam) p * (x ^ n / (n.factorial : ℝ)) := by
  rw [(hasSum_degenerateDescFactorial_add_one_sub_lam lam x p).tsum_eq, Real.exp_neg,
    inv_mul_cancel_left₀ (Real.exp_ne_zero x)]

/-- **Eq. (54)** (shifted `tsum` form): $\phi_{p + 1, \lambda}(x) =
e^{-x} \sum_{n=0}^\infty (n + 1 - \lambda)_{p, \lambda} \frac{x^{n + 1}}{n!}$. -/
theorem eval_degBellPoly_succ_eq_exp_neg_mul_tsum_shift (lam x : ℝ) (p : ℕ) :
    (degBellPoly lam (p + 1)).eval x =
      Real.exp (-x) *
        ∑' n : ℕ,
          degenerateDescFactorial lam ((n : ℝ) + 1 - lam) p *
            (x ^ (n + 1) / (n.factorial : ℝ)) := by
  have hs := (hasSum_degenerateDescFactorial_add_one_sub_lam lam x p).summable
  have hmul :
      (∑ k ∈ Finset.Icc 1 (p + 1), stirlingSecond lam (p + 1) k * x ^ (k - 1)) * x =
        ∑ k ∈ Finset.Icc 1 (p + 1), stirlingSecond lam (p + 1) k * x ^ k := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
  rw [eval_degBellPoly_of_pos lam x (Nat.succ_pos p), ← hmul,
    sum_stirlingSecond_mul_pow_pred_eq_exp_neg_mul_tsum, mul_assoc, ← hs.tsum_mul_right]
  congr 1; exact tsum_congr fun n ↦ by rw [pow_succ]; ring

/-- Algebraic falling-Pochhammer expansion of $\sum_{j=1}^n (j - \lambda)_{p, \lambda}$. -/
theorem sum_degenerateDescFactorial_sub_lam_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (p n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, degenerateDescFactorial lam ((j : R) - lam) p =
      ∑ k ∈ Finset.Icc 1 (p + 1),
        (k : ℚ)⁻¹ • (stirlingSecond lam (p + 1) k * (descPochhammer R k).eval (n : R)) := by
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (Nat.zero_lt_one), Finset.sum_empty, Nat.cast_zero]
    symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    rw [← degenerateDescFactorial_one_left, degenerateDescFactorial_zero_arg_succ, mul_zero,
      smul_zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.cast_succ,
      degenerateDescFactorial_add_one_sub_lam_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
    have hdiff :
        (descPochhammer R (m + 1)).eval ((n : R) + 1) - (descPochhammer R (m + 1)).eval (n : R) =
          ((m + 1 : ℕ) : R) * (descPochhammer R m).eval (n : R) := by
      have h1 : (descPochhammer R (m + 1)).eval ((n : R) + 1) =
          ((n : R) + 1) * (descPochhammer R m).eval (n : R) := by
        rw [← degenerateDescFactorial_one_left, ← degenerateDescFactorial_one_left,
          degenerateDescFactorial_succ_shift, add_sub_cancel_right]
      have h2 : (descPochhammer R (m + 1)).eval (n : R) =
          (descPochhammer R m).eval (n : R) * ((n : R) - (m : R)) := by
        rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_natCast]
      rw [h1, h2, Nat.cast_succ]; ring
    have hinv : ((m + 1 : ℕ) : ℚ)⁻¹ • (((m + 1 : ℕ) : R) *
        (stirlingSecond lam (p + 1) (m + 1) * (descPochhammer R m).eval (n : R))) =
        stirlingSecond lam (p + 1) (m + 1) * (descPochhammer R m).eval (n : R) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) (m + 1), ← map_mul,
        inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0), map_one, one_mul]
    rw [Nat.add_sub_cancel, ← hinv, ← smul_add]
    congr 1; linear_combination stirlingSecond lam (p + 1) (m + 1) * hdiff.symm

/-- **Eq. (57)** (`HasSum` form):
$\sum_{n=0}^\infty \bigl(\sum_{j=1}^n (j - \lambda)_{p, \lambda}\bigr) \frac{x^n}{n!} =
e^x \sum_{k=1}^{p+1} S_{2, \lambda}(p + 1, k) \frac{x^k}{k}$. -/
theorem hasSum_sum_degenerateDescFactorial_sub_lam (lam x : ℝ) (p : ℕ) :
    HasSum (fun n : ℕ ↦
        (∑ j ∈ Finset.Icc 1 n, degenerateDescFactorial lam ((j : ℝ) - lam) p) *
          (x ^ n / (n.factorial : ℝ)))
      (Real.exp x *
        ∑ k ∈ Finset.Icc 1 (p + 1), stirlingSecond lam (p + 1) k * (x ^ k / (k : ℝ))) := by
  have hsum := hasSum_sum_descPochhammer_mul_pow_div_factorial
    (Finset.Icc 1 (p + 1)) (fun k ↦ stirlingSecond lam (p + 1) k / (k : ℝ)) (fun k ↦ k) x
  have hlim : Real.exp x * ∑ k ∈ Finset.Icc 1 (p + 1),
        (stirlingSecond lam (p + 1) k / (k : ℝ)) * x ^ k =
      Real.exp x * ∑ k ∈ Finset.Icc 1 (p + 1), stirlingSecond lam (p + 1) k * (x ^ k / (k : ℝ)) :=
    congrArg _ (Finset.sum_congr rfl fun k _ ↦ by ring)
  rw [hlim] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [sum_degenerateDescFactorial_sub_lam_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Algebra.smul_def, eq_ratCast]; push_cast; ring

/-- **Eq. (57)**: $\sum_{k=1}^{p+1} S_{2, \lambda}(p + 1, k) \frac{x^k}{k} =
e^{-x} \sum_{n=0}^\infty \bigl(\sum_{j=1}^n (j - \lambda)_{p, \lambda}\bigr) \frac{x^n}{n!}$. -/
theorem sum_stirlingSecond_mul_pow_div_eq_exp_neg_mul_tsum (lam x : ℝ) (p : ℕ) :
    ∑ k ∈ Finset.Icc 1 (p + 1), stirlingSecond lam (p + 1) k * (x ^ k / (k : ℝ)) =
      Real.exp (-x) *
        ∑' n : ℕ,
          (∑ j ∈ Finset.Icc 1 n, degenerateDescFactorial lam ((j : ℝ) - lam) p) *
            (x ^ n / (n.factorial : ℝ)) := by
  rw [(hasSum_sum_degenerateDescFactorial_sub_lam lam x p).tsum_eq, Real.exp_neg,
    inv_mul_cancel_left₀ (Real.exp_ne_zero x)]

/-- **Eq. (56)**: derivative form of eq. (57) on $\mathbb{R}$. -/
theorem deriv_sum_stirlingSecond_mul_pow_div (lam x : ℝ) (p : ℕ) :
    deriv (fun y : ℝ ↦
        ∑ k ∈ Finset.Icc 1 (p + 1), stirlingSecond lam (p + 1) k * (y ^ k / (k : ℝ))) x =
      deriv (fun y : ℝ ↦ Real.exp (-y) *
        ∑' n : ℕ,
          (∑ j ∈ Finset.Icc 1 n, degenerateDescFactorial lam ((j : ℝ) - lam) p) *
            (y ^ n / (n.factorial : ℝ))) x := by
  simp_rw [sum_stirlingSecond_mul_pow_div_eq_exp_neg_mul_tsum]

/-- Integral formula $\int_0^x \frac{\phi_{n, \lambda}(t)}{t}\, dt =
\sum_{k=1}^n S_{2, \lambda}(n, k) \frac{x^k}{k}$ for $n \ge 1$ on $\mathbb{R}$ (eqs. (56), (61)). -/
theorem integral_eval_degBellPoly_div (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..x, (degBellPoly lam n).eval t / t) =
      ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (x ^ k / (k : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact integral_eval_div_of_coeff_zero (degBellPoly lam (m + 1)) (m + 1)
    (stirlingSecond lam (m + 1)) (degBellPoly_def lam (m + 1)) (stirlingSecond_succ_zero lam m) x

end BellRecurrencesAndOperators

/-! ### Equations (58)--(60), Theorem 12, and Case-1 Erratum (`main.tex` lines 483--511) -/

section Theorem12AndSums

private lemma coe_degBellPoly_mul_exp {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (m : ℕ) :
    ((degBellPoly lam m : R[X]) : R⟦X⟧) * PowerSeries.exp R =
      PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • degenerateDescFactorial lam (n : R) m := by
  rw [degBellPoly_def, coe_sum_poly, Finset.sum_mul]
  simp_rw [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, coe_X_pow_mul_exp,
    ← PowerSeries.smul_eq_C_mul]
  ext n
  rw [map_sum, PowerSeries.coeff_mk, degenerateDescFactorial_eq_sum_stirlingSecond, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_comm, smul_eq_mul]

/-- **Eq. (58)** (geometric telescoping): $(e_\lambda(X) - 1) \sum_{k=0}^{n-1}
e_\lambda^{k + 1 - \lambda}(X) = e_\lambda^{1 - \lambda}(X) (e_\lambda^n(X) - 1)$. -/
theorem degExp_sub_one_mul_sum_degExp {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    (PowerSeries.degExp lam 1 - 1) *
        ∑ k ∈ Finset.range n, PowerSeries.degExp lam ((k : R) + 1 - lam) =
      PowerSeries.degExp lam (1 - lam) * (PowerSeries.degExp lam (n : R) - 1) := by
  have hfac : ∀ k : ℕ, PowerSeries.degExp lam ((k : R) + 1 - lam) =
      PowerSeries.degExp lam (1 - lam) * PowerSeries.degExp lam (k : R) := fun k ↦ by
    rw [← PowerSeries.degExp_add, show (1 - lam) + (k : R) = (k : R) + 1 - lam by ring]
  simp_rw [hfac, ← Finset.mul_sum]; rw [mul_left_comm, Finset.mul_sum]; congr 1
  have hstep : ∀ k : ℕ, (PowerSeries.degExp lam 1 - 1) * PowerSeries.degExp lam (k : R) =
      PowerSeries.degExp lam ((k + 1 : ℕ) : R) - PowerSeries.degExp lam (k : R) := fun k ↦ by
    rw [sub_mul, one_mul, ← PowerSeries.degExp_add, add_comm (1 : R) (k : R), Nat.cast_succ]
  simp_rw [hstep, Finset.sum_range_sub (fun k ↦ PowerSeries.degExp lam (k : R)) n, Nat.cast_zero,
    PowerSeries.degExp_zero_right]

/-- **Eq. (58)** (Bernoulli EGF difference form). -/
theorem X_mul_sum_degExp_eq_sub_egf_degBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    PowerSeries.X * ∑ k ∈ Finset.range n, PowerSeries.degExp lam ((k : R) + 1 - lam) =
      (PowerSeries.mk fun p ↦
          (p.factorial : ℚ)⁻¹ • (degBernoulliPoly lam p).eval ((n : R) + 1 - lam)) -
        (PowerSeries.mk fun p ↦
          (p.factorial : ℚ)⁻¹ • (degBernoulliPoly lam p).eval (1 - lam)) := by
  have hmul := congrArg (invDegExpDivX lam * ·) (degExp_sub_one_mul_sum_degExp lam n)
  rw [← mul_assoc, invDegExpDivX_mul_degExp_sub_one, mul_sub, mul_one, ← PowerSeries.degExp_add,
    show (1 - lam) + (n : R) = (n : R) + 1 - lam by ring, mul_sub,
    ← egf_eval_degBernoulliPoly, ← egf_eval_degBernoulliPoly] at hmul
  exact hmul

/-- **Eq. (58)** (coefficient-shifted EGF identity). -/
theorem sum_degExp_eq_egf_degBernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    ∑ k ∈ Finset.range n, PowerSeries.degExp lam ((k : R) + 1 - lam) =
      PowerSeries.mk fun p ↦ (p.factorial : ℚ)⁻¹ •
        ((p + 1 : ℚ)⁻¹ •
          ((degBernoulliPoly lam (p + 1)).eval ((n : R) + 1 - lam) -
            (degBernoulliPoly lam (p + 1)).eval (1 - lam))) := by
  ext p
  rw [← PowerSeries.coeff_succ_X_mul, X_mul_sum_degExp_eq_sub_egf_degBernoulliPoly, map_sub,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← smul_sub,
    Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm _ (p.factorial : ℚ)⁻¹, smul_smul,
    Nat.cast_add, Nat.cast_one]

/-- **Eq. (59)** (first identity): $\sum_{k=1}^n (k - \lambda)_{p, \lambda} =
\frac{1}{p + 1}\bigl(\beta_{p + 1, \lambda}(n + 1 - \lambda) -
\beta_{p + 1, \lambda}(1 - \lambda)\bigr)$. -/
theorem sum_Icc_degenerateDescFactorial_sub_lam_eq_sub {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (p n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, degenerateDescFactorial lam ((k : R) - lam) p =
      (p + 1 : ℚ)⁻¹ •
        ((degBernoulliPoly lam (p + 1)).eval ((n : R) + 1 - lam) -
          (degBernoulliPoly lam (p + 1)).eval (1 - lam)) := by
  have hc := congrArg (fun f : R⟦X⟧ ↦ (p.factorial : R) * PowerSeries.coeff p f)
    (sum_degExp_eq_egf_degBernoulliPoly lam n)
  rw [map_sum, Finset.mul_sum, PowerSeries.coeff_mk, factorial_mul_inv_factorial_rat_smul] at hc
  simp_rw [PowerSeries.coeff_degExp, factorial_mul_inv_factorial_rat_smul] at hc
  rw [← sum_range_eq_sum_Icc_one]; simpa [Nat.cast_succ, add_sub_right_comm] using hc

/-- **Eq. (59)** (second identity): $\sum_{k=1}^n (k - \lambda)_{p, \lambda} =
\frac{1}{p + 1} \sum_{j=0}^p \binom{p + 1}{j} \beta_{j, \lambda}(1 - \lambda)
(n)_{p + 1 - j, \lambda}$. -/
theorem sum_Icc_degenerateDescFactorial_sub_lam {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (p n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, degenerateDescFactorial lam ((k : R) - lam) p =
      (p + 1 : ℚ)⁻¹ • ∑ j ∈ Finset.range (p + 1),
        ((p + 1).choose j : R) * (degBernoulliPoly lam j).eval (1 - lam) *
          degenerateDescFactorial lam (n : R) (p + 1 - j) := by
  rw [sum_Icc_degenerateDescFactorial_sub_lam_eq_sub,
    show (n : R) + 1 - lam = (1 - lam) + (n : R) by ring,
    eval_degBernoulliPoly_add, Finset.sum_range_succ, Nat.sub_self, Nat.choose_self,
    Nat.cast_one, one_mul, degenerateDescFactorial_zero, mul_one, add_sub_cancel_right]

/-- **Eq. (59)** (first identity over a characteristic-zero field $K$). -/
theorem sum_Icc_degenerateDescFactorial_sub_lam_eq_sub_div {K : Type*} [Field K] [CharZero K]
    (lam : K) (p n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, degenerateDescFactorial lam ((k : K) - lam) p =
      (1 / ((p : K) + 1)) *
        ((degBernoulliPoly lam (p + 1)).eval ((n : K) + 1 - lam) -
          (degBernoulliPoly lam (p + 1)).eval (1 - lam)) := by
  rw [sum_Icc_degenerateDescFactorial_sub_lam_eq_sub, Algebra.smul_def, eq_ratCast]; push_cast; ring

/-- **Eq. (59)** (second identity over a characteristic-zero field $K$). -/
theorem sum_Icc_degenerateDescFactorial_sub_lam_div {K : Type*} [Field K] [CharZero K]
    (lam : K) (p n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, degenerateDescFactorial lam ((k : K) - lam) p =
      (1 / ((p : K) + 1)) * ∑ j ∈ Finset.range (p + 1),
        ((p + 1).choose j : K) * (degBernoulliPoly lam j).eval (1 - lam) *
          degenerateDescFactorial lam (n : K) (p + 1 - j) := by
  rw [sum_Icc_degenerateDescFactorial_sub_lam, Algebra.smul_def, eq_ratCast]; push_cast; ring

/-- **Eq. (60)** (`tsum` intermediate form on $\mathbb{R}$). -/
theorem sum_stirlingSecond_mul_pow_div_eq_exp_neg_mul_tsum_degBernoulli (lam x : ℝ) (p : ℕ) :
    ∑ k ∈ Finset.Icc 1 (p + 1), stirlingSecond lam (p + 1) k * (x ^ k / (k : ℝ)) =
      Real.exp (-x) * ∑' n : ℕ,
        ((1 / ((p : ℝ) + 1)) * ∑ j ∈ Finset.range (p + 1),
          ((p + 1).choose j : ℝ) * (degBernoulliPoly lam j).eval (1 - lam) *
            degenerateDescFactorial lam (n : ℝ) (p + 1 - j)) *
          (x ^ n / (n.factorial : ℝ)) := by
  rw [sum_stirlingSecond_mul_pow_div_eq_exp_neg_mul_tsum]
  congr 1; exact tsum_congr fun n ↦ by rw [sum_Icc_degenerateDescFactorial_sub_lam_div]

/-- **Theorem 12** (polynomial form in $R[X]$, eq. (60) and line 505): for $n \ge 1$,
$\sum_{k=1}^n S_{2, \lambda}(n, k) \frac{X^k}{k} =
\frac{1}{n} \sum_{j=0}^{n-1} \binom{n}{j} \beta_{j, \lambda}(1 - \lambda)
\phi_{n - j, \lambda}(X)$. -/
theorem sum_C_stirlingSecond_mul_X_pow_eq_sum_degBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, C (stirlingSecond lam n k * ((k : ℚ)⁻¹ • (1 : R))) * X ^ k =
      (n : ℚ)⁻¹ • ∑ j ∈ Finset.range n,
        C ((n.choose j : R) * (degBernoulliPoly lam j).eval (1 - lam)) *
          degBellPoly lam (n - j) := by
  cases n with
  | zero => omega
  | succ p =>
    have hL :
        ((∑ k ∈ Finset.Icc 1 (p + 1),
            C (stirlingSecond lam (p + 1) k * ((k : ℚ)⁻¹ • (1 : R))) * X ^ k : R[X]) :
          R⟦X⟧) * PowerSeries.exp R =
        PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ •
          ∑ j ∈ Finset.Icc 1 m, degenerateDescFactorial lam ((j : R) - lam) p := by
      rw [coe_sum_poly, Finset.sum_mul]
      simp_rw [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, coe_X_pow_mul_exp,
        ← PowerSeries.smul_eq_C_mul]
      ext m
      rw [map_sum, PowerSeries.coeff_mk, sum_degenerateDescFactorial_sub_lam_eq, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul, Algebra.smul_def,
        Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
    have hR :
        ((((p + 1 : ℕ) : ℚ)⁻¹ • ∑ j ∈ Finset.range (p + 1),
            C (((p + 1).choose j : R) * (degBernoulliPoly lam j).eval (1 - lam)) *
              degBellPoly lam (p + 1 - j) : R[X]) : R⟦X⟧) * PowerSeries.exp R =
        PowerSeries.mk fun m ↦ (m.factorial : ℚ)⁻¹ •
          ∑ j ∈ Finset.Icc 1 m, degenerateDescFactorial lam ((j : R) - lam) p := by
      set a : R := algebraMap ℚ R ((p + 1 : ℚ)⁻¹)
      have hsmul : ∀ f : R[X], (((p + 1 : ℕ) : ℚ)⁻¹ • f : R[X]) = a • f := fun f ↦ by
        rw [← IsScalarTower.algebraMap_smul R (((p + 1 : ℕ) : ℚ)⁻¹) f, Nat.cast_succ]
      rw [hsmul, Polynomial.coe_smul, smul_mul_assoc, coe_sum_poly, Finset.sum_mul]
      simp_rw [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc, coe_degBellPoly_mul_exp,
        ← PowerSeries.smul_eq_C_mul]
      ext m
      rw [PowerSeries.coeff_smul, map_sum, PowerSeries.coeff_mk,
        sum_Icc_degenerateDescFactorial_sub_lam, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
        mul_left_comm]
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PowerSeries.coeff_smul, PowerSeries.coeff_mk, smul_eq_mul, Algebra.smul_def]; ring
    have hu : IsUnit (PowerSeries.exp R) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr
        (by rw [PowerSeries.constantCoeff_exp]; exact isUnit_one)
    exact Polynomial.coe_inj.mp (hu.mul_right_cancel (hL.trans hR.symm))

/-- **Theorem 12** (evaluated form over $R$, line 505). -/
theorem sum_stirlingSecond_mul_pow_smul_inv_eq_sum_degBellPoly {R : Type*} [CommRing R]
    [Algebra ℚ R] (lam x : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * ((k : ℚ)⁻¹ • x ^ k) =
      (n : ℚ)⁻¹ • ∑ j ∈ Finset.range n,
        (n.choose j : R) * (degBernoulliPoly lam j).eval (1 - lam) *
          (degBellPoly lam (n - j)).eval x := by
  have h := congrArg (Polynomial.eval x) (sum_C_stirlingSecond_mul_X_pow_eq_sum_degBellPoly lam hn)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, Algebra.smul_def]; ring

/-- **Theorem 12** (field form over a characteristic-zero field $K$, line 505). -/
theorem sum_stirlingSecond_mul_pow_div_eq_sum_degBellPoly {K : Type*} [Field K] [CharZero K]
    (lam x : K) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (x ^ k / (k : K)) =
      (1 / (n : K)) * ∑ j ∈ Finset.range n,
        (n.choose j : K) * (degBernoulliPoly lam j).eval (1 - lam) *
          (degBellPoly lam (n - j)).eval x := by
  have h := sum_stirlingSecond_mul_pow_smul_inv_eq_sum_degBellPoly lam x hn
  rw [Algebra.smul_def, eq_ratCast] at h; simp_rw [Algebra.smul_def, eq_ratCast] at h
  push_cast at h; simpa only [div_eq_mul_inv, mul_comm (x ^ _), one_mul] using h

/-- **Theorem 12** (sharp repaired $x = 1$ specialization over $R$, correcting $1/n!$ in
`main.tex:509` to $1/n$). -/
theorem sum_stirlingSecond_smul_inv_eq_sum_degBellNumber {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * ((k : ℚ)⁻¹ • (1 : R)) =
      (n : ℚ)⁻¹ • ∑ j ∈ Finset.range n,
        (n.choose j : R) * (degBernoulliPoly lam j).eval (1 - lam) *
          degBellNumber lam (n - j) := by
  simpa [degBellNumber_def] using
    sum_stirlingSecond_mul_pow_smul_inv_eq_sum_degBellPoly lam (1 : R) hn

/-- **Theorem 12** (sharp repaired $x = 1$ specialization over $K$, correcting $1/n!$ in
`main.tex:509` to $1/n$). -/
theorem sum_stirlingSecond_div_eq_sum_degBellNumber {K : Type*} [Field K] [CharZero K]
    (lam : K) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k / (k : K) =
      (1 / (n : K)) * ∑ j ∈ Finset.range n,
        (n.choose j : K) * (degBernoulliPoly lam j).eval (1 - lam) *
          degBellNumber lam (n - j) := by
  have h := sum_stirlingSecond_mul_pow_div_eq_sum_degBellPoly lam (1 : K) hn
  simpa only [one_pow, one_div, div_eq_mul_inv, one_mul, degBellNumber_def] using h

/-- **Case-1 Erratum (`main.tex:509`)**: literal refutation of the stated $x = 1$ specialization
with prefactor $\frac{1}{n!}$ in Theorem 12 (`n = 3, lam = 0` yields $\frac{17}{6} \ne
\frac{17}{12}$). -/
theorem degBell_stirlingSecond_one_erratum :
    ∃ (n : ℕ) (lam : ℚ), 1 ≤ n ∧
      ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k / (k : ℚ) ≠
        ((n.factorial : ℚ)⁻¹) *
          ∑ j ∈ Finset.range n,
            (n.choose j : ℚ) * (degBernoulliPoly lam j).eval (1 - lam) *
              degBellNumber lam (n - j) := by
  refine ⟨3, 0, by omega, ?_⟩
  have hrep := sum_stirlingSecond_div_eq_sum_degBellNumber (0 : ℚ) (n := 3) (by omega)
  have hlhs : ∑ k ∈ Finset.Icc 1 3, stirlingSecond (0 : ℚ) 3 k / (k : ℚ) = 17 / 6 := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [stirlingSecond_zero_left, Nat.stirlingSecond]; norm_num
  have hsum :
      ∑ j ∈ Finset.range 3,
        ((3 : ℕ).choose j : ℚ) * (degBernoulliPoly (0 : ℚ) j).eval (1 - 0) *
          degBellNumber (0 : ℚ) (3 - j) = 17 / 2 := by
    rw [hlhs] at hrep; norm_num at hrep; linarith
  rw [hlhs, hsum]; norm_num [Nat.factorial]

end Theorem12AndSums

/-! ### Equation (61) (`main.tex` lines 512--522) -/

section Eq61

/-- **Eq. (61)** (commutative $\mathbb{Q}$-algebra form): for $n \ge 1$ and $\lambda, x \in R$,
$\sum_{k=1}^n S_{2, \lambda}(n, k) \frac{x^k}{k^2} =
\frac{1}{n} \sum_{j=0}^{n-1} \binom{n}{j} \beta_{j, \lambda}(1 - \lambda)
\frac{1}{n - j} \sum_{m=1}^{n-j} \binom{n - j}{m} \beta_{n - j - m, \lambda}(1 - \lambda)
\phi_{m, \lambda}(x)$. -/
theorem sum_stirlingSecond_mul_pow_smul_inv_sq_eq_sum_degBellPoly {R : Type*} [CommRing R]
    [Algebra ℚ R] (lam x : R) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (((k ^ 2 : ℕ) : ℚ)⁻¹ • x ^ k) =
      (n : ℚ)⁻¹ • ∑ j ∈ Finset.range n,
        (n.choose j : R) * (degBernoulliPoly lam j).eval (1 - lam) *
          ((n - j : ℚ)⁻¹ • ∑ m ∈ Finset.Icc 1 (n - j),
            ((n - j).choose m : R) * (degBernoulliPoly lam (n - j - m)).eval (1 - lam) *
              (degBellPoly lam m).eval x) := by
  have hcoeff : ∀ k ∈ Finset.Icc 1 n,
      stirlingSecond lam n k * ((k : ℚ)⁻¹ • (1 : R)) =
        (n : ℚ)⁻¹ • ∑ j ∈ Finset.range n,
          (n.choose j : R) * (degBernoulliPoly lam j).eval (1 - lam) *
            stirlingSecond lam (n - j) k := fun k hk ↦ by
    simpa only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk, ↓reduceIte,
      AddMonoidAlgebra.coeff_smul_apply, coeff_degBellPoly] using
        congrArg (fun p : R[X] ↦ p.coeff k)
          (sum_C_stirlingSecond_mul_X_pow_eq_sum_degBellPoly lam hn)
  have hLHS :
      ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (((k ^ 2 : ℕ) : ℚ)⁻¹ • x ^ k) =
        (n : ℚ)⁻¹ • ∑ j ∈ Finset.range n, ∑ k ∈ Finset.Icc 1 n,
          (n.choose j : R) * (degBernoulliPoly lam j).eval (1 - lam) *
            stirlingSecond lam (n - j) k * ((k : ℚ)⁻¹ • x ^ k) := by
    calc ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (((k ^ 2 : ℕ) : ℚ)⁻¹ • x ^ k)
        = ∑ k ∈ Finset.Icc 1 n,
            (stirlingSecond lam n k * ((k : ℚ)⁻¹ • (1 : R))) * ((k : ℚ)⁻¹ • x ^ k) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Nat.cast_pow, ← inv_pow,
              map_pow]; ring
      _ = ∑ k ∈ Finset.Icc 1 n, ((n : ℚ)⁻¹ • ∑ j ∈ Finset.range n, (n.choose j : R) *
            (degBernoulliPoly lam j).eval (1 - lam) * stirlingSecond lam (n - j) k) *
              ((k : ℚ)⁻¹ • x ^ k) := Finset.sum_congr rfl fun k hk ↦ by rw [hcoeff k hk]
      _ = _ := by
          simp_rw [smul_mul_assoc, ← Finset.smul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hLHS]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hinner :
      ∑ k ∈ Finset.Icc 1 n, (n.choose j : R) * (degBernoulliPoly lam j).eval (1 - lam) *
          stirlingSecond lam (n - j) k * ((k : ℚ)⁻¹ • x ^ k) =
        (n.choose j : R) * (degBernoulliPoly lam j).eval (1 - lam) *
          ∑ k ∈ Finset.Icc 1 (n - j), stirlingSecond lam (n - j) k * ((k : ℚ)⁻¹ • x ^ k) := by
    rw [Finset.mul_sum]; symm
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.sub_le n j))
        fun k hk hk_not ↦ ?_).trans (Finset.sum_congr rfl fun k _ ↦ by ring)
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Finset.mem_Icc, not_and_or] at hk_not
    rw [stirlingSecond_eq_zero_of_lt lam (by omega), zero_mul, mul_zero]
  rw [hinner, sum_stirlingSecond_mul_pow_smul_inv_eq_sum_degBellPoly lam x (by omega),
    ← Nat.cast_sub (le_of_lt hjn)]
  congr 2
  exact sum_range_choose_sub_self (n - j)
    (fun r ↦ (degBernoulliPoly lam r).eval (1 - lam)) (fun m ↦ (degBellPoly lam m).eval x)

/-- **Eq. (61)** (field form over a characteristic-zero field $K$). -/
theorem sum_stirlingSecond_mul_pow_div_sq_eq_sum_degBellPoly {K : Type*} [Field K] [CharZero K]
    (lam x : K) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (x ^ k / (k : K) ^ 2) =
      (1 / (n : K)) * ∑ j ∈ Finset.range n,
        (n.choose j : K) * (degBernoulliPoly lam j).eval (1 - lam) *
          ((1 / ((n - j : ℕ) : K)) * ∑ m ∈ Finset.Icc 1 (n - j),
            ((n - j).choose m : K) * (degBernoulliPoly lam (n - j - m)).eval (1 - lam) *
              (degBellPoly lam m).eval x) := by
  have hLHS :
      ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (x ^ k / (k : K) ^ 2) =
        ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (((k ^ 2 : ℕ) : ℚ)⁻¹ • x ^ k) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [Algebra.smul_def, eq_ratCast]; push_cast; ring
  rw [hLHS, sum_stirlingSecond_mul_pow_smul_inv_sq_eq_sum_degBellPoly lam x hn,
    Algebra.smul_def, eq_ratCast]; push_cast; rw [one_div]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Algebra.smul_def, eq_ratCast]; push_cast
  rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hj)), one_div]

/-- **Eq. (61)** (real integral derivation matching `main.tex:514`). -/
theorem sum_stirlingSecond_mul_pow_div_sq_eq_integral (lam x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, stirlingSecond lam n k * (x ^ k / (k : ℝ) ^ 2) =
      (1 / (n : ℝ)) * ∑ j ∈ Finset.range n,
        (n.choose j : ℝ) * (degBernoulliPoly lam j).eval (1 - lam) *
          ∫ t in (0 : ℝ)..x, (degBellPoly lam (n - j)).eval t / t := by
  rw [sum_stirlingSecond_mul_pow_div_sq_eq_sum_degBellPoly lam x hn]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hnj : 1 ≤ n - j := by have := Finset.mem_range.mp hj; omega
  rw [integral_eval_degBellPoly_div lam x hnj,
    sum_stirlingSecond_mul_pow_div_eq_sum_degBellPoly lam x hnj]
  congr 2
  exact (sum_range_choose_sub_self (n - j)
    (fun r ↦ (degBernoulliPoly lam r).eval (1 - lam)) (fun m ↦ (degBellPoly lam m).eval x)).symm

end Eq61

/-! ### Non-vacuity witness -/

/-- Concrete non-vacuity and sharpness witness on $\mathbb{Q}$ and $\mathbb{R}$ verifying
`degBellPoly`, `degBellNumber`, Theorem 11, Theorem 12 (general and repaired $x = 1$), the
`n = 3, lam = 0` Case-1 erratum counterexample ($17/6 \ne 17/12$), and eq. (61). -/
theorem exists_degBell_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      (degBellPoly (1 / 3 : ℚ) 2).eval (1 / 2) = 7 / 12 ∧
      degBellNumber (1 / 3 : ℚ) 2 = 5 / 3 ∧
      (degBellPoly (1 / 3 : ℝ) 2).eval (1 / 2) =
        (1 / 2) * (degBellPoly (1 / 3 : ℝ) 1).eval (1 / 2) +
          ((1 / 2) * deriv (fun y ↦ (degBellPoly (1 / 3 : ℝ) 1).eval y) (1 / 2) -
            (1 : ℝ) * (1 / 3) * (degBellPoly (1 / 3 : ℝ) 1).eval (1 / 2)) ∧
      (1 / (2 : ℚ)) * ∑ j ∈ Finset.range 2,
          ((2 : ℕ).choose j : ℚ) * (degBernoulliPoly (1 / 3 : ℚ) j).eval (1 - 1 / 3) *
            (degBellPoly (1 / 3 : ℚ) (2 - j)).eval (1 / 2) = 11 / 24 ∧
      (1 / (2 : ℚ)) * ∑ j ∈ Finset.range 2,
          ((2 : ℕ).choose j : ℚ) * (degBernoulliPoly (1 / 3 : ℚ) j).eval (1 - 1 / 3) *
            degBellNumber (1 / 3 : ℚ) (2 - j) = 7 / 6 ∧
      ∑ k ∈ Finset.Icc 1 3, stirlingSecond (0 : ℚ) 3 k / (k : ℚ) = 17 / 6 ∧
      ((3 : ℕ).factorial : ℚ)⁻¹ * ∑ j ∈ Finset.range 3,
          ((3 : ℕ).choose j : ℚ) * (degBernoulliPoly (0 : ℚ) j).eval (1 - 0) *
            degBellNumber (0 : ℚ) (3 - j) = 17 / 12 ∧
      ∑ k ∈ Finset.Icc 1 2,
          stirlingSecond (1 / 3 : ℚ) 2 k * ((1 / 2 : ℚ) ^ k / (k : ℚ) ^ 2) = 19 / 48 ∧
      ∑ k ∈ Finset.Icc 1 2,
          stirlingSecond (1 / 3 : ℝ) 2 k * ((1 / 2 : ℝ) ^ k / (k : ℝ) ^ 2) =
        (1 / (2 : ℝ)) * ∑ j ∈ Finset.range 2,
          ((2 : ℕ).choose j : ℝ) * (degBernoulliPoly (1 / 3 : ℝ) j).eval (1 - 1 / 3) *
            ∫ t in (0 : ℝ)..(1 / 2), (degBellPoly (1 / 3 : ℝ) (2 - j)).eval t / t := by
  have hs21 : stirlingSecond (1 / 3 : ℚ) 2 1 = 2 / 3 := by
    simp [stirlingSecond_succ_succ, stirlingSecond_succ_zero]; norm_num
  have hs22 : stirlingSecond (1 / 3 : ℚ) 2 2 = 1 := by simp
  have hIcc12 : Finset.Icc 1 2 = {1, 2} := by decide
  have hphi2 : (degBellPoly (1 / 3 : ℚ) 2).eval (1 / 2) = 7 / 12 := by
    rw [eval_degBellPoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [stirlingSecond_succ_zero, hs21, hs22]; norm_num
  have hnum2 : degBellNumber (1 / 3 : ℚ) 2 = 5 / 3 := by
    rw [degBellNumber_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [stirlingSecond_succ_zero, hs21, hs22]; norm_num
  have hthm12 :
      (1 / (2 : ℚ)) * ∑ j ∈ Finset.range 2,
          ((2 : ℕ).choose j : ℚ) * (degBernoulliPoly (1 / 3 : ℚ) j).eval (1 - 1 / 3) *
            (degBellPoly (1 / 3 : ℚ) (2 - j)).eval (1 / 2) = 11 / 24 := by
    have h := sum_stirlingSecond_mul_pow_div_eq_sum_degBellPoly (1 / 3 : ℚ) (1 / 2) (n := 2)
      (by omega)
    norm_num at h ⊢; rw [← h, hIcc12]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hs21, hs22]; norm_num
  have hthm12_one :
      (1 / (2 : ℚ)) * ∑ j ∈ Finset.range 2,
          ((2 : ℕ).choose j : ℚ) * (degBernoulliPoly (1 / 3 : ℚ) j).eval (1 - 1 / 3) *
            degBellNumber (1 / 3 : ℚ) (2 - j) = 7 / 6 := by
    have h := sum_stirlingSecond_div_eq_sum_degBellNumber (1 / 3 : ℚ) (n := 2) (by omega)
    norm_num at h ⊢; rw [← h, hIcc12]
    simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hs21, hs22]; norm_num
  have herr_lhs : ∑ k ∈ Finset.Icc 1 3, stirlingSecond (0 : ℚ) 3 k / (k : ℚ) = 17 / 6 := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]
    simp [stirlingSecond_zero_left, Nat.stirlingSecond]; norm_num
  have herr_rhs : ((3 : ℕ).factorial : ℚ)⁻¹ * ∑ j ∈ Finset.range 3,
      ((3 : ℕ).choose j : ℚ) * (degBernoulliPoly (0 : ℚ) j).eval (1 - 0) *
        degBellNumber (0 : ℚ) (3 - j) = 17 / 12 := by
    have hrep := sum_stirlingSecond_div_eq_sum_degBellNumber (0 : ℚ) (n := 3) (by omega)
    rw [herr_lhs] at hrep; norm_num [Nat.factorial] at hrep ⊢; linarith
  have heq61 : ∑ k ∈ Finset.Icc 1 2,
      stirlingSecond (1 / 3 : ℚ) 2 k * ((1 / 2 : ℚ) ^ k / (k : ℚ) ^ 2) = 19 / 48 := by
    rw [hIcc12]; simp only [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hs21, hs22]; norm_num
  exact ⟨inferInstance, inferInstance, hphi2, hnum2,
    by simpa using eval_degBellPoly_succ_eq_deriv (1 / 3) (1 / 2) 1, hthm12, hthm12_one,
    herr_lhs, herr_rhs, heq61, sum_stirlingSecond_mul_pow_div_sq_eq_integral (1 / 3) (1 / 2)
      (by omega)⟩

end Papers.arxiv_2205_01928
