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

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling

import PaperLib.Combinatorics.Enumerative.StirlingGenerating

/-!
# Degenerate Rising Factorials, Exponentials, and Logarithms (Kim--Kim Sections 1--2)

Formalization of degenerate rising factorials $\langle x \rangle_{n, \lambda}$, formal degenerate
exponential and logarithm series $e_\lambda^x(X)$ and $\log_\lambda(1 + X)$, compositional
inverse and reflection identities, and the real degenerate logarithm $\log_\lambda(t)$ from
Sections 1--2 (eqs. (1)--(3) and line 209) of Taekyun Kim and Dae San Kim, *"Some identities
involving degenerate Stirling numbers associated with several degenerate polynomials and
numbers"* (`arXiv:2205.01928`).

## Main declarations

- `Papers.arxiv_2205_01928.ascFactorial`, `Papers.arxiv_2205_01928.map_ascFactorial`,
  `Papers.arxiv_2205_01928.degenerateDescFactorial_neg_eq_ascFactorial`,
  `Papers.arxiv_2205_01928.degenerateDescFactorial_neg_left`: degenerate rising factorials
  $\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$.
- `Papers.arxiv_2205_01928.degLogCoeff`,
  `Papers.arxiv_2205_01928.degLogCoeff_eq_pow_mul_descFactorial`,
  `Papers.arxiv_2205_01928.degLogCoeff_zero_left`,
  `Papers.arxiv_2205_01928.mul_degLogCoeff_eq_factorial_mul_choose`: numerator coefficients of
  $\log_\lambda(1 + X)$.
- `Papers.arxiv_2205_01928.logOneAddSeries`,
  `Papers.arxiv_2205_01928.logOneAddSeries_zero_left`,
  `Papers.arxiv_2205_01928.C_mul_logOneAddSeries`,
  `Papers.arxiv_2205_01928.derivative_degExp`,
  `Papers.arxiv_2205_01928.rescale_neg_one_degExp_neg`,
  `Papers.arxiv_2205_01928.derivative_logOneAddSeries`,
  `Papers.arxiv_2205_01928.one_add_X_mul_derivative_logOneAddSeries`,
  `Papers.arxiv_2205_01928.degExp_subst_logOneAddSeries`,
  `Papers.arxiv_2205_01928.degExp_one_sub_one_subst_logOneAddSeries`,
  `Papers.arxiv_2205_01928.logOneAddSeries_subst_degExp_sub_one`,
  `Papers.arxiv_2205_01928.oneAddPow_subst_degExp_sub_one`,
  `Papers.arxiv_2205_01928.invOneSubPow_eq_oneAddPow_neg`,
  `Papers.arxiv_2205_01928.oneAddPow_subst_X_mul_invOneSubPow`,
  `Papers.arxiv_2205_01928.rescale_neg_one_logOneAddSeries_neg`: formal degenerate exponential
  and logarithm power series identities.
- `Papers.arxiv_2205_01928.realDegLog`,
  `Papers.arxiv_2205_01928.tendsto_realDegLog_zero`,
  `Papers.arxiv_2205_01928.realDegLog_degenerateExp`,
  `Papers.arxiv_2205_01928.degenerateExp_realDegLog`,
  `Papers.arxiv_2205_01928.hasSum_realDegLog_one_add`,
  `Papers.arxiv_2205_01928.exists_degExpLog_witness`: real degenerate logarithm, classical limit,
  compositional inverses, convergent Taylor series, and non-vacuity witness.

## Source correspondence (`main.tex`)

- Eq. (1): `PowerSeries.degExp`, `Real.hasSum_degenerateExp` (imported),
  `derivative_degExp`, `rescale_neg_one_degExp_neg`.
- Eq. (2) & line 209: `degenerateDescFactorial` (imported), `ascFactorial`,
  `degenerateDescFactorial_neg_eq_ascFactorial`, `degenerateDescFactorial_neg_left`.
- Eq. (3): `degLogCoeff`, `degLogCoeff_eq_pow_mul_descFactorial`,
  `logOneAddSeries`, `degExp_one_sub_one_subst_logOneAddSeries`,
  `logOneAddSeries_subst_degExp_sub_one`, `realDegLog`, `tendsto_realDegLog_zero`,
  `realDegLog_degenerateExp`, `degenerateExp_realDegLog`, `hasSum_realDegLog_one_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01928

open Finset Polynomial
open scoped Topology PowerSeries

/-! ### Degenerate rising factorials -/

section AscFactorial

variable {A : Type*}

/-- Degenerate rising factorial $\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1}
(x + k\lambda)$ in a commutative semiring $A$. -/
def ascFactorial [CommSemiring A] (lam x : A) (n : ℕ) : A :=
  ∏ k ∈ Finset.range n, (x + (k : A) * lam)

/-- Definitional unfolding of `ascFactorial`. -/
theorem ascFactorial_def [CommSemiring A] (lam x : A) (n : ℕ) :
    ascFactorial lam x n = ∏ k ∈ Finset.range n, (x + (k : A) * lam) := rfl

@[simp, grind =] theorem ascFactorial_zero [CommSemiring A] (lam x : A) :
    ascFactorial lam x 0 = 1 := by simp [ascFactorial_def]

/-- Successor recurrence $\langle x \rangle_{n + 1, \lambda} =
\langle x \rangle_{n, \lambda} (x + n\lambda)$. -/
theorem ascFactorial_succ [CommSemiring A] (lam x : A) (n : ℕ) :
    ascFactorial lam x (n + 1) = ascFactorial lam x n * (x + (n : A) * lam) := by
  simp [ascFactorial_def, Finset.prod_range_succ]

@[simp, grind =] theorem ascFactorial_one [CommSemiring A] (lam x : A) :
    ascFactorial lam x 1 = x := by simp [ascFactorial_succ]

@[simp, grind =] theorem ascFactorial_zero_left [CommSemiring A] (x : A) (n : ℕ) :
    ascFactorial (0 : A) x n = x ^ n := by simp [ascFactorial_def]

/-- Ring homomorphisms preserve degenerate rising factorials. -/
theorem map_ascFactorial {B : Type*} [CommSemiring A] [CommSemiring B]
    (f : A →+* B) (lam x : A) (n : ℕ) :
    f (ascFactorial lam x n) = ascFactorial (f lam) (f x) n := by
  simp [ascFactorial_def, map_prod]

/-- Sign inversion $(-x)_{n, \lambda} = (-1)^n \langle x \rangle_{n, \lambda}$. -/
theorem degenerateDescFactorial_neg_eq_ascFactorial [CommRing A] (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam (-x) n = (-1) ^ n * ascFactorial lam x n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degenerateDescFactorial_succ, ascFactorial_succ, ih, pow_succ]; ring

/-- Parameter negation $(x)_{n, -\lambda} = \langle x \rangle_{n, \lambda}$. -/
theorem degenerateDescFactorial_neg_left [CommRing A] (lam x : A) (n : ℕ) :
    degenerateDescFactorial (-lam) x n = ascFactorial lam x n := by
  simp [degenerateDescFactorial_def, ascFactorial_def, sub_eq_add_neg]

end AscFactorial

/-! ### Numerator coefficients of $\log_\lambda(1 + X)$ -/

section DegLogCoeff

variable {A : Type*} [CommRing A]

/-- Numerator coefficient of $\log_\lambda(1 + X)$: $0$ at $k = 0$, $(\lambda - 1)_{k - 1}$ for
$k \ge 1$. -/
def degLogCoeff (lam : A) : ℕ → A | 0 => 0 | k + 1 => degenerateDescFactorial 1 (lam - 1) k

/-- Definitional unfolding of `degLogCoeff`. -/
theorem degLogCoeff_def (lam : A) (k : ℕ) : degLogCoeff lam k = match k with
    | 0 => 0 | k + 1 => degenerateDescFactorial 1 (lam - 1) k := by cases k <;> rfl

@[simp, grind =] theorem degLogCoeff_zero (lam : A) : degLogCoeff lam 0 = 0 := rfl

@[simp, grind =] theorem degLogCoeff_succ (lam : A) (k : ℕ) :
    degLogCoeff lam (k + 1) = degenerateDescFactorial 1 (lam - 1) k := rfl

theorem degLogCoeff_one (lam : A) : degLogCoeff lam 1 = 1 := by simp

/-- Ring homomorphisms preserve `degLogCoeff`. -/
theorem map_degLogCoeff {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (k : ℕ) :
    f (degLogCoeff lam k) = degLogCoeff (f lam) k := by
  cases k with
  | zero => simp
  | succ k => simp only [degLogCoeff_succ, RingHom.map_degenerateDescFactorial, map_sub, map_one]

private lemma mul_degLogCoeff_succ_eq (lam : A) (m : ℕ) :
    lam * degLogCoeff lam (m + 1) = degenerateDescFactorial 1 lam (m + 1) := by
  rw [degLogCoeff_succ, degenerateDescFactorial_def, degenerateDescFactorial_def,
    Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero, mul_comm]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.cast_succ]; ring

/-- Over a field $K$ with $\lambda \neq 0$ and $k \ge 1$,
$\mathrm{degLogCoeff}(\lambda, k) = \lambda^{k - 1} (1)_{k, 1/\lambda}$. -/
theorem degLogCoeff_eq_pow_mul_descFactorial {K : Type*} [Field K] {lam : K} (hlam : lam ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    degLogCoeff lam k = lam ^ (k - 1) * degenerateDescFactorial lam⁻¹ 1 k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpow := pow_mul_degenerateDescFactorial lam lam⁻¹ (1 : K) (m + 1)
  rw [mul_inv_cancel₀ hlam, mul_one, ← mul_degLogCoeff_succ_eq, pow_succ', mul_assoc] at hpow
  simpa [Nat.add_sub_cancel] using mul_left_cancel₀ hlam hpow.symm

/-- Classical specialization at $\lambda = 0$: $\mathrm{degLogCoeff}(0, k) =
(-1)^{k - 1} (k - 1)!$ for $k \ge 1$. -/
theorem degLogCoeff_zero_left {k : ℕ} (hk : 1 ≤ k) :
    degLogCoeff (0 : A) k = (-1) ^ (k - 1) * ((k - 1).factorial : A) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  have hasc : ascFactorial (1 : A) 1 m = (m.factorial : A) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [ascFactorial_succ, ih, Nat.factorial_succ, mul_one, Nat.cast_mul]; push_cast; ring
  rw [Nat.add_sub_cancel, degLogCoeff_succ, zero_sub,
    degenerateDescFactorial_neg_eq_ascFactorial, hasc]

/-- Binomial-ring identity $\lambda \cdot \mathrm{degLogCoeff}(\lambda, k) = k! \binom{\lambda}{k}$
for $k \ge 1$. -/
theorem mul_degLogCoeff_eq_factorial_mul_choose {R : Type*} [CommRing R] [BinomialRing R]
    (lam : R) {k : ℕ} (hk : 1 ≤ k) :
    lam * degLogCoeff lam k = (k.factorial : R) * Ring.choose lam k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hsmeval (n : ℕ) : (descPochhammer ℤ n).smeval lam = (descPochhammer R n).eval lam := by
    induction n with
    | zero => simp
    | succ n ih => simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, ih]
  rw [mul_degLogCoeff_succ_eq, degenerateDescFactorial_one_left, ← hsmeval,
    Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

end DegLogCoeff

/-! ### Formal degenerate exponential and logarithm power series -/

section LogOneAddSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_factorial_rat_smul_cancel (n : ℕ) (x : R) :
    (n.factorial : R) * ((n.factorial : ℚ)⁻¹ • x) = x := by
  rw [Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

private lemma inv_factorial_rat_smul_mul_succ (n : ℕ) (x : R) :
    ((n + 1).factorial : ℚ)⁻¹ • x * ((n : R) + 1) = (n.factorial : ℚ)⁻¹ • x := by
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
  rw [Algebra.smul_def, Algebra.smul_def, mul_right_comm,
    show ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) by simp, ← map_mul]
  congr 2; rw [Nat.factorial_succ]; push_cast; field_simp

/-- Formal degenerate logarithm series
$\log_\lambda(1 + X) = \sum_{k=1}^\infty \frac{(\lambda - 1)_{k-1}}{k!} X^k$. -/
def logOneAddSeries (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun k ↦ (k.factorial : ℚ)⁻¹ • degLogCoeff lam k

/-- Definitional unfolding of `logOneAddSeries`. -/
theorem logOneAddSeries_def (lam : R) :
    logOneAddSeries lam = PowerSeries.mk fun k ↦ (k.factorial : ℚ)⁻¹ • degLogCoeff lam k := rfl

@[simp, grind =] theorem coeff_logOneAddSeries_zero (lam : R) :
    PowerSeries.coeff 0 (logOneAddSeries lam) = 0 := by simp [logOneAddSeries_def]

@[simp, grind =] theorem coeff_logOneAddSeries_succ (lam : R) (k : ℕ) :
    PowerSeries.coeff (k + 1) (logOneAddSeries lam) =
      ((k + 1).factorial : ℚ)⁻¹ • degLogCoeff lam (k + 1) := by simp [logOneAddSeries_def]

@[simp] theorem constantCoeff_logOneAddSeries (lam : R) :
    PowerSeries.constantCoeff (logOneAddSeries lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logOneAddSeries_zero]

theorem hasSubst_logOneAddSeries (lam : R) : PowerSeries.HasSubst (logOneAddSeries lam) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_logOneAddSeries lam)

theorem coeff_one_logOneAddSeries (lam : R) : PowerSeries.coeff 1 (logOneAddSeries lam) = 1 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, coeff_logOneAddSeries_succ]; simp

@[simp] theorem map_logOneAddSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) : PowerSeries.map f (logOneAddSeries lam) = logOneAddSeries (f lam) := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp only [PowerSeries.coeff_map, coeff_logOneAddSeries_succ, Algebra.smul_def,
      map_mul, RingHom.map_rat_algebraMap, map_degLogCoeff]

/-- Classical specialization `logOneAddSeries 0 = PowerSeries.log R`. -/
theorem logOneAddSeries_zero_left : logOneAddSeries (0 : R) = PowerSeries.log R := by
  ext k; cases k with
  | zero => simp
  | succ k =>
    have h1 : (-1 : R) = algebraMap ℚ R (-1 : ℚ) := by simp
    rw [coeff_logOneAddSeries_succ, degLogCoeff_zero_left (Nat.succ_pos k), Nat.succ_eq_add_one,
      Nat.add_sub_cancel, PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero k),
      Algebra.smul_def, h1, ← map_pow (algebraMap ℚ R) (-1 : ℚ) k,
      ← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, ← map_mul]
    congr 1; have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, pow_add]; push_cast; field_simp; ring

/-- Scaling identity $\lambda \log_\lambda(1 + X) = (1 + X)^\lambda - 1$. -/
theorem C_mul_logOneAddSeries (lam : R) : PowerSeries.C lam * logOneAddSeries lam =
    PowerSeries.oneAddPow lam (PowerSeries.X : R⟦X⟧) - 1 := by
  ext k; cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ k =>
    rw [PowerSeries.coeff_C_mul, coeff_logOneAddSeries_succ, map_sub,
      PowerSeries.coeff_oneAddPow_X, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero k),
      sub_zero, mul_smul_comm, mul_degLogCoeff_succ_eq, Algebra.smul_def,
      degenerateDescFactorial_one_left, one_div]

/-- Formal derivative $\frac{\mathrm{d}}{\mathrm{d}X} e_\lambda^x(X) =
x\, e_\lambda^{x - \lambda}(X)$. -/
theorem derivative_degExp (lam x : R) :
    d⁄dX (PowerSeries.degExp lam x) = PowerSeries.C x * PowerSeries.degExp lam (x - lam) := by
  ext n
  have hprod : degenerateDescFactorial lam x (n + 1) =
      x * degenerateDescFactorial lam (x - lam) n := by
    rw [degenerateDescFactorial_def, degenerateDescFactorial_def, Finset.prod_range_succ',
      Nat.cast_zero, zero_mul, sub_zero, mul_comm]
    congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.cast_succ]; ring
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degExp, hprod,
    inv_factorial_rat_smul_mul_succ, PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp,
    mul_smul_comm]

/-- Reflection identity $e_{-\lambda}^x(-X) = e_\lambda^{-x}(X)$. -/
theorem rescale_neg_one_degExp_neg (lam x : R) :
    PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) x) = PowerSeries.degExp lam (-x) := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
    degenerateDescFactorial_neg_left, degenerateDescFactorial_neg_eq_ascFactorial,
    Algebra.smul_def, Algebra.smul_def]; ring

/-- Formal derivative $\frac{\mathrm{d}}{\mathrm{d}X} \log_\lambda(1 + X) =
(1 + X)^{\lambda - 1}$. -/
theorem derivative_logOneAddSeries (lam : R) :
    d⁄dX (logOneAddSeries lam) = PowerSeries.oneAddPow (lam - 1) (PowerSeries.X : R⟦X⟧) := by
  ext n; rw [PowerSeries.coeff_derivative, coeff_logOneAddSeries_succ,
    inv_factorial_rat_smul_mul_succ, PowerSeries.coeff_oneAddPow_X, degLogCoeff_succ,
    Algebra.smul_def, degenerateDescFactorial_one_left, one_div]

/-- Differential identity $(1 + X)\, \frac{\mathrm{d}}{\mathrm{d}X} \log_\lambda(1 + X) =
(1 + X)^\lambda$. -/
theorem one_add_X_mul_derivative_logOneAddSeries (lam : R) :
    (1 + PowerSeries.X) * d⁄dX (logOneAddSeries lam) =
      PowerSeries.oneAddPow lam (PowerSeries.X : R⟦X⟧) := by
  rw [derivative_logOneAddSeries, ← (PowerSeries.oneAddPow_one PowerSeries.HasSubst.X' :
      PowerSeries.oneAddPow 1 (PowerSeries.X : R⟦X⟧) = 1 + PowerSeries.X),
    ← PowerSeries.oneAddPow_add 1 (lam - 1) PowerSeries.HasSubst.X', add_sub_cancel]

/-- Finite truncation $e_\lambda^\lambda(X) = 1 + \lambda X$. -/
theorem degExp_self (lam : R) :
    PowerSeries.degExp lam lam = 1 + PowerSeries.C lam * PowerSeries.X := by
  ext n; rcases n with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_degExp]
  · have hz : degenerateDescFactorial lam lam (n + 2) = 0 := by
      rw [degenerateDescFactorial_def, Finset.prod_range_succ', Finset.prod_range_succ']; simp
    simp [PowerSeries.coeff_degExp, hz]

/-- Compositional substitution $e_\lambda^x(\log_\lambda(1 + X)) = (1 + X)^x$. -/
theorem degExp_subst_logOneAddSeries (lam x : R) :
    (PowerSeries.degExp lam x).subst (logOneAddSeries lam) =
      PowerSeries.oneAddPow x (PowerSeries.X : R⟦X⟧) := by
  set L := logOneAddSeries lam; have hL := hasSubst_logOneAddSeries lam
  set F := (PowerSeries.degExp lam x).subst L
  have hL_self : (PowerSeries.degExp lam lam).subst L =
      PowerSeries.oneAddPow lam (PowerSeries.X : R⟦X⟧) := by
    rw [degExp_self, PowerSeries.subst_add hL, ← PowerSeries.coe_substAlgHom hL, map_one,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_mul hL, PowerSeries.subst_C,
      PowerSeries.subst_X hL]
    change 1 + PowerSeries.C lam * L = _; rw [C_mul_logOneAddSeries, add_sub_cancel]
  have hF_deriv : (1 + PowerSeries.X) * d⁄dX F = PowerSeries.C x * F := by
    have hsub := congrArg (PowerSeries.subst L) (by
      rw [derivative_degExp, mul_assoc, ← PowerSeries.degExp_add, sub_add_cancel] :
      d⁄dX (PowerSeries.degExp lam x) * PowerSeries.degExp lam lam =
        PowerSeries.C x * PowerSeries.degExp lam x)
    rw [PowerSeries.subst_mul hL, PowerSeries.subst_mul hL, PowerSeries.subst_C, hL_self] at hsub
    change (d⁄dX (PowerSeries.degExp lam x)).subst L *
        PowerSeries.oneAddPow lam (PowerSeries.X : R⟦X⟧) = PowerSeries.C x * F at hsub
    have h1 : PowerSeries.oneAddPow lam (PowerSeries.X : R⟦X⟧) *
        PowerSeries.oneAddPow (1 - lam) (PowerSeries.X : R⟦X⟧) = 1 + PowerSeries.X := by
      rw [← PowerSeries.oneAddPow_add lam _ PowerSeries.HasSubst.X', add_sub_cancel,
        PowerSeries.oneAddPow_one PowerSeries.HasSubst.X']
    have h2 : PowerSeries.oneAddPow (lam - 1) (PowerSeries.X : R⟦X⟧) *
        PowerSeries.oneAddPow (1 - lam) (PowerSeries.X : R⟦X⟧) = 1 := by
      rw [← PowerSeries.oneAddPow_add (lam - 1) _ PowerSeries.HasSubst.X',
        show lam - 1 + (1 - lam) = 0 by ring, PowerSeries.oneAddPow_zero PowerSeries.HasSubst.X']
    calc (1 + PowerSeries.X) * d⁄dX F
        = ((d⁄dX (PowerSeries.degExp lam x)).subst L *
            PowerSeries.oneAddPow lam (PowerSeries.X : R⟦X⟧)) *
            (PowerSeries.oneAddPow (lam - 1) (PowerSeries.X : R⟦X⟧) *
            PowerSeries.oneAddPow (1 - lam) (PowerSeries.X : R⟦X⟧)) := by
          dsimp [F]; rw [PowerSeries.derivative_subst hL, derivative_logOneAddSeries, ← h1]; ring
      _ = PowerSeries.C x * F := by rw [hsub, h2, mul_one]
  refine PowerSeries.eq_of_mul_derivative_eq_linear (U := 1 + PowerSeries.X)
    (P := PowerSeries.C x) (R := 0) (by simp) ?_ (by rw [add_zero]; exact hF_deriv)
    (by rw [add_zero]; exact PowerSeries.derivative_oneAddPow_X x)
  rw [PowerSeries.constantCoeff_oneAddPow x PowerSeries.constantCoeff_X,
    PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (by simpa [PowerSeries.constantCoeff_eq] using constantCoeff_logOneAddSeries lam)]; simp

/-- Right compositional inverse $(e_\lambda(X) - 1)(\log_\lambda(1 + X)) = X$. -/
theorem degExp_one_sub_one_subst_logOneAddSeries (lam : R) :
    (PowerSeries.degExp lam 1 - 1).subst (logOneAddSeries lam) = PowerSeries.X := by
  have hL := hasSubst_logOneAddSeries lam
  rw [PowerSeries.subst_sub hL, ← PowerSeries.coe_substAlgHom hL, map_one,
    PowerSeries.coe_substAlgHom, degExp_subst_logOneAddSeries,
    PowerSeries.oneAddPow_one PowerSeries.HasSubst.X', add_sub_cancel_left]

/-- Left compositional inverse $\log_\lambda(1 + (e_\lambda(X) - 1)) = X$. -/
theorem logOneAddSeries_subst_degExp_sub_one (lam : R) :
    (logOneAddSeries lam).subst (PowerSeries.degExp lam 1 - 1) = PowerSeries.X := by
  refine PowerSeries.subst_eq_X_of_subst_eq_X (P := PowerSeries.degExp lam 1 - 1) ?_ ?_
    (hasSubst_logOneAddSeries lam) (degExp_one_sub_one_subst_logOneAddSeries lam) <;>
    simp [PowerSeries.coeff_degExp]

/-- Substituting $X \mapsto e_\lambda(X) - 1$ into $(1 + X)^x$ yields $e_\lambda^x(X)$. -/
theorem oneAddPow_subst_degExp_sub_one (lam x : R) :
    (PowerSeries.oneAddPow x (PowerSeries.X : R⟦X⟧)).subst (PowerSeries.degExp lam 1 - 1) =
      PowerSeries.degExp lam x := by
  have hE : PowerSeries.HasSubst (PowerSeries.degExp lam 1 - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [← degExp_subst_logOneAddSeries lam x, PowerSeries.subst_comp_subst_apply
    (hasSubst_logOneAddSeries lam) hE, logOneAddSeries_subst_degExp_sub_one, PowerSeries.X_subst]

/-- Negative-exponent identity $(1 - X)^{-d} = \mathrm{rescale}(-1)((1 + X)^{-d})$. -/
theorem invOneSubPow_eq_oneAddPow_neg (d : ℕ) :
    (PowerSeries.invOneSubPow R d : R⟦X⟧) =
      PowerSeries.rescale (-1 : R) (PowerSeries.oneAddPow (-(d : R)) (PowerSeries.X : R⟦X⟧)) := by
  have h2 := congrArg (PowerSeries.rescale (-1 : R)) (show (1 - PowerSeries.X : R⟦X⟧) ^ d *
      (PowerSeries.invOneSubPow R d : R⟦X⟧) = 1 by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow R d).inv_val)
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X, map_neg, map_one, neg_mul,
    one_mul, sub_neg_eq_add] at h2
  have h3 : (1 + PowerSeries.X : R⟦X⟧) ^ d *
      PowerSeries.oneAddPow (-(d : R)) (PowerSeries.X : R⟦X⟧) = 1 := by
    simpa [PowerSeries.oneAddPow_nat d PowerSeries.HasSubst.X'] using
      PowerSeries.oneAddPow_mul_oneAddPow_neg (d : R) PowerSeries.HasSubst.X'
  have h4 : PowerSeries.rescale (-1 : R) (PowerSeries.invOneSubPow R d : R⟦X⟧) =
      PowerSeries.oneAddPow (-(d : R)) (PowerSeries.X : R⟦X⟧) := by
    rw [← mul_one (PowerSeries.oneAddPow (-(d : R)) _), ← h2, ← mul_assoc,
      mul_comm (PowerSeries.oneAddPow (-(d : R)) _), h3, one_mul]
  simpa [PowerSeries.rescale_rescale] using congrArg (PowerSeries.rescale (-1 : R)) h4

omit [Algebra ℚ R] in
private lemma derivative_rescale_neg_one (f : R⟦X⟧) :
    d⁄dX (PowerSeries.rescale (-1 : R) f) = -PowerSeries.rescale (-1 : R) (d⁄dX f) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_rescale, map_neg,
    PowerSeries.coeff_rescale, PowerSeries.coeff_derivative, pow_succ']; ring

omit [Algebra ℚ R] in
private lemma derivative_X_mul_invOneSubPow_one :
    d⁄dX (PowerSeries.X * (PowerSeries.invOneSubPow R 1 : R⟦X⟧)) =
      (PowerSeries.invOneSubPow R 2 : R⟦X⟧) := by
  ext n; rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]; simp [Nat.choose_one_right, add_comm]

/-- Möbius substitution $(1 + X)^x\big|_{X \mapsto X / (1 - X)} = (1 - X)^{-x}$. -/
theorem oneAddPow_subst_X_mul_invOneSubPow (x : R) :
    (PowerSeries.oneAddPow x (PowerSeries.X : R⟦X⟧)).subst
        (PowerSeries.X * (PowerSeries.invOneSubPow R 1 : R⟦X⟧)) =
      PowerSeries.rescale (-1 : R) (PowerSeries.oneAddPow (-x) (PowerSeries.X : R⟦X⟧)) := by
  set inv1 : R⟦X⟧ := (PowerSeries.invOneSubPow R 1 : R⟦X⟧); set v : R⟦X⟧ := PowerSeries.X * inv1
  have hv : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [v])
  have h1 : (1 - PowerSeries.X : R⟦X⟧) * inv1 = 1 := by
    have := (PowerSeries.invOneSubPow R 1).inv_val
    rwa [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at this
  have h2 : (1 + v) * (1 - PowerSeries.X) = 1 := by
    dsimp [v]; rw [add_mul, one_mul, mul_assoc, mul_comm inv1, h1, mul_one, sub_add_cancel]
  have hinv2 : (PowerSeries.invOneSubPow R 2 : R⟦X⟧) = inv1 * inv1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.invOneSubPow_add, Units.val_mul]
  set G := (PowerSeries.oneAddPow x (PowerSeries.X : R⟦X⟧)).subst v
  have hG_deriv : (1 - PowerSeries.X) * d⁄dX G = PowerSeries.C x * G := by
    have hsub := congrArg (PowerSeries.subst v) (PowerSeries.derivative_oneAddPow_X x)
    rw [PowerSeries.subst_mul hv, PowerSeries.subst_add hv, ← PowerSeries.coe_substAlgHom hv,
      map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hv, PowerSeries.subst_mul hv,
      PowerSeries.subst_C] at hsub
    change (1 + v) * (d⁄dX (PowerSeries.oneAddPow x (PowerSeries.X : R⟦X⟧))).subst v =
      PowerSeries.C x * G at hsub
    dsimp [G]; rw [PowerSeries.derivative_subst hv, derivative_X_mul_invOneSubPow_one, hinv2]
    set D := (d⁄dX (PowerSeries.oneAddPow x (PowerSeries.X : R⟦X⟧))).subst v
    calc (1 - PowerSeries.X) * (D * (inv1 * inv1))
        = ((1 - PowerSeries.X) * inv1) * (D * inv1) := by ring
      _ = ((1 + v) * (1 - PowerSeries.X)) * (D * inv1) := by rw [h1, one_mul, h2, one_mul]
      _ = ((1 + v) * D) * ((1 - PowerSeries.X) * inv1) := by ring
      _ = PowerSeries.C x * G := by rw [h1, mul_one, hsub]
  set H := PowerSeries.rescale (-1 : R) (PowerSeries.oneAddPow (-x) (PowerSeries.X : R⟦X⟧))
  have hH_deriv : (1 - PowerSeries.X) * d⁄dX H = PowerSeries.C x * H := by
    have hC (r : R) : PowerSeries.rescale (-1 : R) (PowerSeries.C r) = PowerSeries.C r := by
      ext n; cases n <;> simp
    have hr := congrArg (PowerSeries.rescale (-1 : R)) (PowerSeries.derivative_oneAddPow_X (-x))
    rw [map_mul, map_add, map_one, PowerSeries.rescale_X, map_neg, map_one, neg_mul, one_mul,
      ← sub_eq_add_neg, map_mul, hC, map_neg] at hr
    dsimp [H]; rw [derivative_rescale_neg_one, mul_neg, hr]; ring
  refine PowerSeries.eq_of_mul_derivative_eq_linear (U := 1 - PowerSeries.X)
    (P := PowerSeries.C x) (R := 0) (by simp) ?_ (by rw [add_zero]; exact hG_deriv)
    (by rw [add_zero]; exact hH_deriv)
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (by rw [← PowerSeries.constantCoeff_eq]; simp [v])]; simp
  have hH0 : PowerSeries.constantCoeff H = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [H, PowerSeries.coeff_rescale]
  rw [hG0, hH0]

/-- Reflection law $\log_{-\lambda}(1 - X) = -\log_\lambda\bigl(1 + \frac{X}{1 - X}\bigr)$. -/
theorem rescale_neg_one_logOneAddSeries_neg (lam : R) :
    PowerSeries.rescale (-1 : R) (logOneAddSeries (-lam)) =
      -(logOneAddSeries lam).subst (PowerSeries.X * (PowerSeries.invOneSubPow R 1 : R⟦X⟧)) := by
  have : HasUniqueDiv R := .of_module_rat R
  have hv : PowerSeries.HasSubst (PowerSeries.X * (PowerSeries.invOneSubPow R 1 : R⟦X⟧)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  refine PowerSeries.derivative.ext ?_ ?_
  · have hadd := PowerSeries.oneAddPow_add (-(lam - 1)) (-2 : R) PowerSeries.HasSubst.X'
    rw [show -(lam - 1) + (-2 : R) = -lam - 1 by ring] at hadd
    rw [derivative_rescale_neg_one, derivative_logOneAddSeries, map_neg,
      PowerSeries.derivative_subst hv, derivative_logOneAddSeries,
      oneAddPow_subst_X_mul_invOneSubPow, derivative_X_mul_invOneSubPow_one,
      invOneSubPow_eq_oneAddPow_neg 2, ← map_mul]; push_cast; rw [← hadd]
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_logOneAddSeries, map_neg,
      PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by rw [← PowerSeries.constantCoeff_eq]; simp)]; simp

end LogOneAddSeries

/-! ### Real degenerate logarithm -/

section RealDegLog

/-- Real degenerate logarithm $\log_\lambda(t) = (t^\lambda - 1) / \lambda$ for $\lambda \neq 0$,
extended by $\log_0(t) = \log t$. -/
noncomputable def realDegLog (lam t : ℝ) : ℝ := if lam = 0 then Real.log t else (t ^ lam - 1) / lam

/-- Definitional unfolding of `realDegLog`. -/
theorem realDegLog_def (lam t : ℝ) :
    realDegLog lam t = if lam = 0 then Real.log t else (t ^ lam - 1) / lam := rfl

@[simp, grind =] theorem realDegLog_zero_left (t : ℝ) : realDegLog 0 t = Real.log t := by
  simp [realDegLog_def]

theorem realDegLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    realDegLog lam t = (t ^ lam - 1) / lam := by simp [realDegLog_def, hlam]

@[simp, grind =] theorem realDegLog_one_right (lam : ℝ) : realDegLog lam 1 = 0 := by
  by_cases h : lam = 0 <;> simp [realDegLog_def, h]

/-- Classical limit $\lim_{\lambda \to 0} \log_\lambda(t) = \log t$ for every $t > 0$. -/
theorem tendsto_realDegLog_zero {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun lam ↦ realDegLog lam t) (𝓝 0) (𝓝 (Real.log t)) := by
  have hderiv : HasDerivAt (fun lam : ℝ ↦ t ^ lam) (Real.log t) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log t)).exp
    simpa only [id_eq, zero_mul, Real.exp_zero, one_mul] using
      h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun lam ↦ by
        rw [Real.rpow_def_of_pos ht, mul_comm]; rfl)
  have hslope : Filter.Tendsto (fun lam : ℝ ↦ (t ^ lam - 1) / lam) (𝓝[≠] 0) (𝓝 (Real.log t)) :=
    hderiv.tendsto_slope_zero.congr fun lam ↦ by simp [div_eq_inv_mul]
  have hwithin : Filter.Tendsto (fun lam ↦ realDegLog lam t) (𝓝[≠] 0) (𝓝 (Real.log t)) := by
    refine hslope.congr' ?_; filter_upwards [self_mem_nhdsWithin] with lam hne
    exact (realDegLog_of_ne_zero hne t).symm
  have hpure : Filter.Tendsto (fun lam ↦ realDegLog lam t) (pure 0) (𝓝 (Real.log t)) := by
    simpa [realDegLog_zero_left] using tendsto_pure_nhds (fun lam ↦ realDegLog lam t) 0
  rw [← nhdsNE_sup_pure (0 : ℝ)]; exact hwithin.sup hpure

/-- Left compositional inverse $\log_\lambda(e_\lambda(t)) = t$ whenever $1 + \lambda t > 0$. -/
theorem realDegLog_degenerateExp {lam t : ℝ} (hpos : 0 < 1 + lam * t) :
    realDegLog lam (Real.degenerateExp lam 1 t) = t := by
  by_cases h : lam = 0
  · subst h; simp
  · rw [Real.degenerateExp_of_ne_zero h, realDegLog_of_ne_zero h, ← Real.rpow_mul hpos.le,
      one_div_mul_cancel h, Real.rpow_one, add_sub_cancel_left, mul_div_cancel_left₀ t h]

/-- Right compositional inverse $e_\lambda(\log_\lambda(t)) = t$ whenever $t > 0$. -/
theorem degenerateExp_realDegLog {lam t : ℝ} (ht : 0 < t) :
    Real.degenerateExp lam 1 (realDegLog lam t) = t := by
  by_cases h : lam = 0
  · subst h; simp [Real.exp_log ht]
  · rw [realDegLog_of_ne_zero h, Real.degenerateExp_of_ne_zero h, mul_div_cancel₀ _ h,
      add_sub_cancel, ← Real.rpow_mul ht.le, mul_one_div_cancel h, Real.rpow_one]

/-- Convergent Taylor series $\sum_{k=0}^\infty \mathrm{degLogCoeff}(\lambda, k) \frac{t^k}{k!}
= \log_\lambda(1 + t)$ for $|t| < 1$. -/
theorem hasSum_realDegLog_one_add {lam t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ ↦ degLogCoeff lam k * (t ^ k / (k.factorial : ℝ)))
      (realDegLog lam (1 + t)) := by
  by_cases hlam : lam = 0
  · subst hlam; rw [realDegLog_zero_left]
    have hlog := Real.hasSum_signedStirlingFirst_div_factorial 1 ht
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at hlog
    refine hlog.congr_fun fun k ↦ ?_
    cases k with
    | zero => simp
    | succ k => rw [Nat.signedStirlingFirst_one_right, degLogCoeff_zero_left (Nat.succ_pos k),
        Nat.succ_eq_add_one, Nat.add_sub_cancel]; push_cast; ring
  · rw [realDegLog_of_ne_zero hlam, ← hasSum_nat_add_iff' 1]
    simp only [degLogCoeff_zero, zero_mul, Finset.sum_range_one, sub_zero]
    have hbin : HasSum (fun k : ℕ ↦ Ring.choose lam (k + 1) * t ^ (k + 1)) ((1 + t) ^ lam - 1) :=
      by simpa [Finset.sum_range_one] using
        (hasSum_nat_add_iff' 1).mpr (Real.hasSum_choose_mul_pow lam ht)
    refine (hbin.div_const lam).congr_fun fun k ↦ ?_
    have hk : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
    have hdeg : degLogCoeff lam (k + 1) =
        lam⁻¹ * (((k + 1).factorial : ℝ) * Ring.choose lam (k + 1)) := by
      rw [← mul_degLogCoeff_eq_factorial_mul_choose lam (Nat.succ_pos k), inv_mul_cancel_left₀ hlam]
    rw [hdeg]; field_simp [hk, hlam]

end RealDegLog

/-! ### Non-vacuity witness -/

/-- Concrete non-vacuity witness on $\mathbb{Q}$ and $\mathbb{R}$ verifying `ascFactorial`,
`degLogCoeff`, `realDegLog`, and its convergent Taylor series at $\lambda = 1/3, t = 1/2$. -/
theorem exists_degExpLog_witness :
    Nontrivial ℚ ∧ Nontrivial ℝ ∧
      ascFactorial (1 / 3 : ℚ) 2 3 = 112 / 9 ∧
      degLogCoeff (1 / 3 : ℚ) 3 = 10 / 9 ∧
      HasSum (fun k : ℕ ↦ degLogCoeff (1 / 3 : ℝ) k * ((1 / 2 : ℝ) ^ k / (k.factorial : ℝ)))
        (realDegLog (1 / 3) (1 + 1 / 2)) := by
  have hasc : ascFactorial (1 / 3 : ℚ) 2 3 = 112 / 9 := by
    rw [ascFactorial_succ, ascFactorial_succ, ascFactorial_one]
    norm_num
  have hlog : degLogCoeff (1 / 3 : ℚ) 3 = 10 / 9 := by
    rw [degLogCoeff_succ, degenerateDescFactorial_two]
    norm_num
  exact ⟨inferInstance, inferInstance, hasc, hlog, hasSum_realDegLog_one_add (by norm_num)⟩

end Papers.arxiv_2205_01928
