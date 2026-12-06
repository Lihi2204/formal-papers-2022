module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some formulas for
   fully degenerate Bernoulli numbers and polynomials", arXiv:2202.04819,
   https://arxiv.org/abs/2202.04819. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.NumberTheory.BernoulliPolynomials

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.SubstInv

/-!
# Generating Series and Polynomial Definitions for Degenerate Bernoulli Families

Formal power-series and polynomial definitions, algebraic identities, classical $\lambda = 0$
specializations, ring-homomorphism naturality, and compositional inversion formulas for Carlitz
degenerate Bernoulli (`Eq. (2)`), fully degenerate Bernoulli (`Eq. (3)`), and degenerate
poly-Bernoulli (`Eqs. (40)–(45)`) numbers and polynomials over arbitrary commutative
$\mathbb{Q}$-algebras.

## Main declarations

- **Carlitz degenerate Bernoulli (`Eq. (2)`)**: `carlitzDenom`, `X_mul_carlitzDenom`,
  `isUnit_carlitzDenom`, `carlitzDegBernoulliSeries`,
  `carlitzDegBernoulliSeries_mul_degExp_sub_one`, `carlitzDegBernoulliSeries_zero_left`,
  `carlitzDegBernoulliNum`, `carlitzDegBernoulli`, `carlitzDegBernoulliEval`,
  `carlitzDegBernoulliEval_eq_factorial_mul_coeff`, `carlitzDegBernoulliEval_zero_left`,
  `map_carlitzDegBernoulliEval`.
- **Fully degenerate Bernoulli (`Eq. (3)`)**: `fullyDegBernoulliSeries`,
  `fullyDegBernoulliSeries_mul_degExp_sub_one`, `C_mul_fullyDegBernoulliSeries_mul_degExp_sub_one`,
  `fullyDegBernoulliSeries_zero_left`, `fullyDegBernoulliNum`, `fullyDegBernoulli`,
  `fullyDegBernoulliEval`, `fullyDegBernoulliEval_eq_factorial_mul_coeff`,
  `fullyDegBernoulliEval_zero_left`, `map_fullyDegBernoulliEval`.
- **Inverse logarithm, degenerate polylogarithm, and degenerate poly-Bernoulli
  (`Eqs. (40)–(45)`)**: `degInvLogCoeff`, `degInvLogCoeff_eq_pow_mul_degenerateDescFactorial`,
  `degInvLogSeries`, `degInvLogSeries_zero_left`, `subst_degExp_degInvLogSeries`,
  `subst_degInvLogSeries_degExp_sub_one`, `degPolylogSeries`,
  `coeff_degPolylogSeries_of_ne_zero`, `degPolylogSeries_one`, `degPolylogDivX`,
  `degPolyBernoulliSeries`, `degPolyBernoulliSeries_mul_one_sub_degExp_neg`,
  `degPolyBernoulliNum`, `degPolyBernoulli`, `degPolyBernoulliEval`,
  `degPolyBernoulliSeries_one_left`, `degPolyBernoulliEval_one_left`.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.04819v1`):
- Section 1, Eqs. `(1)–(2)` (lines 85–93): `carlitzDenom`,
  `carlitzDegBernoulliSeries`, `carlitzDegBernoulliNum`, `carlitzDegBernoulli`,
  `carlitzDegBernoulliEval`.
- Section 1, Eq. `(3)` (lines 96–102): `fullyDegBernoulliSeries`, `fullyDegBernoulliNum`,
  `fullyDegBernoulli`, `fullyDegBernoulliEval`, `fullyDegBernoulliEval_zero_left`.
- Section 2, Eqs. `(40)–(45)` (lines 345–368): `degInvLogCoeff`, `degInvLogSeries`,
  `subst_degInvLogSeries_degExp_sub_one`, `subst_degExp_degInvLogSeries`, `degPolylogSeries`,
  `degPolylogSeries_one`, `degPolylogDivX`, `degPolyBernoulliSeries`, `degPolyBernoulliNum`,
  `degPolyBernoulli`, `degPolyBernoulliEval`, `degPolyBernoulliSeries_one_left`,
  `degPolyBernoulliEval_one_left`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_04819

open Finset Polynomial
open scoped PowerSeries

section PrivateHelpers

private lemma algebraMap_inv_factorial_succ_mul_succ {R : Type*} [CommRing R] [Algebra ℚ R]
    (m : ℕ) :
    algebraMap ℚ R (1 / ((m + 1).factorial : ℚ)) * ((m : R) + 1) =
      algebraMap ℚ R (1 / (m.factorial : ℚ)) := by
  have hnat : (m : R) + 1 = algebraMap ℚ R ((m + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [hnat, ← map_mul]
  congr 1
  rw [Nat.factorial_succ m]
  push_cast
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]

private lemma factorial_mul_coeff_mul_degExp {R : Type*} [CommRing R] [Algebra ℚ R]
    (F : R⟦X⟧) (μ x : R) (n : ℕ) :
    (n.factorial : R) * PowerSeries.coeff n (F * PowerSeries.degExp μ x) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (((n - k).factorial : R) * PowerSeries.coeff (n - k) F) *
          degenerateDescFactorial μ x k := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, PowerSeries.coeff_degExp,
    Algebra.smul_def]
  have hq :
      algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R (k.factorial : ℚ)⁻¹ =
        (n.choose k : R) * algebraMap ℚ R ((n - k).factorial : ℚ) := by
    rw [← map_natCast (algebraMap ℚ R) (n.choose k), ← map_mul, ← map_mul]
    congr 1
    have hch :
        (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
          (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]
    linarith
  have hn : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) := by simp
  have hnk : ((n - k).factorial : R) = algebraMap ℚ R ((n - k).factorial : ℚ) := by simp
  rw [hn, hnk]
  linear_combination PowerSeries.coeff (n - k) F * degenerateDescFactorial μ x k * hq

private lemma appell_eval_zero {R : Type*} [CommRing R] {μ : R} (a : ℕ → R) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a (n - k) * degenerateDescFactorial μ 0 k) =
      a n := by
  rw [Finset.sum_range_succ']
  simp

private lemma map_invOfUnit_of_constantCoeff_one {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {φ : R⟦X⟧} (hφ : PowerSeries.constantCoeff φ = 1) :
    PowerSeries.map f (PowerSeries.invOfUnit φ 1) =
      PowerSeries.invOfUnit (PowerSeries.map f φ) 1 := by
  have hfφ : PowerSeries.constantCoeff (PowerSeries.map f φ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ, map_one]
  calc
    PowerSeries.map f (PowerSeries.invOfUnit φ 1)
        = (PowerSeries.map f (PowerSeries.invOfUnit φ 1) * PowerSeries.map f φ) *
            PowerSeries.invOfUnit (PowerSeries.map f φ) 1 := by
          rw [mul_assoc, PowerSeries.mul_invOfUnit _ 1 (by simpa using hfφ), mul_one]
    _ = PowerSeries.invOfUnit (PowerSeries.map f φ) 1 := by
          rw [← map_mul, PowerSeries.invOfUnit_mul φ 1 (by simpa using hφ), map_one, one_mul]

private lemma evalNegHom_eq_subst {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.evalNegHom f = f.subst (-PowerSeries.X) := by
  change PowerSeries.rescale (-1 : R) f = f.subst (-PowerSeries.X)
  rw [PowerSeries.rescale_eq_subst, neg_one_smul]

private lemma bernoulli_poly_zero_left_aux {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R)
    (ha : ∀ k, a k = algebraMap ℚ R (_root_.bernoulli k)) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : R) * a (n - k)) * degenerateDescPochhammer R 0 k) =
      (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  rw [Polynomial.bernoulli_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ha (n - k), degenerateDescPochhammer_zero_left, Polynomial.map_monomial,
    ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_natCast]
  ring

private lemma bernoulli_num_zero_left_aux {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {c : R}
    (hc : c = Polynomial.aeval (0 : R) ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n)) :
    (n.factorial : R) * c = algebraMap ℚ R (_root_.bernoulli n) := by
  rw [hc, map_smul, Algebra.smul_def, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map,
    Polynomial.bernoulli_eval_zero]
  have hq :
      (n.factorial : ℚ) * ((n.factorial : ℚ)⁻¹ * _root_.bernoulli n) = _root_.bernoulli n := by
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  simpa [map_mul, map_natCast] using congrArg (algebraMap ℚ R) hq

end PrivateHelpers

/-! ### Carlitz degenerate Bernoulli numbers and polynomials (`Eq. (2)`) -/

section Carlitz

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Shifted degenerate exponential denominator series
$D_\lambda(X) = \frac{e_\lambda(X) - 1}{X} \in R\llbracket X \rrbracket$. -/
noncomputable def carlitzDenom (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (PowerSeries.degExp lam 1)

/-- Unfolding identity for `carlitzDenom`. -/
theorem carlitzDenom_def (lam : R) :
    carlitzDenom lam =
      PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (PowerSeries.degExp lam 1) := by
  rfl

/-- Coefficient extraction for `carlitzDenom`. -/
@[simp, grind =]
theorem coeff_carlitzDenom (lam : R) (n : ℕ) :
    PowerSeries.coeff n (carlitzDenom lam) = PowerSeries.coeff (n + 1) (PowerSeries.degExp lam 1) :=
  PowerSeries.coeff_mk _ _

/-- Factorization $X \cdot D_\lambda(X) = e_\lambda(X) - 1$ in $R\llbracket X \rrbracket$. -/
theorem X_mul_carlitzDenom (lam : R) :
    PowerSeries.X * carlitzDenom lam = PowerSeries.degExp lam 1 - 1 := by
  ext (_ | n) <;> simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one]

/-- Constant coefficient `constantCoeff (carlitzDenom lam) = 1`. -/
@[simp]
theorem constantCoeff_carlitzDenom (lam : R) :
    PowerSeries.constantCoeff (carlitzDenom lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_carlitzDenom,
    PowerSeries.coeff_degExp, zero_add, Nat.factorial_one]
  simp

/-- `carlitzDenom lam` is a unit in $R\llbracket X \rrbracket$. -/
theorem isUnit_carlitzDenom (lam : R) : IsUnit (carlitzDenom lam) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_carlitzDenom]; exact isUnit_one)

/-- At $\lambda = 0$, `carlitzDenom 0` equals $\frac{e^X - 1}{X}$. -/
theorem carlitzDenom_zero_left :
    carlitzDenom (0 : R) =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) := by
  ext n
  simp [one_div]

/-- Ring homomorphisms preserve `carlitzDenom`. -/
@[simp]
theorem map_carlitzDenom {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    PowerSeries.map f (carlitzDenom lam) = carlitzDenom (f lam) := by
  ext n
  simp [Algebra.smul_def, RingHom.map_rat_algebraMap, RingHom.map_degenerateDescFactorial]

/-- Right inverse identity for `carlitzDenom`. -/
theorem carlitzDenom_mul_invOfUnit (lam : R) :
    carlitzDenom lam * PowerSeries.invOfUnit (carlitzDenom lam) 1 = 1 :=
  PowerSeries.mul_invOfUnit (carlitzDenom lam) 1 (by simp)

/-- Left inverse identity for `carlitzDenom`. -/
theorem invOfUnit_carlitzDenom_mul (lam : R) :
    PowerSeries.invOfUnit (carlitzDenom lam) 1 * carlitzDenom lam = 1 :=
  PowerSeries.invOfUnit_mul (carlitzDenom lam) 1 (by simp)

/-- Ring homomorphisms preserve `PowerSeries.invOfUnit (carlitzDenom lam) 1`. -/
theorem map_invOfUnit_carlitzDenom {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) :
    PowerSeries.map f (PowerSeries.invOfUnit (carlitzDenom lam) 1) =
      PowerSeries.invOfUnit (carlitzDenom (f lam)) 1 := by
  rw [map_invOfUnit_of_constantCoeff_one f (constantCoeff_carlitzDenom lam), map_carlitzDenom]

/-- Cancellation of right multiplication by $e_\lambda(X) - 1$ in $R\llbracket X \rrbracket$. -/
theorem eq_of_mul_degExp_sub_one_eq {lam : R} {F G : R⟦X⟧}
    (h : F * (PowerSeries.degExp lam 1 - 1) = G * (PowerSeries.degExp lam 1 - 1)) : F = G := by
  rw [← X_mul_carlitzDenom, ← mul_assoc, ← mul_assoc] at h
  have hm := congrArg (· * PowerSeries.invOfUnit (carlitzDenom lam) 1) h
  simp only [mul_assoc, carlitzDenom_mul_invOfUnit, mul_one] at hm
  exact PowerSeries.mul_X_pow_cancel (k := 1) (by simpa using hm)

/-- Formal exponential generating series $\frac{X}{e_\lambda(X) - 1} e_\lambda^x(X) =
\sum_{n=0}^{\infty} \beta_n(x \mid \lambda) \frac{X^n}{n!}$ (`Eq. (2)`). -/
noncomputable def carlitzDegBernoulliSeries (lam x : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (carlitzDenom lam) 1 * PowerSeries.degExp lam x

/-- Unfolding identity for `carlitzDegBernoulliSeries`. -/
theorem carlitzDegBernoulliSeries_def (lam x : R) :
    carlitzDegBernoulliSeries lam x =
      PowerSeries.invOfUnit (carlitzDenom lam) 1 * PowerSeries.degExp lam x := by
  rfl

/-- Ring homomorphisms preserve `carlitzDegBernoulliSeries`. -/
@[simp]
theorem map_carlitzDegBernoulliSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam x : R) :
    PowerSeries.map f (carlitzDegBernoulliSeries lam x) =
      carlitzDegBernoulliSeries (f lam) (f x) := by
  simp [carlitzDegBernoulliSeries_def, map_invOfUnit_carlitzDenom]

/-- Defining generating relation
`carlitzDegBernoulliSeries lam x * (degExp lam 1 - 1) = X * degExp lam x`. -/
theorem carlitzDegBernoulliSeries_mul_degExp_sub_one (lam x : R) :
    carlitzDegBernoulliSeries lam x * (PowerSeries.degExp lam 1 - 1) =
      PowerSeries.X * PowerSeries.degExp lam x := by
  rw [carlitzDegBernoulliSeries_def, ← X_mul_carlitzDenom,
    mul_right_comm _ (PowerSeries.degExp lam x), mul_comm PowerSeries.X (carlitzDenom lam),
    ← mul_assoc, invOfUnit_carlitzDenom_mul, one_mul]

/-- At $\lambda = 0$, `carlitzDegBernoulliSeries 0 x` recovers the classical Bernoulli series. -/
theorem carlitzDegBernoulliSeries_zero_left (x : R) :
    carlitzDegBernoulliSeries (0 : R) x =
      PowerSeries.mk fun n ↦
        Polynomial.aeval x ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) := by
  refine eq_of_mul_degExp_sub_one_eq (lam := (0 : R)) ?_
  rw [carlitzDegBernoulliSeries_mul_degExp_sub_one, PowerSeries.degExp_zero_left,
    PowerSeries.degExp_zero_left, PowerSeries.rescale_one, RingHom.id_apply,
    Polynomial.bernoulli_generating_function]

/-- The $n$-th Carlitz degenerate Bernoulli number
$\beta_n(\lambda) = \beta_n(0 \mid \lambda) \in R$. -/
noncomputable def carlitzDegBernoulliNum (lam : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (PowerSeries.invOfUnit (carlitzDenom lam) 1)

/-- Unfolding identity for `carlitzDegBernoulliNum`. -/
theorem carlitzDegBernoulliNum_def (lam : R) (n : ℕ) :
    carlitzDegBernoulliNum lam n =
      (n.factorial : R) * PowerSeries.coeff n (PowerSeries.invOfUnit (carlitzDenom lam) 1) := by
  rfl

/-- Base value $\beta_0(\lambda) = 1$. -/
@[simp, grind =]
theorem carlitzDegBernoulliNum_zero (lam : R) :
    carlitzDegBernoulliNum lam 0 = 1 := by
  rw [carlitzDegBernoulliNum_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit]
  simp

private lemma coeff_invOfUnit_carlitzDenom_one (lam : R) :
    PowerSeries.coeff 1 (PowerSeries.invOfUnit (carlitzDenom lam) 1) =
      algebraMap ℚ R (1 / 2) * (lam - 1) := by
  have hc1 : PowerSeries.coeff 1 (carlitzDenom lam) = algebraMap ℚ R (1 / 2) * (1 - lam) := by
    rw [coeff_carlitzDenom, PowerSeries.coeff_degExp, degenerateDescFactorial_two,
      Algebra.smul_def, one_mul, one_div]
    norm_num
  have h := congrArg (PowerSeries.coeff 1) (invOfUnit_carlitzDenom_mul lam)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit, constantCoeff_carlitzDenom, Units.val_one, inv_one,
    one_mul, mul_one, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte] at h
  rw [hc1] at h
  linear_combination h

/-- First Carlitz degenerate Bernoulli number $\beta_1(\lambda) = \frac{\lambda - 1}{2}$. -/
theorem carlitzDegBernoulliNum_one (lam : R) :
    carlitzDegBernoulliNum lam 1 = algebraMap ℚ R (1 / 2) * (lam - 1) := by
  rw [carlitzDegBernoulliNum_def, coeff_invOfUnit_carlitzDenom_one]
  simp

/-- At $\lambda = 0$, `carlitzDegBernoulliNum 0 n` recovers the classical Bernoulli number $B_n$. -/
theorem carlitzDegBernoulliNum_zero_left (n : ℕ) :
    carlitzDegBernoulliNum (0 : R) n = algebraMap ℚ R (_root_.bernoulli n) := by
  have h0 := congrArg (PowerSeries.coeff n) (carlitzDegBernoulliSeries_zero_left (0 : R))
  rw [carlitzDegBernoulliSeries_def, PowerSeries.degExp_zero_right, mul_one,
    PowerSeries.coeff_mk] at h0
  rw [carlitzDegBernoulliNum_def]
  exact bernoulli_num_zero_left_aux h0

/-- The $n$-th Carlitz degenerate Bernoulli polynomial $\beta_n(X \mid \lambda) \in R[X]$. -/
noncomputable def carlitzDegBernoulli (lam : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : R) * carlitzDegBernoulliNum lam (n - k)) *
      degenerateDescPochhammer R lam k

/-- Unfolding identity for `carlitzDegBernoulli`. -/
theorem carlitzDegBernoulli_def (lam : R) (n : ℕ) :
    carlitzDegBernoulli lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : R) * carlitzDegBernoulliNum lam (n - k)) *
          degenerateDescPochhammer R lam k := by
  rfl

/-- Degree-zero Carlitz degenerate Bernoulli polynomial $\beta_0(X \mid \lambda) = 1$. -/
@[simp, grind =]
theorem carlitzDegBernoulli_zero_right (lam : R) :
    carlitzDegBernoulli lam 0 = 1 := by
  simp [carlitzDegBernoulli_def]

/-- Evaluation $\beta_n(x \mid \lambda)$ of the $n$-th Carlitz degenerate Bernoulli polynomial. -/
noncomputable def carlitzDegBernoulliEval (lam x : R) (n : ℕ) : R :=
  (carlitzDegBernoulli lam n).eval x

/-- Unfolding identity for `carlitzDegBernoulliEval`. -/
theorem carlitzDegBernoulliEval_def (lam x : R) (n : ℕ) :
    carlitzDegBernoulliEval lam x n = (carlitzDegBernoulli lam n).eval x := by
  rfl

/-- Binomial expansion
$\beta_n(x \mid \lambda) = \sum_{k=0}^n \binom{n}{k} \beta_{n - k}(\lambda) (x)_{k, \lambda}$. -/
theorem carlitzDegBernoulliEval_eq_sum (lam x : R) (n : ℕ) :
    carlitzDegBernoulliEval lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * carlitzDegBernoulliNum lam (n - k) *
          degenerateDescFactorial lam x k := by
  simp [carlitzDegBernoulliEval_def, carlitzDegBernoulli_def, Polynomial.eval_finsetSum, mul_assoc]

/-- Coefficient extraction $\beta_n(x \mid \lambda) = n!\, [X^n]
\left(\frac{X}{e_\lambda(X) - 1} e_\lambda^x(X)\right)$. -/
theorem carlitzDegBernoulliEval_eq_factorial_mul_coeff (lam x : R) (n : ℕ) :
    carlitzDegBernoulliEval lam x n =
      (n.factorial : R) * PowerSeries.coeff n (carlitzDegBernoulliSeries lam x) := by
  rw [carlitzDegBernoulliSeries_def, factorial_mul_coeff_mul_degExp,
    carlitzDegBernoulliEval_eq_sum]
  rfl

/-- Power-series coefficient formula $[X^n] \mathrm{carlitzDegBernoulliSeries}(\lambda, x)
= \frac{1}{n!} \beta_n(x \mid \lambda)$. -/
theorem coeff_carlitzDegBernoulliSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (carlitzDegBernoulliSeries lam x) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * carlitzDegBernoulliEval lam x n := by
  rw [carlitzDegBernoulliEval_eq_factorial_mul_coeff, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Evaluation at $x = 0$: $\beta_n(0 \mid \lambda) = \beta_n(\lambda)$. -/
@[simp, grind =]
theorem carlitzDegBernoulliEval_zero (lam : R) (n : ℕ) :
    carlitzDegBernoulliEval lam 0 n = carlitzDegBernoulliNum lam n := by
  rw [carlitzDegBernoulliEval_eq_sum, appell_eval_zero]

/-- Degree-zero evaluation $\beta_0(x \mid \lambda) = 1$. -/
@[simp, grind =]
theorem carlitzDegBernoulliEval_zero_right (lam x : R) :
    carlitzDegBernoulliEval lam x 0 = 1 := by
  simp [carlitzDegBernoulliEval_def]

/-- At $\lambda = 0$, `carlitzDegBernoulli 0 n` recovers the classical Bernoulli polynomial. -/
theorem carlitzDegBernoulli_zero_left (n : ℕ) :
    carlitzDegBernoulli (0 : R) n = (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  rw [carlitzDegBernoulli_def]
  exact bernoulli_poly_zero_left_aux (carlitzDegBernoulliNum 0) carlitzDegBernoulliNum_zero_left n

/-- At $\lambda = 0$, `carlitzDegBernoulliEval 0 x n` equals
`Polynomial.aeval x (Polynomial.bernoulli n)`. -/
theorem carlitzDegBernoulliEval_zero_left (x : R) (n : ℕ) :
    carlitzDegBernoulliEval (0 : R) x n = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [carlitzDegBernoulliEval_def, carlitzDegBernoulli_zero_left, Polynomial.eval_map_algebraMap]

/-- Ring homomorphisms preserve `carlitzDegBernoulliNum`. -/
theorem map_carlitzDegBernoulliNum {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) :
    f (carlitzDegBernoulliNum lam n) = carlitzDegBernoulliNum (f lam) n := by
  rw [carlitzDegBernoulliNum_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    map_invOfUnit_carlitzDenom, ← carlitzDegBernoulliNum_def]

/-- Ring homomorphisms preserve `carlitzDegBernoulli`. -/
theorem map_carlitzDegBernoulli {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (n : ℕ) :
    (carlitzDegBernoulli lam n).map f = carlitzDegBernoulli (f lam) n := by
  rw [carlitzDegBernoulli_def, carlitzDegBernoulli_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, map_mul, map_natCast,
    map_carlitzDegBernoulliNum, map_degenerateDescPochhammer]

/-- Ring homomorphisms preserve `carlitzDegBernoulliEval`. -/
theorem map_carlitzDegBernoulliEval {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam x : R) (n : ℕ) :
    f (carlitzDegBernoulliEval lam x n) = carlitzDegBernoulliEval (f lam) (f x) n := by
  simp [carlitzDegBernoulliEval_eq_sum, map_sum, map_carlitzDegBernoulliNum,
    RingHom.map_degenerateDescFactorial]

end Carlitz

/-! ### Fully degenerate Bernoulli numbers and polynomials (`Eq. (3)`) -/

section FullyDegenerate

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series $\frac{\log(1 + \lambda X)}{\lambda (e_\lambda(X) - 1)}
e_\lambda^x(X) = \sum_{n=0}^{\infty} \beta_{n, \lambda}(x) \frac{X^n}{n!}$ (`Eq. (3)`). -/
noncomputable def fullyDegBernoulliSeries (lam x : R) : R⟦X⟧ :=
  PowerSeries.rescale lam (PowerSeries.daehee R) *
    PowerSeries.invOfUnit (carlitzDenom lam) 1 * PowerSeries.degExp lam x

/-- Unfolding identity for `fullyDegBernoulliSeries`. -/
theorem fullyDegBernoulliSeries_def (lam x : R) :
    fullyDegBernoulliSeries lam x =
      PowerSeries.rescale lam (PowerSeries.daehee R) *
        PowerSeries.invOfUnit (carlitzDenom lam) 1 * PowerSeries.degExp lam x := by
  rfl

/-- Appell factorization
`fullyDegBernoulliSeries lam x = fullyDegBernoulliSeries lam 0 * degExp lam x`. -/
theorem fullyDegBernoulliSeries_eq_zero_mul (lam x : R) :
    fullyDegBernoulliSeries lam x = fullyDegBernoulliSeries lam 0 * PowerSeries.degExp lam x := by
  rw [fullyDegBernoulliSeries_def, fullyDegBernoulliSeries_def, PowerSeries.degExp_zero_right,
    mul_one]

/-- Factorization through the Daehee and Carlitz generating series. -/
theorem fullyDegBernoulliSeries_eq_daehee_mul_carlitz (lam x : R) :
    fullyDegBernoulliSeries lam x =
      PowerSeries.rescale lam (PowerSeries.daehee R) * carlitzDegBernoulliSeries lam x := by
  rw [fullyDegBernoulliSeries_def, carlitzDegBernoulliSeries_def, mul_assoc]

/-- Defining relation
`fullyDegBernoulliSeries lam x * (degExp lam 1 - 1) = degLog lam * degExp lam x`. -/
theorem fullyDegBernoulliSeries_mul_degExp_sub_one (lam x : R) :
    fullyDegBernoulliSeries lam x * (PowerSeries.degExp lam 1 - 1) =
      PowerSeries.degLog lam * PowerSeries.degExp lam x := by
  rw [fullyDegBernoulliSeries_eq_daehee_mul_carlitz, mul_assoc,
    carlitzDegBernoulliSeries_mul_degExp_sub_one, PowerSeries.degLog_def]
  ring

/-- Scaled relation
`C lam * (fullyDegBernoulliSeries lam x * (degExp lam 1 - 1))`
`= rescale lam (log R) * degExp lam x`. -/
theorem C_mul_fullyDegBernoulliSeries_mul_degExp_sub_one (lam x : R) :
    PowerSeries.C lam * (fullyDegBernoulliSeries lam x * (PowerSeries.degExp lam 1 - 1)) =
      PowerSeries.rescale lam (PowerSeries.log R) * PowerSeries.degExp lam x := by
  rw [fullyDegBernoulliSeries_mul_degExp_sub_one, ← mul_assoc, PowerSeries.C_mul_degLog]

/-- At $\lambda = 0$, `fullyDegBernoulliSeries 0 x` recovers the classical Bernoulli series. -/
theorem fullyDegBernoulliSeries_zero_left (x : R) :
    fullyDegBernoulliSeries (0 : R) x =
      PowerSeries.mk fun n ↦
        Polynomial.aeval x ((1 / (n.factorial : ℚ)) • Polynomial.bernoulli n) := by
  rw [fullyDegBernoulliSeries_eq_daehee_mul_carlitz, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_daehee, map_one, one_mul, carlitzDegBernoulliSeries_zero_left]

/-- Ring homomorphisms preserve `fullyDegBernoulliSeries`. -/
@[simp]
theorem map_fullyDegBernoulliSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam x : R) :
    PowerSeries.map f (fullyDegBernoulliSeries lam x) = fullyDegBernoulliSeries (f lam) (f x) := by
  rw [fullyDegBernoulliSeries_eq_daehee_mul_carlitz, map_mul, ← PowerSeries.rescale_map,
    PowerSeries.map_daehee, map_carlitzDegBernoulliSeries,
    ← fullyDegBernoulliSeries_eq_daehee_mul_carlitz]

/-- The $n$-th fully degenerate Bernoulli number
$\beta_{n, \lambda} = \beta_{n, \lambda}(0) \in R$. -/
noncomputable def fullyDegBernoulliNum (lam : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (fullyDegBernoulliSeries lam 0)

/-- Unfolding identity for `fullyDegBernoulliNum`. -/
theorem fullyDegBernoulliNum_def (lam : R) (n : ℕ) :
    fullyDegBernoulliNum lam n =
      (n.factorial : R) * PowerSeries.coeff n (fullyDegBernoulliSeries lam 0) := by
  rfl

private lemma coeff_rescale_daehee (lam : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale lam (PowerSeries.daehee R)) =
      lam ^ n * algebraMap ℚ R ((-1 : ℚ) ^ n / (n + 1 : ℚ)) := by
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_daehee, daeheeNumber_div_factorial]

/-- Base value $\beta_{0, \lambda} = 1$. -/
@[simp, grind =]
theorem fullyDegBernoulliNum_zero (lam : R) : fullyDegBernoulliNum lam 0 = 1 := by
  rw [fullyDegBernoulliNum_def, fullyDegBernoulliSeries_def, PowerSeries.degExp_zero_right,
    mul_one, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    coeff_rescale_daehee, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit]
  simp

/-- First fully degenerate Bernoulli number $\beta_{1, \lambda} = -\frac{1}{2}$. -/
theorem fullyDegBernoulliNum_one (lam : R) :
    fullyDegBernoulliNum lam 1 = algebraMap ℚ R (-1 / 2) := by
  rw [fullyDegBernoulliNum_def, fullyDegBernoulliSeries_def, PowerSeries.degExp_zero_right,
    mul_one, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_invOfUnit, Units.val_one, inv_one, mul_one, Nat.factorial_one,
    Nat.cast_one, one_mul, coeff_rescale_daehee, pow_zero, pow_one, Nat.cast_zero, zero_add,
    div_one, map_one, coeff_invOfUnit_carlitzDenom_one]
  rw [show algebraMap ℚ R ((-1 : ℚ) / (1 + 1 : ℚ)) = -algebraMap ℚ R (1 / 2) by
      rw [← map_neg]; congr 1; norm_num,
    show algebraMap ℚ R (-1 / 2) = -algebraMap ℚ R (1 / 2) by
      rw [← map_neg]; congr 1; norm_num]
  ring

/-- The $n$-th fully degenerate Bernoulli polynomial $\beta_{n, \lambda}(X) \in R[X]$. -/
noncomputable def fullyDegBernoulli (lam : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose k : R) * fullyDegBernoulliNum lam (n - k)) *
      degenerateDescPochhammer R lam k

/-- Unfolding identity for `fullyDegBernoulli`. -/
theorem fullyDegBernoulli_def (lam : R) (n : ℕ) :
    fullyDegBernoulli lam n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose k : R) * fullyDegBernoulliNum lam (n - k)) *
          degenerateDescPochhammer R lam k := by
  rfl

/-- Degree-zero fully degenerate Bernoulli polynomial $\beta_{0, \lambda}(X) = 1$. -/
@[simp, grind =]
theorem fullyDegBernoulli_zero_right (lam : R) :
    fullyDegBernoulli lam 0 = 1 := by
  simp [fullyDegBernoulli_def]

/-- Evaluation $\beta_{n, \lambda}(x)$ of the $n$-th fully degenerate Bernoulli polynomial. -/
noncomputable def fullyDegBernoulliEval (lam x : R) (n : ℕ) : R :=
  (fullyDegBernoulli lam n).eval x

/-- Unfolding identity for `fullyDegBernoulliEval`. -/
theorem fullyDegBernoulliEval_def (lam x : R) (n : ℕ) :
    fullyDegBernoulliEval lam x n = (fullyDegBernoulli lam n).eval x := by
  rfl

/-- Binomial expansion
$\beta_{n, \lambda}(x) = \sum_{k=0}^n \binom{n}{k} \beta_{n - k, \lambda} (x)_{k, \lambda}$. -/
theorem fullyDegBernoulliEval_eq_sum (lam x : R) (n : ℕ) :
    fullyDegBernoulliEval lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * fullyDegBernoulliNum lam (n - k) * degenerateDescFactorial lam x k := by
  simp [fullyDegBernoulliEval_def, fullyDegBernoulli_def, Polynomial.eval_finsetSum, mul_assoc]

/-- Coefficient extraction $\beta_{n, \lambda}(x) = n!\, [X^n]
\left(\frac{\log(1 + \lambda X)}{\lambda(e_\lambda(X) - 1)} e_\lambda^x(X)\right)$. -/
theorem fullyDegBernoulliEval_eq_factorial_mul_coeff (lam x : R) (n : ℕ) :
    fullyDegBernoulliEval lam x n =
      (n.factorial : R) * PowerSeries.coeff n (fullyDegBernoulliSeries lam x) := by
  rw [fullyDegBernoulliSeries_eq_zero_mul, factorial_mul_coeff_mul_degExp,
    fullyDegBernoulliEval_eq_sum]
  rfl

/-- Power-series coefficient formula $[X^n] \mathrm{fullyDegBernoulliSeries}(\lambda, x)
= \frac{1}{n!} \beta_{n, \lambda}(x)$. -/
theorem coeff_fullyDegBernoulliSeries (lam x : R) (n : ℕ) :
    PowerSeries.coeff n (fullyDegBernoulliSeries lam x) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * fullyDegBernoulliEval lam x n := by
  rw [fullyDegBernoulliEval_eq_factorial_mul_coeff, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Evaluation at $x = 0$: $\beta_{n, \lambda}(0) = \beta_{n, \lambda}$. -/
@[simp, grind =]
theorem fullyDegBernoulliEval_zero (lam : R) (n : ℕ) :
    fullyDegBernoulliEval lam 0 n = fullyDegBernoulliNum lam n := by
  rw [fullyDegBernoulliEval_eq_sum, appell_eval_zero]

/-- Degree-zero evaluation $\beta_{0, \lambda}(x) = 1$. -/
@[simp, grind =]
theorem fullyDegBernoulliEval_zero_right (lam x : R) :
    fullyDegBernoulliEval lam x 0 = 1 := by
  simp [fullyDegBernoulliEval_def]

/-- At $\lambda = 0$, `fullyDegBernoulliNum 0 n` recovers the classical Bernoulli number $B_n$. -/
theorem fullyDegBernoulliNum_zero_left (n : ℕ) :
    fullyDegBernoulliNum (0 : R) n = algebraMap ℚ R (_root_.bernoulli n) := by
  rw [fullyDegBernoulliNum_def, fullyDegBernoulliSeries_zero_left, PowerSeries.coeff_mk]
  exact bernoulli_num_zero_left_aux rfl

/-- At $\lambda = 0$, `fullyDegBernoulli 0 n` recovers the classical Bernoulli polynomial. -/
theorem fullyDegBernoulli_zero_left (n : ℕ) :
    fullyDegBernoulli (0 : R) n = (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  rw [fullyDegBernoulli_def]
  exact bernoulli_poly_zero_left_aux (fullyDegBernoulliNum 0) fullyDegBernoulliNum_zero_left n

/-- At $\lambda = 0$, `fullyDegBernoulliEval 0 x n` equals
`Polynomial.aeval x (Polynomial.bernoulli n)`. -/
theorem fullyDegBernoulliEval_zero_left (x : R) (n : ℕ) :
    fullyDegBernoulliEval (0 : R) x n = Polynomial.aeval x (Polynomial.bernoulli n) := by
  rw [fullyDegBernoulliEval_def, fullyDegBernoulli_zero_left, Polynomial.eval_map_algebraMap]

/-- Ring homomorphisms preserve `fullyDegBernoulliNum`. -/
theorem map_fullyDegBernoulliNum {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) :
    f (fullyDegBernoulliNum lam n) = fullyDegBernoulliNum (f lam) n := by
  rw [fullyDegBernoulliNum_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    map_fullyDegBernoulliSeries, map_zero, ← fullyDegBernoulliNum_def]

/-- Ring homomorphisms preserve `fullyDegBernoulli`. -/
theorem map_fullyDegBernoulli {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (n : ℕ) :
    (fullyDegBernoulli lam n).map f = fullyDegBernoulli (f lam) n := by
  rw [fullyDegBernoulli_def, fullyDegBernoulli_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, map_mul, map_natCast,
    map_fullyDegBernoulliNum, map_degenerateDescPochhammer]

/-- Ring homomorphisms preserve `fullyDegBernoulliEval`. -/
theorem map_fullyDegBernoulliEval {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam x : R) (n : ℕ) :
    f (fullyDegBernoulliEval lam x n) = fullyDegBernoulliEval (f lam) (f x) n := by
  simp [fullyDegBernoulliEval_eq_sum, map_sum, map_fullyDegBernoulliNum,
    RingHom.map_degenerateDescFactorial]

end FullyDegenerate

/-! ### Degenerate inverse logarithm, polylogarithm, and poly-Bernoulli (`Eqs. (40)–(45)`) -/

section DegInvLogCoeff

variable {R : Type*} [CommRing R]

/-- Polynomial coefficient $\lambda^{n - 1} (1)_{n, 1/\lambda}
= \prod_{j=0}^{n-2} (\lambda - (j + 1))$ for $n \ge 1$ (and $0$ at $n = 0$). -/
def degInvLogCoeff (lam : R) (n : ℕ) : R :=
  if n = 0 then 0 else ∏ j ∈ Finset.range (n - 1), (lam - ((j + 1 : ℕ) : R))

/-- Unfolding identity for `degInvLogCoeff`. -/
theorem degInvLogCoeff_def (lam : R) (n : ℕ) :
    degInvLogCoeff lam n =
      if n = 0 then 0 else ∏ j ∈ Finset.range (n - 1), (lam - ((j + 1 : ℕ) : R)) := by
  rfl

/-- Base value at $n = 0$. -/
@[simp, grind =]
theorem degInvLogCoeff_zero (lam : R) : degInvLogCoeff lam 0 = 0 := by
  simp [degInvLogCoeff_def]

/-- Base value at $n = 1$. -/
@[simp, grind =]
theorem degInvLogCoeff_one (lam : R) : degInvLogCoeff lam 1 = 1 := by
  simp [degInvLogCoeff_def]

/-- Value at $n = 2$: $\lambda - 1$. -/
theorem degInvLogCoeff_two (lam : R) :
    degInvLogCoeff lam 2 = lam - 1 := by
  simp [degInvLogCoeff_def]

/-- Step recurrence `degInvLogCoeff lam (n + 2) = degInvLogCoeff lam (n + 1) * (lam - (n + 1))`. -/
theorem degInvLogCoeff_succ_succ (lam : R) (n : ℕ) :
    degInvLogCoeff lam (n + 2) = degInvLogCoeff lam (n + 1) * (lam - ((n + 1 : ℕ) : R)) := by
  simp [degInvLogCoeff_def, Finset.prod_range_succ]

/-- Evaluation at $\lambda = 0$: $(-1)^{n - 1} (n - 1)!$ for $n \ge 1$. -/
theorem degInvLogCoeff_zero_left (n : ℕ) :
    degInvLogCoeff (0 : R) n =
      if n = 0 then 0 else (-1 : R) ^ (n - 1) * ((n - 1).factorial : R) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [degInvLogCoeff_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_sub]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ]
      push_cast
      ring

/-- Ring homomorphisms preserve `degInvLogCoeff`. -/
theorem map_degInvLogCoeff {S : Type*} [CommRing S] (f : R →+* S) (lam : R) (n : ℕ) :
    f (degInvLogCoeff lam n) = degInvLogCoeff (f lam) n := by
  cases n with
  | zero => simp
  | succ n => simp [degInvLogCoeff_def, map_prod]

private lemma degInvLogCoeff_eq_pow_mul_degenerateDescFactorial_unit (u : Rˣ) {n : ℕ}
    (hn : 1 ≤ n) :
    degInvLogCoeff (u : R) n =
      (u : R) ^ (n - 1) * degenerateDescFactorial ((u⁻¹ : Rˣ) : R) 1 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, degInvLogCoeff_def, ite_eq_right (Nat.succ_ne_zero m),
    degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero,
    mul_one]
  rw [show (u : R) ^ m = ∏ _j ∈ Finset.range m, (u : R) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [mul_sub, mul_one, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- Unit-parameter formula `degInvLogCoeff lam n = lam ^ (n - 1) * (1)_{n, Ring.inverse lam}`. -/
theorem degInvLogCoeff_eq_pow_mul_degenerateDescFactorial_of_isUnit {lam : R} (hlam : IsUnit lam)
    {n : ℕ} (hn : 1 ≤ n) :
    degInvLogCoeff lam n = lam ^ (n - 1) * degenerateDescFactorial (Ring.inverse lam) 1 n := by
  obtain ⟨u, rfl⟩ := hlam
  rw [Ring.inverse_unit]
  exact degInvLogCoeff_eq_pow_mul_degenerateDescFactorial_unit u hn

/-- Over a field $K$, for $\lambda \ne 0$ and $n \ge 1$,
$\mathrm{degInvLogCoeff}_\lambda(n) = \lambda^{n - 1} (1)_{n, 1/\lambda}$. -/
theorem degInvLogCoeff_eq_pow_mul_degenerateDescFactorial {K : Type*} [Field K] {lam : K}
    (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    degInvLogCoeff lam n = lam ^ (n - 1) * degenerateDescFactorial lam⁻¹ 1 n := by
  simpa using degInvLogCoeff_eq_pow_mul_degenerateDescFactorial_unit (Units.mk0 lam hlam) hn

end DegInvLogCoeff

section DegPolyBernoulli

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Degenerate compositional-inverse logarithm series
$\log_\lambda(1 + X) = \sum_{n=1}^{\infty} \frac{\lambda^{n-1} (1)_{n, 1/\lambda}}{n!} X^n$
(`Eq. (41)`). -/
noncomputable def degInvLogSeries (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degInvLogCoeff lam n

/-- Unfolding identity for `degInvLogSeries`. -/
theorem degInvLogSeries_def (lam : R) :
    degInvLogSeries lam =
      PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degInvLogCoeff lam n := by
  rfl

/-- Coefficient extraction for `degInvLogSeries`. -/
@[simp, grind =]
theorem coeff_degInvLogSeries (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degInvLogSeries lam) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degInvLogCoeff lam n :=
  PowerSeries.coeff_mk _ _

/-- Constant coefficient of `degInvLogSeries` vanishes. -/
@[simp]
theorem constantCoeff_degInvLogSeries (lam : R) :
    PowerSeries.constantCoeff (degInvLogSeries lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degInvLogSeries,
    degInvLogCoeff_zero, mul_zero]

/-- Linear coefficient of `degInvLogSeries` is `1`. -/
theorem coeff_one_degInvLogSeries (lam : R) :
    PowerSeries.coeff 1 (degInvLogSeries lam) = 1 := by
  simp [coeff_degInvLogSeries]

/-- Substitutability of `degInvLogSeries lam`. -/
theorem hasSubst_degInvLogSeries (lam : R) : PowerSeries.HasSubst (degInvLogSeries lam) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_degInvLogSeries lam)

/-- Ring homomorphisms preserve `degInvLogSeries`. -/
@[simp]
theorem map_degInvLogSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    PowerSeries.map f (degInvLogSeries lam) = degInvLogSeries (f lam) := by
  ext n
  simp [RingHom.map_rat_algebraMap, map_degInvLogCoeff]

/-- At $\lambda = 0$, `degInvLogSeries 0` recovers `PowerSeries.log R`. -/
theorem degInvLogSeries_zero_left : degInvLogSeries (0 : R) = PowerSeries.log R := by
  ext (_ | n)
  · simp
  · simp only [coeff_degInvLogSeries, degInvLogCoeff_zero_left, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel, PowerSeries.coeff_log]
    rw [show (-1 : R) ^ n = algebraMap ℚ R ((-1 : ℚ) ^ (n + 1 + 1)) by
        rw [map_pow, map_neg, map_one, add_assoc, pow_add]; norm_num,
      show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp, ← mul_assoc,
      mul_comm (algebraMap ℚ R (1 / _)), ← map_mul, ← map_mul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- Differential equation $(1 + X) (\log_\lambda(1 + X))' = 1 + \lambda \log_\lambda(1 + X)$. -/
theorem one_add_X_mul_derivative_degInvLogSeries (lam : R) :
    (1 + PowerSeries.X) * PowerSeries.derivative (degInvLogSeries lam) =
      1 + PowerSeries.C lam * degInvLogSeries lam := by
  ext (_ | n)
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      PowerSeries.coeff_derivative]
    simp
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n), zero_add, PowerSeries.coeff_C_mul,
      coeff_degInvLogSeries, coeff_degInvLogSeries, degInvLogCoeff_succ_succ]
    have hfac := algebraMap_inv_factorial_succ_mul_succ (R := R) (n + 1)
    push_cast at hfac ⊢
    linear_combination (degInvLogCoeff lam (n + 1) * (lam - ((n : R) + 1))) * hfac

/-- Differential equation $(1 + \lambda X) e_\lambda'(X) = e_\lambda(X)$. -/
theorem one_add_C_mul_X_mul_derivative_degExp (lam : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative (PowerSeries.degExp lam 1) =
      PowerSeries.degExp lam 1 := by
  ext (_ | n)
  · rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_derivative]
    simp [PowerSeries.coeff_degExp]
  · rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_degExp, PowerSeries.coeff_degExp, degenerateDescFactorial_succ,
      Algebra.smul_def, Algebra.smul_def]
    have hfac1 :
        algebraMap ℚ R ((n + 2).factorial : ℚ)⁻¹ * ((n : R) + 1 + 1) =
          algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ := by
      simpa [one_div, Nat.cast_add, Nat.cast_one] using
        algebraMap_inv_factorial_succ_mul_succ (R := R) (n + 1)
    push_cast at hfac1 ⊢
    linear_combination (degenerateDescFactorial lam 1 (n + 1) * (1 - ((n : R) + 1) * lam)) * hfac1

/-- Eq. `(41)` right inverse: $e_\lambda(\log_\lambda(1 + X)) = 1 + X$. -/
theorem subst_degExp_degInvLogSeries (lam : R) :
    (PowerSeries.degExp lam 1).subst (degInvLogSeries lam) = 1 + PowerSeries.X := by
  have : HasUniqueDiv R := .of_module_rat R
  have hsub := hasSubst_degInvLogSeries lam
  have hode := congrArg (PowerSeries.subst (degInvLogSeries lam))
    (one_add_C_mul_X_mul_derivative_degExp lam)
  rw [PowerSeries.subst_mul hsub, PowerSeries.subst_add hsub,
    ← PowerSeries.coe_substAlgHom hsub, map_one, PowerSeries.coe_substAlgHom hsub,
    PowerSeries.subst_mul hsub, PowerSeries.subst_C, PowerSeries.subst_X hsub] at hode
  have hderiv :
      PowerSeries.derivative ((PowerSeries.degExp lam 1).subst (degInvLogSeries lam)) *
        (1 + PowerSeries.X) = (PowerSeries.degExp lam 1).subst (degInvLogSeries lam) := by
    rw [PowerSeries.derivative_subst hsub, mul_assoc, mul_comm (PowerSeries.derivative _),
      one_add_X_mul_derivative_degInvLogSeries, mul_comm]
    exact hode
  have hconst :
      PowerSeries.constantCoeff ((PowerSeries.degExp lam 1).subst (degInvLogSeries lam)) = 1 := by
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (constantCoeff_degInvLogSeries lam),
      PowerSeries.constantCoeff_degExp, map_one]
  simpa [hconst] using PowerSeries.eq_of_derivative_mul_one_add_X_eq_self hderiv

/-- Eq. `(41)` left inverse: $\log_\lambda(e_\lambda(X)) = X$. -/
theorem subst_degInvLogSeries_degExp_sub_one (lam : R) :
    (degInvLogSeries lam).subst (PowerSeries.degExp lam 1 - 1) = PowerSeries.X := by
  apply PowerSeries.subst_eq_X_of_subst_eq_X (P := PowerSeries.degExp lam 1 - 1)
  · simp
  · simp [PowerSeries.coeff_degExp]
  · exact hasSubst_degInvLogSeries lam
  · have hsub := hasSubst_degInvLogSeries lam
    rw [PowerSeries.subst_sub hsub, subst_degExp_degInvLogSeries,
      ← PowerSeries.coe_substAlgHom hsub, map_one, add_sub_cancel_left]

/-- Identification of `degInvLogSeries lam` with `PowerSeries.substInvOfIsUnit`. -/
theorem degInvLogSeries_eq_substInvOfIsUnit (lam : R) :
    degInvLogSeries lam =
      (PowerSeries.degExp lam 1 - 1).substInvOfIsUnit
        (by simp [PowerSeries.coeff_degExp] :
          IsUnit (PowerSeries.coeff 1 (PowerSeries.degExp lam 1 - 1))) :=
  PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X (PowerSeries.degExp lam 1 - 1)
    (by simp) (by simp [PowerSeries.coeff_degExp]) (hasSubst_degInvLogSeries lam) (by
      have hsub := hasSubst_degInvLogSeries lam
      rw [PowerSeries.subst_sub hsub, subst_degExp_degInvLogSeries,
        ← PowerSeries.coe_substAlgHom hsub, map_one, add_sub_cancel_left])

/-- Substitution equivalence for `degExp lam 1 - 1` and `degInvLogSeries lam`. -/
theorem subst_degExp_sub_one_eq_iff (lam : R) {f g : R⟦X⟧} :
    f.subst (PowerSeries.degExp lam 1 - 1) = g ↔ f = g.subst (degInvLogSeries lam) := by
  have hiff := PowerSeries.subst_eq_iff_eq_subst_substInvOfIsUnit
    (P := PowerSeries.degExp lam 1 - 1) (by simp)
    (by simp [PowerSeries.coeff_degExp]) (f := f) (g := g)
  rwa [← degInvLogSeries_eq_substInvOfIsUnit lam] at hiff

/-- Symmetric substitution equivalence for `degInvLogSeries lam`. -/
theorem subst_degInvLogSeries_eq_iff (lam : R) {f g : R⟦X⟧} :
    f.subst (degInvLogSeries lam) = g ↔ f = g.subst (PowerSeries.degExp lam 1 - 1) := by
  simpa [eq_comm] using (subst_degExp_sub_one_eq_iff lam (f := g) (g := f)).symm

/-- Degenerate polylogarithm formal power series of index $k \in \mathbb{Z}$ (`Eq. (40)`):
$\mathrm{Li}_{k, \lambda}(X) =
\sum_{n=1}^{\infty} \frac{(-\lambda)^{n - 1} (1)_{n, 1/\lambda}}{(n - 1)!\, n^k} X^n$. -/
noncomputable def degPolylogSeries (lam : R) (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else (-1 : R) ^ (n - 1) * degInvLogCoeff lam n *
      algebraMap ℚ R (1 / (((n - 1).factorial : ℚ) * (n : ℚ) ^ k))

/-- Unfolding identity for `degPolylogSeries`. -/
theorem degPolylogSeries_def (lam : R) (k : ℤ) :
    degPolylogSeries lam k =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else (-1 : R) ^ (n - 1) * degInvLogCoeff lam n *
          algebraMap ℚ R (1 / (((n - 1).factorial : ℚ) * (n : ℚ) ^ k)) := by
  rfl

/-- Constant coefficient of `degPolylogSeries` vanishes. -/
@[simp, grind =]
theorem coeff_degPolylogSeries_zero (lam : R) (k : ℤ) :
    PowerSeries.coeff 0 (degPolylogSeries lam k) = 0 := by
  simp [degPolylogSeries_def]

/-- Positive-index coefficient of `degPolylogSeries`. -/
@[simp, grind =]
theorem coeff_degPolylogSeries_succ (lam : R) (k : ℤ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (degPolylogSeries lam k) =
      (-1 : R) ^ n * degInvLogCoeff lam (n + 1) *
        algebraMap ℚ R (1 / ((n.factorial : ℚ) * ((n + 1 : ℕ) : ℚ) ^ k)) := by
  simp [degPolylogSeries_def]

/-- Constant term of `degPolylogSeries` is `0`. -/
@[simp]
theorem constantCoeff_degPolylogSeries (lam : R) (k : ℤ) :
    PowerSeries.constantCoeff (degPolylogSeries lam k) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degPolylogSeries_zero]

/-- Ring homomorphisms preserve `degPolylogSeries`. -/
@[simp]
theorem map_degPolylogSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (k : ℤ) :
    PowerSeries.map f (degPolylogSeries lam k) = degPolylogSeries (f lam) k := by
  ext (_ | n) <;> simp [RingHom.map_rat_algebraMap, map_degInvLogCoeff]

/-- Unit-parameter coefficient formula for `degPolylogSeries`. -/
theorem coeff_degPolylogSeries_of_isUnit {lam : R} (hlam : IsUnit lam) (k : ℤ) {n : ℕ}
    (hn : n ≠ 0) :
    PowerSeries.coeff n (degPolylogSeries lam k) =
      (-lam) ^ (n - 1) * degenerateDescFactorial (Ring.inverse lam) 1 n *
        algebraMap ℚ R (1 / (((n - 1).factorial : ℚ) * (n : ℚ) ^ k)) := by
  rw [degPolylogSeries_def, PowerSeries.coeff_mk, ite_eq_right hn,
    degInvLogCoeff_eq_pow_mul_degenerateDescFactorial_of_isUnit hlam (Nat.pos_of_ne_zero hn),
    ← mul_assoc, neg_eq_neg_one_mul lam, mul_pow, mul_assoc]

/-- Literal `Eq. (40)` coefficient formula for `degPolylogSeries` over a field $K$. -/
theorem coeff_degPolylogSeries_of_ne_zero {K : Type*} [Field K] [Algebra ℚ K] {lam : K}
    (hlam : lam ≠ 0) (k : ℤ) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (degPolylogSeries lam k) =
      (-lam) ^ (n - 1) * degenerateDescFactorial lam⁻¹ 1 n /
        (((n - 1).factorial : K) * (n : K) ^ k) := by
  have hc := coeff_degPolylogSeries_of_isUnit (R := K) (Ne.isUnit hlam) k hn
  rw [Ring.inverse_eq_inv', map_div₀, map_one, map_mul, map_natCast, map_zpow₀,
    map_natCast, div_eq_mul_inv, one_mul, ← div_eq_mul_inv] at hc
  exact hc

/-- Eq. `(42)`: $\mathrm{Li}_{1, \lambda}(X) = -\log_\lambda(1 - X)$. -/
theorem degPolylogSeries_one (lam : R) :
    degPolylogSeries lam 1 = -PowerSeries.evalNegHom (degInvLogSeries lam) := by
  ext (_ | n)
  · rw [coeff_degPolylogSeries_zero, map_neg, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
      pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_degInvLogSeries, neg_zero]
  · rw [coeff_degPolylogSeries_succ, map_neg, PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
      coeff_degInvLogSeries, zpow_one,
      show (-1 : R) ^ (n + 1) = -((-1 : R) ^ n) by rw [pow_succ]; ring,
      show (1 / ((n.factorial : ℚ) * ((n + 1 : ℕ) : ℚ))) = 1 / ((n + 1).factorial : ℚ) by
        rw [Nat.factorial_succ]; push_cast; ring]
    ring

/-- Shifted degenerate polylogarithm
$\frac{\mathrm{Li}_{k, \lambda}(X)}{X} \in R\llbracket X \rrbracket$. -/
noncomputable def degPolylogDivX (lam : R) (k : ℤ) : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ PowerSeries.coeff (m + 1) (degPolylogSeries lam k)

/-- Unfolding identity for `degPolylogDivX`. -/
theorem degPolylogDivX_def (lam : R) (k : ℤ) :
    degPolylogDivX lam k =
      PowerSeries.mk fun m ↦ PowerSeries.coeff (m + 1) (degPolylogSeries lam k) := by
  rfl

/-- Coefficient extraction for `degPolylogDivX`. -/
@[simp, grind =]
theorem coeff_degPolylogDivX (lam : R) (k : ℤ) (m : ℕ) :
    PowerSeries.coeff m (degPolylogDivX lam k) =
      PowerSeries.coeff (m + 1) (degPolylogSeries lam k) :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `degPolylogDivX` is `1`. -/
@[simp]
theorem constantCoeff_degPolylogDivX (lam : R) (k : ℤ) :
    PowerSeries.constantCoeff (degPolylogDivX lam k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_degPolylogDivX, zero_add,
    coeff_degPolylogSeries_succ]
  simp

/-- Factorization $X \cdot \frac{\mathrm{Li}_{k, \lambda}(X)}{X} = \mathrm{Li}_{k, \lambda}(X)$. -/
theorem X_mul_degPolylogDivX (lam : R) (k : ℤ) :
    PowerSeries.X * degPolylogDivX lam k = degPolylogSeries lam k := by
  ext (_ | n) <;> simp [PowerSeries.coeff_succ_X_mul]

/-- Ring homomorphisms preserve `degPolylogDivX`. -/
@[simp]
theorem map_degPolylogDivX {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (k : ℤ) :
    PowerSeries.map f (degPolylogDivX lam k) = degPolylogDivX (f lam) k := by
  ext m
  rw [PowerSeries.coeff_map, coeff_degPolylogDivX, ← PowerSeries.coeff_map,
    map_degPolylogSeries, coeff_degPolylogDivX]

/-- Negation symmetry $e_\lambda^y(-X) = e_{-\lambda}^{-y}(X)$. -/
theorem evalNegHom_degExp (lam y : R) :
    PowerSeries.evalNegHom (PowerSeries.degExp lam y) = PowerSeries.degExp (-lam) (-y) := by
  ext n
  rw [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_degExp,
    PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def, mul_left_comm,
    pow_mul_degenerateDescFactorial, neg_one_mul, neg_one_mul]

/-- Formal exponential generating series of degenerate poly-Bernoulli polynomials (`Eq. (43)`):
$\frac{\mathrm{Li}_{k, \lambda}(1 - e_\lambda(-X))}{1 - e_\lambda(-X)} e_\lambda^{-x}(-X)
= \sum_{n=0}^{\infty} \beta_{n, \lambda}^{(k)}(x) \frac{X^n}{n!}$. -/
noncomputable def degPolyBernoulliSeries (lam x : R) (k : ℤ) : R⟦X⟧ :=
  (degPolylogDivX lam k).subst (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) *
    PowerSeries.evalNegHom (PowerSeries.degExp lam (-x))

/-- Unfolding identity for `degPolyBernoulliSeries`. -/
theorem degPolyBernoulliSeries_def (lam x : R) (k : ℤ) :
    degPolyBernoulliSeries lam x k =
      (degPolylogDivX lam k).subst (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) *
        PowerSeries.evalNegHom (PowerSeries.degExp lam (-x)) := by
  rfl

/-- Substitutability of $1 - e_\lambda(-X)$. -/
theorem hasSubst_one_sub_evalNegHom_degExp (lam : R) :
    PowerSeries.HasSubst (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) := by
  apply PowerSeries.HasSubst.of_constantCoeff_zero'
  rw [map_sub, map_one, evalNegHom_degExp, PowerSeries.constantCoeff_degExp, sub_self]

/-- Appell factorization
`degPolyBernoulliSeries lam x k = degPolyBernoulliSeries lam 0 k * degExp (-lam) x`. -/
theorem degPolyBernoulliSeries_eq_zero_mul (lam x : R) (k : ℤ) :
    degPolyBernoulliSeries lam x k =
      degPolyBernoulliSeries lam 0 k * PowerSeries.degExp (-lam) x := by
  rw [degPolyBernoulliSeries_def, degPolyBernoulliSeries_def, neg_zero,
    PowerSeries.degExp_zero_right, map_one, mul_one, evalNegHom_degExp, evalNegHom_degExp, neg_neg]

/-- Defining generating relation (`Eq. (43)`). -/
theorem degPolyBernoulliSeries_mul_one_sub_degExp_neg (lam x : R) (k : ℤ) :
    degPolyBernoulliSeries lam x k * (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) =
      (degPolylogSeries lam k).subst (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) *
        PowerSeries.evalNegHom (PowerSeries.degExp lam (-x)) := by
  have hsub := hasSubst_one_sub_evalNegHom_degExp lam
  rw [degPolyBernoulliSeries_def, mul_right_comm, ← X_mul_degPolylogDivX,
    PowerSeries.subst_mul hsub, PowerSeries.subst_X hsub,
    mul_comm (PowerSeries.subst _ (degPolylogDivX lam k))]

/-- Ring homomorphisms preserve `degPolyBernoulliSeries`. -/
@[simp]
theorem map_degPolyBernoulliSeries {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam x : R) (k : ℤ) :
    PowerSeries.map f (degPolyBernoulliSeries lam x k) =
      degPolyBernoulliSeries (f lam) (f x) k := by
  have hsub := hasSubst_one_sub_evalNegHom_degExp lam
  have hms :
      MvPowerSeries.map f ((degPolylogDivX lam k).subst
        (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1))) =
      (degPolylogDivX (f lam) k).subst
        (1 - PowerSeries.evalNegHom (PowerSeries.degExp (f lam) 1)) := by
    rw [PowerSeries.map_subst hsub]
    change (PowerSeries.map f (degPolylogDivX lam k)).subst
      (PowerSeries.map f (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1))) = _
    rw [map_degPolylogDivX, map_sub, map_one, evalNegHom_degExp, evalNegHom_degExp,
      PowerSeries.map_degExp, map_neg, map_neg, map_one]
  change PowerSeries.map f _ = _
  rw [degPolyBernoulliSeries_def, degPolyBernoulliSeries_def, map_mul]
  change MvPowerSeries.map f _ * _ = _
  rw [hms]
  change _ * PowerSeries.map f _ = _
  rw [evalNegHom_degExp lam (-x), neg_neg, PowerSeries.map_degExp, map_neg,
    evalNegHom_degExp (f lam) (-f x), neg_neg]

/-- The $n$-th degenerate poly-Bernoulli number
$\beta_{n, \lambda}^{(k)} = \beta_{n, \lambda}^{(k)}(0) \in R$. -/
noncomputable def degPolyBernoulliNum (lam : R) (k : ℤ) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (degPolyBernoulliSeries lam 0 k)

/-- Unfolding identity for `degPolyBernoulliNum`. -/
theorem degPolyBernoulliNum_def (lam : R) (k : ℤ) (n : ℕ) :
    degPolyBernoulliNum lam k n =
      (n.factorial : R) * PowerSeries.coeff n (degPolyBernoulliSeries lam 0 k) := by
  rfl

omit [Algebra ℚ R] in
private lemma coeff_subst_le_two {f u : R⟦X⟧} (hu : PowerSeries.constantCoeff u = 0) :
    PowerSeries.coeff 0 (f.subst u) = PowerSeries.coeff 0 f ∧
      PowerSeries.coeff 1 (f.subst u) = PowerSeries.coeff 1 f * PowerSeries.coeff 1 u ∧
      PowerSeries.coeff 2 (f.subst u) = PowerSeries.coeff 1 f * PowerSeries.coeff 2 u +
        PowerSeries.coeff 2 f * PowerSeries.coeff 1 u ^ 2 := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  have hdvd : ∀ k d, k < d → PowerSeries.coeff k (u ^ d) = 0 := fun k d hkd ↦
    (PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow PowerSeries.X (by omega : k + 1 ≤ d)).trans
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hu) d))) k (Nat.lt_succ_self k)
  refine ⟨?_, ?_, ?_⟩
  · rw [PowerSeries.coeff_subst' hsub, finsum_eq_single _ 0]
    · simp
    · exact fun d hd ↦ by rw [hdvd 0 d (Nat.pos_of_ne_zero hd), smul_zero]
  · rw [PowerSeries.coeff_subst' hsub, finsum_eq_single _ 1]
    · simp
    · rintro (_ | _ | d) hd
      · simp
      · exact (hd rfl).elim
      · rw [hdvd 1 (d + 2) (by omega), smul_zero]
  · have hfin :
        Function.support (fun d : ℕ ↦ PowerSeries.coeff d f • PowerSeries.coeff 2 (u ^ d)) ⊆
          ({1, 2} : Finset ℕ) := by
      rintro (_ | _ | _ | d) hd
      · simp at hd
      · simp
      · simp
      · rw [Function.mem_support, hdvd 2 (d + 3) (by omega), smul_zero] at hd
        exact (hd rfl).elim
    have hc2 : PowerSeries.coeff 2 (u ^ 2) = PowerSeries.coeff 1 u ^ 2 := by
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hu, sq]
    rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset _ hfin,
      Finset.sum_pair (by decide), smul_eq_mul, smul_eq_mul, pow_one, hc2]

private lemma const_coeff_one_sub_degExp_neg (lam : R) :
    PowerSeries.constantCoeff (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) = 0 := by
  rw [map_sub, map_one, evalNegHom_degExp, PowerSeries.constantCoeff_degExp, sub_self]

/-- Base value $\beta_{0, \lambda}^{(k)} = 1$. -/
@[simp, grind =]
theorem degPolyBernoulliNum_zero (lam : R) (k : ℤ) :
    degPolyBernoulliNum lam k 0 = 1 := by
  have h1 : PowerSeries.evalNegHom (PowerSeries.degExp lam (-0)) = 1 := by
    rw [neg_zero, PowerSeries.degExp_zero_right, RingHom.map_one]
  rw [degPolyBernoulliNum_def, degPolyBernoulliSeries_def, h1, mul_one,
    (coeff_subst_le_two (const_coeff_one_sub_degExp_neg lam)).1,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_degPolylogDivX]
  simp

/-- First degenerate poly-Bernoulli number $\beta_{1, \lambda}^{(k)} = \frac{1 - \lambda}{2^k}$. -/
theorem degPolyBernoulliNum_one (lam : R) (k : ℤ) :
    degPolyBernoulliNum lam k 1 = (1 - lam) * algebraMap ℚ R (1 / (2 : ℚ) ^ k) := by
  have h1 : PowerSeries.evalNegHom (PowerSeries.degExp lam (-0)) = 1 := by
    rw [neg_zero, PowerSeries.degExp_zero_right, RingHom.map_one]
  rw [degPolyBernoulliNum_def, degPolyBernoulliSeries_def, h1, mul_one,
    (coeff_subst_le_two (const_coeff_one_sub_degExp_neg lam)).2.1, coeff_degPolylogDivX,
    coeff_degPolylogSeries_succ, degInvLogCoeff_two, map_sub, PowerSeries.coeff_one,
    ite_eq_right one_ne_zero, zero_sub, evalNegHom_degExp, PowerSeries.coeff_degExp]
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, inv_one, one_smul,
    degenerateDescFactorial_one]
  norm_num

/-- The $n$-th degenerate poly-Bernoulli polynomial $\beta_{n, \lambda}^{(k)}(X) \in R[X]$. -/
noncomputable def degPolyBernoulli (lam : R) (k : ℤ) (n : ℕ) : R[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose m : R) * degPolyBernoulliNum lam k (n - m)) *
      degenerateDescPochhammer R (-lam) m

/-- Unfolding identity for `degPolyBernoulli`. -/
theorem degPolyBernoulli_def (lam : R) (k : ℤ) (n : ℕ) :
    degPolyBernoulli lam k n =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose m : R) * degPolyBernoulliNum lam k (n - m)) *
          degenerateDescPochhammer R (-lam) m := by
  rfl

/-- Degree-zero degenerate poly-Bernoulli polynomial $\beta_{0, \lambda}^{(k)}(X) = 1$. -/
@[simp, grind =]
theorem degPolyBernoulli_zero_right (lam : R) (k : ℤ) :
    degPolyBernoulli lam k 0 = 1 := by
  simp [degPolyBernoulli_def]

/-- Evaluation $\beta_{n, \lambda}^{(k)}(x)$ of the $n$-th degenerate poly-Bernoulli polynomial. -/
noncomputable def degPolyBernoulliEval (lam x : R) (k : ℤ) (n : ℕ) : R :=
  (degPolyBernoulli lam k n).eval x

/-- Unfolding identity for `degPolyBernoulliEval`. -/
theorem degPolyBernoulliEval_def (lam x : R) (k : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x k n = (degPolyBernoulli lam k n).eval x := by
  rfl

/-- Binomial expansion
$\beta_{n, \lambda}^{(k)}(x) = \sum_{m=0}^n \binom{n}{m} \beta_{n - m, \lambda}^{(k)}
(x)_{m, -\lambda}$. -/
theorem degPolyBernoulliEval_eq_sum (lam x : R) (k : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x k n =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : R) * degPolyBernoulliNum lam k (n - m) *
          degenerateDescFactorial (-lam) x m := by
  simp [degPolyBernoulliEval_def, degPolyBernoulli_def, Polynomial.eval_finsetSum, mul_assoc]

/-- Coefficient extraction $\beta_{n, \lambda}^{(k)}(x) = n!\, [X^n]
\left(\frac{\mathrm{Li}_{k, \lambda}(1 - e_\lambda(-X))}{1 - e_\lambda(-X)}
e_\lambda^{-x}(-X)\right)$. -/
theorem degPolyBernoulliEval_eq_factorial_mul_coeff (lam x : R) (k : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x k n =
      (n.factorial : R) * PowerSeries.coeff n (degPolyBernoulliSeries lam x k) := by
  rw [degPolyBernoulliSeries_eq_zero_mul, factorial_mul_coeff_mul_degExp,
    degPolyBernoulliEval_eq_sum]
  rfl

/-- Power-series coefficient formula $[X^n] \mathrm{degPolyBernoulliSeries}(\lambda, x, k)
= \frac{1}{n!} \beta_{n, \lambda}^{(k)}(x)$. -/
theorem coeff_degPolyBernoulliSeries (lam x : R) (k : ℤ) (n : ℕ) :
    PowerSeries.coeff n (degPolyBernoulliSeries lam x k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degPolyBernoulliEval lam x k n := by
  rw [degPolyBernoulliEval_eq_factorial_mul_coeff, ← mul_assoc,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Evaluation at $x = 0$: $\beta_{n, \lambda}^{(k)}(0) = \beta_{n, \lambda}^{(k)}$. -/
@[simp, grind =]
theorem degPolyBernoulliEval_zero (lam : R) (k : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam 0 k n = degPolyBernoulliNum lam k n := by
  rw [degPolyBernoulliEval_eq_sum, appell_eval_zero]

/-- Degree-zero evaluation $\beta_{0, \lambda}^{(k)}(x) = 1$. -/
@[simp, grind =]
theorem degPolyBernoulliEval_zero_right (lam x : R) (k : ℤ) :
    degPolyBernoulliEval lam x k 0 = 1 := by
  simp [degPolyBernoulliEval_def]

/-- Ring homomorphisms preserve `degPolyBernoulliNum`. -/
theorem map_degPolyBernoulliNum {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (k : ℤ) (n : ℕ) :
    f (degPolyBernoulliNum lam k n) = degPolyBernoulliNum (f lam) k n := by
  rw [degPolyBernoulliNum_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    map_degPolyBernoulliSeries, map_zero, ← degPolyBernoulliNum_def]

/-- Ring homomorphisms preserve `degPolyBernoulli`. -/
theorem map_degPolyBernoulli {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (lam : R) (k : ℤ) (n : ℕ) :
    (degPolyBernoulli lam k n).map f = degPolyBernoulli (f lam) k n := by
  rw [degPolyBernoulli_def, degPolyBernoulli_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, map_mul, map_natCast,
    map_degPolyBernoulliNum, map_degenerateDescPochhammer, map_neg]

/-- Ring homomorphisms preserve `degPolyBernoulliEval`. -/
theorem map_degPolyBernoulliEval {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam x : R) (k : ℤ) (n : ℕ) :
    f (degPolyBernoulliEval lam x k n) = degPolyBernoulliEval (f lam) (f x) k n := by
  simp [degPolyBernoulliEval_eq_sum, map_sum, map_degPolyBernoulliNum,
    RingHom.map_degenerateDescFactorial, map_neg]

/-- Eq. `(44)`: generating series identity at index $k = 1$,
$\frac{\mathrm{Li}_{1, \lambda}(1 - e_\lambda(-X))}{1 - e_\lambda(-X)} e_\lambda^{-x}(-X)
= \frac{X}{e_{-\lambda}(X) - 1} e_{-\lambda}^{x + 1}(X)$. -/
theorem degPolyBernoulliSeries_one_left (lam x : R) :
    degPolyBernoulliSeries lam x 1 = carlitzDegBernoulliSeries (-lam) (x + 1) := by
  have hnegX : PowerSeries.HasSubst (-PowerSeries.X : R⟦X⟧) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hsub := hasSubst_one_sub_evalNegHom_degExp lam
  have hsub_exp : PowerSeries.HasSubst (PowerSeries.degExp lam 1 - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hli :
      (degPolylogSeries lam 1).subst
        (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) = PowerSeries.X := by
    rw [degPolylogSeries_one, ← PowerSeries.coe_substAlgHom hsub, map_neg,
      PowerSeries.coe_substAlgHom hsub, evalNegHom_eq_subst (degInvLogSeries lam),
      PowerSeries.subst_comp_subst_apply hnegX hsub, ← PowerSeries.coe_substAlgHom hsub, map_neg,
      PowerSeries.coe_substAlgHom hsub, PowerSeries.subst_X hsub,
      show -(1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) =
        (PowerSeries.degExp lam 1 - 1).subst (-PowerSeries.X) by
        rw [← evalNegHom_eq_subst, map_sub, map_one]; ring,
      ← PowerSeries.subst_comp_subst_apply hsub_exp hnegX, subst_degInvLogSeries_degExp_sub_one,
      PowerSeries.subst_X hnegX, neg_neg]
  have hmul := degPolyBernoulliSeries_mul_one_sub_degExp_neg lam x 1
  rw [hli, evalNegHom_degExp, evalNegHom_degExp, neg_neg] at hmul
  have hmul' := congrArg (· * PowerSeries.degExp (-lam) 1) hmul
  rw [mul_assoc, sub_mul, one_mul, mul_comm (PowerSeries.degExp (-lam) (-1)),
    PowerSeries.degExp_mul_neg, mul_assoc PowerSeries.X, ← PowerSeries.degExp_add] at hmul'
  exact eq_of_mul_degExp_sub_one_eq
    (hmul'.trans (carlitzDegBernoulliSeries_mul_degExp_sub_one (-lam) (x + 1)).symm)

/-- Eq. `(45)`: $\beta_{n, \lambda}^{(1)}(x) = \beta_n(x + 1 \mid -\lambda)$
for all $n \in \mathbb{N}$. -/
theorem degPolyBernoulliEval_one_left (lam x : R) (n : ℕ) :
    degPolyBernoulliEval lam x 1 n = carlitzDegBernoulliEval (-lam) (x + 1) n := by
  rw [degPolyBernoulliEval_eq_factorial_mul_coeff, degPolyBernoulliSeries_one_left,
    ← carlitzDegBernoulliEval_eq_factorial_mul_coeff]

private lemma coeff_degLog_pow (lam : R) (k l : ℕ) :
    PowerSeries.coeff k ((PowerSeries.degLog lam) ^ l) =
      (l.factorial : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        degenerateStirlingFirst lam k l := by
  have hpow :
      (PowerSeries.degLog lam) ^ l =
        PowerSeries.X ^ l * PowerSeries.rescale lam ((PowerSeries.daehee R) ^ l) := by
    rw [PowerSeries.degLog_def, mul_pow, ← map_pow]
  have hlog :
      PowerSeries.X ^ l * (PowerSeries.daehee R) ^ l =
        (l.factorial : R) • PowerSeries.stirlingFirstPow R l := by
    rw [← mul_pow, PowerSeries.X_mul_daehee_eq_log,
      PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow]
  by_cases hkl : k < l
  · rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hkl),
      degenerateStirlingFirst_eq_zero_of_lt lam hkl, mul_zero]
  · push Not at hkl
    have hcoeff_log := congrArg (PowerSeries.coeff k) hlog
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left hkl, PowerSeries.coeff_smul,
      PowerSeries.coeff_stirlingFirstPow, smul_eq_mul] at hcoeff_log
    rw [hpow, PowerSeries.coeff_X_pow_mul', ite_eq_left hkl, PowerSeries.coeff_rescale, hcoeff_log,
      degenerateStirlingFirst_def, one_div]
    have hq :
        algebraMap ℚ R ((Nat.signedStirlingFirst k l : ℚ) / (k.factorial : ℚ)) =
          (Nat.signedStirlingFirst k l : R) * algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
      rw [div_eq_mul_one_div, map_mul, map_intCast]
    rw [hq, one_div]
    ac_rfl

private lemma one_add_C_mul_X_mul_derivative_degLog (lam : R) :
    (1 + PowerSeries.C lam * PowerSeries.X) *
      PowerSeries.derivative (PowerSeries.degLog lam) = 1 := by
  ext (_ | n)
  · rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, PowerSeries.coeff_derivative]
    simp
  · rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_derivative,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_degLog_succ, PowerSeries.coeff_degLog_succ, PowerSeries.coeff_one,
      ite_eq_right (Nat.succ_ne_zero n)]
    have h1 :
        algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) * (((n + 1 : ℕ) : R) + 1) = 1 := by
      have hcast : (((n + 1 : ℕ) : R) + 1) = algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) := by
        push_cast; ring
      rw [hcast, ← map_mul, one_div_mul_cancel (by positivity), map_one]
    have h2 :
        algebraMap ℚ R (1 / ((n : ℚ) + 1)) * ((n : R) + 1) = 1 := by
      have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by push_cast; ring
      rw [hcast, ← map_mul, one_div_mul_cancel (by positivity), map_one]
    have hpow : (-lam) ^ (n + 1) = -lam * (-lam) ^ n := by rw [pow_succ']
    calc
      (-lam) ^ (n + 1) * algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) *
            (((n + 1 : ℕ) : R) + 1) +
          lam * ((-lam) ^ n * algebraMap ℚ R (1 / ((n : ℚ) + 1)) * ((n : R) + 1))
          = (-lam) ^ (n + 1) *
              (algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) * (((n + 1 : ℕ) : R) + 1)) +
            lam * (-lam) ^ n *
              (algebraMap ℚ R (1 / ((n : ℚ) + 1)) * ((n : R) + 1)) := by ring
      _ = 0 := by rw [h1, h2, mul_one, mul_one, hpow]; ring

private lemma subst_exp_degLog (lam : R) :
    (PowerSeries.exp R).subst (PowerSeries.degLog lam) = PowerSeries.degExp lam 1 := by
  have : HasUniqueDiv R := .of_module_rat R
  have hsub : PowerSeries.HasSubst (PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (PowerSeries.constantCoeff_degLog lam)
  set E : R⟦X⟧ := (PowerSeries.exp R).subst (PowerSeries.degLog lam)
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    rw [PowerSeries.constantCoeff_eq,
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (PowerSeries.constantCoeff_degLog lam),
      PowerSeries.constantCoeff_exp, map_one]
  have hodeE :
      (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative E = E := by
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp,
      mul_comm ((PowerSeries.exp R).subst _), ← mul_assoc,
      one_add_C_mul_X_mul_derivative_degLog, one_mul]
  let invD := PowerSeries.invOfUnit (PowerSeries.degExp lam 1) 1
  have hD_mul : PowerSeries.degExp lam 1 * invD = 1 :=
    PowerSeries.mul_invOfUnit _ 1 (by simp)
  have hD_mul' : invD * PowerSeries.degExp lam 1 = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by simp)
  have hderiv_inv :
      (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative invD = -invD := by
    have h0 := congrArg (fun p ↦ (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative p)
      hD_mul
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
      mul_left_comm (1 + PowerSeries.C lam * PowerSeries.X) invD,
      ← mul_assoc (1 + PowerSeries.C lam * PowerSeries.X),
      one_add_C_mul_X_mul_derivative_degExp, PowerSeries.derivative_one, mul_zero] at h0
    linear_combination invD * h0 - ((1 + PowerSeries.C lam * PowerSeries.X) *
      PowerSeries.derivative invD + invD) * hD_mul'
  have hderiv_prod :
      (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative (E * invD) = 0 := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
      mul_left_comm (1 + PowerSeries.C lam * PowerSeries.X) invD,
      ← mul_assoc (1 + PowerSeries.C lam * PowerSeries.X), hodeE]
    linear_combination E * hderiv_inv
  have hderiv_zero : PowerSeries.derivative (E * invD) = 0 := by
    have hunit : IsUnit (1 + PowerSeries.C lam * PowerSeries.X) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [isUnit_one])
    obtain ⟨u, hu⟩ := hunit
    have h1 := congrArg ((↑u⁻¹ : R⟦X⟧) * ·) hderiv_prod
    rw [← hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at h1
    exact h1
  have hprod_const : E * invD = 1 := by
    apply PowerSeries.derivative.ext
    · rw [hderiv_zero, PowerSeries.derivative_one]
    · rw [map_mul, hE0, one_mul, map_one, PowerSeries.constantCoeff_invOfUnit]
      simp
  calc
    E = (E * invD) * PowerSeries.degExp lam 1 := by
          rw [mul_assoc, hD_mul', mul_one]
    _ = PowerSeries.degExp lam 1 := by rw [hprod_const, one_mul]

/-- Stirling-first expansion of fully degenerate Bernoulli numbers:
$\beta_{n, \lambda} = \sum_{l=0}^n S_{1, \lambda}(n, l) B_l$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem fullyDegBernoulliNum_eq_sum_degenerateStirlingFirst_mul_bernoulli (lam : R) (n : ℕ) :
    fullyDegBernoulliNum lam n =
      ∑ l ∈ Finset.range (n + 1),
        degenerateStirlingFirst lam n l * algebraMap ℚ R (_root_.bernoulli l) := by
  have hsub : PowerSeries.HasSubst (PowerSeries.degLog lam) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (PowerSeries.constantCoeff_degLog lam)
  have hser :
      (carlitzDegBernoulliSeries (0 : R) 0).subst (PowerSeries.degLog lam) =
        fullyDegBernoulliSeries lam 0 := by
    refine eq_of_mul_degExp_sub_one_eq (lam := lam) ?_
    have hbase := carlitzDegBernoulliSeries_mul_degExp_sub_one (0 : R) (0 : R)
    rw [PowerSeries.degExp_zero_left, PowerSeries.rescale_one, RingHom.id_apply,
      PowerSeries.degExp_zero_right, mul_one] at hbase
    have hsubst := congrArg (PowerSeries.subst (PowerSeries.degLog lam)) hbase
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_sub hsub, subst_exp_degLog,
      ← PowerSeries.coe_substAlgHom hsub, map_one, PowerSeries.coe_substAlgHom hsub,
      PowerSeries.subst_X hsub] at hsubst
    have hrhs := fullyDegBernoulliSeries_mul_degExp_sub_one lam 0
    rw [PowerSeries.degExp_zero_right, mul_one] at hrhs
    exact hsubst.trans hrhs.symm
  have hdvd : ∀ k d, k < d → PowerSeries.coeff k ((PowerSeries.degLog lam) ^ d) = 0 := by
    intro k d hkd
    rw [coeff_degLog_pow, degenerateStirlingFirst_eq_zero_of_lt lam hkd, mul_zero]
  have hfin :
      Function.support (fun l : ℕ ↦
        PowerSeries.coeff l (carlitzDegBernoulliSeries (0 : R) 0) •
          PowerSeries.coeff n ((PowerSeries.degLog lam) ^ l)) ⊆
        (Finset.range (n + 1) : Set ℕ) := by
    intro l hl
    rw [Function.mem_support] at hl
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hnl
    push Not at hnl
    exact hl (by rw [hdvd n l (Nat.lt_of_succ_le hnl), smul_zero])
  rw [fullyDegBernoulliNum_def, ← hser, PowerSeries.coeff_subst' hsub,
    finsum_eq_sum_of_support_subset _ hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [smul_eq_mul, coeff_carlitzDegBernoulliSeries, carlitzDegBernoulliEval_zero,
    carlitzDegBernoulliNum_zero_left, coeff_degLog_pow]
  have hq :
      (n.factorial : R) *
          (algebraMap ℚ R (1 / (l.factorial : ℚ)) * algebraMap ℚ R (_root_.bernoulli l) *
            ((l.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) *
              degenerateStirlingFirst lam n l)) =
        ((n.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ))) *
          ((l.factorial : R) * algebraMap ℚ R (1 / (l.factorial : ℚ))) *
          (degenerateStirlingFirst lam n l * algebraMap ℚ R (_root_.bernoulli l)) := by
    ring
  have hfac (m : ℕ) : (m.factorial : R) * algebraMap ℚ R (1 / (m.factorial : ℚ)) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one]
  rw [hq, hfac n, hfac l, one_mul, one_mul]

end DegPolyBernoulli

end Papers.arxiv_2202_04819
