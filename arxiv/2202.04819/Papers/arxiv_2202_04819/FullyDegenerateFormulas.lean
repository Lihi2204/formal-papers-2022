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

public import Papers.arxiv_2202_04819.DegenerateStirlingSecond
public import Papers.arxiv_2202_04819.DegenerateBernoulliSeries
public import Mathlib.Algebra.Group.ForwardDiff

import Papers.arxiv_2202_04819.DegenerateFubini

/-!
# Explicit Stirling, Binomial, and Forward-Difference Formulas for Fully Degenerate Bernoulli
Numbers and Polynomials

Formalization of `Eqs. (19)–(20)`, **Theorem 1**, **Corollary 2**, `Eq. (28)`, **Theorem 3**,
**Corollary 4**, `Eq. (38)`, **Theorem 6**, and the unnumbered forward-difference corollary after
`Eq. (39)` in Section 2 of Kim–Kim (`arXiv:2202.04819`), expressing fully degenerate Bernoulli
numbers $\beta_{n, \lambda}$, integer evaluations $\beta_{n, \lambda}(r)$, and polynomial
evaluations $\beta_{n, \lambda}(x)$ in terms of:
- degenerate Stirling numbers $S_{2, \lambda}(n, k)$, degenerate $r$-Stirling numbers
  $S_{2, \lambda}^{(r)}(n + r, k + r)$, and degenerate Stirling polynomials
  $S_{2, \lambda}(n, k \mid x)$,
- alternating binomial sums of degenerate falling factorials, and
- iterated forward differences $\Delta^k (x)_{n, \lambda}$.

## Main declarations

- **Logarithmic specialization (`Eqs. (19)–(20)`)**: `subst_degExp_sub_one_log`,
  `fullyDegBernoulliSeries_zero_eq_sum_degStirlingSecond`,
  `fullyDegBernoulliNum_eq_sum_degStirlingSecond`.
- **Fully degenerate Bernoulli numbers (`Theorem 1`, `Corollary 2`)**:
  `fullyDegBernoulliNum_eq_sum_choose`, `fullyDegBernoulliNum_eq_sum_fwdDiff`.
- **Natural-number argument evaluations (`Eq. (28)`, `Theorem 3`, `Corollary 4`)**:
  `fullyDegBernoulliSeries_nat_eq_sum_degRStirlingSecond`,
  `fullyDegBernoulliEval_nat_eq_sum_degRStirlingSecond`,
  `fullyDegBernoulliEval_nat_eq_sum_choose`, `fullyDegBernoulliEval_nat_eq_sum_fwdDiff`.
- **General polynomial evaluations (`Eq. (38)`, `Theorem 6`, unnumbered corollary)**:
  `fullyDegBernoulliSeries_eq_sum_degStirlingPoly`,
  `fullyDegBernoulliEval_eq_sum_degStirlingPoly`,
  `fullyDegBernoulliEval_eq_sum_choose`, `fullyDegBernoulliEval_eq_sum_fwdDiff`.
- **Non-vacuity witness**: `exists_fullyDegBernoulli_formula_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.04819v1`):
- Section 2, Eqs. `(19)–(20)` (lines 197–204):
  `fullyDegBernoulliSeries_zero_eq_sum_degStirlingSecond`,
  `fullyDegBernoulliNum_eq_sum_degStirlingSecond`.
- Section 2, Theorem 1 (lines 206–211): `fullyDegBernoulliNum_eq_sum_choose`.
- Section 2, Corollary 2 (lines 221–226): `fullyDegBernoulliNum_eq_sum_fwdDiff`.
- Section 2, Eq. `(28)` (lines 248–252):
  `fullyDegBernoulliSeries_nat_eq_sum_degRStirlingSecond`,
  `fullyDegBernoulliEval_nat_eq_sum_degRStirlingSecond`.
- Section 2, Theorem 3 (lines 254–259): `fullyDegBernoulliEval_nat_eq_sum_choose`.
- Section 2, Corollary 4 (lines 265–270): `fullyDegBernoulliEval_nat_eq_sum_fwdDiff`.
- Section 2, Eq. `(38)` (lines 323–326):
  `fullyDegBernoulliSeries_eq_sum_degStirlingPoly`,
  `fullyDegBernoulliEval_eq_sum_degStirlingPoly`.
- Section 2, Theorem 6 (lines 328–334): `fullyDegBernoulliEval_eq_sum_choose`.
- Section 2, unnumbered corollary after Eq. `(39)` (lines 340–342):
  `fullyDegBernoulliEval_eq_sum_fwdDiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_04819

open Finset
open scoped PowerSeries fwdDiff

section FullyDegenerateFormulas

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma algebraMap_inv_factorial_mul_factorial (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  rw [← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]

omit [Algebra ℚ R] in
private lemma neg_one_pow_mul_neg_one_pow_sub {k j : ℕ} (hjk : j ≤ k) :
    (-1 : R) ^ k * (-1 : R) ^ (k - j) = (-1 : R) ^ j := by
  rw [← pow_add, show k + (k - j) = 2 * (k - j) + j by omega, pow_add, pow_mul]
  norm_num

private lemma one_add_X_mul_derivative_log :
    (1 + PowerSeries.X) * PowerSeries.derivative (PowerSeries.log R) = 1 := by
  ext (_ | n)
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      PowerSeries.coeff_derivative, PowerSeries.coeff_log]
    simp
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, PowerSeries.coeff_log, PowerSeries.coeff_log,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hcoeff1 :
        algebraMap ℚ R ((-1 : ℚ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℚ)) =
          (-1 : R) ^ n * algebraMap ℚ R (1 / ((n : ℚ) + 1)) := by
      have hp : (-1 : ℚ) ^ (n + 1 + 1) = (-1 : ℚ) ^ n := by
        rw [add_assoc, pow_add]
        norm_num
      rw [hp, div_eq_mul_inv, map_mul, map_pow, map_neg, map_one, ← one_div]
      push_cast
      ring
    have hcoeff2 :
        algebraMap ℚ R ((-1 : ℚ) ^ (n + 1 + 1 + 1) / ((n + 1 + 1 : ℕ) : ℚ)) =
          (-1 : R) ^ (n + 1) * algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) := by
      have hp : (-1 : ℚ) ^ (n + 1 + 1 + 1) = (-1 : ℚ) ^ (n + 1) := by
        rw [add_assoc (n + 1) 1 1, pow_add]
        norm_num
      rw [hp, div_eq_mul_inv, map_mul, map_pow, map_neg, map_one, ← one_div]
      push_cast
      ring
    rw [hcoeff1, hcoeff2]
    have h1 :
        algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) * (((n + 1 : ℕ) : R) + 1) = 1 := by
      have hcast : (((n + 1 : ℕ) : R) + 1) = algebraMap ℚ R (((n + 1 : ℕ) : ℚ) + 1) := by
        push_cast; ring
      rw [hcast, ← map_mul, one_div_mul_cancel (by positivity), map_one]
    have h2 :
        algebraMap ℚ R (1 / ((n : ℚ) + 1)) * ((n : R) + 1) = 1 := by
      have hcast : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by push_cast; ring
      rw [hcast, ← map_mul, one_div_mul_cancel (by positivity), map_one]
    have hpow : (-1 : R) ^ (n + 1) = -((-1 : R) ^ n) := by rw [pow_succ]; ring
    calc
      (-1 : R) ^ (n + 1) * algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) *
            (((n + 1 : ℕ) : R) + 1) +
          (-1 : R) ^ n * algebraMap ℚ R (1 / ((n : ℚ) + 1)) * ((n : R) + 1)
        = (-1 : R) ^ (n + 1) *
            (algebraMap ℚ R (1 / (((n + 1 : ℕ) : ℚ) + 1)) * (((n + 1 : ℕ) : R) + 1)) +
          (-1 : R) ^ n *
            (algebraMap ℚ R (1 / ((n : ℚ) + 1)) * ((n : R) + 1)) := by ring
      _ = 0 := by rw [h1, h2, mul_one, mul_one, hpow]; ring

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

/-- Compositional identity $\log(1 + (e_\lambda(X) - 1)) = \frac{1}{\lambda}\log(1 + \lambda X)$
for formal power series over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem subst_degExp_sub_one_log (lam : R) :
    PowerSeries.subst (PowerSeries.degExp lam 1 - 1) (PowerSeries.log R) =
      PowerSeries.degLog lam := by
  have : HasUniqueDiv R := .of_module_rat R
  set P : R⟦X⟧ := PowerSeries.degExp lam 1 - 1
  have hP0 : PowerSeries.constantCoeff P = 0 := by simp [P]
  have hsub : PowerSeries.HasSubst P := PowerSeries.HasSubst.of_constantCoeff_zero' hP0
  set L : R⟦X⟧ := PowerSeries.subst P (PowerSeries.log R)
  have hL0 : PowerSeries.constantCoeff L = 0 := by
    rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hP0,
      PowerSeries.constantCoeff_log, map_zero]
  have hlog_subst :
      PowerSeries.degExp lam 1 *
          PowerSeries.subst P (PowerSeries.derivative (PowerSeries.log R)) = 1 := by
    have h0 := congrArg (PowerSeries.subst P) (one_add_X_mul_derivative_log (R := R))
    rw [PowerSeries.subst_mul hsub, PowerSeries.subst_add hsub,
      ← PowerSeries.coe_substAlgHom hsub, map_one] at h0
    simp only [PowerSeries.coe_substAlgHom] at h0
    rw [PowerSeries.subst_X hsub] at h0
    have h1P : (1 : R⟦X⟧) + P = PowerSeries.degExp lam 1 := by
      dsimp only [P]
      ring
    rwa [h1P] at h0
  have hodeL :
      (1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative L = 1 := by
    have hderivL :
        PowerSeries.derivative L =
          PowerSeries.subst P (PowerSeries.derivative (PowerSeries.log R)) *
            PowerSeries.derivative (PowerSeries.degExp lam 1) := by
      rw [PowerSeries.derivative_subst hsub]
      congr 1
      dsimp only [P]
      rw [map_sub, PowerSeries.derivative_one, sub_zero]
    have hunitE : IsUnit (PowerSeries.degExp lam 1) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [isUnit_one])
    obtain ⟨uE, huE⟩ := hunitE
    have hmul :
        PowerSeries.degExp lam 1 *
            ((1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative L) =
          PowerSeries.degExp lam 1 * 1 := by
      calc
        PowerSeries.degExp lam 1 *
            ((1 + PowerSeries.C lam * PowerSeries.X) * PowerSeries.derivative L)
          = (PowerSeries.degExp lam 1 *
              PowerSeries.subst P (PowerSeries.derivative (PowerSeries.log R))) *
              ((1 + PowerSeries.C lam * PowerSeries.X) *
                PowerSeries.derivative (PowerSeries.degExp lam 1)) := by
            rw [hderivL]
            ring
        _ = 1 * PowerSeries.degExp lam 1 := by
            rw [hlog_subst, one_add_C_mul_X_mul_derivative_degExp]
        _ = PowerSeries.degExp lam 1 * 1 := by ring
    have hcancel := congrArg ((↑uE⁻¹ : R⟦X⟧) * ·) hmul
    rw [← huE, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hcancel
    exact hcancel
  have hunitLin : IsUnit (1 + PowerSeries.C lam * PowerSeries.X) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [isUnit_one])
  obtain ⟨uLin, huLin⟩ := hunitLin
  have hderiv_eq : PowerSeries.derivative L = PowerSeries.derivative (PowerSeries.degLog lam) := by
    have heq := hodeL.trans (one_add_C_mul_X_mul_derivative_degLog lam).symm
    have hcancel := congrArg ((↑uLin⁻¹ : R⟦X⟧) * ·) heq
    rw [← huLin, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hcancel
    exact hcancel
  exact PowerSeries.derivative.ext hderiv_eq (hL0.trans (PowerSeries.constantCoeff_degLog lam).symm)

/-! ### Generating series and explicit sums (`Eqs. (19)–(20), (28), (38)`) -/

/-- Formal generating series expansion for $\beta_{n, \lambda}(x)$ (`Eq. (38)`):
$$\sum_{n=0}^{\infty} \beta_{n, \lambda}(x) \frac{t^n}{n!} =
\sum_{n=0}^{\infty} \sum_{k=0}^{n} \frac{(-1)^k}{k+1} k!\, S_{2, \lambda}(n, k \mid x)
\frac{t^n}{n!}.$$ -/
theorem fullyDegBernoulliSeries_eq_sum_degStirlingPoly (lam x : R) :
    fullyDegBernoulliSeries lam x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
              (k.factorial : R) * degStirlingPoly lam x n k := by
  refine eq_of_mul_degExp_sub_one_eq (lam := lam) ?_
  have hlog := degExp_mul_subst_log_degExp_sub_one lam x (1 : R)
  simp only [map_one, one_mul, one_pow] at hlog
  rw [subst_degExp_sub_one_log, mul_comm (PowerSeries.degExp lam x)] at hlog
  rw [fullyDegBernoulliSeries_mul_degExp_sub_one, hlog, mul_comm (PowerSeries.degExp lam 1 - 1)]

/-- Formal generating series expansion for $\beta_{n, \lambda}$ (`Eq. (19)`):
$$\frac{\log(1 + \lambda t)}{\lambda (e_\lambda(t) - 1)} =
\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} S_{2, \lambda}(n, k) \frac{k!}{k+1} (-1)^k\right)
\frac{t^n}{n!}.$$ -/
theorem fullyDegBernoulliSeries_zero_eq_sum_degStirlingSecond (lam : R) :
    fullyDegBernoulliSeries lam 0 =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ∑ k ∈ Finset.range (n + 1),
            degStirlingSecond lam n k *
              ((k.factorial : R) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) * (-1 : R) ^ k := by
  rw [fullyDegBernoulliSeries_eq_sum_degStirlingPoly]
  ext n
  simp only [PowerSeries.coeff_mk, ← degStirlingSecond_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Formal generating series expansion for $\beta_{n, \lambda}(r)$ at $r \in \mathbb{N}$
(`Eq. (28)`):
$$\sum_{n=0}^{\infty} \beta_{n, \lambda}(r) \frac{t^n}{n!} =
\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} (-1)^k \frac{1}{k+1} k!\,
S_{2, \lambda}^{(r)}(n + r, k + r)\right) \frac{t^n}{n!}.$$ -/
theorem fullyDegBernoulliSeries_nat_eq_sum_degRStirlingSecond (lam : R) (r : ℕ) :
    fullyDegBernoulliSeries lam (r : R) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
              (k.factorial : R) * degRStirlingSecond lam r (n + r) (k + r) := by
  rw [fullyDegBernoulliSeries_eq_sum_degStirlingPoly]
  ext n
  simp only [PowerSeries.coeff_mk, ← degRStirlingSecond_add_add]

/-- Representation of fully degenerate Bernoulli numbers in terms of degenerate Stirling numbers
of the second kind (`Eq. (20)`):
$$\beta_{n, \lambda} = \sum_{k=0}^{n} \frac{k!}{k+1} S_{2, \lambda}(n, k) (-1)^k.$$ -/
theorem fullyDegBernoulliNum_eq_sum_degStirlingSecond (lam : R) (n : ℕ) :
    fullyDegBernoulliNum lam n =
      ∑ k ∈ Finset.range (n + 1),
        ((k.factorial : R) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
          degStirlingSecond lam n k * (-1 : R) ^ k := by
  rw [← fullyDegBernoulliEval_zero, fullyDegBernoulliEval_eq_factorial_mul_coeff,
    fullyDegBernoulliSeries_zero_eq_sum_degStirlingSecond, PowerSeries.coeff_mk, ← mul_assoc,
    mul_comm (n.factorial : R), algebraMap_inv_factorial_mul_factorial, one_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- **Theorem 1** (`arXiv:2202.04819`, Section 2, lines 206–211):
$$\beta_{n, \lambda} = \sum_{k=0}^{n} \frac{(-1)^k}{k+1} k!\, S_{2, \lambda}(n, k)
= \sum_{k=0}^{n} \frac{1}{k+1} \sum_{j=0}^{k} \binom{k}{j} (-1)^j (j)_{n, \lambda}.$$ -/
theorem fullyDegBernoulliNum_eq_sum_choose (lam : R) (n : ℕ) :
    fullyDegBernoulliNum lam n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : R) * (-1 : R) ^ j * degenerateDescFactorial lam (j : R) n := by
  rw [fullyDegBernoulliNum_eq_sum_degStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hst := factorial_mul_degStirlingSecond lam n k
  calc
    ((k.factorial : R) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ))) *
        degStirlingSecond lam n k * (-1 : R) ^ k
      = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * (-1 : R) ^ k *
          ((k.factorial : R) * degStirlingSecond lam n k) := by ring
    _ = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * (-1 : R) ^ k *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateDescFactorial lam (j : R) n := by
        rw [hst]
    _ = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : R) * (-1 : R) ^ j * degenerateDescFactorial lam (j : R) n := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          (-1 : R) ^ k *
              ((k.choose j : R) * (-1 : R) ^ (k - j) * degenerateDescFactorial lam (j : R) n)
            = (k.choose j : R) * ((-1 : R) ^ k * (-1 : R) ^ (k - j)) *
                degenerateDescFactorial lam (j : R) n := by ring
          _ = (k.choose j : R) * (-1 : R) ^ j * degenerateDescFactorial lam (j : R) n := by
              rw [neg_one_pow_mul_neg_one_pow_sub hjk]

/-- **Corollary 2** (`arXiv:2202.04819`, Section 2, lines 221–226):
$$\beta_{n, \lambda} = \sum_{k=0}^{n} \frac{(-1)^k}{k+1} \Delta^k (0)_{n, \lambda}.$$ -/
theorem fullyDegBernoulliNum_eq_sum_fwdDiff (lam : R) (n : ℕ) :
    fullyDegBernoulliNum lam n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          (Δ_[1]^[k] (fun z : R ↦ degenerateDescFactorial lam z n) 0) := by
  rw [fullyDegBernoulliNum_eq_sum_degStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fwdDiff_iter_degenerateDescFactorial_zero (lam := lam)]
  ring

/-- Representation of $\beta_{n, \lambda}(r)$ at $r \in \mathbb{N}$ in terms of degenerate
$r$-Stirling numbers (`Eq. (28)`):
$$\beta_{n, \lambda}(r) = \sum_{k=0}^{n} (-1)^k \frac{1}{k+1} k!\,
S_{2, \lambda}^{(r)}(n + r, k + r).$$ -/
theorem fullyDegBernoulliEval_nat_eq_sum_degRStirlingSecond (lam : R) (r n : ℕ) :
    fullyDegBernoulliEval lam (r : R) n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          (k.factorial : R) * degRStirlingSecond lam r (n + r) (k + r) := by
  rw [fullyDegBernoulliEval_eq_factorial_mul_coeff,
    fullyDegBernoulliSeries_nat_eq_sum_degRStirlingSecond, PowerSeries.coeff_mk, ← mul_assoc,
    mul_comm (n.factorial : R), algebraMap_inv_factorial_mul_factorial, one_mul]

/-- **Theorem 3** (`arXiv:2202.04819`, Section 2, lines 254–259):
$$\beta_{n, \lambda}(r) = \sum_{k=0}^{n} (-1)^k \frac{1}{k+1} k!\,
S_{2, \lambda}^{(r)}(n + r, k + r)
= \sum_{k=0}^{n} \frac{1}{k+1} \sum_{j=0}^{k} \binom{k}{j} (-1)^j (r + j)_{n, \lambda}.$$ -/
theorem fullyDegBernoulliEval_nat_eq_sum_choose (lam : R) (r n : ℕ) :
    fullyDegBernoulliEval lam (r : R) n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : R) * (-1 : R) ^ j * degenerateDescFactorial lam ((r + j : ℕ) : R) n := by
  rw [fullyDegBernoulliEval_nat_eq_sum_degRStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hst := factorial_mul_degRStirlingSecond lam r n k
  calc
    (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
        (k.factorial : R) * degRStirlingSecond lam r (n + r) (k + r)
      = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * (-1 : R) ^ k *
          ((k.factorial : R) * degRStirlingSecond lam r (n + r) (k + r)) := by ring
    _ = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * (-1 : R) ^ k *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : R) * (-1 : R) ^ (k - j) *
              degenerateDescFactorial lam ((r + j : ℕ) : R) n := by
        rw [hst]
    _ = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          ∑ j ∈ Finset.range (k + 1),
            (k.choose j : R) * (-1 : R) ^ j *
              degenerateDescFactorial lam ((r + j : ℕ) : R) n := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          (-1 : R) ^ k *
              ((k.choose j : R) * (-1 : R) ^ (k - j) *
                degenerateDescFactorial lam ((r + j : ℕ) : R) n)
            = (k.choose j : R) * ((-1 : R) ^ k * (-1 : R) ^ (k - j)) *
                degenerateDescFactorial lam ((r + j : ℕ) : R) n := by ring
          _ = (k.choose j : R) * (-1 : R) ^ j *
                degenerateDescFactorial lam ((r + j : ℕ) : R) n := by
              rw [neg_one_pow_mul_neg_one_pow_sub hjk]

/-- **Corollary 4** (`arXiv:2202.04819`, Section 2, lines 265–270):
$$\beta_{n, \lambda}(r) = \sum_{k=0}^{n} \frac{(-1)^k}{k+1} \Delta^k (r)_{n, \lambda}.$$ -/
theorem fullyDegBernoulliEval_nat_eq_sum_fwdDiff (lam : R) (r n : ℕ) :
    fullyDegBernoulliEval lam (r : R) n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          (Δ_[1]^[k] (fun z : R ↦ degenerateDescFactorial lam z n) (r : R)) := by
  rw [fullyDegBernoulliEval_nat_eq_sum_degRStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fwdDiff_iter_degenerateDescFactorial_nat_eq_degRStirlingSecond]
  ring

/-- Representation of $\beta_{n, \lambda}(x)$ in terms of degenerate Stirling polynomials
(`Eq. (38)`):
$$\beta_{n, \lambda}(x) = \sum_{k=0}^{n} \frac{(-1)^k}{k+1} k!\, S_{2, \lambda}(n, k \mid x).$$ -/
theorem fullyDegBernoulliEval_eq_sum_degStirlingPoly (lam x : R) (n : ℕ) :
    fullyDegBernoulliEval lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          (k.factorial : R) * degStirlingPoly lam x n k := by
  rw [fullyDegBernoulliEval_eq_factorial_mul_coeff,
    fullyDegBernoulliSeries_eq_sum_degStirlingPoly, PowerSeries.coeff_mk, ← mul_assoc,
    mul_comm (n.factorial : R), algebraMap_inv_factorial_mul_factorial, one_mul]

/-- **Theorem 6** (`arXiv:2202.04819`, Section 2, lines 328–334):
$$\beta_{n, \lambda}(x) = \sum_{k=0}^{n} \frac{(-1)^k}{k+1} k!\, S_{2, \lambda}(n, k \mid x)
= \sum_{k=0}^{n} \frac{1}{k+1} \sum_{l=0}^{k} \binom{k}{l} (-1)^l (l + x)_{n, \lambda}.$$ -/
theorem fullyDegBernoulliEval_eq_sum_choose (lam x : R) (n : ℕ) :
    fullyDegBernoulliEval lam x n =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial lam ((l : R) + x) n := by
  rw [fullyDegBernoulliEval_eq_sum_degStirlingPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hst := factorial_mul_degStirlingPoly lam x n k
  calc
    (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
        (k.factorial : R) * degStirlingPoly lam x n k
      = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * (-1 : R) ^ k *
          ((k.factorial : R) * degStirlingPoly lam x n k) := by ring
    _ = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) * (-1 : R) ^ k *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : R) * (-1 : R) ^ (k - l) *
              degenerateDescFactorial lam ((l : R) + x) n := by
        rw [hst]
    _ = algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial lam ((l : R) + x) n := by
        rw [mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        calc
          (-1 : R) ^ k *
              ((k.choose l : R) * (-1 : R) ^ (k - l) * degenerateDescFactorial lam ((l : R) + x) n)
            = (k.choose l : R) * ((-1 : R) ^ k * (-1 : R) ^ (k - l)) *
                degenerateDescFactorial lam ((l : R) + x) n := by ring
          _ = (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial lam ((l : R) + x) n := by
              rw [neg_one_pow_mul_neg_one_pow_sub hlk]

/-- Unnumbered forward-difference corollary after `Eq. (39)` (`arXiv:2202.04819`, Section 2,
lines 340–342):
$$\beta_{n, \lambda}(x) = \sum_{k=0}^{n} \frac{(-1)^k}{k+1} \Delta^k (x)_{n, \lambda}.$$ -/
theorem fullyDegBernoulliEval_eq_sum_fwdDiff (lam x : R) (n : ℕ) :
    fullyDegBernoulliEval lam x n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ)) *
          (Δ_[1]^[k] (fun z : R ↦ degenerateDescFactorial lam z n) x) := by
  rw [fullyDegBernoulliEval_eq_sum_degStirlingPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fwdDiff_iter_degenerateDescFactorial (lam := lam)]
  ring

end FullyDegenerateFormulas

/-- Concrete non-vacuity and separation witness on $\mathbb{Q}$ verifying explicit evaluations of
`fullyDegBernoulliNum` and `fullyDegBernoulliEval` from Theorems 1, 3, and 6. -/
theorem exists_fullyDegBernoulli_formula_witness :
    Nontrivial ℚ ∧ fullyDegBernoulliNum (2 : ℚ) 2 = 7 / 6 ∧
      fullyDegBernoulliEval (2 : ℚ) (3 : ℕ) 2 = 7 / 6 ∧
      fullyDegBernoulliEval (2 : ℚ) 5 2 = 67 / 6 ∧
      fullyDegBernoulliEval (2 : ℚ) 5 2 ≠ fullyDegBernoulliNum (2 : ℚ) 2 := by
  have hb0 : fullyDegBernoulliNum (2 : ℚ) 2 = 7 / 6 := by
    rw [fullyDegBernoulliNum_eq_sum_choose]
    simp [Finset.sum_range_succ, degenerateDescFactorial_def]
    norm_num
  have hbr : fullyDegBernoulliEval (2 : ℚ) (3 : ℕ) 2 = 7 / 6 := by
    rw [fullyDegBernoulliEval_nat_eq_sum_choose]
    simp [Finset.sum_range_succ, degenerateDescFactorial_def]
    norm_num
  have hbx : fullyDegBernoulliEval (2 : ℚ) 5 2 = 67 / 6 := by
    rw [fullyDegBernoulliEval_eq_sum_choose]
    simp [Finset.sum_range_succ, degenerateDescFactorial_def]
    norm_num
  refine ⟨inferInstance, hb0, hbr, hbx, ?_⟩
  norm_num [hbx, hb0]

end Papers.arxiv_2202_04819
