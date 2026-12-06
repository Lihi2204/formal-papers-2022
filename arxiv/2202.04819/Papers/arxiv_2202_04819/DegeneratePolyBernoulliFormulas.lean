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

/-!
# Explicit Stirling and Binomial Formulas for Degenerate Poly-Bernoulli Polynomials

Formalization of `Eqs. (46)–(50)` and **Theorems 7–10** in Section 2 of Kim–Kim
(`arXiv:2202.04819`), deriving explicit representations of the degenerate poly-Bernoulli
polynomials $\beta_{n, \lambda}^{(p)}(x)$ and their negative-integer evaluations
$\beta_{n, \lambda}^{(p)}(-r)$ in terms of degenerate Stirling polynomials
$S_{2, -\lambda}(n, k \mid x - k)$, degenerate Stirling numbers $S_{2, \lambda}(j, k)$, and
degenerate $r$-Stirling numbers $S_{2, \lambda}^{(r)}(n + r, k + r)$.

## Main declarations

- **Degenerate Stirling polynomial expansion (`Eq. (46)`, `Theorem 7`)**:
  `degPolyBernoulliSeries_eq_sum_degStirlingPoly`,
  `degPolyBernoulliEval_eq_sum_degStirlingPoly`,
  `degPolyBernoulliEval_eq_sum_degStirlingPoly_of_isUnit`,
  `degPolyBernoulliEval_eq_sum_degStirlingPoly_of_ne_zero`.
- **Alternating binomial falling-factorial expansion (`Eq. (47)`, `Theorem 8`)**:
  `factorial_mul_degStirlingPoly_neg_sub`, `degStirlingPoly_neg_sub_eq_sum_choose`,
  `degPolyBernoulliEval_eq_sum_choose`, `degPolyBernoulliEval_eq_sum_choose_of_isUnit`,
  `degPolyBernoulliEval_eq_sum_choose_of_ne_zero`.
- **Second-kind degenerate Stirling expansion (`Eq. (48)`, `Theorem 9`)**:
  `sum_choose_neg_one_pow_degenerateDescFactorial_sub`,
  `degPolyBernoulliEval_eq_sum_degStirlingSecond`,
  `degPolyBernoulliEval_eq_sum_degStirlingSecond_of_isUnit`,
  `degPolyBernoulliEval_eq_sum_degStirlingSecond_of_ne_zero`.
- **Negative-integer evaluations (`Eqs. (49)–(50)`, `Theorem 10`)**:
  `degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond_of_isUnit`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond_of_isUnit`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond_of_ne_zero`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond_of_ne_zero`.
- **Non-vacuity witness**: `exists_degPolyBernoulli_formula_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.04819v1`):
- Section 2, Eq. `(46)` (lines 370–375):
  `degPolyBernoulliSeries_eq_sum_degStirlingPoly`.
- Section 2, Theorem 7 (lines 377–382):
  `degPolyBernoulliEval_eq_sum_degStirlingPoly`,
  `degPolyBernoulliEval_eq_sum_degStirlingPoly_of_isUnit`,
  `degPolyBernoulliEval_eq_sum_degStirlingPoly_of_ne_zero`.
- Section 2, Eq. `(47)` (lines 384–387):
  `factorial_mul_degStirlingPoly_neg_sub`, `degStirlingPoly_neg_sub_eq_sum_choose`.
- Section 2, Theorem 8 (lines 389–394):
  `degPolyBernoulliEval_eq_sum_choose`, `degPolyBernoulliEval_eq_sum_choose_of_isUnit`,
  `degPolyBernoulliEval_eq_sum_choose_of_ne_zero`.
- Section 2, Eq. `(48)` (lines 396–400):
  `sum_choose_neg_one_pow_degenerateDescFactorial_sub`.
- Section 2, Theorem 9 (lines 402–407):
  `degPolyBernoulliEval_eq_sum_degStirlingSecond`,
  `degPolyBernoulliEval_eq_sum_degStirlingSecond_of_isUnit`,
  `degPolyBernoulliEval_eq_sum_degStirlingSecond_of_ne_zero`.
- Section 2, Eqs. `(49)–(50)` and Theorem 10 (lines 409–426):
  `degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond_of_isUnit`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond_of_isUnit`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond_of_ne_zero`,
  `degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond_of_ne_zero`.

## Formalization Notes

- Theorems 7–10 write $\lambda^k (1)_{k+1, 1/\lambda}$ and $(-\lambda)^k (1)_{k+1, 1/\lambda}$,
  tacitly requiring $\lambda$ to be invertible. Each theorem is proved both in denominator-free
  form via `degInvLogCoeff` (valid for all $\lambda$) and in unit-parameter ($\lambda \in R^\times$)
  and field ($\lambda \neq 0$) forms matching $(1)_{k+1, 1/\lambda}$.
-/

public section

namespace Papers.arxiv_2202_04819

open Finset
open scoped PowerSeries

section DegeneratePolyBernoulliFormulas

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

omit [Algebra ℚ R] in
private lemma neg_one_pow_mul_neg_one_pow_sub_of_le {n j : ℕ} (hjn : j ≤ n) :
    (-1 : R) ^ j * (-1 : R) ^ (n - j) = (-1 : R) ^ n := by
  rw [← pow_add, Nat.add_sub_of_le hjn]

omit [Algebra ℚ R] in
private lemma coeff_subst_mul_of_constantCoeff_zero {f u g : R⟦X⟧}
    (hu0 : PowerSeries.constantCoeff u = 0) (n : ℕ) :
    PowerSeries.coeff n (f.subst u * g) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (u ^ k * g) := by
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hdvd : ∀ m k, m < k → PowerSeries.coeff m (u ^ k) = 0 := fun m k hmk ↦
    (PowerSeries.X_pow_dvd_iff.mp ((pow_dvd_pow PowerSeries.X (by omega : m + 1 ≤ k)).trans
      (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hu0) k))) m (Nat.lt_succ_self m)
  rw [PowerSeries.coeff_mul]
  have hp :
      ∀ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (f.subst u) * PowerSeries.coeff p.2 g =
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff k f * (PowerSeries.coeff p.1 (u ^ k) * PowerSeries.coeff p.2 g) := by
    intro p hp
    have hp1 : p.1 ≤ n := by
      have := Finset.mem_antidiagonal.mp hp
      omega
    have hfin :
        Function.support (fun k : ℕ ↦ PowerSeries.coeff k f • PowerSeries.coeff p.1 (u ^ k)) ⊆
          (Finset.range (n + 1) : Set ℕ) := by
      intro k hk
      rw [Function.mem_support] at hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hnk
      push Not at hnk
      exact hk (by rw [hdvd p.1 k (by omega), smul_zero])
    rw [PowerSeries.coeff_subst' hsub, finsum_eq_sum_of_support_subset _ hfin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl hp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum, ← PowerSeries.coeff_mul]

/-! ### `Eq. (46)` and Theorem 7: degenerate Stirling polynomial expansion -/

private lemma one_sub_evalNegHom_degExp_one (lam : R) :
    1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1) =
      PowerSeries.degExp (-lam) (-1) * (PowerSeries.degExp (-lam) 1 - 1) := by
  rw [evalNegHom_degExp, mul_sub, mul_one, ← PowerSeries.degExp_add, neg_add_cancel,
    PowerSeries.degExp_zero_right]

private lemma degExp_neg_one_pow (lam : R) (k : ℕ) :
    (PowerSeries.degExp (-lam) (-1)) ^ k = PowerSeries.degExp (-lam) (-(k : R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_succ, neg_add]

private lemma one_sub_evalNegHom_degExp_one_pow_mul_degExp (lam x : R) (k : ℕ) :
    (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) ^ k *
        PowerSeries.evalNegHom (PowerSeries.degExp lam (-x)) =
      (PowerSeries.degExp (-lam) 1 - 1) ^ k * PowerSeries.degExp (-lam) (x - (k : R)) := by
  rw [one_sub_evalNegHom_degExp_one, mul_pow, degExp_neg_one_pow, evalNegHom_degExp, neg_neg]
  calc
    PowerSeries.degExp (-lam) (-(k : R)) * (PowerSeries.degExp (-lam) 1 - 1) ^ k *
        PowerSeries.degExp (-lam) x
      = (PowerSeries.degExp (-lam) 1 - 1) ^ k *
          (PowerSeries.degExp (-lam) x * PowerSeries.degExp (-lam) (-(k : R))) := by ring
    _ = (PowerSeries.degExp (-lam) 1 - 1) ^ k * PowerSeries.degExp (-lam) (x - (k : R)) := by
          rw [← PowerSeries.degExp_add, ← sub_eq_add_neg]

private lemma coeff_one_sub_evalNegHom_degExp_one_pow_mul_degExp (lam x : R) (n k : ℕ) :
    PowerSeries.coeff n
        ((1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) ^ k *
          PowerSeries.evalNegHom (PowerSeries.degExp lam (-x))) =
      (k.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        degStirlingPoly (-lam) (x - (k : R)) n k := by
  rw [one_sub_evalNegHom_degExp_one_pow_mul_degExp]
  have hcoeff :=
    coeff_inv_factorial_mul_degExp_sub_one_pow_mul_degExp (-lam) (x - (k : R)) n k
  rw [smul_mul_assoc, PowerSeries.coeff_smul, smul_eq_mul] at hcoeff
  have h0 := congrArg ((k.factorial : R) * ·) hcoeff
  rw [← mul_assoc, mul_comm (k.factorial : R), algebraMap_inv_factorial_mul_factorial,
    one_mul] at h0
  rwa [← mul_assoc] at h0

/-- `Eq. (46)`: formal exponential generating series expansion of degenerate poly-Bernoulli
polynomials in terms of degenerate Stirling polynomials $S_{2, -\lambda}(n, k \mid x - k)$:
$$\frac{\mathrm{Li}_{p, \lambda}(1 - e_\lambda(-X))}{1 - e_\lambda(-X)} e_\lambda^{-x}(-X)
= \sum_{n=0}^{\infty} \left(\sum_{k=0}^n
  \frac{(-1)^k\, \mathrm{degInvLogCoeff}_\lambda(k + 1)}{(k + 1)^p}
  S_{2, -\lambda}(n, k \mid x - k)\right) \frac{X^n}{n!}.$$ -/
theorem degPolyBernoulliSeries_eq_sum_degStirlingPoly (lam x : R) (p : ℤ) :
    degPolyBernoulliSeries lam x p =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : R) ^ k * degInvLogCoeff lam (k + 1) *
              algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
              degStirlingPoly (-lam) (x - (k : R)) n k := by
  have hu0 :
      PowerSeries.constantCoeff (1 - PowerSeries.evalNegHom (PowerSeries.degExp lam 1)) = 0 := by
    rw [map_sub, map_one, evalNegHom_degExp, PowerSeries.constantCoeff_degExp, sub_self]
  ext n
  rw [degPolyBernoulliSeries_def, coeff_subst_mul_of_constantCoeff_zero hu0, PowerSeries.coeff_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_degPolylogDivX, coeff_degPolylogSeries_succ,
    coeff_one_sub_evalNegHom_degExp_one_pow_mul_degExp]
  have hq :
      algebraMap ℚ R (1 / ((k.factorial : ℚ) * ((k + 1 : ℕ) : ℚ) ^ p)) * (k.factorial : R) =
        algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) := by
    have hdiv :
        (1 / ((k.factorial : ℚ) * ((k + 1 : ℕ) : ℚ) ^ p)) =
          (1 / ((k + 1 : ℕ) : ℚ) ^ p) * (1 / (k.factorial : ℚ)) := by ring
    rw [hdiv, map_mul, mul_assoc, algebraMap_inv_factorial_mul_factorial, mul_one]
  calc
    (-1 : R) ^ k * degInvLogCoeff lam (k + 1) *
          algebraMap ℚ R (1 / ((k.factorial : ℚ) * ((k + 1 : ℕ) : ℚ) ^ p)) *
        ((k.factorial : R) * algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          degStirlingPoly (-lam) (x - (k : R)) n k)
      = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((-1 : R) ^ k * degInvLogCoeff lam (k + 1) *
            (algebraMap ℚ R (1 / ((k.factorial : ℚ) * ((k + 1 : ℕ) : ℚ) ^ p)) *
              (k.factorial : R)) *
            degStirlingPoly (-lam) (x - (k : R)) n k) := by ring
    _ = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((-1 : R) ^ k * degInvLogCoeff lam (k + 1) *
            algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
            degStirlingPoly (-lam) (x - (k : R)) n k) := by rw [hq]

/-- **Theorem 7** (`arXiv:2202.04819`, Section 2, lines 377–382), denominator-free ring form:
for $p \in \mathbb{Z}$ and $n \in \mathbb{N}$,
$$\beta_{n, \lambda}^{(p)}(x) = \sum_{k=0}^n
  \frac{(-1)^k\, \mathrm{degInvLogCoeff}_\lambda(k + 1)}{(k + 1)^p}
  S_{2, -\lambda}(n, k \mid x - k)$$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degPolyBernoulliEval_eq_sum_degStirlingPoly (lam x : R) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x p n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * degInvLogCoeff lam (k + 1) *
          algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
          degStirlingPoly (-lam) (x - (k : R)) n k := by
  rw [degPolyBernoulliEval_eq_factorial_mul_coeff, degPolyBernoulliSeries_eq_sum_degStirlingPoly,
    PowerSeries.coeff_mk, ← mul_assoc, mul_comm (n.factorial : R),
    algebraMap_inv_factorial_mul_factorial, one_mul]

/-- **Theorem 7**, unit-parameter form: when $\lambda \in R^\times$,
$$\beta_{n, \lambda}^{(p)}(x) = \sum_{k=0}^n
  \frac{(-\lambda)^k (1)_{k + 1, \lambda^{-1}}}{(k + 1)^p}
  S_{2, -\lambda}(n, k \mid x - k).$$ -/
theorem degPolyBernoulliEval_eq_sum_degStirlingPoly_of_isUnit {lam : R} (hlam : IsUnit lam)
    (x : R) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x p n =
      ∑ k ∈ Finset.range (n + 1),
        (-lam) ^ k * degenerateDescFactorial (Ring.inverse lam) 1 (k + 1) *
          algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
          degStirlingPoly (-lam) (x - (k : R)) n k := by
  rw [degPolyBernoulliEval_eq_sum_degStirlingPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degInvLogCoeff_eq_pow_mul_degenerateDescFactorial_of_isUnit hlam (Nat.succ_pos k),
    Nat.succ_sub_one, ← mul_assoc, neg_eq_neg_one_mul lam, mul_pow, mul_assoc]

/-- **Theorem 7** (`arXiv:2202.04819`, Section 2, lines 377–382), field form: over any field $K$
of characteristic zero and $\lambda \ne 0$,
$$\beta_{n, \lambda}^{(p)}(x) = \sum_{k=0}^n
  \frac{(-\lambda)^k (1)_{k + 1, 1/\lambda}}{(k + 1)^p}
  S_{2, -\lambda}(n, k \mid x - k).$$ -/
theorem degPolyBernoulliEval_eq_sum_degStirlingPoly_of_ne_zero {K : Type*} [Field K]
    [Algebra ℚ K] {lam : K} (hlam : lam ≠ 0) (x : K) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x p n =
      ∑ k ∈ Finset.range (n + 1),
        (-lam) ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) / (((k + 1 : ℕ) : K) ^ p) *
          degStirlingPoly (-lam) (x - (k : K)) n k := by
  have hc := degPolyBernoulliEval_eq_sum_degStirlingPoly_of_isUnit (R := K) (Ne.isUnit hlam) x p n
  rw [hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Ring.inverse_eq_inv', map_div₀, map_one, map_zpow₀, map_natCast, div_eq_mul_inv, one_mul,
    ← div_eq_mul_inv]

/-! ### `Eq. (47)` and Theorem 8: alternating binomial falling-factorial expansion -/

omit [Algebra ℚ R] in
/-- Factorial-cleared `Eq. (47)`:
$$k!\, S_{2, -\lambda}(n, k \mid x - k) = \sum_{l=0}^k \binom{k}{l} (-1)^l (x - l)_{n, -\lambda}$$
over any commutative ring $R$. -/
theorem factorial_mul_degStirlingPoly_neg_sub (lam x : R) (n k : ℕ) :
    (k.factorial : R) * degStirlingPoly (-lam) (x - (k : R)) n k =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial (-lam) (x - (l : R)) n := by
  rw [factorial_mul_degStirlingPoly, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  simp only [Nat.add_sub_cancel]
  have hsub : k - (k - l) = l := Nat.sub_sub_self hlk
  have hcast : ((k - l : ℕ) : R) + (x - (k : R)) = x - (l : R) := by
    rw [Nat.cast_sub hlk]
    ring
  rw [Nat.choose_symm hlk, hsub, hcast]

/-- `Eq. (47)`:
$$S_{2, -\lambda}(n, k \mid x - k) = \frac{1}{k!} \sum_{l=0}^k \binom{k}{l} (-1)^l
(x - l)_{n, -\lambda}$$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degStirlingPoly_neg_sub_eq_sum_choose (lam x : R) (n k : ℕ) :
    degStirlingPoly (-lam) (x - (k : R)) n k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial (-lam) (x - (l : R)) n := by
  rw [← factorial_mul_degStirlingPoly_neg_sub, ← mul_assoc,
    algebraMap_inv_factorial_mul_factorial, one_mul]

/-- **Theorem 8** (`arXiv:2202.04819`, Section 2, lines 389–394), denominator-free ring form:
for $p \in \mathbb{Z}$ and $n \in \mathbb{N}$,
$$\beta_{n, \lambda}^{(p)}(x) = \sum_{k=0}^n
  \frac{(-1)^k\, \mathrm{degInvLogCoeff}_\lambda(k + 1)}{(k + 1)^p k!}
  \sum_{l=0}^k \binom{k}{l} (-1)^l (x - l)_{n, -\lambda}.$$ -/
theorem degPolyBernoulliEval_eq_sum_choose (lam x : R) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x p n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : R) ^ k * degInvLogCoeff lam (k + 1) *
          algebraMap ℚ R (1 / (((k + 1 : ℕ) : ℚ) ^ p * (k.factorial : ℚ))) *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial (-lam) (x - (l : R)) n := by
  rw [degPolyBernoulliEval_eq_sum_degStirlingPoly]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degStirlingPoly_neg_sub_eq_sum_choose]
  have hdiv :
      (1 / (((k + 1 : ℕ) : ℚ) ^ p * (k.factorial : ℚ))) =
        (1 / ((k + 1 : ℕ) : ℚ) ^ p) * (1 / (k.factorial : ℚ)) := by ring
  rw [hdiv, map_mul]
  ring

/-- **Theorem 8**, unit-parameter form: when $\lambda \in R^\times$,
$$\beta_{n, \lambda}^{(p)}(x) = \sum_{k=0}^n
  \frac{(-\lambda)^k (1)_{k + 1, \lambda^{-1}}}{(k + 1)^p k!}
  \sum_{l=0}^k \binom{k}{l} (-1)^l (x - l)_{n, -\lambda}.$$ -/
theorem degPolyBernoulliEval_eq_sum_choose_of_isUnit {lam : R} (hlam : IsUnit lam) (x : R)
    (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x p n =
      ∑ k ∈ Finset.range (n + 1),
        (-lam) ^ k * degenerateDescFactorial (Ring.inverse lam) 1 (k + 1) *
          algebraMap ℚ R (1 / (((k + 1 : ℕ) : ℚ) ^ p * (k.factorial : ℚ))) *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial (-lam) (x - (l : R)) n := by
  rw [degPolyBernoulliEval_eq_sum_choose]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degInvLogCoeff_eq_pow_mul_degenerateDescFactorial_of_isUnit hlam (Nat.succ_pos k),
    Nat.succ_sub_one, ← mul_assoc, neg_eq_neg_one_mul lam, mul_pow, mul_assoc]

/-- **Theorem 8** (`arXiv:2202.04819`, Section 2, lines 389–394), field form: over any field $K$
of characteristic zero and $\lambda \ne 0$,
$$\beta_{n, \lambda}^{(p)}(x) = \sum_{k=0}^n
  \frac{(-\lambda)^k (1)_{k + 1, 1/\lambda}}{(k + 1)^p k!}
  \sum_{l=0}^k \binom{k}{l} (-1)^l (x - l)_{n, -\lambda}.$$ -/
theorem degPolyBernoulliEval_eq_sum_choose_of_ne_zero {K : Type*} [Field K] [Algebra ℚ K]
    {lam : K} (hlam : lam ≠ 0) (x : K) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x p n =
      ∑ k ∈ Finset.range (n + 1),
        (-lam) ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) /
          (((k + 1 : ℕ) : K) ^ p * (k.factorial : K)) *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : K) * (-1 : K) ^ l * degenerateDescFactorial (-lam) (x - (l : K)) n := by
  have hc := degPolyBernoulliEval_eq_sum_choose_of_isUnit (R := K) (Ne.isUnit hlam) x p n
  rw [hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Ring.inverse_eq_inv', map_div₀, map_one, map_mul, map_zpow₀, map_natCast, map_natCast,
    div_eq_mul_inv, one_mul, ← div_eq_mul_inv]

/-! ### `Eq. (48)` and Theorem 9: second-kind degenerate Stirling expansion -/

omit [Algebra ℚ R] in
/-- `Eq. (48)`:
$$\sum_{l=0}^k \binom{k}{l} (-1)^l (x - l)_{n, -\lambda}
= \sum_{j=0}^n \binom{n}{j} (-1)^j (x)_{n - j, -\lambda} k!\, (-1)^k S_{2, \lambda}(j, k)$$
over any commutative ring $R$. -/
theorem sum_choose_neg_one_pow_degenerateDescFactorial_sub (lam x : R) (n k : ℕ) :
    ∑ l ∈ Finset.range (k + 1),
        (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial (-lam) (x - (l : R)) n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (-1 : R) ^ j * degenerateDescFactorial (-lam) x (n - j) *
          ((k.factorial : R) * (-1 : R) ^ k * degStirlingSecond lam j k) := by
  have hexp :
      ∀ l ∈ Finset.range (k + 1),
        (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial (-lam) (x - (l : R)) n =
          ∑ j ∈ Finset.range (n + 1),
            ((n.choose j : R) * (-1 : R) ^ j * degenerateDescFactorial (-lam) x (n - j)) *
              ((k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial lam (l : R) j) := by
    intro l _
    rw [sub_eq_add_neg, degenerateDescFactorial_add, ← Finset.sum_range_reflect, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [Nat.add_sub_cancel]
    have hsub : n - (n - j) = j := Nat.sub_sub_self hjn
    have hneg :
        degenerateDescFactorial (-lam) (-(l : R)) j =
          (-1 : R) ^ j * degenerateDescFactorial lam (l : R) j := by
      simpa [neg_one_mul] using (pow_mul_degenerateDescFactorial (-1 : R) lam (l : R) j).symm
    rw [Nat.choose_symm hjn, hsub, hneg]
    ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  have hflip :
      ∑ l ∈ Finset.range (k + 1),
          (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial lam (l : R) j =
        (-1 : R) ^ k *
          ∑ l ∈ Finset.range (k + 1),
            (k.choose l : R) * (-1 : R) ^ (k - l) * degenerateDescFactorial lam (l : R) j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    calc
      (k.choose l : R) * (-1 : R) ^ l * degenerateDescFactorial lam (l : R) j
        = (k.choose l : R) * ((-1 : R) ^ k * (-1 : R) ^ (k - l)) *
            degenerateDescFactorial lam (l : R) j := by rw [neg_one_pow_mul_neg_one_pow_sub hlk]
      _ = (-1 : R) ^ k *
            ((k.choose l : R) * (-1 : R) ^ (k - l) * degenerateDescFactorial lam (l : R) j) := by
          ring
  rw [hflip, ← factorial_mul_degStirlingSecond]
  ring

/-- **Theorem 9** (`arXiv:2202.04819`, Section 2, lines 402–407), denominator-free ring form:
for $n \in \mathbb{N}$ and $p \in \mathbb{Z}$,
$$\beta_{n, \lambda}^{(p)}(x) = \sum_{k=0}^n
  \frac{\mathrm{degInvLogCoeff}_\lambda(k + 1)}{(k + 1)^p}
  \sum_{j=0}^n \binom{n}{j} (-1)^j S_{2, \lambda}(j, k)\, (x)_{n - j, -\lambda}.$$ -/
theorem degPolyBernoulliEval_eq_sum_degStirlingSecond (lam x : R) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x p n =
      ∑ k ∈ Finset.range (n + 1),
        degInvLogCoeff lam (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : R) * (-1 : R) ^ j * degStirlingSecond lam j k *
              degenerateDescFactorial (-lam) x (n - j) := by
  rw [degPolyBernoulliEval_eq_sum_choose]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_choose_neg_one_pow_degenerateDescFactorial_sub, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsign : (-1 : R) ^ k * (-1 : R) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hdiv :
      (1 / (((k + 1 : ℕ) : ℚ) ^ p * (k.factorial : ℚ))) =
        (1 / ((k + 1 : ℕ) : ℚ) ^ p) * (1 / (k.factorial : ℚ)) := by ring
  rw [hdiv, map_mul]
  calc
    (-1 : R) ^ k * degInvLogCoeff lam (k + 1) *
          (algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
            algebraMap ℚ R (1 / (k.factorial : ℚ))) *
        ((n.choose j : R) * (-1 : R) ^ j * degenerateDescFactorial (-lam) x (n - j) *
          ((k.factorial : R) * (-1 : R) ^ k * degStirlingSecond lam j k))
      = ((-1 : R) ^ k * (-1 : R) ^ k) *
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R)) *
          (degInvLogCoeff lam (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
            ((n.choose j : R) * (-1 : R) ^ j * degStirlingSecond lam j k *
              degenerateDescFactorial (-lam) x (n - j))) := by ring
    _ = degInvLogCoeff lam (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
          ((n.choose j : R) * (-1 : R) ^ j * degStirlingSecond lam j k *
            degenerateDescFactorial (-lam) x (n - j)) := by
          rw [hsign, algebraMap_inv_factorial_mul_factorial, one_mul, one_mul]

/-- **Theorem 9**, unit-parameter form: when $\lambda \in R^\times$,
$$\beta_{n, \lambda}^{(p)}(x) = \sum_{k=0}^n
  \frac{\lambda^k (1)_{k + 1, \lambda^{-1}}}{(k + 1)^p}
  \sum_{j=0}^n \binom{n}{j} (-1)^j S_{2, \lambda}(j, k)\, (x)_{n - j, -\lambda}.$$ -/
theorem degPolyBernoulliEval_eq_sum_degStirlingSecond_of_isUnit {lam : R} (hlam : IsUnit lam)
    (x : R) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x p n =
      ∑ k ∈ Finset.range (n + 1),
        lam ^ k * degenerateDescFactorial (Ring.inverse lam) 1 (k + 1) *
          algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : R) * (-1 : R) ^ j * degStirlingSecond lam j k *
              degenerateDescFactorial (-lam) x (n - j) := by
  rw [degPolyBernoulliEval_eq_sum_degStirlingSecond]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degInvLogCoeff_eq_pow_mul_degenerateDescFactorial_of_isUnit hlam (Nat.succ_pos k),
    Nat.succ_sub_one]

/-- **Theorem 9** (`arXiv:2202.04819`, Section 2, lines 402–407), field form: over any field $K$
of characteristic zero and $\lambda \ne 0$,
$$\beta_{n, \lambda}^{(p)}(x) = \sum_{k=0}^n
  \frac{\lambda^k (1)_{k + 1, 1/\lambda}}{(k + 1)^p}
  \sum_{j=0}^n \binom{n}{j} (-1)^j S_{2, \lambda}(j, k)\, (x)_{n - j, -\lambda}.$$ -/
theorem degPolyBernoulliEval_eq_sum_degStirlingSecond_of_ne_zero {K : Type*} [Field K]
    [Algebra ℚ K] {lam : K} (hlam : lam ≠ 0) (x : K) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam x p n =
      ∑ k ∈ Finset.range (n + 1),
        lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) / (((k + 1 : ℕ) : K) ^ p) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : K) * (-1 : K) ^ j * degStirlingSecond lam j k *
              degenerateDescFactorial (-lam) x (n - j) := by
  have hc := degPolyBernoulliEval_eq_sum_degStirlingSecond_of_isUnit (R := K) (Ne.isUnit hlam) x p n
  rw [hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Ring.inverse_eq_inv', map_div₀, map_one, map_zpow₀, map_natCast, div_eq_mul_inv, one_mul,
    ← div_eq_mul_inv]

/-! ### `Eqs. (49)–(50)` and Theorem 10: negative-integer evaluations -/

omit [Algebra ℚ R] in
private lemma sum_range_choose_mul_degStirlingSecond_eq_degRStirlingSecond (lam : R) (r n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * degStirlingSecond lam j k *
          degenerateDescFactorial lam (r : R) (n - j) =
      degRStirlingSecond lam r (n + r) (k + r) := by
  rw [degRStirlingSecond_eq_sum_choose]
  symm
  refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
  intro j hj hjnot
  have hjk : j < k := by
    have hj1 := Finset.mem_range.mp hj
    rw [Finset.mem_Ico, not_and_or] at hjnot
    omega
  rw [degStirlingSecond_eq_zero_of_lt lam hjk, mul_zero, zero_mul]

/-- **Theorem 10** (`arXiv:2202.04819`, Section 2, lines 420–426), first expression in
denominator-free ring form: for $r, n \in \mathbb{N}$ and $p \in \mathbb{Z}$,
$$\beta_{n, \lambda}^{(p)}(-r) = (-1)^n \sum_{k=0}^n
  \frac{\mathrm{degInvLogCoeff}_\lambda(k + 1)}{(k + 1)^p}
  \sum_{j=0}^n \binom{n}{j} S_{2, \lambda}(j, k)\, (r)_{n - j, \lambda}.$$ -/
theorem degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond (lam : R) (r : ℕ) (p : ℤ)
    (n : ℕ) :
    degPolyBernoulliEval lam (-(r : R)) p n =
      (-1 : R) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          degInvLogCoeff lam (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : R) * degStirlingSecond lam j k *
                degenerateDescFactorial lam (r : R) (n - j) := by
  rw [degPolyBernoulliEval_eq_sum_degStirlingSecond, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_left_comm ((-1 : R) ^ n), Finset.mul_sum (a := (-1 : R) ^ n)]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hneg :
      degenerateDescFactorial (-lam) (-(r : R)) (n - j) =
        (-1 : R) ^ (n - j) * degenerateDescFactorial lam (r : R) (n - j) := by
    simpa [neg_one_mul] using (pow_mul_degenerateDescFactorial (-1 : R) lam (r : R) (n - j)).symm
  rw [hneg]
  calc
    (n.choose j : R) * (-1 : R) ^ j * degStirlingSecond lam j k *
          ((-1 : R) ^ (n - j) * degenerateDescFactorial lam (r : R) (n - j))
      = ((-1 : R) ^ j * (-1 : R) ^ (n - j)) *
          ((n.choose j : R) * degStirlingSecond lam j k *
            degenerateDescFactorial lam (r : R) (n - j)) := by ring
    _ = (-1 : R) ^ n *
          ((n.choose j : R) * degStirlingSecond lam j k *
            degenerateDescFactorial lam (r : R) (n - j)) := by
          rw [neg_one_pow_mul_neg_one_pow_sub_of_le hjn]

/-- **Theorem 10** (`arXiv:2202.04819`, Section 2, lines 420–426), second expression in
denominator-free ring form:
$$\beta_{n, \lambda}^{(p)}(-r) = (-1)^n \sum_{k=0}^n
  \frac{\mathrm{degInvLogCoeff}_\lambda(k + 1)}{(k + 1)^p}
  S_{2, \lambda}^{(r)}(n + r, k + r).$$ -/
theorem degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond (lam : R) (r : ℕ) (p : ℤ)
    (n : ℕ) :
    degPolyBernoulliEval lam (-(r : R)) p n =
      (-1 : R) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          degInvLogCoeff lam (k + 1) * algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
            degRStirlingSecond lam r (n + r) (k + r) := by
  rw [degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_range_choose_mul_degStirlingSecond_eq_degRStirlingSecond]

/-- **Theorem 10**, first expression in unit-parameter form ($\lambda \in R^\times$). -/
theorem degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond_of_isUnit {lam : R}
    (hlam : IsUnit lam) (r : ℕ) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam (-(r : R)) p n =
      (-1 : R) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          lam ^ k * degenerateDescFactorial (Ring.inverse lam) 1 (k + 1) *
            algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : R) * degStirlingSecond lam j k *
                degenerateDescFactorial lam (r : R) (n - j) := by
  rw [degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [degInvLogCoeff_eq_pow_mul_degenerateDescFactorial_of_isUnit hlam (Nat.succ_pos k),
    Nat.succ_sub_one]

/-- **Theorem 10**, second expression in unit-parameter form ($\lambda \in R^\times$). -/
theorem degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond_of_isUnit {lam : R}
    (hlam : IsUnit lam) (r : ℕ) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam (-(r : R)) p n =
      (-1 : R) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          lam ^ k * degenerateDescFactorial (Ring.inverse lam) 1 (k + 1) *
            algebraMap ℚ R (1 / ((k + 1 : ℕ) : ℚ) ^ p) *
            degRStirlingSecond lam r (n + r) (k + r) := by
  rw [degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond_of_isUnit hlam]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_range_choose_mul_degStirlingSecond_eq_degRStirlingSecond]

/-- **Theorem 10** (`arXiv:2202.04819`, Section 2, lines 420–426), first expression over a field
$K$ with $\lambda \ne 0$:
$$\beta_{n, \lambda}^{(p)}(-r) = (-1)^n \sum_{k=0}^n
  \frac{\lambda^k (1)_{k + 1, 1/\lambda}}{(k + 1)^p}
  \sum_{j=0}^n \binom{n}{j} S_{2, \lambda}(j, k)\, (r)_{n - j, \lambda}.$$ -/
theorem degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond_of_ne_zero {K : Type*} [Field K]
    [Algebra ℚ K] {lam : K} (hlam : lam ≠ 0) (r : ℕ) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam (-(r : K)) p n =
      (-1 : K) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) / (((k + 1 : ℕ) : K) ^ p) *
            ∑ j ∈ Finset.range (n + 1),
              (n.choose j : K) * degStirlingSecond lam j k *
                degenerateDescFactorial lam (r : K) (n - j) := by
  have hc :=
    degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond_of_isUnit (R := K) (Ne.isUnit hlam) r p n
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Ring.inverse_eq_inv', map_div₀, map_one, map_zpow₀, map_natCast, div_eq_mul_inv, one_mul,
    ← div_eq_mul_inv]

/-- **Theorem 10** (`arXiv:2202.04819`, Section 2, lines 420–426), second expression over a field
$K$ with $\lambda \ne 0$:
$$\beta_{n, \lambda}^{(p)}(-r) = (-1)^n \sum_{k=0}^n
  \frac{\lambda^k (1)_{k + 1, 1/\lambda}}{(k + 1)^p}
  S_{2, \lambda}^{(r)}(n + r, k + r).$$ -/
theorem degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond_of_ne_zero {K : Type*} [Field K]
    [Algebra ℚ K] {lam : K} (hlam : lam ≠ 0) (r : ℕ) (p : ℤ) (n : ℕ) :
    degPolyBernoulliEval lam (-(r : K)) p n =
      (-1 : K) ^ n *
        ∑ k ∈ Finset.range (n + 1),
          lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) / (((k + 1 : ℕ) : K) ^ p) *
            degRStirlingSecond lam r (n + r) (k + r) := by
  rw [degPolyBernoulliEval_neg_nat_eq_sum_degStirlingSecond_of_ne_zero hlam]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_range_choose_mul_degStirlingSecond_eq_degRStirlingSecond]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: Theorems 7–10 agree and evaluate non-trivially on $\mathbb{Q}$ at
$\lambda = 1/3$, $x = 5$, $r = 2$, $p = 2$, $n = 2$. -/
theorem exists_degPolyBernoulli_formula_witness :
    ∃ (lam x : ℚ) (r n : ℕ) (p : ℤ),
      lam ≠ 0 ∧
        degPolyBernoulliEval lam x p n =
          ∑ k ∈ Finset.range (n + 1),
            (-lam) ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) / (((k + 1 : ℕ) : ℚ) ^ p) *
              degStirlingPoly (-lam) (x - (k : ℚ)) n k ∧
        degPolyBernoulliEval lam (-(r : ℚ)) p n =
          (-1 : ℚ) ^ n *
            ∑ k ∈ Finset.range (n + 1),
              lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) / (((k + 1 : ℕ) : ℚ) ^ p) *
                degRStirlingSecond lam r (n + r) (k + r) := by
  refine ⟨1 / 3, 5, 2, 2, 2, by norm_num, ?_, ?_⟩
  · exact degPolyBernoulliEval_eq_sum_degStirlingPoly_of_ne_zero (by norm_num) 5 2 2
  · exact degPolyBernoulliEval_neg_nat_eq_sum_degRStirlingSecond_of_ne_zero (by norm_num) 2 2 2

end DegeneratePolyBernoulliFormulas

end Papers.arxiv_2202_04819
