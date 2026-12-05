module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filip Gawron and Maciej Ulas,
"Signs behaviour of sums of weighted numbers of partitions", arXiv:2202.05221 (v1),
https://arxiv.org/abs/2202.05221v1. Original paper copyright (c) 2022 Filip Gawron and Maciej Ulas,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring

/-!
# The Polynomial Euler Derivation and Its Iterates

This module formalizes the univariate polynomial differential operator
$\delta(f(t)) = t \frac{df(t)}{dt}$ as an $R$-derivation `Papers.arxiv_2202_05221.eulerDeriv R`
on `R[X]`, develops the API for its $k$-fold iterates `(Papers.arxiv_2202_05221.eulerDeriv R)^[k]`
over an arbitrary commutative semiring `R`, and establishes its linearity, degree preservation on
non-constant polynomials, iterated Leibniz product formula, polynomial coefficient-scaling
expansion,
base-change compatibility, and point evaluation expansion, together with `ℝ[X]` specializations.

## Main declarations

- **Operator definition, coefficients, monomials, base change, and evaluation**:
  - `Papers.arxiv_2202_05221.eulerDeriv`, `Papers.arxiv_2202_05221.eulerDeriv_def`,
    `Papers.arxiv_2202_05221.eulerDeriv_apply`:
    the Euler derivation $\delta(f) = X \cdot f'$ bundled as `Derivation R R[X] R[X]`.
  - `Papers.arxiv_2202_05221.coeff_eulerDeriv`, `Papers.arxiv_2202_05221.coeff_iterate_eulerDeriv`:
    coefficient action $((\delta^{[k]} f)_i = i^k f_i)$.
  - `Papers.arxiv_2202_05221.iterate_eulerDeriv_zero`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_succ'`:
    defining recursion $\delta^{(0)}(f) = f$ and $\delta^{(k+1)}(f) = \delta(\delta^{(k)}(f))$.
  - `Papers.arxiv_2202_05221.eulerDeriv_C`, `Papers.arxiv_2202_05221.eulerDeriv_zero`,
    `Papers.arxiv_2202_05221.eulerDeriv_one`, `Papers.arxiv_2202_05221.eulerDeriv_X`,
    `Papers.arxiv_2202_05221.eulerDeriv_X_pow`, `Papers.arxiv_2202_05221.eulerDeriv_monomial`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_C`, `Papers.arxiv_2202_05221.iterate_eulerDeriv_X`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_X_pow`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_monomial`:
    values of $\delta$ and $\delta^{(k)}$ on constants, powers of $X$, and monomials.
  - `Papers.arxiv_2202_05221.map_eulerDeriv`, `Papers.arxiv_2202_05221.map_iterate_eulerDeriv`:
    compatibility of $\delta$ and $\delta^{(k)}$ with `Polynomial.map` along semiring homomorphisms.
  - `Papers.arxiv_2202_05221.natDegree_eulerDeriv_le`,
    `Papers.arxiv_2202_05221.natDegree_iterate_eulerDeriv_le`,
    `Papers.arxiv_2202_05221.eval_iterate_eulerDeriv`,
    `Papers.arxiv_2202_05221.eval_iterate_eulerDeriv_of_natDegree_le`:
    degree upper bounds over any commutative semiring and evaluation expansions
    $(\delta^{(k)} f)(x) = \sum_{i=0}^{n} f_i i^k x^i$.
- **Linearity, degree preservation, iterated Leibniz rule, and polynomial expansion**:
  - `Papers.arxiv_2202_05221.iterate_eulerDeriv_add`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_smul`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_C_mul`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_sum`,
    `Papers.arxiv_2202_05221.eulerDeriv_real_linear`: linearity of $\delta$ and $\delta^{(k)}$.
  - `Papers.arxiv_2202_05221.notMem_range_C_iff_degree_pos`,
    `Papers.arxiv_2202_05221.X_pow_notMem_range_C`,
    `Papers.arxiv_2202_05221.natDegree_eulerDeriv`,
    `Papers.arxiv_2202_05221.natDegree_iterate_eulerDeriv`,
    `Papers.arxiv_2202_05221.degree_eulerDeriv_of_notMem_range_C`,
    `Papers.arxiv_2202_05221.degree_iterate_eulerDeriv_of_notMem_range_C`,
    `Papers.arxiv_2202_05221.degree_eulerDeriv_real`,
    `Papers.arxiv_2202_05221.degree_eulerDeriv_C_ne_degree`: characterization and inhabitation of
    non-constant polynomials `f ∉ Set.range C ↔ 0 < f.degree`, preservation of `degree` and
    `natDegree` under `[NoZeroDivisors R] [CharZero R]` and over `ℝ`, and sharpness on nonzero
    constants.
  - `Papers.arxiv_2202_05221.eulerDeriv_mul`, `Papers.arxiv_2202_05221.iterate_eulerDeriv_mul`,
    `iterate_eulerDeriv_real_mul`: Leibniz and iterated Leibniz product rules.
  - `Papers.arxiv_2202_05221.iterate_eulerDeriv_sum_C_mul_X_pow`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_real_sum_C_mul_X_pow`: action of $\delta^{(k)}$ on
    finite polynomial expansions $\sum_{i=0}^{n} a_i X^i$.

## Source correspondence

- `arXiv:2202.05221v1`, Section 2 (`\label{sec2}`):
  - Definition of $\delta(f(t)) = t \frac{df(t)}{dt}$ and iterates $\delta^{(0)}(f) = f$,
    $\delta^{(k)}(f) = \delta(\delta^{(k-1)}(f))$ (`main.tex` lines 114–121):
    `Papers.arxiv_2202_05221.eulerDeriv`, `Papers.arxiv_2202_05221.eulerDeriv_apply`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_zero`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_succ'`.
  - Lemma 2.1(1) (`\label{delta}`, `main.tex` line 126):
    `Papers.arxiv_2202_05221.eulerDeriv_real_linear`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_add`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_smul`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_sum`.
  - Lemma 2.1(2) (`\label{delta}`, `main.tex` line 127):
    `Papers.arxiv_2202_05221.degree_eulerDeriv_real`,
    `Papers.arxiv_2202_05221.degree_eulerDeriv_of_notMem_range_C`,
    `Papers.arxiv_2202_05221.natDegree_eulerDeriv`,
    `Papers.arxiv_2202_05221.notMem_range_C_iff_degree_pos`.
  - Lemma 2.1(3) (`\label{delta}`, `main.tex` lines 128–131):
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_mul`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_real_mul`.
  - Lemma 2.1(4) (`\label{delta}`, `main.tex` lines 132–136) and evaluation consequence
    (`main.tex` lines 142–145): `Papers.arxiv_2202_05221.iterate_eulerDeriv_sum_C_mul_X_pow`,
    `Papers.arxiv_2202_05221.iterate_eulerDeriv_real_sum_C_mul_X_pow`,
    `Papers.arxiv_2202_05221.eval_iterate_eulerDeriv`,
    `Papers.arxiv_2202_05221.eval_iterate_eulerDeriv_of_natDegree_le` (formalizing arbitrary `k : ℕ`
    as introduced on line 132 and used on lines 139 and 144, generalizing the `k = n` display on
    line 134).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_05221

open Polynomial

section Semiring

variable {R : Type*} [Semiring R]

/-- A polynomial over a semiring `R` is non-constant (`f ∉ Set.range C`) if and only if its
`WithBot ℕ`-valued degree is strictly positive (`0 < f.degree`). -/
theorem notMem_range_C_iff_degree_pos {f : R[X]} :
    f ∉ Set.range (C : R → R[X]) ↔ 0 < f.degree := by
  rw [← not_le, not_iff_not]
  refine ⟨?_, fun hf ↦ ⟨f.coeff 0, (degree_le_zero_iff.mp hf).symm⟩⟩
  rintro ⟨r, rfl⟩
  exact degree_C_le

/-- Every positive power `X ^ n` over a nontrivial semiring is non-constant
(`X ^ n ∉ Set.range C`). -/
theorem X_pow_notMem_range_C [Nontrivial R] {n : ℕ} (hn : 0 < n) :
    (X ^ n : R[X]) ∉ Set.range (C : R → R[X]) := by
  rw [notMem_range_C_iff_degree_pos, degree_X_pow]
  exact Nat.cast_pos.mpr hn

end Semiring

section CommSemiring

/-- The univariate polynomial Euler derivation $\delta(f) = X \cdot f'$ over a commutative
semiring `R`, defined as `X • derivative'`. -/
def eulerDeriv (R : Type*) [CommSemiring R] : Derivation R R[X] R[X] :=
  (X : R[X]) • (derivative' : Derivation R R[X] R[X])

/-- Defining equation of `Polynomial.eulerDeriv` as `X • derivative'`. -/
theorem eulerDeriv_def (R : Type*) [CommSemiring R] :
    eulerDeriv R = (X : R[X]) • (derivative' : Derivation R R[X] R[X]) :=
  rfl

variable {R : Type*} [CommSemiring R]

/-- Applying `Polynomial.eulerDeriv R` to `f : R[X]` multiplies `f.derivative` by `X`. -/
@[grind =]
theorem eulerDeriv_apply (f : R[X]) : eulerDeriv R f = X * f.derivative := by
  simp [eulerDeriv_def]

/-- `Polynomial.eulerDeriv R` multiplies the `i`-th coefficient of `f` by `(i : R)`. -/
@[simp, grind =]
theorem coeff_eulerDeriv (f : R[X]) (i : ℕ) :
    (eulerDeriv R f).coeff i = (i : R) * f.coeff i := by
  cases i with
  | zero => simp [eulerDeriv_apply]
  | succ j =>
    rw [eulerDeriv_apply, coeff_X_mul, coeff_derivative, mul_comm]
    push_cast
    rfl

/-- The `k`-th iterate of `Polynomial.eulerDeriv R` multiplies the `i`-th coefficient of `f` by
`(i : R) ^ k`. -/
@[simp, grind =]
theorem coeff_iterate_eulerDeriv (k : ℕ) (f : R[X]) (i : ℕ) :
    ((eulerDeriv R)^[k] f).coeff i = (i : R) ^ k * f.coeff i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_eulerDeriv, ih, pow_succ', mul_assoc]

/-- The `0`-th iterate of `Polynomial.eulerDeriv R` is the identity on `R[X]`. -/
@[simp]
theorem iterate_eulerDeriv_zero (f : R[X]) : (eulerDeriv R)^[0] f = f :=
  rfl

/-- The `(k + 1)`-st iterate of `Polynomial.eulerDeriv R` applies `eulerDeriv R` to the `k`-th
iterate. -/
theorem iterate_eulerDeriv_succ' (k : ℕ) (f : R[X]) :
    (eulerDeriv R)^[k + 1] f = eulerDeriv R ((eulerDeriv R)^[k] f) :=
  Function.iterate_succ_apply' (eulerDeriv R) k f

/-- `Polynomial.eulerDeriv R` vanishes on constant polynomials `C a`. -/
@[grind =]
theorem eulerDeriv_C (a : R) : eulerDeriv R (C a) = 0 :=
  derivation_C (eulerDeriv R) a

/-- On any nonzero constant polynomial `C a` (`a ≠ 0`), `Polynomial.eulerDeriv R` strictly drops
the `WithBot ℕ`-valued `degree` from `0` to `⊥`, showing sharpness of `f ∉ Set.range C`. -/
theorem degree_eulerDeriv_C_ne_degree {a : R} (ha : a ≠ 0) :
    (eulerDeriv R (C a)).degree ≠ (C a).degree := by
  rw [eulerDeriv_C, degree_zero, degree_C ha]
  exact WithBot.bot_ne_zero

/-- `Polynomial.eulerDeriv R` maps `0` to `0`. -/
@[grind =]
theorem eulerDeriv_zero : eulerDeriv R 0 = 0 :=
  map_zero (eulerDeriv R)

/-- `Polynomial.eulerDeriv R` maps `1` to `0`. -/
@[grind =]
theorem eulerDeriv_one : eulerDeriv R 1 = 0 :=
  (eulerDeriv R).map_one_eq_zero

/-- `Polynomial.eulerDeriv R` fixes the indeterminate `X`. -/
@[simp, grind =]
theorem eulerDeriv_X : eulerDeriv R X = X := by
  simp [eulerDeriv_apply]

/-- `Polynomial.eulerDeriv R` scales `X ^ i` by `C (i : R)`. -/
@[grind =]
theorem eulerDeriv_X_pow (i : ℕ) : eulerDeriv R (X ^ i) = C (i : R) * X ^ i := by
  ext j
  simp only [coeff_eulerDeriv, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]

/-- `Polynomial.eulerDeriv R` scales `monomial i a` by `(i : R)`. -/
@[simp]
theorem eulerDeriv_monomial (i : ℕ) (a : R) :
    eulerDeriv R (monomial i a) = monomial i ((i : R) * a) := by
  ext j
  simp only [coeff_eulerDeriv, coeff_monomial, Finsupp.single_apply]
  split_ifs with h <;> simp [h]

/-- Any positive iterate of `Polynomial.eulerDeriv R` vanishes on constant polynomials `C a`. -/
@[simp]
theorem iterate_eulerDeriv_C {k : ℕ} (hk : 0 < k) (a : R) :
    (eulerDeriv R)^[k] (C a) = 0 := by
  ext i
  rw [coeff_iterate_eulerDeriv, coeff_C]
  split_ifs with hi
  · subst hi
    simp [zero_pow hk.ne']
  · simp

/-- Every iterate of `Polynomial.eulerDeriv R` fixes the indeterminate `X`. -/
@[simp]
theorem iterate_eulerDeriv_X (k : ℕ) : (eulerDeriv R)^[k] X = X := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_eulerDeriv_succ', ih, eulerDeriv_X]

/-- The `k`-th iterate of `Polynomial.eulerDeriv R` maps `X ^ i` to `C ((i : R) ^ k) * X ^ i`. -/
@[simp]
theorem iterate_eulerDeriv_X_pow (k i : ℕ) :
    (eulerDeriv R)^[k] (X ^ i) = C ((i : R) ^ k) * X ^ i := by
  ext j
  simp only [coeff_iterate_eulerDeriv, coeff_C_mul, coeff_X_pow]
  split_ifs with h <;> simp [h]

/-- The `k`-th iterate of `Polynomial.eulerDeriv R` scales `monomial i a` by `(i : R) ^ k`. -/
@[simp]
theorem iterate_eulerDeriv_monomial (k i : ℕ) (a : R) :
    (eulerDeriv R)^[k] (monomial i a) = monomial i ((i : R) ^ k * a) := by
  ext j
  simp only [coeff_iterate_eulerDeriv, coeff_monomial, Finsupp.single_apply]
  split_ifs with h <;> simp [h]

/-- `Polynomial.eulerDeriv` commutes with `Polynomial.map` along any semiring homomorphism. -/
@[simp]
theorem map_eulerDeriv {S : Type*} [CommSemiring S] (φ : R →+* S) (f : R[X]) :
    (eulerDeriv R f).map φ = eulerDeriv S (f.map φ) := by
  ext i
  simp

/-- All iterates of `Polynomial.eulerDeriv` commute with `Polynomial.map` along any semiring
homomorphism. -/
@[simp]
theorem map_iterate_eulerDeriv {S : Type*} [CommSemiring S] (φ : R →+* S) (k : ℕ) (f : R[X]) :
    ((eulerDeriv R)^[k] f).map φ = (eulerDeriv S)^[k] (f.map φ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_eulerDeriv_succ', iterate_eulerDeriv_succ', map_eulerDeriv, ih]

/-- Applying `Polynomial.eulerDeriv R` does not increase `natDegree`. -/
theorem natDegree_eulerDeriv_le (f : R[X]) : (eulerDeriv R f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_eulerDeriv, coeff_eq_zero_of_natDegree_lt hi, mul_zero]

/-- Iterating `Polynomial.eulerDeriv R` does not increase `natDegree`. -/
theorem natDegree_iterate_eulerDeriv_le (k : ℕ) (f : R[X]) :
    ((eulerDeriv R)^[k] f).natDegree ≤ f.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_iterate_eulerDeriv, coeff_eq_zero_of_natDegree_lt hi, mul_zero]

/-- Point evaluation of `(eulerDeriv R)^[k] f` expanded over `Finset.range (n + 1)` whenever
`f.natDegree ≤ n`. -/
theorem eval_iterate_eulerDeriv_of_natDegree_le {n : ℕ} (k : ℕ) {f : R[X]}
    (hf : f.natDegree ≤ n) (x : R) :
    ((eulerDeriv R)^[k] f).eval x =
      ∑ i ∈ Finset.range (n + 1), f.coeff i * (i : R) ^ k * x ^ i := by
  have hlt : ((eulerDeriv R)^[k] f).natDegree < n + 1 :=
    Nat.lt_succ_of_le ((natDegree_iterate_eulerDeriv_le k f).trans hf)
  rw [eval_eq_sum_range' hlt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coeff_iterate_eulerDeriv, mul_comm ((i : R) ^ k) (f.coeff i)]

/-- Point evaluation of `(eulerDeriv R)^[k] f` expanded over `Finset.range (f.natDegree + 1)`. -/
theorem eval_iterate_eulerDeriv (k : ℕ) (f : R[X]) (x : R) :
    ((eulerDeriv R)^[k] f).eval x =
      ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * (i : R) ^ k * x ^ i :=
  eval_iterate_eulerDeriv_of_natDegree_le k le_rfl x

/-- Iterates of `Polynomial.eulerDeriv R` preserve addition. -/
@[grind =]
theorem iterate_eulerDeriv_add (k : ℕ) (f g : R[X]) :
    (eulerDeriv R)^[k] (f + g) = (eulerDeriv R)^[k] f + (eulerDeriv R)^[k] g :=
  iterate_map_add (eulerDeriv R) k f g

/-- Iterates of `Polynomial.eulerDeriv R` commute with `R`-scalar multiplication. -/
@[simp]
theorem iterate_eulerDeriv_smul (k : ℕ) (r : R) (f : R[X]) :
    (eulerDeriv R)^[k] (r • f) = r • (eulerDeriv R)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_eulerDeriv_succ', ih, (eulerDeriv R).map_smul, iterate_eulerDeriv_succ']

/-- Iterates of `Polynomial.eulerDeriv R` commute with left multiplication by `C r`. -/
@[simp]
theorem iterate_eulerDeriv_C_mul (k : ℕ) (r : R) (f : R[X]) :
    (eulerDeriv R)^[k] (C r * f) = C r * (eulerDeriv R)^[k] f := by
  simp_rw [← smul_eq_C_mul, iterate_eulerDeriv_smul]

/-- Iterates of `Polynomial.eulerDeriv R` distribute over finite sums. -/
theorem iterate_eulerDeriv_sum {ι : Type*} (k : ℕ) (s : Finset ι) (f : ι → R[X]) :
    (eulerDeriv R)^[k] (∑ i ∈ s, f i) = ∑ i ∈ s, (eulerDeriv R)^[k] (f i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_eulerDeriv_succ', ih, map_sum]
    simp_rw [iterate_eulerDeriv_succ']

/-- Leibniz product rule for `Polynomial.eulerDeriv R`. -/
theorem eulerDeriv_mul (f g : R[X]) :
    eulerDeriv R (f * g) = eulerDeriv R f * g + f * eulerDeriv R g := by
  rw [(eulerDeriv R).leibniz f g, smul_eq_mul, smul_eq_mul, mul_comm g, add_comm]

/-- Iterated Leibniz rule for `Polynomial.eulerDeriv R`:
$\delta^{(k)}(f g) = \sum_{i=0}^{k} \binom{k}{i} \delta^{(i)}(f) \delta^{(k-i)}(g)$. -/
theorem iterate_eulerDeriv_mul (k : ℕ) (f g : R[X]) :
    (eulerDeriv R)^[k] (f * g) =
      ∑ i ∈ Finset.range (k + 1),
        k.choose i • ((eulerDeriv R)^[i] f * (eulerDeriv R)^[k - i] g) := by
  ext n
  rw [coeff_iterate_eulerDeriv, coeff_mul, Finset.mul_sum, finsetSum_coeff]
  simp_rw [nsmul_eq_mul, ← C_eq_natCast, coeff_C_mul, coeff_mul, Finset.mul_sum,
    coeff_iterate_eulerDeriv]
  have hswap :
      (∑ uv ∈ Finset.antidiagonal n, (n : R) ^ k * (f.coeff uv.1 * g.coeff uv.2)) =
        ∑ uv ∈ Finset.antidiagonal n,
          ∑ i ∈ Finset.range (k + 1),
            (k.choose i : R) * (((uv.1 : R) ^ i * f.coeff uv.1) *
              ((uv.2 : R) ^ (k - i) * g.coeff uv.2)) := by
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [← huv, Nat.cast_add, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hswap, Finset.sum_comm]

/-- Action of `(eulerDeriv R)^[k]` on a polynomial written as
$\sum_{i=0}^{n} a_i X^i$: each coefficient $a_i$ is multiplied by $i^k$. -/
theorem iterate_eulerDeriv_sum_C_mul_X_pow (k n : ℕ) (a : ℕ → R) :
    (eulerDeriv R)^[k] (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i) =
      ∑ i ∈ Finset.range (n + 1), C (a i * (i : R) ^ k) * X ^ i := by
  rw [iterate_eulerDeriv_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iterate_eulerDeriv_C_mul, iterate_eulerDeriv_X_pow, ← mul_assoc, ← C_mul]

end CommSemiring

section NoZeroDivisorsCharZero

variable {R : Type*} [CommSemiring R] [NoZeroDivisors R] [CharZero R]

/-- Over a characteristic-zero commutative semiring without zero divisors, `Polynomial.eulerDeriv R`
preserves `natDegree`. -/
@[simp]
theorem natDegree_eulerDeriv {f : R[X]} : (eulerDeriv R f).natDegree = f.natDegree := by
  rcases eq_zero_or_pos f.natDegree with h0 | hpos
  · exact Nat.eq_zero_of_le_zero ((natDegree_eulerDeriv_le f).trans h0.le) |>.trans h0.symm
  · refine le_antisymm (natDegree_eulerDeriv_le f) (le_natDegree_of_ne_zero ?_)
    rw [coeff_eulerDeriv]
    have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hpos
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') (leadingCoeff_ne_zero.mpr hf0)

/-- Over a characteristic-zero commutative semiring without zero divisors, all iterates of
`Polynomial.eulerDeriv R` preserve `natDegree`. -/
@[simp]
theorem natDegree_iterate_eulerDeriv (k : ℕ) {f : R[X]} :
    ((eulerDeriv R)^[k] f).natDegree = f.natDegree := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_eulerDeriv_succ', natDegree_eulerDeriv, ih]

/-- Over a characteristic-zero commutative semiring without zero divisors, `Polynomial.eulerDeriv R`
preserves the `WithBot ℕ`-valued `degree` of every non-constant polynomial (`f ∉ Set.range C`). -/
theorem degree_eulerDeriv_of_notMem_range_C {f : R[X]} (hf : f ∉ Set.range (C : R → R[X])) :
    (eulerDeriv R f).degree = f.degree := by
  have hdeg : 0 < f.degree := notMem_range_C_iff_degree_pos.mp hf
  have hndeg : 0 < f.natDegree := natDegree_pos_iff_degree_pos.mpr hdeg
  have hf0 : f ≠ 0 := ne_zero_of_natDegree_gt hndeg
  have hef0 : eulerDeriv R f ≠ 0 := by
    refine ne_zero_of_natDegree_gt (n := 0) ?_
    rwa [natDegree_eulerDeriv]
  rw [degree_eq_natDegree hef0, degree_eq_natDegree hf0, natDegree_eulerDeriv]

/-- Over a characteristic-zero commutative semiring without zero divisors, all iterates of
`Polynomial.eulerDeriv R` preserve the `degree` of every non-constant polynomial. -/
theorem degree_iterate_eulerDeriv_of_notMem_range_C (k : ℕ) {f : R[X]}
    (hf : f ∉ Set.range (C : R → R[X])) :
    ((eulerDeriv R)^[k] f).degree = f.degree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_eulerDeriv_succ', degree_eulerDeriv_of_notMem_range_C, ih]
    rwa [notMem_range_C_iff_degree_pos, ih, ← notMem_range_C_iff_degree_pos]

end NoZeroDivisorsCharZero

section Real

/-- `ℝ`-linearity of the Euler operator $\delta$ on `ℝ[X]`:
$\delta(u f + v g) = u \delta(f) + v \delta(g)$ for all $u, v \in \mathbb{R}$ and
$f, g \in \mathbb{R}[X]$. -/
theorem eulerDeriv_real_linear (u v : ℝ) (f g : ℝ[X]) :
    eulerDeriv ℝ (u • f + v • g) = u • eulerDeriv ℝ f + v • eulerDeriv ℝ g := by
  rw [map_add, (eulerDeriv ℝ).map_smul, (eulerDeriv ℝ).map_smul]

/-- Degree preservation of $\delta$ on non-constant real polynomials: if
$f \in \mathbb{R}[X] \setminus \mathbb{R}$, then $\deg \delta(f) = \deg f$. -/
theorem degree_eulerDeriv_real {f : ℝ[X]} (hf : f ∉ Set.range (C : ℝ → ℝ[X])) :
    (eulerDeriv ℝ f).degree = f.degree :=
  degree_eulerDeriv_of_notMem_range_C hf

/-- Iterated Leibniz rule for $\delta$ on `ℝ[X]`:
$\delta^{(k)}(f g) = \sum_{i=0}^{k} \binom{k}{i} \delta^{(i)}(f) \delta^{(k-i)}(g)$. -/
theorem iterate_eulerDeriv_real_mul (k : ℕ) (f g : ℝ[X]) :
    (eulerDeriv ℝ)^[k] (f * g) =
      ∑ i ∈ Finset.range (k + 1),
        k.choose i • ((eulerDeriv ℝ)^[i] f * (eulerDeriv ℝ)^[k - i] g) :=
  iterate_eulerDeriv_mul k f g

/-- Action of $\delta^{(k)}$ on a real polynomial expansion $\sum_{i=0}^{n} a_i X^i$:
$\delta^{(k)}\!\left(\sum_{i=0}^{n} a_i X^i\right) = \sum_{i=0}^{n} a_i i^k X^i$. -/
theorem iterate_eulerDeriv_real_sum_C_mul_X_pow (k n : ℕ) (a : ℕ → ℝ) :
    (eulerDeriv ℝ)^[k] (∑ i ∈ Finset.range (n + 1), C (a i) * X ^ i) =
      ∑ i ∈ Finset.range (n + 1), C (a i * (i : ℝ) ^ k) * X ^ i :=
  iterate_eulerDeriv_sum_C_mul_X_pow k n a

end Real

end Papers.arxiv_2202_05221
end
