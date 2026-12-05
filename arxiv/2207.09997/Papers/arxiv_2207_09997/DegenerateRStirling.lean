module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate r-stirling numbers via boson operators", arXiv:2207.09997,
   https://arxiv.org/abs/2207.09997, DOI: https://doi.org/10.1134/S1061920822040094. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Binomial
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.RStirling
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.DegenerateBell

/-!
# Degenerate $r$-Stirling Numbers of Both Kinds and Pochhammer Basis Expansions

This module develops the algebraic and polynomial foundations for degenerate rising factorials,
classical and degenerate Stirling recalls, unsigned $r$-Stirling numbers of the first kind, and
signed and unsigned degenerate $r$-Stirling numbers of both kinds over arbitrary commutative rings
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_09997.intChoose`: integer-indexed binomial coefficients extending
  `Ring.choose` by zero for negative lower indices, with natural-cast, boundary, and absorption
  identities.
- `Papers.arxiv_2207_09997.degAscFactorial`, `Papers.arxiv_2207_09997.degAscPochhammer`:
  degenerate rising factorials $\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$
  and degenerate rising Pochhammer polynomials, sign bridges to `degenerateDescFactorial`,
  Chu--Vandermonde addition, and unit-shifted expansions.
- `Papers.arxiv_2207_09997.eq_of_sum_monic_natDegree_eq`: coefficient uniqueness for monic
  degree-graded polynomial bases over arbitrary commutative rings, specialized to falling, rising,
  degenerate, and shifted degenerate Pochhammer bases.
- `Papers.arxiv_2207_09997.degStirlingFirst`,
  `Papers.arxiv_2207_09997.unsignedDegStirlingFirstBase`,
  `Papers.arxiv_2207_09997.rStirlingFirst`: degenerate Stirling numbers of the first kind
  $S_{1, \lambda}(n, k)$, unsigned degenerate Stirling numbers ${n \brack k}_\lambda$, and
  Broder's unsigned $r$-Stirling numbers of the first kind ${n \brack k}_r$.
- `Papers.arxiv_2207_09997.degRStirlingSecond`,
  `Papers.arxiv_2207_09997.unsignedDegRStirlingFirst`,
  `Papers.arxiv_2207_09997.degRStirlingFirst`: integer-indexed degenerate $r$-Stirling numbers
  of the second kind ${n \brace k}_{r, \lambda}$ and unsigned/signed degenerate $r$-Stirling
  numbers of the first kind ${n \brack k}_{r, \lambda}$ and $S_{1, \lambda}^{(r)}(n, k)$, their
  polynomial basis expansions, triangular recurrence, specializations, and two-sided matrix
  orthogonality.

## Source correspondence

Source file: `main.tex` (`arXiv:2207.09997v1`):

- Section 1, Eq. (1) (`main.tex:93`): `descPochhammer_eval_eq_sum_signedStirlingFirst`.
- Section 1, Eq. (2) (`main.tex:98`): `pow_eq_sum_stirlingSecond_descPochhammer_eval`.
- Section 1, line 102 (`main.tex:102`): `stirlingFirst_eq_neg_one_pow_mul_signedStirlingFirst`.
- Section 1, Eq. (3) (`main.tex:106`): reused via `degenerateDescFactorial`.
- Section 1, Eq. (4) (`main.tex:110`): `degStirlingFirst`, `descPochhammer_eq_sum_degStirlingFirst`,
  `descPochhammer_eval_eq_sum_degStirlingFirst`.
- Section 1, Eq. (5) (`main.tex:114`): `degenerateDescFactorial_eq_sum_degStirlingSecond_recall`.
- Section 1, Eq. (6) & lines 122, 126 (`main.tex:118–127`): `degAscFactorial`, `degAscPochhammer`,
  `unsignedDegStirlingFirstBase`, `ascPochhammer_eq_sum_unsignedDegStirlingFirstBase`,
  `ascPochhammer_eval_eq_sum_unsignedDegStirlingFirstBase`,
  `ascPochhammer_eval_eq_neg_one_pow_mul_descPochhammer_eval_neg`,
  `degAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial_neg`,
  `unsignedDegStirlingFirstBase_eq_neg_one_pow_mul_degStirlingFirst`.
- Section 1, Eq. (10) & line 158 (`main.tex:154–159`): `rStirlingFirstAux`, `rStirlingFirst`,
  `shifted_ascPochhammer_eq_sum_rStirlingFirst`, `ascPochhammer_eval_add_nat_eq_sum_rStirlingFirst`.
- Section 1, Eq. (11) (`main.tex:162`): `shifted_X_pow_eq_sum_rStirlingSecond`,
  `add_nat_pow_eq_sum_rStirlingSecond`.
- Section 1, Eq. (12) (`main.tex:166`): `unsignedDegRStirlingFirstAux`, `unsignedDegRStirlingFirst`,
  `shifted_ascPochhammer_eq_sum_unsignedDegRStirlingFirst`,
  `ascPochhammer_eval_add_nat_eq_sum_unsignedDegRStirlingFirst`.
- Section 1, Eq. (13) (`main.tex:170`): `degRStirlingSecondAux`, `degRStirlingSecond`,
  `shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond`,
  `degenerateDescFactorial_add_nat_eq_sum_degRStirlingSecond`.
- Section 1, Eq. (14) & line 178 (`main.tex:174–179`): `degRStirlingFirst`,
  `shifted_descPochhammer_eq_sum_degRStirlingFirst`,
  `descPochhammer_eval_sub_nat_eq_sum_degRStirlingFirst`,
  `descPochhammer_eval_eq_sum_degRStirlingFirst_mul_shifted`,
  `unsignedDegRStirlingFirst_add_add_eq_neg_one_pow_mul`.
- Section 2, Eq. (20) / line 243 (`main.tex:235–245`): `degRStirlingSecond_succ_recurrence`.

## Formalization Notes

None in the definitions and identities formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2207_09997

open Finset Polynomial

/-! ### 1. Integer-indexed binomial coefficients -/

/-- Integer-indexed binomial coefficient $\binom{n}{k}$ for $n, k \in \mathbb{Z}$, agreeing with
`Ring.choose n k.toNat` for $0 \le k$ and vanishing for $k < 0$. -/
def intChoose (n k : ℤ) : ℤ :=
  if 0 ≤ k then Ring.choose n k.toNat else 0

/-- Definitional unfolding of `intChoose`. -/
theorem intChoose_def (n k : ℤ) : intChoose n k = if 0 ≤ k then Ring.choose n k.toNat else 0 := rfl

/-- `intChoose n k` vanishes whenever $k < 0$. -/
@[simp, grind =]
theorem intChoose_of_neg_right {n k : ℤ} (hk : k < 0) : intChoose n k = 0 := by
  rw [intChoose_def, ite_eq_right_iff]; omega

/-- Evaluation of `intChoose` at a cast natural lower index. -/
theorem intChoose_natCast_right (n : ℤ) (k : ℕ) : intChoose n (k : ℤ) = Ring.choose n k := by
  simp [intChoose_def]

/-- On natural arguments, `intChoose` coincides with `Nat.choose`. -/
@[simp, grind =]
theorem intChoose_nat_nat (n k : ℕ) : intChoose (n : ℤ) (k : ℤ) = (n.choose k : ℤ) := by
  rw [intChoose_natCast_right, Ring.choose_natCast]

/-- Base evaluation $\binom{n}{0} = 1$ for all $n \in \mathbb{Z}$. -/
@[simp, grind =]
theorem intChoose_zero_right (n : ℤ) : intChoose n 0 = 1 := by
  simpa using intChoose_natCast_right n 0

/-- Diagonal evaluation $\binom{n}{n} = 1$ for nonnegative integers $n \ge 0$. -/
@[simp, grind =]
theorem intChoose_self {n : ℤ} (hn : 0 ≤ n) : intChoose n n = 1 := by lift n to ℕ using hn; simp

/-- Vanishing $\binom{n}{k} = 0$ for $0 \le n < k$. -/
theorem intChoose_eq_zero_of_lt {n k : ℤ} (hn : 0 ≤ n) (hnk : n < k) : intChoose n k = 0 := by
  have hk : 0 ≤ k := by omega
  lift n to ℕ using hn; lift k to ℕ using hk
  rw [intChoose_nat_nat, Nat.choose_eq_zero_of_lt (by exact_mod_cast hnk), Nat.cast_zero]

/-- Product $k \binom{k - 1}{k} = 0$ for all $k \ge 0$. -/
theorem mul_intChoose_sub_one_self {k : ℤ} (hk : 0 ≤ k) : k * intChoose (k - 1) k = 0 := by
  rcases eq_or_lt_of_le hk with rfl | hpos
  · simp
  · rw [intChoose_eq_zero_of_lt (by omega) (by omega), mul_zero]

/-- Absorption identity $(k + 1) \binom{n}{k + 1} = n \binom{n - 1}{k}$ for $n \in \mathbb{Z}$ and
$0 \le k$. -/
theorem mul_intChoose_succ_right (n : ℤ) {k : ℤ} (hk : 0 ≤ k) :
    (k + 1) * intChoose n (k + 1) = n * intChoose (n - 1) k := by
  lift k to ℕ using hk
  rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; rfl,
    intChoose_natCast_right, intChoose_natCast_right]
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose n (k + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose (n - 1) k
  rw [← eval_eq_smeval, nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul] at h1
  rw [← eval_eq_smeval, nsmul_eq_mul] at h2
  have hpoch : (descPochhammer ℤ (k + 1)).eval n = n * (descPochhammer ℤ k).eval (n - 1) := by
    rw [descPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_sub, eval_X, eval_one]
  rw [hpoch, h2] at h1
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial : ℤ) ≠ 0)
  push_cast at h1 ⊢; linarith

/-! ### 2. Degenerate rising factorials and Pochhammer polynomials -/

section DegAscFactorial

variable {R : Type*} [CommRing R]

/-- The degenerate rising factorial
$\langle x \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (x + k\lambda)$ in a commutative ring $R$. -/
def degAscFactorial (lam x : R) (n : ℕ) : R := ∏ k ∈ Finset.range n, (x + (k : R) * lam)

/-- Definitional unfolding of `degAscFactorial`. -/
theorem degAscFactorial_def (lam x : R) (n : ℕ) :
    degAscFactorial lam x n = ∏ k ∈ Finset.range n, (x + (k : R) * lam) := rfl

/-- Base evaluation $\langle x \rangle_{0, \lambda} = 1$. -/
@[simp, grind =]
theorem degAscFactorial_zero (lam x : R) : degAscFactorial lam x 0 = 1 := by
  simp [degAscFactorial_def]

/-- Successor recurrence $\langle x \rangle_{n + 1, \lambda} =
\langle x \rangle_{n, \lambda} (x + n\lambda)$. -/
theorem degAscFactorial_succ (lam x : R) (n : ℕ) :
    degAscFactorial lam x (n + 1) = degAscFactorial lam x n * (x + (n : R) * lam) := by
  simp [degAscFactorial_def, Finset.prod_range_succ]

/-- Degree-one evaluation $\langle x \rangle_{1, \lambda} = x$. -/
@[simp, grind =]
theorem degAscFactorial_one (lam x : R) : degAscFactorial lam x 1 = x := by
  simp [degAscFactorial_succ]

/-- At $\lambda = 0$, $\langle x \rangle_{n, 0} = x^n$. -/
@[simp, grind =]
theorem degAscFactorial_zero_left (x : R) (n : ℕ) : degAscFactorial (0 : R) x n = x ^ n := by
  simp [degAscFactorial_def]

/-- At $\lambda = 1$, $\langle x \rangle_{n, 1}$ agrees with `(ascPochhammer R n).eval x`. -/
@[simp, grind =]
theorem degAscFactorial_one_left (x : R) (n : ℕ) :
    degAscFactorial (1 : R) x n = (ascPochhammer R n).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degAscFactorial_succ, ih, ascPochhammer_succ_right, eval_mul, eval_add, eval_X,
      eval_natCast, mul_one]

/-- Ring homomorphisms preserve degenerate rising factorials. -/
theorem RingHom.map_degAscFactorial {S : Type*} [CommRing S] (f : R →+* S) (lam x : R) (n : ℕ) :
    f (degAscFactorial lam x n) = degAscFactorial (f lam) (f x) n := by
  simp [degAscFactorial_def, map_prod]

/-- Sign relation $\langle x \rangle_{n, \lambda} = (-1)^n (-x)_{n, \lambda}$. -/
theorem degAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial_neg (lam x : R) (n : ℕ) :
    degAscFactorial lam x n = (-1 : R) ^ n * degenerateDescFactorial lam (-x) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degAscFactorial_succ, degenerateDescFactorial_succ, ih, pow_succ]; ring

/-- Converse sign relation $(-x)_{n, \lambda} = (-1)^n \langle x \rangle_{n, \lambda}$. -/
theorem degenerateDescFactorial_neg_eq (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam (-x) n = (-1 : R) ^ n * degAscFactorial lam x n := by
  rw [degAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial_neg, ← mul_assoc, ← mul_pow]; simp

/-- Unit-argument sign evaluation $(-1)_{n, \lambda} = (-1)^n \langle 1 \rangle_{n, \lambda}$. -/
theorem degenerateDescFactorial_neg_one (lam : R) (n : ℕ) :
    degenerateDescFactorial lam (-1 : R) n = (-1 : R) ^ n * degAscFactorial lam (1 : R) n :=
  degenerateDescFactorial_neg_eq lam 1 n

/-- Classical rising-to-falling sign bridge $\langle x \rangle_n = (-1)^n (-x)_n$. -/
theorem ascPochhammer_eval_eq_neg_one_pow_mul_descPochhammer_eval_neg (x : R) (n : ℕ) :
    (ascPochhammer R n).eval x = (-1 : R) ^ n * (descPochhammer R n).eval (-x) := by
  rw [← degAscFactorial_one_left, ← degenerateDescFactorial_one_left]
  exact degAscFactorial_eq_neg_one_pow_mul_degenerateDescFactorial_neg 1 x n

/-- Negated-parameter bridge $\langle x \rangle_{n, \lambda} = (x)_{n, -\lambda}$. -/
theorem degAscFactorial_eq_degenerateDescFactorial_neg_left (lam x : R) (n : ℕ) :
    degAscFactorial lam x n = degenerateDescFactorial (-lam) x n := by
  simp [degAscFactorial_def, degenerateDescFactorial_def, sub_eq_add_neg]

/-- Chu--Vandermonde addition formula for degenerate rising factorials. -/
theorem degAscFactorial_add (lam x y : R) (n : ℕ) :
    degAscFactorial lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * degAscFactorial lam x k * degAscFactorial lam y (n - k) := by
  simp_rw [degAscFactorial_eq_degenerateDescFactorial_neg_left]
  exact degenerateDescFactorial_add (-lam) x y n

/-- Unit-shifted falling factorial expansion $(x - 1)_{k, \lambda} = \sum_{m=0}^{k} \binom{k}{m}
(-1)^{k - m} \langle 1 \rangle_{k - m, \lambda} (x)_{m, \lambda}$. -/
theorem degenerateDescFactorial_sub_one_eq_sum (lam x : R) (k : ℕ) :
    degenerateDescFactorial lam (x - 1) k =
      ∑ m ∈ Finset.range (k + 1),
        (k.choose m : R) * (-1 : R) ^ (k - m) *
          degAscFactorial lam (1 : R) (k - m) * degenerateDescFactorial lam x m := by
  rw [sub_eq_add_neg, degenerateDescFactorial_add]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [degenerateDescFactorial_neg_one]; ring

end DegAscFactorial

section DegAscPochhammer

variable (R : Type*) [CommRing R]

/-- The degenerate rising Pochhammer polynomial
$\langle X \rangle_{n, \lambda} = \prod_{k=0}^{n-1} (X + k\lambda) \in R[X]$. -/
noncomputable def degAscPochhammer (lam : R) (n : ℕ) : R[X] :=
  ∏ k ∈ Finset.range n, (X + C ((k : R) * lam))

/-- Definitional unfolding of `degAscPochhammer`. -/
theorem degAscPochhammer_def (lam : R) (n : ℕ) :
    degAscPochhammer R lam n = ∏ k ∈ Finset.range n, (X + C ((k : R) * lam)) := rfl

/-- At $\lambda = 0$, $\langle X \rangle_{n, 0} = X^n$. -/
@[simp, grind =]
theorem degAscPochhammer_zero_left (n : ℕ) : degAscPochhammer R 0 n = X ^ n := by
  simp [degAscPochhammer_def]

/-- At $\lambda = 1$, $\langle X \rangle_{n, 1} = \mathrm{ascPochhammer}\, R\, n$. -/
@[simp, grind =]
theorem degAscPochhammer_one_left (n : ℕ) : degAscPochhammer R 1 n = ascPochhammer R n := by
  induction n with
  | zero => simp [degAscPochhammer_def]
  | succ n ih =>
    rw [degAscPochhammer_def, Finset.prod_range_succ, ← degAscPochhammer_def, ih,
      ascPochhammer_succ_right, mul_one, map_natCast]

variable {R}

/-- Base polynomial evaluation $\langle X \rangle_{0, \lambda} = 1$. -/
@[simp, grind =]
theorem degAscPochhammer_zero (lam : R) : degAscPochhammer R lam 0 = 1 := by
  simp [degAscPochhammer_def]

/-- Successor recurrence $\langle X \rangle_{n + 1, \lambda} =
\langle X \rangle_{n, \lambda} (X + n\lambda)$ in $R[X]$. -/
theorem degAscPochhammer_succ (lam : R) (n : ℕ) :
    degAscPochhammer R lam (n + 1) = degAscPochhammer R lam n * (X + C ((n : R) * lam)) := by
  simp [degAscPochhammer_def, Finset.prod_range_succ]

/-- Degree-one evaluation $\langle X \rangle_{1, \lambda} = X$. -/
@[simp, grind =]
theorem degAscPochhammer_one (lam : R) : degAscPochhammer R lam 1 = X := by
  simp [degAscPochhammer_succ]

/-- Polynomial evaluation of `degAscPochhammer` produces `degAscFactorial`. -/
@[simp, grind =]
theorem eval_degAscPochhammer (lam x : R) (n : ℕ) :
    (degAscPochhammer R lam n).eval x = degAscFactorial lam x n := by
  simp [degAscPochhammer_def, degAscFactorial_def, eval_prod]

/-- Algebra evaluation of `degAscPochhammer` produces `degAscFactorial`. -/
@[simp]
theorem aeval_degAscPochhammer {S : Type*} [CommRing S] [Algebra R S] (lam : R) (x : S) (n : ℕ) :
    aeval x (degAscPochhammer R lam n) = degAscFactorial (algebraMap R S lam) x n := by
  simp [degAscPochhammer_def, degAscFactorial_def, map_prod]

/-- Ring homomorphisms commute with `degAscPochhammer`. -/
@[simp]
theorem map_degAscPochhammer {S : Type*} [CommRing S] (f : R →+* S) (lam : R) (n : ℕ) :
    (degAscPochhammer R lam n).map f = degAscPochhammer S (f lam) n := by
  simp [degAscPochhammer_def, Polynomial.map_prod]

/-- Every degenerate rising Pochhammer polynomial $\langle X \rangle_{n, \lambda}$ is monic. -/
theorem monic_degAscPochhammer (lam : R) (n : ℕ) : (degAscPochhammer R lam n).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_X_add_C _

/-- Over a nontrivial commutative ring, $\langle X \rangle_{n, \lambda}$ has degree $n$. -/
@[simp]
theorem natDegree_degAscPochhammer [Nontrivial R] (lam : R) (n : ℕ) :
    (degAscPochhammer R lam n).natDegree = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degAscPochhammer_succ, (monic_degAscPochhammer lam n).natDegree_mul (monic_X_add_C _),
      ih, natDegree_X_add_C]

/-- Polynomial sign bridge $\langle -X \rangle_{n, \lambda} = (-1)^n (X)_{n, \lambda}$. -/
theorem degAscPochhammer_comp_neg_X (lam : R) (n : ℕ) :
    (degAscPochhammer R lam n).comp (-X) = C ((-1 : R) ^ n) * degenerateDescPochhammer R lam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degAscPochhammer_succ, mul_comp, add_comp, X_comp, C_comp, ih,
      degenerateDescPochhammer_succ, pow_succ]
    simp only [map_mul, map_neg, map_one]; ring

/-- Polynomial sign bridge $(-X)_{n, \lambda} = (-1)^n \langle X \rangle_{n, \lambda}$. -/
theorem degenerateDescPochhammer_comp_neg_X (lam : R) (n : ℕ) :
    (degenerateDescPochhammer R lam n).comp (-X) = C ((-1 : R) ^ n) * degAscPochhammer R lam n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp, ih,
      degAscPochhammer_succ, pow_succ]
    simp only [map_mul, map_neg, map_one]; ring

end DegAscPochhammer

/-! ### 3. Monic degree-graded polynomial basis uniqueness -/

/-- Uniqueness of scalar coefficients in a finite linear combination of monic degree-graded
polynomials over an arbitrary commutative ring $R$. -/
theorem eq_of_sum_monic_natDegree_eq {R : Type*} [CommRing R] :
    ∀ (N : ℕ) (p : ℕ → R[X]),
      (∀ j < N, (p j).Monic) → (Nontrivial R → ∀ j < N, (p j).natDegree = j) →
      ∀ (a b : ℕ → R),
        ∑ j ∈ Finset.range N, C (a j) * p j = ∑ j ∈ Finset.range N, C (b j) * p j →
        ∀ m < N, a m = b m
  | 0, _, _, _, _, _, _, m, hm => absurd hm (Nat.not_lt_zero m)
  | N + 1, p, hmon, hdeg, a, b, hsum, m, hm => by
    rcases subsingleton_or_nontrivial R with hsub | hnontriv
    · exact Subsingleton.elim _ _
    · have hcoeff := congrArg (fun q : R[X] ↦ q.coeff N) hsum
      simp only [Finset.sum_range_succ, coeff_add, finsetSum_coeff, coeff_C_mul] at hcoeff
      have htop : (p N).coeff N = 1 := by
        have hmN : (p N).coeff (p N).natDegree = 1 := (hmon N (Nat.lt_succ_self N)).leadingCoeff
        rwa [hdeg hnontriv N (Nat.lt_succ_self N)] at hmN
      have hlow : ∀ c : ℕ → R, ∑ j ∈ Finset.range N, c j * (p j).coeff N = 0 := fun c ↦
        Finset.sum_eq_zero fun j hj ↦ by
          have hjN : j < N := Finset.mem_range.mp hj
          have hdj := hdeg hnontriv j (Nat.lt_succ_of_lt hjN)
          rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      rw [hlow a, hlow b, htop, mul_one, mul_one, zero_add, zero_add] at hcoeff
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at hsum
        exact eq_of_sum_monic_natDegree_eq N p (fun j hj ↦ hmon j (Nat.lt_succ_of_lt hj))
          (fun hn j hj ↦ hdeg hn j (Nat.lt_succ_of_lt hj)) a b (add_right_cancel hsum) m hlt
      · exact hcoeff

/-- Coefficient uniqueness in the falling Pochhammer basis $\{X^{\underline{j}}\}_{j < N}$. -/
theorem eq_of_sum_C_mul_descPochhammer_eq {R : Type*} [CommRing R] {N : ℕ} {a b : ℕ → R}
    (h : ∑ j ∈ Finset.range N, C (a j) * descPochhammer R j =
      ∑ j ∈ Finset.range N, C (b j) * descPochhammer R j) {m : ℕ} (hm : m < N) : a m = b m :=
  eq_of_sum_monic_natDegree_eq N (descPochhammer R)
    (fun j _ ↦ degenerateDescPochhammer_one_left R j ▸ monic_degenerateDescPochhammer 1 j)
    (fun _ j _ ↦ degenerateDescPochhammer_one_left R j ▸ natDegree_degenerateDescPochhammer 1 j)
    a b h m hm

/-- Coefficient uniqueness in the rising Pochhammer basis $\{\langle X \rangle_j\}_{j < N}$. -/
theorem eq_of_sum_C_mul_ascPochhammer_eq {R : Type*} [CommRing R] {N : ℕ} {a b : ℕ → R}
    (h : ∑ j ∈ Finset.range N, C (a j) * ascPochhammer R j =
      ∑ j ∈ Finset.range N, C (b j) * ascPochhammer R j) {m : ℕ} (hm : m < N) : a m = b m :=
  eq_of_sum_monic_natDegree_eq N (ascPochhammer R)
    (fun j _ ↦ degAscPochhammer_one_left R j ▸ monic_degAscPochhammer 1 j)
    (fun _ j _ ↦ degAscPochhammer_one_left R j ▸ natDegree_degAscPochhammer 1 j)
    a b h m hm

/-- Coefficient uniqueness in the degenerate falling Pochhammer basis
$\{(X)_{j, \lambda}\}_{j < N}$. -/
theorem eq_of_sum_C_mul_degenerateDescPochhammer_eq {R : Type*} [CommRing R] (lam : R) {N : ℕ}
    {a b : ℕ → R}
    (h : ∑ j ∈ Finset.range N, C (a j) * degenerateDescPochhammer R lam j =
      ∑ j ∈ Finset.range N, C (b j) * degenerateDescPochhammer R lam j)
    {m : ℕ} (hm : m < N) : a m = b m :=
  eq_of_sum_monic_natDegree_eq N (degenerateDescPochhammer R lam)
    (fun j _ ↦ monic_degenerateDescPochhammer lam j)
    (fun _ j _ ↦ natDegree_degenerateDescPochhammer lam j) a b h m hm

/-- Coefficient uniqueness in the degenerate rising Pochhammer basis
$\{\langle X \rangle_{j, \lambda}\}_{j < N}$. -/
theorem eq_of_sum_C_mul_degAscPochhammer_eq {R : Type*} [CommRing R] (lam : R) {N : ℕ}
    {a b : ℕ → R}
    (h : ∑ j ∈ Finset.range N, C (a j) * degAscPochhammer R lam j =
      ∑ j ∈ Finset.range N, C (b j) * degAscPochhammer R lam j)
    {m : ℕ} (hm : m < N) : a m = b m :=
  eq_of_sum_monic_natDegree_eq N (degAscPochhammer R lam)
    (fun j _ ↦ monic_degAscPochhammer lam j)
    (fun _ j _ ↦ natDegree_degAscPochhammer lam j) a b h m hm

/-- Coefficient uniqueness in the shifted degenerate falling Pochhammer basis
$\{(X + c)_{j, \lambda}\}_{j < N}$. -/
theorem eq_of_sum_C_mul_shifted_degenerateDescPochhammer_eq {R : Type*} [CommRing R] (lam c : R)
    {N : ℕ} {a b : ℕ → R}
    (h : ∑ j ∈ Finset.range N, C (a j) * (degenerateDescPochhammer R lam j).comp (X + C c) =
      ∑ j ∈ Finset.range N, C (b j) * (degenerateDescPochhammer R lam j).comp (X + C c))
    {m : ℕ} (hm : m < N) : a m = b m := by
  have hcomp_monic : ∀ j : ℕ, ((degenerateDescPochhammer R lam j).comp (X + C c)).Monic :=
    fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp,
          show X + C c - C ((j : R) * lam) = X + C (c - (j : R) * lam) by
            simp [sub_eq_add_neg, add_assoc]]
        exact ih.mul (monic_X_add_C _)
  have hcomp_deg : Nontrivial R → ∀ j : ℕ,
      ((degenerateDescPochhammer R lam j).comp (X + C c)).natDegree = j := fun _ j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp,
        show X + C c - C ((j : R) * lam) = X + C (c - (j : R) * lam) by
          simp [sub_eq_add_neg, add_assoc],
        (hcomp_monic j).natDegree_mul (monic_X_add_C _), ih, natDegree_X_add_C]
  exact eq_of_sum_monic_natDegree_eq N
    (fun j ↦ (degenerateDescPochhammer R lam j).comp (X + C c))
    (fun j _ ↦ hcomp_monic j) (fun hn j _ ↦ hcomp_deg hn j) a b h m hm

/-! ### 4. Classical, degenerate, and $r$-Stirling recalls -/

section ClassicalAndBaseStirling

variable {R : Type*} [CommRing R]

/-- Falling factorial monomial expansion $(x)_n = \sum_{k=0}^{n} S_1(n, k) x^k$. -/
theorem descPochhammer_eval_eq_sum_signedStirlingFirst (x : R) (n : ℕ) :
    (descPochhammer R n).eval x =
      ∑ k ∈ Finset.range (n + 1), (Nat.signedStirlingFirst n k : R) * x ^ k := by
  simpa [eval_finsetSum] using
    congrArg (Polynomial.eval x) (descPochhammer_eq_sum_C_signedStirlingFirst R n)

/-- Monomial expansion $x^n = \sum_{k=0}^{n} S_2(n, k) (x)_k$ in the falling factorial basis. -/
theorem pow_eq_sum_stirlingSecond_descPochhammer_eval (x : R) (n : ℕ) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : R) * (descPochhammer R k).eval x := by
  simpa [eval_finsetSum, smul_eq_C_mul] using
    congrArg (Polynomial.eval x) (X_pow_eq_sum_stirlingSecond_descPochhammer R n)

/-- Sign relation ${n \brack k} = (-1)^{n - k} S_1(n, k)$ between unsigned and signed Stirling
numbers of the first kind. -/
theorem stirlingFirst_eq_neg_one_pow_mul_signedStirlingFirst (n k : ℕ) :
    (Nat.stirlingFirst n k : ℤ) = (-1 : ℤ) ^ (n - k) * Nat.signedStirlingFirst n k := by
  rw [Nat.signedStirlingFirst_def, ← mul_assoc, ← mul_pow]; simp

/-- Degenerate falling factorial expansion $(x)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}(n, k)
(x)_k$. -/
theorem degenerateDescFactorial_eq_sum_degStirlingSecond_recall (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateStirlingSecond lam n k * (descPochhammer R k).eval x :=
  degenerateDescFactorial_eq_sum_degenerateStirlingSecond lam x n

/-- Degenerate Stirling numbers of the first kind $S_{1, \lambda}(n, k)$ defined as the transition
coefficients from degenerate falling factorials $(x)_{k, \lambda}$ to $(x)_n$. -/
def degStirlingFirst (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    degStirlingFirst lam n k +
      (((k + 1 : ℕ) : R) * lam - (n : R)) * degStirlingFirst lam n (k + 1)

/-- Base evaluation $S_{1, \lambda}(0, 0) = 1$. -/
@[simp, grind =] theorem degStirlingFirst_zero_zero (lam : R) : degStirlingFirst lam 0 0 = 1 := rfl
/-- Boundary vanishing $S_{1, \lambda}(0, k + 1) = 0$. -/
@[simp, grind =]
theorem degStirlingFirst_zero_succ (lam : R) (k : ℕ) : degStirlingFirst lam 0 (k + 1) = 0 := rfl
/-- Boundary vanishing $S_{1, \lambda}(n + 1, 0) = 0$. -/
@[simp, grind =]
theorem degStirlingFirst_succ_zero (lam : R) (n : ℕ) : degStirlingFirst lam (n + 1) 0 = 0 := rfl

/-- Triangular recurrence for `degStirlingFirst`. -/
theorem degStirlingFirst_succ_succ (lam : R) (n k : ℕ) :
    degStirlingFirst lam (n + 1) (k + 1) =
      degStirlingFirst lam n k +
        (((k + 1 : ℕ) : R) * lam - (n : R)) * degStirlingFirst lam n (k + 1) := rfl

/-- `degStirlingFirst` vanishes above the main diagonal ($n < k$). -/
theorem degStirlingFirst_eq_zero_of_lt (lam : R) :
    ∀ {n k : ℕ}, n < k → degStirlingFirst lam n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | _ + 1, _ + 1, h => by
    rw [degStirlingFirst_succ_succ, degStirlingFirst_eq_zero_of_lt lam (Nat.lt_of_succ_lt_succ h),
      degStirlingFirst_eq_zero_of_lt lam (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Diagonal evaluation $S_{1, \lambda}(n, n) = 1$. -/
@[simp, grind =]
theorem degStirlingFirst_self (lam : R) (n : ℕ) : degStirlingFirst lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degStirlingFirst_succ_succ, ih, degStirlingFirst_eq_zero_of_lt lam n.lt_succ_self,
      mul_zero, add_zero]

/-- Ring homomorphisms preserve `degStirlingFirst`. -/
theorem RingHom.map_degStirlingFirst {S : Type*} [CommRing S] (f : R →+* S) (lam : R) (n k : ℕ) :
    f (degStirlingFirst lam n k) = degStirlingFirst (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [degStirlingFirst_succ_succ, ih]

/-- Unsigned degenerate Stirling numbers of the first kind
${n \brack k}_\lambda = (-1)^{n - k} S_{1, \lambda}(n, k)$. -/
def unsignedDegStirlingFirstBase (lam : R) (n k : ℕ) : R :=
  (-1 : R) ^ (n - k) * degStirlingFirst lam n k

/-- Definitional sign relation ${n \brack k}_\lambda = (-1)^{n - k} S_{1, \lambda}(n, k)$. -/
theorem unsignedDegStirlingFirstBase_def (lam : R) (n k : ℕ) :
    unsignedDegStirlingFirstBase lam n k = (-1 : R) ^ (n - k) * degStirlingFirst lam n k := rfl

/-- Sign relation ${n \brack k}_\lambda = (-1)^{n - k} S_{1, \lambda}(n, k)$. -/
theorem unsignedDegStirlingFirstBase_eq_neg_one_pow_mul_degStirlingFirst (lam : R) (n k : ℕ) :
    unsignedDegStirlingFirstBase lam n k = (-1 : R) ^ (n - k) * degStirlingFirst lam n k := rfl

/-- Converse sign relation $S_{1, \lambda}(n, k) = (-1)^{n - k} {n \brack k}_\lambda$. -/
theorem degStirlingFirst_eq_neg_one_pow_mul_unsignedDegStirlingFirstBase (lam : R) (n k : ℕ) :
    degStirlingFirst lam n k = (-1 : R) ^ (n - k) * unsignedDegStirlingFirstBase lam n k := by
  rw [unsignedDegStirlingFirstBase_def, ← mul_assoc, ← mul_pow]; simp

/-- `unsignedDegStirlingFirstBase` vanishes above the main diagonal ($n < k$). -/
theorem unsignedDegStirlingFirstBase_eq_zero_of_lt (lam : R) {n k : ℕ} (h : n < k) :
    unsignedDegStirlingFirstBase lam n k = 0 := by
  rw [unsignedDegStirlingFirstBase_def, degStirlingFirst_eq_zero_of_lt lam h, mul_zero]

/-- Diagonal evaluation ${n \brack n}_\lambda = 1$. -/
@[simp, grind =]
theorem unsignedDegStirlingFirstBase_self (lam : R) (n : ℕ) :
    unsignedDegStirlingFirstBase lam n n = 1 := by simp [unsignedDegStirlingFirstBase_def]

/-- Shifted auxiliary array for Broder's unsigned $r$-Stirling numbers of the first kind
${n + r \brack k + r}_r$. -/
def rStirlingFirstAux (r : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (n + r) * rStirlingFirstAux r n 0
  | n + 1, k + 1 => rStirlingFirstAux r n k + (n + r) * rStirlingFirstAux r n (k + 1)

/-- Base evaluation `rStirlingFirstAux r 0 0 = 1`. -/
@[simp, grind =] theorem rStirlingFirstAux_zero_zero (r : ℕ) : rStirlingFirstAux r 0 0 = 1 := rfl
/-- Boundary vanishing `rStirlingFirstAux r 0 (k + 1) = 0`. -/
@[simp, grind =]
theorem rStirlingFirstAux_zero_succ (r k : ℕ) : rStirlingFirstAux r 0 (k + 1) = 0 := rfl
/-- Left-column recurrence `rStirlingFirstAux r (n + 1) 0 = (n + r) * rStirlingFirstAux r n 0`. -/
@[simp, grind =]
theorem rStirlingFirstAux_succ_zero (r n : ℕ) :
    rStirlingFirstAux r (n + 1) 0 = (n + r) * rStirlingFirstAux r n 0 := rfl

/-- Triangular recurrence for `rStirlingFirstAux`. -/
theorem rStirlingFirstAux_succ_succ (r n k : ℕ) :
    rStirlingFirstAux r (n + 1) (k + 1) =
      rStirlingFirstAux r n k + (n + r) * rStirlingFirstAux r n (k + 1) := rfl

/-- `rStirlingFirstAux` vanishes above the diagonal ($n < k$). -/
theorem rStirlingFirstAux_eq_zero_of_lt : ∀ {r n k : ℕ}, n < k → rStirlingFirstAux r n k = 0
  | _, _, 0, h => absurd h (Nat.not_lt_zero _)
  | _, 0, _ + 1, _ => rfl
  | _, _ + 1, _ + 1, h => by
    rw [rStirlingFirstAux_succ_succ, rStirlingFirstAux_eq_zero_of_lt (Nat.lt_of_succ_lt_succ h),
      rStirlingFirstAux_eq_zero_of_lt (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Diagonal evaluation `rStirlingFirstAux r n n = 1`. -/
@[simp, grind =]
theorem rStirlingFirstAux_self (r n : ℕ) : rStirlingFirstAux r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rStirlingFirstAux_succ_succ, ih, rStirlingFirstAux_eq_zero_of_lt n.lt_succ_self,
      mul_zero, add_zero]

/-- At $r = 0$, `rStirlingFirstAux 0 n k` equals `Nat.stirlingFirst n k`. -/
@[simp, grind =]
theorem rStirlingFirstAux_zero_left (n k : ℕ) :
    rStirlingFirstAux 0 n k = Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rw [rStirlingFirstAux_succ_zero, ih 0]; cases n <;> simp
    | succ k =>
      rw [rStirlingFirstAux_succ_succ, add_zero, ih k, ih (k + 1), Nat.stirlingFirst_succ_succ]
      omega

/-- Broder's unsigned $r$-Stirling number of the first kind ${n \brack k}_r$. -/
def rStirlingFirst (r n k : ℕ) : ℕ :=
  if r ≤ n ∧ r ≤ k then rStirlingFirstAux r (n - r) (k - r) else 0

/-- Definitional unfolding of `rStirlingFirst`. -/
theorem rStirlingFirst_def (r n k : ℕ) :
    rStirlingFirst r n k = if r ≤ n ∧ r ≤ k then rStirlingFirstAux r (n - r) (k - r) else 0 := rfl

/-- Shift reduction `rStirlingFirst r (n + r) (k + r) = rStirlingFirstAux r n k`. -/
@[simp, grind =]
theorem rStirlingFirst_add_add (r n k : ℕ) :
    rStirlingFirst r (n + r) (k + r) = rStirlingFirstAux r n k := by
  rw [rStirlingFirst_def]; split_ifs with h
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  · exact absurd ⟨Nat.le_add_left r n, Nat.le_add_left r k⟩ h

/-- Vanishing of `rStirlingFirst r n k` when $n < r$. -/
theorem rStirlingFirst_eq_zero_of_lt_left {r n k : ℕ} (h : n < r) : rStirlingFirst r n k = 0 := by
  rw [rStirlingFirst_def]; split_ifs <;> omega

/-- Vanishing of `rStirlingFirst r n k` when $k < r$. -/
theorem rStirlingFirst_eq_zero_of_lt_right {r n k : ℕ} (h : k < r) : rStirlingFirst r n k = 0 := by
  rw [rStirlingFirst_def]; split_ifs <;> omega

/-- Vanishing of `rStirlingFirst r n k` above the diagonal ($n < k$). -/
theorem rStirlingFirst_eq_zero_of_lt {r n k : ℕ} (h : n < k) : rStirlingFirst r n k = 0 := by
  rw [rStirlingFirst_def]; split_ifs with hle
  · exact rStirlingFirstAux_eq_zero_of_lt (by omega)
  · rfl

/-- Diagonal evaluation `rStirlingFirst r n n = 1` for $r \le n$. -/
theorem rStirlingFirst_self_of_le {r n : ℕ} (hrn : r ≤ n) : rStirlingFirst r n n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hrn; simp

/-- At $r = 0$, `rStirlingFirst 0 n k` equals `Nat.stirlingFirst n k`. -/
@[simp, grind =]
theorem rStirlingFirst_zero_left (n k : ℕ) : rStirlingFirst 0 n k = Nat.stirlingFirst n k := by
  simpa using rStirlingFirst_add_add 0 n k

end ClassicalAndBaseStirling

/-! ### 5. Degenerate $r$-Stirling numbers of the second kind -/

section DegRStirlingSecond

variable {R : Type*} [CommRing R]

/-- Shifted auxiliary array for degenerate $r$-Stirling numbers of the second kind
${n + r \brace k + r}_{r, \lambda}$. -/
def degRStirlingSecondAux (r : ℕ) (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => ((r : R) - (n : R) * lam) * degRStirlingSecondAux r lam n 0
  | n + 1, k + 1 =>
    degRStirlingSecondAux r lam n k +
      (((k + 1 + r : ℕ) : R) - (n : R) * lam) * degRStirlingSecondAux r lam n (k + 1)

/-- Base evaluation `degRStirlingSecondAux r lam 0 0 = 1`. -/
@[simp, grind =]
theorem degRStirlingSecondAux_zero_zero (r : ℕ) (lam : R) :
    degRStirlingSecondAux r lam 0 0 = 1 := rfl
/-- Boundary vanishing `degRStirlingSecondAux r lam 0 (k + 1) = 0`. -/
@[simp, grind =]
theorem degRStirlingSecondAux_zero_succ (r : ℕ) (lam : R) (k : ℕ) :
    degRStirlingSecondAux r lam 0 (k + 1) = 0 := rfl
/-- Left-column recurrence for `degRStirlingSecondAux`. -/
@[simp, grind =]
theorem degRStirlingSecondAux_succ_zero (r : ℕ) (lam : R) (n : ℕ) :
    degRStirlingSecondAux r lam (n + 1) 0 =
      ((r : R) - (n : R) * lam) * degRStirlingSecondAux r lam n 0 := rfl

/-- Triangular recurrence for `degRStirlingSecondAux`. -/
theorem degRStirlingSecondAux_succ_succ (r : ℕ) (lam : R) (n k : ℕ) :
    degRStirlingSecondAux r lam (n + 1) (k + 1) =
      degRStirlingSecondAux r lam n k +
        (((k + 1 + r : ℕ) : R) - (n : R) * lam) * degRStirlingSecondAux r lam n (k + 1) := rfl

/-- `degRStirlingSecondAux` vanishes above the diagonal ($n < k$). -/
theorem degRStirlingSecondAux_eq_zero_of_lt (r : ℕ) (lam : R) :
    ∀ {n k : ℕ}, n < k → degRStirlingSecondAux r lam n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | _ + 1, _ + 1, h => by
    rw [degRStirlingSecondAux_succ_succ,
      degRStirlingSecondAux_eq_zero_of_lt r lam (Nat.lt_of_succ_lt_succ h),
      degRStirlingSecondAux_eq_zero_of_lt r lam (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Diagonal evaluation `degRStirlingSecondAux r lam n n = 1`. -/
@[simp, grind =]
theorem degRStirlingSecondAux_self (r : ℕ) (lam : R) (n : ℕ) :
    degRStirlingSecondAux r lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degRStirlingSecondAux_succ_succ, ih,
      degRStirlingSecondAux_eq_zero_of_lt r lam n.lt_succ_self, mul_zero, add_zero]

/-- Left-column closed form `degRStirlingSecondAux r lam n 0 = (r)_{n, lam}`. -/
theorem degRStirlingSecondAux_zero_right (r : ℕ) (lam : R) (n : ℕ) :
    degRStirlingSecondAux r lam n 0 = degenerateDescFactorial lam (r : R) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degRStirlingSecondAux_succ_zero, ih, degenerateDescFactorial_succ, mul_comm]

/-- Ring homomorphisms preserve `degRStirlingSecondAux`. -/
theorem RingHom.map_degRStirlingSecondAux {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ)
    (lam : R) (n k : ℕ) :
    f (degRStirlingSecondAux r lam n k) = degRStirlingSecondAux r (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [degRStirlingSecondAux_succ_succ, ih]

/-- At $\lambda = 0$, `degRStirlingSecondAux r 0 n k` equals `Nat.rStirlingSecondAux r n k`. -/
@[simp, grind =]
theorem degRStirlingSecondAux_zero_lam (r n k : ℕ) :
    degRStirlingSecondAux r (0 : R) n k = (Nat.rStirlingSecondAux r n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [degRStirlingSecondAux_succ_succ, Nat.rStirlingSecondAux_succ_succ, ih k, ih (k + 1)]
      push_cast; ring

/-- Integer-indexed degenerate $r$-Stirling number of the second kind
${n \brace k}_{r, \lambda}$, guarded to vanish whenever $n < r$ or $k < r$. -/
def degRStirlingSecond (r : ℕ) (lam : R) (n k : ℤ) : R :=
  if (r : ℤ) ≤ n ∧ (r : ℤ) ≤ k then
    degRStirlingSecondAux r lam (n - r).toNat (k - r).toNat
  else 0

/-- Definitional unfolding of `degRStirlingSecond`. -/
theorem degRStirlingSecond_def (r : ℕ) (lam : R) (n k : ℤ) :
    degRStirlingSecond r lam n k =
      if (r : ℤ) ≤ n ∧ (r : ℤ) ≤ k then
        degRStirlingSecondAux r lam (n - r).toNat (k - r).toNat
      else 0 := rfl

/-- Shift reduction `degRStirlingSecond r lam (n + r) (k + r) = degRStirlingSecondAux r lam n k`. -/
@[simp, grind =]
theorem degRStirlingSecond_add_add_nat (r : ℕ) (lam : R) (n k : ℕ) :
    degRStirlingSecond r lam ((n : ℤ) + (r : ℤ)) ((k : ℤ) + (r : ℤ)) =
      degRStirlingSecondAux r lam n k := by
  rw [degRStirlingSecond_def]; split_ifs <;> [simp; omega]

/-- Cast-add shift reduction for `degRStirlingSecond`. -/
theorem degRStirlingSecond_natCast_add_add (r : ℕ) (lam : R) (n k : ℕ) :
    degRStirlingSecond r lam ((n + r : ℕ) : ℤ) ((k + r : ℕ) : ℤ) =
      degRStirlingSecondAux r lam n k := by simp [Nat.cast_add]

/-- Shift reduction for `degRStirlingSecond` with nonnegative integer offsets $0 \le n, k$. -/
theorem degRStirlingSecond_add_add_of_nonneg (r : ℕ) (lam : R) {n k : ℤ} (hn : 0 ≤ n)
    (hk : 0 ≤ k) :
    degRStirlingSecond r lam (n + r) (k + r) = degRStirlingSecondAux r lam n.toNat k.toNat := by
  lift n to ℕ using hn; lift k to ℕ using hk; exact degRStirlingSecond_add_add_nat r lam n k

/-- Vanishing of `degRStirlingSecond r lam n k` when $n < r$. -/
theorem degRStirlingSecond_eq_zero_of_lt_left (r : ℕ) (lam : R) {n k : ℤ} (h : n < (r : ℤ)) :
    degRStirlingSecond r lam n k = 0 := by rw [degRStirlingSecond_def]; split_ifs <;> [omega; rfl]

/-- Vanishing of `degRStirlingSecond r lam n k` when $k < r$. -/
theorem degRStirlingSecond_eq_zero_of_lt_right (r : ℕ) (lam : R) {n k : ℤ} (h : k < (r : ℤ)) :
    degRStirlingSecond r lam n k = 0 := by rw [degRStirlingSecond_def]; split_ifs <;> [omega; rfl]

/-- Vanishing of `degRStirlingSecond r lam n k` above the diagonal ($n < k$). -/
theorem degRStirlingSecond_eq_zero_of_lt (r : ℕ) (lam : R) {n k : ℤ} (h : n < k) :
    degRStirlingSecond r lam n k = 0 := by
  rw [degRStirlingSecond_def]; split_ifs with hle
  · exact degRStirlingSecondAux_eq_zero_of_lt r lam (by omega)
  · rfl

/-- Diagonal evaluation `degRStirlingSecond r lam n n = 1` for $r \le n$. -/
theorem degRStirlingSecond_self_of_le (r : ℕ) (lam : R) {n : ℤ} (hrn : (r : ℤ) ≤ n) :
    degRStirlingSecond r lam n n = 1 := by
  rw [degRStirlingSecond_def]; split_ifs <;> [exact degRStirlingSecondAux_self r lam _; omega]

/-- Ring homomorphisms preserve `degRStirlingSecond`. -/
theorem RingHom.map_degRStirlingSecond {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ) (lam : R)
    (n k : ℤ) :
    f (degRStirlingSecond r lam n k) = degRStirlingSecond r (f lam) n k := by
  rw [degRStirlingSecond_def, degRStirlingSecond_def]
  split_ifs <;> [exact RingHom.map_degRStirlingSecondAux f r lam _ _; exact map_zero f]

/-- At $\lambda = 0$, `degRStirlingSecond` on cast naturals specializes to `Nat.rStirlingSecond`. -/
@[simp, grind =]
theorem degRStirlingSecond_zero_lam_natCast (r n k : ℕ) :
    degRStirlingSecond r (0 : R) (n : ℤ) (k : ℤ) = (Nat.rStirlingSecond r n k : R) := by
  rw [degRStirlingSecond_def, Nat.rStirlingSecond_def]
  by_cases h : r ≤ n ∧ r ≤ k
  · have hz : (r : ℤ) ≤ (n : ℤ) ∧ (r : ℤ) ≤ (k : ℤ) := ⟨by omega, by omega⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hz hc, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    have hn : ((n : ℤ) - (r : ℤ)).toNat = n - r := by omega
    have hk : ((k : ℤ) - (r : ℤ)).toNat = k - r := by omega
    rw [hn, hk, degRStirlingSecondAux_zero_lam]
  · have hz : ¬ ((r : ℤ) ≤ (n : ℤ) ∧ (r : ℤ) ≤ (k : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hz, ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
      Nat.cast_zero]

/-- Falling Pochhammer polynomial expansion of $(X + r)_{n, \lambda}$. -/
theorem shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond (r : ℕ) (lam : R) (n : ℕ) :
    (degenerateDescPochhammer R lam n).comp (X + C (r : R)) =
      ∑ k ∈ Finset.range (n + 1),
        C (degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r)) * descPochhammer R k := by
  simp_rw [degRStirlingSecond_add_add_nat]
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        descPochhammer R k * (X + C ((r : R) - (n : R) * lam)) =
          descPochhammer R (k + 1) +
            C (((k + r : ℕ) : R) - (n : R) * lam) * descPochhammer R k := fun k ↦ by
      rw [descPochhammer_succ_right, ← C_eq_natCast]; push_cast
      simp only [map_add, map_sub, map_mul, map_natCast]; ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            C (degRStirlingSecondAux r lam n k * (((k + r : ℕ) : R) - (n : R) * lam)) *
              descPochhammer R k =
          C (((r : R) - (n : R) * lam) * degRStirlingSecondAux r lam n 0) * descPochhammer R 0 +
            ∑ k ∈ Finset.range (n + 1),
              C ((((k + 1 + r : ℕ) : R) - (n : R) * lam) *
                degRStirlingSecondAux r lam n (k + 1)) * descPochhammer R (k + 1) := by
      have htop :
          C ((((n + 1 + r : ℕ) : R) - (n : R) * lam) * degRStirlingSecondAux r lam n (n + 1)) *
            descPochhammer R (n + 1) = 0 := by
        simp [degRStirlingSecondAux_eq_zero_of_lt r lam n.lt_succ_self]
      rw [Finset.sum_range_succ' _ n, zero_add, mul_comm (degRStirlingSecondAux r lam n 0),
        add_comm]
      congr 1; rw [Finset.sum_range_succ _ n, htop, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm (degRStirlingSecondAux r lam n (k + 1))]
    rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp,
      show X + C (r : R) - C ((n : R) * lam) = X + C ((r : R) - (n : R) * lam) by
        simp [sub_eq_add_neg, add_assoc],
      ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← C_mul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [degRStirlingSecondAux_succ_zero, degRStirlingSecondAux_succ_succ, map_add, add_mul,
      Finset.sum_add_distrib]
    abel

/-- Evaluation form $(x + r)_{n, \lambda} = \sum_{k=0}^{n} {n + r \brace k + r}_{r, \lambda}
(x)_k$. -/
theorem degenerateDescFactorial_add_nat_eq_sum_degRStirlingSecond (r : ℕ) (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam (x + (r : R)) n =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) * (descPochhammer R k).eval x := by
  simpa [eval_comp, eval_finsetSum] using congrArg (Polynomial.eval x)
    (shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond r lam n)

/-- At $r = 0$, `degRStirlingSecond` on cast naturals coincides with `degenerateStirlingSecond`. -/
@[simp, grind =]
theorem degRStirlingSecond_zero_left_natCast (lam : R) (n k : ℕ) :
    degRStirlingSecond 0 lam (n : ℤ) (k : ℤ) = degenerateStirlingSecond lam n k := by
  rcases le_or_gt k n with hkn | hnk
  · have h1 := shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond 0 lam n
    simp only [Nat.cast_zero, map_zero, add_zero, comp_X] at h1
    rw [degenerateDescPochhammer_eq_sum_degenerateStirlingSecond] at h1
    exact (eq_of_sum_C_mul_descPochhammer_eq h1 (Nat.lt_succ_of_le hkn)).symm
  · rw [degRStirlingSecond_eq_zero_of_lt 0 lam (by exact_mod_cast hnk),
      degenerateStirlingSecond_eq_zero_of_lt lam hnk]

/-- Shifted monomial expansion $(X + r)^n = \sum_{k=0}^{n} {n + r \brace k + r}_r
X^{\underline{k}}$. -/
theorem shifted_X_pow_eq_sum_rStirlingSecond (r n : ℕ) :
    ((X : R[X]) + C (r : R)) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        C (Nat.rStirlingSecond r (n + r) (k + r) : R) * descPochhammer R k := by
  have h := shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond r (0 : R) n
  simp only [degenerateDescPochhammer_zero_left, pow_comp, X_comp] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Nat.cast_add, ← Nat.cast_add, degRStirlingSecond_zero_lam_natCast]

/-- Evaluation form $(x + r)^n = \sum_{k=0}^{n} {n + r \brace k + r}_r (x)_k$. -/
theorem add_nat_pow_eq_sum_rStirlingSecond (r : ℕ) (x : R) (n : ℕ) :
    (x + (r : R)) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.rStirlingSecond r (n + r) (k + r) : R) * (descPochhammer R k).eval x := by
  simpa [eval_finsetSum] using
    congrArg (Polynomial.eval x) (shifted_X_pow_eq_sum_rStirlingSecond (R := R) r n)

/-- Triangular recurrence for integer-indexed degenerate $r$-Stirling numbers of the second kind:
for all $0 \le n$ and $0 \le k$,
${n + r + 1 \brace k + r}_{r, \lambda} = {n + r \brace k + r - 1}_{r, \lambda} +
(k + r - n\lambda) {n + r \brace k + r}_{r, \lambda}$. -/
theorem degRStirlingSecond_succ_recurrence (r : ℕ) (lam : R) {n k : ℤ} (hn : 0 ≤ n)
    (hk0 : 0 ≤ k) :
    degRStirlingSecond r lam (n + r + 1) (k + r) =
      degRStirlingSecond r lam (n + r) (k + r - 1) +
        ((k : R) + (r : R) - (n : R) * lam) * degRStirlingSecond r lam (n + r) (k + r) := by
  lift n to ℕ using hn; lift k to ℕ using hk0
  rw [show (n : ℤ) + (r : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) + (r : ℤ) by push_cast; ring]
  cases k with
  | zero =>
    rw [degRStirlingSecond_add_add_nat, degRStirlingSecond_add_add_nat]
    have hlt : ((0 : ℕ) : ℤ) + (r : ℤ) - 1 < (r : ℤ) := by omega
    rw [degRStirlingSecond_eq_zero_of_lt_right r lam hlt, zero_add, degRStirlingSecondAux_succ_zero]
    simp
  | succ k =>
    rw [degRStirlingSecond_add_add_nat, degRStirlingSecond_add_add_nat,
      show ((k + 1 : ℕ) : ℤ) + (r : ℤ) - 1 = (k : ℤ) + (r : ℤ) by push_cast; ring,
      degRStirlingSecond_add_add_nat, degRStirlingSecondAux_succ_succ]
    push_cast; ring

end DegRStirlingSecond

/-! ### 6. Degenerate $r$-Stirling numbers of the first kind and orthogonality -/

section DegRStirlingFirst

variable {R : Type*} [CommRing R]

/-- Shifted auxiliary array for unsigned degenerate $r$-Stirling numbers of the first kind
${n + r \brack k + r}_{r, \lambda}$. -/
def unsignedDegRStirlingFirstAux (r : ℕ) (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => ((n + r : ℕ) : R) * unsignedDegRStirlingFirstAux r lam n 0
  | n + 1, k + 1 =>
    unsignedDegRStirlingFirstAux r lam n k +
      (((n + r : ℕ) : R) - ((k + 1 : ℕ) : R) * lam) * unsignedDegRStirlingFirstAux r lam n (k + 1)

/-- Base evaluation `unsignedDegRStirlingFirstAux r lam 0 0 = 1`. -/
@[simp, grind =]
theorem unsignedDegRStirlingFirstAux_zero_zero (r : ℕ) (lam : R) :
    unsignedDegRStirlingFirstAux r lam 0 0 = 1 := rfl
/-- Boundary vanishing `unsignedDegRStirlingFirstAux r lam 0 (k + 1) = 0`. -/
@[simp, grind =]
theorem unsignedDegRStirlingFirstAux_zero_succ (r : ℕ) (lam : R) (k : ℕ) :
    unsignedDegRStirlingFirstAux r lam 0 (k + 1) = 0 := rfl
/-- Left-column recurrence for `unsignedDegRStirlingFirstAux`. -/
@[simp, grind =]
theorem unsignedDegRStirlingFirstAux_succ_zero (r : ℕ) (lam : R) (n : ℕ) :
    unsignedDegRStirlingFirstAux r lam (n + 1) 0 =
      ((n + r : ℕ) : R) * unsignedDegRStirlingFirstAux r lam n 0 := rfl

/-- Triangular recurrence for `unsignedDegRStirlingFirstAux`. -/
theorem unsignedDegRStirlingFirstAux_succ_succ (r : ℕ) (lam : R) (n k : ℕ) :
    unsignedDegRStirlingFirstAux r lam (n + 1) (k + 1) =
      unsignedDegRStirlingFirstAux r lam n k +
        (((n + r : ℕ) : R) - ((k + 1 : ℕ) : R) * lam) *
          unsignedDegRStirlingFirstAux r lam n (k + 1) := rfl

/-- `unsignedDegRStirlingFirstAux` vanishes above the diagonal ($n < k$). -/
theorem unsignedDegRStirlingFirstAux_eq_zero_of_lt (r : ℕ) (lam : R) :
    ∀ {n k : ℕ}, n < k → unsignedDegRStirlingFirstAux r lam n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | _ + 1, _ + 1, h => by
    rw [unsignedDegRStirlingFirstAux_succ_succ,
      unsignedDegRStirlingFirstAux_eq_zero_of_lt r lam (Nat.lt_of_succ_lt_succ h),
      unsignedDegRStirlingFirstAux_eq_zero_of_lt r lam (Nat.lt_of_succ_lt h), mul_zero, add_zero]

/-- Diagonal evaluation `unsignedDegRStirlingFirstAux r lam n n = 1`. -/
@[simp, grind =]
theorem unsignedDegRStirlingFirstAux_self (r : ℕ) (lam : R) (n : ℕ) :
    unsignedDegRStirlingFirstAux r lam n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [unsignedDegRStirlingFirstAux_succ_succ, ih,
      unsignedDegRStirlingFirstAux_eq_zero_of_lt r lam n.lt_succ_self, mul_zero, add_zero]

/-- Ring homomorphisms preserve `unsignedDegRStirlingFirstAux`. -/
theorem RingHom.map_unsignedDegRStirlingFirstAux {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ)
    (lam : R) (n k : ℕ) :
    f (unsignedDegRStirlingFirstAux r lam n k) = unsignedDegRStirlingFirstAux r (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih => cases k <;> simp [unsignedDegRStirlingFirstAux_succ_succ, ih]

/-- At $\lambda = 0$, `unsignedDegRStirlingFirstAux r 0 n k` equals `rStirlingFirstAux r n k`. -/
@[simp, grind =]
theorem unsignedDegRStirlingFirstAux_zero_lam (r n k : ℕ) :
    unsignedDegRStirlingFirstAux r (0 : R) n k = (rStirlingFirstAux r n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp [ih]
    | succ k =>
      rw [unsignedDegRStirlingFirstAux_succ_succ, rStirlingFirstAux_succ_succ, ih k, ih (k + 1)]
      push_cast; ring

/-- At $r = 0$, `unsignedDegRStirlingFirstAux 0 lam n k` equals `unsignedDegStirlingFirstBase`. -/
@[simp, grind =]
theorem unsignedDegRStirlingFirstAux_zero_left (lam : R) (n k : ℕ) :
    unsignedDegRStirlingFirstAux 0 lam n k = unsignedDegStirlingFirstBase lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [unsignedDegStirlingFirstBase_def]
  | succ n ih =>
    cases k with
    | zero => cases n <;> simp [unsignedDegStirlingFirstBase_def, ih 0]
    | succ k =>
      rcases lt_trichotomy n k with hlt | rfl | hgt
      · rw [unsignedDegRStirlingFirstAux_eq_zero_of_lt 0 lam (Nat.succ_lt_succ hlt),
          unsignedDegStirlingFirstBase_eq_zero_of_lt lam (Nat.succ_lt_succ hlt)]
      · simp
      · rw [unsignedDegRStirlingFirstAux_succ_succ, ih k, ih (k + 1),
          unsignedDegStirlingFirstBase_def, unsignedDegStirlingFirstBase_def,
          unsignedDegStirlingFirstBase_def, degStirlingFirst_succ_succ]
        have hpow : (-1 : R) ^ (n - k) = -((-1 : R) ^ (n - (k + 1))) := by
          rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ]; ring
        simp only [Nat.succ_sub_succ_eq_sub, add_zero]; rw [hpow]; ring

/-- Integer-indexed unsigned degenerate $r$-Stirling number of the first kind
${n \brack k}_{r, \lambda}$. -/
def unsignedDegRStirlingFirst (r : ℕ) (lam : R) (n k : ℤ) : R :=
  if (r : ℤ) ≤ n ∧ (r : ℤ) ≤ k then
    unsignedDegRStirlingFirstAux r lam (n - r).toNat (k - r).toNat
  else 0

/-- Definitional unfolding of `unsignedDegRStirlingFirst`. -/
theorem unsignedDegRStirlingFirst_def (r : ℕ) (lam : R) (n k : ℤ) :
    unsignedDegRStirlingFirst r lam n k =
      if (r : ℤ) ≤ n ∧ (r : ℤ) ≤ k then
        unsignedDegRStirlingFirstAux r lam (n - r).toNat (k - r).toNat
      else 0 := rfl

/-- Integer-indexed signed degenerate $r$-Stirling number of the first kind
$S_{1, \lambda}^{(r)}(n, k) = (-1)^{n - k} {n \brack k}_{r, \lambda}$. -/
def degRStirlingFirst (r : ℕ) (lam : R) (n k : ℤ) : R :=
  (-1 : R) ^ (n - k).toNat * unsignedDegRStirlingFirst r lam n k

/-- Definitional unfolding of `degRStirlingFirst`. -/
theorem degRStirlingFirst_def (r : ℕ) (lam : R) (n k : ℤ) :
    degRStirlingFirst r lam n k =
      (-1 : R) ^ (n - k).toNat * unsignedDegRStirlingFirst r lam n k := rfl

/-- Shift reduction for `unsignedDegRStirlingFirst` at natural offsets. -/
@[simp, grind =]
theorem unsignedDegRStirlingFirst_add_add_nat (r : ℕ) (lam : R) (n k : ℕ) :
    unsignedDegRStirlingFirst r lam ((n : ℤ) + (r : ℤ)) ((k : ℤ) + (r : ℤ)) =
      unsignedDegRStirlingFirstAux r lam n k := by
  rw [unsignedDegRStirlingFirst_def]; split_ifs <;> [simp; omega]

/-- Cast-add shift reduction for `unsignedDegRStirlingFirst`. -/
theorem unsignedDegRStirlingFirst_natCast_add_add (r : ℕ) (lam : R) (n k : ℕ) :
    unsignedDegRStirlingFirst r lam ((n + r : ℕ) : ℤ) ((k + r : ℕ) : ℤ) =
      unsignedDegRStirlingFirstAux r lam n k := by simp [Nat.cast_add]

/-- Shift reduction for `unsignedDegRStirlingFirst` with nonnegative integer offsets. -/
theorem unsignedDegRStirlingFirst_add_add_of_nonneg (r : ℕ) (lam : R) {n k : ℤ} (hn : 0 ≤ n)
    (hk : 0 ≤ k) :
    unsignedDegRStirlingFirst r lam (n + r) (k + r) =
      unsignedDegRStirlingFirstAux r lam n.toNat k.toNat := by
  lift n to ℕ using hn; lift k to ℕ using hk; exact unsignedDegRStirlingFirst_add_add_nat r lam n k

/-- Shift reduction for `degRStirlingFirst` at natural offsets. -/
@[simp, grind =]
theorem degRStirlingFirst_add_add_nat (r : ℕ) (lam : R) (n k : ℕ) :
    degRStirlingFirst r lam ((n : ℤ) + (r : ℤ)) ((k : ℤ) + (r : ℤ)) =
      (-1 : R) ^ (n - k) * unsignedDegRStirlingFirstAux r lam n k := by
  rw [degRStirlingFirst_def, unsignedDegRStirlingFirst_add_add_nat]
  rw [show (((n : ℤ) + (r : ℤ)) - ((k : ℤ) + (r : ℤ))).toNat = n - k by omega]

/-- Sign relation ${n + r \brack k + r}_{r, \lambda} =
(-1)^{n - k} S_{1, \lambda}^{(r)}(n + r, k + r)$ for all $n, k \in \mathbb{N}$. -/
theorem unsignedDegRStirlingFirst_add_add_eq_neg_one_pow_mul (r : ℕ) (lam : R) (n k : ℕ) :
    unsignedDegRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r) =
      (-1 : R) ^ (n - k) * degRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r) := by
  rw [degRStirlingFirst_add_add_nat, unsignedDegRStirlingFirst_add_add_nat, ← mul_assoc, ← mul_pow]
  simp

/-- Vanishing of `unsignedDegRStirlingFirst r lam n k` when $n < r$. -/
theorem unsignedDegRStirlingFirst_eq_zero_of_lt_left (r : ℕ) (lam : R) {n k : ℤ}
    (h : n < (r : ℤ)) : unsignedDegRStirlingFirst r lam n k = 0 := by
  rw [unsignedDegRStirlingFirst_def]; split_ifs <;> [omega; rfl]

/-- Vanishing of `unsignedDegRStirlingFirst r lam n k` when $k < r$. -/
theorem unsignedDegRStirlingFirst_eq_zero_of_lt_right (r : ℕ) (lam : R) {n k : ℤ}
    (h : k < (r : ℤ)) : unsignedDegRStirlingFirst r lam n k = 0 := by
  rw [unsignedDegRStirlingFirst_def]; split_ifs <;> [omega; rfl]

/-- Vanishing of `unsignedDegRStirlingFirst r lam n k` above the diagonal ($n < k$). -/
theorem unsignedDegRStirlingFirst_eq_zero_of_lt (r : ℕ) (lam : R) {n k : ℤ} (h : n < k) :
    unsignedDegRStirlingFirst r lam n k = 0 := by
  rw [unsignedDegRStirlingFirst_def]; split_ifs with hle
  · exact unsignedDegRStirlingFirstAux_eq_zero_of_lt r lam (by omega)
  · rfl

/-- Diagonal evaluation `unsignedDegRStirlingFirst r lam n n = 1` for $r \le n$. -/
theorem unsignedDegRStirlingFirst_self_of_le (r : ℕ) (lam : R) {n : ℤ} (hrn : (r : ℤ) ≤ n) :
    unsignedDegRStirlingFirst r lam n n = 1 := by
  rw [unsignedDegRStirlingFirst_def]
  split_ifs <;> [exact unsignedDegRStirlingFirstAux_self r lam _; omega]

/-- Vanishing of `degRStirlingFirst r lam n k` when $n < r$. -/
theorem degRStirlingFirst_eq_zero_of_lt_left (r : ℕ) (lam : R) {n k : ℤ} (h : n < (r : ℤ)) :
    degRStirlingFirst r lam n k = 0 := by
  rw [degRStirlingFirst_def, unsignedDegRStirlingFirst_eq_zero_of_lt_left r lam h, mul_zero]

/-- Vanishing of `degRStirlingFirst r lam n k` when $k < r$. -/
theorem degRStirlingFirst_eq_zero_of_lt_right (r : ℕ) (lam : R) {n k : ℤ} (h : k < (r : ℤ)) :
    degRStirlingFirst r lam n k = 0 := by
  rw [degRStirlingFirst_def, unsignedDegRStirlingFirst_eq_zero_of_lt_right r lam h, mul_zero]

/-- Vanishing of `degRStirlingFirst r lam n k` above the diagonal ($n < k$). -/
theorem degRStirlingFirst_eq_zero_of_lt (r : ℕ) (lam : R) {n k : ℤ} (h : n < k) :
    degRStirlingFirst r lam n k = 0 := by
  rw [degRStirlingFirst_def, unsignedDegRStirlingFirst_eq_zero_of_lt r lam h, mul_zero]

/-- Diagonal evaluation `degRStirlingFirst r lam n n = 1` for $r \le n$. -/
theorem degRStirlingFirst_self_of_le (r : ℕ) (lam : R) {n : ℤ} (hrn : (r : ℤ) ≤ n) :
    degRStirlingFirst r lam n n = 1 := by
  rw [degRStirlingFirst_def, sub_self, Int.toNat_zero, pow_zero, one_mul,
    unsignedDegRStirlingFirst_self_of_le r lam hrn]

/-- Ring homomorphisms preserve `unsignedDegRStirlingFirst`. -/
theorem RingHom.map_unsignedDegRStirlingFirst {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ)
    (lam : R) (n k : ℤ) :
    f (unsignedDegRStirlingFirst r lam n k) = unsignedDegRStirlingFirst r (f lam) n k := by
  rw [unsignedDegRStirlingFirst_def, unsignedDegRStirlingFirst_def]
  split_ifs <;> [exact RingHom.map_unsignedDegRStirlingFirstAux f r lam _ _; exact map_zero f]

/-- Ring homomorphisms preserve `degRStirlingFirst`. -/
theorem RingHom.map_degRStirlingFirst_int {S : Type*} [CommRing S] (f : R →+* S) (r : ℕ) (lam : R)
    (n k : ℤ) :
    f (degRStirlingFirst r lam n k) = degRStirlingFirst r (f lam) n k := by
  simp [degRStirlingFirst_def, RingHom.map_unsignedDegRStirlingFirst]

/-- At $\lambda = 0$, `unsignedDegRStirlingFirst` on cast naturals equals `rStirlingFirst`. -/
@[simp, grind =]
theorem unsignedDegRStirlingFirst_zero_lam_natCast (r n k : ℕ) :
    unsignedDegRStirlingFirst r (0 : R) (n : ℤ) (k : ℤ) = (rStirlingFirst r n k : R) := by
  rw [unsignedDegRStirlingFirst_def, rStirlingFirst_def]
  by_cases h : r ≤ n ∧ r ≤ k
  · have hz : (r : ℤ) ≤ (n : ℤ) ∧ (r : ℤ) ≤ (k : ℤ) := ⟨by omega, by omega⟩
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd hz hc, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    have hn : ((n : ℤ) - (r : ℤ)).toNat = n - r := by omega
    have hk : ((k : ℤ) - (r : ℤ)).toNat = k - r := by omega
    rw [hn, hk, unsignedDegRStirlingFirstAux_zero_lam]
  · have hz : ¬ ((r : ℤ) ≤ (n : ℤ) ∧ (r : ℤ) ≤ (k : ℤ)) := by omega
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hz, ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
      Nat.cast_zero]

/-- At $r = 0$, `unsignedDegRStirlingFirst` on cast naturals specializes to
`unsignedDegStirlingFirstBase`. -/
@[simp, grind =]
theorem unsignedDegRStirlingFirst_zero_left_natCast (lam : R) (n k : ℕ) :
    unsignedDegRStirlingFirst 0 lam (n : ℤ) (k : ℤ) = unsignedDegStirlingFirstBase lam n k := by
  simpa using unsignedDegRStirlingFirst_add_add_nat 0 lam n k

/-- At $r = 0$, `degRStirlingFirst` on cast naturals specializes to `degStirlingFirst`. -/
@[simp, grind =]
theorem degRStirlingFirst_zero_left_natCast (lam : R) (n k : ℕ) :
    degRStirlingFirst 0 lam (n : ℤ) (k : ℤ) = degStirlingFirst lam n k := by
  rw [degRStirlingFirst_def, unsignedDegRStirlingFirst_zero_left_natCast,
    degStirlingFirst_eq_neg_one_pow_mul_unsignedDegStirlingFirstBase,
    show ((n : ℤ) - (k : ℤ)).toNat = n - k by omega]

/-- Degenerate rising Pochhammer polynomial expansion of $\langle X + r \rangle_n$. -/
theorem shifted_ascPochhammer_eq_sum_unsignedDegRStirlingFirst (r : ℕ) (lam : R) (n : ℕ) :
    (ascPochhammer R n).comp (X + C (r : R)) =
      ∑ k ∈ Finset.range (n + 1),
        C (unsignedDegRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r)) *
          degAscPochhammer R lam k := by
  simp_rw [unsignedDegRStirlingFirst_add_add_nat]
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : ∀ k : ℕ,
        degAscPochhammer R lam k * (X + C ((n + r : ℕ) : R)) =
          degAscPochhammer R lam (k + 1) +
            C (((n + r : ℕ) : R) - (k : R) * lam) * degAscPochhammer R lam k := fun k ↦ by
      rw [degAscPochhammer_succ]; simp only [map_sub, map_mul, map_natCast]; ring
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            C (unsignedDegRStirlingFirstAux r lam n k * (((n + r : ℕ) : R) - (k : R) * lam)) *
              degAscPochhammer R lam k =
          C (((n + r : ℕ) : R) * unsignedDegRStirlingFirstAux r lam n 0) *
            degAscPochhammer R lam 0 +
            ∑ k ∈ Finset.range (n + 1),
              C ((((n + r : ℕ) : R) - ((k + 1 : ℕ) : R) * lam) *
                unsignedDegRStirlingFirstAux r lam n (k + 1)) * degAscPochhammer R lam (k + 1) := by
      have htop :
          C ((((n + r : ℕ) : R) - ((n + 1 : ℕ) : R) * lam) *
            unsignedDegRStirlingFirstAux r lam n (n + 1)) *
            degAscPochhammer R lam (n + 1) = 0 := by
        simp [unsignedDegRStirlingFirstAux_eq_zero_of_lt r lam n.lt_succ_self]
      rw [Finset.sum_range_succ' _ n, Nat.cast_zero, zero_mul, sub_zero,
        mul_comm (unsignedDegRStirlingFirstAux r lam n 0), add_comm]
      congr 1; rw [Finset.sum_range_succ _ n, htop, add_zero]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_comm (unsignedDegRStirlingFirstAux r lam n (k + 1))]
    rw [ascPochhammer_succ_right, ← C_eq_natCast, mul_comp, add_comp, X_comp, C_comp,
      show X + C (r : R) + C (n : R) = X + C ((n + r : ℕ) : R) by
        push_cast; simp only [map_add]; ring,
      ih, Finset.sum_mul]
    simp_rw [mul_assoc, hstep, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← C_mul]
    rw [hshift, Finset.sum_range_succ' _ (n + 1)]
    simp only [unsignedDegRStirlingFirstAux_succ_zero, unsignedDegRStirlingFirstAux_succ_succ,
      map_add, add_mul, Finset.sum_add_distrib]
    abel

/-- Evaluation form $\langle x + r \rangle_n = \sum_{k=0}^{n} {n + r \brack k + r}_{r, \lambda}
\langle x \rangle_{k, \lambda}$. -/
theorem ascPochhammer_eval_add_nat_eq_sum_unsignedDegRStirlingFirst (r : ℕ) (lam x : R) (n : ℕ) :
    (ascPochhammer R n).eval (x + (r : R)) =
      ∑ k ∈ Finset.range (n + 1),
        unsignedDegRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r) * degAscFactorial lam x k := by
  simpa [eval_comp, eval_finsetSum] using congrArg (Polynomial.eval x)
    (shifted_ascPochhammer_eq_sum_unsignedDegRStirlingFirst r lam n)

/-- Rising Pochhammer expansion $\langle X \rangle_n = \sum_{k=0}^{n} {n \brack k}_\lambda
\langle X \rangle_{k, \lambda}$. -/
theorem ascPochhammer_eq_sum_unsignedDegStirlingFirstBase (lam : R) (n : ℕ) :
    ascPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        C (unsignedDegStirlingFirstBase lam n k) * degAscPochhammer R lam k := by
  simpa using shifted_ascPochhammer_eq_sum_unsignedDegRStirlingFirst 0 lam n

/-- Evaluation form $\langle x \rangle_n = \sum_{k=0}^{n} {n \brack k}_\lambda
\langle x \rangle_{k, \lambda}$. -/
theorem ascPochhammer_eval_eq_sum_unsignedDegStirlingFirstBase (lam x : R) (n : ℕ) :
    (ascPochhammer R n).eval x =
      ∑ k ∈ Finset.range (n + 1),
        unsignedDegStirlingFirstBase lam n k * degAscFactorial lam x k := by
  simpa using ascPochhammer_eval_add_nat_eq_sum_unsignedDegRStirlingFirst 0 lam x n

/-- Monomial expansion $\langle X + r \rangle_n = \sum_{k=0}^{n} {n + r \brack k + r}_r X^k$. -/
theorem shifted_ascPochhammer_eq_sum_rStirlingFirst (r n : ℕ) :
    (ascPochhammer R n).comp (X + C (r : R)) =
      ∑ k ∈ Finset.range (n + 1), C (rStirlingFirst r (n + r) (k + r) : R) * (X : R[X]) ^ k := by
  have h := shifted_ascPochhammer_eq_sum_unsignedDegRStirlingFirst r (0 : R) n
  simp only [degAscPochhammer_zero_left] at h
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [← Nat.cast_add, ← Nat.cast_add, unsignedDegRStirlingFirst_zero_lam_natCast]

/-- Evaluation form $\langle x + r \rangle_n = \sum_{k=0}^{n} {n + r \brack k + r}_r x^k$. -/
theorem ascPochhammer_eval_add_nat_eq_sum_rStirlingFirst (r : ℕ) (x : R) (n : ℕ) :
    (ascPochhammer R n).eval (x + (r : R)) =
      ∑ k ∈ Finset.range (n + 1), (rStirlingFirst r (n + r) (k + r) : R) * x ^ k := by
  simpa [eval_comp, eval_finsetSum] using
    congrArg (Polynomial.eval x) (shifted_ascPochhammer_eq_sum_rStirlingFirst (R := R) r n)

/-- Degenerate falling Pochhammer polynomial expansion of $(X - r)_n$. -/
theorem shifted_descPochhammer_eq_sum_degRStirlingFirst (r : ℕ) (lam : R) (n : ℕ) :
    (descPochhammer R n).comp (X - C (r : R)) =
      ∑ k ∈ Finset.range (n + 1),
        C (degRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r)) *
          degenerateDescPochhammer R lam k := by
  have hbase := congrArg (fun p : R[X] ↦ C ((-1 : R) ^ n) * p.comp (-X))
    (shifted_ascPochhammer_eq_sum_unsignedDegRStirlingFirst r lam n)
  have hlhs :
      C ((-1 : R) ^ n) * ((ascPochhammer R n).comp (X + C (r : R))).comp (-X) =
        (descPochhammer R n).comp (X - C (r : R)) := by
    have hneg : (ascPochhammer R n).comp (-X) = C ((-1 : R) ^ n) * descPochhammer R n := by
      rw [← degAscPochhammer_one_left, ← degenerateDescPochhammer_one_left]
      exact degAscPochhammer_comp_neg_X 1 n
    have hcomp := congrArg (fun p : R[X] ↦ C ((-1 : R) ^ n) * p.comp (X - C (r : R))) hneg
    simp only [comp_assoc, neg_comp, X_comp, mul_comp, C_comp, ← mul_assoc, ← C_mul, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, C_1, one_mul] at hcomp
    rw [comp_assoc, add_comp, X_comp, C_comp, show -X + C (r : R) = -(X - C (r : R)) by ring]
    exact hcomp
  rw [hlhs, Polynomial.sum_comp, Finset.mul_sum] at hbase
  refine hbase.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_comp, C_comp, degAscPochhammer_comp_neg_X, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2; rw [degRStirlingFirst_add_add_nat, unsignedDegRStirlingFirst_add_add_nat]
  have hpow : (-1 : R) ^ n * (-1 : R) ^ k = (-1 : R) ^ (n - k) := by
    rw [show (-1 : R) ^ n = (-1 : R) ^ (n - k) * (-1 : R) ^ k by
      rw [← pow_add, Nat.sub_add_cancel hkn], mul_assoc, ← mul_pow]; simp
  linear_combination unsignedDegRStirlingFirstAux r lam n k * hpow

/-- Evaluation form $(x - r)_n = \sum_{k=0}^{n} S_{1, \lambda}^{(r)}(n + r, k + r)
(x)_{k, \lambda}$. -/
theorem descPochhammer_eval_sub_nat_eq_sum_degRStirlingFirst (r : ℕ) (lam x : R) (n : ℕ) :
    (descPochhammer R n).eval (x - (r : R)) =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r) * degenerateDescFactorial lam x k := by
  simpa [eval_comp, eval_finsetSum] using
    congrArg (Polynomial.eval x) (shifted_descPochhammer_eq_sum_degRStirlingFirst r lam n)

/-- Shifted evaluation form $(x)_k = \sum_{m=0}^{k} S_{1, \lambda}^{(r)}(k + r, m + r)
(x + r)_{m, \lambda}$. -/
theorem descPochhammer_eval_eq_sum_degRStirlingFirst_mul_shifted (r : ℕ) (lam x : R) (k : ℕ) :
    (descPochhammer R k).eval x =
      ∑ m ∈ Finset.range (k + 1),
        degRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r) *
          degenerateDescFactorial lam (x + (r : R)) m := by
  simpa [add_sub_cancel_right] using
    descPochhammer_eval_sub_nat_eq_sum_degRStirlingFirst r lam (x + (r : R)) k

/-- Shifted polynomial form $X^{\underline{k}} = \sum_{m=0}^{k} S_{1, \lambda}^{(r)}(k + r, m + r)
(X + r)_{m, \lambda}$. -/
theorem descPochhammer_eq_sum_degRStirlingFirst_mul_shifted (r : ℕ) (lam : R) (k : ℕ) :
    descPochhammer R k =
      ∑ m ∈ Finset.range (k + 1),
        C (degRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r)) *
          (degenerateDescPochhammer R lam m).comp (X + C (r : R)) := by
  have h := congrArg (fun p : R[X] ↦ p.comp (X + C (r : R)))
    (shifted_descPochhammer_eq_sum_degRStirlingFirst r lam k)
  simpa only [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X,
    Polynomial.sum_comp, mul_comp] using h

/-- Falling Pochhammer expansion $X^{\underline{n}} = \sum_{k=0}^{n} S_{1, \lambda}(n, k)
(X)_{k, \lambda}$. -/
theorem descPochhammer_eq_sum_degStirlingFirst (lam : R) (n : ℕ) :
    descPochhammer R n =
      ∑ k ∈ Finset.range (n + 1),
        C (degStirlingFirst lam n k) * degenerateDescPochhammer R lam k := by
  simpa using shifted_descPochhammer_eq_sum_degRStirlingFirst 0 lam n

/-- Evaluation form $(x)_n = \sum_{k=0}^{n} S_{1, \lambda}(n, k) (x)_{k, \lambda}$. -/
theorem descPochhammer_eval_eq_sum_degStirlingFirst (lam x : R) (n : ℕ) :
    (descPochhammer R n).eval x =
      ∑ k ∈ Finset.range (n + 1), degStirlingFirst lam n k * degenerateDescFactorial lam x k := by
  simpa using descPochhammer_eval_sub_nat_eq_sum_degRStirlingFirst 0 lam x n

/-- At $\lambda = 0$, `degStirlingFirst 0 n k` equals `(Nat.signedStirlingFirst n k : R)`. -/
@[simp, grind =]
theorem degStirlingFirst_zero_left (n k : ℕ) :
    degStirlingFirst (0 : R) n k = (Nat.signedStirlingFirst n k : R) := by
  rw [degStirlingFirst_eq_neg_one_pow_mul_unsignedDegStirlingFirstBase,
    ← unsignedDegRStirlingFirst_zero_left_natCast, unsignedDegRStirlingFirst_zero_lam_natCast,
    rStirlingFirst_zero_left, Nat.signedStirlingFirst_def]
  push_cast; rfl

/-- At $\lambda = 1$, `degStirlingFirst 1 n k` is the Kronecker delta. -/
@[simp, grind =]
theorem degStirlingFirst_one_left (n k : ℕ) :
    degStirlingFirst (1 : R) n k = if n = k then 1 else 0 := by
  rcases le_or_gt k n with hkn | hnk
  · have h := descPochhammer_eq_sum_degStirlingFirst (1 : R) n
    simp only [degenerateDescPochhammer_one_left] at h
    have hrhs : descPochhammer R n =
        ∑ j ∈ Finset.range (n + 1), C (if n = j then (1 : R) else 0) * descPochhammer R j := by
      simp [apply_ite C, ite_mul, Finset.sum_ite_eq]
    rw [hrhs] at h; exact (eq_of_sum_C_mul_descPochhammer_eq h (Nat.lt_succ_of_le hkn)).symm
  · rw [degStirlingFirst_eq_zero_of_lt 1 hnk, ite_eq_right_iff.mpr fun h ↦ absurd h hnk.ne]

/-- First orthogonality identity between `degRStirlingSecond` and `degRStirlingFirst`. -/
theorem sum_degRStirlingSecond_mul_degRStirlingFirst (r : ℕ) (lam : R) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) *
          degRStirlingFirst r lam ((k : ℤ) + r) ((m : ℤ) + r) =
      if n = m then 1 else 0 := by
  by_cases hmn : m ≤ n
  · have hexp :
        ∑ j ∈ Finset.range (n + 1),
            C (∑ k ∈ Finset.range (n + 1),
              degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r) *
                degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r)) *
              (degenerateDescPochhammer R lam j).comp (X + C (r : R)) =
          ∑ j ∈ Finset.range (n + 1),
            C (if n = j then (1 : R) else 0) *
              (degenerateDescPochhammer R lam j).comp (X + C (r : R)) := by
      calc
        _ = ∑ k ∈ Finset.range (n + 1),
              C (degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r)) *
                ∑ j ∈ Finset.range (n + 1),
                  C (degRStirlingFirst r lam ((k : ℤ) + r) ((j : ℤ) + r)) *
                    (degenerateDescPochhammer R lam j).comp (X + C (r : R)) := by
          simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← C_mul]
          exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1),
              C (degRStirlingSecond r lam ((n : ℤ) + r) ((k : ℤ) + r)) * descPochhammer R k := by
          refine Finset.sum_congr rfl fun k hk ↦ congrArg (C _ * ·) ?_
          rw [descPochhammer_eq_sum_degRStirlingFirst_mul_shifted r lam k]
          refine (Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
            fun j _ hj ↦ ?_).symm
          have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
          simp [degRStirlingFirst_eq_zero_of_lt r lam (by omega : (k : ℤ) + r < (j : ℤ) + r)]
        _ = (degenerateDescPochhammer R lam n).comp (X + C (r : R)) :=
          (shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond r lam n).symm
        _ = _ := by simp [apply_ite C, ite_mul, Finset.sum_ite_eq]
    exact eq_of_sum_C_mul_shifted_degenerateDescPochhammer_eq lam (r : R) hexp
      (Nat.lt_succ_of_le hmn)
  · rw [ite_eq_right_iff.mpr (by omega)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have := Finset.mem_range.mp hk
      rw [degRStirlingFirst_eq_zero_of_lt r lam (by omega), mul_zero]

/-- Second orthogonality identity between `degRStirlingFirst` and `degRStirlingSecond`. -/
theorem sum_degRStirlingFirst_mul_degRStirlingSecond (r : ℕ) (lam : R) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        degRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r) *
          degRStirlingSecond r lam ((k : ℤ) + r) ((m : ℤ) + r) =
      if n = m then 1 else 0 := by
  by_cases hmn : m ≤ n
  · have hexp :
        ∑ j ∈ Finset.range (n + 1),
            C (∑ k ∈ Finset.range (n + 1),
              degRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r) *
                degRStirlingSecond r lam ((k : ℤ) + r) ((j : ℤ) + r)) * descPochhammer R j =
          ∑ j ∈ Finset.range (n + 1), C (if n = j then (1 : R) else 0) * descPochhammer R j := by
      calc
        _ = ∑ k ∈ Finset.range (n + 1),
              C (degRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r)) *
                ∑ j ∈ Finset.range (n + 1),
                  C (degRStirlingSecond r lam ((k : ℤ) + r) ((j : ℤ) + r)) *
                    descPochhammer R j := by
          simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← C_mul]
          exact Finset.sum_comm
        _ = ∑ k ∈ Finset.range (n + 1),
              C (degRStirlingFirst r lam ((n : ℤ) + r) ((k : ℤ) + r)) *
                (degenerateDescPochhammer R lam k).comp (X + C (r : R)) := by
          refine Finset.sum_congr rfl fun k hk ↦ congrArg (C _ * ·) ?_
          rw [shifted_degenerateDescPochhammer_eq_sum_degRStirlingSecond r lam k]
          refine (Finset.sum_subset (Finset.range_mono (by have := Finset.mem_range.mp hk; omega))
            fun j _ hj ↦ ?_).symm
          have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hj; omega
          simp [degRStirlingSecond_eq_zero_of_lt r lam (by omega : (k : ℤ) + r < (j : ℤ) + r)]
        _ = descPochhammer R n := (descPochhammer_eq_sum_degRStirlingFirst_mul_shifted r lam n).symm
        _ = _ := by simp [apply_ite C, ite_mul, Finset.sum_ite_eq]
    exact eq_of_sum_C_mul_descPochhammer_eq hexp (Nat.lt_succ_of_le hmn)
  · rw [ite_eq_right_iff.mpr (by omega)]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have := Finset.mem_range.mp hk
      rw [degRStirlingSecond_eq_zero_of_lt r lam (by omega), mul_zero]

end DegRStirlingFirst

end Papers.arxiv_2207_09997
