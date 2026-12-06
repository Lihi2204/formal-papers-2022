module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some formulas for
   fully degenerate Bernoulli numbers and polynomials", arXiv:2202.04819,
   https://arxiv.org/abs/2202.04819. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Degenerate Stirling Numbers and Polynomials of the Second Kind

Formalization of the degenerate Stirling numbers of the second kind $S_{2,\lambda}(n, k)$,
degenerate $r$-Stirling numbers of the second kind $S_{2,\lambda}^{(r)}(n, k)$, classical
$r$-Stirling numbers of the second kind $S_2^{(r)}(n, k)$, and degenerate Stirling polynomials
$S_{2,\lambda}(n, k \mid x)$ over arbitrary commutative rings and commutative $\mathbb{Q}$-algebras,
together with their falling-factorial expansions, finite-difference formulas, formal exponential
generating series, and real $\lambda \to 0$ limits.

## Main declarations

- **Definitions and denominator-free APIs (`[CommRing A]`)**:
  `degStirlingPoly`, `degStirlingSecond`,
  `rStirlingSecond`, `degRStirlingSecond`,
  their `_def`, `_zero_zero`, `_zero_succ`, `_succ_zero`, `_succ_succ`, `_eq_zero_of_lt`,
  `_self`, `_zero_right_eq`, `_zero_left`, `degRStirlingSecond_add_add`,
  and ring-homomorphism preservation (`RingHom.map_degStirlingPoly`,
  `RingHom.map_degStirlingSecond`,
  `RingHom.map_degRStirlingSecond`).
- **Factorial-cleared identities and falling-factorial basis expansions (`[CommRing A]`)**:
  `factorial_mul_degStirlingPoly`,
  `factorial_mul_degStirlingSecond`,
  `factorial_mul_degRStirlingSecond`,
  `degenerateDescFactorial_add_eq_sum_degStirlingPoly`,
  `degenerateDescFactorial_eq_sum_degStirlingSecond`,
  `degenerateDescFactorial_add_nat_eq_sum_degRStirlingSecond`,
  `degStirlingPoly_eq_sum_choose`,
  `degRStirlingSecond_eq_sum_choose`.
- **Inverse-factorial formulas and formal generating series (`[CommRing R] [Algebra ℚ R]`)**:
  `degStirlingSecond_eq_inv_factorial_mul_sum`,
  `degRStirlingSecond_eq_inv_factorial_mul_sum`,
  `degStirlingPoly_eq_inv_factorial_mul_sum`,
  `inv_factorial_mul_degExp_sub_one_pow`,
  `inv_factorial_mul_degExp_sub_one_pow_eq_sum`,
  `coeff_inv_factorial_mul_degExp_sub_one_pow`,
  `degExp_nat_mul_inv_factorial_degExp_sub_one_pow`,
  `degExp_nat_mul_inv_factorial_degExp_sub_one_pow_eq_sum`,
  `coeff_degExp_nat_mul_inv_factorial_degExp_sub_one_pow`,
  `inv_factorial_mul_degExp_sub_one_pow_mul_degExp`,
  `coeff_inv_factorial_mul_degExp_sub_one_pow_mul_degExp`.
- **Iterated forward-difference formulas and real limits**:
  `fwdDiff_iter_eq_sum_shift_ring`,
  `fwdDiff_iter_degenerateDescFactorial`,
  `fwdDiff_iter_degenerateDescFactorial_eq_sum`,
  `fwdDiff_iter_degenerateDescFactorial_zero`,
  `fwdDiff_iter_degenerateDescFactorial_zero_eq_sum`,
  `fwdDiff_iter_degenerateDescFactorial_nat`,
  `fwdDiff_iter_degenerateDescFactorial_nat_eq_sum`,
  `sum_choose_neg_one_pow_degenerateDescFactorial_add_nat`,
  `sum_choose_neg_one_pow_degenerateDescFactorial_add_nat_eq_fwdDiff`,
  `Real.tendsto_degStirlingSecond_zero`,
  `Real.tendsto_degRStirlingSecond_zero`,
  `exists_degStirlingSecond_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2202.04819v1`):
- Section 1, Eq. `(4)` (line 124):
  `degenerateDescFactorial_eq_sum_degStirlingSecond`.
- Section 1, Eq. `(5)` (line 129):
  `degenerateDescFactorial_add_nat_eq_sum_degRStirlingSecond`.
- Section 1, Eq. `(6)` (line 133) and Section 2, Eq. `(11)` (lines 164–166):
  `inv_factorial_mul_degExp_sub_one_pow`,
  `inv_factorial_mul_degExp_sub_one_pow_eq_sum`,
  `coeff_inv_factorial_mul_degExp_sub_one_pow`.
- Section 1, Eq. `(7)` (line 137) and Section 2, Eq. `(13)` (line 174):
  `degExp_nat_mul_inv_factorial_degExp_sub_one_pow`,
  `degExp_nat_mul_inv_factorial_degExp_sub_one_pow_eq_sum`,
  `coeff_degExp_nat_mul_inv_factorial_degExp_sub_one_pow`.
- Section 1, classical $\lambda \to 0$ limits (line 139):
  `Real.tendsto_degStirlingSecond_zero`,
  `Real.tendsto_degRStirlingSecond_zero`.
- Section 2, Eq. `(12)` (line 170):
  `degStirlingSecond_eq_inv_factorial_mul_sum`.
- Section 2, Eq. `(14)` (line 178):
  `degRStirlingSecond_eq_inv_factorial_mul_sum`.
- Section 2, Eq. `(22)` (line 214):
  `fwdDiff_iter_eq_sum_shift_ring`.
- Section 2, Eq. `(23)` (line 218):
  `fwdDiff_iter_degenerateDescFactorial_zero`,
  `fwdDiff_iter_degenerateDescFactorial_zero_eq_sum`.
- Section 2, Eq. `(30)` (line 262):
  `fwdDiff_iter_degenerateDescFactorial_nat`,
  `fwdDiff_iter_degenerateDescFactorial_nat_eq_sum`.
- Section 2, Theorem 5 (lines 278–284) and alternative proof (line 301):
  `sum_choose_neg_one_pow_degenerateDescFactorial_add_nat`,
  `sum_choose_neg_one_pow_degenerateDescFactorial_add_nat_eq_fwdDiff`.
- Section 2, Eq. `(32)` (line 287):
  `degRStirlingSecond_eq_sum_choose`.
- Section 2, Eq. `(34-1)` (line 305):
  `inv_factorial_mul_degExp_sub_one_pow_mul_degExp`,
  `coeff_inv_factorial_mul_degExp_sub_one_pow_mul_degExp`.
- Section 2, Eq. `(35)` (lines 310–311):
  `degStirlingPoly_eq_sum_choose`,
  `degStirlingPoly_eq_inv_factorial_mul_sum`.
- Section 2, Eq. `(39)` (line 337):
  `fwdDiff_iter_degenerateDescFactorial`,
  `fwdDiff_iter_degenerateDescFactorial_eq_sum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_04819

open Finset Polynomial
open scoped Topology PowerSeries fwdDiff

/-! ### Degenerate Stirling polynomials and numbers of the second kind -/

section Definitions

variable {A : Type*} [CommRing A]

/-- The degenerate Stirling polynomial of the second kind $S_{2,\lambda}(n, k \mid x)$ in a
commutative ring $A$, defined recursively without denominators by $S_{2,\lambda}(0, 0 \mid x) = 1$,
$S_{2,\lambda}(0, k + 1 \mid x) = 0$,
$S_{2,\lambda}(n + 1, 0 \mid x) = (x - n\lambda)\, S_{2,\lambda}(n, 0 \mid x)$, and
$S_{2,\lambda}(n + 1, k + 1 \mid x) = (k + 1 + x - n\lambda)\, S_{2,\lambda}(n, k + 1 \mid x)
+ S_{2,\lambda}(n, k \mid x)$. -/
def degStirlingPoly (lam x : A) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (x - (n : A) * lam) * degStirlingPoly lam x n 0
  | n + 1, k + 1 =>
    ((k + 1 : A) + x - (n : A) * lam) * degStirlingPoly lam x n (k + 1) +
      degStirlingPoly lam x n k

/-- Pattern-matching characterization of `DegenerateBernoulli.degStirlingPoly`. -/
theorem degStirlingPoly_def (lam x : A) (n k : ℕ) :
    degStirlingPoly lam x n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (x - (n : A) * lam) * degStirlingPoly lam x n 0
      | n + 1, k + 1 =>
        ((k + 1 : A) + x - (n : A) * lam) * degStirlingPoly lam x n (k + 1) +
          degStirlingPoly lam x n k := by
  cases n <;> cases k <;> rfl

/-- Base value $S_{2,\lambda}(0, 0 \mid x) = 1$. -/
theorem degStirlingPoly_zero_zero (lam x : A) : degStirlingPoly lam x 0 0 = 1 := by
  rfl

/-- Boundary vanishing $S_{2,\lambda}(0, k + 1 \mid x) = 0$. -/
@[simp, grind =]
theorem degStirlingPoly_zero_succ (lam x : A) (k : ℕ) :
    degStirlingPoly lam x 0 (k + 1) = 0 := by
  rfl

/-- Zero-column recurrence
$S_{2,\lambda}(n + 1, 0 \mid x) = (x - n\lambda)\, S_{2,\lambda}(n, 0 \mid x)$. -/
theorem degStirlingPoly_succ_zero (lam x : A) (n : ℕ) :
    degStirlingPoly lam x (n + 1) 0 = (x - (n : A) * lam) * degStirlingPoly lam x n 0 := by
  rfl

/-- Triangular recurrence
$S_{2,\lambda}(n + 1, k + 1 \mid x) = (k + 1 + x - n\lambda)\, S_{2,\lambda}(n, k + 1 \mid x)
+ S_{2,\lambda}(n, k \mid x)$. -/
theorem degStirlingPoly_succ_succ (lam x : A) (n k : ℕ) :
    degStirlingPoly lam x (n + 1) (k + 1) =
      ((k + 1 : A) + x - (n : A) * lam) * degStirlingPoly lam x n (k + 1) +
        degStirlingPoly lam x n k := by
  rfl

/-- Degenerate Stirling polynomials of the second kind vanish above the diagonal ($n < k$). -/
theorem degStirlingPoly_eq_zero_of_lt (lam x : A) :
    ∀ {n k : ℕ}, n < k → degStirlingPoly lam x n k = 0
  | _, 0, hk => absurd hk (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, hk => by
    rw [degStirlingPoly_succ_succ,
      degStirlingPoly_eq_zero_of_lt lam x (Nat.lt_of_succ_lt_succ hk),
      degStirlingPoly_eq_zero_of_lt lam x (Nat.lt_of_succ_lt hk), mul_zero, zero_add]

/-- Main-diagonal evaluation $S_{2,\lambda}(n, n \mid x) = 1$. -/
@[simp, grind =]
theorem degStirlingPoly_self (lam x : A) (n : ℕ) : degStirlingPoly lam x n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degStirlingPoly_succ_succ,
      degStirlingPoly_eq_zero_of_lt lam x n.lt_succ_self, mul_zero, zero_add, ih]

/-- Zero-column closed form $S_{2,\lambda}(n, 0 \mid x) = (x)_{n, \lambda}$. -/
@[simp, grind =]
theorem degStirlingPoly_zero_right_eq (lam x : A) (n : ℕ) :
    degStirlingPoly lam x n 0 = degenerateDescFactorial lam x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degStirlingPoly_succ_zero, ih, degenerateDescFactorial_succ, mul_comm]

/-- Ring homomorphisms preserve degenerate Stirling polynomials of the second kind. -/
theorem RingHom.map_degStirlingPoly {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n k : ℕ) :
    f (degStirlingPoly lam x n k) = degStirlingPoly (f lam) (f x) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      simp only [degStirlingPoly_succ_zero, map_mul, map_sub, map_natCast, ih 0]
    | succ k =>
      simp only [degStirlingPoly_succ_succ, map_add, map_mul, map_sub, map_natCast, map_one,
        ih (k + 1), ih k]

/-- The degenerate Stirling number of the second kind $S_{2,\lambda}(n, k) = S_{2,\lambda}(n, k
\mid 0)$ in a commutative ring $A$. -/
def degStirlingSecond (lam : A) (n k : ℕ) : A :=
  degStirlingPoly lam 0 n k

/-- Unfolding identity for `DegenerateBernoulli.degStirlingSecond`. -/
theorem degStirlingSecond_def (lam : A) (n k : ℕ) :
    degStirlingSecond lam n k = degStirlingPoly lam 0 n k := by
  rfl

/-- Base value $S_{2,\lambda}(0, 0) = 1$. -/
theorem degStirlingSecond_zero_zero (lam : A) : degStirlingSecond lam 0 0 = 1 :=
  degStirlingPoly_zero_zero lam 0

/-- Boundary vanishing $S_{2,\lambda}(0, k + 1) = 0$. -/
@[simp, grind =]
theorem degStirlingSecond_zero_succ (lam : A) (k : ℕ) : degStirlingSecond lam 0 (k + 1) = 0 := by
  rfl

/-- Boundary vanishing $S_{2,\lambda}(n + 1, 0) = 0$. -/
@[simp, grind =]
theorem degStirlingSecond_succ_zero (lam : A) (n : ℕ) : degStirlingSecond lam (n + 1) 0 = 0 := by
  simp [degStirlingSecond_def]

/-- Triangular recurrence
$S_{2,\lambda}(n + 1, k + 1) = (k + 1 - n\lambda)\, S_{2,\lambda}(n, k + 1)
+ S_{2,\lambda}(n, k)$. -/
theorem degStirlingSecond_succ_succ (lam : A) (n k : ℕ) :
    degStirlingSecond lam (n + 1) (k + 1) =
      ((k + 1 : A) - (n : A) * lam) * degStirlingSecond lam n (k + 1) +
        degStirlingSecond lam n k := by
  simp only [degStirlingSecond_def, degStirlingPoly_succ_succ, add_zero]

/-- Degenerate Stirling numbers of the second kind vanish above the diagonal ($n < k$). -/
theorem degStirlingSecond_eq_zero_of_lt (lam : A) {n k : ℕ} (h : n < k) :
    degStirlingSecond lam n k = 0 :=
  degStirlingPoly_eq_zero_of_lt lam 0 h

/-- Main-diagonal evaluation $S_{2,\lambda}(n, n) = 1$. -/
@[simp, grind =]
theorem degStirlingSecond_self (lam : A) (n : ℕ) : degStirlingSecond lam n n = 1 :=
  degStirlingPoly_self lam 0 n

/-- Classical limit at $\lambda = 0$: $S_{2,0}(n, k) = S_2(n, k)$ in any commutative ring $A$. -/
@[simp, grind =]
theorem degStirlingSecond_zero_left (n k : ℕ) :
    degStirlingSecond (0 : A) n k = (Nat.stirlingSecond n k : A) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degStirlingSecond_succ_succ, mul_zero, sub_zero, ih (k + 1), ih k,
        Nat.stirlingSecond_succ_succ]
      push_cast
      ring

/-- Ring homomorphisms preserve degenerate Stirling numbers of the second kind. -/
theorem RingHom.map_degStirlingSecond {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (n k : ℕ) :
    f (degStirlingSecond lam n k) = degStirlingSecond (f lam) n k := by
  rw [degStirlingSecond_def, degStirlingSecond_def, RingHom.map_degStirlingPoly, map_zero]

/-- Classical $r$-Stirling numbers of the second kind $S_2^{(r)}(n, k)$, equal to $0$ when
$n < r$ or $k < r$ and satisfying $S_2^{(r)}(r, r) = 1$ and
$S_2^{(r)}(n + 1, k) = k\, S_2^{(r)}(n, k) + S_2^{(r)}(n, k - 1)$ for $n \ge r$ and $k \ge r$. -/
def rStirlingSecond (r : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => if r = 0 then 1 else 0
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 =>
    if n + 1 < r ∨ k + 1 < r then 0
    else if n + 1 = r then if k + 1 = r then 1 else 0
    else (k + 1) * rStirlingSecond r n (k + 1) + rStirlingSecond r n k

/-- Pattern-matching characterization of `DegenerateBernoulli.rStirlingSecond`. -/
theorem rStirlingSecond_def (r n k : ℕ) :
    rStirlingSecond r n k =
      match n, k with
      | 0, 0 => if r = 0 then 1 else 0
      | 0, _ + 1 => 0
      | _ + 1, 0 => 0
      | n + 1, k + 1 =>
        if n + 1 < r ∨ k + 1 < r then 0
        else if n + 1 = r then if k + 1 = r then 1 else 0
        else (k + 1) * rStirlingSecond r n (k + 1) + rStirlingSecond r n k := by
  cases n <;> cases k <;> rfl

/-- Base value $S_2^{(r)}(0, 0) = \delta_{r, 0}$. -/
theorem rStirlingSecond_zero_zero (r : ℕ) : rStirlingSecond r 0 0 = if r = 0 then 1 else 0 := by
  rfl

/-- Boundary vanishing $S_2^{(r)}(0, k + 1) = 0$. -/
@[simp, grind =]
theorem rStirlingSecond_zero_succ (r k : ℕ) : rStirlingSecond r 0 (k + 1) = 0 := by
  rfl

/-- Boundary vanishing $S_2^{(r)}(n + 1, 0) = 0$. -/
@[simp, grind =]
theorem rStirlingSecond_succ_zero (r n : ℕ) : rStirlingSecond r (n + 1) 0 = 0 := by
  rfl

/-- Step recurrence for `DegenerateBernoulli.rStirlingSecond` at $(n + 1, k + 1)$. -/
theorem rStirlingSecond_succ_succ (r n k : ℕ) :
    rStirlingSecond r (n + 1) (k + 1) =
      if n + 1 < r ∨ k + 1 < r then 0
      else if n + 1 = r then if k + 1 = r then 1 else 0
      else (k + 1) * rStirlingSecond r n (k + 1) + rStirlingSecond r n k := by
  rfl

/-- Vanishing of $S_2^{(r)}(n, k)$ when $n < r$. -/
theorem rStirlingSecond_eq_zero_of_lt_fst {r n : ℕ} (k : ℕ) (h : n < r) :
    rStirlingSecond r n k = 0 := by
  cases n with
  | zero =>
    cases k with
    | zero => simp [rStirlingSecond_zero_zero, Nat.ne_of_gt h]
    | succ k => simp
  | succ n =>
    cases k with
    | zero => simp
    | succ k => simp [rStirlingSecond_succ_succ, h]

/-- Vanishing of $S_2^{(r)}(n, k)$ when $k < r$. -/
theorem rStirlingSecond_eq_zero_of_lt_snd (r n : ℕ) {k : ℕ} (h : k < r) :
    rStirlingSecond r n k = 0 := by
  cases n with
  | zero =>
    cases k with
    | zero => simp [rStirlingSecond_zero_zero, Nat.ne_of_gt h]
    | succ k => simp
  | succ n =>
    cases k with
    | zero => simp
    | succ k => simp [rStirlingSecond_succ_succ, h]

/-- Classical $r$-Stirling numbers vanish above the main diagonal ($n < k$). -/
theorem rStirlingSecond_eq_zero_of_lt {r : ℕ} :
    ∀ {n k : ℕ}, n < k → rStirlingSecond r n k = 0
  | _, 0, hk => absurd hk (Nat.not_lt_zero _)
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, hk => by
    rw [rStirlingSecond_succ_succ]
    split_ifs with hlt heq heqk
    · rfl
    · omega
    · rfl
    · rw [rStirlingSecond_eq_zero_of_lt (Nat.lt_of_succ_lt_succ hk),
        rStirlingSecond_eq_zero_of_lt (Nat.lt_of_succ_lt hk), mul_zero, zero_add]

/-- Corner diagonal identity $S_2^{(r)}(r, r) = 1$. -/
@[simp, grind =]
theorem rStirlingSecond_r_self (r : ℕ) : rStirlingSecond r r r = 1 := by
  cases r with
  | zero => rfl
  | succ r => simp [rStirlingSecond_succ_succ]

/-- Shifted column-zero recurrence $S_2^{(r)}(n + 1 + r, r) = r\, S_2^{(r)}(n + r, r)$. -/
theorem rStirlingSecond_add_succ_r (r n : ℕ) :
    rStirlingSecond r (n + 1 + r) r = r * rStirlingSecond r (n + r) r := by
  cases r with
  | zero => simp
  | succ r =>
    have hlt : r < r + 1 := Nat.lt_succ_self r
    rw [show n + 1 + (r + 1) = (n + r + 1) + 1 by omega, rStirlingSecond_succ_succ]
    split_ifs <;> try omega
    rw [rStirlingSecond_eq_zero_of_lt_snd (r + 1) _ hlt, add_zero, add_assoc]

/-- Closed form $S_2^{(r)}(n + r, r) = r^n$ for the $k = r$ column. -/
theorem rStirlingSecond_add_r_right (r n : ℕ) : rStirlingSecond r (n + r) r = r ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [rStirlingSecond_add_succ_r, ih, pow_succ']

/-- Shifted triangular recurrence
$S_2^{(r)}(n + 1 + r, k + 1 + r) = (k + 1 + r)\, S_2^{(r)}(n + r, k + 1 + r)
+ S_2^{(r)}(n + r, k + r)$. -/
theorem rStirlingSecond_add_succ_add_succ (r n k : ℕ) :
    rStirlingSecond r (n + 1 + r) (k + 1 + r) =
      (k + 1 + r) * rStirlingSecond r (n + r) (k + 1 + r) +
        rStirlingSecond r (n + r) (k + r) := by
  rw [show n + 1 + r = (n + r) + 1 by omega, show k + 1 + r = (k + r) + 1 by omega,
    rStirlingSecond_succ_succ]
  simp only [show ¬(n + r + 1 < r ∨ k + r + 1 < r) by omega, ↓reduceIte,
    show n + r + 1 ≠ r by omega]

/-- Shifted diagonal evaluation $S_2^{(r)}(n + r, n + r) = 1$. -/
@[simp, grind =]
theorem rStirlingSecond_add_self (r n : ℕ) : rStirlingSecond r (n + r) (n + r) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [rStirlingSecond_add_succ_add_succ,
      rStirlingSecond_eq_zero_of_lt (by omega : n + r < n + 1 + r), mul_zero, zero_add, ih]

/-- Main-diagonal evaluation $S_2^{(r)}(n, n) = 1$ for $r \le n$. -/
theorem rStirlingSecond_self {r n : ℕ} (h : r ≤ n) : rStirlingSecond r n n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  exact rStirlingSecond_add_self r m

/-- Specialization at $r = 0$: $S_2^{(0)}(n, k) = S_2(n, k)$. -/
@[simp, grind =]
theorem rStirlingSecond_zero_left (n k : ℕ) : rStirlingSecond 0 n k = Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [rStirlingSecond_succ_succ, Nat.not_lt_zero, or_self, ↓reduceIte,
        Nat.add_one_ne_zero, Nat.stirlingSecond_succ_succ, ih (k + 1), ih k]

/-- Degenerate $r$-Stirling numbers of the second kind $S_{2,\lambda}^{(r)}(n, k)$ over a
commutative ring $A$, equal to $0$ if $n < r$ or $k < r$ and to
$S_{2,\lambda}(n - r, k - r \mid r)$ otherwise. -/
def degRStirlingSecond (lam : A) (r n k : ℕ) : A :=
  if n < r ∨ k < r then 0 else degStirlingPoly lam (r : A) (n - r) (k - r)

/-- Unfolding identity for `DegenerateBernoulli.degRStirlingSecond`. -/
theorem degRStirlingSecond_def (lam : A) (r n k : ℕ) :
    degRStirlingSecond lam r n k =
      if n < r ∨ k < r then 0 else degStirlingPoly lam (r : A) (n - r) (k - r) := by
  rfl

/-- Shifted evaluation $S_{2,\lambda}^{(r)}(n + r, k + r) = S_{2,\lambda}(n, k \mid r)$. -/
@[simp, grind =]
theorem degRStirlingSecond_add_add (lam : A) (r n k : ℕ) :
    degRStirlingSecond lam r (n + r) (k + r) = degStirlingPoly lam (r : A) n k := by
  simp [degRStirlingSecond_def]

/-- Base value $S_{2,\lambda}^{(r)}(0, 0) = \delta_{r, 0}$. -/
theorem degRStirlingSecond_zero_zero (lam : A) (r : ℕ) :
    degRStirlingSecond lam r 0 0 = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simpa using degRStirlingSecond_add_add lam 0 0 0
  | succ r => simp [degRStirlingSecond_def]

/-- Boundary vanishing $S_{2,\lambda}^{(r)}(0, k + 1) = 0$. -/
@[simp, grind =]
theorem degRStirlingSecond_zero_succ (lam : A) (r k : ℕ) :
    degRStirlingSecond lam r 0 (k + 1) = 0 := by
  cases r with
  | zero => simp [degRStirlingSecond_def]
  | succ r => simp [degRStirlingSecond_def]

/-- Boundary vanishing $S_{2,\lambda}^{(r)}(n + 1, 0) = 0$. -/
@[simp, grind =]
theorem degRStirlingSecond_succ_zero (lam : A) (r n : ℕ) :
    degRStirlingSecond lam r (n + 1) 0 = 0 := by
  cases r with
  | zero => simp [degRStirlingSecond_def]
  | succ r => simp [degRStirlingSecond_def]

/-- Vanishing of $S_{2,\lambda}^{(r)}(n, k)$ when $n < r$. -/
theorem degRStirlingSecond_eq_zero_of_lt_fst (lam : A) {r n : ℕ} (k : ℕ) (h : n < r) :
    degRStirlingSecond lam r n k = 0 := by
  simp [degRStirlingSecond_def, h]

/-- Vanishing of $S_{2,\lambda}^{(r)}(n, k)$ when $k < r$. -/
theorem degRStirlingSecond_eq_zero_of_lt_snd (lam : A) (r n : ℕ) {k : ℕ} (h : k < r) :
    degRStirlingSecond lam r n k = 0 := by
  simp [degRStirlingSecond_def, h]

/-- Degenerate $r$-Stirling numbers of the second kind vanish above the diagonal ($n < k$). -/
theorem degRStirlingSecond_eq_zero_of_lt (lam : A) (r : ℕ) {n k : ℕ} (h : n < k) :
    degRStirlingSecond lam r n k = 0 := by
  rw [degRStirlingSecond_def]
  split_ifs with hr
  · rfl
  · push Not at hr
    exact degStirlingPoly_eq_zero_of_lt lam (r : A) (by omega)

/-- Corner diagonal identity $S_{2,\lambda}^{(r)}(r, r) = 1$. -/
@[simp, grind =]
theorem degRStirlingSecond_r_self (lam : A) (r : ℕ) : degRStirlingSecond lam r r r = 1 := by
  simpa using degRStirlingSecond_add_add lam r 0 0

/-- Main-diagonal evaluation $S_{2,\lambda}^{(r)}(n, n) = 1$ for $r \le n$. -/
theorem degRStirlingSecond_self (lam : A) {r n : ℕ} (h : r ≤ n) :
    degRStirlingSecond lam r n n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
  simp

/-- Shifted column-$r$ recurrence
$S_{2,\lambda}^{(r)}(n + 1 + r, r) = (r - n\lambda)\, S_{2,\lambda}^{(r)}(n + r, r)$. -/
theorem degRStirlingSecond_add_succ_r (lam : A) (r n : ℕ) :
    degRStirlingSecond lam r (n + 1 + r) r =
      ((r : A) - (n : A) * lam) * degRStirlingSecond lam r (n + r) r := by
  have h1 := degRStirlingSecond_add_add lam r (n + 1) 0
  have h2 := degRStirlingSecond_add_add lam r n 0
  rw [zero_add] at h1 h2
  rw [h1, h2, degStirlingPoly_succ_zero]

/-- Shifted column-$r$ closed form
$S_{2,\lambda}^{(r)}(n + r, r) = (r)_{n, \lambda}$. -/
theorem degRStirlingSecond_add_r_right (lam : A) (r n : ℕ) :
    degRStirlingSecond lam r (n + r) r = degenerateDescFactorial lam (r : A) n := by
  simpa using degRStirlingSecond_add_add lam r n 0

/-- Shifted triangular recurrence
$S_{2,\lambda}^{(r)}(n + 1 + r, k + 1 + r) = (k + 1 + r - n\lambda)\,
S_{2,\lambda}^{(r)}(n + r, k + 1 + r) + S_{2,\lambda}^{(r)}(n + r, k + r)$. -/
theorem degRStirlingSecond_add_succ_add_succ (lam : A) (r n k : ℕ) :
    degRStirlingSecond lam r (n + 1 + r) (k + 1 + r) =
      (((k + 1 + r : ℕ) : A) - (n : A) * lam) * degRStirlingSecond lam r (n + r) (k + 1 + r) +
        degRStirlingSecond lam r (n + r) (k + r) := by
  rw [show n + 1 + r = (n + 1) + r by omega, show k + 1 + r = (k + 1) + r by omega,
    degRStirlingSecond_add_add, degRStirlingSecond_add_add, degRStirlingSecond_add_add,
    degStirlingPoly_succ_succ]
  push_cast
  ring

/-- Step recurrence for `DegenerateBernoulli.degRStirlingSecond` at $(n + 1, k + 1)$. -/
theorem degRStirlingSecond_succ_succ (lam : A) (r n k : ℕ) :
    degRStirlingSecond lam r (n + 1) (k + 1) =
      if n + 1 < r ∨ k + 1 < r then 0
      else if n + 1 = r then if k + 1 = r then 1 else 0
      else ((k + 1 : A) - ((n - r : ℕ) : A) * lam) * degRStirlingSecond lam r n (k + 1) +
        degRStirlingSecond lam r n k := by
  split_ifs with hlt heq heqk
  · rw [degRStirlingSecond_def, ite_eq_left_iff]
    exact fun h ↦ absurd hlt h
  · have hn : n + 1 = r := heq
    have hk : k + 1 = r := heqk
    rw [hn, hk, degRStirlingSecond_r_self]
  · push Not at hlt
    have hk : r < k + 1 := lt_of_le_of_ne hlt.2 (Ne.symm heqk)
    exact degRStirlingSecond_eq_zero_of_lt lam r (by omega)
  · push Not at hlt
    obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (by omega : r ≤ n)
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hlt.2
    have hsub : n - r = n' := by omega
    rw [hsub]
    rcases Nat.eq_zero_or_pos k' with rfl | hkpos
    · have hk0 : k + 1 = r := by omega
      have hkr : k < r := by omega
      rw [show n + 1 = n' + 1 + r by omega, hk0, degRStirlingSecond_add_succ_r,
        degRStirlingSecond_eq_zero_of_lt_snd lam r n hkr, add_zero, show n' + r = n by omega,
        ← hk0]
      push_cast
      ring
    · obtain ⟨k'', rfl⟩ := Nat.exists_eq_add_of_le' hkpos
      have hk1 : k + 1 = k'' + 1 + r := by omega
      have hk0 : k = k'' + r := by omega
      rw [show n + 1 = n' + 1 + r by omega, hk1, degRStirlingSecond_add_succ_add_succ, hk0,
        show n' + r = n by omega, ← hk1, ← hk0]
      push_cast
      ring

private lemma degStirlingPoly_zero_eq_rStirlingSecond (r m j : ℕ) :
    degStirlingPoly (0 : A) (r : A) m j = (rStirlingSecond r (m + r) (j + r) : A) := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j =>
      rw [degStirlingPoly_zero_succ,
        rStirlingSecond_eq_zero_of_lt (by omega : 0 + r < j + 1 + r), Nat.cast_zero]
  | succ m ih =>
    cases j with
    | zero =>
      rw [degStirlingPoly_succ_zero, mul_zero, sub_zero, ih 0, zero_add,
        rStirlingSecond_add_succ_r, Nat.cast_mul]
    | succ j =>
      rw [degStirlingPoly_succ_succ, mul_zero, sub_zero, ih (j + 1), ih j,
        rStirlingSecond_add_succ_add_succ]
      push_cast
      ring

/-- Classical limit at $\lambda = 0$: $S_{2,0}^{(r)}(n, k) = S_2^{(r)}(n, k)$ in any commutative
ring $A$. -/
@[simp, grind =]
theorem degRStirlingSecond_zero_left (r n k : ℕ) :
    degRStirlingSecond (0 : A) r n k = (rStirlingSecond r n k : A) := by
  by_cases h : n < r ∨ k < r
  · rcases h with hn | hk
    · rw [degRStirlingSecond_eq_zero_of_lt_fst (0 : A) k hn, rStirlingSecond_eq_zero_of_lt_fst k hn,
        Nat.cast_zero]
    · rw [degRStirlingSecond_eq_zero_of_lt_snd (0 : A) r n hk,
        rStirlingSecond_eq_zero_of_lt_snd r n hk, Nat.cast_zero]
  · push Not at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h.2
    rw [degRStirlingSecond_add_add, degStirlingPoly_zero_eq_rStirlingSecond]

/-- Specialization at $r = 0$: $S_{2,\lambda}^{(0)}(n, k) = S_{2,\lambda}(n, k)$. -/
theorem degRStirlingSecond_zero_order (lam : A) (n k : ℕ) :
    degRStirlingSecond lam 0 n k = degStirlingSecond lam n k := by
  simp [degRStirlingSecond_def, degStirlingSecond_def]

/-- Ring homomorphisms preserve degenerate $r$-Stirling numbers of the second kind. -/
theorem RingHom.map_degRStirlingSecond {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (r n k : ℕ) :
    f (degRStirlingSecond lam r n k) = degRStirlingSecond (f lam) r n k := by
  rw [degRStirlingSecond_def, degRStirlingSecond_def]
  split_ifs
  · exact map_zero f
  · rw [RingHom.map_degStirlingPoly, map_natCast]

end Definitions

/-! ### Factorial-cleared identities and falling-factorial basis expansions -/

section RingIdentities

variable {A : Type*} [CommRing A]

/-- Factorial-cleared explicit sum formula
$k!\, S_{2,\lambda}(n, k \mid x) = \sum_{l=0}^k \binom{k}{l} (-1)^{k - l} (l + x)_{n, \lambda}$
over any commutative ring $A$. -/
theorem factorial_mul_degStirlingPoly (lam x : A) (n k : ℕ) :
    (k.factorial : A) * degStirlingPoly lam x n k =
      ∑ l ∈ Finset.range (k + 1),
        (k.choose l : A) * (-1 : A) ^ (k - l) * degenerateDescFactorial lam ((l : A) + x) n := by
  induction n generalizing k with
  | zero =>
    have hbin : ∑ l ∈ Finset.range (k + 1), (k.choose l : A) * (-1 : A) ^ (k - l) =
        (1 + (-1 : A)) ^ k := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [one_pow, one_mul, mul_comm]
    simp only [degenerateDescFactorial_zero, mul_one, hbin, add_neg_cancel]
    cases k with
    | zero => simp
    | succ k => simp [zero_pow (Nat.succ_ne_zero k)]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hsplit : ∀ l ∈ Finset.range (k + 2),
          ((k + 1).choose l : A) * (-1 : A) ^ (k + 1 - l) *
              degenerateDescFactorial lam ((l : A) + x) (n + 1) =
            ((k + 1 : A) + x - (n : A) * lam) *
                (((k + 1).choose l : A) * (-1 : A) ^ (k + 1 - l) *
                  degenerateDescFactorial lam ((l : A) + x) n) -
              ((k + 1).choose l * (k + 1 - l) : ℕ) •
                ((-1 : A) ^ (k + 1 - l) * degenerateDescFactorial lam ((l : A) + x) n) := by
        intro l hl
        have hle : l ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hcast : ((k + 1 - l : ℕ) : A) = (k + 1 : A) - (l : A) := by
          rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one]
        rw [degenerateDescFactorial_succ, nsmul_eq_mul, Nat.cast_mul, hcast]
        ring
      have hsub :
          ∑ l ∈ Finset.range (k + 2),
              ((k + 1).choose l * (k + 1 - l) : ℕ) •
                ((-1 : A) ^ (k + 1 - l) * degenerateDescFactorial lam ((l : A) + x) n) =
            -((k + 1 : A) *
              ∑ l ∈ Finset.range (k + 1),
                (k.choose l : A) * (-1 : A) ^ (k - l) *
                  degenerateDescFactorial lam ((l : A) + x) n) := by
        rw [Finset.sum_range_succ, Nat.sub_self, mul_zero, zero_smul, add_zero, Finset.mul_sum]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hch : (k + 1).choose l * (k + 1 - l) = (k + 1) * k.choose l := by
          refine Nat.mul_right_cancel
            (Nat.mul_pos (Nat.factorial_pos l) (Nat.factorial_pos (k - l))) ?_
          have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : l ≤ k + 1)
          have h2 := Nat.choose_mul_factorial_mul_factorial hlk
          calc
            (k + 1).choose l * (k + 1 - l) * (l.factorial * (k - l).factorial)
                = (k + 1).choose l * l.factorial *
                    ((k + 1 - l) * (k - l).factorial) := by ring
            _ = (k + 1).choose l * l.factorial * (k + 1 - l).factorial := by
                rw [show k + 1 - l = (k - l) + 1 by omega, Nat.factorial_succ]
            _ = (k + 1).factorial := h1
            _ = (k + 1) * k.factorial := Nat.factorial_succ k
            _ = (k + 1) * (k.choose l * l.factorial * (k - l).factorial) := by rw [h2]
            _ = (k + 1) * k.choose l * (l.factorial * (k - l).factorial) := by ring
        have hpow : (-1 : A) ^ (k + 1 - l) = -((-1 : A) ^ (k - l)) := by
          rw [show k + 1 - l = (k - l) + 1 by omega, pow_succ]
          ring
        rw [nsmul_eq_mul, hch, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hpow]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hsub,
        sub_neg_eq_add, ← ih (k + 1), ← ih k, degStirlingPoly_succ_succ, Nat.factorial_succ]
      push_cast
      ring

/-- Factorial-cleared explicit sum formula
$k!\, S_{2,\lambda}(n, k) = \sum_{j=0}^k \binom{k}{j} (-1)^{k - j} (j)_{n, \lambda}$
over any commutative ring $A$. -/
theorem factorial_mul_degStirlingSecond (lam : A) (n k : ℕ) :
    (k.factorial : A) * degStirlingSecond lam n k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateDescFactorial lam (j : A) n := by
  simpa [degStirlingSecond_def] using factorial_mul_degStirlingPoly lam (0 : A) n k

/-- Factorial-cleared explicit sum formula
$k!\, S_{2,\lambda}^{(r)}(n + r, k + r) = \sum_{j=0}^k \binom{k}{j} (-1)^{k - j}
(r + j)_{n, \lambda}$
over any commutative ring $A$. -/
theorem factorial_mul_degRStirlingSecond (lam : A) (r n k : ℕ) :
    (k.factorial : A) * degRStirlingSecond lam r (n + r) (k + r) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) *
          degenerateDescFactorial lam ((r + j : ℕ) : A) n := by
  have h := factorial_mul_degStirlingPoly lam (r : A) n k
  rw [← degRStirlingSecond_add_add] at h
  refine h.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [Nat.cast_add, add_comm (r : A) (j : A)]

/-- General shifted falling-factorial expansion
$(x + y)_{n, \lambda} = \sum_{k=0}^n S_{2,\lambda}(n, k \mid y)\, (x)_k$
over any commutative ring $A$. -/
theorem degenerateDescFactorial_add_eq_sum_degStirlingPoly (lam x y : A) (n : ℕ) :
    degenerateDescFactorial lam (x + y) n =
      ∑ k ∈ Finset.range (n + 1),
        degStirlingPoly lam y n k * (descPochhammer A k).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        degStirlingPoly lam y n k * (descPochhammer A k).eval x * (x + y - (n : A) * lam) =
          degStirlingPoly lam y n k * (descPochhammer A (k + 1)).eval x +
            ((k : A) + y - (n : A) * lam) *
              (degStirlingPoly lam y n k * (descPochhammer A k).eval x) := fun k _ ↦ by
      rw [descPochhammer_succ_eval]
      ring
    have htop :
        (((n + 1 : ℕ) : A) + y - (n : A) * lam) *
            (degStirlingPoly lam y n (n + 1) * (descPochhammer A (n + 1)).eval x) = 0 := by
      simp [degStirlingPoly_eq_zero_of_lt lam y n.lt_succ_self]
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
            ((k : A) + y - (n : A) * lam) *
              (degStirlingPoly lam y n k * (descPochhammer A k).eval x) =
          ∑ k ∈ Finset.range (n + 2),
            ((k : A) + y - (n : A) * lam) *
              (degStirlingPoly lam y n k * (descPochhammer A k).eval x) := by
      symm
      rw [Finset.sum_range_succ, htop, add_zero]
    have hS2 :
        ∑ k ∈ Finset.range (n + 1),
            ((k : A) + y - (n : A) * lam) *
              (degStirlingPoly lam y n k * (descPochhammer A k).eval x) =
          (y - (n : A) * lam) * (degStirlingPoly lam y n 0 * (descPochhammer A 0).eval x) +
            ∑ k ∈ Finset.range (n + 1),
              (((k + 1 : ℕ) : A) + y - (n : A) * lam) *
                (degStirlingPoly lam y n (k + 1) * (descPochhammer A (k + 1)).eval x) := by
      rw [hsum, Finset.sum_range_succ']
      simp [add_comm]
    have hmid :
        ∑ k ∈ Finset.range (n + 1),
            ((((k + 1 : ℕ) : A) + y - (n : A) * lam) *
                (degStirlingPoly lam y n (k + 1) * (descPochhammer A (k + 1)).eval x) +
              degStirlingPoly lam y n k * (descPochhammer A (k + 1)).eval x) =
          ∑ k ∈ Finset.range (n + 1),
            degStirlingPoly lam y (n + 1) (k + 1) * (descPochhammer A (k + 1)).eval x := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [degStirlingPoly_succ_succ]
      push_cast
      ring
    rw [degenerateDescFactorial_succ, ih, Finset.sum_mul, Finset.sum_congr rfl hsplit,
      Finset.sum_add_distrib, hS2, add_comm (∑ k ∈ Finset.range (n + 1),
        degStirlingPoly lam y n k * (descPochhammer A (k + 1)).eval x), add_assoc,
      ← Finset.sum_add_distrib, hmid, Finset.sum_range_succ' (fun k ↦
        degStirlingPoly lam y (n + 1) k * (descPochhammer A k).eval x) (n + 1),
      degStirlingPoly_succ_zero]
    simp only [descPochhammer_zero, eval_one, mul_one]
    ring

/-- Falling-factorial expansion $(x)_{n, \lambda} = \sum_{k=0}^n S_{2,\lambda}(n, k)\, (x)_k$
over any commutative ring $A$. -/
theorem degenerateDescFactorial_eq_sum_degStirlingSecond (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * (descPochhammer A k).eval x := by
  simpa [degStirlingSecond_def] using
    degenerateDescFactorial_add_eq_sum_degStirlingPoly lam x (0 : A) n

/-- Shifted falling-factorial expansion
$(x + r)_{n, \lambda} = \sum_{k=0}^n S_{2,\lambda}^{(r)}(n + r, k + r)\, (x)_k$
over any commutative ring $A$. -/
theorem degenerateDescFactorial_add_nat_eq_sum_degRStirlingSecond (lam x : A) (r n : ℕ) :
    degenerateDescFactorial lam (x + (r : A)) n =
      ∑ k ∈ Finset.range (n + 1),
        degRStirlingSecond lam r (n + r) (k + r) * (descPochhammer A k).eval x := by
  simpa using degenerateDescFactorial_add_eq_sum_degStirlingPoly lam x (r : A) n

private lemma sum_Ico_eq_sum_range_degStirlingPoly_aux (lam x : A) (n k : ℕ) :
    ∑ l ∈ Finset.Ico k (n + 1),
        (n.choose l : A) * degStirlingSecond lam l k * degenerateDescFactorial lam x (n - l) =
      ∑ l ∈ Finset.range (n + 1),
        (n.choose l : A) * degStirlingSecond lam l k * degenerateDescFactorial lam x (n - l) := by
  by_cases hkn : k ≤ n + 1
  · rw [← Finset.sum_range_add_sum_Ico _ hkn]
    have hzero : ∑ l ∈ Finset.range k,
        (n.choose l : A) * degStirlingSecond lam l k * degenerateDescFactorial lam x (n - l) =
        0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [degStirlingSecond_eq_zero_of_lt lam (Finset.mem_range.mp hl), mul_zero, zero_mul]
    rw [hzero, zero_add]
  · have hIco : Finset.Ico k (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hIco, Finset.sum_empty]
    symm
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hlk : l < k := lt_of_lt_of_le (Finset.mem_range.mp hl) (by omega)
    rw [degStirlingSecond_eq_zero_of_lt lam hlk, mul_zero, zero_mul]

/-- Binomial convolution identity
$S_{2,\lambda}(n, k \mid x) = \sum_{l=k}^n \binom{n}{l} S_{2,\lambda}(l, k)\, (x)_{n - l, \lambda}$
over any commutative ring $A$. -/
theorem degStirlingPoly_eq_sum_choose (lam x : A) (n k : ℕ) :
    degStirlingPoly lam x n k =
      ∑ l ∈ Finset.Ico k (n + 1),
        (n.choose l : A) * degStirlingSecond lam l k * degenerateDescFactorial lam x (n - l) := by
  rw [sum_Ico_eq_sum_range_degStirlingPoly_aux]
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [degStirlingPoly_zero_right_eq, Finset.sum_range_succ']
      have htail : ∑ l ∈ Finset.range (n + 1),
          ((n + 1).choose (l + 1) : A) * degStirlingSecond lam (l + 1) 0 *
            degenerateDescFactorial lam x (n + 1 - (l + 1)) = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp
      rw [htail, zero_add]
      simp
    | succ k =>
      have hterm : ∀ l ∈ Finset.range (n + 1),
          ((k + 1 : A) + x - (n : A) * lam) *
              ((n.choose l : A) * degStirlingSecond lam l (k + 1) *
                degenerateDescFactorial lam x (n - l)) +
            (n.choose l : A) * degStirlingSecond lam l k *
              degenerateDescFactorial lam x (n - l) =
            (n.choose l : A) * degStirlingSecond lam (l + 1) (k + 1) *
                degenerateDescFactorial lam x (n - l) +
              (n.choose l : A) * degStirlingSecond lam l (k + 1) *
                degenerateDescFactorial lam x (n + 1 - l) := fun l hl ↦ by
        have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have hcast : (n : A) = (l : A) + ((n - l : ℕ) : A) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le hln]
        rw [degStirlingSecond_succ_succ, show n + 1 - l = (n - l) + 1 by omega,
          degenerateDescFactorial_succ, hcast]
        ring
      have hshift :
          ∑ l ∈ Finset.range (n + 1),
              (n.choose l : A) * degStirlingSecond lam (l + 1) (k + 1) *
                degenerateDescFactorial lam x (n - l) =
            ∑ l ∈ Finset.range (n + 1),
              (n.choose l : A) * degStirlingSecond lam (l + 1) (k + 1) *
                degenerateDescFactorial lam x (n + 1 - (l + 1)) := by
        refine Finset.sum_congr rfl fun l _ ↦ by rw [Nat.succ_sub_succ_eq_sub]
      have htop : (n.choose (n + 1) : A) * degStirlingSecond lam (n + 1) (k + 1) *
          degenerateDescFactorial lam x (n + 1 - (n + 1)) = 0 := by
        rw [Nat.choose_eq_zero_of_lt n.lt_succ_self, Nat.cast_zero, zero_mul, zero_mul]
      have hs2 :
          ∑ l ∈ Finset.range (n + 1),
              (n.choose l : A) * degStirlingSecond lam l (k + 1) *
                degenerateDescFactorial lam x (n + 1 - l) =
            ∑ l ∈ Finset.range (n + 1),
              (n.choose (l + 1) : A) * degStirlingSecond lam (l + 1) (k + 1) *
                degenerateDescFactorial lam x (n + 1 - (l + 1)) := by
        rw [← add_zero (∑ l ∈ Finset.range (n + 1), _), ← htop,
          ← Finset.sum_range_succ (fun l ↦ (n.choose l : A) *
            degStirlingSecond lam l (k + 1) * degenerateDescFactorial lam x (n + 1 - l)) (n + 1),
          Finset.sum_range_succ']
        simp
      rw [degStirlingPoly_succ_succ, ih (k + 1), ih k, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hshift, hs2, ← Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun l ↦ ((n + 1).choose l : A) *
        degStirlingSecond lam l (k + 1) * degenerateDescFactorial lam x (n + 1 - l)) (n + 1)]
      simp only [degStirlingSecond_zero_succ, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring

/-- Binomial convolution identity
$S_{2,\lambda}^{(r)}(n + r, k + r) = \sum_{l=k}^n \binom{n}{l} S_{2,\lambda}(l, k)\,
(r)_{n - l, \lambda}$
over any commutative ring $A$. -/
theorem degRStirlingSecond_eq_sum_choose (lam : A) (r n k : ℕ) :
    degRStirlingSecond lam r (n + r) (k + r) =
      ∑ l ∈ Finset.Ico k (n + 1),
        (n.choose l : A) * degStirlingSecond lam l k *
          degenerateDescFactorial lam (r : A) (n - l) :=
  (degRStirlingSecond_add_add lam r n k).trans (degStirlingPoly_eq_sum_choose lam (r : A) n k)

end RingIdentities

/-! ### Inverse-factorial identities and formal exponential generating series -/

section RatAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_factorial_cancel_eq (k : ℕ) (a b : R) (h : (k.factorial : R) * a = b) :
    a = algebraMap ℚ R (1 / (k.factorial : ℚ)) * b := by
  rw [← h, ← mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_mul]

/-- Inverse-factorial sum formula
$S_{2,\lambda}(n, k) = \frac{1}{k!} \sum_{j=0}^k \binom{k}{j} (-1)^{k - j} (j)_{n, \lambda}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degStirlingSecond_eq_inv_factorial_mul_sum (lam : R) (n k : ℕ) :
    degStirlingSecond lam n k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateDescFactorial lam (j : R) n :=
  inv_factorial_cancel_eq k _ _ (factorial_mul_degStirlingSecond lam n k)

/-- Inverse-factorial sum formula
$S_{2,\lambda}^{(r)}(n + r, k + r) = \frac{1}{k!} \sum_{j=0}^k \binom{k}{j} (-1)^{k - j}
(r + j)_{n, \lambda}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degRStirlingSecond_eq_inv_factorial_mul_sum (lam : R) (r n k : ℕ) :
    degRStirlingSecond lam r (n + r) (k + r) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : R) * (-1 : R) ^ (k - j) * degenerateDescFactorial lam ((r + j : ℕ) : R) n :=
  inv_factorial_cancel_eq k _ _ (factorial_mul_degRStirlingSecond lam r n k)

/-- Inverse-factorial sum formula
$S_{2,\lambda}(n, k \mid x) = \frac{1}{k!} \sum_{l=0}^k \binom{k}{l} (-1)^{k - l}
(l + x)_{n, \lambda}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degStirlingPoly_eq_inv_factorial_mul_sum (lam x : R) (n k : ℕ) :
    degStirlingPoly lam x n k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) *
        ∑ l ∈ Finset.range (k + 1),
          (k.choose l : R) * (-1 : R) ^ (k - l) * degenerateDescFactorial lam ((l : R) + x) n :=
  inv_factorial_cancel_eq k _ _ (factorial_mul_degStirlingPoly lam x n k)

private lemma degExp_one_pow (lam : R) (j : ℕ) :
    (PowerSeries.degExp lam 1) ^ j = PowerSeries.degExp lam (j : R) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_add, Nat.cast_one]

/-- Binomial expansion of $\frac{1}{k!} (e_\lambda(X) - 1)^k e_\lambda^x(X)$ as a finite sum of
shifted degenerate exponential power series. -/
private lemma inv_factorial_mul_degExp_sub_one_pow_mul_degExp_eq_sum (lam x : R) (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k *
        PowerSeries.degExp lam x =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : R) * (-1 : R) ^ (k - j)) • PowerSeries.degExp lam ((j : R) + x) := by
  rw [sub_eq_add_neg, add_pow, smul_mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degExp_one_pow, PowerSeries.smul_eq_C_mul, PowerSeries.degExp_add]
  have h1 : (-1 : R⟦X⟧) ^ (k - j) = PowerSeries.C ((-1 : R) ^ (k - j)) := by simp
  have h2 : ((k.choose j : ℕ) : R⟦X⟧) = PowerSeries.C (k.choose j : R) := by simp
  have hC : PowerSeries.C ((k.choose j : R) * (-1 : R) ^ (k - j)) =
      PowerSeries.C (k.choose j : R) * PowerSeries.C ((-1 : R) ^ (k - j)) := map_mul _ _ _
  rw [h1, h2, hC]
  ring

/-- Formal generating series
$\frac{1}{k!} (e_\lambda(X) - 1)^k e_\lambda^x(X) = \sum_{n=k}^{\infty} S_{2,\lambda}(n, k \mid x)
\frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem inv_factorial_mul_degExp_sub_one_pow_mul_degExp (lam x : R) (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k *
        PowerSeries.degExp lam x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingPoly lam x n k := by
  rw [inv_factorial_mul_degExp_sub_one_pow_mul_degExp_eq_sum]
  ext n
  rw [PowerSeries.coeff_smul, map_sum, PowerSeries.coeff_mk, smul_eq_mul,
    degStirlingPoly_eq_inv_factorial_mul_sum]
  have hmul :
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
            ∑ l ∈ Finset.range (k + 1),
              (k.choose l : R) * (-1 : R) ^ (k - l) *
                degenerateDescFactorial lam ((l : R) + x) n) =
        ∑ l ∈ Finset.range (k + 1),
          algebraMap ℚ R (1 / (n.factorial : ℚ)) *
            (algebraMap ℚ R (1 / (k.factorial : ℚ)) *
              ((k.choose l : R) * (-1 : R) ^ (k - l) *
                degenerateDescFactorial lam ((l : R) + x) n)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hmul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_degExp, smul_eq_mul, Algebra.smul_def, ← one_div]
  ring

/-- Coefficient extraction for $\frac{1}{k!} (e_\lambda(X) - 1)^k e_\lambda^x(X)$. -/
theorem coeff_inv_factorial_mul_degExp_sub_one_pow_mul_degExp (lam x : R) (n k : ℕ) :
    PowerSeries.coeff n
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k *
          PowerSeries.degExp lam x) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingPoly lam x n k := by
  rw [inv_factorial_mul_degExp_sub_one_pow_mul_degExp, PowerSeries.coeff_mk]

/-- Formal generating series
$\frac{1}{k!} (e_\lambda(X) - 1)^k = \sum_{n=k}^{\infty} S_{2,\lambda}(n, k) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem inv_factorial_mul_degExp_sub_one_pow (lam : R) (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingSecond lam n k := by
  simpa [degStirlingSecond_def] using
    inv_factorial_mul_degExp_sub_one_pow_mul_degExp lam (0 : R) k

/-- Expanded binomial form
$\frac{1}{k!} (e_\lambda(X) - 1)^k = \frac{1}{k!} \sum_{j=0}^k \binom{k}{j} (-1)^{k - j}
e_\lambda^j(X)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem inv_factorial_mul_degExp_sub_one_pow_eq_sum (lam : R) (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : R) * (-1 : R) ^ (k - j)) • PowerSeries.degExp lam (j : R) := by
  simpa using inv_factorial_mul_degExp_sub_one_pow_mul_degExp_eq_sum lam (0 : R) k

/-- Coefficient extraction for $\frac{1}{k!} (e_\lambda(X) - 1)^k$:
$[X^n] \frac{1}{k!} (e_\lambda(X) - 1)^k = \frac{1}{n!} S_{2,\lambda}(n, k)
= \frac{1}{n!} \left(\frac{1}{k!} \sum_{j=0}^k \binom{k}{j} (-1)^{k - j} (j)_{n,\lambda}\right)$. -/
theorem coeff_inv_factorial_mul_degExp_sub_one_pow (lam : R) (n k : ℕ) :
    PowerSeries.coeff n
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degStirlingSecond lam n k := by
  rw [inv_factorial_mul_degExp_sub_one_pow, PowerSeries.coeff_mk]

/-- Formal generating series
$e_\lambda^r(X) \frac{1}{k!} (e_\lambda(X) - 1)^k = \sum_{n=k}^{\infty}
S_{2,\lambda}^{(r)}(n + r, k + r) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_nat_mul_inv_factorial_degExp_sub_one_pow (lam : R) (r k : ℕ) :
    PowerSeries.degExp lam (r : R) *
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k) =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRStirlingSecond lam r (n + r) (k + r) := by
  rw [mul_comm, inv_factorial_mul_degExp_sub_one_pow_mul_degExp]
  simp

/-- Expanded binomial form
$e_\lambda^r(X) \frac{1}{k!} (e_\lambda(X) - 1)^k = \frac{1}{k!} \sum_{j=0}^k \binom{k}{j}
(-1)^{k - j} e_\lambda^{r + j}(X)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_nat_mul_inv_factorial_degExp_sub_one_pow_eq_sum (lam : R) (r k : ℕ) :
    PowerSeries.degExp lam (r : R) *
        (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k) =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : R) * (-1 : R) ^ (k - j)) • PowerSeries.degExp lam ((r + j : ℕ) : R) := by
  rw [mul_comm, inv_factorial_mul_degExp_sub_one_pow_mul_degExp_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_add, add_comm (r : R) (j : R)]

/-- Coefficient extraction for $e_\lambda^r(X) \frac{1}{k!} (e_\lambda(X) - 1)^k$. -/
theorem coeff_degExp_nat_mul_inv_factorial_degExp_sub_one_pow (lam : R) (r n k : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.degExp lam (r : R) *
          (algebraMap ℚ R (1 / (k.factorial : ℚ)) • (PowerSeries.degExp lam 1 - 1) ^ k)) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degRStirlingSecond lam r (n + r) (k + r) := by
  rw [degExp_nat_mul_inv_factorial_degExp_sub_one_pow, PowerSeries.coeff_mk]

end RatAlgebra

/-! ### Iterated forward differences and alternating binomial sums -/

section ForwardDiff

variable {A : Type*} [CommRing A]

/-- Iterated forward-difference expansion
$\Delta^k f(x) = \sum_{j=0}^k \binom{k}{j} (-1)^{k - j} f(j + x)$
for any function $f : A \to A$ on a commutative ring $A$. -/
theorem fwdDiff_iter_eq_sum_shift_ring (f : A → A) (k : ℕ) (x : A) :
    Δ_[1]^[k] f x =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : A) * (-1 : A) ^ (k - j) * f ((j : A) + x) := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_one, add_comm x (j : A), zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, mul_comm ((-1 : A) ^ (k - j)) (k.choose j : A)]

/-- Iterated forward difference of the degenerate falling factorial in explicit binomial-sum form:
$\Delta^k (x)_{n, \lambda} = \sum_{j=0}^k \binom{k}{j} (-1)^{k - j} (j + x)_{n, \lambda}$
over any commutative ring $A$. -/
theorem fwdDiff_iter_degenerateDescFactorial_eq_sum (lam x : A) (n k : ℕ) :
    Δ_[1]^[k] (fun y : A ↦ degenerateDescFactorial lam y n) x =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateDescFactorial lam ((j : A) + x) n :=
  fwdDiff_iter_eq_sum_shift_ring (fun y : A ↦ degenerateDescFactorial lam y n) k x

/-- Iterated forward difference of the degenerate falling factorial:
$\Delta^k (x)_{n, \lambda} = k!\, S_{2,\lambda}(n, k \mid x)$ over any commutative ring $A$. -/
theorem fwdDiff_iter_degenerateDescFactorial (lam x : A) (n k : ℕ) :
    Δ_[1]^[k] (fun y : A ↦ degenerateDescFactorial lam y n) x =
      (k.factorial : A) * degStirlingPoly lam x n k := by
  rw [fwdDiff_iter_degenerateDescFactorial_eq_sum, factorial_mul_degStirlingPoly]

/-- Iterated forward difference of the degenerate falling factorial at $0$:
$\Delta^k (0)_{n, \lambda} = k!\, S_{2,\lambda}(n, k)$ over any commutative ring $A$. -/
theorem fwdDiff_iter_degenerateDescFactorial_zero (lam : A) (n k : ℕ) :
    Δ_[1]^[k] (fun y : A ↦ degenerateDescFactorial lam y n) 0 =
      (k.factorial : A) * degStirlingSecond lam n k := by
  simpa [degStirlingSecond_def] using fwdDiff_iter_degenerateDescFactorial lam (0 : A) n k

/-- Binomial-sum form of the iterated forward difference at $0$:
$\Delta^k (0)_{n, \lambda} = \sum_{j=0}^k \binom{k}{j} (-1)^{k - j} (j)_{n, \lambda}$
over any commutative ring $A$. -/
theorem fwdDiff_iter_degenerateDescFactorial_zero_eq_sum (lam : A) (n k : ℕ) :
    Δ_[1]^[k] (fun y : A ↦ degenerateDescFactorial lam y n) 0 =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateDescFactorial lam (j : A) n := by
  simpa using fwdDiff_iter_degenerateDescFactorial_eq_sum lam (0 : A) n k

/-- Iterated forward difference of the degenerate falling factorial at a natural number $r$:
$\Delta^k (r)_{n, \lambda} = \sum_{j=0}^k \binom{k}{j} (-1)^{k - j} (j + r)_{n, \lambda}$
over any commutative ring $A$. -/
theorem fwdDiff_iter_degenerateDescFactorial_nat (lam : A) (r n k : ℕ) :
    Δ_[1]^[k] (fun y : A ↦ degenerateDescFactorial lam y n) (r : A) =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) *
          degenerateDescFactorial lam ((j + r : ℕ) : A) n := by
  simpa [Nat.cast_add] using fwdDiff_iter_degenerateDescFactorial_eq_sum lam (r : A) n k

/-- Degenerate $r$-Stirling expression for the iterated forward difference at $r$:
$\Delta^k (r)_{n, \lambda} = k!\, S_{2,\lambda}^{(r)}(n + r, k + r)$
over any commutative ring $A$. -/
theorem fwdDiff_iter_degenerateDescFactorial_nat_eq_degRStirlingSecond (lam : A) (r n k : ℕ) :
    Δ_[1]^[k] (fun y : A ↦ degenerateDescFactorial lam y n) (r : A) =
      (k.factorial : A) * degRStirlingSecond lam r (n + r) (k + r) := by
  simpa using fwdDiff_iter_degenerateDescFactorial lam (r : A) n k

/-- Alternating binomial sum identity
$\sum_{j=0}^k \binom{k}{j} (-1)^j (j + r)_{n, \lambda} = (-1)^k k! \sum_{l=k}^n \binom{n}{l}
S_{2,\lambda}(l, k)\, (r)_{n - l, \lambda}$
over any commutative ring $A$. -/
theorem sum_choose_neg_one_pow_degenerateDescFactorial_add_nat (lam : A) (r n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ j * degenerateDescFactorial lam ((j + r : ℕ) : A) n =
      (-1 : A) ^ k * (k.factorial : A) *
        ∑ l ∈ Finset.Ico k (n + 1),
          (n.choose l : A) * degStirlingSecond lam l k *
            degenerateDescFactorial lam (r : A) (n - l) := by
  have hfac :
      (k.factorial : A) * degRStirlingSecond lam r (n + r) (k + r) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j : A) * (-1 : A) ^ (k - j) *
            degenerateDescFactorial lam ((j + r : ℕ) : A) n := by
    rw [factorial_mul_degRStirlingSecond]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.add_comm r j]
  rw [← degRStirlingSecond_eq_sum_choose, mul_assoc, hfac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (-1 : A) ^ k * (-1 : A) ^ (k - j) = (-1 : A) ^ j := by
    rw [← pow_add]
    have hexp : k + (k - j) = 2 * (k - j) + j := by omega
    rw [hexp, pow_add, pow_mul]
    simp
  calc
    (k.choose j : A) * (-1 : A) ^ j * degenerateDescFactorial lam ((j + r : ℕ) : A) n
        = (k.choose j : A) * ((-1 : A) ^ k * (-1 : A) ^ (k - j)) *
            degenerateDescFactorial lam ((j + r : ℕ) : A) n := by rw [hpow]
    _ = (-1 : A) ^ k *
          ((k.choose j : A) * (-1 : A) ^ (k - j) *
            degenerateDescFactorial lam ((j + r : ℕ) : A) n) := by ring

/-- Forward-difference form of the alternating binomial sum:
$\sum_{j=0}^k \binom{k}{j} (-1)^j (j + r)_{n, \lambda} = (-1)^k \Delta^k (r)_{n, \lambda}$
over any commutative ring $A$. -/
theorem sum_choose_neg_one_pow_degenerateDescFactorial_add_nat_eq_fwdDiff (lam : A) (r n k : ℕ) :
    ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ j * degenerateDescFactorial lam ((j + r : ℕ) : A) n =
      (-1 : A) ^ k * Δ_[1]^[k] (fun y : A ↦ degenerateDescFactorial lam y n) (r : A) := by
  rw [sum_choose_neg_one_pow_degenerateDescFactorial_add_nat, ← degRStirlingSecond_eq_sum_choose,
    mul_assoc, ← fwdDiff_iter_degenerateDescFactorial_nat_eq_degRStirlingSecond]

end ForwardDiff

/-! ### Real limits and non-vacuity witness -/

section RealLimits

private theorem continuous_degStirlingPoly (x : ℝ) (n k : ℕ) :
    Continuous (fun lam : ℝ ↦ degStirlingPoly lam x n k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simpa [degStirlingPoly_zero_zero] using continuous_const
    | succ k => simpa using continuous_const
  | succ n ih =>
    cases k with
    | zero =>
      simp_rw [degStirlingPoly_succ_zero]
      have h0 := ih 0
      fun_prop
    | succ k =>
      simp_rw [degStirlingPoly_succ_succ]
      have h1 := ih (k + 1)
      have h0 := ih k
      fun_prop

/-- Real classical limit $\lim_{\lambda \to 0} S_{2,\lambda}(n, k) = S_2(n, k)$ for all
$n, k \in \mathbb{N}$. -/
theorem Real.tendsto_degStirlingSecond_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degStirlingSecond lam n k) (𝓝 0)
      (𝓝 (Nat.stirlingSecond n k : ℝ)) := by
  have hc : Continuous (fun lam : ℝ ↦ degStirlingSecond lam n k) :=
    continuous_degStirlingPoly 0 n k
  simpa [degStirlingSecond_zero_left] using hc.tendsto 0

/-- Real classical limit $\lim_{\lambda \to 0} S_{2,\lambda}^{(r)}(n, k) = S_2^{(r)}(n, k)$ for
all $r, n, k \in \mathbb{N}$. -/
theorem Real.tendsto_degRStirlingSecond_zero (r n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degRStirlingSecond lam r n k) (𝓝 0)
      (𝓝 (rStirlingSecond r n k : ℝ)) := by
  by_cases h : n < r ∨ k < r
  · have h0 : (fun lam : ℝ ↦ degRStirlingSecond lam r n k) = fun _ ↦ (0 : ℝ) := by
      ext lam
      rcases h with hn | hk
      · exact degRStirlingSecond_eq_zero_of_lt_fst lam k hn
      · exact degRStirlingSecond_eq_zero_of_lt_snd lam r n hk
    have hr0 : (rStirlingSecond r n k : ℝ) = 0 := by
      rcases h with hn | hk
      · simp [rStirlingSecond_eq_zero_of_lt_fst k hn]
      · simp [rStirlingSecond_eq_zero_of_lt_snd r n hk]
    rw [h0, hr0]
    exact tendsto_const_nhds
  · push Not at h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h.1
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h.2
    have hc : Continuous (fun lam : ℝ ↦ degRStirlingSecond lam r (m + r) (j + r)) := by
      simpa [degRStirlingSecond_add_add] using continuous_degStirlingPoly (r : ℝ) m j
    have ht := hc.tendsto 0
    rwa [degRStirlingSecond_zero_left] at ht

end RealLimits

/-- Non-vacuity witness on `ℚ`: exhibits nontrivial values separating degenerate and classical
Stirling numbers of the second kind (`degStirlingSecond (2 : ℚ) 3 2 = -3 ≠ 3`) and evaluating
`degRStirlingSecond (2 : ℚ) 2 4 3 = 3 ≠ 5`. -/
theorem exists_degStirlingSecond_witness :
    Nontrivial ℚ ∧
      degStirlingSecond (2 : ℚ) 3 2 = -3 ∧
      (Nat.stirlingSecond 3 2 : ℚ) = 3 ∧
      degStirlingSecond (2 : ℚ) 3 2 ≠ Nat.stirlingSecond 3 2 ∧
      degRStirlingSecond (2 : ℚ) 2 4 3 = 3 ∧
      (rStirlingSecond 2 4 3 : ℚ) = 5 ∧
      degRStirlingSecond (2 : ℚ) 2 4 3 ≠ rStirlingSecond 2 4 3 := by
  have hds : degStirlingSecond (2 : ℚ) 3 2 = -3 := by
    rw [degStirlingSecond_eq_inv_factorial_mul_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  have hcl : (Nat.stirlingSecond 3 2 : ℚ) = 3 := by
    norm_num [Nat.stirlingSecond]
  have hdr : degRStirlingSecond (2 : ℚ) 2 4 3 = 3 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, show (3 : ℕ) = 1 + 2 by rfl,
      degRStirlingSecond_eq_inv_factorial_mul_sum, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  have hcr : (rStirlingSecond 2 4 3 : ℚ) = 5 := by
    have h43 : rStirlingSecond 2 4 3 = 5 := by
      have h32 : rStirlingSecond 2 3 2 = 2 := by
        simpa using rStirlingSecond_add_succ_r 2 0
      have h33 : rStirlingSecond 2 3 3 = 1 := rStirlingSecond_self (by decide)
      have h43' := rStirlingSecond_add_succ_add_succ 2 1 0
      simpa [h32, h33] using h43'
    exact_mod_cast h43
  refine ⟨inferInstance, hds, hcl, ?_, hdr, hcr, ?_⟩ <;> linarith

end Papers.arxiv_2202_04819
