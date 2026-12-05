module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
K. Mahesh Krishna, "C*-algebraic Casas-Alvero Conjecture", arXiv:2206.09197 (2022-06-18),
https://arxiv.org/abs/2206.09197v2. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

/-!
# $C^*$-Algebraic Factorized Polynomials and Derivatives

This module provides the algebraic and analytic definitions underlying the $C^*$-algebraic
Casas–Alvero conjecture of K. Mahesh Krishna (`arXiv:2206.09197v2`,
`CASAS_ALVERO.tex`). It formalizes factorized polynomials
$P(z) = (z - a_1)\cdots(z - a_n)$, their formal derivatives
$P'(z) = \sum_{j=1}^n (z - a_1)\cdots \widehat{(z - a_j)} \cdots (z - a_n)$, and higher iterated
derivatives $P^{(k)}(z)$ in both non-unital and unital (possibly non-commutative) rings, along
with polynomial evaluation bridges in commutative rings, homomorphism naturality, unitization
compatibility, and Gelfand-duality separation lemmas for commutative $C^*$-algebras.

## Main declarations

* `Papers.arxiv_2206_09197.nonUnitalFactorProd`,
  `Papers.arxiv_2206_09197.nonUnitalFactorIterDeriv`,
  `Papers.arxiv_2206_09197.nonUnitalFactorDeriv`, `Papers.arxiv_2206_09197.nonUnitalPow`:
  factorized polynomial products, iterated formal derivatives, first derivatives, and
  positive-exponent powers in a possibly non-unital ring.
* `Papers.arxiv_2206_09197.factorProd`, `Papers.arxiv_2206_09197.factorIterDeriv`,
  `Papers.arxiv_2206_09197.factorDeriv`: unital factorized polynomial products, iterated formal
  derivatives, and first derivatives in a unital ring.
* `Papers.arxiv_2206_09197.factorProd_ofFn_eq_finset_prod`,
  `Papers.arxiv_2206_09197.factorProd_ofFn_eq_eval`,
  `Papers.arxiv_2206_09197.factorIterDeriv_ofFn_eq_eval`: identification of
  `Papers.arxiv_2206_09197.factorProd` and `Papers.arxiv_2206_09197.factorIterDeriv` on
  `List.ofFn a` with `Polynomial.eval` and `Polynomial.derivative^[k]` over commutative rings.
* `Papers.arxiv_2206_09197.nonUnitalFactorProd_eq_factorProd`,
  `Papers.arxiv_2206_09197.nonUnitalFactorIterDeriv_eq_factorIterDeriv`,
  `Papers.arxiv_2206_09197.nonUnitalPow_eq_pow`,
  `Papers.arxiv_2206_09197.map_nonUnitalFactorProd`,
  `Papers.arxiv_2206_09197.map_nonUnitalFactorIterDeriv`,
  `Papers.arxiv_2206_09197.map_factorProd`, `Papers.arxiv_2206_09197.map_factorIterDeriv`,
  `Papers.arxiv_2206_09197.inr_nonUnitalFactorIterDeriv`,
  `Papers.arxiv_2206_09197.inr_nonUnitalFactorIterDeriv_eq_factorIterDeriv`: bridges between
  non-unital and unital formulations, algebra homomorphisms, and minimal unitization.
* `Papers.arxiv_2206_09197.sq_eq_zero_iff_eq_zero_of_nonUnitalCommCStar`,
  `Papers.arxiv_2206_09197.pow_eq_zero_iff_eq_zero_of_commCStar`,
  `Papers.arxiv_2206_09197.nonUnitalPow_eq_zero_iff_eq_zero_of_nonUnitalCommCStar`,
  `Papers.arxiv_2206_09197.eq_zero_of_forall_nonUnitalAlgHom_eq_zero`,
  `Papers.arxiv_2206_09197.eq_zero_of_forall_characterSpace_eq_zero`,
  `Papers.arxiv_2206_09197.factorProd_eq_pow_iff_forall_eq`,
  `Papers.arxiv_2206_09197.nonUnitalFactorProd_eq_pow_iff_forall_eq`,
  `Papers.arxiv_2206_09197.factorProd_eq_pow_iff_poly_eq`: square-zero/nilpotent cancellation,
  Gelfand-transform character separation, and linear-power equivalences in commutative
  $C^*$-algebras.
* `Papers.arxiv_2206_09197.CStarCasasAlveroNonUnitalAt`,
  `Papers.arxiv_2206_09197.CStarCasasAlveroNonUnital`,
  `Papers.arxiv_2206_09197.CStarCasasAlveroUnitalAt`,
  `Papers.arxiv_2206_09197.CStarCasasAlveroUnital`: formalization of Conjecture 2.1
  (`\ref{CALGEBRAICCASASALVERO}`, `arXiv:2206.09197v2`) in possibly non-unital and unital
  commutative $C^*$-algebras.
* `Papers.arxiv_2206_09197.CStarSingleZeroCasasAlveroNonUnitalAt`,
  `Papers.arxiv_2206_09197.CStarSingleZeroCasasAlveroNonUnital`,
  `Papers.arxiv_2206_09197.CStarSingleZeroCasasAlveroUnitalAt`,
  `Papers.arxiv_2206_09197.CStarSingleZeroCasasAlveroUnital`: stronger single-common-zero
  formulation (`v1` wording).

## Source correspondence

* `CASAS_ALVERO.tex` (`arXiv:2206.09197v2`, Section 2,
  lines 103–123, and Abstract, line 88):
  * Definition of $P(z) = (z - a_1)\cdots(z - a_n)$ (lines 104, 111):
    `Papers.arxiv_2206_09197.nonUnitalFactorProd`, `Papers.arxiv_2206_09197.factorProd`.
  * Definition of $P'(z)$ and $P^{(k)}(z)$ (lines 105–108, 111):
    `Papers.arxiv_2206_09197.nonUnitalFactorDeriv`,
    `Papers.arxiv_2206_09197.nonUnitalFactorIterDeriv`,
    `Papers.arxiv_2206_09197.factorDeriv`, `Papers.arxiv_2206_09197.factorIterDeriv`.
  * Linear power $(z - c)^n$ (lines 88, 111): `Papers.arxiv_2206_09197.nonUnitalPow`,
    `Papers.arxiv_2206_09197.nonUnitalFactorProd_replicate`,
    `Papers.arxiv_2206_09197.factorProd_replicate`.
  * Conjecture `\ref{CALGEBRAICCASASALVERO}` (lines 88, 110–112):
    `Papers.arxiv_2206_09197.CStarCasasAlveroNonUnitalAt`,
    `Papers.arxiv_2206_09197.CStarCasasAlveroNonUnital`,
    `Papers.arxiv_2206_09197.CStarCasasAlveroUnitalAt`,
    `Papers.arxiv_2206_09197.CStarCasasAlveroUnital`.
  * Commutative $C^*$-algebra nilpotent and Gelfand separation tools (lines 120–122):
    `Papers.arxiv_2206_09197.sq_eq_zero_iff_eq_zero_of_nonUnitalCommCStar`,
    `Papers.arxiv_2206_09197.eq_zero_of_forall_nonUnitalAlgHom_eq_zero`,
    `Papers.arxiv_2206_09197.eq_zero_of_forall_characterSpace_eq_zero`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_09197

section NonUnital

variable {A : Type*} [NonUnitalRing A]

/-- The factorized polynomial product `(z - a₁) * ⋯ * (z - aₙ)` in a possibly non-unital,
non-commutative ring `A`, taking the value `0` on the empty list. -/
def nonUnitalFactorProd (a : List A) (z : A) : A :=
  match a with
  | [] => 0
  | x :: xs => xs.foldl (fun acc y ↦ acc * (z - y)) (z - x)

/-- Definitional unfolding of `nonUnitalFactorProd`. -/
theorem nonUnitalFactorProd_def (a : List A) (z : A) :
    nonUnitalFactorProd a z =
      match a with
      | [] => 0
      | x :: xs => xs.foldl (fun acc y ↦ acc * (z - y)) (z - x) := by
  unfold nonUnitalFactorProd
  rfl

private lemma foldl_mul_sub_assoc (xs : List A) (u v z : A) :
    xs.foldl (fun acc y ↦ acc * (z - y)) (u * v) =
      u * xs.foldl (fun acc y ↦ acc * (z - y)) v := by
  induction xs generalizing u v with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldl_cons, mul_assoc]
    exact ih u (v * (z - y))

@[simp, grind =]
theorem nonUnitalFactorProd_nil (z : A) : nonUnitalFactorProd ([] : List A) z = 0 := by
  unfold nonUnitalFactorProd
  rfl

@[simp, grind =]
theorem nonUnitalFactorProd_singleton (x z : A) : nonUnitalFactorProd [x] z = z - x := by
  unfold nonUnitalFactorProd
  rfl

@[simp, grind =]
theorem nonUnitalFactorProd_cons_cons (x y : A) (xs : List A) (z : A) :
    nonUnitalFactorProd (x :: y :: xs) z = (z - x) * nonUnitalFactorProd (y :: xs) z :=
  foldl_mul_sub_assoc xs (z - x) (z - y) z

/-- Evaluation of `nonUnitalFactorProd` on a two-element list `[x, y]`. -/
@[grind =]
theorem nonUnitalFactorProd_pair (x y z : A) :
    nonUnitalFactorProd [x, y] z = (z - x) * (z - y) := by
  unfold nonUnitalFactorProd
  rfl

@[simp]
theorem nonUnitalFactorProd_append {a b : List A} (ha : a ≠ []) (hb : b ≠ []) (z : A) :
    nonUnitalFactorProd (a ++ b) z = nonUnitalFactorProd a z * nonUnitalFactorProd b z := by
  rcases a with _ | ⟨x, xs⟩
  · exact absurd rfl ha
  · rcases b with _ | ⟨y, ys⟩
    · exact absurd rfl hb
    · simp only [nonUnitalFactorProd, List.cons_append, List.foldl_append, List.foldl_cons]
      exact foldl_mul_sub_assoc ys (xs.foldl (fun acc w ↦ acc * (z - w)) (z - x)) (z - y) z

/-- The `k`-th formal derivative of the factorized polynomial `a` evaluated at `z` in a possibly
non-unital ring `A`, defined recursively by summing over erased root indices. -/
def nonUnitalFactorIterDeriv : ℕ → List A → A → A
  | 0, a, z => nonUnitalFactorProd a z
  | k + 1, a, z => ∑ j : Fin a.length, nonUnitalFactorIterDeriv k (a.eraseIdx j) z

/-- Definitional unfolding of `nonUnitalFactorIterDeriv`. -/
theorem nonUnitalFactorIterDeriv_def (k : ℕ) (a : List A) (z : A) :
    nonUnitalFactorIterDeriv k a z =
      match k with
      | 0 => nonUnitalFactorProd a z
      | m + 1 => ∑ j : Fin a.length, nonUnitalFactorIterDeriv m (a.eraseIdx j) z := by
  cases k <;> conv_lhs => unfold nonUnitalFactorIterDeriv

@[simp, grind =]
theorem nonUnitalFactorIterDeriv_zero (a : List A) (z : A) :
    nonUnitalFactorIterDeriv 0 a z = nonUnitalFactorProd a z := by
  unfold nonUnitalFactorIterDeriv
  rfl

@[simp, grind =]
theorem nonUnitalFactorIterDeriv_succ (k : ℕ) (a : List A) (z : A) :
    nonUnitalFactorIterDeriv (k + 1) a z =
      ∑ j : Fin a.length, nonUnitalFactorIterDeriv k (a.eraseIdx j) z := by
  conv_lhs => unfold nonUnitalFactorIterDeriv

@[simp]
theorem nonUnitalFactorIterDeriv_nil (k : ℕ) (z : A) :
    nonUnitalFactorIterDeriv k ([] : List A) z = 0 := by
  cases k <;> simp

/-- The first formal derivative of the factorized polynomial `a` evaluated at `z` in a possibly
non-unital ring `A`, summing over products with the `j`-th factor omitted. -/
def nonUnitalFactorDeriv (a : List A) (z : A) : A :=
  nonUnitalFactorIterDeriv 1 a z

/-- Definitional unfolding of `nonUnitalFactorDeriv`. -/
theorem nonUnitalFactorDeriv_def (a : List A) (z : A) :
    nonUnitalFactorDeriv a z = nonUnitalFactorIterDeriv 1 a z := by
  unfold nonUnitalFactorDeriv
  rfl

@[simp, grind =]
theorem nonUnitalFactorDeriv_pair (x y z : A) :
    nonUnitalFactorDeriv [x, y] z = (z - y) + (z - x) := by
  simp [nonUnitalFactorDeriv, Fin.sum_univ_two]

/-- The `n`-fold product `x * ⋯ * x` in a possibly non-unital ring `A`, taking the value `0` at
`n = 0`. -/
def nonUnitalPow (x : A) : ℕ → A
  | 0 => 0
  | 1 => x
  | k + 1 => nonUnitalPow x k * x

/-- Definitional unfolding of `nonUnitalPow`. -/
theorem nonUnitalPow_def (x : A) (n : ℕ) :
    nonUnitalPow x n =
      match n with
      | 0 => 0
      | 1 => x
      | k + 1 => nonUnitalPow x k * x := by
  rcases n with _ | _ | k <;> (conv_lhs => unfold nonUnitalPow) <;> rfl

@[simp, grind =]
theorem nonUnitalPow_zero (x : A) : nonUnitalPow x 0 = 0 := by
  unfold nonUnitalPow
  rfl

@[simp, grind =]
theorem nonUnitalPow_one (x : A) : nonUnitalPow x 1 = x := by
  unfold nonUnitalPow
  rfl

@[simp, grind =]
theorem nonUnitalPow_two (x : A) : nonUnitalPow x 2 = x * x := by
  unfold nonUnitalPow
  rfl

/-- Successor recurrence for `nonUnitalPow` at exponents `1 ≤ n`. -/
theorem nonUnitalPow_succ_of_one_le (x : A) {n : ℕ} (hn : 1 ≤ n) :
    nonUnitalPow x (n + 1) = nonUnitalPow x n * x := by
  rcases n with _ | m
  · exact absurd hn (by omega)
  · conv_lhs => unfold nonUnitalPow
    rfl

/-- Evaluating the factorized product of `n` copies of `c` (`1 ≤ n`) at `z` equals
`nonUnitalPow (z - c) n`. -/
theorem nonUnitalFactorProd_replicate {n : ℕ} (hn : 1 ≤ n) (c z : A) :
    nonUnitalFactorProd (List.replicate n c) z = nonUnitalPow (z - c) n := by
  rcases n with _ | m
  · exact absurd hn (by omega)
  · induction m with
    | zero => simp
    | succ k ih =>
      have hne : List.replicate (k + 1) c ≠ [] := by simp
      rw [List.replicate_succ', nonUnitalFactorProd_append hne (List.cons_ne_nil c []) z,
        ih (Nat.succ_pos _), nonUnitalFactorProd_singleton,
        nonUnitalPow_succ_of_one_le _ (Nat.succ_pos _)]

end NonUnital

section Unital

variable {A : Type*} [Ring A]

/-- The unital factorized polynomial product `(z - a₁) * ⋯ * (z - aₙ)` in a ring `A`. -/
def factorProd (a : List A) (z : A) : A :=
  (a.map (fun r ↦ z - r)).prod

/-- Definitional unfolding of `factorProd`. -/
theorem factorProd_def (a : List A) (z : A) :
    factorProd a z = (a.map (fun r ↦ z - r)).prod := by
  unfold factorProd
  rfl

@[simp, grind =]
theorem factorProd_nil (z : A) : factorProd ([] : List A) z = 1 := by
  simp [factorProd]

@[simp, grind =]
theorem factorProd_cons (x : A) (xs : List A) (z : A) :
    factorProd (x :: xs) z = (z - x) * factorProd xs z := by
  simp [factorProd]

/-- Evaluation of `factorProd` on a two-element list `[x, y]`. -/
@[grind =]
theorem factorProd_pair (x y z : A) : factorProd [x, y] z = (z - x) * (z - y) := by
  simp [factorProd]

@[simp]
theorem factorProd_append (a b : List A) (z : A) :
    factorProd (a ++ b) z = factorProd a z * factorProd b z := by
  simp [factorProd]

@[simp, grind =]
theorem factorProd_replicate (n : ℕ) (c z : A) :
    factorProd (List.replicate n c) z = (z - c) ^ n := by
  simp [factorProd]

/-- The `k`-th formal derivative of the factorized polynomial `a` evaluated at `z` in a unital
ring `A`, defined recursively by summing over erased root indices. -/
def factorIterDeriv : ℕ → List A → A → A
  | 0, a, z => factorProd a z
  | k + 1, a, z => ∑ j : Fin a.length, factorIterDeriv k (a.eraseIdx j) z

/-- Definitional unfolding of `factorIterDeriv`. -/
theorem factorIterDeriv_def (k : ℕ) (a : List A) (z : A) :
    factorIterDeriv k a z =
      match k with
      | 0 => factorProd a z
      | m + 1 => ∑ j : Fin a.length, factorIterDeriv m (a.eraseIdx j) z := by
  cases k <;> conv_lhs => unfold factorIterDeriv

@[simp, grind =]
theorem factorIterDeriv_zero (a : List A) (z : A) :
    factorIterDeriv 0 a z = factorProd a z := by
  unfold factorIterDeriv
  rfl

@[simp, grind =]
theorem factorIterDeriv_succ (k : ℕ) (a : List A) (z : A) :
    factorIterDeriv (k + 1) a z =
      ∑ j : Fin a.length, factorIterDeriv k (a.eraseIdx j) z := by
  conv_lhs => unfold factorIterDeriv

/-- The first formal derivative of the factorized polynomial `a` evaluated at `z` in a unital
ring `A`. -/
def factorDeriv (a : List A) (z : A) : A :=
  factorIterDeriv 1 a z

/-- Definitional unfolding of `factorDeriv`. -/
theorem factorDeriv_def (a : List A) (z : A) : factorDeriv a z = factorIterDeriv 1 a z := by
  unfold factorDeriv
  rfl

@[simp, grind =]
theorem factorDeriv_pair (x y z : A) : factorDeriv [x, y] z = (z - y) + (z - x) := by
  simp [factorDeriv, Fin.sum_univ_two]

end Unital

section CommRing

variable {A : Type*} [CommRing A]

private lemma list_prod_ofFn {n : ℕ} (f : Fin n → A) :
    (List.ofFn f).prod = ∏ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih]

/-- Over a commutative ring, `factorProd (List.ofFn a) z` equals the `Finset` product
`∏ j : Fin n, (z - a j)`. -/
theorem factorProd_ofFn_eq_finset_prod {n : ℕ} (a : Fin n → A) (z : A) :
    factorProd (List.ofFn a) z = ∏ j : Fin n, (z - a j) := by
  rw [factorProd_def, List.map_ofFn]
  exact list_prod_ofFn (fun j ↦ z - a j)

/-- Over a commutative ring, `factorProd (List.ofFn a) z` equals the polynomial evaluation of
`∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))` at `z`. -/
theorem factorProd_ofFn_eq_eval {n : ℕ} (a : Fin n → A) (z : A) :
    factorProd (List.ofFn a) z =
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))).eval z := by
  rw [factorProd_ofFn_eq_finset_prod, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp

private lemma list_prod_X_sub_C_ofFn {n : ℕ} (a : Fin n → A) :
    ((List.ofFn a).map (fun r ↦ Polynomial.X - Polynomial.C r)).prod =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)) := by
  rw [List.map_ofFn]
  simpa [Function.comp_def] using Fin.prod_ofFn (fun j ↦ Polynomial.X - Polynomial.C (a j))

private lemma derivative_list_prod_X_sub_C (l : List A) :
    Polynomial.derivative (l.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod =
      ∑ j : Fin l.length,
        ((l.eraseIdx j).map (fun r ↦ Polynomial.X - Polynomial.C r)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C,
      one_mul, ih, Finset.mul_sum]
    simp [Fin.sum_univ_succ]

private lemma eval_list_prod_X_sub_C (l : List A) (z : A) :
    ((l.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod).eval z = factorProd l z := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [Polynomial.eval_mul, Polynomial.eval_sub, ih]

private lemma factorIterDeriv_eq_eval_list (k : ℕ) (l : List A) (z : A) :
    factorIterDeriv k l z =
      (Polynomial.derivative^[k] (l.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod).eval z := by
  induction k generalizing l with
  | zero => simp [eval_list_prod_X_sub_C]
  | succ k ih =>
    rw [Function.iterate_succ_apply, derivative_list_prod_X_sub_C,
      Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
    simp only [factorIterDeriv_succ]
    refine Finset.sum_congr rfl fun j _ ↦ ih (l.eraseIdx j)

/-- Over a commutative ring, `factorIterDeriv k (List.ofFn a) z` equals the evaluation at `z` of
the `k`-th formal polynomial derivative `Polynomial.derivative^[k]` of
`∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))`. -/
theorem factorIterDeriv_ofFn_eq_eval (k : ℕ) {n : ℕ} (a : Fin n → A) (z : A) :
    factorIterDeriv k (List.ofFn a) z =
      (Polynomial.derivative^[k] (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j)))).eval z := by
  rw [← list_prod_X_sub_C_ofFn]
  exact factorIterDeriv_eq_eval_list k (List.ofFn a) z

end CommRing

section Bridges

/-- On a nonempty list in a unital ring, `nonUnitalFactorProd` agrees with `factorProd`. -/
theorem nonUnitalFactorProd_eq_factorProd {A : Type*} [Ring A]
    {a : List A} (ha : a ≠ []) (z : A) :
    nonUnitalFactorProd a z = factorProd a z := by
  rcases a with _ | ⟨x, xs⟩
  · exact absurd rfl ha
  · suffices ∀ (ys : List A) (u : A),
        ys.foldl (fun acc y ↦ acc * (z - y)) u = u * factorProd ys z by
      simpa [nonUnitalFactorProd, factorProd_cons] using this xs (z - x)
    intro ys u
    induction ys generalizing u with
    | nil => simp
    | cons y ys ih =>
      rw [List.foldl_cons, ih (u * (z - y)), factorProd_cons, mul_assoc]

/-- For `k < a.length` in a unital ring, `nonUnitalFactorIterDeriv` agrees with
`factorIterDeriv`. -/
theorem nonUnitalFactorIterDeriv_eq_factorIterDeriv {A : Type*} [Ring A]
    {k : ℕ} {a : List A} (hk : k < a.length) (z : A) :
    nonUnitalFactorIterDeriv k a z = factorIterDeriv k a z := by
  induction k generalizing a with
  | zero => exact nonUnitalFactorProd_eq_factorProd (List.ne_nil_of_length_pos hk) z
  | succ k ih =>
    simp only [nonUnitalFactorIterDeriv_succ, factorIterDeriv_succ]
    refine Finset.sum_congr rfl fun j _ ↦ ih ?_
    rw [List.length_eraseIdx_of_lt j.isLt]
    omega

/-- For `1 ≤ n` in a unital ring, `nonUnitalPow x n` agrees with `x ^ n`. -/
theorem nonUnitalPow_eq_pow {A : Type*} [Ring A] (x : A) {n : ℕ} (hn : 1 ≤ n) :
    nonUnitalPow x n = x ^ n := by
  rcases n with _ | m
  · exact absurd hn (by omega)
  · induction m with
    | zero => simp
    | succ k ih =>
      rw [nonUnitalPow_succ_of_one_le _ (Nat.succ_pos _), ih (Nat.succ_pos _), ← pow_succ]

/-- A non-unital algebra homomorphism preserves `nonUnitalFactorProd`. -/
theorem map_nonUnitalFactorProd {R A B : Type*} [Monoid R] [NonUnitalRing A]
    [DistribMulAction R A] [NonUnitalRing B] [DistribMulAction R B]
    (φ : A →ₙₐ[R] B) (a : List A) (z : A) :
    φ (nonUnitalFactorProd a z) = nonUnitalFactorProd (a.map φ) (φ z) := by
  rcases a with _ | ⟨x, xs⟩
  · simp
  · suffices ∀ (ys : List A) (u : A),
        φ (ys.foldl (fun acc y ↦ acc * (z - y)) u) =
          (ys.map φ).foldl (fun acc y ↦ acc * (φ z - y)) (φ u) by
      simpa [nonUnitalFactorProd, map_sub] using this xs (z - x)
    intro ys u
    induction ys generalizing u with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.foldl_cons, List.map_cons]
      rw [ih (u * (z - y)), map_mul, map_sub]

/-- A non-unital algebra homomorphism preserves `nonUnitalFactorIterDeriv`. -/
theorem map_nonUnitalFactorIterDeriv {R A B : Type*} [Monoid R] [NonUnitalRing A]
    [DistribMulAction R A] [NonUnitalRing B] [DistribMulAction R B]
    (φ : A →ₙₐ[R] B) (k : ℕ) (a : List A) (z : A) :
    φ (nonUnitalFactorIterDeriv k a z) = nonUnitalFactorIterDeriv k (a.map φ) (φ z) := by
  induction k generalizing a with
  | zero => exact map_nonUnitalFactorProd φ a z
  | succ k ih =>
    simp only [nonUnitalFactorIterDeriv_succ, map_sum]
    rw [← Fin.sum_congr' (fun j ↦ nonUnitalFactorIterDeriv k ((a.map φ).eraseIdx j) (φ z))
      (List.length_map φ).symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih (a.eraseIdx j), List.eraseIdx_map, Fin.val_cast]

/-- A unital algebra homomorphism preserves `factorProd`. -/
theorem map_factorProd {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (φ : A →ₐ[R] B) (a : List A) (z : A) :
    φ (factorProd a z) = factorProd (a.map φ) (φ z) := by
  simp only [factorProd_def, map_list_prod, List.map_map]
  congr 1
  ext r
  simp [map_sub]

/-- A unital algebra homomorphism preserves `factorIterDeriv`. -/
theorem map_factorIterDeriv {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Ring B] [Algebra R B] (φ : A →ₐ[R] B) (k : ℕ) (a : List A) (z : A) :
    φ (factorIterDeriv k a z) = factorIterDeriv k (a.map φ) (φ z) := by
  induction k generalizing a with
  | zero => exact map_factorProd φ a z
  | succ k ih =>
    simp only [factorIterDeriv_succ, map_sum]
    rw [← Fin.sum_congr' (fun j ↦ factorIterDeriv k ((a.map φ).eraseIdx j) (φ z))
      (List.length_map φ).symm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih (a.eraseIdx j), List.eraseIdx_map, Fin.val_cast]

/-- Embedding a non-unital complex algebra into its minimal unitization preserves
`nonUnitalFactorIterDeriv`. -/
theorem inr_nonUnitalFactorIterDeriv {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (k : ℕ) (a : List A) (z : A) :
    ((nonUnitalFactorIterDeriv k a z : A) : Unitization ℂ A) =
      nonUnitalFactorIterDeriv k (a.map ((↑) : A → Unitization ℂ A)) (z : Unitization ℂ A) :=
  map_nonUnitalFactorIterDeriv (Unitization.inrNonUnitalAlgHom ℂ A) k a z

/-- For `k < a.length`, embedding a non-unital complex algebra into its minimal unitization sends
`nonUnitalFactorIterDeriv` to `factorIterDeriv`. -/
theorem inr_nonUnitalFactorIterDeriv_eq_factorIterDeriv {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] {k : ℕ} {a : List A} (hk : k < a.length)
    (z : A) :
    ((nonUnitalFactorIterDeriv k a z : A) : Unitization ℂ A) =
      factorIterDeriv k (a.map ((↑) : A → Unitization ℂ A)) (z : Unitization ℂ A) := by
  rw [inr_nonUnitalFactorIterDeriv, nonUnitalFactorIterDeriv_eq_factorIterDeriv]
  simpa using hk

end Bridges

section CStarSeparation

/-- In a (possibly non-unital) commutative $C^*$-algebra, `x * x = 0` if and only if `x = 0`. -/
theorem sq_eq_zero_iff_eq_zero_of_nonUnitalCommCStar {A : Type*} [NonUnitalCommCStarAlgebra A]
    (x : A) : x * x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hmul : star (star x * x) * (star x * x) = 0 := by
      rw [star_mul, star_star]
      calc
        (star x * x) * (star x * x) = (star x * star x) * (x * x) := mul_mul_mul_comm ..
        _ = 0 := by rw [hx, mul_zero]
    have h2 : ‖star x * x‖ * ‖star x * x‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, hmul, norm_zero]
    have h1 : ‖star x * x‖ = 0 := mul_self_eq_zero.mp h2
    have h0 : ‖x‖ * ‖x‖ = 0 := by rwa [← CStarRing.norm_star_mul_self]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp h0)
  · rintro rfl
    exact mul_zero 0

/-- An element of a unital commutative $C^*$-algebra annihilated by every character in
`WeakDual.characterSpace ℂ A` is zero. -/
theorem eq_zero_of_forall_characterSpace_eq_zero {A : Type*} [CommCStarAlgebra A] (x : A)
    (hx : ∀ χ : WeakDual.characterSpace ℂ A, χ x = 0) : x = 0 := by
  have hg : WeakDual.gelfandTransform ℂ A x = WeakDual.gelfandTransform ℂ A 0 := by
    rw [map_zero]
    ext χ
    exact hx χ
  exact (gelfandTransform_isometry A).injective hg

/-- An element of a (possibly non-unital) commutative $C^*$-algebra annihilated by every
non-unital algebra homomorphism into `ℂ` is zero. -/
theorem eq_zero_of_forall_nonUnitalAlgHom_eq_zero {A : Type*} [NonUnitalCommCStarAlgebra A]
    (x : A) (hx : ∀ χ : A →ₙₐ[ℂ] ℂ, χ x = 0) : x = 0 := by
  have h_inr : (x : Unitization ℂ A) = 0 := by
    refine eq_zero_of_forall_characterSpace_eq_zero (x : Unitization ℂ A) fun ψ ↦ ?_
    exact hx (Unitization.lift.symm (WeakDual.CharacterSpace.toAlgHom ψ))
  exact Unitization.inr_injective h_inr

/-- In a unital commutative $C^*$-algebra, `x ^ n = 0` (`1 ≤ n`) if and only if `x = 0`. -/
theorem pow_eq_zero_iff_eq_zero_of_commCStar {A : Type*} [CommCStarAlgebra A]
    {n : ℕ} (hn : 1 ≤ n) (x : A) : x ^ n = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ eq_zero_of_forall_characterSpace_eq_zero x fun χ ↦ ?_, ?_⟩
  · have hpow : (χ x) ^ n = 0 := by
      rw [← map_pow, hx, map_zero]
    exact eq_zero_of_pow_eq_zero hpow
  · rintro rfl
    exact zero_pow (by omega)

private lemma inr_nonUnitalPow {A : Type*} [NonUnitalRing A] [Module ℂ A]
    [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] (x : A) {n : ℕ} (hn : 1 ≤ n) :
    (Unitization.inrNonUnitalAlgHom ℂ A) (nonUnitalPow x n) =
      ((Unitization.inrNonUnitalAlgHom ℂ A) x) ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [nonUnitalPow_succ_of_one_le _ hk, map_mul, ih, pow_succ]

private lemma nonUnitalPow_zero_self {A : Type*} [NonUnitalRing A] {n : ℕ} (hn : 1 ≤ n) :
    nonUnitalPow (0 : A) n = 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [nonUnitalPow_succ_of_one_le _ hk, ih, mul_zero]

/-- In a possibly non-unital commutative $C^*$-algebra, `nonUnitalPow x n = 0` (`1 ≤ n`) if and
only if `x = 0`. -/
theorem nonUnitalPow_eq_zero_iff_eq_zero_of_nonUnitalCommCStar {A : Type*}
    [NonUnitalCommCStarAlgebra A] {n : ℕ} (hn : 1 ≤ n) (x : A) :
    nonUnitalPow x n = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · let inr : A →ₙₐ[ℂ] Unitization ℂ A := Unitization.inrNonUnitalAlgHom ℂ A
    have h_inr : inr x = 0 := by
      refine (pow_eq_zero_iff_eq_zero_of_commCStar hn (inr x)).mp ?_
      rw [← inr_nonUnitalPow x hn, hx, map_zero]
    exact Unitization.inr_injective h_inr
  · rintro rfl
    exact nonUnitalPow_zero_self hn

/-- Over a unital commutative $C^*$-algebra, `factorProd (List.ofFn a) z = (z - c) ^ n` for all
`z` if and only if every root factor `a j` equals `c`. -/
theorem factorProd_eq_pow_iff_forall_eq {A : Type*} [CommCStarAlgebra A]
    {n : ℕ} (a : Fin n → A) (c : A) :
    (∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n) ↔ ∀ j : Fin n, a j = c := by
  refine ⟨fun h j ↦ ?_, fun h z ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Fin.elim0 j
    · have h0 := h (a j)
      rw [factorProd_ofFn_eq_finset_prod,
        Finset.prod_eq_zero (Finset.mem_univ j) (sub_self (a j))] at h0
      exact sub_eq_zero.mp ((pow_eq_zero_iff_eq_zero_of_commCStar hn (a j - c)).mp h0.symm)
  · have hlist : List.ofFn a = List.replicate n c := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp [h ⟨i, by simpa using hi⟩]
    rw [hlist, factorProd_replicate]

/-- Over a possibly non-unital commutative $C^*$-algebra at degree `1 ≤ n`,
`nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) n` for all `z` if and only if every
root factor `a j` equals `c`. -/
theorem nonUnitalFactorProd_eq_pow_iff_forall_eq {A : Type*} [NonUnitalCommCStarAlgebra A]
    {n : ℕ} (hn : 1 ≤ n) (a : Fin n → A) (c : A) :
    (∀ z : A, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) n) ↔
      ∀ j : Fin n, a j = c := by
  refine ⟨fun h j ↦ ?_, fun h z ↦ ?_⟩
  · let inr : A →ₙₐ[ℂ] Unitization ℂ A := Unitization.inrNonUnitalAlgHom ℂ A
    have h0 := congrArg inr (h (a j))
    have hlist : (List.ofFn a).map inr = List.ofFn (fun i ↦ inr (a i)) := by
      rw [List.map_ofFn]
      rfl
    have hprod0 : inr (nonUnitalFactorProd (List.ofFn a) (a j)) = 0 := by
      rw [map_nonUnitalFactorProd, hlist,
        nonUnitalFactorProd_eq_factorProd (by simp [Nat.ne_of_gt hn]),
        factorProd_ofFn_eq_finset_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
    have hpow0 : inr (nonUnitalPow (a j - c) n) = (inr (a j) - inr c) ^ n := by
      rw [inr_nonUnitalPow _ hn, map_sub]
    rw [hprod0, hpow0] at h0
    have hdiff : inr (a j) - inr c = 0 :=
      (pow_eq_zero_iff_eq_zero_of_commCStar hn _).mp h0.symm
    exact Unitization.inr_injective (sub_eq_zero.mp hdiff)
  · have hlist : List.ofFn a = List.replicate n c := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      simp [h ⟨i, by simpa using hi⟩]
    rw [hlist, nonUnitalFactorProd_replicate hn c z]

/-- Over a unital commutative $C^*$-algebra, pointwise equality
`∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n` is equivalent to polynomial equality in
`A[X]`. -/
theorem factorProd_eq_pow_iff_poly_eq {A : Type*} [CommCStarAlgebra A]
    {n : ℕ} (a : Fin n → A) (c : A) :
    (∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n) ↔
      (∏ j : Fin n, (Polynomial.X - Polynomial.C (a j))) =
        (Polynomial.X - Polynomial.C c) ^ n := by
  refine ⟨fun h ↦ ?_, fun h z ↦ ?_⟩
  · have ha := (factorProd_eq_pow_iff_forall_eq a c).mp h
    simp [ha]
  · rw [factorProd_ofFn_eq_eval, h, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]

end CStarSeparation

section ConjectureStatements

universe u

/-- The $C^*$-algebraic Casas–Alvero conjecture at degree `n` for possibly non-unital commutative
$C^*$-algebras: if $P(z) = \prod_{j=1}^n (z - a_j)$ over $A$ shares a common zero $b_k \in A$ with
each iterated derivative $P^{(k)}$ for $1 \le k \le n - 1$, then $P(z) = (z - c)^n$ on $A$ for
some $c \in A$. -/
def CStarCasasAlveroNonUnitalAt (n : ℕ) : Prop :=
  ∀ (A : Type u) [NonUnitalCommCStarAlgebra A] (a : Fin n → A),
    (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      ∃ b : A, nonUnitalFactorProd (List.ofFn a) b = 0 ∧
        nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) →
    ∃ c : A, ∀ z : A, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) n

/-- Definitional unfolding of `CStarCasasAlveroNonUnitalAt`. -/
theorem cstarCasasAlveroNonUnitalAt_def (n : ℕ) :
    CStarCasasAlveroNonUnitalAt.{u} n =
      (∀ (A : Type u) [NonUnitalCommCStarAlgebra A] (a : Fin n → A),
        (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
          ∃ b : A, nonUnitalFactorProd (List.ofFn a) b = 0 ∧
            nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A, ∀ z : A, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) n) := by
  unfold CStarCasasAlveroNonUnitalAt
  rfl

/-- Logical equivalence unfolding `CStarCasasAlveroNonUnitalAt`. -/
@[simp, grind =]
theorem cstarCasasAlveroNonUnitalAt_iff (n : ℕ) :
    CStarCasasAlveroNonUnitalAt.{u} n ↔
      ∀ (A : Type u) [NonUnitalCommCStarAlgebra A] (a : Fin n → A),
        (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
          ∃ b : A, nonUnitalFactorProd (List.ofFn a) b = 0 ∧
            nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A, ∀ z : A, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) n := by
  unfold CStarCasasAlveroNonUnitalAt
  exact Iff.rfl

/-- The $C^*$-algebraic Casas–Alvero conjecture for possibly non-unital commutative $C^*$-algebras
across all positive degrees `1 ≤ n`. -/
def CStarCasasAlveroNonUnital : Prop :=
  ∀ n : ℕ, 1 ≤ n → CStarCasasAlveroNonUnitalAt.{u} n

/-- Definitional unfolding of `CStarCasasAlveroNonUnital`. -/
theorem cstarCasasAlveroNonUnital_def :
    CStarCasasAlveroNonUnital.{u} = ∀ n : ℕ, 1 ≤ n → CStarCasasAlveroNonUnitalAt.{u} n := by
  unfold CStarCasasAlveroNonUnital
  rfl

/-- Logical equivalence unfolding `CStarCasasAlveroNonUnital`. -/
@[simp, grind =]
theorem cstarCasasAlveroNonUnital_iff :
    CStarCasasAlveroNonUnital.{u} ↔ ∀ n : ℕ, 1 ≤ n → CStarCasasAlveroNonUnitalAt.{u} n := by
  unfold CStarCasasAlveroNonUnital
  exact Iff.rfl

/-- The $C^*$-algebraic Casas–Alvero conjecture at degree `n` for unital commutative
$C^*$-algebras: if $P(z) = \prod_{j=1}^n (z - a_j)$ over $A$ shares a common zero $b_k \in A$ with
each iterated derivative $P^{(k)}$ for $1 \le k \le n - 1$, then $P(z) = (z - c)^n$ on $A$ for
some $c \in A$. -/
def CStarCasasAlveroUnitalAt (n : ℕ) : Prop :=
  ∀ (A : Type u) [CommCStarAlgebra A] (a : Fin n → A),
    (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      ∃ b : A, factorProd (List.ofFn a) b = 0 ∧ factorIterDeriv k (List.ofFn a) b = 0) →
    ∃ c : A, ∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n

/-- Definitional unfolding of `CStarCasasAlveroUnitalAt`. -/
theorem cstarCasasAlveroUnitalAt_def (n : ℕ) :
    CStarCasasAlveroUnitalAt.{u} n =
      (∀ (A : Type u) [CommCStarAlgebra A] (a : Fin n → A),
        (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
          ∃ b : A, factorProd (List.ofFn a) b = 0 ∧ factorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A, ∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n) := by
  unfold CStarCasasAlveroUnitalAt
  rfl

/-- Logical equivalence unfolding `CStarCasasAlveroUnitalAt`. -/
@[simp, grind =]
theorem cstarCasasAlveroUnitalAt_iff (n : ℕ) :
    CStarCasasAlveroUnitalAt.{u} n ↔
      ∀ (A : Type u) [CommCStarAlgebra A] (a : Fin n → A),
        (∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
          ∃ b : A, factorProd (List.ofFn a) b = 0 ∧ factorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A, ∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n := by
  unfold CStarCasasAlveroUnitalAt
  exact Iff.rfl

/-- The $C^*$-algebraic Casas–Alvero conjecture for unital commutative $C^*$-algebras across all
degrees `n : ℕ`. -/
def CStarCasasAlveroUnital : Prop :=
  ∀ n : ℕ, CStarCasasAlveroUnitalAt.{u} n

/-- Definitional unfolding of `CStarCasasAlveroUnital`. -/
theorem cstarCasasAlveroUnital_def :
    CStarCasasAlveroUnital.{u} = ∀ n : ℕ, CStarCasasAlveroUnitalAt.{u} n := by
  unfold CStarCasasAlveroUnital
  rfl

/-- Logical equivalence unfolding `CStarCasasAlveroUnital`. -/
@[simp, grind =]
theorem cstarCasasAlveroUnital_iff :
    CStarCasasAlveroUnital.{u} ↔ ∀ n : ℕ, CStarCasasAlveroUnitalAt.{u} n := by
  unfold CStarCasasAlveroUnital
  exact Iff.rfl

/-- Stronger single-common-zero $C^*$-algebraic Casas–Alvero condition at degree `n` for possibly
non-unital commutative $C^*$-algebras: a single element `b : A` annihilates
`nonUnitalFactorIterDeriv k (List.ofFn a) b` for all `k < n`. -/
def CStarSingleZeroCasasAlveroNonUnitalAt (n : ℕ) : Prop :=
  ∀ (A : Type u) [NonUnitalCommCStarAlgebra A] (a : Fin n → A) (b : A),
    (∀ k : ℕ, k < n → nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) →
    ∃ c : A, ∀ z : A, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) n

/-- Definitional unfolding of `CStarSingleZeroCasasAlveroNonUnitalAt`. -/
theorem cstarSingleZeroCasasAlveroNonUnitalAt_def (n : ℕ) :
    CStarSingleZeroCasasAlveroNonUnitalAt.{u} n =
      (∀ (A : Type u) [NonUnitalCommCStarAlgebra A] (a : Fin n → A) (b : A),
        (∀ k : ℕ, k < n → nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A, ∀ z : A, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) n) := by
  unfold CStarSingleZeroCasasAlveroNonUnitalAt
  rfl

/-- Logical equivalence unfolding `CStarSingleZeroCasasAlveroNonUnitalAt`. -/
@[simp, grind =]
theorem cstarSingleZeroCasasAlveroNonUnitalAt_iff (n : ℕ) :
    CStarSingleZeroCasasAlveroNonUnitalAt.{u} n ↔
      ∀ (A : Type u) [NonUnitalCommCStarAlgebra A] (a : Fin n → A) (b : A),
        (∀ k : ℕ, k < n → nonUnitalFactorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A, ∀ z : A, nonUnitalFactorProd (List.ofFn a) z = nonUnitalPow (z - c) n := by
  unfold CStarSingleZeroCasasAlveroNonUnitalAt
  exact Iff.rfl

/-- Stronger single-common-zero $C^*$-algebraic Casas–Alvero condition for possibly non-unital
commutative $C^*$-algebras across all positive degrees `1 ≤ n`. -/
def CStarSingleZeroCasasAlveroNonUnital : Prop :=
  ∀ n : ℕ, 1 ≤ n → CStarSingleZeroCasasAlveroNonUnitalAt.{u} n

/-- Definitional unfolding of `CStarSingleZeroCasasAlveroNonUnital`. -/
theorem cstarSingleZeroCasasAlveroNonUnital_def :
    CStarSingleZeroCasasAlveroNonUnital.{u} =
      ∀ n : ℕ, 1 ≤ n → CStarSingleZeroCasasAlveroNonUnitalAt.{u} n := by
  unfold CStarSingleZeroCasasAlveroNonUnital
  rfl

/-- Logical equivalence unfolding `CStarSingleZeroCasasAlveroNonUnital`. -/
@[simp, grind =]
theorem cstarSingleZeroCasasAlveroNonUnital_iff :
    CStarSingleZeroCasasAlveroNonUnital.{u} ↔
      ∀ n : ℕ, 1 ≤ n → CStarSingleZeroCasasAlveroNonUnitalAt.{u} n := by
  unfold CStarSingleZeroCasasAlveroNonUnital
  exact Iff.rfl

/-- Stronger single-common-zero $C^*$-algebraic Casas–Alvero condition at degree `n` for unital
commutative $C^*$-algebras: a single element `b : A` annihilates
`factorIterDeriv k (List.ofFn a) b` for all `k < n`. -/
def CStarSingleZeroCasasAlveroUnitalAt (n : ℕ) : Prop :=
  ∀ (A : Type u) [CommCStarAlgebra A] (a : Fin n → A) (b : A),
    (∀ k : ℕ, k < n → factorIterDeriv k (List.ofFn a) b = 0) →
    ∃ c : A, ∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n

/-- Definitional unfolding of `CStarSingleZeroCasasAlveroUnitalAt`. -/
theorem cstarSingleZeroCasasAlveroUnitalAt_def (n : ℕ) :
    CStarSingleZeroCasasAlveroUnitalAt.{u} n =
      (∀ (A : Type u) [CommCStarAlgebra A] (a : Fin n → A) (b : A),
        (∀ k : ℕ, k < n → factorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A, ∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n) := by
  unfold CStarSingleZeroCasasAlveroUnitalAt
  rfl

/-- Logical equivalence unfolding `CStarSingleZeroCasasAlveroUnitalAt`. -/
@[simp, grind =]
theorem cstarSingleZeroCasasAlveroUnitalAt_iff (n : ℕ) :
    CStarSingleZeroCasasAlveroUnitalAt.{u} n ↔
      ∀ (A : Type u) [CommCStarAlgebra A] (a : Fin n → A) (b : A),
        (∀ k : ℕ, k < n → factorIterDeriv k (List.ofFn a) b = 0) →
        ∃ c : A, ∀ z : A, factorProd (List.ofFn a) z = (z - c) ^ n := by
  unfold CStarSingleZeroCasasAlveroUnitalAt
  exact Iff.rfl

/-- Stronger single-common-zero $C^*$-algebraic Casas–Alvero condition for unital commutative
$C^*$-algebras across all degrees `n : ℕ`. -/
def CStarSingleZeroCasasAlveroUnital : Prop :=
  ∀ n : ℕ, CStarSingleZeroCasasAlveroUnitalAt.{u} n

/-- Definitional unfolding of `CStarSingleZeroCasasAlveroUnital`. -/
theorem cstarSingleZeroCasasAlveroUnital_def :
    CStarSingleZeroCasasAlveroUnital.{u} = ∀ n : ℕ, CStarSingleZeroCasasAlveroUnitalAt.{u} n := by
  unfold CStarSingleZeroCasasAlveroUnital
  rfl

/-- Logical equivalence unfolding `CStarSingleZeroCasasAlveroUnital`. -/
@[simp, grind =]
theorem cstarSingleZeroCasasAlveroUnital_iff :
    CStarSingleZeroCasasAlveroUnital.{u} ↔ ∀ n : ℕ, CStarSingleZeroCasasAlveroUnitalAt.{u} n := by
  unfold CStarSingleZeroCasasAlveroUnital
  exact Iff.rfl

end ConjectureStatements

end Papers.arxiv_2206_09197
