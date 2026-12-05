module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "C*-algebraic Schoenberg
   Conjecture", arXiv:2206.06653, https://arxiv.org/abs/2206.06653. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# C*-Algebraic Schoenberg, de Bruin–Sharma, and Kushel–Tyaglov Conjectures

This module formalizes Section 2 of K. Mahesh Krishna, *"C\*-algebraic Schoenberg Conjecture"*
(`arXiv:2206.06653v1`), under standard Lean axioms, covering both unital C\*-algebras
(`[CStarAlgebra A]`) and general (possibly non-unital) C\*-algebras (`[NonUnitalCStarAlgebra A]`).

Given a ring `A` and elements `a₀, …, a_{d-1} ∈ A`, we define the ordered linear-factor polynomial
`cstarPoly a z = (z - a₀) ⋯ (z - a_{d-1})` and its formal hat-omission derivative
`cstarPolyDeriv a z = ∑ j, (z - a₀) ⋯ \widehat{(z - a_j)} ⋯ (z - a_{d-1})`, together with their
non-unital counterparts `nonUnitalPoly` and `nonUnitalPolyDeriv` over `[NonUnitalRing A]`. Over
commutative rings these agree with ordinary polynomial evaluation and differentiation, and on normed
`ℝ`-algebras `cstarPolyDeriv a z` coincides with the directional derivative along `1 : A`.

We formalize all three C\*-algebraic conjectures proposed in Section 2 in both unital and
non-unital generality, prove the positive degree-2 identities and inequalities, and construct
explicit counterexamples in the `2 × 2` matrix C\*-algebra `CStarMatrix (Fin 2) (Fin 2) ℂ`
disproving all three conjectures for noncommutative C\*-algebras.

## Main declarations

* `Papers.arxiv_2206_06653.cstarPoly`, `Papers.arxiv_2206_06653.nonUnitalPoly`: ordered
  linear-factor products over unital and non-unital rings.
* `Papers.arxiv_2206_06653.cstarPolyDeriv`, `Papers.arxiv_2206_06653.nonUnitalPolyDeriv`:
  hat-omission formal derivatives over unital and non-unital rings.
* `Papers.arxiv_2206_06653.IsCStarDerivFactorization`,
  `Papers.arxiv_2206_06653.IsNonUnitalDerivFactorization`: derivative factorizations
  `∀ z, cstarPolyDeriv a z = (d : A) * cstarPoly b z` and
  `∀ z, nonUnitalPolyDeriv a z = d • nonUnitalPoly b z`.
* `Papers.arxiv_2206_06653.cstarPoly_eq_eval`,
  `Papers.arxiv_2206_06653.cstarPolyDeriv_eq_eval_derivative`: commutative-ring polynomial
  bridges.
* `Papers.arxiv_2206_06653.hasDerivAt_cstarPoly`: directional derivative bridge along `1 : A`.
* `Papers.arxiv_2206_06653.CStarSchoenbergConjectureAt`,
  `Papers.arxiv_2206_06653.NonUnitalCStarSchoenbergConjectureAt`,
  `Papers.arxiv_2206_06653.CStarSchoenbergConjecture`,
  `Papers.arxiv_2206_06653.NonUnitalCStarSchoenbergConjecture`: C\*-algebraic Schoenberg
  conjecture for unital and general C\*-algebras.
* `Papers.arxiv_2206_06653.CStarDeBruinSharmaConjectureAt`,
  `Papers.arxiv_2206_06653.NonUnitalCStarDeBruinSharmaConjectureAt`,
  `Papers.arxiv_2206_06653.CStarDeBruinSharmaConjecture`,
  `Papers.arxiv_2206_06653.NonUnitalCStarDeBruinSharmaConjecture`: C\*-algebraic de Bruin–Sharma
  conjecture for unital and general C\*-algebras.
* `Papers.arxiv_2206_06653.CStarKushelTyaglovConjectureAt`,
  `Papers.arxiv_2206_06653.NonUnitalCStarKushelTyaglovConjectureAt`,
  `Papers.arxiv_2206_06653.CStarKushelTyaglovConjecture`,
  `Papers.arxiv_2206_06653.NonUnitalCStarKushelTyaglovConjecture`,
  `Papers.arxiv_2206_06653.CStarKushelTyaglovConjecturePrintedAt`: C\*-algebraic Kushel–Tyaglov
  conjecture (repaired `1 / d` inner coefficient and printed `1 / d ^ 2` variant).
* `Papers.arxiv_2206_06653.cstarSchoenberg_degree_two_eq`,
  `Papers.arxiv_2206_06653.cstarSchoenbergConjectureAt_two`,
  `Papers.arxiv_2206_06653.cstarSchoenberg_nonUnital_degree_two_eq`,
  `Papers.arxiv_2206_06653.cstarSchoenberg_nonUnital_degree_two`,
  `Papers.arxiv_2206_06653.nonUnitalCStarSchoenbergConjectureAt_two`: positive degree-2
  Schoenberg results for unital and non-unital C\*-algebras.
* `Papers.arxiv_2206_06653.cstarDeBruinSharma_degree_two_eq_zero`,
  `Papers.arxiv_2206_06653.cstarDeBruinSharmaConjectureAt_two`,
  `Papers.arxiv_2206_06653.cstarDeBruinSharma_nonUnital_degree_two_eq_zero`,
  `Papers.arxiv_2206_06653.nonUnitalCStarDeBruinSharmaConjectureAt_two`: positive degree-2
  de Bruin–Sharma results for unital and non-unital C\*-algebras.
* `Papers.arxiv_2206_06653.not_cstarKushelTyaglovConjecture`,
  `Papers.arxiv_2206_06653.not_cstarSchoenbergConjecture`,
  `Papers.arxiv_2206_06653.not_cstarDeBruinSharmaConjecture`,
  `Papers.arxiv_2206_06653.not_nonUnitalCStarKushelTyaglovConjecture`,
  `Papers.arxiv_2206_06653.not_nonUnitalCStarSchoenbergConjecture`,
  `Papers.arxiv_2206_06653.not_nonUnitalCStarDeBruinSharmaConjecture`: disproofs of all three
  general noncommutative conjectures via `CStarMatrix (Fin 2) (Fin 2) ℂ`.

## Source correspondence

* Lines 138–142 (`SCHOENBERG.tex`): `cstarPoly`, `nonUnitalPoly`, `cstarPolyDeriv`,
  `nonUnitalPolyDeriv`, `IsCStarDerivFactorization`, `IsNonUnitalDerivFactorization`.
* Conjecture 2.1 (, lines 144–155) and Abstract (lines 88–95):
  `CStarSchoenbergConjectureAt`, `NonUnitalCStarSchoenbergConjectureAt`,
  `CStarSchoenbergConjecture`, `NonUnitalCStarSchoenbergConjecture`.
* Theorem 2.2 (, lines 156–169): `cstarSchoenberg_degree_two_eq`,
  `cstarSchoenbergConjectureAt_two`, `cstarSchoenberg_nonUnital_degree_two`,
  `cstarSchoenberg_nonUnital_degree_two_eq`, `nonUnitalCStarSchoenbergConjectureAt_two`.
* Conjecture 2.3 (, lines 171–185): `CStarDeBruinSharmaConjectureAt`,
  `NonUnitalCStarDeBruinSharmaConjectureAt`, `CStarDeBruinSharmaConjecture`,
  `NonUnitalCStarDeBruinSharmaConjecture`.
* Line 186 degree-2 observation: `cstarDeBruinSharma_degree_two_eq_zero`,
  `cstarDeBruinSharmaConjectureAt_two`, `cstarDeBruinSharma_nonUnital_degree_two_eq_zero`,
  `nonUnitalCStarDeBruinSharmaConjectureAt_two`.
* Conjecture 2.4 (, lines 187–201): `CStarKushelTyaglovConjectureAt`,
  `NonUnitalCStarKushelTyaglovConjectureAt`, `CStarKushelTyaglovConjecture`,
  `NonUnitalCStarKushelTyaglovConjecture`, `CStarKushelTyaglovConjecturePrintedAt`,
  `CStarKushelTyaglovConjecturePrinted`.

## Formalization Notes

* In `arXiv:2206.06653v1`, Conjecture 2.4 (, lines 189, 191, 199) writes `n` in place
  of the degree `d` in the hypothesis `n ∈ ℕ \ {1}` and in two summation upper bounds where the
  tuple `a₁, …, a_d` is indexed up to `d`; in addition, lines 192 and 198 print
  `(1 / d ^ 2) (∑_{k=1}^d a_k)^2` inside the quadratic term where Kushel and Tyaglov (2016) have
  `(1 / d) (∑_{k=1}^d a_k)^2`. Both the repaired `1 / d` formulation and the printed `1 / d ^ 2`
  formulation are formalized and shown to fail at `d = 2` on `CStarMatrix (Fin 2) (Fin 2) ℂ`.
-/

public section

open scoped ComplexOrder MatrixOrder CStarAlgebra

namespace Papers.arxiv_2206_06653

universe u

/-! ### Ordered linear-factor polynomials and formal hat-omission derivatives -/

section Ring

variable {A B : Type*} [Ring A] [Ring B]

/-- Ordered product `(z - a 0) * (z - a 1) * ⋯ * (z - a (d - 1))` of linear factors over a ring
`A`. -/
def cstarPoly {d : ℕ} (a : Fin d → A) (z : A) : A :=
  (List.ofFn fun j : Fin d ↦ z - a j).prod

/-- Formal derivative of the ordered linear-factor polynomial `cstarPoly a`, defined by summing
over `j : Fin d` the ordered product obtained by omitting the `j`-th factor `z - a j`. -/
def cstarPolyDeriv {d : ℕ} (a : Fin d → A) (z : A) : A :=
  ∑ j : Fin d, ((List.ofFn fun i : Fin d ↦ z - a i).eraseIdx j.val).prod

/-- Predicate asserting that the formal derivative `cstarPolyDeriv a` factors identically on `A`
as `(d : A) * cstarPoly b z`. -/
def IsCStarDerivFactorization {d : ℕ} (a : Fin d → A) (b : Fin (d - 1) → A) : Prop :=
  ∀ z : A, cstarPolyDeriv a z = (d : A) * cstarPoly b z

/-- Unfolding equation for `cstarPoly`. -/
theorem cstarPoly_def {d : ℕ} (a : Fin d → A) (z : A) :
    cstarPoly a z = (List.ofFn fun j : Fin d ↦ z - a j).prod := by rfl

/-- Unfolding equation for `cstarPolyDeriv`. -/
theorem cstarPolyDeriv_def {d : ℕ} (a : Fin d → A) (z : A) :
    cstarPolyDeriv a z =
      ∑ j : Fin d, ((List.ofFn fun i : Fin d ↦ z - a i).eraseIdx j.val).prod := by rfl

/-- Unfolding characterization for `IsCStarDerivFactorization`. -/
theorem isCStarDerivFactorization_def {d : ℕ} (a : Fin d → A) (b : Fin (d - 1) → A) :
    IsCStarDerivFactorization a b ↔ ∀ z : A, cstarPolyDeriv a z = (d : A) * cstarPoly b z := by rfl

/-- Recursive unfolding of `cstarPoly` by peeling off the leading linear factor `z - a 0`. -/
theorem cstarPoly_succ {d : ℕ} (a : Fin (d + 1) → A) (z : A) :
    cstarPoly a z = (z - a 0) * cstarPoly (Fin.tail a) z := by
  simp [cstarPoly, List.ofFn_succ, Fin.tail]

/-- Product-rule recursion for `cstarPolyDeriv` upon peeling off the leading factor `z - a 0`. -/
theorem cstarPolyDeriv_succ {d : ℕ} (a : Fin (d + 1) → A) (z : A) :
    cstarPolyDeriv a z =
      cstarPoly (Fin.tail a) z + (z - a 0) * cstarPolyDeriv (Fin.tail a) z := by
  rw [cstarPolyDeriv, Fin.sum_univ_succ]
  simp only [List.ofFn_succ, Fin.val_zero, List.eraseIdx_zero, Fin.val_succ,
    List.eraseIdx_cons_succ, List.prod_cons, ← Finset.mul_sum]; rfl

@[simp, grind =]
theorem cstarPoly_zero (a : Fin 0 → A) (z : A) : cstarPoly a z = 1 := by simp [cstarPoly]

@[simp, grind =]
theorem cstarPoly_one (a : Fin 1 → A) (z : A) : cstarPoly a z = z - a 0 := by simp [cstarPoly_succ]

@[simp, grind =]
theorem cstarPoly_two (a : Fin 2 → A) (z : A) : cstarPoly a z = (z - a 0) * (z - a 1) := by
  rw [cstarPoly_succ, cstarPoly_one]; rfl

@[simp, grind =]
theorem cstarPoly_three (a : Fin 3 → A) (z : A) :
    cstarPoly a z = (z - a 0) * (z - a 1) * (z - a 2) := by
  rw [cstarPoly_succ, cstarPoly_two, mul_assoc]; rfl

@[simp, grind =]
theorem cstarPolyDeriv_zero (a : Fin 0 → A) (z : A) : cstarPolyDeriv a z = 0 := by
  simp [cstarPolyDeriv]

@[simp, grind =]
theorem cstarPolyDeriv_one (a : Fin 1 → A) (z : A) : cstarPolyDeriv a z = 1 := by
  simp [cstarPolyDeriv_succ]

@[simp, grind =]
theorem cstarPolyDeriv_two (a : Fin 2 → A) (z : A) :
    cstarPolyDeriv a z = (z - a 1) + (z - a 0) := by
  rw [cstarPolyDeriv_succ, cstarPoly_one, cstarPolyDeriv_one, mul_one]; rfl

@[simp, grind =]
theorem cstarPolyDeriv_three (a : Fin 3 → A) (z : A) :
    cstarPolyDeriv a z =
      (z - a 1) * (z - a 2) + (z - a 0) * (z - a 2) + (z - a 0) * (z - a 1) := by
  rw [cstarPolyDeriv_succ, cstarPoly_two, cstarPolyDeriv_two, mul_add, add_assoc]; rfl

/-- Unital ring homomorphisms preserve `cstarPoly`. -/
theorem map_cstarPoly {F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F)
    {d : ℕ} (a : Fin d → A) (z : A) : φ (cstarPoly a z) = cstarPoly (φ ∘ a) (φ z) := by
  induction d with
  | zero => simp
  | succ d ih => rw [cstarPoly_succ, map_mul, map_sub, ih, cstarPoly_succ]; rfl

/-- Unital ring homomorphisms preserve `cstarPolyDeriv`. -/
theorem map_cstarPolyDeriv {F : Type*} [FunLike F A B] [RingHomClass F A B] (φ : F)
    {d : ℕ} (a : Fin d → A) (z : A) :
    φ (cstarPolyDeriv a z) = cstarPolyDeriv (φ ∘ a) (φ z) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [cstarPolyDeriv_succ, map_add, map_mul, map_sub, map_cstarPoly, ih, cstarPolyDeriv_succ]
    rfl

/-- Surjective unital ring homomorphisms preserve derivative factorizations. -/
theorem IsCStarDerivFactorization.map {F : Type*} [FunLike F A B] [RingHomClass F A B]
    (φ : F) (hφ : Function.Surjective φ) {d : ℕ} {a : Fin d → A} {b : Fin (d - 1) → A}
    (h : IsCStarDerivFactorization a b) :
    IsCStarDerivFactorization (φ ∘ a) (φ ∘ b) := by
  intro w
  rcases hφ w with ⟨z, rfl⟩
  rw [← map_cstarPolyDeriv, h z, map_mul, map_natCast, map_cstarPoly]

/-- Scalar-valued unital algebra homomorphisms (such as Gelfand characters `A →⋆ₐ[ℂ] ℂ` or
`A →ₐ[ℂ] ℂ`) automatically preserve derivative factorizations without an explicit surjectivity
hypothesis. -/
theorem IsCStarDerivFactorization.map_algHom {R F : Type*} [CommRing R] [Algebra R A]
    [FunLike F A R] [AlgHomClass F R A R] (φ : F) {d : ℕ} {a : Fin d → A} {b : Fin (d - 1) → A}
    (h : IsCStarDerivFactorization a b) :
    IsCStarDerivFactorization (φ ∘ a) (φ ∘ b) :=
  h.map φ fun w ↦ ⟨algebraMap R A w, AlgHomClass.commutes φ w⟩

end Ring

section NonUnitalRing

variable {A B : Type*} [NonUnitalRing A] [NonUnitalRing B]

/-- Nonempty ordered product `(z - a 0) * (z - a 1) * ⋯ * (z - a (d - 1))` of linear factors over a
(possibly non-unital) ring `A`, taking the value `0` at degree `0`. -/
def nonUnitalPoly : {d : ℕ} → (Fin d → A) → A → A
  | 0, _, _ => 0
  | 1, a, z => z - a 0
  | _ + 2, a, z => (z - a 0) * nonUnitalPoly (Fin.tail a) z

/-- Formal hat-omission derivative of `nonUnitalPoly a` over a (possibly non-unital) ring `A`,
equal to `∑ j, nonUnitalPoly (a ∘ j.succAbove) z` for `d ≥ 2` and `0` for `d ≤ 1`. -/
def nonUnitalPolyDeriv {d : ℕ} (a : Fin d → A) (z : A) : A :=
  match d, a with
  | 0, _ => 0
  | 1, _ => 0
  | m + 2, a => ∑ j : Fin (m + 2), nonUnitalPoly (a ∘ j.succAbove) z

/-- Predicate asserting that the formal derivative `nonUnitalPolyDeriv a` factors identically on
`A` as `d • nonUnitalPoly b z` via natural-number scalar multiplication. -/
def IsNonUnitalDerivFactorization {d : ℕ} (a : Fin d → A) (b : Fin (d - 1) → A) : Prop :=
  ∀ z : A, nonUnitalPolyDeriv a z = d • nonUnitalPoly b z

/-- Unfolding characterization of `nonUnitalPoly` across degrees `0`, `1`, and `m + 2`. -/
theorem nonUnitalPoly_def {d : ℕ} (a : Fin d → A) (z : A) :
    nonUnitalPoly a z =
      match d, a with
      | 0, _ => 0
      | 1, a => z - a 0
      | _ + 2, a => (z - a 0) * nonUnitalPoly (Fin.tail a) z := by
  rcases d with _ | _ | _ <;> rfl

/-- Unfolding characterization of `nonUnitalPolyDeriv` across degrees `0`, `1`, and `m + 2`. -/
theorem nonUnitalPolyDeriv_def {d : ℕ} (a : Fin d → A) (z : A) :
    nonUnitalPolyDeriv a z =
      match d, a with
      | 0, _ => 0
      | 1, _ => 0
      | m + 2, a => ∑ j : Fin (m + 2), nonUnitalPoly (a ∘ j.succAbove) z := by rfl

/-- Unfolding characterization for `IsNonUnitalDerivFactorization`. -/
theorem isNonUnitalDerivFactorization_def {d : ℕ} (a : Fin d → A) (b : Fin (d - 1) → A) :
    IsNonUnitalDerivFactorization a b ↔
      ∀ z : A, nonUnitalPolyDeriv a z = d • nonUnitalPoly b z := by rfl

@[simp, grind =]
theorem nonUnitalPoly_zero (a : Fin 0 → A) (z : A) : nonUnitalPoly a z = 0 := by rfl

@[simp, grind =]
theorem nonUnitalPoly_one (a : Fin 1 → A) (z : A) : nonUnitalPoly a z = z - a 0 := by rfl

/-- Recursive unfolding of `nonUnitalPoly` by peeling off `z - a 0` when `1 ≤ d`. -/
theorem nonUnitalPoly_succ {d : ℕ} (hd : 1 ≤ d) (a : Fin (d + 1) → A) (z : A) :
    nonUnitalPoly a z = (z - a 0) * nonUnitalPoly (Fin.tail a) z := by
  rcases d with _ | _
  · omega
  · rfl

@[simp, grind =]
theorem nonUnitalPoly_two (a : Fin 2 → A) (z : A) :
    nonUnitalPoly a z = (z - a 0) * (z - a 1) := by rfl

@[simp, grind =]
theorem nonUnitalPoly_three (a : Fin 3 → A) (z : A) :
    nonUnitalPoly a z = (z - a 0) * (z - a 1) * (z - a 2) := by
  rw [nonUnitalPoly_succ (by decide), nonUnitalPoly_two, mul_assoc]; rfl

@[simp, grind =]
theorem nonUnitalPolyDeriv_zero (a : Fin 0 → A) (z : A) : nonUnitalPolyDeriv a z = 0 := by rfl

@[simp, grind =]
theorem nonUnitalPolyDeriv_one (a : Fin 1 → A) (z : A) : nonUnitalPolyDeriv a z = 0 := by rfl

@[simp, grind =]
theorem nonUnitalPolyDeriv_two (a : Fin 2 → A) (z : A) :
    nonUnitalPolyDeriv a z = (z - a 1) + (z - a 0) := by
  change (∑ j : Fin 2, nonUnitalPoly (a ∘ j.succAbove) z) = (z - a 1) + (z - a 0)
  rw [Fin.sum_univ_two, nonUnitalPoly_one, nonUnitalPoly_one]
  simp

/-- Product-rule recursion for `nonUnitalPolyDeriv` upon peeling off `z - a 0` when `2 ≤ d`. -/
theorem nonUnitalPolyDeriv_succ {d : ℕ} (hd : 2 ≤ d) (a : Fin (d + 1) → A) (z : A) :
    nonUnitalPolyDeriv a z =
      nonUnitalPoly (Fin.tail a) z + (z - a 0) * nonUnitalPolyDeriv (Fin.tail a) z := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  change (∑ j : Fin (m + 3), nonUnitalPoly (a ∘ j.succAbove) z) =
    nonUnitalPoly (Fin.tail a) z +
      (z - a 0) * ∑ k : Fin (m + 2), nonUnitalPoly (Fin.tail a ∘ k.succAbove) z
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [nonUnitalPoly_succ (Nat.succ_pos m)]
  have h0 : (a ∘ k.succ.succAbove) 0 = a 0 := by simp
  have htail : Fin.tail (a ∘ k.succ.succAbove) = Fin.tail a ∘ k.succAbove := by
    ext i; simp [Fin.tail]
  rw [h0, htail]

@[simp, grind =]
theorem nonUnitalPolyDeriv_three (a : Fin 3 → A) (z : A) :
    nonUnitalPolyDeriv a z =
      (z - a 1) * (z - a 2) + (z - a 0) * (z - a 2) + (z - a 0) * (z - a 1) := by
  rw [nonUnitalPolyDeriv_succ (by decide), nonUnitalPoly_two, nonUnitalPolyDeriv_two, mul_add,
    add_assoc]; rfl

/-- Non-unital ring homomorphisms preserve `nonUnitalPoly`. -/
theorem map_nonUnitalPoly {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] (φ : F) :
    ∀ {d : ℕ} (a : Fin d → A) (z : A), φ (nonUnitalPoly a z) = nonUnitalPoly (φ ∘ a) (φ z)
  | 0, _, _ => by simp
  | 1, a, z => by simp [map_sub]
  | m + 2, a, z => by
    rw [nonUnitalPoly_succ (Nat.succ_pos m), map_mul, map_sub, map_nonUnitalPoly φ (Fin.tail a) z,
      nonUnitalPoly_succ (Nat.succ_pos m)]; rfl

/-- Non-unital ring homomorphisms preserve `nonUnitalPolyDeriv`. -/
theorem map_nonUnitalPolyDeriv {F : Type*} [FunLike F A B] [NonUnitalRingHomClass F A B] (φ : F) :
    ∀ {d : ℕ} (a : Fin d → A) (z : A),
      φ (nonUnitalPolyDeriv a z) = nonUnitalPolyDeriv (φ ∘ a) (φ z)
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | m + 2, a, z => by
    change φ (∑ j : Fin (m + 2), nonUnitalPoly (a ∘ j.succAbove) z) =
      ∑ j : Fin (m + 2), nonUnitalPoly ((φ ∘ a) ∘ j.succAbove) (φ z)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_nonUnitalPoly φ (a ∘ j.succAbove) z

/-- Surjective non-unital ring homomorphisms preserve `IsNonUnitalDerivFactorization`. -/
theorem IsNonUnitalDerivFactorization.map {F : Type*} [FunLike F A B]
    [NonUnitalRingHomClass F A B] (φ : F) (hφ : Function.Surjective φ)
    {d : ℕ} {a : Fin d → A} {b : Fin (d - 1) → A} (h : IsNonUnitalDerivFactorization a b) :
    IsNonUnitalDerivFactorization (φ ∘ a) (φ ∘ b) := fun w ↦ by
  rcases hφ w with ⟨z, rfl⟩
  rw [← map_nonUnitalPolyDeriv, h z, map_nsmul, map_nonUnitalPoly]

/-- Over a unital ring, `nonUnitalPoly a z` agrees with `cstarPoly a z` whenever `1 ≤ d`. -/
@[simp]
theorem nonUnitalPoly_eq_cstarPoly {R : Type*} [Ring R] :
    ∀ {d : ℕ}, 1 ≤ d → ∀ (a : Fin d → R) (z : R), nonUnitalPoly a z = cstarPoly a z
  | 0, hd, _, _ => by omega
  | 1, _, a, z => by rw [nonUnitalPoly_one, cstarPoly_one]
  | m + 2, _, a, z => by
    rw [nonUnitalPoly_succ (Nat.succ_pos m), cstarPoly_succ,
      nonUnitalPoly_eq_cstarPoly (Nat.succ_pos m) (Fin.tail a)]

/-- Over a unital ring, `nonUnitalPolyDeriv a z` agrees with `cstarPolyDeriv a z` whenever
`2 ≤ d`. -/
@[simp]
theorem nonUnitalPolyDeriv_eq_cstarPolyDeriv {R : Type*} [Ring R] :
    ∀ {d : ℕ}, 2 ≤ d → ∀ (a : Fin d → R) (z : R), nonUnitalPolyDeriv a z = cstarPolyDeriv a z
  | 0, hd, _, _ => by omega
  | 1, hd, _, _ => by omega
  | 2, _, a, z => by rw [nonUnitalPolyDeriv_two, cstarPolyDeriv_two]
  | m + 3, _, a, z => by
    rw [nonUnitalPolyDeriv_succ (by omega), cstarPolyDeriv_succ,
      nonUnitalPoly_eq_cstarPoly (by omega), nonUnitalPolyDeriv_eq_cstarPolyDeriv (by omega)]

/-- Over a unital ring and for `2 ≤ d`, `IsNonUnitalDerivFactorization a b` is equivalent to
`IsCStarDerivFactorization a b`. -/
@[simp]
theorem isNonUnitalDerivFactorization_iff_cstar {R : Type*} [Ring R] {d : ℕ} (hd : 2 ≤ d)
    (a : Fin d → R) (b : Fin (d - 1) → R) :
    IsNonUnitalDerivFactorization a b ↔ IsCStarDerivFactorization a b := by
  simp [IsNonUnitalDerivFactorization, IsCStarDerivFactorization,
    nonUnitalPolyDeriv_eq_cstarPolyDeriv hd, nonUnitalPoly_eq_cstarPoly (show 1 ≤ d - 1 by omega),
    nsmul_eq_mul]

end NonUnitalRing

/-! ### Commutative-ring polynomial bridge and analytic directional derivative bridge -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Over a commutative ring, `cstarPoly a z` agrees with evaluating the monic polynomial
`∏ j, (X - C (a j))` at `z`. -/
theorem cstarPoly_eq_eval {d : ℕ} (a : Fin d → R) (z : R) :
    cstarPoly a z = (∏ j : Fin d, (Polynomial.X - Polynomial.C (a j))).eval z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [cstarPoly_succ, Fin.prod_univ_succ, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ← ih]
    rfl

/-- Over a commutative ring, `cstarPolyDeriv a z` agrees with evaluating the formal polynomial
derivative `(∏ j, (X - C (a j))).derivative` at `z`. -/
theorem cstarPolyDeriv_eq_eval_derivative {d : ℕ} (a : Fin d → R) (z : R) :
    cstarPolyDeriv a z =
      (∏ j : Fin d, (Polynomial.X - Polynomial.C (a j))).derivative.eval z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [cstarPolyDeriv_succ, Fin.prod_univ_succ, Polynomial.derivative_mul]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
      sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [← cstarPoly_eq_eval, ← ih]
    rfl

end CommRing

section NormedAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- For every `t₀ : ℝ`, the map `t ↦ cstarPoly a (z + algebraMap ℝ A t)` has derivative
`cstarPolyDeriv a (z + algebraMap ℝ A t₀)` at `t₀`. -/
theorem hasDerivAt_cstarPoly_shift {d : ℕ} (a : Fin d → A) (z : A) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cstarPoly a (z + algebraMap ℝ A t))
      (cstarPolyDeriv a (z + algebraMap ℝ A t₀)) t₀ := by
  induction d with
  | zero =>
    simpa only [cstarPoly_zero, cstarPolyDeriv_zero] using hasDerivAt_const t₀ (1 : A)
  | succ d ih =>
    have hlin : HasDerivAt (fun t : ℝ ↦ z + algebraMap ℝ A t - a 0) (1 : A) t₀ := by
      have hid : HasDerivAt (fun t : ℝ ↦ algebraMap ℝ A t) (1 : A) t₀ := by
        simpa [Algebra.algebraMap_eq_smul_one] using (hasDerivAt_id t₀).smul_const (1 : A)
      simpa using (hid.const_add z).sub_const (a 0)
    have hprod := hlin.fun_mul (ih (Fin.tail a))
    simpa only [cstarPoly_succ, cstarPolyDeriv_succ, one_mul] using hprod

/-- The formal derivative `cstarPolyDeriv a z` equals the directional derivative of `cstarPoly a`
at `z` along the identity element `1 : A`. -/
theorem hasDerivAt_cstarPoly {d : ℕ} (a : Fin d → A) (z : A) :
    HasDerivAt (fun t : ℝ ↦ cstarPoly a (z + algebraMap ℝ A t)) (cstarPolyDeriv a z) 0 := by
  simpa using hasDerivAt_cstarPoly_shift a z 0

end NormedAlgebra

/-! ### Degree-2 derivative factorization in C*-algebras -/

section DegreeTwoFactorization

private lemma nonUnital_deriv_root_eq {A : Type*} [NonUnitalCStarAlgebra A] (a₀ a₁ b₀ : A)
    (h : ∀ z : A, (z - a₁) + (z - a₀) = (2 : ℝ) • (z - b₀)) :
    b₀ = (2 : ℝ)⁻¹ • (a₀ + a₁) := by
  have h0 := h 0
  simp only [zero_sub, smul_neg] at h0
  have hneg : -(a₁ + a₀) = -((2 : ℝ) • b₀) := by
    calc
      -(a₁ + a₀) = -a₁ + -a₀ := by abel
      _ = -((2 : ℝ) • b₀) := h0
  have hsum : (2 : ℝ) • b₀ = a₀ + a₁ := (neg_injective hneg).symm.trans (add_comm _ _)
  calc
    b₀ = ((2 : ℝ)⁻¹ * 2) • b₀ := by norm_num
    _ = (2 : ℝ)⁻¹ • (2 : ℝ) • b₀ := mul_smul _ _ _
    _ = (2 : ℝ)⁻¹ • (a₀ + a₁) := by rw [hsum]

/-- On any (possibly non-unital) C\*-algebra, a degree-2 polynomial `(z - a 0) * (z - a 1)` has
derivative factorization `2 • (z - b 0)` if and only if `b 0 = 2⁻¹ • (a 0 + a 1)`. -/
@[simp, grind =]
theorem isNonUnitalDerivFactorization_two_iff {A : Type*} [NonUnitalCStarAlgebra A]
    (a : Fin 2 → A) (b : Fin 1 → A) :
    IsNonUnitalDerivFactorization a b ↔ b 0 = (2 : ℝ)⁻¹ • (a 0 + a 1) := by
  have hsmul_two : ∀ x : A, (2 : ℝ) • x = x + x := fun x ↦ by
    rw [← one_add_one_eq_two, add_smul, one_smul]
  constructor
  · intro h
    refine nonUnital_deriv_root_eq (a 0) (a 1) (b 0) fun z ↦ ?_
    have hz := h z
    rwa [nonUnitalPolyDeriv_two, nonUnitalPoly_one, two_nsmul, ← hsmul_two] at hz
  · intro hb z
    rw [nonUnitalPolyDeriv_two, nonUnitalPoly_one, two_nsmul]
    have hbb : b 0 + b 0 = a 0 + a 1 := by
      rw [← hsmul_two, hb, ← mul_smul]
      norm_num
    calc
      (z - a 1) + (z - a 0) = (z + z) - (a 0 + a 1) := by abel
      _ = (z + z) - (b 0 + b 0) := by rw [hbb]
      _ = (z - b 0) + (z - b 0) := by abel

/-- Every degree-2 ordered linear-factor polynomial over a (possibly non-unital) C\*-algebra
admits a unique derivative factorization. -/
theorem exists_unique_isNonUnitalDerivFactorization_two {A : Type*} [NonUnitalCStarAlgebra A]
    (a : Fin 2 → A) :
    ∃! b : Fin 1 → A, IsNonUnitalDerivFactorization a b := by
  refine ⟨fun _ ↦ (2 : ℝ)⁻¹ • (a 0 + a 1), ?_, ?_⟩
  · dsimp only
    rw [isNonUnitalDerivFactorization_two_iff]
  · intro b hb
    rw [isNonUnitalDerivFactorization_two_iff] at hb
    ext i
    rw [Fin.eq_zero i, hb]

/-- On a unital C\*-algebra, a degree-2 polynomial `(z - a 0) * (z - a 1)` has derivative
factorization `2 * (z - b 0)` if and only if `b 0 = 2⁻¹ • (a 0 + a 1)`. -/
@[simp, grind =]
theorem isCStarDerivFactorization_two_iff {A : Type*} [CStarAlgebra A]
    (a : Fin 2 → A) (b : Fin 1 → A) :
    IsCStarDerivFactorization a b ↔ b 0 = (2 : ℝ)⁻¹ • (a 0 + a 1) := by
  rw [← isNonUnitalDerivFactorization_iff_cstar le_rfl, isNonUnitalDerivFactorization_two_iff]

/-- Every degree-2 ordered linear-factor polynomial over a unital C\*-algebra admits a unique
derivative factorization. -/
theorem exists_unique_isCStarDerivFactorization_two {A : Type*} [CStarAlgebra A] (a : Fin 2 → A) :
    ∃! b : Fin 1 → A, IsCStarDerivFactorization a b := by
  simpa only [isNonUnitalDerivFactorization_iff_cstar (d := 2) le_rfl] using
    exists_unique_isNonUnitalDerivFactorization_two a

end DegreeTwoFactorization

/-! ### Conjecture statements -/

section Conjectures

/-- Fixed-algebra, fixed-degree C\*-algebraic Schoenberg conjecture: whenever `cstarPolyDeriv a`
factors on `A` as `d * cstarPoly b`, both right and left quadratic star-sums of `b` are bounded by
the corresponding Schoenberg combinations of `a`. -/
def CStarSchoenbergConjectureAt (A : Type*) [CStarAlgebra A] [PartialOrder A] (d : ℕ) : Prop :=
  ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsCStarDerivFactorization a b →
    (∑ k, b k * star (b k) ≤
        (1 / (d : ℝ) ^ 2) • ((∑ j, a j) * star (∑ j, a j)) +
          (((d : ℝ) - 2) / (d : ℝ)) • ∑ j, a j * star (a j)) ∧
      (∑ k, star (b k) * b k ≤
        (1 / (d : ℝ) ^ 2) • (star (∑ j, a j) * (∑ j, a j)) +
          (((d : ℝ) - 2) / (d : ℝ)) • ∑ j, star (a j) * a j)

/-- Unfolding characterization for `CStarSchoenbergConjectureAt`. -/
theorem cstarSchoenbergConjectureAt_def (A : Type*) [CStarAlgebra A] [PartialOrder A] (d : ℕ) :
    CStarSchoenbergConjectureAt A d ↔
      ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsCStarDerivFactorization a b →
        (∑ k, b k * star (b k) ≤
            (1 / (d : ℝ) ^ 2) • ((∑ j, a j) * star (∑ j, a j)) +
              (((d : ℝ) - 2) / (d : ℝ)) • ∑ j, a j * star (a j)) ∧
          (∑ k, star (b k) * b k ≤
            (1 / (d : ℝ) ^ 2) • (star (∑ j, a j) * (∑ j, a j)) +
              (((d : ℝ) - 2) / (d : ℝ)) • ∑ j, star (a j) * a j) := by rfl

/-- Universe-quantified C\*-algebraic Schoenberg conjecture across all C\*-algebras `A : Type u`
and degrees `d ≥ 2`. -/
def CStarSchoenbergConjecture : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
    2 ≤ d → CStarSchoenbergConjectureAt A d

/-- Unfolding characterization for `CStarSchoenbergConjecture`. -/
theorem cstarSchoenbergConjecture_def :
    CStarSchoenbergConjecture.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
        2 ≤ d → CStarSchoenbergConjectureAt A d := by rfl

/-- Fixed-algebra, fixed-degree C\*-algebraic de Bruin–Sharma conjecture for centered root tuples
satisfying `∑ j, a j = 0`. -/
def CStarDeBruinSharmaConjectureAt (A : Type*) [CStarAlgebra A] [PartialOrder A] (d : ℕ) : Prop :=
  ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsCStarDerivFactorization a b → ∑ j, a j = 0 →
    (∑ k, (b k * star (b k)) ^ 2 ≤
        (2 / (d : ℝ) ^ 2) • (∑ j, a j * star (a j)) ^ 2 +
          (((d : ℝ) - 4) / (d : ℝ)) • ∑ j, (a j * star (a j)) ^ 2) ∧
      (∑ k, (star (b k) * b k) ^ 2 ≤
        (2 / (d : ℝ) ^ 2) • (∑ j, star (a j) * a j) ^ 2 +
          (((d : ℝ) - 4) / (d : ℝ)) • ∑ j, (star (a j) * a j) ^ 2)

/-- Unfolding characterization for `CStarDeBruinSharmaConjectureAt`. -/
theorem cstarDeBruinSharmaConjectureAt_def (A : Type*) [CStarAlgebra A] [PartialOrder A] (d : ℕ) :
    CStarDeBruinSharmaConjectureAt A d ↔
      ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsCStarDerivFactorization a b → ∑ j, a j = 0 →
        (∑ k, (b k * star (b k)) ^ 2 ≤
            (2 / (d : ℝ) ^ 2) • (∑ j, a j * star (a j)) ^ 2 +
              (((d : ℝ) - 4) / (d : ℝ)) • ∑ j, (a j * star (a j)) ^ 2) ∧
          (∑ k, (star (b k) * b k) ^ 2 ≤
            (2 / (d : ℝ) ^ 2) • (∑ j, star (a j) * a j) ^ 2 +
              (((d : ℝ) - 4) / (d : ℝ)) • ∑ j, (star (a j) * a j) ^ 2) := by rfl

/-- Universe-quantified C\*-algebraic de Bruin–Sharma conjecture across all C\*-algebras
`A : Type u` and degrees `d ≥ 2`. -/
def CStarDeBruinSharmaConjecture : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
    2 ≤ d → CStarDeBruinSharmaConjectureAt A d

/-- Unfolding characterization for `CStarDeBruinSharmaConjecture`. -/
theorem cstarDeBruinSharmaConjecture_def :
    CStarDeBruinSharmaConjecture.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
        2 ≤ d → CStarDeBruinSharmaConjectureAt A d := by rfl

/-- Right-hand side for the `b_k b_k^*` inequality in the C\*-algebraic Kushel–Tyaglov conjecture
with the repaired `(1 / d) • (∑ k, a k) ^ 2` quadratic term. -/
noncomputable def cstarKushelTyaglovRightRHS {A : Type*} [CStarAlgebra A] {d : ℕ}
    (a : Fin d → A) : A :=
  let s := ∑ k, a k
  (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (a j * star (a j)) ^ 2 +
    (1 / (d : ℝ) ^ 2) • (∑ j, a j * star (a j)) ^ 2 +
    (1 / (d : ℝ) ^ 2) •
      ((∑ j, a j ^ 2 - (1 / (d : ℝ)) • s ^ 2) * star (∑ j, a j ^ 2 - (1 / (d : ℝ)) • s ^ 2)) +
    (2 / (d : ℝ)) • ∑ j, a j * (a j + (1 / (d : ℝ)) • s) *
      star (a j + (1 / (d : ℝ)) • s) * star (a j) -
    (4 / (d : ℝ) ^ 3) • ∑ j, a j * s * star s * star (a j)

/-- Right-hand side for the `b_k^* b_k` inequality in the C\*-algebraic Kushel–Tyaglov conjecture
with the repaired `(1 / d) • (∑ k, a k) ^ 2` quadratic term. -/
noncomputable def cstarKushelTyaglovLeftRHS {A : Type*} [CStarAlgebra A] {d : ℕ}
    (a : Fin d → A) : A :=
  let s := ∑ k, a k
  (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (star (a j) * a j) ^ 2 +
    (1 / (d : ℝ) ^ 2) • (∑ j, star (a j) * a j) ^ 2 +
    (1 / (d : ℝ) ^ 2) •
      (star (∑ j, a j ^ 2 - (1 / (d : ℝ)) • s ^ 2) * (∑ j, a j ^ 2 - (1 / (d : ℝ)) • s ^ 2)) +
    (2 / (d : ℝ)) • ∑ j, star (a j) * star (a j + (1 / (d : ℝ)) • s) *
      (a j + (1 / (d : ℝ)) • s) * a j -
    (4 / (d : ℝ) ^ 3) • ∑ j, star (a j) * star s * s * a j

/-- Right-hand side for the `b_k b_k^*` inequality in the C\*-algebraic Kushel–Tyaglov conjecture
with the printed `(1 / d ^ 2) • (∑ k, a k) ^ 2` coefficient in the third term. -/
noncomputable def cstarKushelTyaglovPrintedRightRHS {A : Type*} [CStarAlgebra A] {d : ℕ}
    (a : Fin d → A) : A :=
  let s := ∑ k, a k
  (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (a j * star (a j)) ^ 2 +
    (1 / (d : ℝ) ^ 2) • (∑ j, a j * star (a j)) ^ 2 +
    (1 / (d : ℝ) ^ 2) • ((∑ j, a j ^ 2 - (1 / (d : ℝ) ^ 2) • s ^ 2) *
      star (∑ j, a j ^ 2 - (1 / (d : ℝ) ^ 2) • s ^ 2)) +
    (2 / (d : ℝ)) • ∑ j, a j * (a j + (1 / (d : ℝ)) • s) *
      star (a j + (1 / (d : ℝ)) • s) * star (a j) -
    (4 / (d : ℝ) ^ 3) • ∑ j, a j * s * star s * star (a j)

/-- Right-hand side for the `b_k^* b_k` inequality in the C\*-algebraic Kushel–Tyaglov conjecture
with the printed `(1 / d ^ 2) • (∑ k, a k) ^ 2` coefficient in the third term. -/
noncomputable def cstarKushelTyaglovPrintedLeftRHS {A : Type*} [CStarAlgebra A] {d : ℕ}
    (a : Fin d → A) : A :=
  let s := ∑ k, a k
  (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (star (a j) * a j) ^ 2 +
    (1 / (d : ℝ) ^ 2) • (∑ j, star (a j) * a j) ^ 2 +
    (1 / (d : ℝ) ^ 2) • (star (∑ j, a j ^ 2 - (1 / (d : ℝ) ^ 2) • s ^ 2) *
      (∑ j, a j ^ 2 - (1 / (d : ℝ) ^ 2) • s ^ 2)) +
    (2 / (d : ℝ)) • ∑ j, star (a j) * star (a j + (1 / (d : ℝ)) • s) *
      (a j + (1 / (d : ℝ)) • s) * a j -
    (4 / (d : ℝ) ^ 3) • ∑ j, star (a j) * star s * s * a j

/-- Unfolding equation for `cstarKushelTyaglovRightRHS`. -/
theorem cstarKushelTyaglovRightRHS_def {A : Type*} [CStarAlgebra A] {d : ℕ} (a : Fin d → A) :
    cstarKushelTyaglovRightRHS a =
      (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (a j * star (a j)) ^ 2 +
        (1 / (d : ℝ) ^ 2) • (∑ j, a j * star (a j)) ^ 2 +
        (1 / (d : ℝ) ^ 2) • ((∑ j, a j ^ 2 - (1 / (d : ℝ)) • (∑ k, a k) ^ 2) *
          star (∑ j, a j ^ 2 - (1 / (d : ℝ)) • (∑ k, a k) ^ 2)) +
        (2 / (d : ℝ)) • ∑ j, a j * (a j + (1 / (d : ℝ)) • ∑ k, a k) *
          star (a j + (1 / (d : ℝ)) • ∑ k, a k) * star (a j) -
        (4 / (d : ℝ) ^ 3) • ∑ j, a j * (∑ k, a k) * star (∑ k, a k) * star (a j) := by rfl

/-- Unfolding equation for `cstarKushelTyaglovLeftRHS`. -/
theorem cstarKushelTyaglovLeftRHS_def {A : Type*} [CStarAlgebra A] {d : ℕ} (a : Fin d → A) :
    cstarKushelTyaglovLeftRHS a =
      (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (star (a j) * a j) ^ 2 +
        (1 / (d : ℝ) ^ 2) • (∑ j, star (a j) * a j) ^ 2 +
        (1 / (d : ℝ) ^ 2) • (star (∑ j, a j ^ 2 - (1 / (d : ℝ)) • (∑ k, a k) ^ 2) *
          (∑ j, a j ^ 2 - (1 / (d : ℝ)) • (∑ k, a k) ^ 2)) +
        (2 / (d : ℝ)) • ∑ j, star (a j) * star (a j + (1 / (d : ℝ)) • ∑ k, a k) *
          (a j + (1 / (d : ℝ)) • ∑ k, a k) * a j -
        (4 / (d : ℝ) ^ 3) • ∑ j, star (a j) * star (∑ k, a k) * (∑ k, a k) * a j := by rfl

/-- Unfolding equation for `cstarKushelTyaglovPrintedRightRHS`. -/
theorem cstarKushelTyaglovPrintedRightRHS_def {A : Type*} [CStarAlgebra A] {d : ℕ}
    (a : Fin d → A) :
    cstarKushelTyaglovPrintedRightRHS a =
      (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (a j * star (a j)) ^ 2 +
        (1 / (d : ℝ) ^ 2) • (∑ j, a j * star (a j)) ^ 2 +
        (1 / (d : ℝ) ^ 2) • ((∑ j, a j ^ 2 - (1 / (d : ℝ) ^ 2) • (∑ k, a k) ^ 2) *
          star (∑ j, a j ^ 2 - (1 / (d : ℝ) ^ 2) • (∑ k, a k) ^ 2)) +
        (2 / (d : ℝ)) • ∑ j, a j * (a j + (1 / (d : ℝ)) • ∑ k, a k) *
          star (a j + (1 / (d : ℝ)) • ∑ k, a k) * star (a j) -
        (4 / (d : ℝ) ^ 3) • ∑ j, a j * (∑ k, a k) * star (∑ k, a k) * star (a j) := by rfl

/-- Unfolding equation for `cstarKushelTyaglovPrintedLeftRHS`. -/
theorem cstarKushelTyaglovPrintedLeftRHS_def {A : Type*} [CStarAlgebra A] {d : ℕ}
    (a : Fin d → A) :
    cstarKushelTyaglovPrintedLeftRHS a =
      (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (star (a j) * a j) ^ 2 +
        (1 / (d : ℝ) ^ 2) • (∑ j, star (a j) * a j) ^ 2 +
        (1 / (d : ℝ) ^ 2) • (star (∑ j, a j ^ 2 - (1 / (d : ℝ) ^ 2) • (∑ k, a k) ^ 2) *
          (∑ j, a j ^ 2 - (1 / (d : ℝ) ^ 2) • (∑ k, a k) ^ 2)) +
        (2 / (d : ℝ)) • ∑ j, star (a j) * star (a j + (1 / (d : ℝ)) • ∑ k, a k) *
          (a j + (1 / (d : ℝ)) • ∑ k, a k) * a j -
        (4 / (d : ℝ) ^ 3) • ∑ j, star (a j) * star (∑ k, a k) * (∑ k, a k) * a j := by rfl

/-- Fixed-algebra, fixed-degree C\*-algebraic Kushel–Tyaglov conjecture (with the repaired
`1 / d` inner coefficient). -/
def CStarKushelTyaglovConjectureAt (A : Type*) [CStarAlgebra A] [PartialOrder A] (d : ℕ) : Prop :=
  ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsCStarDerivFactorization a b →
    (∑ k, (b k * star (b k)) ^ 2 ≤ cstarKushelTyaglovRightRHS a) ∧
      (∑ k, (star (b k) * b k) ^ 2 ≤ cstarKushelTyaglovLeftRHS a)

/-- Unfolding characterization for `CStarKushelTyaglovConjectureAt`. -/
theorem cstarKushelTyaglovConjectureAt_def (A : Type*) [CStarAlgebra A] [PartialOrder A] (d : ℕ) :
    CStarKushelTyaglovConjectureAt A d ↔
      ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsCStarDerivFactorization a b →
        (∑ k, (b k * star (b k)) ^ 2 ≤ cstarKushelTyaglovRightRHS a) ∧
          (∑ k, (star (b k) * b k) ^ 2 ≤ cstarKushelTyaglovLeftRHS a) := by rfl

/-- Universe-quantified C\*-algebraic Kushel–Tyaglov conjecture across all C\*-algebras `A : Type u`
and degrees `d ≥ 2`. -/
def CStarKushelTyaglovConjecture : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
    2 ≤ d → CStarKushelTyaglovConjectureAt A d

/-- Unfolding characterization for `CStarKushelTyaglovConjecture`. -/
theorem cstarKushelTyaglovConjecture_def :
    CStarKushelTyaglovConjecture.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
        2 ≤ d → CStarKushelTyaglovConjectureAt A d := by rfl

/-- Fixed-algebra, fixed-degree C\*-algebraic Kushel–Tyaglov conjecture with the printed
`1 / d ^ 2` inner coefficient in the third term. -/
def CStarKushelTyaglovConjecturePrintedAt (A : Type*) [CStarAlgebra A] [PartialOrder A]
    (d : ℕ) : Prop :=
  ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsCStarDerivFactorization a b →
    (∑ k, (b k * star (b k)) ^ 2 ≤ cstarKushelTyaglovPrintedRightRHS a) ∧
      (∑ k, (star (b k) * b k) ^ 2 ≤ cstarKushelTyaglovPrintedLeftRHS a)

/-- Unfolding characterization for `CStarKushelTyaglovConjecturePrintedAt`. -/
theorem cstarKushelTyaglovConjecturePrintedAt_def (A : Type*) [CStarAlgebra A] [PartialOrder A]
    (d : ℕ) :
    CStarKushelTyaglovConjecturePrintedAt A d ↔
      ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsCStarDerivFactorization a b →
        (∑ k, (b k * star (b k)) ^ 2 ≤ cstarKushelTyaglovPrintedRightRHS a) ∧
          (∑ k, (star (b k) * b k) ^ 2 ≤ cstarKushelTyaglovPrintedLeftRHS a) := by rfl

/-- Universe-quantified printed variant of the C\*-algebraic Kushel–Tyaglov conjecture. -/
def CStarKushelTyaglovConjecturePrinted : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
    2 ≤ d → CStarKushelTyaglovConjecturePrintedAt A d

/-- Unfolding characterization for `CStarKushelTyaglovConjecturePrinted`. -/
theorem cstarKushelTyaglovConjecturePrinted_def :
    CStarKushelTyaglovConjecturePrinted.{u} ↔
      ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
        2 ≤ d → CStarKushelTyaglovConjecturePrintedAt A d := by rfl

/-- Fixed-algebra, fixed-degree C\*-algebraic Schoenberg conjecture over any (possibly non-unital)
C\*-algebra `A`. -/
def NonUnitalCStarSchoenbergConjectureAt (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (d : ℕ) : Prop :=
  ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsNonUnitalDerivFactorization a b →
    (∑ k, b k * star (b k) ≤
        (1 / (d : ℝ) ^ 2) • ((∑ j, a j) * star (∑ j, a j)) +
          (((d : ℝ) - 2) / (d : ℝ)) • ∑ j, a j * star (a j)) ∧
      (∑ k, star (b k) * b k ≤
        (1 / (d : ℝ) ^ 2) • (star (∑ j, a j) * (∑ j, a j)) +
          (((d : ℝ) - 2) / (d : ℝ)) • ∑ j, star (a j) * a j)

/-- Unfolding characterization for `NonUnitalCStarSchoenbergConjectureAt`. -/
theorem nonUnitalCStarSchoenbergConjectureAt_def (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] (d : ℕ) :
    NonUnitalCStarSchoenbergConjectureAt A d ↔
      ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsNonUnitalDerivFactorization a b →
        (∑ k, b k * star (b k) ≤
            (1 / (d : ℝ) ^ 2) • ((∑ j, a j) * star (∑ j, a j)) +
              (((d : ℝ) - 2) / (d : ℝ)) • ∑ j, a j * star (a j)) ∧
          (∑ k, star (b k) * b k ≤
            (1 / (d : ℝ) ^ 2) • (star (∑ j, a j) * (∑ j, a j)) +
              (((d : ℝ) - 2) / (d : ℝ)) • ∑ j, star (a j) * a j) := by rfl

/-- Over a unital C\*-algebra and for `2 ≤ d`, `NonUnitalCStarSchoenbergConjectureAt A d` agrees
with `CStarSchoenbergConjectureAt A d`. -/
@[simp]
theorem nonUnitalCStarSchoenbergConjectureAt_iff_cstar (A : Type*) [CStarAlgebra A]
    [PartialOrder A] {d : ℕ} (hd : 2 ≤ d) :
    NonUnitalCStarSchoenbergConjectureAt A d ↔ CStarSchoenbergConjectureAt A d := by
  simp [NonUnitalCStarSchoenbergConjectureAt, CStarSchoenbergConjectureAt,
    isNonUnitalDerivFactorization_iff_cstar hd]

/-- Universe-quantified C\*-algebraic Schoenberg conjecture across all (possibly non-unital)
C\*-algebras `A : Type u` and degrees `d ≥ 2`. -/
def NonUnitalCStarSchoenbergConjecture : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
    2 ≤ d → NonUnitalCStarSchoenbergConjectureAt A d

/-- Unfolding characterization for `NonUnitalCStarSchoenbergConjecture`. -/
theorem nonUnitalCStarSchoenbergConjecture_def :
    NonUnitalCStarSchoenbergConjecture.{u} ↔
      ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
        2 ≤ d → NonUnitalCStarSchoenbergConjectureAt A d := by rfl

/-- Fixed-algebra, fixed-degree C\*-algebraic de Bruin–Sharma conjecture over any (possibly
non-unital) C\*-algebra `A` for centered root tuples satisfying `∑ j, a j = 0`. -/
def NonUnitalCStarDeBruinSharmaConjectureAt (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (d : ℕ) : Prop :=
  ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsNonUnitalDerivFactorization a b → ∑ j, a j = 0 →
    (∑ k, (b k * star (b k)) * (b k * star (b k)) ≤
        (2 / (d : ℝ) ^ 2) • ((∑ j, a j * star (a j)) * (∑ j, a j * star (a j))) +
          (((d : ℝ) - 4) / (d : ℝ)) • ∑ j, (a j * star (a j)) * (a j * star (a j))) ∧
      (∑ k, (star (b k) * b k) * (star (b k) * b k) ≤
        (2 / (d : ℝ) ^ 2) • ((∑ j, star (a j) * a j) * (∑ j, star (a j) * a j)) +
          (((d : ℝ) - 4) / (d : ℝ)) • ∑ j, (star (a j) * a j) * (star (a j) * a j))

/-- Unfolding characterization for `NonUnitalCStarDeBruinSharmaConjectureAt`. -/
theorem nonUnitalCStarDeBruinSharmaConjectureAt_def (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] (d : ℕ) :
    NonUnitalCStarDeBruinSharmaConjectureAt A d ↔
      ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsNonUnitalDerivFactorization a b → ∑ j, a j = 0 →
        (∑ k, (b k * star (b k)) * (b k * star (b k)) ≤
            (2 / (d : ℝ) ^ 2) • ((∑ j, a j * star (a j)) * (∑ j, a j * star (a j))) +
              (((d : ℝ) - 4) / (d : ℝ)) • ∑ j, (a j * star (a j)) * (a j * star (a j))) ∧
          (∑ k, (star (b k) * b k) * (star (b k) * b k) ≤
            (2 / (d : ℝ) ^ 2) • ((∑ j, star (a j) * a j) * (∑ j, star (a j) * a j)) +
              (((d : ℝ) - 4) / (d : ℝ)) • ∑ j, (star (a j) * a j) * (star (a j) * a j)) := by rfl

/-- Over a unital C\*-algebra and for `2 ≤ d`, `NonUnitalCStarDeBruinSharmaConjectureAt A d` agrees
with `CStarDeBruinSharmaConjectureAt A d`. -/
@[simp]
theorem nonUnitalCStarDeBruinSharmaConjectureAt_iff_cstar (A : Type*) [CStarAlgebra A]
    [PartialOrder A] {d : ℕ} (hd : 2 ≤ d) :
    NonUnitalCStarDeBruinSharmaConjectureAt A d ↔ CStarDeBruinSharmaConjectureAt A d := by
  simp [NonUnitalCStarDeBruinSharmaConjectureAt, CStarDeBruinSharmaConjectureAt,
    isNonUnitalDerivFactorization_iff_cstar hd, sq]

/-- Universe-quantified C\*-algebraic de Bruin–Sharma conjecture across all (possibly non-unital)
C\*-algebras `A : Type u` and degrees `d ≥ 2`. -/
def NonUnitalCStarDeBruinSharmaConjecture : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
    2 ≤ d → NonUnitalCStarDeBruinSharmaConjectureAt A d

/-- Unfolding characterization for `NonUnitalCStarDeBruinSharmaConjecture`. -/
theorem nonUnitalCStarDeBruinSharmaConjecture_def :
    NonUnitalCStarDeBruinSharmaConjecture.{u} ↔
      ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
        2 ≤ d → NonUnitalCStarDeBruinSharmaConjectureAt A d := by rfl

/-- Fixed-algebra, fixed-degree C\*-algebraic Kushel–Tyaglov conjecture over any (possibly
non-unital) C\*-algebra `A` (with the repaired `1 / d` inner coefficient). -/
def NonUnitalCStarKushelTyaglovConjectureAt (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    (d : ℕ) : Prop :=
  ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsNonUnitalDerivFactorization a b →
    let s := ∑ k, a k
    (∑ k, (b k * star (b k)) * (b k * star (b k)) ≤
        (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (a j * star (a j)) * (a j * star (a j)) +
          (1 / (d : ℝ) ^ 2) • ((∑ j, a j * star (a j)) * (∑ j, a j * star (a j))) +
          (1 / (d : ℝ) ^ 2) • ((∑ j, a j * a j - (1 / (d : ℝ)) • (s * s)) *
            star (∑ j, a j * a j - (1 / (d : ℝ)) • (s * s))) +
          (2 / (d : ℝ)) • ∑ j, a j * (a j + (1 / (d : ℝ)) • s) *
            star (a j + (1 / (d : ℝ)) • s) * star (a j) -
          (4 / (d : ℝ) ^ 3) • ∑ j, a j * s * star s * star (a j)) ∧
      (∑ k, (star (b k) * b k) * (star (b k) * b k) ≤
        (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (star (a j) * a j) * (star (a j) * a j) +
          (1 / (d : ℝ) ^ 2) • ((∑ j, star (a j) * a j) * (∑ j, star (a j) * a j)) +
          (1 / (d : ℝ) ^ 2) • (star (∑ j, a j * a j - (1 / (d : ℝ)) • (s * s)) *
            (∑ j, a j * a j - (1 / (d : ℝ)) • (s * s))) +
          (2 / (d : ℝ)) • ∑ j, star (a j) * star (a j + (1 / (d : ℝ)) • s) *
            (a j + (1 / (d : ℝ)) • s) * a j -
          (4 / (d : ℝ) ^ 3) • ∑ j, star (a j) * star s * s * a j)

/-- Unfolding characterization for `NonUnitalCStarKushelTyaglovConjectureAt`. -/
theorem nonUnitalCStarKushelTyaglovConjectureAt_def (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] (d : ℕ) :
    NonUnitalCStarKushelTyaglovConjectureAt A d ↔
      ∀ (a : Fin d → A) (b : Fin (d - 1) → A), IsNonUnitalDerivFactorization a b →
        let s := ∑ k, a k
        (∑ k, (b k * star (b k)) * (b k * star (b k)) ≤
            (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (a j * star (a j)) * (a j * star (a j)) +
              (1 / (d : ℝ) ^ 2) • ((∑ j, a j * star (a j)) * (∑ j, a j * star (a j))) +
              (1 / (d : ℝ) ^ 2) • ((∑ j, a j * a j - (1 / (d : ℝ)) • (s * s)) *
                star (∑ j, a j * a j - (1 / (d : ℝ)) • (s * s))) +
              (2 / (d : ℝ)) • ∑ j, a j * (a j + (1 / (d : ℝ)) • s) *
                star (a j + (1 / (d : ℝ)) • s) * star (a j) -
              (4 / (d : ℝ) ^ 3) • ∑ j, a j * s * star s * star (a j)) ∧
          (∑ k, (star (b k) * b k) * (star (b k) * b k) ≤
            (((d : ℝ) - 6) / (d : ℝ)) • ∑ j, (star (a j) * a j) * (star (a j) * a j) +
              (1 / (d : ℝ) ^ 2) • ((∑ j, star (a j) * a j) * (∑ j, star (a j) * a j)) +
              (1 / (d : ℝ) ^ 2) • (star (∑ j, a j * a j - (1 / (d : ℝ)) • (s * s)) *
                (∑ j, a j * a j - (1 / (d : ℝ)) • (s * s))) +
              (2 / (d : ℝ)) • ∑ j, star (a j) * star (a j + (1 / (d : ℝ)) • s) *
                (a j + (1 / (d : ℝ)) • s) * a j -
              (4 / (d : ℝ) ^ 3) • ∑ j, star (a j) * star s * s * a j) := by rfl

/-- Over a unital C\*-algebra and for `2 ≤ d`, `NonUnitalCStarKushelTyaglovConjectureAt A d` agrees
with `CStarKushelTyaglovConjectureAt A d`. -/
@[simp]
theorem nonUnitalCStarKushelTyaglovConjectureAt_iff_cstar (A : Type*) [CStarAlgebra A]
    [PartialOrder A] {d : ℕ} (hd : 2 ≤ d) :
    NonUnitalCStarKushelTyaglovConjectureAt A d ↔ CStarKushelTyaglovConjectureAt A d := by
  simp [NonUnitalCStarKushelTyaglovConjectureAt, CStarKushelTyaglovConjectureAt,
    cstarKushelTyaglovRightRHS_def, cstarKushelTyaglovLeftRHS_def,
    isNonUnitalDerivFactorization_iff_cstar hd, sq]

/-- Universe-quantified C\*-algebraic Kushel–Tyaglov conjecture across all (possibly non-unital)
C\*-algebras `A : Type u` and degrees `d ≥ 2`. -/
def NonUnitalCStarKushelTyaglovConjecture : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
    2 ≤ d → NonUnitalCStarKushelTyaglovConjectureAt A d

/-- Unfolding characterization for `NonUnitalCStarKushelTyaglovConjecture`. -/
theorem nonUnitalCStarKushelTyaglovConjecture_def :
    NonUnitalCStarKushelTyaglovConjecture.{u} ↔
      ∀ (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (d : ℕ),
        2 ≤ d → NonUnitalCStarKushelTyaglovConjectureAt A d := by rfl

end Conjectures

/-! ### Degree-2 positive theorems (unital and non-unital C*-algebras) -/

section DegreeTwoPositive

/-- For degree-2 polynomials over any unital C\*-algebra, both left and right sides of the
Schoenberg inequalities are identically equal. -/
theorem cstarSchoenberg_degree_two_eq {A : Type*} [CStarAlgebra A]
    (a : Fin 2 → A) (b : Fin 1 → A) (h : IsCStarDerivFactorization a b) :
    (∑ k, b k * star (b k) =
        (1 / ((2 : ℕ) : ℝ) ^ 2) • ((∑ j, a j) * star (∑ j, a j)) +
          ((((2 : ℕ) : ℝ) - 2) / ((2 : ℕ) : ℝ)) • ∑ j, a j * star (a j)) ∧
      (∑ k, star (b k) * b k =
        (1 / ((2 : ℕ) : ℝ) ^ 2) • (star (∑ j, a j) * (∑ j, a j)) +
          ((((2 : ℕ) : ℝ) - 2) / ((2 : ℕ) : ℝ)) • ∑ j, star (a j) * a j) := by
  have hb : b 0 = (2 : ℝ)⁻¹ • (a 0 + a 1) := (isCStarDerivFactorization_two_iff a b).mp h
  have hzero : ((((2 : ℕ) : ℝ) - 2) / ((2 : ℕ) : ℝ)) = 0 := by norm_num
  have hquarter : ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) = 1 / ((2 : ℕ) : ℝ) ^ 2 := by norm_num
  constructor <;>
    rw [Fin.sum_univ_one, Fin.sum_univ_two, hb, hzero, zero_smul, add_zero, star_smul, star_trivial,
      smul_mul_smul_comm, hquarter]

/-- The C\*-algebraic Schoenberg conjecture holds at degree `2` for every partially ordered unital
C\*-algebra. -/
theorem cstarSchoenbergConjectureAt_two (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    CStarSchoenbergConjectureAt A 2 := fun a b h ↦
  ⟨(cstarSchoenberg_degree_two_eq a b h).1.le, (cstarSchoenberg_degree_two_eq a b h).2.le⟩

/-- Exact degree-2 Schoenberg identity on any non-unital C\*-algebra. -/
theorem cstarSchoenberg_nonUnital_degree_two_eq {A : Type*} [NonUnitalCStarAlgebra A]
    (a₀ a₁ b₀ : A) (h : ∀ z : A, (z - a₁) + (z - a₀) = (2 : ℝ) • (z - b₀)) :
    (b₀ * star b₀ = (1 / 4 : ℝ) • ((a₀ + a₁) * star (a₀ + a₁))) ∧
      (star b₀ * b₀ = (1 / 4 : ℝ) • (star (a₀ + a₁) * (a₀ + a₁))) := by
  have hb₀ := nonUnital_deriv_root_eq a₀ a₁ b₀ h
  have hquarter : ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹) = (1 / 4 : ℝ) := by norm_num
  constructor <;> rw [hb₀, star_smul, star_trivial, smul_mul_smul_comm, hquarter]

/-- Non-unital C\*-algebra generalization of the degree-2 Schoenberg inequality, immediate from the
exact algebraic identity `cstarSchoenberg_nonUnital_degree_two_eq` in any partially ordered
non-unital C\*-algebra. -/
theorem cstarSchoenberg_nonUnital_degree_two {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] (a₀ a₁ b₀ : A)
    (h : ∀ z : A, (z - a₁) + (z - a₀) = (2 : ℝ) • (z - b₀)) :
    (b₀ * star b₀ ≤ (1 / 4 : ℝ) • ((a₀ + a₁) * star (a₀ + a₁))) ∧
      (star b₀ * b₀ ≤ (1 / 4 : ℝ) • (star (a₀ + a₁) * (a₀ + a₁))) :=
  ⟨(cstarSchoenberg_nonUnital_degree_two_eq a₀ a₁ b₀ h).1.le,
    (cstarSchoenberg_nonUnital_degree_two_eq a₀ a₁ b₀ h).2.le⟩

/-- The C\*-algebraic Schoenberg conjecture holds at degree `2` for every partially ordered
(possibly non-unital) C\*-algebra. -/
theorem nonUnitalCStarSchoenbergConjectureAt_two (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] :
    NonUnitalCStarSchoenbergConjectureAt A 2 := by
  intro a b h
  have h2 : ∀ z : A, (z - a 1) + (z - a 0) = (2 : ℝ) • (z - b 0) := fun z ↦ by
    have hz := h z
    rw [nonUnitalPolyDeriv_two, nonUnitalPoly_one, two_nsmul] at hz
    rw [hz, ← one_add_one_eq_two, add_smul, one_smul]
  have hle := cstarSchoenberg_nonUnital_degree_two (a 0) (a 1) (b 0) h2
  have hzero : ((((2 : ℕ) : ℝ) - 2) / ((2 : ℕ) : ℝ)) = 0 := by norm_num
  have hquarter : (1 / ((2 : ℕ) : ℝ) ^ 2) = (1 / 4 : ℝ) := by norm_num
  rw [Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two, hzero, zero_smul,
    zero_smul, add_zero, add_zero, hquarter]
  exact hle

/-- At degree `2` under the centering hypothesis `∑ j, a j = 0`, both sides of both inequalities in
the non-unital C\*-algebraic de Bruin–Sharma conjecture vanish identically. -/
theorem cstarDeBruinSharma_nonUnital_degree_two_eq_zero {A : Type*} [NonUnitalCStarAlgebra A]
    (a : Fin 2 → A) (b : Fin 1 → A) (h : IsNonUnitalDerivFactorization a b)
    (hsum : ∑ j, a j = 0) :
    ∑ k, (b k * star (b k)) * (b k * star (b k)) = 0 ∧
      (2 / ((2 : ℕ) : ℝ) ^ 2) • ((∑ j, a j * star (a j)) * (∑ j, a j * star (a j))) +
        ((((2 : ℕ) : ℝ) - 4) / ((2 : ℕ) : ℝ)) •
          ∑ j, (a j * star (a j)) * (a j * star (a j)) = 0 ∧
      ∑ k, (star (b k) * b k) * (star (b k) * b k) = 0 ∧
      (2 / ((2 : ℕ) : ℝ) ^ 2) • ((∑ j, star (a j) * a j) * (∑ j, star (a j) * a j)) +
        ((((2 : ℕ) : ℝ) - 4) / ((2 : ℕ) : ℝ)) •
          ∑ j, (star (a j) * a j) * (star (a j) * a j) = 0 := by
  rw [Fin.sum_univ_two] at hsum
  have hb : b 0 = 0 := by rw [(isNonUnitalDerivFactorization_two_iff a b).mp h, hsum, smul_zero]
  have ha₁ : a 1 = -a 0 := eq_neg_of_add_eq_zero_right hsum
  have hcancel : ∀ x : A,
      (2 / ((2 : ℕ) : ℝ) ^ 2) • ((x + x) * (x + x)) +
        ((((2 : ℕ) : ℝ) - 4) / ((2 : ℕ) : ℝ)) • (x * x + x * x) = 0 := fun x ↦ by
    have hxx : (x + x) * (x + x) = (4 : ℝ) • (x * x) := by
      have h4 : (4 : ℝ) = 1 + 1 + 1 + 1 := by norm_num
      rw [add_mul, mul_add, h4, add_smul, add_smul, add_smul, one_smul]
      abel
    have hx2 : x * x + x * x = (2 : ℝ) • (x * x) := by
      have h2 : (2 : ℝ) = 1 + 1 := by norm_num
      rw [h2, add_smul, one_smul]
    rw [hxx, hx2, ← mul_smul, ← mul_smul, ← add_smul]
    norm_num
  refine ⟨by simp [hb], ?_, by simp [hb], ?_⟩
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, ha₁, star_neg, neg_mul_neg]
    exact hcancel (a 0 * star (a 0))
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, ha₁, star_neg, neg_mul_neg]
    exact hcancel (star (a 0) * a 0)

/-- The C\*-algebraic de Bruin–Sharma conjecture holds at degree `2` for every partially ordered
(possibly non-unital) C\*-algebra. -/
theorem nonUnitalCStarDeBruinSharmaConjectureAt_two (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] :
    NonUnitalCStarDeBruinSharmaConjectureAt A 2 := by
  intro a b h hsum
  rcases cstarDeBruinSharma_nonUnital_degree_two_eq_zero a b h hsum with ⟨hl₁, hr₁, hl₂, hr₂⟩
  exact ⟨by rw [hl₁, hr₁], by rw [hl₂, hr₂]⟩

/-- At degree `2` under the centering hypothesis `∑ j, a j = 0`, both sides of both inequalities in
the C\*-algebraic de Bruin–Sharma conjecture vanish identically. -/
theorem cstarDeBruinSharma_degree_two_eq_zero {A : Type*} [CStarAlgebra A]
    (a : Fin 2 → A) (b : Fin 1 → A) (h : IsCStarDerivFactorization a b) (hsum : ∑ j, a j = 0) :
    ∑ k, (b k * star (b k)) ^ 2 = 0 ∧
      (2 / ((2 : ℕ) : ℝ) ^ 2) • (∑ j, a j * star (a j)) ^ 2 +
        ((((2 : ℕ) : ℝ) - 4) / ((2 : ℕ) : ℝ)) • ∑ j, (a j * star (a j)) ^ 2 = 0 ∧
      ∑ k, (star (b k) * b k) ^ 2 = 0 ∧
      (2 / ((2 : ℕ) : ℝ) ^ 2) • (∑ j, star (a j) * a j) ^ 2 +
        ((((2 : ℕ) : ℝ) - 4) / ((2 : ℕ) : ℝ)) • ∑ j, (star (a j) * a j) ^ 2 = 0 := by
  have hnu : IsNonUnitalDerivFactorization a b :=
    (isNonUnitalDerivFactorization_iff_cstar le_rfl a b).mpr h
  simpa only [sq] using cstarDeBruinSharma_nonUnital_degree_two_eq_zero a b hnu hsum

/-- The C\*-algebraic de Bruin–Sharma conjecture holds at degree `2` for every partially ordered
unital C\*-algebra. -/
theorem cstarDeBruinSharmaConjectureAt_two (A : Type*) [CStarAlgebra A] [PartialOrder A] :
    CStarDeBruinSharmaConjectureAt A 2 := by
  intro a b h hsum
  rcases cstarDeBruinSharma_degree_two_eq_zero a b h hsum with ⟨hl₁, hr₁, hl₂, hr₂⟩
  exact ⟨by rw [hl₁, hr₁], by rw [hl₂, hr₂]⟩

end DegreeTwoPositive

/-! ### Noncommutative matrix counterexamples on `CStarMatrix (Fin 2) (Fin 2) ℂ` -/

section MatrixCounterexamples

/-- Diagonal entry monotonicity for the spectral/positive-semidefinite order on
`CStarMatrix n n ℂ`. -/
private lemma diag_re_le_of_le {n : Type*} [Fintype n]
    {X Y : CStarMatrix n n ℂ} (h : X ≤ Y) (i : n) :
    (X i i).re ≤ (Y i i).re := by
  classical
  have hpsd : (CStarMatrix.ofMatrix.symm (Y - X)).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have hdot := hpsd.re_dotProduct_nonneg (Pi.single i (1 : ℂ))
  simpa [Matrix.mulVec_single] using hdot

private lemma real_smul_eq_complex_smul {A : Type*} [NonUnitalCStarAlgebra A] (r : ℝ) (x : A) :
    r • x = (r : ℂ) • x := by
  rw [← smul_one_smul ℂ r x, Complex.real_smul, mul_one]

private lemma map_real_smul_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (r : ℝ) (x : A) : e (r • x) = r • e x := by
  rw [← smul_one_smul ℂ r x, map_smul, smul_one_smul]

/-- Universe-lifted star-algebra equivalence from `CStarMatrix (Fin 2) (Fin 2) ℂ` to
`CStarMatrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ`. -/
private abbrev uliftCStarMatrixEquiv :
    CStarMatrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ]
      CStarMatrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ :=
  CStarMatrix.reindexₐ ℂ ℂ Equiv.ulift.symm

/-- Noncommutative degree-3 derivative factorization criterion in any ring: if
`2 • a₀ + a₁ = 3 • b₀`, `a₁ + 2 • a₂ = 3 • b₁`, and
`a₁ * a₂ + a₀ * a₂ + a₀ * a₁ = 3 • (b₀ * b₁)`, then `IsCStarDerivFactorization ![a₀, a₁, a₂]
![b₀, b₁]`. -/
private lemma isCStarDerivFactorization_three_of_coeffs {R : Type*} [Ring R]
    {a₀ a₁ a₂ b₀ b₁ : R} (h₁ : (2 : ℕ) • a₀ + a₁ = (3 : ℕ) • b₀)
    (h₂ : a₁ + (2 : ℕ) • a₂ = (3 : ℕ) • b₁)
    (h₃ : a₁ * a₂ + a₀ * a₂ + a₀ * a₁ = (3 : ℕ) • (b₀ * b₁)) :
    IsCStarDerivFactorization ![a₀, a₁, a₂] ![b₀, b₁] := by
  intro z
  change cstarPolyDeriv ![a₀, a₁, a₂] z = ((3 : ℕ) : R) * cstarPoly ![b₀, b₁] z
  rw [cstarPolyDeriv_three, cstarPoly_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have h3nsmul : ∀ x : R, (3 : ℕ) • x = x + x + x := fun x ↦ by
    rw [succ_nsmul, two_nsmul, add_assoc]
  rw [two_nsmul, h3nsmul] at h₁ h₂
  rw [h3nsmul] at h₃
  have hcast3 : ((3 : ℕ) : R) = 1 + 1 + 1 := by norm_num
  rw [hcast3]
  have lhs_eq :
      (z - a₁) * (z - a₂) + (z - a₀) * (z - a₂) + (z - a₀) * (z - a₁) =
        (1 + 1 + 1) * (z * z) - (a₀ + a₀ + a₁) * z - z * (a₁ + (a₂ + a₂)) +
          (a₁ * a₂ + a₀ * a₂ + a₀ * a₁) := by noncomm_ring
  have rhs_eq :
      (1 + 1 + 1 : R) * ((z - b₀) * (z - b₁)) =
        (1 + 1 + 1) * (z * z) - (b₀ + b₀ + b₀) * z - z * (b₁ + b₁ + b₁) +
          (b₀ * b₁ + b₀ * b₁ + b₀ * b₁) := by noncomm_ring
  rw [lhs_eq, rhs_eq, h₁, h₂, h₃]

private def nilpotentM2 : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of ![![(0 : ℂ), 1], ![0, 0]])

private lemma nilpotentM2_derivFactorization :
    IsCStarDerivFactorization ![nilpotentM2, nilpotentM2] ![nilpotentM2] := by
  rw [isCStarDerivFactorization_two_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hNN : nilpotentM2 + nilpotentM2 = (2 : ℝ) • nilpotentM2 := by
    have h2 : (2 : ℝ) = 1 + 1 := by norm_num
    rw [h2, add_smul, one_smul]
  calc
    nilpotentM2 = ((2 : ℝ)⁻¹ * 2) • nilpotentM2 := by norm_num
    _ = (2 : ℝ)⁻¹ • (2 : ℝ) • nilpotentM2 := mul_smul (2 : ℝ)⁻¹ (2 : ℝ) nilpotentM2
    _ = (2 : ℝ)⁻¹ • (nilpotentM2 + nilpotentM2) := by rw [hNN]

private lemma cstarKushelTyaglovRightRHS_nilpotentM2 :
    cstarKushelTyaglovRightRHS (d := 2) ![nilpotentM2, nilpotentM2] =
      (-3 : ℝ) • (nilpotentM2 * star nilpotentM2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cstarKushelTyaglovRightRHS_def, sq, nilpotentM2, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, Fin.sum_univ_two, real_smul_eq_complex_smul]; norm_num

private lemma cstarKushelTyaglovPrintedRightRHS_nilpotentM2 :
    cstarKushelTyaglovPrintedRightRHS (d := 2) ![nilpotentM2, nilpotentM2] =
      (-3 : ℝ) • (nilpotentM2 * star nilpotentM2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cstarKushelTyaglovPrintedRightRHS_def, sq, nilpotentM2, CStarMatrix.mul_apply,
      CStarMatrix.star_apply, Fin.sum_univ_two, real_smul_eq_complex_smul]; norm_num

/-- The C\*-algebraic Kushel–Tyaglov conjecture (with the repaired `1 / d` inner coefficient) fails
at `d = 2` on `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem not_cstarKushelTyaglovConjectureAt_cstarMatrix_fin_two_two :
    ¬ CStarKushelTyaglovConjectureAt (CStarMatrix (Fin 2) (Fin 2) ℂ) 2 := by
  intro hconj
  have hle := (hconj ![nilpotentM2, nilpotentM2] ![nilpotentM2] nilpotentM2_derivFactorization).1
  have hdiag := diag_re_le_of_le hle 0
  rw [cstarKushelTyaglovRightRHS_nilpotentM2] at hdiag
  simp [sq, nilpotentM2, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two] at hdiag
  linarith

/-- The printed variant of the C\*-algebraic Kushel–Tyaglov conjecture (with `1 / d ^ 2` in the
third term) also fails at `d = 2` on `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem not_cstarKushelTyaglovConjecturePrintedAt_cstarMatrix_fin_two_two :
    ¬ CStarKushelTyaglovConjecturePrintedAt (CStarMatrix (Fin 2) (Fin 2) ℂ) 2 := by
  intro hconj
  have hle := (hconj ![nilpotentM2, nilpotentM2] ![nilpotentM2] nilpotentM2_derivFactorization).1
  have hdiag := diag_re_le_of_le hle 0
  rw [cstarKushelTyaglovPrintedRightRHS_nilpotentM2] at hdiag
  simp [sq, nilpotentM2, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two] at hdiag
  linarith

/-- Star-algebra equivalences preserve `CStarSchoenbergConjectureAt`. -/
private lemma cstarSchoenbergConjectureAt_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) {d : ℕ} (hB : CStarSchoenbergConjectureAt B d) :
    CStarSchoenbergConjectureAt A d := by
  intro a b hfac
  have hU := hB (e ∘ a) (e ∘ b) (hfac.map e e.surjective)
  constructor <;> rw [← map_le_map_iff e]
  · simpa only [map_add, map_real_smul_starAlgEquiv, map_sum, map_mul, map_star,
      Function.comp_apply] using hU.1
  · simpa only [map_add, map_real_smul_starAlgEquiv, map_sum, map_mul, map_star,
      Function.comp_apply] using hU.2

/-- Star-algebra equivalences preserve `CStarDeBruinSharmaConjectureAt`. -/
private lemma cstarDeBruinSharmaConjectureAt_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) {d : ℕ} (hB : CStarDeBruinSharmaConjectureAt B d) :
    CStarDeBruinSharmaConjectureAt A d := by
  intro a b hfac hsum
  have hsumB : ∑ j, (e ∘ a) j = 0 := by
    simp only [Function.comp_apply, ← map_sum, hsum, map_zero]
  have hU := hB (e ∘ a) (e ∘ b) (hfac.map e e.surjective) hsumB
  constructor <;> rw [← map_le_map_iff e]
  · simpa only [map_add, map_real_smul_starAlgEquiv, map_sum, map_pow, map_mul, map_star,
      Function.comp_apply] using hU.1
  · simpa only [map_add, map_real_smul_starAlgEquiv, map_sum, map_pow, map_mul, map_star,
      Function.comp_apply] using hU.2

/-- Star-algebra equivalences preserve `CStarKushelTyaglovConjectureAt`. -/
private lemma cstarKushelTyaglovConjectureAt_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) {d : ℕ} (hB : CStarKushelTyaglovConjectureAt B d) :
    CStarKushelTyaglovConjectureAt A d := by
  intro a b hfac
  have hU := hB (e ∘ a) (e ∘ b) (hfac.map e e.surjective)
  constructor <;> rw [← map_le_map_iff e]
  · simpa only [cstarKushelTyaglovRightRHS_def, map_sub, map_add, map_real_smul_starAlgEquiv,
      map_sum, map_pow, map_mul, map_star, Function.comp_apply] using hU.1
  · simpa only [cstarKushelTyaglovLeftRHS_def, map_sub, map_add, map_real_smul_starAlgEquiv,
      map_sum, map_pow, map_mul, map_star, Function.comp_apply] using hU.2

/-- Star-algebra equivalences preserve `CStarKushelTyaglovConjecturePrintedAt`. -/
private lemma cstarKushelTyaglovConjecturePrintedAt_of_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) {d : ℕ} (hB : CStarKushelTyaglovConjecturePrintedAt B d) :
    CStarKushelTyaglovConjecturePrintedAt A d := by
  intro a b hfac
  have hU := hB (e ∘ a) (e ∘ b) (hfac.map e e.surjective)
  constructor <;> rw [← map_le_map_iff e]
  · simpa only [cstarKushelTyaglovPrintedRightRHS_def, map_sub, map_add, map_real_smul_starAlgEquiv,
      map_sum, map_pow, map_mul, map_star, Function.comp_apply] using hU.1
  · simpa only [cstarKushelTyaglovPrintedLeftRHS_def, map_sub, map_add, map_real_smul_starAlgEquiv,
      map_sum, map_pow, map_mul, map_star, Function.comp_apply] using hU.2

/-- The universe-quantified C\*-algebraic Kushel–Tyaglov conjecture is false. -/
theorem not_cstarKushelTyaglovConjecture : ¬ CStarKushelTyaglovConjecture.{u} := fun hconj ↦
  not_cstarKushelTyaglovConjectureAt_cstarMatrix_fin_two_two <|
    cstarKushelTyaglovConjectureAt_of_starAlgEquiv uliftCStarMatrixEquiv.{u}
      (hconj (CStarMatrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ) 2 le_rfl)

/-- The universe-quantified non-unital C\*-algebraic Kushel–Tyaglov conjecture is false. -/
theorem not_nonUnitalCStarKushelTyaglovConjecture :
    ¬ NonUnitalCStarKushelTyaglovConjecture.{u} := fun hconj ↦
  not_cstarKushelTyaglovConjecture.{u} fun A _ _ _ d hd ↦
    (nonUnitalCStarKushelTyaglovConjectureAt_iff_cstar A hd).mp (hconj A d hd)

/-- The universe-quantified printed variant of the C\*-algebraic Kushel–Tyaglov conjecture is also
false. -/
theorem not_cstarKushelTyaglovConjecturePrinted :
    ¬ CStarKushelTyaglovConjecturePrinted.{u} := fun hconj ↦
  not_cstarKushelTyaglovConjecturePrintedAt_cstarMatrix_fin_two_two <|
    cstarKushelTyaglovConjecturePrintedAt_of_starAlgEquiv uliftCStarMatrixEquiv.{u}
      (hconj (CStarMatrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ) 2 le_rfl)

/-- The C\*-algebraic Schoenberg conjecture fails at `d = 3` on `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem not_cstarSchoenbergConjectureAt_cstarMatrix_fin_two_three :
    ¬ CStarSchoenbergConjectureAt (CStarMatrix (Fin 2) (Fin 2) ℂ) 3 := by
  intro hconj
  let a₀ := CStarMatrix.ofMatrix (Matrix.of ![![(2 : ℂ), 0], ![3, -1]])
  let a₁ := CStarMatrix.ofMatrix (Matrix.of ![![(-1 : ℂ), 0], ![0, -1]])
  let a₂ := CStarMatrix.ofMatrix (Matrix.of ![![(-1 : ℂ), 0], ![-3, 2]])
  let b₀ := CStarMatrix.ofMatrix (Matrix.of ![![(1 : ℂ), 0], ![2, -1]])
  let b₁ := CStarMatrix.ofMatrix (Matrix.of ![![(-1 : ℂ), 0], ![-2, 1]])
  have hfac : IsCStarDerivFactorization ![a₀, a₁, a₂] ![b₀, b₁] := by
    refine isCStarDerivFactorization_three_of_coeffs ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a₀, a₁, b₀] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a₁, a₂, b₁] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [a₀, a₁, a₂, b₀, b₁, CStarMatrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hle := (hconj ![a₀, a₁, a₂] ![b₀, b₁] hfac).1
  rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three] at hle
  have hdiag := diag_re_le_of_le hle 1
  simp [a₀, a₁, a₂, b₀, b₁, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two,
    real_smul_eq_complex_smul] at hdiag
  norm_num at hdiag

/-- The universe-quantified C\*-algebraic Schoenberg conjecture is false. -/
theorem not_cstarSchoenbergConjecture : ¬ CStarSchoenbergConjecture.{u} := fun hconj ↦
  not_cstarSchoenbergConjectureAt_cstarMatrix_fin_two_three <|
    cstarSchoenbergConjectureAt_of_starAlgEquiv uliftCStarMatrixEquiv.{u}
      (hconj (CStarMatrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ) 3 (by decide))

/-- The universe-quantified non-unital C\*-algebraic Schoenberg conjecture is false. -/
theorem not_nonUnitalCStarSchoenbergConjecture :
    ¬ NonUnitalCStarSchoenbergConjecture.{u} := fun hconj ↦
  not_cstarSchoenbergConjecture.{u} fun A _ _ _ d hd ↦
    (nonUnitalCStarSchoenbergConjectureAt_iff_cstar A hd).mp (hconj A d hd)

/-- The C\*-algebraic de Bruin–Sharma conjecture fails at `d = 3` on
`CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
theorem not_cstarDeBruinSharmaConjectureAt_cstarMatrix_fin_two_three :
    ¬ CStarDeBruinSharmaConjectureAt (CStarMatrix (Fin 2) (Fin 2) ℂ) 3 := by
  intro hconj
  let a₀ := CStarMatrix.ofMatrix (Matrix.of ![![(2 : ℂ), 0], ![1, -1]])
  let a₁ := CStarMatrix.ofMatrix (Matrix.of ![![(-1 : ℂ), 0], ![-2, -1]])
  let a₂ := CStarMatrix.ofMatrix (Matrix.of ![![(-1 : ℂ), 0], ![1, 2]])
  let b₀ := CStarMatrix.ofMatrix (Matrix.of ![![(1 : ℂ), 0], ![0, -1]])
  let b₁ := CStarMatrix.ofMatrix (Matrix.of ![![(-1 : ℂ), 0], ![0, 1]])
  have hsum : ∑ j : Fin 3, ![a₀, a₁, a₂] j = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [a₀, a₁, a₂, Fin.sum_univ_three] <;> norm_num
  have hfac : IsCStarDerivFactorization ![a₀, a₁, a₂] ![b₀, b₁] := by
    refine isCStarDerivFactorization_three_of_coeffs ?_ ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a₀, a₁, b₀] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;> simp [a₁, a₂, b₁] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [a₀, a₁, a₂, b₀, b₁, CStarMatrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hle := (hconj ![a₀, a₁, a₂] ![b₀, b₁] hfac hsum).1
  rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three] at hle
  have hdiag := diag_re_le_of_le hle 0
  simp [sq, a₀, a₁, a₂, b₀, b₁, CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two,
    real_smul_eq_complex_smul] at hdiag
  norm_num at hdiag

/-- The universe-quantified C\*-algebraic de Bruin–Sharma conjecture is false. -/
theorem not_cstarDeBruinSharmaConjecture : ¬ CStarDeBruinSharmaConjecture.{u} := fun hconj ↦
  not_cstarDeBruinSharmaConjectureAt_cstarMatrix_fin_two_three <|
    cstarDeBruinSharmaConjectureAt_of_starAlgEquiv uliftCStarMatrixEquiv.{u}
      (hconj (CStarMatrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℂ) 3 (by decide))

/-- The universe-quantified non-unital C\*-algebraic de Bruin–Sharma conjecture is false. -/
theorem not_nonUnitalCStarDeBruinSharmaConjecture :
    ¬ NonUnitalCStarDeBruinSharmaConjecture.{u} := fun hconj ↦
  not_cstarDeBruinSharmaConjecture.{u} fun A _ _ _ d hd ↦
    (nonUnitalCStarDeBruinSharmaConjectureAt_iff_cstar A hd).mp (hconj A d hd)

end MatrixCounterexamples
end Papers.arxiv_2206_06653
