module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simion Breaz, Cristian Rafiliu,
   "Decompositions of matrices by using commutators", arXiv:2209.03195 (v1),
   https://arxiv.org/abs/2209.03195. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Tactic.NoncommRing

/-!
# Ring Commutators and Triangular Decompositions of `3 × 3` Matrices

This module develops the ring-theoretic commutator predicates
(`Papers.arxiv_2209_03195.IsCommutator` and `Papers.arxiv_2209_03195.IsSumOfCommutators`) and
formalizes the preparatory `3 × 3` matrix decomposition theory over arbitrary unital associative
(not necessarily commutative) rings from Simion Breaz and Cristian Rafiliu, *Decompositions of
matrices by using commutators* (`arXiv:2209.03195v1`).

Over an arbitrary `[Ring R]`, we construct the invertible anti-diagonal shear matrix unit
`Papers.arxiv_2209_03195.antiDiagShearUnit x` for any `x : R`, characterize solvability of the
`3`-equation linear commutator system in terms of
`Papers.arxiv_2209_03195.IsCommutator (a + b + c)`, realize prescribed diagonal triples
`(a, b, c)` on conjugates of upper triangular `3 × 3` matrices with diagonal `(s, t, u)` whenever
`a + b + c - (s + t + u)` is a commutator, and decompose any `3 × 3` matrix into a sum of a
conjugated upper triangular matrix, an upper triangular matrix, and a lower triangular matrix, each
annihilated by its corresponding factored monic cubic polynomial.

## Main declarations

- `Papers.arxiv_2209_03195.IsCommutator`: predicate that `a : R` has the form `x * y - y * x` for
  some `x, y : R`.
- `Papers.arxiv_2209_03195.IsSumOfCommutators`: predicate that `a : R` is a sum of `k`
  commutators in `R`.
- `Papers.arxiv_2209_03195.exists_mul_add_eq_iff_isCommutator`: solvability characterization of
  the `3`-equation commutator system `x * q + r = a`, `p - q - r = b`, `-p + q - q * x = c`.
- `Papers.arxiv_2209_03195.upperTri3`, `Papers.arxiv_2209_03195.lowerTri3`,
  `Papers.arxiv_2209_03195.antiDiagShearUnit`: explicit `3 × 3` upper and lower triangular
  matrices and the invertible anti-diagonal shear matrix unit `U(x)` together with diagonal/entry
  evaluation of `U(x) * upperTri3 s t u p q r * U(x)⁻¹`.
- `Papers.arxiv_2209_03195.exists_isUpperTriangular_conj_diag_eq`: existence of an invertible
  `3 × 3` matrix `U` and upper triangular `T` with `T.diag = ![s, t, u]` and
  `(U * T * U⁻¹).diag = ![a, b, c]` when `a + b + c - (s + t + u)` is a commutator.
- `Papers.arxiv_2209_03195.sub_scalar_cubic_eq_zero_of_isUpperTriangular`,
  `Papers.arxiv_2209_03195.sub_scalar_cubic_eq_zero_of_isLowerTriangular`,
  `Papers.arxiv_2209_03195.conj_units_sub_scalar_cubic_eq_zero_of_isUpperTriangular`:
  non-commutative factored cubic annihilation of upper triangular, lower triangular, and
  central-root conjugated upper triangular `3 × 3` matrices.
- `Papers.arxiv_2209_03195.exists_triangular_add_decomp_of_trace`,
  `Papers.arxiv_2209_03195.exists_triangular_add_decomp_of_diag`: three-term
  triangular-conjugate plus upper-triangular plus lower-triangular decomposition of a `3 × 3`
  matrix under the trace commutator condition.
- `Papers.arxiv_2209_03195.exists_cubic_annihilated_sum_of_trace`,
  `Papers.arxiv_2209_03195.exists_cubic_annihilated_sum_of_diag`,
  `Papers.arxiv_2209_03195.exists_aeval_cubic_eq_zero_sum_of_trace`,
  `Papers.arxiv_2209_03195.exists_aeval_cubic_eq_zero_sum_of_diag`: three-term factored-cubic and
  central `Polynomial.aeval` decompositions of `3 × 3` matrices.
- `Papers.arxiv_2209_03195.isCommutator_single_zero_one_int`,
  `Papers.arxiv_2209_03195.not_isCommutator_one_fin_two_rat`,
  `Papers.arxiv_2209_03195.exists_noncomm_witness_cubic_annihilated_sum`: non-commutative
  benchmark and joint hypothesis satisfiability witnesses over `2 × 2` integer and rational
  matrix rings.

## Source correspondence

- `main.tex`:
  - Section 1 (line 204 & line 358): `Papers.arxiv_2209_03195.IsCommutator`,
    `Papers.arxiv_2209_03195.IsSumOfCommutators`.
  - Section 2:
    - `\label{lema-baza}`: `Papers.arxiv_2209_03195.exists_mul_add_eq_iff_isCommutator`.
    - `\label{lemma-matrici}`: `Papers.arxiv_2209_03195.antiDiagShearUnit`,
      `Papers.arxiv_2209_03195.upperTri3`,
      `Papers.arxiv_2209_03195.conj_antiDiagShearUnit_upperTri3_diag`,
      `Papers.arxiv_2209_03195.exists_isUpperTriangular_conj_diag_eq`.
    - `\label{cor-de-appl}`: `Papers.arxiv_2209_03195.exists_triangular_add_decomp_of_trace`,
      `Papers.arxiv_2209_03195.exists_triangular_add_decomp_of_diag`,
      `Papers.arxiv_2209_03195.sub_scalar_cubic_eq_zero_of_isUpperTriangular`,
      `Papers.arxiv_2209_03195.sub_scalar_cubic_eq_zero_of_isLowerTriangular`,
      `Papers.arxiv_2209_03195.conj_units_sub_scalar_cubic_eq_zero_of_isUpperTriangular`,
      `Papers.arxiv_2209_03195.exists_cubic_annihilated_sum_of_trace`,
      `Papers.arxiv_2209_03195.exists_cubic_annihilated_sum_of_diag`,
      `Papers.arxiv_2209_03195.exists_aeval_cubic_eq_zero_sum_of_trace`,
      `Papers.arxiv_2209_03195.exists_aeval_cubic_eq_zero_sum_of_diag`.

## Formalization Notes

None in Sections 1–2.
-/

public section

namespace Papers.arxiv_2209_03195

/-! ### Commutators and sums of commutators in associative unital rings -/

section Commutator

variable {R S : Type*} [Ring R] [Ring S]

/-- An element `a` of a unital associative ring `R` is a commutator if `a = x * y - y * x` for some
`x, y : R`. -/
def IsCommutator (a : R) : Prop :=
  ∃ x y : R, a = x * y - y * x

theorem isCommutator_def (a : R) :
    IsCommutator a = ∃ x y : R, a = x * y - y * x := by
  rfl

@[simp, grind =]
theorem isCommutator_iff {a : R} :
    IsCommutator a ↔ ∃ x y : R, a = x * y - y * x :=
  Iff.rfl

/-- Zero is a commutator in every ring. -/
theorem IsCommutator.zero : IsCommutator (0 : R) :=
  ⟨0, 0, by simp⟩

/-- Negating a commutator reverses the order of the factors and yields a commutator. -/
theorem IsCommutator.neg {a : R} (h : IsCommutator a) : IsCommutator (-a) := by
  rcases h with ⟨x, y, rfl⟩
  exact ⟨y, x, by rw [neg_sub]⟩

theorem isCommutator_neg_iff {a : R} : IsCommutator (-a) ↔ IsCommutator a :=
  ⟨fun h ↦ neg_neg a ▸ h.neg, IsCommutator.neg⟩

/-- Ring homomorphisms send commutators to commutators. -/
theorem IsCommutator.map {a : R} (h : IsCommutator a) (f : R →+* S) :
    IsCommutator (f a) := by
  rcases h with ⟨x, y, rfl⟩
  exact ⟨f x, f y, by rw [map_sub, map_mul, map_mul]⟩

/-- Ring equivalences preserve and reflect commutators. -/
theorem isCommutator_equiv_iff (e : R ≃+* S) {a : R} :
    IsCommutator (e a) ↔ IsCommutator a :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

/-- Conjugating a commutator by a unit `u : Rˣ` yields a commutator. -/
theorem IsCommutator.conj_units {a : R} (h : IsCommutator a) (u : Rˣ) :
    IsCommutator ((u : R) * a * ↑u⁻¹) := by
  rcases h with ⟨x, y, rfl⟩
  refine ⟨(u : R) * x * ↑u⁻¹, (u : R) * y * ↑u⁻¹, ?_⟩
  have hu : (↑u⁻¹ : R) * (u : R) = 1 := Units.inv_mul u
  calc
    (u : R) * (x * y - y * x) * ↑u⁻¹
      = (u : R) * (x * y) * ↑u⁻¹ - (u : R) * (y * x) * ↑u⁻¹ := by noncomm_ring
    _ = (u : R) * x * ((↑u⁻¹ : R) * (u : R)) * y * ↑u⁻¹ -
          (u : R) * y * ((↑u⁻¹ : R) * (u : R)) * x * ↑u⁻¹ := by
        rw [hu]
        noncomm_ring
    _ = ((u : R) * x * ↑u⁻¹) * ((u : R) * y * ↑u⁻¹) -
          ((u : R) * y * ↑u⁻¹) * ((u : R) * x * ↑u⁻¹) := by noncomm_ring

/-- An element `a` of a unital associative ring `R` is a sum of `k` commutators if there exists a
tuple `c : Fin k → R` of commutators whose sum equals `a`. -/
def IsSumOfCommutators (k : ℕ) (a : R) : Prop :=
  ∃ c : Fin k → R, (∀ i, IsCommutator (c i)) ∧ a = ∑ i, c i

theorem isSumOfCommutators_def (k : ℕ) (a : R) :
    IsSumOfCommutators k a = (∃ c : Fin k → R, (∀ i, IsCommutator (c i)) ∧ a = ∑ i, c i) := by
  rfl

@[grind =]
theorem isSumOfCommutators_iff {k : ℕ} {a : R} :
    IsSumOfCommutators k a ↔ ∃ c : Fin k → R, (∀ i, IsCommutator (c i)) ∧ a = ∑ i, c i :=
  Iff.rfl

@[simp]
theorem isSumOfCommutators_zero_iff {a : R} :
    IsSumOfCommutators 0 a ↔ a = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩

@[simp]
theorem isSumOfCommutators_one_iff {a : R} :
    IsSumOfCommutators 1 a ↔ IsCommutator a := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc 0
  · intro ha
    exact ⟨fun _ ↦ a, fun _ ↦ ha, by simp⟩

theorem isSumOfCommutators_two_iff {a : R} :
    IsSumOfCommutators 2 a ↔
      ∃ c₁ c₂ : R, IsCommutator c₁ ∧ IsCommutator c₂ ∧ a = c₁ + c₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c 0, c 1, hc 0, hc 1, Fin.sum_univ_two c⟩
  · rintro ⟨c₁, c₂, hc₁, hc₂, rfl⟩
    exact ⟨![c₁, c₂], Fin.forall_fin_two.mpr ⟨hc₁, hc₂⟩, by simp [Fin.sum_univ_two]⟩

/-- Zero is a sum of `k` commutators for every `k : ℕ`. -/
theorem IsSumOfCommutators.zero (k : ℕ) : IsSumOfCommutators k (0 : R) :=
  ⟨0, fun _ ↦ IsCommutator.zero, by simp⟩

/-- Negating a sum of `k` commutators yields a sum of `k` commutators. -/
theorem IsSumOfCommutators.neg {k : ℕ} {a : R} (h : IsSumOfCommutators k a) :
    IsSumOfCommutators k (-a) := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨-c, fun i ↦ (hc i).neg, by simp [Finset.sum_neg_distrib]⟩

/-- Adding a sum of `k₁` commutators and a sum of `k₂` commutators gives a sum of `k₁ + k₂`
commutators. -/
theorem IsSumOfCommutators.add {k₁ k₂ : ℕ} {a b : R}
    (ha : IsSumOfCommutators k₁ a) (hb : IsSumOfCommutators k₂ b) :
    IsSumOfCommutators (k₁ + k₂) (a + b) := by
  rcases ha with ⟨c₁, hc₁, rfl⟩
  rcases hb with ⟨c₂, hc₂, rfl⟩
  refine ⟨Fin.addCases c₁ c₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · dsimp only
      rw [Fin.addCases_left]
      exact hc₁ j
    · dsimp only
      rw [Fin.addCases_right]
      exact hc₂ j
  · simp [Fin.sum_univ_add]

/-- Zero-padding raises the commutator count from `k` to any `m ≥ k`. -/
theorem IsSumOfCommutators.mono {k m : ℕ} {a : R}
    (h : IsSumOfCommutators k a) (hkm : k ≤ m) :
    IsSumOfCommutators m a := by
  have hsum := h.add (IsSumOfCommutators.zero (R := R) (m - k))
  rwa [add_zero, Nat.add_sub_of_le hkm] at hsum

/-- Ring homomorphisms preserve sums of `k` commutators. -/
theorem IsSumOfCommutators.map {k : ℕ} {a : R}
    (h : IsSumOfCommutators k a) (f : R →+* S) :
    IsSumOfCommutators k (f a) := by
  rcases h with ⟨c, hc, rfl⟩
  exact ⟨fun i ↦ f (c i), fun i ↦ (hc i).map f, map_sum f c Finset.univ⟩

/-- Ring equivalences preserve and reflect sums of `k` commutators. -/
theorem isSumOfCommutators_equiv_iff (e : R ≃+* S) {k : ℕ} {a : R} :
    IsSumOfCommutators k (e a) ↔ IsSumOfCommutators k a :=
  ⟨fun h ↦ by simpa using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

/-- Conjugating a sum of `k` commutators by a unit `u : Rˣ` yields a sum of `k` commutators. -/
theorem IsSumOfCommutators.conj_units {k : ℕ} {a : R}
    (h : IsSumOfCommutators k a) (u : Rˣ) :
    IsSumOfCommutators k ((u : R) * a * ↑u⁻¹) := by
  rcases h with ⟨c, hc, rfl⟩
  refine ⟨fun i ↦ (u : R) * c i * ↑u⁻¹, fun i ↦ (hc i).conj_units u, ?_⟩
  simp [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-! ### Solvability of the three-equation commutator system -/

/-- For elements `a, b, c` of a unital associative ring `R`, the system `x * q + r = a`,
`p - q - r = b`, `-p + q - q * x = c` has a solution `(x, p, q, r)` in `R` if and only if
`a + b + c` is a commutator in `R`. -/
theorem exists_mul_add_eq_iff_isCommutator (a b c : R) :
    (∃ x p q r : R, x * q + r = a ∧ p - q - r = b ∧ -p + q - q * x = c) ↔
      IsCommutator (a + b + c) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, p, q, r, rfl, rfl, rfl⟩
    exact ⟨x, q, by abel⟩
  · rintro ⟨x, q, hcomm⟩
    refine ⟨x, b + (a - x * q) + q, q, a - x * q, by abel, by abel, ?_⟩
    have hxq : x * q - q * x = a + b + c := hcomm.symm
    calc
      -(b + (a - x * q) + q) + q - q * x
        = -a - b + (x * q - q * x) := by abel
      _ = -a - b + (a + b + c) := by rw [hxq]
      _ = c := by abel

end Commutator

section CommRing

variable {C : Type*} [CommRing C]

/-- In a commutative ring, an element is a commutator if and only if it is zero. -/
theorem isCommutator_iff_eq_zero {a : C} : IsCommutator a ↔ a = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, rfl⟩
    rw [mul_comm, sub_self]
  · rintro rfl
    exact IsCommutator.zero

end CommRing

/-! ### Explicit `3 × 3` triangular matrices and the anti-diagonal shear unit -/

section TriangularConstructors

variable {R : Type*} [Zero R]

/-- Explicit `3 × 3` upper triangular matrix with diagonal `(s, t, u)` and superdiagonal entries
`p` at `(0, 1)`, `q` at `(0, 2)`, and `r` at `(1, 2)`. -/
def upperTri3 (s t u p q r : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => s | 0, 1 => p | 0, 2 => q
    | 1, 0 => 0 | 1, 1 => t | 1, 2 => r
    | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => u

theorem upperTri3_def (s t u p q r : R) :
    upperTri3 s t u p q r = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => s | 0, 1 => p | 0, 2 => q
      | 1, 0 => 0 | 1, 1 => t | 1, 2 => r
      | 2, 0 => 0 | 2, 1 => 0 | 2, 2 => u := by
  rfl

@[simp, grind =] theorem upperTri3_apply_zero_zero (s t u p q r : R) :
    upperTri3 s t u p q r 0 0 = s := by rfl
@[simp, grind =] theorem upperTri3_apply_zero_one (s t u p q r : R) :
    upperTri3 s t u p q r 0 1 = p := by rfl
@[simp, grind =] theorem upperTri3_apply_zero_two (s t u p q r : R) :
    upperTri3 s t u p q r 0 2 = q := by rfl
@[simp, grind =] theorem upperTri3_apply_one_zero (s t u p q r : R) :
    upperTri3 s t u p q r 1 0 = 0 := by rfl
@[simp, grind =] theorem upperTri3_apply_one_one (s t u p q r : R) :
    upperTri3 s t u p q r 1 1 = t := by rfl
@[simp, grind =] theorem upperTri3_apply_one_two (s t u p q r : R) :
    upperTri3 s t u p q r 1 2 = r := by rfl
@[simp, grind =] theorem upperTri3_apply_two_zero (s t u p q r : R) :
    upperTri3 s t u p q r 2 0 = 0 := by rfl
@[simp, grind =] theorem upperTri3_apply_two_one (s t u p q r : R) :
    upperTri3 s t u p q r 2 1 = 0 := by rfl
@[simp, grind =] theorem upperTri3_apply_two_two (s t u p q r : R) :
    upperTri3 s t u p q r 2 2 = u := by rfl

/-- `upperTri3 s t u p q r` is upper triangular. -/
theorem isUpperTriangular_upperTri3 (s t u p q r : R) :
    (upperTri3 s t u p q r).IsUpperTriangular := by
  intro i j (hij : j < i)
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

@[simp, grind =]
theorem diag_upperTri3 (s t u p q r : R) :
    (upperTri3 s t u p q r).diag = ![s, t, u] := by
  ext i
  fin_cases i <;> rfl

/-- Explicit `3 × 3` lower triangular matrix with diagonal `(u, t, s)` and subdiagonal entries
`x` at `(1, 0)`, `y` at `(2, 0)`, and `z` at `(2, 1)`. -/
def lowerTri3 (u t s x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => u | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => x | 1, 1 => t | 1, 2 => 0
    | 2, 0 => y | 2, 1 => z | 2, 2 => s

theorem lowerTri3_def (u t s x y z : R) :
    lowerTri3 u t s x y z = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => u | 0, 1 => 0 | 0, 2 => 0
      | 1, 0 => x | 1, 1 => t | 1, 2 => 0
      | 2, 0 => y | 2, 1 => z | 2, 2 => s := by
  rfl

@[simp, grind =] theorem lowerTri3_apply_zero_zero (u t s x y z : R) :
    lowerTri3 u t s x y z 0 0 = u := by rfl
@[simp, grind =] theorem lowerTri3_apply_zero_one (u t s x y z : R) :
    lowerTri3 u t s x y z 0 1 = 0 := by rfl
@[simp, grind =] theorem lowerTri3_apply_zero_two (u t s x y z : R) :
    lowerTri3 u t s x y z 0 2 = 0 := by rfl
@[simp, grind =] theorem lowerTri3_apply_one_zero (u t s x y z : R) :
    lowerTri3 u t s x y z 1 0 = x := by rfl
@[simp, grind =] theorem lowerTri3_apply_one_one (u t s x y z : R) :
    lowerTri3 u t s x y z 1 1 = t := by rfl
@[simp, grind =] theorem lowerTri3_apply_one_two (u t s x y z : R) :
    lowerTri3 u t s x y z 1 2 = 0 := by rfl
@[simp, grind =] theorem lowerTri3_apply_two_zero (u t s x y z : R) :
    lowerTri3 u t s x y z 2 0 = y := by rfl
@[simp, grind =] theorem lowerTri3_apply_two_one (u t s x y z : R) :
    lowerTri3 u t s x y z 2 1 = z := by rfl
@[simp, grind =] theorem lowerTri3_apply_two_two (u t s x y z : R) :
    lowerTri3 u t s x y z 2 2 = s := by rfl

/-- `lowerTri3 u t s x y z` is lower triangular. -/
theorem isLowerTriangular_lowerTri3 (u t s x y z : R) :
    (lowerTri3 u t s x y z).IsLowerTriangular := by
  intro i j (hij : i < j)
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

@[simp, grind =]
theorem diag_lowerTri3 (u t s x y z : R) :
    (lowerTri3 u t s x y z).diag = ![u, t, s] := by
  ext i
  fin_cases i <;> rfl

end TriangularConstructors

section AntiDiagShear

variable {R : Type*} [Ring R]

@[elab_as_elim]
private theorem forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- The invertible `3 × 3` matrix unit `U(x)` over an arbitrary ring `R` with rows `(x, 1, 1)`,
`(1, 1, 0)`, `(1, 0, 0)` and explicit two-sided inverse having rows `(0, 0, 1)`, `(0, 1, -1)`,
`(1, -1, 1 - x)`. -/
def antiDiagShearUnit (x : R) : (Matrix (Fin 3) (Fin 3) R)ˣ where
  val := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => x | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 0
  inv := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 0 | 0, 1 => 0  | 0, 2 => 1
    | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => -1
    | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1 - x
  val_inv := by
    ext i j
    refine forall_fin_three ?_ ?_ ?_ i <;> refine forall_fin_three ?_ ?_ ?_ j
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp only [Matrix.mul_apply, Fin.sum_univ_three]
      dsimp [Matrix.one_apply]
      noncomm_ring
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    refine forall_fin_three ?_ ?_ ?_ i <;> refine forall_fin_three ?_ ?_ ?_ j
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp only [Matrix.mul_apply, Fin.sum_univ_three]
      dsimp [Matrix.one_apply]
      noncomm_ring
    · simp [Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Matrix.mul_apply, Fin.sum_univ_three]

theorem val_antiDiagShearUnit_def (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => x | 0, 1 => 1 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => 1 | 2, 1 => 0 | 2, 2 => 0 := by
  rfl

theorem val_inv_antiDiagShearUnit_def (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) = Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 0 | 0, 1 => 0  | 0, 2 => 1
      | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => -1
      | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 1 - x := by
  rfl

@[simp, grind =] theorem antiDiagShearUnit_apply_zero_zero (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) 0 0 = x := by rfl
@[simp, grind =] theorem antiDiagShearUnit_apply_zero_one (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) 0 1 = 1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_apply_zero_two (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) 0 2 = 1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_apply_one_zero (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) 1 0 = 1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_apply_one_one (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) 1 1 = 1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_apply_one_two (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) 1 2 = 0 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_apply_two_zero (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) 2 0 = 1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_apply_two_one (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) 2 1 = 0 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_apply_two_two (x : R) :
    (antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) 2 2 = 0 := by rfl

@[simp, grind =] theorem antiDiagShearUnit_inv_apply_zero_zero (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 0 = 0 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_inv_apply_zero_one (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 1 = 0 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_inv_apply_zero_two (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) 0 2 = 1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_inv_apply_one_zero (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) 1 0 = 0 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_inv_apply_one_one (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) 1 1 = 1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_inv_apply_one_two (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) 1 2 = -1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_inv_apply_two_zero (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) 2 0 = 1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_inv_apply_two_one (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) 2 1 = -1 := by rfl
@[simp, grind =] theorem antiDiagShearUnit_inv_apply_two_two (x : R) :
    (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R) 2 2 = 1 - x := by rfl

@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_apply_zero_zero (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)) 0 0 = x * q + r + u := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  dsimp [antiDiagShearUnit, upperTri3]
  noncomm_ring

@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_apply_zero_one (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)) 0 1 =
      x * p - x * q - r + t - u := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  dsimp [antiDiagShearUnit, upperTri3]
  noncomm_ring

@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_apply_zero_two (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)) 0 2 =
      x * s - x * p - t + (x * q + r + u) * (1 - x) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  dsimp [antiDiagShearUnit, upperTri3]
  noncomm_ring

@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_apply_one_zero (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)) 1 0 = q + r := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_apply_one_one (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)) 1 1 = p - q - r + t := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  dsimp [antiDiagShearUnit, upperTri3]
  noncomm_ring

@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_apply_one_two (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)) 1 2 =
      -p + (q + r) * (1 - x) + s - t := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  dsimp [antiDiagShearUnit, upperTri3]
  noncomm_ring

@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_apply_two_zero (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)) 2 0 = q := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_apply_two_one (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)) 2 1 = p - q := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  dsimp [antiDiagShearUnit, upperTri3]
  noncomm_ring

@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_apply_two_two (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)) 2 2 = -p + q - q * x + s := by
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  dsimp [antiDiagShearUnit, upperTri3]
  noncomm_ring

/-- Diagonal evaluation of `U(x) * upperTri3 s t u p q r * U(x)⁻¹`. -/
@[simp, grind =]
theorem conj_antiDiagShearUnit_upperTri3_diag (x s t u p q r : R) :
    ((antiDiagShearUnit x : Matrix (Fin 3) (Fin 3) R) * upperTri3 s t u p q r *
      (↑(antiDiagShearUnit x)⁻¹ : Matrix (Fin 3) (Fin 3) R)).diag =
      ![x * q + r + u, p - q - r + t, -p + q - q * x + s] := by
  ext i
  fin_cases i <;> simp

/-! ### Diagonal prescription via upper-triangular conjugation and `3 × 3` decompositions -/

/-- Over a unital associative ring `R`, if `a + b + c - (s + t + u)` is a commutator, then there
exist an invertible `3 × 3` matrix `U` and an upper triangular `3 × 3` matrix `T` with
`T.diag = ![s, t, u]` and `(U * T * U⁻¹).diag = ![a, b, c]`. -/
theorem exists_isUpperTriangular_conj_diag_eq (a b c s t u : R)
    (h : IsCommutator (a + b + c - (s + t + u))) :
    ∃ (U : (Matrix (Fin 3) (Fin 3) R)ˣ) (T : Matrix (Fin 3) (Fin 3) R),
      T.IsUpperTriangular ∧ T.diag = ![s, t, u] ∧
        ((U : Matrix (Fin 3) (Fin 3) R) * T * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R)).diag =
          ![a, b, c] := by
  have hsys : IsCommutator ((a - u) + (b - t) + (c - s)) := by
    convert h using 1
    abel
  rcases (exists_mul_add_eq_iff_isCommutator (a - u) (b - t) (c - s)).mpr hsys with
    ⟨x₀, p₀, q₀, r₀, ha, hb, hc⟩
  refine ⟨antiDiagShearUnit x₀, upperTri3 s t u p₀ q₀ r₀,
    isUpperTriangular_upperTri3 s t u p₀ q₀ r₀, diag_upperTri3 s t u p₀ q₀ r₀, ?_⟩
  rw [conj_antiDiagShearUnit_upperTri3_diag, ha, hb, hc]
  ext i
  fin_cases i <;> simp

/-- Every upper triangular `3 × 3` matrix over an arbitrary ring `R` with diagonal `(s, t, u)` is
annihilated by the ordered product `(T - sI)(T - tI)(T - uI)`, without any centrality hypothesis
on `s, t, u`. -/
theorem sub_scalar_cubic_eq_zero_of_isUpperTriangular {T : Matrix (Fin 3) (Fin 3) R} {s t u : R}
    (hT : T.IsUpperTriangular) (hd : T.diag = ![s, t, u]) :
    (T - Matrix.scalar (Fin 3) s) * (T - Matrix.scalar (Fin 3) t) *
      (T - Matrix.scalar (Fin 3) u) = 0 := by
  let X := T - Matrix.scalar (Fin 3) s
  let Y := T - Matrix.scalar (Fin 3) t
  let Z := T - Matrix.scalar (Fin 3) u
  have hs : T 0 0 = s := congr_fun hd 0
  have ht : T 1 1 = t := congr_fun hd 1
  have hu : T 2 2 = u := congr_fun hd 2
  have hX : ∀ a b : Fin 3, b < a → X a b = 0 := fun a b hab ↦ by
    simp [X, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab.ne', hT hab]
  have hY : ∀ a b : Fin 3, b < a → Y a b = 0 := fun a b hab ↦ by
    simp [Y, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab.ne', hT hab]
  have hZ : ∀ a b : Fin 3, b < a → Z a b = 0 := fun a b hab ↦ by
    simp [Z, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab.ne', hT hab]
  have hX0 : X 0 0 = 0 := by simp [X, hs]
  have hY1 : Y 1 1 = 0 := by simp [Y, ht]
  have hZ2 : Z 2 2 = 0 := by simp [Z, hu]
  change X * Y * Z = 0
  ext i l
  simp only [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : j < i
  · rw [hX i j hij, zero_mul, zero_mul]
  · by_cases hjk : k < j
    · rw [hY j k hjk, mul_zero, zero_mul]
    · by_cases hkl : l < k
      · rw [hZ k l hkl, mul_zero]
      · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          first | contradiction | simp [hX0, hY1, hZ2]

/-- Every lower triangular `3 × 3` matrix over an arbitrary ring `R` with diagonal `(u, t, s)` is
annihilated by the ordered product `(L - sI)(L - tI)(L - uI)`, without any centrality hypothesis
on `s, t, u`. -/
theorem sub_scalar_cubic_eq_zero_of_isLowerTriangular {L : Matrix (Fin 3) (Fin 3) R} {s t u : R}
    (hL : L.IsLowerTriangular) (hd : L.diag = ![u, t, s]) :
    (L - Matrix.scalar (Fin 3) s) * (L - Matrix.scalar (Fin 3) t) *
      (L - Matrix.scalar (Fin 3) u) = 0 := by
  let X := L - Matrix.scalar (Fin 3) s
  let Y := L - Matrix.scalar (Fin 3) t
  let Z := L - Matrix.scalar (Fin 3) u
  have hu : L 0 0 = u := congr_fun hd 0
  have ht : L 1 1 = t := congr_fun hd 1
  have hs : L 2 2 = s := congr_fun hd 2
  have hL' : ∀ a b : Fin 3, a < b → L a b = 0 := fun a b hab ↦ hL hab
  have hX : ∀ a b : Fin 3, a < b → X a b = 0 := fun a b hab ↦ by
    simp [X, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab.ne, hL' a b hab]
  have hY : ∀ a b : Fin 3, a < b → Y a b = 0 := fun a b hab ↦ by
    simp [Y, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab.ne, hL' a b hab]
  have hZ : ∀ a b : Fin 3, a < b → Z a b = 0 := fun a b hab ↦ by
    simp [Z, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hab.ne, hL' a b hab]
  have hX2 : X 2 2 = 0 := by simp [X, hs]
  have hY1 : Y 1 1 = 0 := by simp [Y, ht]
  have hZ0 : Z 0 0 = 0 := by simp [Z, hu]
  change X * Y * Z = 0
  ext i l
  simp only [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_mul]
  refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : i < j
  · rw [hX i j hij, zero_mul, zero_mul]
  · by_cases hjk : j < k
    · rw [hY j k hjk, mul_zero, zero_mul]
    · by_cases hkl : k < l
      · rw [hZ k l hkl, mul_zero]
      · fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
          first | contradiction | simp [hX2, hY1, hZ0]

/-- Scalar matrices attached to central elements of `R` are fixed under conjugation by any unit
of `Matrix n n R`. -/
theorem conj_units_scalar_of_mem_center {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n R)ˣ) {c : R} (hc : c ∈ Subring.center R) :
    (U : Matrix n n R) * Matrix.scalar n c * (↑U⁻¹ : Matrix n n R) = Matrix.scalar n c := by
  have hcomm : Matrix.scalar n c * (U : Matrix n n R) =
      (U : Matrix n n R) * Matrix.scalar n c :=
    Matrix.scalar_comm c (fun r' ↦ (Subring.mem_center_iff.mp hc r').symm) (U : Matrix n n R)
  rw [← hcomm, mul_assoc, Units.mul_inv, mul_one]

private theorem conj_units_sub_scalar_of_mem_center {n : Type*} [Fintype n] [DecidableEq n]
    (U : (Matrix n n R)ˣ) (M : Matrix n n R) {c : R} (hc : c ∈ Subring.center R) :
    (U : Matrix n n R) * M * (↑U⁻¹ : Matrix n n R) - Matrix.scalar n c =
      (U : Matrix n n R) * (M - Matrix.scalar n c) * (↑U⁻¹ : Matrix n n R) := by
  rw [mul_sub, sub_mul, conj_units_scalar_of_mem_center U hc]

/-- Conjugating an upper triangular `3 × 3` matrix with central diagonal entries `s, t, u` by any
invertible `3 × 3` matrix `U` preserves annihilation by `(X - sI)(X - tI)(X - uI)`. -/
theorem conj_units_sub_scalar_cubic_eq_zero_of_isUpperTriangular
    (U : (Matrix (Fin 3) (Fin 3) R)ˣ) {T : Matrix (Fin 3) (Fin 3) R} {s t u : R}
    (hT : T.IsUpperTriangular) (hd : T.diag = ![s, t, u])
    (hs : s ∈ Subring.center R) (ht : t ∈ Subring.center R) (hu : u ∈ Subring.center R) :
    ((U : Matrix (Fin 3) (Fin 3) R) * T * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) -
        Matrix.scalar (Fin 3) s) *
      ((U : Matrix (Fin 3) (Fin 3) R) * T * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) -
        Matrix.scalar (Fin 3) t) *
      ((U : Matrix (Fin 3) (Fin 3) R) * T * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) -
        Matrix.scalar (Fin 3) u) = 0 := by
  rw [conj_units_sub_scalar_of_mem_center U T hs,
    conj_units_sub_scalar_of_mem_center U T ht,
    conj_units_sub_scalar_of_mem_center U T hu]
  have hcancel : ∀ X Y : Matrix (Fin 3) (Fin 3) R,
      ((U : Matrix (Fin 3) (Fin 3) R) * X * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R)) *
        ((U : Matrix (Fin 3) (Fin 3) R) * Y * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R)) =
        (U : Matrix (Fin 3) (Fin 3) R) * (X * Y) * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) :=
    fun X Y ↦ by
      calc
        ((U : Matrix (Fin 3) (Fin 3) R) * X * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R)) *
            ((U : Matrix (Fin 3) (Fin 3) R) * Y * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R))
          = (U : Matrix (Fin 3) (Fin 3) R) * X * ((↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) *
              (U : Matrix (Fin 3) (Fin 3) R)) * Y * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) := by
            noncomm_ring
        _ = (U : Matrix (Fin 3) (Fin 3) R) * (X * Y) * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) := by
          rw [Units.inv_mul]
          noncomm_ring
  rw [hcancel, hcancel, sub_scalar_cubic_eq_zero_of_isUpperTriangular hT hd, mul_zero, zero_mul]

/-- If `A : Matrix (Fin 3) (Fin 3) R` and `s, t, u : Fin 3 → R` satisfy that
`A.trace - ∑ k, (s k + t k + u k)` is a commutator in `R`, then `A` decomposes as
`U * T₁ * U⁻¹ + T₂ + L₃`, where `T₁, T₂` are upper triangular with diagonals
`(s 0, t 0, u 0)` and `(s 1, t 1, u 1)` and `L₃` is lower triangular with diagonal
`(u 2, t 2, s 2)`. -/
theorem exists_triangular_add_decomp_of_trace (A : Matrix (Fin 3) (Fin 3) R)
    (s t u : Fin 3 → R)
    (h : IsCommutator (A.trace - ∑ k : Fin 3, (s k + t k + u k))) :
    ∃ (U : (Matrix (Fin 3) (Fin 3) R)ˣ) (T₁ T₂ L₃ : Matrix (Fin 3) (Fin 3) R),
      T₁.IsUpperTriangular ∧ T₁.diag = ![s 0, t 0, u 0] ∧
      T₂.IsUpperTriangular ∧ T₂.diag = ![s 1, t 1, u 1] ∧
      L₃.IsLowerTriangular ∧ L₃.diag = ![u 2, t 2, s 2] ∧
      A = (U : Matrix (Fin 3) (Fin 3) R) * T₁ * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) + T₂ + L₃ := by
  have hshift : IsCommutator
      ((A 0 0 - s 1 - u 2) + (A 1 1 - t 1 - t 2) + (A 2 2 - u 1 - s 2) -
        (s 0 + t 0 + u 0)) := by
    convert h using 1
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]
    abel
  rcases exists_isUpperTriangular_conj_diag_eq
      (A 0 0 - s 1 - u 2) (A 1 1 - t 1 - t 2) (A 2 2 - u 1 - s 2)
      (s 0) (t 0) (u 0) hshift with
    ⟨U, T₁, hT₁, hd₁, hconj⟩
  let M : Matrix (Fin 3) (Fin 3) R :=
    (U : Matrix (Fin 3) (Fin 3) R) * T₁ * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R)
  let B : Matrix (Fin 3) (Fin 3) R := A - M
  have hM0 : M 0 0 = A 0 0 - s 1 - u 2 := congr_fun hconj 0
  have hM1 : M 1 1 = A 1 1 - t 1 - t 2 := congr_fun hconj 1
  have hM2 : M 2 2 = A 2 2 - u 1 - s 2 := congr_fun hconj 2
  refine ⟨U, T₁,
    upperTri3 (s 1) (t 1) (u 1) (B 0 1) (B 0 2) (B 1 2),
    lowerTri3 (u 2) (t 2) (s 2) (B 1 0) (B 2 0) (B 2 1),
    hT₁, hd₁,
    isUpperTriangular_upperTri3 _ _ _ _ _ _, diag_upperTri3 _ _ _ _ _ _,
    isLowerTriangular_lowerTri3 _ _ _ _ _ _, diag_lowerTri3 _ _ _ _ _ _, ?_⟩
  change A = M + upperTri3 (s 1) (t 1) (u 1) (B 0 1) (B 0 2) (B 1 2) +
    lowerTri3 (u 2) (t 2) (s 2) (B 1 0) (B 2 0) (B 2 1)
  ext i j
  refine forall_fin_three ?_ ?_ ?_ i <;> refine forall_fin_three ?_ ?_ ?_ j
  · simp only [Matrix.add_apply, upperTri3_apply_zero_zero, lowerTri3_apply_zero_zero, hM0]; abel
  · simp only [Matrix.add_apply, Matrix.sub_apply, B, upperTri3_apply_zero_one,
      lowerTri3_apply_zero_one]; abel
  · simp only [Matrix.add_apply, Matrix.sub_apply, B, upperTri3_apply_zero_two,
      lowerTri3_apply_zero_two]; abel
  · simp only [Matrix.add_apply, Matrix.sub_apply, B, upperTri3_apply_one_zero,
      lowerTri3_apply_one_zero]; abel
  · simp only [Matrix.add_apply, upperTri3_apply_one_one, lowerTri3_apply_one_one, hM1]; abel
  · simp only [Matrix.add_apply, Matrix.sub_apply, B, upperTri3_apply_one_two,
      lowerTri3_apply_one_two]; abel
  · simp only [Matrix.add_apply, Matrix.sub_apply, B, upperTri3_apply_two_zero,
      lowerTri3_apply_two_zero]; abel
  · simp only [Matrix.add_apply, Matrix.sub_apply, B, upperTri3_apply_two_one,
      lowerTri3_apply_two_one]; abel
  · simp only [Matrix.add_apply, upperTri3_apply_two_two, lowerTri3_apply_two_two, hM2]; abel

/-- Diagonal-triple form of `exists_triangular_add_decomp_of_trace`: if `A.diag = ![a, b, c]`
and `a + b + c - ∑ k, (s k + t k + u k)` is a commutator in `R`, then `A` decomposes as
`U * T₁ * U⁻¹ + T₂ + L₃` with prescribed triangular shapes and diagonals. -/
theorem exists_triangular_add_decomp_of_diag (A : Matrix (Fin 3) (Fin 3) R) {a b c : R}
    (hA : A.diag = ![a, b, c]) (s t u : Fin 3 → R)
    (h : IsCommutator (a + b + c - ∑ k : Fin 3, (s k + t k + u k))) :
    ∃ (U : (Matrix (Fin 3) (Fin 3) R)ˣ) (T₁ T₂ L₃ : Matrix (Fin 3) (Fin 3) R),
      T₁.IsUpperTriangular ∧ T₁.diag = ![s 0, t 0, u 0] ∧
      T₂.IsUpperTriangular ∧ T₂.diag = ![s 1, t 1, u 1] ∧
      L₃.IsLowerTriangular ∧ L₃.diag = ![u 2, t 2, s 2] ∧
      A = (U : Matrix (Fin 3) (Fin 3) R) * T₁ * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R) + T₂ + L₃ := by
  apply exists_triangular_add_decomp_of_trace A s t u
  have htr : A.trace = a + b + c := by
    rw [Matrix.trace, Fin.sum_univ_three, hA]
    rfl
  rwa [htr]

/-- Over a unital associative ring `R`, if `s 0, t 0, u 0` lie in `Subring.center R` (with
`s 1, t 1, u 1, s 2, t 2, u 2 : R` arbitrary) and `A.trace - ∑ k, (s k + t k + u k)` is a
commutator, then `A` decomposes as `B 0 + B 1 + B 2` with each `B k` annihilated by the ordered
cubic product `(B k - s k · I)(B k - t k · I)(B k - u k · I) = 0`. -/
theorem exists_cubic_annihilated_sum_of_trace (A : Matrix (Fin 3) (Fin 3) R)
    (s t u : Fin 3 → R)
    (hs₀ : s 0 ∈ Subring.center R) (ht₀ : t 0 ∈ Subring.center R) (hu₀ : u 0 ∈ Subring.center R)
    (h : IsCommutator (A.trace - ∑ k : Fin 3, (s k + t k + u k))) :
    ∃ B : Fin 3 → Matrix (Fin 3) (Fin 3) R,
      A = B 0 + B 1 + B 2 ∧
        ∀ k : Fin 3,
          (B k - Matrix.scalar (Fin 3) (s k)) * (B k - Matrix.scalar (Fin 3) (t k)) *
            (B k - Matrix.scalar (Fin 3) (u k)) = 0 := by
  rcases exists_triangular_add_decomp_of_trace A s t u h with
    ⟨U, T₁, T₂, L₃, hT₁, hd₁, hT₂, hd₂, hL₃, hd₃, hA⟩
  refine ⟨![(U : Matrix (Fin 3) (Fin 3) R) * T₁ * (↑U⁻¹ : Matrix (Fin 3) (Fin 3) R), T₂, L₃],
    hA, fun k ↦ ?_⟩
  fin_cases k
  · exact conj_units_sub_scalar_cubic_eq_zero_of_isUpperTriangular U hT₁ hd₁ hs₀ ht₀ hu₀
  · exact sub_scalar_cubic_eq_zero_of_isUpperTriangular hT₂ hd₂
  · exact sub_scalar_cubic_eq_zero_of_isLowerTriangular hL₃ hd₃

/-- Diagonal-triple form of `exists_cubic_annihilated_sum_of_trace` when
`A.diag = ![a, b, c]` and `s 0, t 0, u 0 ∈ Subring.center R`. -/
theorem exists_cubic_annihilated_sum_of_diag (A : Matrix (Fin 3) (Fin 3) R) {a b c : R}
    (hA : A.diag = ![a, b, c]) (s t u : Fin 3 → R)
    (hs₀ : s 0 ∈ Subring.center R) (ht₀ : t 0 ∈ Subring.center R) (hu₀ : u 0 ∈ Subring.center R)
    (h : IsCommutator (a + b + c - ∑ k : Fin 3, (s k + t k + u k))) :
    ∃ B : Fin 3 → Matrix (Fin 3) (Fin 3) R,
      A = B 0 + B 1 + B 2 ∧
        ∀ k : Fin 3,
          (B k - Matrix.scalar (Fin 3) (s k)) * (B k - Matrix.scalar (Fin 3) (t k)) *
            (B k - Matrix.scalar (Fin 3) (u k)) = 0 := by
  apply exists_cubic_annihilated_sum_of_trace A s t u hs₀ ht₀ hu₀
  have htr : A.trace = a + b + c := by
    rw [Matrix.trace, Fin.sum_univ_three, hA]
    rfl
  rwa [htr]

private theorem algebraMap_center_eq_scalar (c : Subring.center R) :
    algebraMap (Subring.center R) (Matrix (Fin 3) (Fin 3) R) c = Matrix.scalar (Fin 3) (c : R) := by
  ext i j
  by_cases hij : i = j
  · simp only [Matrix.algebraMap_matrix_apply, hij, ↓reduceIte, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq]
    rfl
  · simp [Matrix.algebraMap_matrix_apply, hij]

/-- Central `Polynomial.aeval` form of the cubic `3 × 3` decomposition: for central roots
`s, t, u : Fin 3 → Subring.center R` such that `A.trace - ∑ k, (s k + t k + u k)` is a commutator
in `R`, `A` decomposes as `B 0 + B 1 + B 2` with `B k` annihilated under `Polynomial.aeval` by
`(X - C (s k)) * (X - C (t k)) * (X - C (u k)) ∈ (Subring.center R)[X]`. -/
theorem exists_aeval_cubic_eq_zero_sum_of_trace (A : Matrix (Fin 3) (Fin 3) R)
    (s t u : Fin 3 → Subring.center R)
    (h : IsCommutator (A.trace - ∑ k : Fin 3, ((s k : R) + (t k : R) + (u k : R)))) :
    ∃ B : Fin 3 → Matrix (Fin 3) (Fin 3) R,
      A = B 0 + B 1 + B 2 ∧
        ∀ k : Fin 3,
          Polynomial.aeval (B k)
            ((Polynomial.X - Polynomial.C (s k)) *
              (Polynomial.X - Polynomial.C (t k)) *
              (Polynomial.X - Polynomial.C (u k))) = 0 := by
  rcases exists_cubic_annihilated_sum_of_trace A (fun k ↦ (s k : R)) (fun k ↦ (t k : R))
      (fun k ↦ (u k : R)) (s 0).2 (t 0).2 (u 0).2 h with ⟨B, hA, hB⟩
  refine ⟨B, hA, fun k ↦ ?_⟩
  simpa only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    algebraMap_center_eq_scalar] using hB k

/-- Diagonal-triple form of `exists_aeval_cubic_eq_zero_sum_of_trace` when
`A.diag = ![a, b, c]` and `s, t, u : Fin 3 → Subring.center R`. -/
theorem exists_aeval_cubic_eq_zero_sum_of_diag (A : Matrix (Fin 3) (Fin 3) R) {a b c : R}
    (hA : A.diag = ![a, b, c]) (s t u : Fin 3 → Subring.center R)
    (h : IsCommutator (a + b + c - ∑ k : Fin 3, ((s k : R) + (t k : R) + (u k : R)))) :
    ∃ B : Fin 3 → Matrix (Fin 3) (Fin 3) R,
      A = B 0 + B 1 + B 2 ∧
        ∀ k : Fin 3,
          Polynomial.aeval (B k)
            ((Polynomial.X - Polynomial.C (s k)) *
              (Polynomial.X - Polynomial.C (t k)) *
              (Polynomial.X - Polynomial.C (u k))) = 0 := by
  apply exists_aeval_cubic_eq_zero_sum_of_trace A s t u
  have htr : A.trace = a + b + c := by
    rw [Matrix.trace, Fin.sum_univ_three, hA]
    rfl
  rwa [htr]

end AntiDiagShear

/-! ### Non-commutative benchmark and joint non-vacuity witnesses -/

section NonVacuity

/-- Every off-diagonal standard matrix unit `Matrix.single i j a` (`i ≠ j`) over a unital
associative ring `R` is a commutator in `Matrix n n R`. -/
theorem isCommutator_single_of_ne {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    {i j : n} (hij : i ≠ j) (a : R) :
    IsCommutator (Matrix.single i j a) := by
  refine ⟨Matrix.single i i 1, Matrix.single i j a, ?_⟩
  simp [hij.symm]

/-- In the non-commutative matrix ring `Matrix (Fin 2) (Fin 2) ℤ`, the elementary matrix `E₀₁` is
a nonzero commutator. -/
theorem isCommutator_single_zero_one_int :
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) ≠ 0 ∧
      IsCommutator (Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ)) := by
  refine ⟨?_, isCommutator_single_of_ne (by decide) 1⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp at h01

/-- In `Matrix (Fin 2) (Fin 2) ℚ`, the identity matrix is not a commutator, showing that
`IsCommutator` is non-tautological on non-commutative matrix algebras. -/
theorem not_isCommutator_one_fin_two_rat :
    ¬ IsCommutator (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  rintro ⟨X, Y, hXY⟩
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℚ).trace = (X * Y - Y * X).trace :=
    congrArg Matrix.trace hXY
  rw [Matrix.trace_one, Fintype.card_fin, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self] at htr
  norm_num at htr

/-- In `Matrix (Fin 2) (Fin 2) ℤ`, the identity matrix is not a commutator. -/
theorem not_isCommutator_one_fin_two_int :
    ¬ IsCommutator (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rintro ⟨X, Y, hXY⟩
  have htr : (1 : Matrix (Fin 2) (Fin 2) ℤ).trace = (X * Y - Y * X).trace :=
    congrArg Matrix.trace hXY
  rw [Matrix.trace_one, Fintype.card_fin, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self] at htr
  omega

/-- The elementary matrix `E₀₁` in `Matrix (Fin 2) (Fin 2) ℤ` does not lie in the center. -/
theorem single_zero_one_notMem_center_int :
    Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℤ) ∉
      Subring.center (Matrix (Fin 2) (Fin 2) ℤ) := by
  intro hmem
  have hcomm := Subring.mem_center_iff.mp hmem (Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℤ))
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul] at hcomm
  have h00 := congr_fun (congr_fun hcomm 0) 0
  simp at h00

/-- Joint non-vacuity witness on `3 × 3` matrices over the non-commutative coefficient ring
`R = Matrix (Fin 2) (Fin 2) ℤ`: there exist a `3 × 3` matrix `A` with non-commuting off-diagonal
entries and root tuples `s, t, u : Fin 3 → R` with `s 0, t 0, u 0` central, `s 1` genuinely
non-central, and `A.trace - ∑ k, (s k + t k + u k)` a nonzero commutator, jointly satisfying all
hypotheses of `exists_cubic_annihilated_sum_of_trace` and its conclusion. -/
theorem exists_noncomm_witness_cubic_annihilated_sum :
    ∃ (A : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℤ))
      (s t u : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ),
      A 0 1 * A 1 0 ≠ A 1 0 * A 0 1 ∧
      s 0 ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) ∧
      t 0 ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) ∧
      u 0 ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) ∧
      s 1 ∉ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) ∧
      A.trace - ∑ k : Fin 3, (s k + t k + u k) ≠ 0 ∧
      IsCommutator (A.trace - ∑ k : Fin 3, (s k + t k + u k)) ∧
      ∃ B : Fin 3 → Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℤ),
        A = B 0 + B 1 + B 2 ∧
          ∀ k : Fin 3,
            (B k - Matrix.scalar (Fin 3) (s k)) * (B k - Matrix.scalar (Fin 3) (t k)) *
              (B k - Matrix.scalar (Fin 3) (u k)) = 0 := by
  let e₀₁ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 0 1 1
  let e₁₀ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.single 1 0 1
  let A : Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) ℤ) :=
    Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => e₀₁ + e₀₁ | 0, 1 => e₀₁ | 0, 2 => 0
      | 1, 0 => e₁₀       | 1, 1 => e₁₀ | 1, 2 => 0
      | 2, 0 => 0         | 2, 1 => 0   | 2, 2 => -e₁₀
  let s : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![0, e₀₁, 0]
  let t : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![1, e₁₀, -e₁₀]
  let u : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![-1, 0, 0]
  have hdiff : A.trace - ∑ k : Fin 3, (s k + t k + u k) = e₀₁ := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, A, s, t, u, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    change (e₀₁ + e₀₁ + e₁₀ + -e₁₀) - ((0 + 1 + -1) + (e₀₁ + e₁₀ + 0) + (0 + -e₁₀ + 0)) = e₀₁
    abel
  have hs₀ : s 0 ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) := Subring.zero_mem _
  have ht₀ : t 0 ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) := Subring.one_mem _
  have hu₀ : u 0 ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℤ) :=
    Subring.neg_mem _ (Subring.one_mem _)
  have hcomm : IsCommutator (A.trace - ∑ k : Fin 3, (s k + t k + u k)) := by
    rw [hdiff]
    exact isCommutator_single_zero_one_int.2
  refine ⟨A, s, t, u, ?_, hs₀, ht₀, hu₀, single_zero_one_notMem_center_int, ?_, hcomm,
    exists_cubic_annihilated_sum_of_trace A s t u hs₀ ht₀ hu₀ hcomm⟩
  · intro heq
    have h00 : (e₀₁ * e₁₀) 0 0 = (e₁₀ * e₀₁) 0 0 := congr_fun (congr_fun heq 0) 0
    rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, one_mul] at h00
    simp at h00
  · rw [hdiff]
    exact isCommutator_single_zero_one_int.1

end NonVacuity

end Papers.arxiv_2209_03195
