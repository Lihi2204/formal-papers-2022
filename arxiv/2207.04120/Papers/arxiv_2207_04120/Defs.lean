module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Pablo Maldonado, "Frieze matrices and
   infinite frieze patterns with coefficients", arXiv:2207.04120 (v3),
   https://arxiv.org/abs/2207.04120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Core Definitions for Frieze Matrices and Friezes with Coefficients

Core carrier structures and basic accessors for Juan Pablo Maldonado, *"Frieze matrices and
infinite frieze patterns with coefficients"* (`arXiv:2207.04120v3`), inside
`namespace Papers.arxiv_2207_04120`.
-/

public section

namespace Papers.arxiv_2207_04120

/-! ### Frieze Matrices and Triangulated Form -/

/-- A symmetric `n × n` matrix `M` over a commutative ring is a frieze matrix if its diagonal
entries vanish, its off-diagonal entries are non-zero, and its adjacent `2 × 2` minors strictly
above the diagonal satisfy the generalized diamond rule. -/
structure IsFriezeMatrix {S : Type*} [CommRing S] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) S) : Prop where
  /-- A frieze matrix is symmetric. -/
  isSymm : M.IsSymm
  /-- An entry vanishes if and only if it lies on the main diagonal. -/
  eq_zero_iff : ∀ i j : Fin n, M i j = 0 ↔ i = j
  /-- Adjacent `2 × 2` minors strictly above the diagonal satisfy the generalized diamond rule. -/
  diamond : ∀ i i' j j' : Fin n, (i' : ℕ) = (i : ℕ) + 1 → (j' : ℕ) = (j : ℕ) + 1 → i < j →
    M i j * M i' j' - M i' j * M i j' = M i i' * M j j'

/-- Unfolding characterization of `IsFriezeMatrix`. -/
@[simp, grind =]
theorem isFriezeMatrix_iff {S : Type*} [CommRing S] {n : ℕ} {M : Matrix (Fin n) (Fin n) S} :
    IsFriezeMatrix M ↔
      M.IsSymm ∧ (∀ i j : Fin n, M i j = 0 ↔ i = j) ∧
        ∀ i i' j j' : Fin n, (i' : ℕ) = (i : ℕ) + 1 → (j' : ℕ) = (j : ℕ) + 1 → i < j →
          M i j * M i' j' - M i' j * M i j' = M i i' * M j j' :=
  ⟨fun h ↦ ⟨h.isSymm, h.eq_zero_iff, h.diamond⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- The first superdiagonal `x_i = M_{i, i+1}` of an `n × n` matrix. -/
def subdiagX {S : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) S) (i : Fin (n - 1)) : S :=
  M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- Definitional unfolding of `subdiagX`. -/
theorem subdiagX_def {S : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) S) :
    subdiagX M = fun i : Fin (n - 1) ↦ M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  unfold subdiagX; rfl

/-- Evaluation of `subdiagX` at `i : Fin (n - 1)`. -/
@[simp, grind =]
theorem subdiagX_apply {S : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) S) (i : Fin (n - 1)) :
    subdiagX M i = M ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ := by
  unfold subdiagX; rfl

/-- The second superdiagonal `y_i = M_{i, i+2}` of an `n × n` matrix. -/
def subdiagY {S : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) S) (i : Fin (n - 2)) : S :=
  M ⟨i.1, by omega⟩ ⟨i.1 + 2, by omega⟩

/-- Definitional unfolding of `subdiagY`. -/
theorem subdiagY_def {S : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) S) :
    subdiagY M = fun i : Fin (n - 2) ↦ M ⟨i.1, by omega⟩ ⟨i.1 + 2, by omega⟩ := by
  unfold subdiagY; rfl

/-- Evaluation of `subdiagY` at `i : Fin (n - 2)`. -/
@[simp, grind =]
theorem subdiagY_apply {S : Type*} {n : ℕ} (M : Matrix (Fin n) (Fin n) S) (i : Fin (n - 2)) :
    subdiagY M i = M ⟨i.1, by omega⟩ ⟨i.1 + 2, by omega⟩ := by
  unfold subdiagY; rfl

/-- Upper-triangular matrix `T_M` associated to `M` (`n ≥ 2`) over `FractionRing R`. -/
noncomputable def triangulatedForm {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) :
    Matrix (Fin n) (Fin n) (FractionRing R) :=
  fun (i j : Fin n) ↦
    if (i : ℕ) = 0 then M ⟨1, by omega⟩ j
    else if (i : ℕ) = 1 then M ⟨0, by omega⟩ j
    else if j < i then 0
    else (-2 * M ⟨0, by omega⟩ j / M ⟨0, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩) *
      M ⟨(i : ℕ) - 1, by omega⟩ i

/-- Definitional unfolding of `triangulatedForm`. -/
theorem triangulatedForm_def {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) :
    triangulatedForm M hn = fun (i j : Fin n) ↦
      if (i : ℕ) = 0 then M ⟨1, by omega⟩ j
      else if (i : ℕ) = 1 then M ⟨0, by omega⟩ j
      else if j < i then 0
      else (-2 * M ⟨0, by omega⟩ j / M ⟨0, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩) *
        M ⟨(i : ℕ) - 1, by omega⟩ i := by
  unfold triangulatedForm; rfl

/-- First row (`i = 0`) of `triangulatedForm`. -/
@[simp, grind =]
theorem triangulatedForm_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) {i j : Fin n}
    (hi : (i : ℕ) = 0) : triangulatedForm M hn i j = M ⟨1, by omega⟩ j := by
  rw [triangulatedForm_def]; simp [hi]

/-- Second row (`i = 1`) of `triangulatedForm`. -/
@[simp, grind =]
theorem triangulatedForm_one {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) {i j : Fin n}
    (hi : (i : ℕ) = 1) : triangulatedForm M hn i j = M ⟨0, by omega⟩ j := by
  rw [triangulatedForm_def]; simp [hi]

/-- Strictly lower-triangular entries of `triangulatedForm` for `2 ≤ i`. -/
@[simp, grind =]
theorem triangulatedForm_of_lt {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) {i j : Fin n}
    (hi : 2 ≤ (i : ℕ)) (hij : j < i) : triangulatedForm M hn i j = 0 := by
  have hi0 : (i : ℕ) ≠ 0 := by omega
  have hi1 : (i : ℕ) ≠ 1 := by omega
  rw [triangulatedForm_def]; simp [hi0, hi1, hij]

/-- Upper-triangular entries (`i ≤ j`) of `triangulatedForm` for `2 ≤ i`. -/
@[simp, grind =]
theorem triangulatedForm_of_le {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (FractionRing R)) (hn : 2 ≤ n) {i j : Fin n}
    (hi : 2 ≤ (i : ℕ)) (hij : i ≤ j) :
    triangulatedForm M hn i j =
      (-2 * M ⟨0, by omega⟩ j / M ⟨0, by omega⟩ ⟨(i : ℕ) - 1, by omega⟩) *
        M ⟨(i : ℕ) - 1, by omega⟩ i := by
  have hi0 : (i : ℕ) ≠ 0 := by omega
  have hi1 : (i : ℕ) ≠ 1 := by omega
  have hnotlt : ¬ j < i := not_lt.mpr hij
  rw [triangulatedForm_def]; simp [hi0, hi1, hnotlt]

/-! ### Integer Friezes, Infinite Friezes with Coefficients, and `0`-Friezes -/

/-- General (possibly non-positive) integer frieze pattern `(f_{i,j})_{i ≤ j}` on `ℤ × ℤ`. -/
@[ext]
structure ConwayCoxeterFrieze where
  /-- Underlying entry map on pairs `(i, j)` with `i ≤ j`. -/
  toFun : { p : ℤ × ℤ // p.1 ≤ p.2 } → ℤ
  /-- Diagonal entries vanish: `f_{i,i} = 0`. -/
  diag_zero_aux : ∀ i : ℤ, toFun ⟨(i, i), le_rfl⟩ = 0
  /-- First superdiagonal entries equal `1`: `f_{i,i+1} = 1`. -/
  superdiag_one_aux : ∀ i : ℤ, toFun ⟨(i, i + 1), by omega⟩ = 1
  /-- Unimodular diamond rule `f_{i,j} f_{i+1,j+1} - f_{i+1,j} f_{i,j+1} = 1` for `i + 1 ≤ j`. -/
  diamond_aux : ∀ (i j : ℤ) (hij : i + 1 ≤ j),
    toFun ⟨(i, j), by omega⟩ * toFun ⟨(i + 1, j + 1), by omega⟩ -
      toFun ⟨(i + 1, j), hij⟩ * toFun ⟨(i, j + 1), by omega⟩ = 1

/-- Synonym for `ConwayCoxeterFrieze` matching the paper's integer frieze pattern terminology. -/
abbrev IntegerFrieze := ConwayCoxeterFrieze

/-- Entry `f_{i,j}` of a `ConwayCoxeterFrieze` for `i ≤ j`. -/
def ConwayCoxeterFrieze.entry (F : ConwayCoxeterFrieze) (i j : ℤ) (h : i ≤ j := by omega) : ℤ :=
  F.toFun ⟨(i, j), h⟩

/-- Definitional unfolding of `ConwayCoxeterFrieze.entry`. -/
theorem ConwayCoxeterFrieze.entry_def (F : ConwayCoxeterFrieze) (i j : ℤ) (h : i ≤ j) :
    F.entry i j h = F.toFun ⟨(i, j), h⟩ := by
  unfold ConwayCoxeterFrieze.entry; rfl

/-- Evaluation of `ConwayCoxeterFrieze.entry` on `ConwayCoxeterFrieze.mk`. -/
@[simp, grind =]
theorem ConwayCoxeterFrieze.entry_mk (f : { p : ℤ × ℤ // p.1 ≤ p.2 } → ℤ)
    (h0 h1 hd) (i j : ℤ) (h : i ≤ j) :
    (ConwayCoxeterFrieze.mk f h0 h1 hd).entry i j h = f ⟨(i, j), h⟩ := by
  unfold ConwayCoxeterFrieze.entry; rfl

/-- An infinite frieze pattern with coefficients over an integral domain `R`. -/
@[ext]
structure InfiniteFrieze (R : Type*) [CommRing R] [IsDomain R] where
  /-- Underlying map assigning an entry in `FractionRing R` to each pair `(i, j)` with `i ≤ j`. -/
  toFun : { p : ℤ × ℤ // p.1 ≤ p.2 } → FractionRing R
  /-- An entry vanishes if and only if its indices lie on the main diagonal `i = j`. -/
  eq_zero_iff_aux : ∀ p : { p : ℤ × ℤ // p.1 ≤ p.2 }, toFun p = 0 ↔ p.1.1 = p.1.2
  /-- Adjacent `2 × 2` minors satisfy the generalized diamond rule for `i + 1 ≤ j`. -/
  diamond_aux : ∀ (i j : ℤ) (hij : i + 1 ≤ j),
    toFun ⟨(i, j), by omega⟩ * toFun ⟨(i + 1, j + 1), by omega⟩ -
      toFun ⟨(i + 1, j), hij⟩ * toFun ⟨(i, j + 1), by omega⟩ =
      toFun ⟨(i, i + 1), by omega⟩ * toFun ⟨(j, j + 1), by omega⟩

/-- Entry `f_{i,j}` of an infinite frieze pattern `F` for integers `i ≤ j`. -/
def InfiniteFrieze.entry {R : Type*} [CommRing R] [IsDomain R] (F : InfiniteFrieze R)
    (i j : ℤ) (h : i ≤ j := by omega) : FractionRing R :=
  F.toFun ⟨(i, j), h⟩

/-- Definitional unfolding of `InfiniteFrieze.entry`. -/
theorem InfiniteFrieze.entry_def {R : Type*} [CommRing R] [IsDomain R] (F : InfiniteFrieze R)
    (i j : ℤ) (h : i ≤ j) :
    F.entry i j h = F.toFun ⟨(i, j), h⟩ := by
  unfold InfiniteFrieze.entry; rfl

/-- Evaluation of `InfiniteFrieze.entry` on `InfiniteFrieze.mk`. -/
@[simp, grind =]
theorem InfiniteFrieze.entry_mk {R : Type*} [CommRing R] [IsDomain R]
    (f : { p : ℤ × ℤ // p.1 ≤ p.2 } → FractionRing R) (h0 hd) (i j : ℤ) (h : i ≤ j) :
    (InfiniteFrieze.mk f h0 hd).entry i j h = f ⟨(i, j), h⟩ := by
  unfold InfiniteFrieze.entry; rfl

/-- A `0`-frieze pattern with coefficients over an integral domain `R`. -/
@[ext]
structure ZeroFrieze (R : Type*) [CommRing R] [IsDomain R] where
  /-- Underlying map assigning a non-zero entry in `FractionRing R` to each `(i, j)` with
  `i - 1 ≤ j`. -/
  toFun : { p : ℤ × ℤ // p.1 - 1 ≤ p.2 } → FractionRing R
  /-- Every entry of a `0`-frieze is non-zero. -/
  ne_zero_aux : ∀ p : { p : ℤ × ℤ // p.1 - 1 ≤ p.2 }, toFun p ≠ 0
  /-- Adjacent `2 × 2` minors satisfy the zero-diamond rule for all `i ≤ j`. -/
  zero_diamond_aux : ∀ (i j : ℤ) (hij : i ≤ j),
    toFun ⟨(i, j), by omega⟩ * toFun ⟨(i + 1, j + 1), by omega⟩ -
      toFun ⟨(i + 1, j), by omega⟩ * toFun ⟨(i, j + 1), by omega⟩ = 0

/-- Entry `t_{i,j}` of a `0`-frieze pattern `T` for integers `i - 1 ≤ j`. -/
def ZeroFrieze.entry {R : Type*} [CommRing R] [IsDomain R] (T : ZeroFrieze R)
    (i j : ℤ) (h : i - 1 ≤ j := by omega) : FractionRing R :=
  T.toFun ⟨(i, j), h⟩

/-- Definitional unfolding of `ZeroFrieze.entry`. -/
theorem ZeroFrieze.entry_def {R : Type*} [CommRing R] [IsDomain R] (T : ZeroFrieze R)
    (i j : ℤ) (h : i - 1 ≤ j) :
    T.entry i j h = T.toFun ⟨(i, j), h⟩ := by
  unfold ZeroFrieze.entry; rfl

/-- Evaluation of `ZeroFrieze.entry` on `ZeroFrieze.mk`. -/
@[simp, grind =]
theorem ZeroFrieze.entry_mk {R : Type*} [CommRing R] [IsDomain R]
    (f : { p : ℤ × ℤ // p.1 - 1 ≤ p.2 } → FractionRing R) (hne hz) (i j : ℤ) (h : i - 1 ≤ j) :
    (ZeroFrieze.mk f hne hz).entry i j h = f ⟨(i, j), h⟩ := by
  unfold ZeroFrieze.entry; rfl

end Papers.arxiv_2207_04120
