module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Definitions for Complete Non-Ambiguous Trees and Matrices

This module defines non-ambiguous trees (`NonAmbiguousTree`), complete non-ambiguous matrices
(`CNM`), their leaf matrices, associated permutations, binary-tree parent-child relations,
upper-diagonal CNMs, second diagonals, and CNM transposition, together with `@[simp]` and
`_def` API lemmas.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree`: non-ambiguous tree on `ℕ × ℕ`, with `SetLike`,
  `IsComplete`, `isRightChild`, `isDownChild`, `isChild`, `children`, `isLeaf`, `leaves`, and
  `internals`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM`: complete non-ambiguous matrix of size `n` on
  `Fin n × Fin n`, with `SetLike`, `DecidableEq`, `Fintype`, `IsEmpty (CNM 0)`, and `ofFinset`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.toMatrix`, `leafMatrix`, `perm`, `isLeaf`,
  `leaves`, `internals`, `isLeftParent`, `isUpParent`, `isParent`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.IsUpperDiagonal`, `secondDiagPos`, and
  `CNM.secondDiagEntry`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.transpose` and its `@[simp]` lemmas.

## Source correspondence

Corresponds to the core definitions in Sections 2.1, 4.1
(upper-diagonal CNMs and second diagonals), and 5 (`CNM.transpose`) of Chen and Ohlig,
`arXiv:2210.11117v2`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

/-- A non-ambiguous tree (NAT) on the `0`-indexed grid `ℕ × ℕ`, where the first coordinate is
the row index (increasing downward) and the second coordinate is the column index (increasing
rightward). -/
@[ext]
structure NonAmbiguousTree where
  /-- The finite set of vertices `(i, j)` of the tree. -/
  vertices : Finset (ℕ × ℕ)
  /-- The root `(0, 0)` belongs to the tree. -/
  root_mem : (0, 0) ∈ vertices
  /-- Every non-root vertex has a precursor either strictly to its left in the same row, or
  strictly above it in the same column, but not both. -/
  nonAmbiguous : ∀ p ∈ vertices, p ≠ (0, 0) →
    Xor (∃ r ∈ vertices, r.1 = p.1 ∧ r.2 < p.2)
      (∃ r ∈ vertices, r.2 = p.2 ∧ r.1 < p.1)
  /-- Row minimality: every row above an occupied row is also occupied. -/
  row_minimal : ∀ p ∈ vertices, ∀ i < p.1, ∃ q ∈ vertices, q.1 = i
  /-- Column minimality: every column to the left of an occupied column is also occupied. -/
  col_minimal : ∀ p ∈ vertices, ∀ j < p.2, ∃ q ∈ vertices, q.2 = j

namespace NonAmbiguousTree

/-- `SetLike` instance viewing a `NonAmbiguousTree` as a subset of `ℕ × ℕ`. -/
instance : SetLike NonAmbiguousTree (ℕ × ℕ) where
  coe T := (T.vertices : Set (ℕ × ℕ))
  coe_injective _ _ h := by
    ext p
    exact Set.ext_iff.mp h p

@[simp]
theorem mem_iff {T : NonAmbiguousTree} {p : ℕ × ℕ} : p ∈ T ↔ p ∈ T.vertices :=
  Iff.rfl

/-- Decidable membership in a `NonAmbiguousTree`. -/
instance instDecidableMem (T : NonAmbiguousTree) (p : ℕ × ℕ) : Decidable (p ∈ T) :=
  inferInstanceAs (Decidable (p ∈ T.vertices))

/-- Decidable equality on `NonAmbiguousTree`. -/
instance : DecidableEq NonAmbiguousTree :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.vertices = T₂.vertices) NonAmbiguousTree.ext_iff.symm

/-- A non-ambiguous tree is complete (a CNAT) if every vertex has a vertex strictly to its right
in the same row if and only if it has a vertex strictly below it in the same column. -/
@[expose] def IsComplete (T : NonAmbiguousTree) : Prop :=
  ∀ p ∈ T, (∃ q ∈ T, q.1 = p.1 ∧ p.2 < q.2) ↔ (∃ q ∈ T, q.2 = p.2 ∧ p.1 < q.1)

theorem isComplete_def (T : NonAmbiguousTree) :
    T.IsComplete ↔
      ∀ p ∈ T.vertices,
        (∃ q ∈ T.vertices, q.1 = p.1 ∧ p.2 < q.2) ↔
        (∃ q ∈ T.vertices, q.2 = p.2 ∧ p.1 < q.1) := by
  let _ := T.vertices; simp only [IsComplete, mem_iff]

/-- `q` is the right child of `p` in `T` if `q` is the nearest vertex strictly to the right of
`p` in the same row. -/
@[expose] def isRightChild (T : NonAmbiguousTree) (p q : ℕ × ℕ) : Prop :=
  p ∈ T.vertices ∧ q ∈ T.vertices ∧ q.1 = p.1 ∧ p.2 < q.2 ∧
    ∀ r ∈ T.vertices, r.1 = p.1 → p.2 < r.2 → q.2 ≤ r.2

theorem isRightChild_def (T : NonAmbiguousTree) (p q : ℕ × ℕ) :
    T.isRightChild p q ↔
      p ∈ T.vertices ∧ q ∈ T.vertices ∧ q.1 = p.1 ∧ p.2 < q.2 ∧
        ∀ r ∈ T.vertices, r.1 = p.1 → p.2 < r.2 → q.2 ≤ r.2 := by
  let _ := T.vertices; rw [isRightChild]

/-- Decidable right-child relation in a `NonAmbiguousTree`. -/
instance instDecidableIsRightChild (T : NonAmbiguousTree) (p q : ℕ × ℕ) :
    Decidable (T.isRightChild p q) := by
  rw [isRightChild_def]
  infer_instance

/-- `q` is the down child of `p` in `T` if `q` is the nearest vertex strictly below `p` in the
same column. -/
@[expose] def isDownChild (T : NonAmbiguousTree) (p q : ℕ × ℕ) : Prop :=
  p ∈ T.vertices ∧ q ∈ T.vertices ∧ q.2 = p.2 ∧ p.1 < q.1 ∧
    ∀ r ∈ T.vertices, r.2 = p.2 → p.1 < r.1 → q.1 ≤ r.1

theorem isDownChild_def (T : NonAmbiguousTree) (p q : ℕ × ℕ) :
    T.isDownChild p q ↔
      p ∈ T.vertices ∧ q ∈ T.vertices ∧ q.2 = p.2 ∧ p.1 < q.1 ∧
        ∀ r ∈ T.vertices, r.2 = p.2 → p.1 < r.1 → q.1 ≤ r.1 := by
  let _ := T.vertices; rw [isDownChild]

/-- Decidable down-child relation in a `NonAmbiguousTree`. -/
instance instDecidableIsDownChild (T : NonAmbiguousTree) (p q : ℕ × ℕ) :
    Decidable (T.isDownChild p q) := by
  rw [isDownChild_def]
  infer_instance

/-- `q` is a child of `p` in `T` if `q` is either the right child or the down child of `p`. -/
@[expose] def isChild (T : NonAmbiguousTree) (p q : ℕ × ℕ) : Prop :=
  T.isRightChild p q ∨ T.isDownChild p q

theorem isChild_def (T : NonAmbiguousTree) (p q : ℕ × ℕ) :
    T.isChild p q ↔ T.isRightChild p q ∨ T.isDownChild p q := by
  let _ := T.vertices; rw [isChild]

/-- Decidable child relation in a `NonAmbiguousTree`. -/
instance instDecidableIsChild (T : NonAmbiguousTree) (p q : ℕ × ℕ) :
    Decidable (T.isChild p q) := by
  rw [isChild_def]
  infer_instance

/-- A vertex of a non-ambiguous tree is a leaf if it has no vertices strictly to its right in the
same row and no vertices strictly below it in the same column. -/
@[expose] def isLeaf (T : NonAmbiguousTree) (p : ℕ × ℕ) : Prop :=
  p ∈ T.vertices ∧
    (∀ q ∈ T.vertices, q.1 = p.1 → q.2 ≤ p.2) ∧
    (∀ q ∈ T.vertices, q.2 = p.2 → q.1 ≤ p.1)

theorem isLeaf_def (T : NonAmbiguousTree) (p : ℕ × ℕ) :
    T.isLeaf p ↔
      p ∈ T.vertices ∧
        (∀ q ∈ T.vertices, q.1 = p.1 → q.2 ≤ p.2) ∧
        (∀ q ∈ T.vertices, q.2 = p.2 → q.1 ≤ p.1) := by
  let _ := T.vertices; rw [isLeaf]

/-- Decidable leaf predicate on a `NonAmbiguousTree`. -/
instance instDecidableIsLeaf (T : NonAmbiguousTree) (p : ℕ × ℕ) : Decidable (T.isLeaf p) := by
  rw [isLeaf_def]
  infer_instance

/-- A complete non-ambiguous matrix (CNM) of size `n`, represented by its finite set of
occupied entries in `Fin n × Fin n`. -/
@[ext]
structure CNM (n : ℕ) where
  /-- A CNM has positive size `0 < n`. -/
  pos : 0 < n
  /-- The finite set of occupied entries `(i, j)` of the matrix. -/
  vertices : Finset (Fin n × Fin n)
  /-- The top-left root `(0, 0)` is occupied. -/
  root_mem : (⟨0, pos⟩, ⟨0, pos⟩) ∈ vertices
  /-- Every non-root entry has a precursor either strictly to its left in the same row, or
  strictly above it in the same column, but not both. -/
  nonAmbiguous : ∀ p ∈ vertices, p ≠ (⟨0, pos⟩, ⟨0, pos⟩) →
    Xor (∃ r ∈ vertices, r.1 = p.1 ∧ r.2 < p.2)
      (∃ r ∈ vertices, r.2 = p.2 ∧ r.1 < p.1)
  /-- Completeness: an entry has a vertex strictly to its right in the same row if and only if
  it has a vertex strictly below it in the same column. -/
  complete : ∀ p ∈ vertices,
    (∃ q ∈ vertices, q.1 = p.1 ∧ p.2 < q.2) ↔
    (∃ q ∈ vertices, q.2 = p.2 ∧ p.1 < q.1)
  /-- Every row contains at least one occupied entry. -/
  row_nonempty : ∀ i : Fin n, ∃ j : Fin n, (i, j) ∈ vertices
  /-- Every column contains at least one occupied entry. -/
  col_nonempty : ∀ j : Fin n, ∃ i : Fin n, (i, j) ∈ vertices

namespace CNM

section Exposed

variable {n : ℕ}

/-- `SetLike` instance viewing a `CNM n` as a subset of `Fin n × Fin n`. -/
instance : SetLike (CNM n) (Fin n × Fin n) where
  coe M := (M.vertices : Set (Fin n × Fin n))
  coe_injective _ _ h := by
    ext p
    exact Set.ext_iff.mp h p

@[simp]
theorem mem_iff {M : CNM n} {p : Fin n × Fin n} : p ∈ M ↔ p ∈ M.vertices :=
  Iff.rfl

/-- Decidable membership in a `CNM n`. -/
instance instDecidableMem (M : CNM n) (p : Fin n × Fin n) : Decidable (p ∈ M) :=
  inferInstanceAs (Decidable (p ∈ M.vertices))

/-- Decidable equality on `CNM n`. -/
instance : DecidableEq (CNM n) :=
  fun M₁ M₂ ↦ decidable_of_iff (M₁.vertices = M₂.vertices) CNM.ext_iff.symm

/-- There are no `0 × 0` complete non-ambiguous matrices. -/
instance : IsEmpty (CNM 0) :=
  ⟨fun M ↦ Nat.lt_irrefl 0 M.pos⟩

/-- Decidable predicate characterizing the vertex sets of `n × n` CNMs for `0 < n`. -/
@[expose] def isCNMSet {n : ℕ} (h : 0 < n) (S : Finset (Fin n × Fin n)) : Prop :=
  ((⟨0, h⟩ : Fin n), (⟨0, h⟩ : Fin n)) ∈ S ∧
  (∀ p ∈ S, p ≠ ((⟨0, h⟩ : Fin n), (⟨0, h⟩ : Fin n)) →
    Xor (∃ r ∈ S, r.1 = p.1 ∧ r.2 < p.2)
      (∃ r ∈ S, r.2 = p.2 ∧ r.1 < p.1)) ∧
  (∀ p ∈ S,
    (∃ q ∈ S, q.1 = p.1 ∧ p.2 < q.2) ↔
    (∃ q ∈ S, q.2 = p.2 ∧ p.1 < q.1)) ∧
  (∀ i : Fin n, ∃ j : Fin n, (i, j) ∈ S) ∧
  (∀ j : Fin n, ∃ i : Fin n, (i, j) ∈ S)

/-- Decidable instance for `CNM.isCNMSet`. -/
instance instDecidableIsCNMSet {n : ℕ} (h : 0 < n) (S : Finset (Fin n × Fin n)) :
    Decidable (isCNMSet h S) := by
  unfold isCNMSet
  infer_instance

/-- `Fintype` instance on `CNM n` via the bijection with
`{S : Finset (Fin n × Fin n) // isCNMSet h S}`. -/
instance instFintype (n : ℕ) : Fintype (CNM n) :=
  if h : 0 < n then
    Fintype.ofEquiv {S : Finset (Fin n × Fin n) // isCNMSet h S}
      { toFun := fun ⟨S, h1, h2, h3, h4, h5⟩ ↦ ⟨h, S, h1, h2, h3, h4, h5⟩
        invFun := fun M ↦ ⟨M.vertices, M.root_mem, M.nonAmbiguous, M.complete,
          M.row_nonempty, M.col_nonempty⟩
        left_inv := fun ⟨_, _, _, _, _, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
  else
    @Fintype.ofIsEmpty (CNM n) ⟨fun M ↦ h M.pos⟩

/-- Constructor for concrete `CNM` values from a finite vertex set passing `isCNMSet`. -/
@[expose] def ofFinset {n : ℕ} (hpos : 0 < n) (S : Finset (Fin n × Fin n)) (h : isCNMSet hpos S) :
    CNM n :=
  ⟨hpos, S, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

@[simp]
theorem ofFinset_vertices {n : ℕ} (hpos : 0 < n) (S : Finset (Fin n × Fin n))
    (h : isCNMSet hpos S) : (ofFinset hpos S h).vertices = S := by
  rw [ofFinset]

/-- The root `(0, 0)` of a CNM `M`. -/
@[expose] def root (M : CNM n) : Fin n × Fin n :=
  (⟨0, M.pos⟩, ⟨0, M.pos⟩)

theorem root_def (M : CNM n) : M.root = (⟨0, M.pos⟩, ⟨0, M.pos⟩) := by
  let _ := M.pos; rw [root]

@[simp]
theorem root_fst_val (M : CNM n) : M.root.1.val = 0 := by
  rw [M.root_def]

@[simp]
theorem root_snd_val (M : CNM n) : M.root.2.val = 0 := by
  rw [M.root_def]

@[simp]
theorem root_mem_vertices (M : CNM n) : M.root ∈ M.vertices :=
  M.root_mem

/-- A vertex `p` of a CNM `M` is a leaf if it is the rightmost vertex in its row and the
bottommost vertex in its column. -/
@[expose] def isLeaf (M : CNM n) (p : Fin n × Fin n) : Prop :=
  p ∈ M.vertices ∧
    (∀ q ∈ M.vertices, q.1 = p.1 → q.2 ≤ p.2) ∧
    (∀ q ∈ M.vertices, q.2 = p.2 → q.1 ≤ p.1)

theorem isLeaf_def (M : CNM n) (p : Fin n × Fin n) :
    M.isLeaf p ↔
      p ∈ M.vertices ∧
        (∀ q ∈ M.vertices, q.1 = p.1 → q.2 ≤ p.2) ∧
        (∀ q ∈ M.vertices, q.2 = p.2 → q.1 ≤ p.1) := by
  let _ := M.vertices; rw [isLeaf]

/-- Decidable leaf predicate on a `CNM n`. -/
instance instDecidableIsLeaf (M : CNM n) (p : Fin n × Fin n) : Decidable (M.isLeaf p) := by
  rw [isLeaf_def]
  infer_instance

theorem isLeaf_mem {M : CNM n} {p : Fin n × Fin n} (h : M.isLeaf p) : p ∈ M.vertices :=
  h.1

/-- An occupied entry of a CNM is a leaf if and only if it is the rightmost occupied entry in
its row. -/
theorem isLeaf_iff_rightmost {M : CNM n} {p : Fin n × Fin n} (hp : p ∈ M.vertices) :
    M.isLeaf p ↔ ∀ q ∈ M.vertices, q.1 = p.1 → q.2 ≤ p.2 := by
  rw [isLeaf_def]
  refine ⟨fun h ↦ h.2.1, fun hR ↦ ⟨hp, hR, ?_⟩⟩
  have hnoR : ¬ ∃ q ∈ M.vertices, q.1 = p.1 ∧ p.2 < q.2 := by
    push Not
    exact hR
  have hnoD : ¬ ∃ q ∈ M.vertices, q.2 = p.2 ∧ p.1 < q.1 :=
    fun h ↦ hnoR ((M.complete p hp).mpr h)
  push Not at hnoD
  exact hnoD

/-- An occupied entry of a CNM is a leaf if and only if it is the bottommost occupied entry in
its column. -/
theorem isLeaf_iff_bottommost {M : CNM n} {p : Fin n × Fin n} (hp : p ∈ M.vertices) :
    M.isLeaf p ↔ ∀ q ∈ M.vertices, q.2 = p.2 → q.1 ≤ p.1 := by
  rw [isLeaf_def]
  refine ⟨fun h ↦ h.2.2, fun hD ↦ ⟨hp, ?_, hD⟩⟩
  have hnoD : ¬ ∃ q ∈ M.vertices, q.2 = p.2 ∧ p.1 < q.1 := by
    push Not
    exact hD
  have hnoR : ¬ ∃ q ∈ M.vertices, q.1 = p.1 ∧ p.2 < q.2 :=
    fun h ↦ hnoD ((M.complete p hp).mp h)
  push Not at hnoR
  exact hnoR

/-- Every row of a CNM contains a unique leaf. -/
theorem existsUnique_leaf_in_row (M : CNM n) (i : Fin n) : ∃! j : Fin n, M.isLeaf (i, j) := by
  let S := M.vertices.filter (fun p ↦ p.1 = i)
  have hS : S.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := M.row_nonempty i
    exact ⟨(i, j₀), Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩
  obtain ⟨p, hpS, hmax⟩ := S.exists_max_image Prod.snd hS
  rcases Finset.mem_filter.mp hpS with ⟨hp, hp1⟩
  refine ⟨p.2, ?_, fun j hj ↦ ?_⟩
  · dsimp only
    have hmem : (i, p.2) ∈ M.vertices := hp1 ▸ hp
    rw [isLeaf_iff_rightmost hmem]
    intro q hq hq1
    exact hmax q (Finset.mem_filter.mpr ⟨hq, hq1⟩)
  · have hmem : (i, p.2) ∈ M.vertices := hp1 ▸ hp
    exact le_antisymm
      (hmax (i, j) (Finset.mem_filter.mpr ⟨hj.1, rfl⟩))
      (hj.2.1 (i, p.2) hmem rfl)

/-- Every column of a CNM contains a unique leaf. -/
theorem existsUnique_leaf_in_col (M : CNM n) (j : Fin n) : ∃! i : Fin n, M.isLeaf (i, j) := by
  let S := M.vertices.filter (fun p ↦ p.2 = j)
  have hS : S.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := M.col_nonempty j
    exact ⟨(i₀, j), Finset.mem_filter.mpr ⟨hi₀, rfl⟩⟩
  obtain ⟨p, hpS, hmax⟩ := S.exists_max_image Prod.fst hS
  rcases Finset.mem_filter.mp hpS with ⟨hp, hp2⟩
  refine ⟨p.1, ?_, fun i hi ↦ ?_⟩
  · dsimp only
    have hmem : (p.1, j) ∈ M.vertices := hp2 ▸ hp
    rw [isLeaf_iff_bottommost hmem]
    intro q hq hq2
    exact hmax q (Finset.mem_filter.mpr ⟨hq, hq2⟩)
  · have hmem : (p.1, j) ∈ M.vertices := hp2 ▸ hp
    exact le_antisymm
      (hmax (i, j) (Finset.mem_filter.mpr ⟨hi.1, rfl⟩))
      (hi.2.2 (p.1, j) hmem rfl)

/-- The column index of the unique leaf in row `i` of a CNM `M`. -/
@[expose] def leafCol (M : CNM n) (i : Fin n) : Fin n :=
  ((M.vertices.filter (fun p ↦ p.1 = i)).image Prod.snd).max' <| by
    obtain ⟨j, hj⟩ := M.row_nonempty i
    exact ⟨j, Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hj, rfl⟩, rfl⟩⟩

/-- The row index of the unique leaf in column `j` of a CNM `M`. -/
@[expose] def leafRow (M : CNM n) (j : Fin n) : Fin n :=
  ((M.vertices.filter (fun p ↦ p.2 = j)).image Prod.fst).max' <| by
    obtain ⟨i, hi⟩ := M.col_nonempty j
    exact ⟨i, Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨hi, rfl⟩, rfl⟩⟩

theorem isLeaf_leafCol (M : CNM n) (i : Fin n) : M.isLeaf (i, M.leafCol i) := by
  have hmem' : M.leafCol i ∈ (M.vertices.filter (fun p ↦ p.1 = i)).image Prod.snd :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem' with ⟨p, hp, hpeq⟩
  rcases Finset.mem_filter.mp hp with ⟨hpv, hp1⟩
  have hmem : (i, M.leafCol i) ∈ M.vertices := by
    have : p = (i, M.leafCol i) := Prod.ext hp1 hpeq
    exact this ▸ hpv
  rw [isLeaf_iff_rightmost hmem]
  intro q hq hq1
  exact Finset.le_max' _ q.2
    (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq1⟩, rfl⟩)

theorem isLeaf_leafRow (M : CNM n) (j : Fin n) : M.isLeaf (M.leafRow j, j) := by
  have hmem' : M.leafRow j ∈ (M.vertices.filter (fun p ↦ p.2 = j)).image Prod.fst :=
    Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem' with ⟨p, hp, hpeq⟩
  rcases Finset.mem_filter.mp hp with ⟨hpv, hp2⟩
  have hmem : (M.leafRow j, j) ∈ M.vertices := by
    have : p = (M.leafRow j, j) := Prod.ext hpeq hp2
    exact this ▸ hpv
  rw [isLeaf_iff_bottommost hmem]
  intro q hq hq2
  exact Finset.le_max' _ q.1
    (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hq2⟩, rfl⟩)

/-- The associated permutation `π(M) ∈ Equiv.Perm (Fin n)` of a CNM `M`, mapping each row `i`
to the unique column `j` such that `(i, j)` is a leaf of `M`. -/
@[expose] def perm (M : CNM n) : Equiv.Perm (Fin n) where
  toFun := M.leafCol
  invFun := M.leafRow
  left_inv i :=
    (M.existsUnique_leaf_in_col (M.leafCol i)).unique
      (M.isLeaf_leafRow (M.leafCol i)) (M.isLeaf_leafCol i)
  right_inv j :=
    (M.existsUnique_leaf_in_row (M.leafRow j)).unique
      (M.isLeaf_leafCol (M.leafRow j)) (M.isLeaf_leafRow j)

/-- An entry `(i, j)` is a leaf of `M` if and only if `M.perm i = j`. -/
theorem isLeaf_iff_perm_eq {M : CNM n} {i j : Fin n} : M.isLeaf (i, j) ↔ M.perm i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ M.isLeaf_leafCol i⟩
  exact (M.existsUnique_leaf_in_row i).unique (M.isLeaf_leafCol i) h

@[simp]
theorem isLeaf_perm (M : CNM n) (i : Fin n) : M.isLeaf (i, M.perm i) :=
  M.isLeaf_iff_perm_eq.mpr rfl

@[simp]
theorem isLeaf_symm_perm (M : CNM n) (j : Fin n) : M.isLeaf (M.perm.symm j, j) :=
  isLeaf_iff_perm_eq.mpr (M.perm.apply_symm_apply j)

theorem perm_mem_vertices (M : CNM n) (i : Fin n) : (i, M.perm i) ∈ M.vertices :=
  (M.isLeaf_perm i).1

theorem le_perm_of_mem {M : CNM n} {i j : Fin n} (h : (i, j) ∈ M.vertices) : j ≤ M.perm i :=
  (M.isLeaf_perm i).2.1 (i, j) h rfl

theorem le_perm_symm_of_mem {M : CNM n} {i j : Fin n} (h : (i, j) ∈ M.vertices) :
    i ≤ M.perm.symm j :=
  (M.isLeaf_symm_perm j).2.2 (i, j) h rfl

/-- A CNM `M` of size `n` is upper-diagonal if its associated permutation is the anti-diagonal
permutation `i ↦ i.rev` (equivalently, its leaf matrix is anti-diagonal). -/
@[expose] def IsUpperDiagonal (M : CNM n) : Prop :=
  ∀ i : Fin n, M.perm i = i.rev

theorem isUpperDiagonal_def (M : CNM n) : M.IsUpperDiagonal ↔ ∀ i : Fin n, M.perm i = i.rev := by
  let _ := M.vertices; rw [IsUpperDiagonal]

/-- Decidable predicate for upper-diagonal CNMs. -/
instance instDecidableIsUpperDiagonal (M : CNM n) : Decidable M.IsUpperDiagonal := by
  rw [isUpperDiagonal_def]
  infer_instance

end Exposed

end CNM

/-- The `k`-th position along the second diagonal of an `n × n` matrix, indexed from bottom-left
`(n - 2, 0)` (`k = 0`) up-right to `(0, n - 2)` (`k = n - 2`). -/
@[expose] def secondDiagPos (n : ℕ) (k : Fin (n - 1)) : Fin n × Fin n :=
  (⟨n - 2 - k.val, by have := k.isLt; omega⟩, ⟨k.val, by have := k.isLt; omega⟩)

@[simp]
theorem secondDiagPos_fst_val (n : ℕ) (k : Fin (n - 1)) :
    (secondDiagPos n k).1.val = n - 2 - k.val := by
  rw [secondDiagPos]

@[simp]
theorem secondDiagPos_snd_val (n : ℕ) (k : Fin (n - 1)) :
    (secondDiagPos n k).2.val = k.val := by
  rw [secondDiagPos]

namespace CNM

/-- The `k`-th entry along the second diagonal of a CNM `M`, returning `true` if
`secondDiagPos n k` is occupied in `M` and `false` otherwise. -/
@[expose] def secondDiagEntry {n : ℕ} (M : CNM n) (k : Fin (n - 1)) : Bool :=
  decide (secondDiagPos n k ∈ M.vertices)

@[simp]
theorem secondDiagEntry_eq_true {n : ℕ} (M : CNM n) (k : Fin (n - 1)) :
    M.secondDiagEntry k = true ↔ secondDiagPos n k ∈ M.vertices :=
  decide_eq_true_iff (p := secondDiagPos n k ∈ M.vertices)

@[simp]
theorem secondDiagEntry_eq_false {n : ℕ} (M : CNM n) (k : Fin (n - 1)) :
    M.secondDiagEntry k = false ↔ secondDiagPos n k ∉ M.vertices :=
  decide_eq_false_iff_not (p := secondDiagPos n k ∈ M.vertices)

end CNM

end NonAmbiguousTree

end

public section

namespace NonAmbiguousTree

/-- The finite set of children of a vertex `p` in `T`. -/
def children (T : NonAmbiguousTree) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  T.vertices.filter (T.isChild p)

@[simp]
theorem mem_children {T : NonAmbiguousTree} {p q : ℕ × ℕ} :
    q ∈ T.children p ↔ T.isChild p q := by
  simp only [children, Finset.mem_filter, and_iff_right_iff_imp]
  rintro (h | h)
  · exact h.2.1
  · exact h.2.1

/-- The finite set of leaves of a non-ambiguous tree. -/
def leaves (T : NonAmbiguousTree) : Finset (ℕ × ℕ) :=
  T.vertices.filter T.isLeaf

@[simp]
theorem mem_leaves {T : NonAmbiguousTree} {p : ℕ × ℕ} : p ∈ T.leaves ↔ T.isLeaf p := by
  simp only [leaves, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun h ↦ h.1

/-- The finite set of internal (non-leaf) vertices of a non-ambiguous tree. -/
def internals (T : NonAmbiguousTree) : Finset (ℕ × ℕ) :=
  T.vertices.filter (fun p ↦ ¬ T.isLeaf p)

@[simp]
theorem mem_internals {T : NonAmbiguousTree} {p : ℕ × ℕ} :
    p ∈ T.internals ↔ p ∈ T.vertices ∧ ¬ T.isLeaf p :=
  Finset.mem_filter

namespace CNM

section Operations

variable {n : ℕ}

/-- The binary `n × n` matrix associated to a CNM `M`, with `1` at occupied entries and `0`
elsewhere. -/
def toMatrix (M : CNM n) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if (i, j) ∈ M.vertices then 1 else 0

@[simp]
theorem toMatrix_apply (M : CNM n) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    M.toMatrix R i j = if (i, j) ∈ M.vertices then 1 else 0 := by
  let _ := M.vertices; rw [toMatrix, Matrix.of_apply]

theorem toMatrix_apply_of_mem {M : CNM n} (R : Type*) [Zero R] [One R] {i j : Fin n}
    (h : (i, j) ∈ M.vertices) : M.toMatrix R i j = 1 := by
  simp [h]

theorem toMatrix_apply_of_not_mem {M : CNM n} (R : Type*) [Zero R] [One R] {i j : Fin n}
    (h : (i, j) ∉ M.vertices) : M.toMatrix R i j = 0 := by
  simp [h]

/-- The finite set of leaves of a CNM `M`. -/
def leaves (M : CNM n) : Finset (Fin n × Fin n) :=
  M.vertices.filter M.isLeaf

@[simp]
theorem mem_leaves {M : CNM n} {p : Fin n × Fin n} : p ∈ M.leaves ↔ M.isLeaf p := by
  simp only [leaves, Finset.mem_filter, and_iff_right_iff_imp]
  exact isLeaf_mem

theorem leaves_subset_vertices (M : CNM n) : M.leaves ⊆ M.vertices :=
  Finset.filter_subset _ M.vertices

/-- The finite set of internal (non-leaf) vertices of a CNM `M`. -/
def internals (M : CNM n) : Finset (Fin n × Fin n) :=
  M.vertices.filter (fun p ↦ ¬ M.isLeaf p)

@[simp]
theorem mem_internals {M : CNM n} {p : Fin n × Fin n} :
    p ∈ M.internals ↔ p ∈ M.vertices ∧ ¬ M.isLeaf p :=
  Finset.mem_filter

theorem internals_subset_vertices (M : CNM n) : M.internals ⊆ M.vertices :=
  Finset.filter_subset _ M.vertices

/-- The leaf matrix `p(M)` of a CNM `M`, obtained by setting all non-leaf entries to `0`. -/
def leafMatrix (M : CNM n) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if M.isLeaf (i, j) then 1 else 0

@[simp]
theorem leafMatrix_apply (M : CNM n) (R : Type*) [Zero R] [One R] (i j : Fin n) :
    M.leafMatrix R i j = if M.isLeaf (i, j) then 1 else 0 := by
  let _ := M.vertices; rw [leafMatrix, Matrix.of_apply]

/-- The leaf matrix of a CNM `M` equals the permutation matrix of its associated permutation
`M.perm`. -/
theorem leafMatrix_eq_permMatrix (M : CNM n) (R : Type*) [Zero R] [One R] :
    M.leafMatrix R = M.perm.permMatrix R := by
  let _ := M.vertices
  ext i j
  simp [leafMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    isLeaf_iff_perm_eq, eq_comm]

/-- `p` is the left parent of `q` in `M` if `q` is the nearest occupied entry strictly to the
right of `p` in the same row. -/
def isLeftParent (M : CNM n) (p q : Fin n × Fin n) : Prop :=
  p ∈ M.vertices ∧ q ∈ M.vertices ∧ q.1 = p.1 ∧ p.2 < q.2 ∧
    ∀ r ∈ M.vertices, r.1 = p.1 → p.2 < r.2 → q.2 ≤ r.2

theorem isLeftParent_def (M : CNM n) (p q : Fin n × Fin n) :
    M.isLeftParent p q ↔
      p ∈ M.vertices ∧ q ∈ M.vertices ∧ q.1 = p.1 ∧ p.2 < q.2 ∧
        ∀ r ∈ M.vertices, r.1 = p.1 → p.2 < r.2 → q.2 ≤ r.2 := by
  let _ := M.vertices; rw [isLeftParent]

/-- Decidable left-parent relation on `CNM n`. -/
instance instDecidableIsLeftParent (M : CNM n) (p q : Fin n × Fin n) :
    Decidable (M.isLeftParent p q) := by
  rw [isLeftParent_def]
  infer_instance

/-- `p` is the upward parent of `q` in `M` if `q` is the nearest occupied entry strictly below
`p` in the same column. -/
def isUpParent (M : CNM n) (p q : Fin n × Fin n) : Prop :=
  p ∈ M.vertices ∧ q ∈ M.vertices ∧ q.2 = p.2 ∧ p.1 < q.1 ∧
    ∀ r ∈ M.vertices, r.2 = p.2 → p.1 < r.1 → q.1 ≤ r.1

theorem isUpParent_def (M : CNM n) (p q : Fin n × Fin n) :
    M.isUpParent p q ↔
      p ∈ M.vertices ∧ q ∈ M.vertices ∧ q.2 = p.2 ∧ p.1 < q.1 ∧
        ∀ r ∈ M.vertices, r.2 = p.2 → p.1 < r.1 → q.1 ≤ r.1 := by
  let _ := M.vertices; rw [isUpParent]

/-- Decidable upward-parent relation on `CNM n`. -/
instance instDecidableIsUpParent (M : CNM n) (p q : Fin n × Fin n) :
    Decidable (M.isUpParent p q) := by
  rw [isUpParent_def]
  infer_instance

/-- `p` is the parent of `q` in `M` if `p` is either the left parent or the upward parent of
`q`. -/
def isParent (M : CNM n) (p q : Fin n × Fin n) : Prop :=
  M.isLeftParent p q ∨ M.isUpParent p q

theorem isParent_def (M : CNM n) (p q : Fin n × Fin n) :
    M.isParent p q ↔ M.isLeftParent p q ∨ M.isUpParent p q := by
  let _ := M.vertices; rw [isParent]

/-- Decidable parent relation on `CNM n`. -/
instance instDecidableIsParent (M : CNM n) (p q : Fin n × Fin n) :
    Decidable (M.isParent p q) := by
  rw [isParent_def]
  infer_instance

/-- The transpose of a complete non-ambiguous matrix `M`, obtained by swapping row and column
indices `(i, j) ↦ (j, i)`. -/
def transpose (M : CNM n) : CNM n :=
  let verts : Finset (Fin n × Fin n) := M.vertices.image Prod.swap
  have hswap : ∀ i j : Fin n, (i, j) ∈ verts ↔ (j, i) ∈ M.vertices := fun i j ↦ by
    simp only [verts, Finset.mem_image, Prod.swap_prod_mk, Prod.exists]
    exact ⟨fun ⟨_, _, hab, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hab,
      fun hij ↦ ⟨j, i, hij, rfl⟩⟩
  have hex : ∀ P : Fin n → Fin n → Prop,
      (∃ r ∈ verts, P r.1 r.2) ↔ (∃ r ∈ M.vertices, P r.2 r.1) := fun P ↦
    ⟨fun ⟨⟨u, v⟩, h, hp⟩ ↦ ⟨(v, u), (hswap u v).mp h, hp⟩,
     fun ⟨⟨u, v⟩, h, hp⟩ ↦ ⟨(v, u), (hswap v u).mpr h, hp⟩⟩
  { pos := M.pos
    vertices := verts
    root_mem := (hswap _ _).mpr M.root_mem
    nonAmbiguous := fun ⟨b, a⟩ hp hne ↦ by
      have hne' : (a, b) ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) := fun h ↦
        hne (by obtain ⟨h1, h2⟩ := Prod.mk.inj h; exact Prod.ext h2 h1)
      dsimp only
      rw [hex (fun x y ↦ x = b ∧ y < a), hex (fun x y ↦ y = a ∧ x < b)]
      exact (M.nonAmbiguous (a, b) ((hswap b a).mp hp) hne').symm
    complete := fun ⟨b, a⟩ hp ↦ by
      dsimp only
      rw [hex (fun x y ↦ x = b ∧ a < y), hex (fun x y ↦ y = a ∧ b < x)]
      exact (M.complete (a, b) ((hswap b a).mp hp)).symm
    row_nonempty := fun i ↦ let ⟨j, hj⟩ := M.col_nonempty i; ⟨j, (hswap i j).mpr hj⟩
    col_nonempty := fun j ↦ let ⟨i, hi⟩ := M.row_nonempty j; ⟨i, (hswap i j).mpr hi⟩ }

@[simp]
theorem mem_transpose_iff (M : CNM n) (i j : Fin n) :
    (i, j) ∈ M.transpose.vertices ↔ (j, i) ∈ M.vertices := by
  change (i, j) ∈ M.vertices.image Prod.swap ↔ _
  simp only [Finset.mem_image, Prod.swap_prod_mk, Prod.exists]
  exact ⟨fun ⟨_, _, hab, h⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact hab,
    fun hij ↦ ⟨j, i, hij, rfl⟩⟩

@[simp]
theorem transpose_transpose (M : CNM n) : M.transpose.transpose = M := by
  ext ⟨i, j⟩
  simp [mem_transpose_iff]

theorem isLeaf_transpose_iff (M : CNM n) (i j : Fin n) :
    M.transpose.isLeaf (i, j) ↔ M.isLeaf (j, i) := by
  simp only [CNM.isLeaf_def, mem_transpose_iff, Prod.forall]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun a b hab hb ↦ h3 b a hab hb, fun a b hab ha ↦ h2 b a hab ha⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun a b hab ha ↦ h3 b a hab ha, fun a b hab hb ↦ h2 b a hab hb⟩⟩

@[simp]
theorem transpose_perm (M : CNM n) : M.transpose.perm = M.perm.symm :=
  Equiv.Perm.ext fun i ↦ by
    rw [← CNM.isLeaf_iff_perm_eq, isLeaf_transpose_iff]
    exact M.isLeaf_symm_perm i

end Operations

end CNM

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
