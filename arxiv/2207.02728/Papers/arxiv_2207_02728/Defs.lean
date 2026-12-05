module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chelsea Edmonds and Lawrence C. Paulson, "Formalising Fisher's Inequality: Formal Linear Algebraic
Proof Techniques in Combinatorics", arXiv:2207.02728 (v1, ITP 2022, DOI 10.4230/LIPIcs.ITP.2022.11),
https://arxiv.org/abs/2207.02728. Original paper copyright (c) 2022 Chelsea Edmonds and
Lawrence C. Paulson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Core Definitions for Formalising Fisher's Inequality (`arXiv:2207.02728v1`)

Shared definitions, predicates, carriers, and `@[simp]` / `_def` / `_iff` interfaces for Edmonds and
Paulson (2022), *Formalising Fisher's Inequality: Formal Linear Algebraic Proof Techniques in
Combinatorics* (`arXiv:2207.02728v1`, ITP 2022):

- **Incidence systems and design classes** (Sections 2.1, 3.1–3.2, 6.3): `IsOrderedIncidence`,
  `IsSimpleBlocks`, `IsOrderedDesign`, `IsIncompleteBlocks`, `repNumber`, `pointsIndex`,
  `pairIndex`, `interSize`, `IsConstIntersect`, `IsPairwiseBalanced`, `IsRegularPBD`, `IsBIBD`,
  `IsOddTown`.
- **Incidence matrices, `0`-`1` lifting, and reverse construction** (Sections 2.1, 3.3–3.4, 6.1):
  `incMatOf`, `incVecOf`, `IsZeroOneMatrix`, `ofZeroNeqOne`, `lift01Mat`, `vecToBlock`,
  `matToBlocks`, `matRepNum`, `matBlockSize`, `matPairIndex`, `matInterNum`.
- **Complements, isomorphisms, duals, and `Configuration` carriers** (Sections 3.5–3.6):
  `complementBlocks`, `IncidenceIso`, `dualPoints`, `dualBlocks`, `OrderedPoint`, `OrderedBlock`,
  `orderedMembership`.
- **Multi-row and multi-column elementary operations** (Section 4.2): `addRowsToRow`,
  `addRowToRows`, `addColsToCol`, `addColToCols`.
-/

public section

namespace Papers.arxiv_2207_02728

open Matrix

/-! ### Ordered incidence systems and design predicates -/

section IncidenceDefs

variable {α : Type*}

/-- An ordered incidence system `(Vs, Bs)` consists of a duplicate-free point list `Vs` and a
block list `Bs` whose elements all belong to `Vs` (Definition 1, `ordered_inc_sys_locale.tex`). -/
class IsOrderedIncidence (Vs : List α) (Bs : List (Finset α)) : Prop where
  /-- The ordered point list has no duplicate points. -/
  nodup_points : Vs.Nodup
  /-- Every block in `Bs` is a subset of `Vs`. -/
  subset_points : ∀ B ∈ Bs, ∀ x ∈ B, x ∈ Vs

@[simp, grind =] lemma isOrderedIncidence_iff {Vs : List α} {Bs : List (Finset α)} :
    IsOrderedIncidence Vs Bs ↔ Vs.Nodup ∧ ∀ B ∈ Bs, ∀ x ∈ B, x ∈ Vs :=
  ⟨fun h ↦ ⟨h.nodup_points, h.subset_points⟩, fun ⟨hn, hs⟩ ↦ ⟨hn, hs⟩⟩

/-- A block collection `Bs` is *simple* if it contains no repeated blocks (Definition 1). -/
class IsSimpleBlocks (Bs : List (Finset α)) : Prop where
  /-- The ordered block list has no duplicate blocks. -/
  nodup_blocks : Bs.Nodup

@[simp, grind =] lemma isSimpleBlocks_iff {Bs : List (Finset α)} :
    IsSimpleBlocks Bs ↔ Bs.Nodup :=
  ⟨fun h ↦ h.nodup_blocks, fun h ↦ ⟨h⟩⟩

/-- An ordered *design* is an ordered incidence system with no empty blocks (Definition 1). -/
class IsOrderedDesign (Vs : List α) (Bs : List (Finset α)) : Prop extends
    IsOrderedIncidence Vs Bs where
  /-- Every block in `Bs` is nonempty. -/
  nonempty_blocks : ∀ B ∈ Bs, B.Nonempty

@[simp, grind =] lemma isOrderedDesign_iff {Vs : List α} {Bs : List (Finset α)} :
    IsOrderedDesign Vs Bs ↔ IsOrderedIncidence Vs Bs ∧ ∀ B ∈ Bs, B.Nonempty :=
  ⟨fun h ↦ ⟨h.toIsOrderedIncidence, h.nonempty_blocks⟩,
    fun ⟨hi, hn⟩ ↦ { toIsOrderedIncidence := hi, nonempty_blocks := hn }⟩

/-- An ordered incidence system has *incomplete blocks* if every block has size `< Vs.length`. -/
class IsIncompleteBlocks (Vs : List α) (Bs : List (Finset α)) : Prop where
  /-- Every block has cardinality strictly less than `Vs.length`. -/
  card_lt_length : ∀ B ∈ Bs, B.card < Vs.length

@[simp, grind =] lemma isIncompleteBlocks_iff {Vs : List α} {Bs : List (Finset α)} :
    IsIncompleteBlocks Vs Bs ↔ ∀ B ∈ Bs, B.card < Vs.length :=
  ⟨fun h ↦ h.card_lt_length, fun h ↦ ⟨h⟩⟩

/-- Replication number `r_x`: number of blocks in `Bs` containing `x`. -/
noncomputable def repNumber (Bs : List (Finset α)) (x : α) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin Bs.length ↦ x ∈ Bs[j]).card

lemma repNumber_def (Bs : List (Finset α)) (x : α) :
    repNumber Bs x = by
      classical exact (Finset.univ.filter fun j : Fin Bs.length ↦ x ∈ Bs[j]).card := by rfl

/-- Points index `λ_T`: number of blocks in `Bs` containing the subset `T`. -/
noncomputable def pointsIndex (Bs : List (Finset α)) (T : Finset α) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin Bs.length ↦ T ⊆ Bs[j]).card

lemma pointsIndex_def (Bs : List (Finset α)) (T : Finset α) :
    pointsIndex Bs T = by
      classical exact (Finset.univ.filter fun j : Fin Bs.length ↦ T ⊆ Bs[j]).card := by rfl

/-- Pairwise points index `λ_{x, y}`: number of blocks in `Bs` containing both `x` and `y`. -/
noncomputable def pairIndex (Bs : List (Finset α)) (x y : α) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin Bs.length ↦ x ∈ Bs[j] ∧ y ∈ Bs[j]).card

lemma pairIndex_def (Bs : List (Finset α)) (x y : α) :
    pairIndex Bs x y = by
      classical
      exact (Finset.univ.filter fun j : Fin Bs.length ↦ x ∈ Bs[j] ∧ y ∈ Bs[j]).card := by rfl

/-- Intersection size `|B₁ ∩ B₂|` without requiring `[DecidableEq α]`. -/
noncomputable def interSize (B₁ B₂ : Finset α) : ℕ := by classical exact (B₁ ∩ B₂).card

lemma interSize_def (B₁ B₂ : Finset α) :
    interSize B₁ B₂ = by classical exact (B₁ ∩ B₂).card := by rfl

/-- A block list `Bs` has *constant intersection number `m`* if distinct block positions
intersect in `m` points (`const_intersect_locale.tex`). -/
class IsConstIntersect (Bs : List (Finset α)) (m : ℕ) : Prop where
  /-- Any two distinct block indices have intersection size `m`. -/
  inter_card_eq : ∀ {i j : Fin Bs.length}, i ≠ j → interSize Bs[i] Bs[j] = m

@[simp, grind =] lemma isConstIntersect_iff {Bs : List (Finset α)} {m : ℕ} :
    IsConstIntersect Bs m ↔ ∀ {i j : Fin Bs.length}, i ≠ j → interSize Bs[i] Bs[j] = m :=
  ⟨fun h ↦ h.inter_card_eq, fun h ↦ ⟨h⟩⟩

/-- An ordered *pairwise balanced design* of index `lam` is an ordered design in which every pair
of distinct points in `Vs` lies in `lam` blocks of `Bs`. -/
class IsPairwiseBalanced (Vs : List α) (Bs : List (Finset α)) (lam : ℕ) : Prop extends
    IsOrderedDesign Vs Bs where
  /-- Every pair of distinct points in `Vs` occurs together in `lam` blocks. -/
  pairIndex_eq : ∀ {x y : α}, x ∈ Vs → y ∈ Vs → x ≠ y → pairIndex Bs x y = lam

@[simp, grind =] lemma isPairwiseBalanced_iff {Vs : List α} {Bs : List (Finset α)} {lam : ℕ} :
    IsPairwiseBalanced Vs Bs lam ↔
      IsOrderedDesign Vs Bs ∧
        ∀ {x y : α}, x ∈ Vs → y ∈ Vs → x ≠ y → pairIndex Bs x y = lam :=
  ⟨fun h ↦ ⟨h.toIsOrderedDesign, h.pairIndex_eq⟩,
    fun ⟨hd, hp⟩ ↦ { toIsOrderedDesign := hd, pairIndex_eq := hp }⟩

/-- A *regular pairwise balanced design* `(r, lam)` is a pairwise balanced design where every
point of `Vs` has replication number `r`. -/
class IsRegularPBD (Vs : List α) (Bs : List (Finset α)) (r lam : ℕ) : Prop extends
    IsPairwiseBalanced Vs Bs lam where
  /-- Every point in `Vs` has replication number `r`. -/
  repNumber_eq : ∀ {x : α}, x ∈ Vs → repNumber Bs x = r

@[simp, grind =] lemma isRegularPBD_iff {Vs : List α} {Bs : List (Finset α)} {r lam : ℕ} :
    IsRegularPBD Vs Bs r lam ↔
      IsPairwiseBalanced Vs Bs lam ∧ ∀ {x : α}, x ∈ Vs → repNumber Bs x = r :=
  ⟨fun h ↦ ⟨h.toIsPairwiseBalanced, h.repNumber_eq⟩,
    fun ⟨hp, hr⟩ ↦ { toIsPairwiseBalanced := hp, repNumber_eq := hr }⟩

/-- A `(k, lam)`-BIBD is a pairwise balanced design with uniform block size `k < Vs.length`. -/
class IsBIBD (Vs : List α) (Bs : List (Finset α)) (k lam : ℕ) : Prop extends
    IsPairwiseBalanced Vs Bs lam where
  /-- Every block in `Bs` has cardinality `k`. -/
  card_eq : ∀ {B : Finset α}, B ∈ Bs → B.card = k
  /-- Blocks are incomplete (`k < Vs.length`). -/
  incomplete : k < Vs.length

@[simp, grind =] lemma isBIBD_iff {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ} :
    IsBIBD Vs Bs k lam ↔
      IsPairwiseBalanced Vs Bs lam ∧
        (∀ {B : Finset α}, B ∈ Bs → B.card = k) ∧ k < Vs.length :=
  ⟨fun h ↦ ⟨h.toIsPairwiseBalanced, h.card_eq, h.incomplete⟩,
    fun ⟨hp, hc, hi⟩ ↦ { toIsPairwiseBalanced := hp, card_eq := hc, incomplete := hi }⟩

/-- An ordered Odd Town block collection (`odd_town_locale.tex`): every block has odd cardinality
and any two blocks at distinct positions intersect in an even number of points. -/
class IsOddTown (Bs : List (Finset α)) : Prop where
  /-- Every block in `Bs` has odd cardinality. -/
  odd_card : ∀ B ∈ Bs, Odd B.card
  /-- Any two blocks at distinct indices have even intersection size. -/
  even_inter : ∀ {i j : Fin Bs.length}, i ≠ j → Even (interSize Bs[i] Bs[j])

@[simp, grind =] lemma isOddTown_iff {Bs : List (Finset α)} :
    IsOddTown Bs ↔ (∀ B ∈ Bs, Odd B.card) ∧
      ∀ {i j : Fin Bs.length}, i ≠ j → Even (interSize Bs[i] Bs[j]) :=
  ⟨fun h ↦ ⟨h.odd_card, h.even_inter⟩, fun ⟨ho, he⟩ ↦ ⟨ho, he⟩⟩

end IncidenceDefs

/-! ### Incidence matrices, `0`-`1` matrices, lifting, and matrix counts -/

section MatrixDefs

variable {α : Type*}

/-- The `|Vs| × |Bs|` `0`-`1` incidence matrix of `(Vs, Bs)` over `R`
(Definition 2, `inc_mat_of.tex`). -/
noncomputable def incMatOf (R : Type*) [Zero R] [One R] (Vs : List α) (Bs : List (Finset α)) :
    Matrix (Fin Vs.length) (Fin Bs.length) R :=
  Matrix.of fun i j ↦ by classical exact if Vs[i] ∈ Bs[j] then 1 else 0

lemma incMatOf_def (R : Type*) [Zero R] [One R] (Vs : List α) (Bs : List (Finset α)) :
    incMatOf R Vs Bs =
      Matrix.of fun i j ↦ by classical exact if Vs[i] ∈ Bs[j] then 1 else 0 := by rfl

/-- Incidence vector of a single block `B` indexed by `Vs`. -/
noncomputable def incVecOf (R : Type*) [Zero R] [One R] (Vs : List α) (B : Finset α) :
    Fin Vs.length → R := fun i ↦ by classical exact if Vs[i] ∈ B then 1 else 0

lemma incVecOf_def (R : Type*) [Zero R] [One R] (Vs : List α) (B : Finset α) :
    incVecOf R Vs B = fun i ↦ by classical exact if Vs[i] ∈ B then 1 else 0 := by rfl

/-- A matrix `M` is a `0`-`1` matrix if every entry is equal to `0` or `1`
(`zero_one_matrix.tex`). -/
class IsZeroOneMatrix {m n R : Type*} [Zero R] [One R] (M : Matrix m n R) : Prop where
  /-- Every entry of `M` equals `0` or `1`. -/
  zero_or_one : ∀ i j, M i j = 0 ∨ M i j = 1

@[simp, grind =] lemma isZeroOneMatrix_iff {m n R : Type*} [Zero R] [One R] {M : Matrix m n R} :
    IsZeroOneMatrix M ↔ ∀ i j, M i j = 0 ∨ M i j = 1 :=
  ⟨fun h ↦ h.zero_or_one, fun h ↦ ⟨h⟩⟩

/-- Map `0 ↦ 0` and every nonzero element to `1` (`lift_01_mat.tex`). -/
noncomputable def ofZeroNeqOne {R S : Type*} [Zero R] [Zero S] [One S] (x : R) : S := by
  classical exact if x = 0 then 0 else 1

lemma ofZeroNeqOne_def {R S : Type*} [Zero R] [Zero S] [One S] (x : R) :
    ofZeroNeqOne (S := S) x = by classical exact if x = 0 then 0 else 1 := by rfl

/-- Lift a matrix entrywise via `ofZeroNeqOne` (`lift_01_mat.tex`). -/
noncomputable def lift01Mat {m n R S : Type*} [Zero R] [Zero S] [One S]
    (M : Matrix m n R) : Matrix m n S := M.map ofZeroNeqOne

lemma lift01Mat_def {m n R S : Type*} [Zero R] [Zero S] [One S] (M : Matrix m n R) :
    lift01Mat (S := S) M = M.map ofZeroNeqOne := by rfl

@[simp, grind =] lemma lift01Mat_apply {m n R S : Type*} [Zero R] [Zero S] [One S]
    (M : Matrix m n R) (i : m) (j : n) :
    lift01Mat (S := S) M i j = ofZeroNeqOne (M i j) := by rfl

/-- Convert an incidence vector `u : Fin v → R` back to the set of indices where `u i = 1`. -/
noncomputable def vecToBlock {v : ℕ} {R : Type*} [One R] (u : Fin v → R) : Finset (Fin v) := by
  classical exact Finset.univ.filter fun i ↦ u i = 1

lemma vecToBlock_def {v : ℕ} {R : Type*} [One R] (u : Fin v → R) :
    vecToBlock u = by classical exact Finset.univ.filter fun i ↦ u i = 1 := by rfl

/-- Reverse construction: list of blocks obtained from the columns of a matrix `M`. -/
noncomputable def matToBlocks {v b : ℕ} {R : Type*} [One R] (M : Matrix (Fin v) (Fin b) R) :
    List (Finset (Fin v)) := List.ofFn fun j ↦ vecToBlock (M.col j)

lemma matToBlocks_def {v b : ℕ} {R : Type*} [One R] (M : Matrix (Fin v) (Fin b) R) :
    matToBlocks M = List.ofFn fun j ↦ vecToBlock (M.col j) := by rfl

/-- Matrix replication number (`mat_rep_number.tex`): number of `1`s in row `i` of `M`. -/
noncomputable def matRepNum {m n R : Type*} [Fintype n] [One R] (M : Matrix m n R) (i : m) : ℕ := by
  classical exact (Finset.univ.filter fun j : n ↦ M i j = 1).card

lemma matRepNum_def {m n R : Type*} [Fintype n] [One R] (M : Matrix m n R) (i : m) :
    matRepNum M i = by classical exact (Finset.univ.filter fun j : n ↦ M i j = 1).card := by rfl

/-- Matrix block size: number of `1`s in column `j` of `M`. -/
noncomputable def matBlockSize {m n R : Type*} [Fintype m] [One R] (M : Matrix m n R) (j : n) : ℕ :=
  by classical exact (Finset.univ.filter fun i : m ↦ M i j = 1).card

lemma matBlockSize_def {m n R : Type*} [Fintype m] [One R] (M : Matrix m n R) (j : n) :
    matBlockSize M j = by classical exact (Finset.univ.filter fun i : m ↦ M i j = 1).card := by rfl

/-- Matrix pairwise points index: number of columns in which rows `i₁` and `i₂` both have `1`. -/
noncomputable def matPairIndex {m n R : Type*} [Fintype n] [One R] (M : Matrix m n R)
    (i₁ i₂ : m) : ℕ := by
  classical exact (Finset.univ.filter fun j : n ↦ M i₁ j = 1 ∧ M i₂ j = 1).card

lemma matPairIndex_def {m n R : Type*} [Fintype n] [One R] (M : Matrix m n R) (i₁ i₂ : m) :
    matPairIndex M i₁ i₂ = by
      classical exact (Finset.univ.filter fun j : n ↦ M i₁ j = 1 ∧ M i₂ j = 1).card := by rfl

/-- Matrix intersection number: number of rows with `1` in both columns `j₁` and `j₂`. -/
noncomputable def matInterNum {m n R : Type*} [Fintype m] [One R] (M : Matrix m n R)
    (j₁ j₂ : n) : ℕ := by
  classical exact (Finset.univ.filter fun i : m ↦ M i j₁ = 1 ∧ M i j₂ = 1).card

lemma matInterNum_def {m n R : Type*} [Fintype m] [One R] (M : Matrix m n R) (j₁ j₂ : n) :
    matInterNum M j₁ j₂ = by
      classical exact (Finset.univ.filter fun i : m ↦ M i j₁ = 1 ∧ M i j₂ = 1).card := by rfl

end MatrixDefs

/-! ### Complements, isomorphisms, duals, and `Configuration` carriers -/

section StructureDefs

variable {α β : Type*}

/-- Block list of the complement design `(Vs, {Vs \ B | B ∈ Bs})` (`mat_complement.tex`). -/
noncomputable def complementBlocks (Vs : List α) (Bs : List (Finset α)) : List (Finset α) := by
  classical exact Bs.map fun B ↦ Vs.toFinset \ B

lemma complementBlocks_def (Vs : List α) (Bs : List (Finset α)) :
    complementBlocks Vs Bs = by classical exact Bs.map fun B ↦ Vs.toFinset \ B := by rfl

/-- An isomorphism between two ordered incidence systems `(Vs₁, Bs₁)` and `(Vs₂, Bs₂)`. -/
@[ext] structure IncidenceIso (Vs₁ : List α) (Bs₁ : List (Finset α))
    (Vs₂ : List β) (Bs₂ : List (Finset β)) where
  /-- Bijection between point indices. -/
  pointEquiv : Fin Vs₁.length ≃ Fin Vs₂.length
  /-- Bijection between block indices. -/
  blockEquiv : Fin Bs₁.length ≃ Fin Bs₂.length
  /-- Preservation and reflection of point-block incidence. -/
  mem_iff : ∀ i j, Vs₁[i] ∈ Bs₁[j] ↔ Vs₂[pointEquiv i] ∈ Bs₂[blockEquiv j]

/-- Point list of the dual incidence system (`dual_design.tex`): `List.finRange Bs.length`. -/
def dualPoints (Bs : List (Finset α)) : List (Fin Bs.length) := List.finRange Bs.length

lemma dualPoints_def (Bs : List (Finset α)) : dualPoints Bs = List.finRange Bs.length := by rfl

/-- Block list of the dual incidence system (`dual_design.tex`): each point `x ∈ Vs` yields
`{j : Fin Bs.length | x ∈ Bs[j]}`. -/
noncomputable def dualBlocks (Vs : List α) (Bs : List (Finset α)) :
    List (Finset (Fin Bs.length)) := by
  classical exact Vs.map fun x ↦ Finset.univ.filter fun j : Fin Bs.length ↦ x ∈ Bs[j]

lemma dualBlocks_def (Vs : List α) (Bs : List (Finset α)) :
    dualBlocks Vs Bs = by
      classical exact Vs.map fun x ↦ Finset.univ.filter fun j : Fin Bs.length ↦ x ∈ Bs[j] := by rfl

/-- Point carrier for an ordered incidence system `(Vs, Bs)` indexing `Fin Vs.length`. -/
@[ext] structure OrderedPoint (Vs : List α) where
  /-- Index in the ordered point list `Vs`. -/
  idx : Fin Vs.length

/-- Block carrier for an ordered incidence system `(Vs, Bs)` indexing `Fin Bs.length`. -/
@[ext] structure OrderedBlock (Bs : List (Finset α)) where
  /-- Index in the ordered block list `Bs`. -/
  idx : Fin Bs.length

/-- Incidence relation between `OrderedPoint Vs` and `OrderedBlock Bs`:
`p ∈ b ↔ Vs[p.idx] ∈ Bs[b.idx]`. -/
@[expose, instance_reducible] def orderedMembership (Vs : List α) (Bs : List (Finset α)) :
    Membership (OrderedPoint Vs) (OrderedBlock Bs) :=
  ⟨fun b p ↦ Vs[p.idx] ∈ Bs[b.idx]⟩

lemma orderedMembership_def (Vs : List α) (Bs : List (Finset α)) :
    orderedMembership Vs Bs = ⟨fun b p ↦ Vs[p.idx] ∈ Bs[b.idx]⟩ := rfl

end StructureDefs

/-! ### Multi-row and multi-column elementary operations (Section 4.2) -/

section MultiRowColDefs

variable {m n R : Type*}

/-- Add `a • row l` to row `k` sequentially for every row index `l` in `ls`, folding from the right
to match Isabelle's `add_multiple_rows` (`add_mult_rows.tex`). -/
def addRowsToRow [Semiring R] [DecidableEq m] (a : R) (k : m) :
    List m → Matrix m n R → Matrix m n R
  | [], A => A
  | l :: ls, A =>
    let B := addRowsToRow a k ls A
    B.updateRow k (B k + a • B l)

/-- Add `a • row k` to row `l` sequentially for every row index `l` in `ls`. -/
def addRowToRows [Semiring R] [DecidableEq m] (a : R) (k : m) :
    List m → Matrix m n R → Matrix m n R
  | [], A => A
  | l :: ls, A =>
    let B := addRowToRows a k ls A
    B.updateRow l (B l + a • B k)

/-- Add `a • col l` to column `k` sequentially for every column index `l` in `ls`. -/
def addColsToCol [Semiring R] [DecidableEq n] (a : R) (k : n) :
    List n → Matrix m n R → Matrix m n R
  | [], A => A
  | l :: ls, A =>
    let B := addColsToCol a k ls A
    B.updateCol k (fun i ↦ B i k + a * B i l)

/-- Add `a • col k` to column `l` sequentially for every column index `l` in `ls`. -/
def addColToCols [Semiring R] [DecidableEq n] (a : R) (k : n) :
    List n → Matrix m n R → Matrix m n R
  | [], A => A
  | l :: ls, A =>
    let B := addColToCols a k ls A
    B.updateCol l (fun i ↦ B i l + a * B i k)

@[simp, grind =]
theorem addRowsToRow_nil [Semiring R] [DecidableEq m] (a : R) (k : m) (A : Matrix m n R) :
    addRowsToRow a k [] A = A := by rfl

@[simp, grind =]
theorem addRowsToRow_cons [Semiring R] [DecidableEq m] (a : R) (k l : m) (ls : List m)
    (A : Matrix m n R) :
    addRowsToRow a k (l :: ls) A =
      (addRowsToRow a k ls A).updateRow k
        ((addRowsToRow a k ls A) k + a • (addRowsToRow a k ls A) l) := by rfl

@[simp, grind =]
theorem addRowToRows_nil [Semiring R] [DecidableEq m] (a : R) (k : m) (A : Matrix m n R) :
    addRowToRows a k [] A = A := by rfl

@[simp, grind =]
theorem addRowToRows_cons [Semiring R] [DecidableEq m] (a : R) (k l : m) (ls : List m)
    (A : Matrix m n R) :
    addRowToRows a k (l :: ls) A =
      (addRowToRows a k ls A).updateRow l
        ((addRowToRows a k ls A) l + a • (addRowToRows a k ls A) k) := by rfl

@[simp, grind =]
theorem addColsToCol_nil [Semiring R] [DecidableEq n] (a : R) (k : n) (A : Matrix m n R) :
    addColsToCol a k [] A = A := by rfl

@[simp, grind =]
theorem addColsToCol_cons [Semiring R] [DecidableEq n] (a : R) (k l : n) (ls : List n)
    (A : Matrix m n R) :
    addColsToCol a k (l :: ls) A =
      (addColsToCol a k ls A).updateCol k
        (fun i ↦ (addColsToCol a k ls A) i k + a * (addColsToCol a k ls A) i l) := by rfl

@[simp, grind =]
theorem addColToCols_nil [Semiring R] [DecidableEq n] (a : R) (k : n) (A : Matrix m n R) :
    addColToCols a k [] A = A := by rfl

@[simp, grind =]
theorem addColToCols_cons [Semiring R] [DecidableEq n] (a : R) (k l : n) (ls : List n)
    (A : Matrix m n R) :
    addColToCols a k (l :: ls) A =
      (addColToCols a k ls A).updateCol l
        (fun i ↦ (addColToCols a k ls A) i l + a * (addColToCols a k ls A) i k) := by rfl

end MultiRowColDefs

end Papers.arxiv_2207_02728

end
