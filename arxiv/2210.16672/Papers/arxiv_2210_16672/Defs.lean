module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, "Tight Heffter arrays from
   finite fields", arXiv:2210.16672, https://arxiv.org/abs/2210.16672. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.HeffterSpace
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tight Heffter Arrays, Rank-One Arrays, Isomorphisms, and Multipliers

Formalizes Section 1 of Marco Buratti, *"Tight Heffter arrays from finite fields"*
(`arXiv:2210.16672`):

- Zero-sum finite sets over abelian groups (`IsZeroSumSet`) and tight Heffter arrays $H(m,n)$
  over an arbitrary additive group $G$ of order $2mn+1$ (`IsTightHeffterArray`), using ordered
  row and column sums via `List.ofFn`, together with the equivalence with
  `BlockDesign.IsGroupHalfSet` and `Finset.sum` when $G$ is abelian (`isTightHeffterArray_iff`),
  entry injectivity (`IsTightHeffterArray.injective_uncurry`), entry cardinality
  (`IsTightHeffterArray.card_matrixEntries`), and row/column size lower bounds $m, n \ge 3$.
- Rank-one matrices and rank-one Heffter arrays over a field (`IsRankOneMatrix`,
  `IsRankOneHeffterArray`), proving the equivalence between the row-multiple definition, the
  column-multiple characterization, outer-product decomposition $A_{i,j} = x_i y_j$, and
  `Matrix.rank A = 1`.
- Isomorphisms and automorphisms of Heffter arrays over arbitrary additive groups
  (`IsHeffterIsomorphism`, `IsHeffterAutomorphism`, `AreIsomorphicHeffterArrays`) and
  unit-scaling isomorphisms (`isHeffterIsomorphism_unitSmul`).
- Multipliers of a Heffter array over a ring with identity (`IsMultiplier`, `multiplierSubgroup`),
  invariance of the entry set under multipliers (`matrixEntries_unitSmul_eq_of_isMultiplier`), and
  the fact that $-1$ is never a multiplier of a tight Heffter array (`neg_one_not_isMultiplier`).
- Admissible pairs $(m,n)$ (`IsAdmissiblePair`) and the fact that every tight Heffter array over a
  finite field has admissible dimensions.
-/

public section

namespace Papers.arxiv_2210_16672

open Finset
open scoped Pointwise

/-! ### Section 1.1: Zero-Sum Sets, Matrix Entries, and Tight Heffter Arrays -/

section TightHeffterArray

variable {m n : ℕ}

section ZeroSumSet

variable {G : Type*} [AddCommGroup G]

/-- A finite subset `S : Finset G` of an additive commutative group `G` is *zero-sum*
(`main.tex:102-103`) if the sum of all elements of `S` equals `0`. -/
def IsZeroSumSet (S : Finset G) : Prop :=
  ∑ x ∈ S, x = 0

/-- Definitional unfolding of `IsZeroSumSet`. -/
lemma isZeroSumSet_def (S : Finset G) : IsZeroSumSet S ↔ ∑ x ∈ S, x = 0 :=
  Iff.rfl

/-- Simp characterization of `IsZeroSumSet`. -/
@[simp]
lemma isZeroSumSet_iff {S : Finset G} : IsZeroSumSet S ↔ ∑ x ∈ S, x = 0 :=
  Iff.rfl

end ZeroSumSet

/-- The finite set of all entries of an `m × n` matrix `A : Matrix (Fin m) (Fin n) α`. -/
def matrixEntries {α : Type*} [DecidableEq α] (A : Matrix (Fin m) (Fin n) α) : Finset α :=
  (univ : Finset (Fin m × Fin n)).image (Function.uncurry A)

/-- Definitional unfolding of `matrixEntries`. -/
lemma matrixEntries_def {α : Type*} [DecidableEq α] (A : Matrix (Fin m) (Fin n) α) :
    matrixEntries A = (univ : Finset (Fin m × Fin n)).image (Function.uncurry A) := by
  rfl

/-- Membership in `matrixEntries A`. -/
@[simp]
lemma mem_matrixEntries_iff {α : Type*} [DecidableEq α] {A : Matrix (Fin m) (Fin n) α} {x : α} :
    x ∈ matrixEntries A ↔ ∃ i : Fin m, ∃ j : Fin n, A i j = x := by
  simp [matrixEntries, Prod.exists, Function.uncurry]

/-- Every cell entry `A i j` belongs to `matrixEntries A`. -/
lemma entry_mem_matrixEntries {α : Type*} [DecidableEq α] (A : Matrix (Fin m) (Fin n) α)
    (i : Fin m) (j : Fin n) : A i j ∈ matrixEntries A :=
  mem_matrixEntries_iff.mpr ⟨i, j, rfl⟩

/-- The finite set of entries in row `i` of `A`. -/
def rowEntries {α : Type*} [DecidableEq α] (A : Matrix (Fin m) (Fin n) α) (i : Fin m) : Finset α :=
  (univ : Finset (Fin n)).image (A i)

/-- Definitional unfolding of `rowEntries`. -/
lemma rowEntries_def {α : Type*} [DecidableEq α] (A : Matrix (Fin m) (Fin n) α) (i : Fin m) :
    rowEntries A i = (univ : Finset (Fin n)).image (A i) := by
  rfl

/-- Membership in `rowEntries A i`. -/
@[simp]
lemma mem_rowEntries_iff {α : Type*} [DecidableEq α] {A : Matrix (Fin m) (Fin n) α}
    {i : Fin m} {x : α} :
    x ∈ rowEntries A i ↔ ∃ j : Fin n, A i j = x := by
  simp [rowEntries]

/-- The finite set of entries in column `j` of `A`. -/
def colEntries {α : Type*} [DecidableEq α] (A : Matrix (Fin m) (Fin n) α) (j : Fin n) : Finset α :=
  (univ : Finset (Fin m)).image (A · j)

/-- Definitional unfolding of `colEntries`. -/
lemma colEntries_def {α : Type*} [DecidableEq α] (A : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    colEntries A j = (univ : Finset (Fin m)).image (A · j) := by
  rfl

/-- Membership in `colEntries A j`. -/
@[simp]
lemma mem_colEntries_iff {α : Type*} [DecidableEq α] {A : Matrix (Fin m) (Fin n) α}
    {j : Fin n} {x : α} :
    x ∈ colEntries A j ↔ ∃ i : Fin m, A i j = x := by
  simp [colEntries]

/-- Row entries are contained in `matrixEntries A`. -/
lemma rowEntries_subset_matrixEntries {α : Type*} [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) (i : Fin m) :
    rowEntries A i ⊆ matrixEntries A := by
  intro x hx
  rcases mem_rowEntries_iff.mp hx with ⟨j, rfl⟩
  exact entry_mem_matrixEntries A i j

/-- Column entries are contained in `matrixEntries A`. -/
lemma colEntries_subset_matrixEntries {α : Type*} [DecidableEq α]
    (A : Matrix (Fin m) (Fin n) α) (j : Fin n) :
    colEntries A j ⊆ matrixEntries A := by
  intro x hx
  rcases mem_colEntries_iff.mp hx with ⟨i, rfl⟩
  exact entry_mem_matrixEntries A i j

section GeneralTightHeffterArray

variable {G : Type*} [AddGroup G]

/-- **Definition 1.1** (`main.tex:97-107`): A (tight) *Heffter array* $H(m,n)$ over an additive
group $G$ of order $2mn+1$ is an $m \times n$ matrix `A` over `G` whose entries form a half-set of
$G$ (`0 ∉ matrixEntries A`, `x ∈ matrixEntries A → -x ∉ matrixEntries A`, and every nonzero `x`
lies in `matrixEntries A ∪ -matrixEntries A`) and whose rows and columns are all zero-sum in matrix
order (`(List.ofFn (A i)).sum = 0` and `(List.ofFn (A · j)).sum = 0`). -/
def IsTightHeffterArray [Fintype G] [DecidableEq G] (A : Matrix (Fin m) (Fin n) G) : Prop :=
  Fintype.card G = 2 * m * n + 1 ∧
    ((0 : G) ∉ matrixEntries A ∧
      (∀ x ∈ matrixEntries A, -x ∉ matrixEntries A) ∧
      ∀ x : G, x ≠ 0 → x ∈ matrixEntries A ∨ -x ∈ matrixEntries A) ∧
    (∀ i : Fin m, (List.ofFn (A i)).sum = 0) ∧
    (∀ j : Fin n, (List.ofFn (A · j)).sum = 0)

/-- Definitional unfolding of `IsTightHeffterArray`. -/
lemma isTightHeffterArray_def [Fintype G] [DecidableEq G] (A : Matrix (Fin m) (Fin n) G) :
    IsTightHeffterArray A ↔
      Fintype.card G = 2 * m * n + 1 ∧
        ((0 : G) ∉ matrixEntries A ∧
          (∀ x ∈ matrixEntries A, -x ∉ matrixEntries A) ∧
          ∀ x : G, x ≠ 0 → x ∈ matrixEntries A ∨ -x ∈ matrixEntries A) ∧
        (∀ i : Fin m, (List.ofFn (A i)).sum = 0) ∧
        (∀ j : Fin n, (List.ofFn (A · j)).sum = 0) :=
  Iff.rfl

variable [Fintype G] [DecidableEq G] {A : Matrix (Fin m) (Fin n) G}

/-- A tight Heffter array $H(m,n)$ over $G$ witnesses $|G| = 2mn + 1$. -/
lemma IsTightHeffterArray.card_group (hA : IsTightHeffterArray A) :
    Fintype.card G = 2 * m * n + 1 :=
  hA.1

/-- Zero never appears as an entry of a tight Heffter array. -/
lemma IsTightHeffterArray.zero_notMem (hA : IsTightHeffterArray A) :
    (0 : G) ∉ matrixEntries A :=
  hA.2.1.1

/-- If `x` is an entry of a tight Heffter array, then `-x` is not an entry. -/
lemma IsTightHeffterArray.neg_notMem (hA : IsTightHeffterArray A) {x : G}
    (hx : x ∈ matrixEntries A) : -x ∉ matrixEntries A :=
  hA.2.1.2.1 x hx

/-- Every nonzero element `x` of $G$ satisfies `x ∈ matrixEntries A ∨ -x ∈ matrixEntries A`. -/
lemma IsTightHeffterArray.mem_or_neg_mem (hA : IsTightHeffterArray A) {x : G} (hx : x ≠ 0) :
    x ∈ matrixEntries A ∨ -x ∈ matrixEntries A :=
  hA.2.1.2.2 x hx

/-- Every row of a tight Heffter array has ordered list sum `0`. -/
lemma IsTightHeffterArray.row_list_sum_eq_zero (hA : IsTightHeffterArray A) (i : Fin m) :
    (List.ofFn (A i)).sum = 0 :=
  hA.2.2.1 i

/-- Every column of a tight Heffter array has ordered list sum `0`. -/
lemma IsTightHeffterArray.col_list_sum_eq_zero (hA : IsTightHeffterArray A) (j : Fin n) :
    (List.ofFn (A · j)).sum = 0 :=
  hA.2.2.2 j

/-- The entry set `matrixEntries A` of a tight Heffter array $H(m,n)$ has cardinality $mn$. -/
theorem IsTightHeffterArray.card_matrixEntries (hA : IsTightHeffterArray A) :
    #(matrixEntries A) = m * n := by
  let V : Finset G := matrixEntries A
  have hneg : #(V.image (-·)) = #V := card_image_of_injective V neg_injective
  have hdisj : Disjoint V (V.image (-·)) := by
    rw [disjoint_left]
    intro x hx hximg
    rcases mem_image.mp hximg with ⟨y, hy, hyx⟩
    exact hA.neg_notMem hy (hyx ▸ hx)
  have h0_notMem : (0 : G) ∉ V ∪ V.image (-·) := by
    rw [mem_union, not_or]
    refine ⟨hA.zero_notMem, ?_⟩
    intro h
    rcases mem_image.mp h with ⟨y, hy, hy0⟩
    exact hA.zero_notMem (neg_eq_zero.mp hy0 ▸ hy)
  have huniv : insert (0 : G) (V ∪ V.image (-·)) = (univ : Finset G) := by
    ext x
    simp only [mem_insert, mem_union, mem_image, mem_univ, iff_true]
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inl rfl
    · exact Or.inr ((hA.mem_or_neg_mem hx0).imp id fun h ↦ ⟨-x, h, neg_neg x⟩)
  have hcard : Fintype.card G = 2 * #V + 1 := by
    calc
      Fintype.card G = #(univ : Finset G) := card_univ.symm
      _ = #(insert (0 : G) (V ∪ V.image (-·))) := by rw [huniv]
      _ = #(V ∪ V.image (-·)) + 1 := card_insert_of_notMem h0_notMem
      _ = #V + #(V.image (-·)) + 1 := by rw [card_union_of_disjoint hdisj]
      _ = 2 * #V + 1 := by rw [hneg]; ring
  dsimp only [V] at hcard
  have hG := hA.card_group
  rw [mul_assoc] at hG
  omega

/-- All $mn$ cells of a tight Heffter array $H(m,n)$ contain pairwise distinct group elements. -/
theorem IsTightHeffterArray.injective_uncurry (hA : IsTightHeffterArray A) :
    Function.Injective (Function.uncurry A) := by
  have hcard : #((univ : Finset (Fin m × Fin n)).image (Function.uncurry A)) =
      #(univ : Finset (Fin m × Fin n)) := by
    rw [← matrixEntries_def, hA.card_matrixEntries, card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hinjOn := Finset.injOn_of_card_image_eq hcard
  intro p q hpq
  exact hinjOn (mem_univ p) (mem_univ q) hpq

/-- Distinct cells `(i₁, j₁)` and `(i₂, j₂)` of a tight Heffter array cannot have equal entries. -/
lemma IsTightHeffterArray.entry_inj (hA : IsTightHeffterArray A)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (h : A i₁ j₁ = A i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ :=
  Prod.ext_iff.mp (hA.injective_uncurry (a₁ := (i₁, j₁)) (a₂ := (i₂, j₂)) h)

/-- Each row `A i` of a tight Heffter array is injective. -/
lemma IsTightHeffterArray.row_injective (hA : IsTightHeffterArray A) (i : Fin m) :
    Function.Injective (A i) :=
  fun _ _ h ↦ (hA.entry_inj h).2

/-- Each column `A · j` of a tight Heffter array is injective. -/
lemma IsTightHeffterArray.col_injective (hA : IsTightHeffterArray A) (j : Fin n) :
    Function.Injective (A · j) :=
  fun _ _ h ↦ (hA.entry_inj h).1

/-- Every entry `A i j` of a tight Heffter array is nonzero. -/
lemma IsTightHeffterArray.entry_ne_zero (hA : IsTightHeffterArray A) (i : Fin m) (j : Fin n) :
    A i j ≠ 0 := by
  intro h0
  exact hA.zero_notMem (h0 ▸ entry_mem_matrixEntries A i j)

/-- Row `i` of a tight Heffter array has cardinality `n`. -/
lemma IsTightHeffterArray.card_rowEntries (hA : IsTightHeffterArray A) (i : Fin m) :
    #(rowEntries A i) = n := by
  rw [rowEntries_def, card_image_of_injective _ (hA.row_injective i), card_univ, Fintype.card_fin]

/-- Column `j` of a tight Heffter array has cardinality `m`. -/
lemma IsTightHeffterArray.card_colEntries (hA : IsTightHeffterArray A) (j : Fin n) :
    #(colEntries A j) = m := by
  rw [colEntries_def, card_image_of_injective _ (hA.col_injective j), card_univ, Fintype.card_fin]

private lemma three_le_of_list_sum_eq_zero {k : ℕ} {G' : Type*} [AddGroup G'] {V : Finset G'}
    (h0 : (0 : G') ∉ V) (hneg : ∀ x ∈ V, -x ∉ V) {f : Fin k → G'} (hk : 0 < k)
    (hf_mem : ∀ a : Fin k, f a ∈ V) (hsum : (List.ofFn f).sum = 0) : 3 ≤ k := by
  by_contra hlt
  have h12 : k = 1 ∨ k = 2 := by omega
  rcases h12 with rfl | rfl
  · rw [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, add_zero] at hsum
    exact h0 (hsum ▸ hf_mem 0)
  · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_cons,
      List.sum_nil, add_zero] at hsum
    have h01 : f 1 = -f 0 := eq_neg_of_add_eq_zero_right hsum
    exact hneg (f 0) (hf_mem 0) (h01 ▸ hf_mem 1)

/-- If a tight Heffter array $H(m,n)$ has at least one cell ($m > 0$ and $n > 0$), then $m \ge 3$
and $n \ge 3$. -/
theorem IsTightHeffterArray.three_le_dims (hA : IsTightHeffterArray A) (hm : 0 < m) (hn : 0 < n) :
    3 ≤ m ∧ 3 ≤ n :=
  ⟨three_le_of_list_sum_eq_zero hA.zero_notMem (fun _ hx ↦ hA.neg_notMem hx) hm
      (fun i ↦ entry_mem_matrixEntries A i ⟨0, hn⟩) (hA.col_list_sum_eq_zero ⟨0, hn⟩),
    three_le_of_list_sum_eq_zero hA.zero_notMem (fun _ hx ↦ hA.neg_notMem hx) hn
      (fun j ↦ entry_mem_matrixEntries A ⟨0, hm⟩ j) (hA.row_list_sum_eq_zero ⟨0, hm⟩)⟩

end GeneralTightHeffterArray

section CommTightHeffterArray

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {A : Matrix (Fin m) (Fin n) G}

/-- Characterization of `IsTightHeffterArray` over an additive commutative group via
`BlockDesign.IsGroupHalfSet` and unordered `Finset.sum`. -/
@[simp]
lemma isTightHeffterArray_iff :
    IsTightHeffterArray A ↔
      Fintype.card G = 2 * m * n + 1 ∧
        BlockDesign.IsGroupHalfSet (matrixEntries A) ∧
        (∀ i : Fin m, ∑ j : Fin n, A i j = 0) ∧
        (∀ j : Fin n, ∑ i : Fin m, A i j = 0) := by
  simp only [isTightHeffterArray_def, BlockDesign.isGroupHalfSet_iff, List.sum_ofFn]

/-- Over an additive commutative group, the entries of a tight Heffter array form a half-set
of $G$. -/
lemma IsTightHeffterArray.isGroupHalfSet (hA : IsTightHeffterArray A) :
    BlockDesign.IsGroupHalfSet (matrixEntries A) :=
  (isTightHeffterArray_iff.mp hA).2.1

/-- Over an additive commutative group, every row of a tight Heffter array has sum `0`. -/
lemma IsTightHeffterArray.row_sum_eq_zero (hA : IsTightHeffterArray A) (i : Fin m) :
    ∑ j : Fin n, A i j = 0 :=
  (isTightHeffterArray_iff.mp hA).2.2.1 i

/-- Over an additive commutative group, every column of a tight Heffter array has sum `0`. -/
lemma IsTightHeffterArray.col_sum_eq_zero (hA : IsTightHeffterArray A) (j : Fin n) :
    ∑ i : Fin m, A i j = 0 :=
  (isTightHeffterArray_iff.mp hA).2.2.2 j

/-- Each row finset `rowEntries A i` of a tight Heffter array over an additive commutative group is
zero-sum. -/
lemma IsTightHeffterArray.isZeroSumSet_rowEntries (hA : IsTightHeffterArray A) (i : Fin m) :
    IsZeroSumSet (rowEntries A i) := by
  rw [isZeroSumSet_iff, rowEntries_def, sum_image (fun _ _ _ _ h ↦ hA.row_injective i h)]
  exact hA.row_sum_eq_zero i

/-- Each column finset `colEntries A j` of a tight Heffter array over an additive commutative group
is zero-sum. -/
lemma IsTightHeffterArray.isZeroSumSet_colEntries (hA : IsTightHeffterArray A) (j : Fin n) :
    IsZeroSumSet (colEntries A j) := by
  rw [isZeroSumSet_iff, colEntries_def, sum_image (fun _ _ _ _ h ↦ hA.col_injective j h)]
  exact hA.col_sum_eq_zero j

end CommTightHeffterArray

end TightHeffterArray

/-! ### Section 1.2: Rank-One Matrices and Rank-One Heffter Arrays -/

section RankOne

variable {m n : ℕ} {Fq : Type*} [Field Fq]

/-- An $m \times n$ matrix `A` over a field `Fq` is *rank-one* (`main.tex:125-128`) if its rows are
all scalar multiples of a nonzero vector `v : Fin n → Fq` (and at least one row is nonzero). -/
def IsRankOneMatrix (A : Matrix (Fin m) (Fin n) Fq) : Prop :=
  (∃ i : Fin m, A i ≠ 0) ∧ ∃ v : Fin n → Fq, v ≠ 0 ∧ ∀ i : Fin m, ∃ c : Fq, A i = c • v

/-- Definitional unfolding of `IsRankOneMatrix`. -/
lemma isRankOneMatrix_def (A : Matrix (Fin m) (Fin n) Fq) :
    IsRankOneMatrix A ↔
      (∃ i : Fin m, A i ≠ 0) ∧ ∃ v : Fin n → Fq, v ≠ 0 ∧ ∀ i : Fin m, ∃ c : Fq, A i = c • v :=
  Iff.rfl

/-- Simp characterization of `IsRankOneMatrix`. -/
@[simp]
lemma isRankOneMatrix_iff {A : Matrix (Fin m) (Fin n) Fq} :
    IsRankOneMatrix A ↔
      (∃ i : Fin m, A i ≠ 0) ∧ ∃ v : Fin n → Fq, v ≠ 0 ∧ ∀ i : Fin m, ∃ c : Fq, A i = c • v :=
  Iff.rfl

/-- A matrix is rank-one in the row sense (`main.tex:126-127`) if and only if it is rank-one in the
column sense (`main.tex:127-128`, "and consequently its columns are all multiples of a non-zero
vector of $\mathbb{F}_q^m$"), and if and only if it is an outer product $A_{i,j} = x_i y_j$ of two
nonzero vectors $x \in \mathbb{F}_q^m$ and $y \in \mathbb{F}_q^n$. -/
theorem isRankOneMatrix_iff_outerProduct {A : Matrix (Fin m) (Fin n) Fq} :
    IsRankOneMatrix A ↔
      ∃ (x : Fin m → Fq) (y : Fin n → Fq), x ≠ 0 ∧ y ≠ 0 ∧ ∀ i j, A i j = x i * y j := by
  constructor
  · rintro ⟨⟨i₀, hi₀⟩, v, hv, hrows⟩
    choose x hx using hrows
    refine ⟨x, v, ?_, hv, fun i j ↦ by simpa [Pi.smul_apply] using congr_fun (hx i) j⟩
    intro hx0
    apply hi₀
    rw [hx i₀, hx0, Pi.zero_apply, zero_smul]
  · rintro ⟨x, y, hx, hy, hxy⟩
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, x i₀ ≠ 0 :=Function.ne_iff.mp hx
    have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, y j₀ ≠ 0 := Function.ne_iff.mp hy
    refine ⟨⟨i₀, ?_⟩, y, hy, fun i ↦ ⟨x i, ?_⟩⟩
    · intro hrow0
      have : A i₀ j₀ = 0 := congr_fun hrow0 j₀
      rw [hxy i₀ j₀] at this
      exact mul_ne_zero hi₀ hj₀ this
    · ext j
      simpa [Pi.smul_apply] using hxy i j

/-- Column characterization of `IsRankOneMatrix` (`main.tex:127-128`). -/
theorem isRankOneMatrix_iff_cols {A : Matrix (Fin m) (Fin n) Fq} :
    IsRankOneMatrix A ↔
      (∃ j : Fin n, (A · j) ≠ 0) ∧
        ∃ u : Fin m → Fq, u ≠ 0 ∧ ∀ j : Fin n, ∃ d : Fq, (A · j) = d • u := by
  rw [isRankOneMatrix_iff_outerProduct]
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    have ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, x i₀ ≠ 0 := Function.ne_iff.mp hx
    have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, y j₀ ≠ 0 := Function.ne_iff.mp hy
    refine ⟨⟨j₀, ?_⟩, x, hx, fun j ↦ ⟨y j, ?_⟩⟩
    · intro hcol0
      have : A i₀ j₀ = 0 := congr_fun hcol0 i₀
      rw [hxy i₀ j₀] at this
      exact mul_ne_zero hi₀ hj₀ this
    · ext i
      simp [Pi.smul_apply, hxy i j, mul_comm]
  · rintro ⟨⟨j₀, hj₀⟩, u, hu, hcols⟩
    choose y hy using hcols
    refine ⟨u, y, hu, ?_, fun i j ↦ ?_⟩
    · intro hy0
      apply hj₀
      rw [hy j₀, hy0, Pi.zero_apply, zero_smul]
    · have := congr_fun (hy j) i
      simpa [Pi.smul_apply, mul_comm] using this

/-- A matrix `A` over a field `Fq` satisfies `IsRankOneMatrix A` if and only if its linear-algebraic
rank `A.rank` equals `1` (`main.tex:125-128`). -/
theorem isRankOneMatrix_iff_matrix_rank_eq_one {A : Matrix (Fin m) (Fin n) Fq} :
    IsRankOneMatrix A ↔ A.rank = 1 := by
  rw [Matrix.rank_eq_finrank_span_row, finrank_eq_one_iff']
  constructor
  · rintro ⟨⟨i₀, hi₀⟩, v, hv, hrows⟩
    have hv_mem : v ∈ Submodule.span Fq (Set.range A.row) := by
      rcases hrows i₀ with ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact hi₀ (by simpa using hc)
      have hrow_mem : A i₀ ∈ Submodule.span Fq (Set.range A.row) :=
        Submodule.subset_span ⟨i₀, rfl⟩
      have hsmul : c⁻¹ • A i₀ ∈ Submodule.span Fq (Set.range A.row) :=
        Submodule.smul_mem _ c⁻¹ hrow_mem
      rwa [hc, inv_smul_smul₀ hc0] at hsmul
    refine ⟨⟨v, hv_mem⟩, Subtype.coe_ne_coe.mp hv, fun w ↦ ?_⟩
    have hw : w.1 ∈ Submodule.span Fq {v} := by
      have hle : Submodule.span Fq (Set.range A.row) ≤ Submodule.span Fq {v} := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rcases hrows i with ⟨c, hc⟩
        change A i ∈ Submodule.span Fq {v}
        exact hc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl)
      exact hle w.2
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, hc⟩
    exact ⟨c, Subtype.ext hc⟩
  · rintro ⟨⟨v, hv_mem⟩, hv_ne, hspan⟩
    have hv0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    have hrows : ∀ i : Fin m, ∃ c : Fq, A i = c • v := by
      intro i
      rcases hspan ⟨A i, Submodule.subset_span ⟨i, rfl⟩⟩ with ⟨c, hc⟩
      exact ⟨c, (congr_arg Subtype.val hc).symm⟩
    have hne : ∃ i : Fin m, A i ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : Set.range A.row ⊆ ({0} : Set (Fin n → Fq)) := by
        rintro _ ⟨i, rfl⟩
        exact hall i
      have hle : Submodule.span Fq (Set.range A.row) ≤ ⊥ := by
        rw [Submodule.span_le]
        exact hsub
      exact hv0 ((Submodule.mem_bot Fq).mp (hle hv_mem))
    exact ⟨hne, v, hv0, hrows⟩

/-- A *rank-one Heffter array* $H(m,n)$ over a finite field `Fq` (`main.tex:125-128`) is a tight
Heffter array $H(m,n)$ over `Fq` that has rank one. -/
def IsRankOneHeffterArray [Fintype Fq] [DecidableEq Fq]
    (A : Matrix (Fin m) (Fin n) Fq) : Prop :=
  IsTightHeffterArray A ∧ IsRankOneMatrix A

/-- Definitional unfolding of `IsRankOneHeffterArray`. -/
lemma isRankOneHeffterArray_def [Fintype Fq] [DecidableEq Fq]
    (A : Matrix (Fin m) (Fin n) Fq) :
    IsRankOneHeffterArray A ↔ IsTightHeffterArray A ∧ IsRankOneMatrix A :=
  Iff.rfl

/-- Simp characterization of `IsRankOneHeffterArray`. -/
@[simp]
lemma isRankOneHeffterArray_iff [Fintype Fq] [DecidableEq Fq]
    {A : Matrix (Fin m) (Fin n) Fq} :
    IsRankOneHeffterArray A ↔ IsTightHeffterArray A ∧ IsRankOneMatrix A :=
  Iff.rfl

/-- In a rank-one Heffter array $H(m,n)$ with $m, n > 0$, the outer-product decomposition
$A_{i,j} = x_i y_j$ has all factors $x_i \in \mathbb{F}_q^*$ and $y_j \in \mathbb{F}_q^*$ nonzero
and pairwise distinct. -/
theorem IsRankOneHeffterArray.exists_unit_factors [Fintype Fq] [DecidableEq Fq]
    {A : Matrix (Fin m) (Fin n) Fq} (hA : IsRankOneHeffterArray A) :
    ∃ (x : Fin m ↪ Fqˣ) (y : Fin n ↪ Fqˣ),
      ∀ i j, A i j = (x i : Fq) * (y j : Fq) := by
  rcases isRankOneMatrix_iff_outerProduct.mp hA.2 with ⟨x₀, y₀, hx₀, hy₀, hxy⟩
  have ⟨i₀, _⟩ : ∃ i₀ : Fin m, x₀ i₀ ≠ 0 := Function.ne_iff.mp hx₀
  have ⟨j₀, _⟩ : ∃ j₀ : Fin n, y₀ j₀ ≠ 0 := Function.ne_iff.mp hy₀
  have hx_ne : ∀ i : Fin m, x₀ i ≠ 0 := by
    intro i hxi
    have h0 : A i j₀ = 0 := by rw [hxy i j₀, hxi, zero_mul]
    exact hA.1.entry_ne_zero i j₀ h0
  have hy_ne : ∀ j : Fin n, y₀ j ≠ 0 := by
    intro j hyj
    have h0 : A i₀ j = 0 := by rw [hxy i₀ j, hyj, mul_zero]
    exact hA.1.entry_ne_zero i₀ j h0
  let x : Fin m → Fqˣ := fun i ↦ Units.mk0 (x₀ i) (hx_ne i)
  let y : Fin n → Fqˣ := fun j ↦ Units.mk0 (y₀ j) (hy_ne j)
  have hx_inj : Function.Injective x := by
    intro i₁ i₂ h
    have hAeq : A i₁ j₀ = A i₂ j₀ := by
      rw [hxy i₁ j₀, hxy i₂ j₀]
      exact congr_arg (· * y₀ j₀) (congr_arg Units.val h)
    exact (hA.1.entry_inj hAeq).1
  have hy_inj : Function.Injective y := by
    intro j₁ j₂ h
    have hAeq : A i₀ j₁ = A i₀ j₂ := by
      rw [hxy i₀ j₁, hxy i₀ j₂]
      exact congr_arg (x₀ i₀ * ·) (congr_arg Units.val h)
    exact (hA.1.entry_inj hAeq).2
  exact ⟨⟨x, hx_inj⟩, ⟨y, hy_inj⟩, fun i j ↦ hxy i j⟩

end RankOne

/-! ### Section 1.3: Isomorphisms, Automorphisms, and Multipliers of Heffter Arrays -/

section IsomorphismsAndMultipliers

variable {m n : ℕ}

/-- Two $m \times n$ matrices `A` and `B` over `α` are *equivalent up to row and column
permutations* if `A` can be obtained from `B` by permuting its rows and columns. -/
def IsRowColPermOf {α : Type*} (A B : Matrix (Fin m) (Fin n) α) : Prop :=
  ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)), ∀ i j, A i j = B (σ i) (τ j)

/-- Definitional unfolding of `IsRowColPermOf`. -/
lemma isRowColPermOf_def {α : Type*} (A B : Matrix (Fin m) (Fin n) α) :
    IsRowColPermOf A B ↔
      ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)), ∀ i j, A i j = B (σ i) (τ j) :=
  Iff.rfl

/-- Simp characterization of `IsRowColPermOf`. -/
@[simp]
lemma isRowColPermOf_iff {α : Type*} {A B : Matrix (Fin m) (Fin n) α} :
    IsRowColPermOf A B ↔
      ∃ (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)), ∀ i j, A i j = B (σ i) (τ j) :=
  Iff.rfl

/-- `IsRowColPermOf` is reflexive. -/
lemma IsRowColPermOf.refl {α : Type*} (A : Matrix (Fin m) (Fin n) α) :
    IsRowColPermOf A A :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ _ ↦ rfl⟩

/-- `IsRowColPermOf` is symmetric. -/
lemma IsRowColPermOf.symm {α : Type*} {A B : Matrix (Fin m) (Fin n) α}
    (h : IsRowColPermOf A B) : IsRowColPermOf B A := by
  rcases h with ⟨σ, τ, hστ⟩
  refine ⟨σ.symm, τ.symm, fun i j ↦ ?_⟩
  simpa using (hστ (σ.symm i) (τ.symm j)).symm

/-- `IsRowColPermOf` is transitive. -/
lemma IsRowColPermOf.trans {α : Type*} {A B C : Matrix (Fin m) (Fin n) α}
    (h₁ : IsRowColPermOf A B) (h₂ : IsRowColPermOf B C) : IsRowColPermOf A C := by
  rcases h₁ with ⟨σ₁, τ₁, h₁⟩
  rcases h₂ with ⟨σ₂, τ₂, h₂⟩
  exact ⟨σ₂ * σ₁, τ₂ * τ₁, fun i j ↦ (h₁ i j).trans (h₂ (σ₁ i) (τ₁ j))⟩

/-- `A` or its transpose `Aᵀ` (when $m = n$) can be obtained from `B` by suitable permutations of
its rows and columns (`main.tex:154-155, 170-171`). -/
def IsRowColPermOrTransposeOf {α : Type*} (A B : Matrix (Fin m) (Fin n) α) : Prop :=
  IsRowColPermOf A B ∨
    ∃ (h : m = n) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
      ∀ i j, A i j = B (σ (Fin.cast h.symm j)) (τ (Fin.cast h i))

/-- Definitional unfolding of `IsRowColPermOrTransposeOf`. -/
lemma isRowColPermOrTransposeOf_def {α : Type*} (A B : Matrix (Fin m) (Fin n) α) :
    IsRowColPermOrTransposeOf A B ↔
      IsRowColPermOf A B ∨
        ∃ (h : m = n) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
          ∀ i j, A i j = B (σ (Fin.cast h.symm j)) (τ (Fin.cast h i)) :=
  Iff.rfl

/-- Simp characterization of `IsRowColPermOrTransposeOf`. -/
@[simp]
lemma isRowColPermOrTransposeOf_iff {α : Type*} {A B : Matrix (Fin m) (Fin n) α} :
    IsRowColPermOrTransposeOf A B ↔
      IsRowColPermOf A B ∨
        ∃ (h : m = n) (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)),
          ∀ i j, A i j = B (σ (Fin.cast h.symm j)) (τ (Fin.cast h i)) :=
  Iff.rfl

/-- If `A` (or `Aᵀ`) is obtained from `B` by row and column permutations, then `matrixEntries A`
equals `matrixEntries B`. -/
theorem IsRowColPermOrTransposeOf.matrixEntries_eq {α : Type*} [DecidableEq α]
    {A B : Matrix (Fin m) (Fin n) α} (h : IsRowColPermOrTransposeOf A B) :
    matrixEntries A = matrixEntries B := by
  ext x
  simp only [mem_matrixEntries_iff]
  rcases h with ⟨σ, τ, hστ⟩ | ⟨hmn, σ, τ, hστ⟩
  · constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨σ i, τ j, (hστ i j).symm⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨σ.symm i, τ.symm j, by simpa using hστ (σ.symm i) (τ.symm j)⟩
  · subst hmn
    constructor
    · rintro ⟨i, j, rfl⟩
      exact ⟨σ j, τ i, (hστ i j).symm⟩
    · rintro ⟨i, j, rfl⟩
      exact ⟨τ.symm j, σ.symm i, by simpa using hστ (τ.symm j) (σ.symm i)⟩

/-- **Definition 1.4** (`main.tex:152-161`): An *isomorphism* between an $m \times n$ Heffter array
`A` over an additive group `G` and an $m' \times n'$ Heffter array `A'` over `G'` is an additive
group isomorphism `φ : G ≃+ G'` such that `A.map φ` or its transpose `(A.map φ)ᵀ` can be obtained
from `A'` by suitable permutations of its rows and columns. -/
def IsHeffterIsomorphism {m' n' : ℕ} {G G' : Type*} [AddGroup G] [AddGroup G']
    (A : Matrix (Fin m) (Fin n) G) (A' : Matrix (Fin m') (Fin n') G') (φ : G ≃+ G') : Prop :=
  (∃ (hm : m = m') (hn : n = n') (σ : Equiv.Perm (Fin m')) (τ : Equiv.Perm (Fin n')),
      ∀ i j, φ (A i j) = A' (σ (Fin.cast hm i)) (τ (Fin.cast hn j))) ∨
    (∃ (hmn : m = n') (hnm : n = m') (σ : Equiv.Perm (Fin m')) (τ : Equiv.Perm (Fin n')),
      ∀ i j, φ (A i j) = A' (σ (Fin.cast hnm j)) (τ (Fin.cast hmn i)))

/-- Definitional unfolding of `IsHeffterIsomorphism`. -/
lemma isHeffterIsomorphism_def {m' n' : ℕ} {G G' : Type*} [AddGroup G] [AddGroup G']
    (A : Matrix (Fin m) (Fin n) G) (A' : Matrix (Fin m') (Fin n') G') (φ : G ≃+ G') :
    IsHeffterIsomorphism A A' φ ↔
      (∃ (hm : m = m') (hn : n = n') (σ : Equiv.Perm (Fin m')) (τ : Equiv.Perm (Fin n')),
          ∀ i j, φ (A i j) = A' (σ (Fin.cast hm i)) (τ (Fin.cast hn j))) ∨
        (∃ (hmn : m = n') (hnm : n = m') (σ : Equiv.Perm (Fin m')) (τ : Equiv.Perm (Fin n')),
          ∀ i j, φ (A i j) = A' (σ (Fin.cast hnm j)) (τ (Fin.cast hmn i))) :=
  Iff.rfl

/-- Simp characterization of `IsHeffterIsomorphism` for arrays of the same dimensions. -/
@[simp]
lemma isHeffterIsomorphism_iff {G G' : Type*} [AddGroup G] [AddGroup G']
    {A : Matrix (Fin m) (Fin n) G} {A' : Matrix (Fin m) (Fin n) G'} {φ : G ≃+ G'} :
    IsHeffterIsomorphism A A' φ ↔ IsRowColPermOrTransposeOf (A.map φ) A' := by
  constructor
  · rintro (⟨_, _, σ, τ, h⟩ | ⟨hmn, _, σ, τ, h⟩)
    · exact Or.inl ⟨σ, τ, fun i j ↦ h i j⟩
    · exact Or.inr ⟨hmn, σ, τ, fun i j ↦ h i j⟩
  · rintro (⟨σ, τ, h⟩ | ⟨hmn, σ, τ, h⟩)
    · exact Or.inl ⟨rfl, rfl, σ, τ, fun i j ↦ h i j⟩
    · exact Or.inr ⟨hmn, hmn.symm, σ, τ, fun i j ↦ h i j⟩

/-- Any Heffter array `A` is isomorphic to its transpose `Aᵀ` via the identity group isomorphism. -/
theorem isHeffterIsomorphism_transpose {G : Type*} [AddGroup G]
    (A : Matrix (Fin m) (Fin n) G) :
    IsHeffterIsomorphism A A.transpose (AddEquiv.refl G) :=
  Or.inr ⟨rfl, rfl, Equiv.refl _, Equiv.refl _, fun _ _ ↦ rfl⟩

/-- **Definition 1.4** (`main.tex:157-159`): An *automorphism* of a Heffter array `A` over `G` is
an automorphism `φ : G ≃+ G` of `G` that is a Heffter isomorphism from `A` to `A`. -/
def IsHeffterAutomorphism {G : Type*} [AddGroup G]
    (A : Matrix (Fin m) (Fin n) G) (φ : G ≃+ G) : Prop :=
  IsHeffterIsomorphism A A φ

/-- Definitional unfolding of `IsHeffterAutomorphism`. -/
lemma isHeffterAutomorphism_def {G : Type*} [AddGroup G]
    (A : Matrix (Fin m) (Fin n) G) (φ : G ≃+ G) :
    IsHeffterAutomorphism A φ ↔ IsHeffterIsomorphism A A φ :=
  Iff.rfl

/-- Simp characterization of `IsHeffterAutomorphism`. -/
@[simp]
lemma isHeffterAutomorphism_iff {G : Type*} [AddGroup G]
    {A : Matrix (Fin m) (Fin n) G} {φ : G ≃+ G} :
    IsHeffterAutomorphism A φ ↔ IsHeffterIsomorphism A A φ :=
  Iff.rfl

/-- **Definition 1.4** (`main.tex:160`): Two Heffter arrays `A` and `A'` are *isomorphic* if there
exists a Heffter isomorphism between them. -/
def AreIsomorphicHeffterArrays {m' n' : ℕ} {G G' : Type*} [AddGroup G] [AddGroup G']
    (A : Matrix (Fin m) (Fin n) G) (A' : Matrix (Fin m') (Fin n') G') : Prop :=
  ∃ φ : G ≃+ G', IsHeffterIsomorphism A A' φ

/-- Definitional unfolding of `AreIsomorphicHeffterArrays`. -/
lemma areIsomorphicHeffterArrays_def {m' n' : ℕ} {G G' : Type*} [AddGroup G] [AddGroup G']
    (A : Matrix (Fin m) (Fin n) G) (A' : Matrix (Fin m') (Fin n') G') :
    AreIsomorphicHeffterArrays A A' ↔ ∃ φ : G ≃+ G', IsHeffterIsomorphism A A' φ :=
  Iff.rfl

/-- Simp characterization of `AreIsomorphicHeffterArrays`. -/
@[simp]
lemma areIsomorphicHeffterArrays_iff {m' n' : ℕ} {G G' : Type*} [AddGroup G] [AddGroup G']
    {A : Matrix (Fin m) (Fin n) G} {A' : Matrix (Fin m') (Fin n') G'} :
    AreIsomorphicHeffterArrays A A' ↔ ∃ φ : G ≃+ G', IsHeffterIsomorphism A A' φ :=
  Iff.rfl

/-- Left multiplication by a unit `u : Rˣ` of a ring `R` with identity as an additive group
automorphism $\widehat{u} : x \mapsto u x$ (`main.tex:163-164`). -/
def unitLeftMulAddEquiv {R : Type*} [Ring R] (u : Rˣ) : R ≃+ R where
  toFun x := (u : R) * x
  invFun x := (↑u⁻¹ : R) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  map_add' x y := mul_add (u : R) x y

/-- Evaluation of `unitLeftMulAddEquiv u` at `x`. -/
@[simp]
lemma unitLeftMulAddEquiv_apply {R : Type*} [Ring R] (u : Rˣ) (x : R) :
    unitLeftMulAddEquiv u x = (u : R) * x := by
  rfl

/-- For any array `A` over a ring `R` and any unit `u : Rˣ`, `A` and `(u : R) • A` are isomorphic
via $\widehat{u} : x \mapsto u x$ (`main.tex:163-164`). -/
theorem isHeffterIsomorphism_unitSmul {R : Type*} [Ring R]
    (A : Matrix (Fin m) (Fin n) R) (u : Rˣ) :
    IsHeffterIsomorphism A ((u : R) • A) (unitLeftMulAddEquiv u) :=
  Or.inl ⟨rfl, rfl, Equiv.refl _, Equiv.refl _, fun _ _ ↦ rfl⟩

/-- Consequently, `A` and `(u : R) • A` are isomorphic Heffter arrays (`main.tex:163-164`). -/
theorem areIsomorphicHeffterArrays_unitSmul {R : Type*} [Ring R]
    (A : Matrix (Fin m) (Fin n) R) (u : Rˣ) :
    AreIsomorphicHeffterArrays A ((u : R) • A) :=
  ⟨unitLeftMulAddEquiv u, isHeffterIsomorphism_unitSmul A u⟩

/-- **Definition 1.5** (`main.tex:168-172`): Let `A` be a Heffter array over a ring `R` with
identity. A *multiplier* of `A` is any unit `u : Rˣ` such that `uA` or `uAᵀ` can be obtained from
`A` by suitable permutations of its rows and columns (equivalently, $\widehat{u}$ is an
automorphism of `A`, `main.tex:165-166`). -/
def IsMultiplier {R : Type*} [Ring R] (A : Matrix (Fin m) (Fin n) R) (u : Rˣ) : Prop :=
  IsRowColPermOrTransposeOf ((u : R) • A) A

/-- Definitional unfolding of `IsMultiplier`. -/
lemma isMultiplier_def {R : Type*} [Ring R] (A : Matrix (Fin m) (Fin n) R) (u : Rˣ) :
    IsMultiplier A u ↔ IsRowColPermOrTransposeOf ((u : R) • A) A :=
  Iff.rfl

/-- Simp characterization of `IsMultiplier`. -/
@[simp]
lemma isMultiplier_iff {R : Type*} [Ring R] {A : Matrix (Fin m) (Fin n) R} {u : Rˣ} :
    IsMultiplier A u ↔ IsRowColPermOrTransposeOf ((u : R) • A) A :=
  Iff.rfl

/-- `u : Rˣ` is a multiplier of `A` if and only if $\widehat{u}$ is a Heffter automorphism of `A`
(`main.tex:165-166`). -/
theorem isMultiplier_iff_isHeffterAutomorphism {R : Type*} [Ring R]
    (A : Matrix (Fin m) (Fin n) R) (u : Rˣ) :
    IsMultiplier A u ↔ IsHeffterAutomorphism A (unitLeftMulAddEquiv u) :=
  (isHeffterIsomorphism_iff (A := A) (A' := A) (φ := unitLeftMulAddEquiv u)).symm

/-- If `u` is a multiplier of `A`, then the set of entries of `uA` coincides with the set of
entries of `A` (`main.tex:174-175`). -/
theorem matrixEntries_unitSmul_eq_of_isMultiplier {R : Type*} [Ring R] [DecidableEq R]
    {A : Matrix (Fin m) (Fin n) R} {u : Rˣ} (hu : IsMultiplier A u) :
    matrixEntries ((u : R) • A) = matrixEntries A :=
  IsRowColPermOrTransposeOf.matrixEntries_eq hu

/-- For a tight Heffter array `A` over `R` with $m, n > 0$, `-1 : Rˣ` is never a multiplier of `A`,
because the entries of `-A` form the complement `-matrixEntries A` of `matrixEntries A` in
`R \ {0}` (`main.tex:175-176`). -/
theorem neg_one_not_isMultiplier {R : Type*} [Ring R] [Fintype R] [DecidableEq R]
    {A : Matrix (Fin m) (Fin n) R} (hA : IsTightHeffterArray A) (hm : 0 < m) (hn : 0 < n) :
    ¬ IsMultiplier A (-1 : Rˣ) := by
  intro hmul
  have hent := matrixEntries_unitSmul_eq_of_isMultiplier hmul
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  have hmem : ((-1 : Rˣ) : R) * A i₀ j₀ ∈ matrixEntries (((-1 : Rˣ) : R) • A) :=
    entry_mem_matrixEntries (((-1 : Rˣ) : R) • A) i₀ j₀
  rw [hent, Units.val_neg, Units.val_one, neg_one_mul] at hmem
  exact hA.isGroupHalfSet.neg_notMem (entry_mem_matrixEntries A i₀ j₀) hmem

/-- The identity unit `1 : Rˣ` is always a multiplier of `A`. -/
lemma isMultiplier_one {R : Type*} [Ring R] (A : Matrix (Fin m) (Fin n) R) :
    IsMultiplier A 1 := by
  change IsRowColPermOrTransposeOf ((1 : R) • A) A
  rw [one_smul]
  exact Or.inl (IsRowColPermOf.refl A)

/-- The product of two multipliers of `A` is a multiplier of `A`. -/
lemma isMultiplier_mul {R : Type*} [Ring R] {A : Matrix (Fin m) (Fin n) R}
    {u v : Rˣ} (hu : IsMultiplier A u) (hv : IsMultiplier A v) :
    IsMultiplier A (u * v) := by
  rcases hu with ⟨σ₁, τ₁, hu⟩ | ⟨hmn, σ₁, τ₁, hu⟩ <;>
    rcases hv with ⟨σ₂, τ₂, hv⟩ | ⟨hmn', σ₂, τ₂, hv⟩
  · simp only [Matrix.smul_apply, smul_eq_mul] at hu hv
    refine Or.inl ⟨σ₁ * σ₂, τ₁ * τ₂, fun i j ↦ ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Units.val_mul, Equiv.Perm.mul_apply]
    rw [mul_assoc, hv i j, hu (σ₂ i) (τ₂ j)]
  · subst hmn'
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.cast_refl, id_eq] at hu hv
    refine Or.inr ⟨rfl, σ₁ * σ₂, τ₁ * τ₂, fun i j ↦ ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Units.val_mul, Fin.cast_refl, id_eq,
      Equiv.Perm.mul_apply]
    rw [mul_assoc, hv i j, hu (σ₂ j) (τ₂ i)]
  · subst hmn
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.cast_refl, id_eq] at hu hv
    refine Or.inr ⟨rfl, σ₁ * τ₂, τ₁ * σ₂, fun i j ↦ ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Units.val_mul, Fin.cast_refl, id_eq,
      Equiv.Perm.mul_apply]
    rw [mul_assoc, hv i j, hu (σ₂ i) (τ₂ j)]
  · subst hmn
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.cast_refl, id_eq] at hu hv
    refine Or.inl ⟨σ₁ * τ₂, τ₁ * σ₂, fun i j ↦ ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Units.val_mul, Equiv.Perm.mul_apply]
    rw [mul_assoc, hv i j, hu (σ₂ j) (τ₂ i)]

/-- The inverse of a multiplier of `A` is a multiplier of `A`. -/
lemma isMultiplier_inv {R : Type*} [Ring R] {A : Matrix (Fin m) (Fin n) R}
    {u : Rˣ} (hu : IsMultiplier A u) :
    IsMultiplier A u⁻¹ := by
  rcases hu with ⟨σ, τ, hu⟩ | ⟨hmn, σ, τ, hu⟩
  · refine Or.inl ⟨σ.symm, τ.symm, fun i j ↦ ?_⟩
    have h := hu (σ.symm i) (τ.symm j)
    simp only [Matrix.smul_apply, smul_eq_mul, Equiv.apply_symm_apply] at h
    calc
      (↑u⁻¹ : R) * A i j = (↑u⁻¹ : R) * ((u : R) * A (σ.symm i) (τ.symm j)) := by rw [← h]
      _ = A (σ.symm i) (τ.symm j) := by simp [← mul_assoc]
  · subst hmn
    refine Or.inr ⟨rfl, τ.symm, σ.symm, fun i j ↦ ?_⟩
    have h := hu (τ.symm j) (σ.symm i)
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.cast_refl, id_eq,
      Equiv.apply_symm_apply] at h
    calc
      (↑u⁻¹ : R) * A i j = (↑u⁻¹ : R) * ((u : R) * A (τ.symm j) (σ.symm i)) := by rw [← h]
      _ = A (τ.symm j) (σ.symm i) := by simp [← mul_assoc]

/-- The set $M$ of all multipliers of a Heffter array `A` over a ring `R` with identity forms a
subgroup of the group `Rˣ` of units of `R` (`main.tex:179-180`). -/
def multiplierSubgroup {R : Type*} [Ring R] (A : Matrix (Fin m) (Fin n) R) : Subgroup Rˣ where
  carrier := {u : Rˣ | IsMultiplier A u}
  one_mem' := isMultiplier_one A
  mul_mem' hu hv := isMultiplier_mul hu hv
  inv_mem' hu := isMultiplier_inv hu

/-- Membership in `multiplierSubgroup A`. -/
@[simp]
lemma mem_multiplierSubgroup_iff {R : Type*} [Ring R] {A : Matrix (Fin m) (Fin n) R} {u : Rˣ} :
    u ∈ multiplierSubgroup A ↔ IsMultiplier A u :=
  Iff.rfl

/-- For a tight Heffter array `A` with $m, n > 0$, `-1 ∉ multiplierSubgroup A`
(`main.tex:175-176`). -/
theorem neg_one_notMem_multiplierSubgroup {R : Type*} [Ring R] [Fintype R] [DecidableEq R]
    {A : Matrix (Fin m) (Fin n) R} (hA : IsTightHeffterArray A) (hm : 0 < m) (hn : 0 < n) :
    (-1 : Rˣ) ∉ multiplierSubgroup A :=
  neg_one_not_isMultiplier hA hm hn

example {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (A : Matrix (Fin m) (Fin n) G) (hm : 0 < m) (hn : 0 < n) :
    (IsTightHeffterArray A → 3 ≤ m ∧ 3 ≤ n) ∧
      IsHeffterIsomorphism A A.transpose (AddEquiv.refl G) ∧
      IsHeffterAutomorphism A (AddEquiv.refl G) ∧
      AreIsomorphicHeffterArrays A A.transpose :=
  ⟨fun hA ↦ hA.three_le_dims hm hn,
    isHeffterIsomorphism_transpose A,
    Or.inl ⟨rfl, rfl, Equiv.refl _, Equiv.refl _, fun _ _ ↦ rfl⟩,
    ⟨AddEquiv.refl G, isHeffterIsomorphism_transpose A⟩⟩

example (A : Matrix (Fin 3) (Fin 3) (Additive (Equiv.Perm (Fin 3)))) :
    (IsTightHeffterArray A → 3 ≤ 3 ∧ 3 ≤ 3) ∧
      IsHeffterIsomorphism A A.transpose (AddEquiv.refl _) ∧
      IsHeffterAutomorphism A (AddEquiv.refl _) ∧
      AreIsomorphicHeffterArrays A A.transpose :=
  ⟨fun hA ↦ hA.three_le_dims (by decide) (by decide),
    isHeffterIsomorphism_transpose A,
    Or.inl ⟨rfl, rfl, Equiv.refl _, Equiv.refl _, fun _ _ ↦ rfl⟩,
    ⟨AddEquiv.refl _, isHeffterIsomorphism_transpose A⟩⟩

end IsomorphismsAndMultipliers

/-! ### Section 1.4: Admissible Pairs -/

section Admissible

/-- A pair `(m, n)` of natural numbers is *admissible* (`main.tex:191-193`) if $m > 2$, $n > 2$,
and $2mn + 1$ is a prime power. -/
def IsAdmissiblePair (m n : ℕ) : Prop :=
  2 < m ∧ 2 < n ∧ IsPrimePow (2 * m * n + 1)

/-- Definitional unfolding of `IsAdmissiblePair`. -/
lemma isAdmissiblePair_def (m n : ℕ) :
    IsAdmissiblePair m n ↔ 2 < m ∧ 2 < n ∧ IsPrimePow (2 * m * n + 1) :=
  Iff.rfl

/-- Simp characterization of `IsAdmissiblePair`. -/
@[simp]
lemma isAdmissiblePair_iff {m n : ℕ} :
    IsAdmissiblePair m n ↔ 2 < m ∧ 2 < n ∧ IsPrimePow (2 * m * n + 1) :=
  Iff.rfl

/-- `IsAdmissiblePair` is symmetric in `m` and `n`. -/
lemma IsAdmissiblePair.symm {m n : ℕ} (h : IsAdmissiblePair m n) : IsAdmissiblePair n m :=
  ⟨h.2.1, h.1, by convert h.2.2 using 2; ring⟩

/-- Every tight Heffter array $H(m,n)$ over a finite field `Fq` has admissible dimensions `(m, n)`.
Indeed, `|Fq| = 2mn + 1` is a prime power (hence `≥ 2`, forcing `m, n > 0`), and `three_le_dims`
then gives `m, n ≥ 3`. -/
theorem IsTightHeffterArray.isAdmissiblePair {m n : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {A : Matrix (Fin m) (Fin n) Fq} (hA : IsTightHeffterArray A) :
    IsAdmissiblePair m n := by
  have hpp : IsPrimePow (2 * m * n + 1) := by
    rw [← hA.card_group]
    exact FiniteField.isPrimePow_card Fq
  have hgt : 1 < 2 * m * n + 1 := hpp.one_lt
  have hmn_pos : 0 < m * n := by
    rw [mul_assoc] at hgt
    omega
  have hm : 0 < m := Nat.pos_of_mul_pos_right hmn_pos
  have hn : 0 < n := Nat.pos_of_mul_pos_left hmn_pos
  have ⟨hm3, hn3⟩ := hA.three_le_dims hm hn
  exact ⟨by omega, by omega, hpp⟩

end Admissible

end Papers.arxiv_2210_16672
