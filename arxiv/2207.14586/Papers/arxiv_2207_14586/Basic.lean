module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Waldron, "Bijective Approaches for
   Schmidt-Type Theorems", arXiv:2207.14586, https://arxiv.org/abs/2207.14586. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import PaperLib.Combinatorics.Young.HookSum
public import PaperLib.Combinatorics.Young.KonanBijection
public import PaperLib.Combinatorics.Young.NearBalanced

/-!
# Partition and Young Diagram Preliminaries

Strict and odd partition equivalences on `YoungDiagram`, column-shift and row-dropping helpers,
diagonal hook sums, `(t, r)`-Schmidt weights, unskipped weights, and finiteness of bounded-weight
subtypes for Hunter Waldron, *Bijective Approaches for Schmidt-Type Theorems*
(`arXiv:2207.14586v2`).

## Main declarations

- `Papers.«arxiv-2207.14586».YoungDiagram.equivStrictPartition`: equivalence between strict Young
  diagrams of size `n` and `Nat.Partition.distincts n`.
- `Papers.«arxiv-2207.14586».YoungDiagram.IsOddPartition`,
  `Papers.«arxiv-2207.14586».YoungDiagram.equivOddPartition`: odd Young diagrams and equivalence
  with `Nat.Partition.odds n`.
- `Papers.arxiv_2207_14586.YoungDiagram.shiftLeft`,
  `Papers.arxiv_2207_14586.YoungDiagram.mem_dropRows`,
  `Papers.arxiv_2207_14586.YoungDiagram.card_add_sum_take_rowLen`,
  `Papers.arxiv_2207_14586.YoungDiagram.sum_diag_hookLength`: left column shift,
  `mem_dropRows` cell membership, top-row cardinality split for `_root_.YoungDiagram.dropRows`,
  and Frobenius diagonal hook-length sum.
- `Papers.«arxiv-2207.14586».YoungDiagram.schmidtWeight`,
  `Papers.«arxiv-2207.14586».YoungDiagram.unskippedWeight`: `(t, r)`-Schmidt weight and its
  complement in `μ.card`, with bounded-weight subtype `Finite` instances.

## Source correspondence

- `arXiv:2207.14586v2`, Section 1 (`Introduction`) & Section 2 (`Preliminaries`): strict/odd
  partition equivalences, Young diagrams, conjugate partitions, Durfee squares, and hooks.
- `arXiv:2207.14586v2`, Sections 3–4 (auxiliary infrastructure): diagonal hook sum, shifts,
  Schmidt weights, unskipped weights, and finiteness lemmas.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_14586

open scoped BigOperators Finset

namespace YoungDiagram

open _root_.YoungDiagram

/-- A Young diagram is a strict partition iff its `rowLens` list has no duplicates. -/
theorem isStrictPartition_iff_nodup_rowLens {μ : _root_.YoungDiagram} :
    μ.IsStrictPartition ↔ μ.rowLens.Nodup := by
  rw [isStrictPartition_iff_strictAntiOn, rowLens]
  refine ⟨fun h ↦ List.nodup_range.map_on fun i hi j hj hij ↦ h.injOn
    (Set.mem_Iio.mpr (List.mem_range.mp hi)) (Set.mem_Iio.mpr (List.mem_range.mp hj)) hij,
    fun h i hi j hj hij ↦ ?_⟩
  rw [List.nodup_map_iff_inj_on List.nodup_range] at h
  exact lt_of_le_of_ne (μ.rowLen_anti i j hij.le) fun heq ↦
    hij.ne (h i (List.mem_range.mpr (Set.mem_Iio.mp hi))
      j (List.mem_range.mpr (Set.mem_Iio.mp hj)) heq.symm)

/-- Equivalence between strict Young diagrams of size `n` and `Nat.Partition.distincts n`. -/
def equivStrictPartition (n : ℕ) :
    { μ : _root_.YoungDiagram // μ.card = n ∧ μ.IsStrictPartition } ≃
      Nat.Partition.distincts n where
  toFun μ := ⟨μ.1.toPartition μ.2.1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Multiset.coe_nodup.mpr (isStrictPartition_iff_nodup_rowLens.mp μ.2.2)⟩⟩
  invFun p := ⟨ofPartition p.1, card_ofPartition p.1, by
    rw [isStrictPartition_iff_nodup_rowLens, rowLens_ofPartition_eq_sort_parts,
      ← Multiset.coe_nodup, Multiset.sort_eq]; exact (Finset.mem_filter.mp p.2).2⟩
  left_inv μ := Subtype.ext (ofPartition_toPartition μ.2.1)
  right_inv _ := Subtype.ext toPartition_ofPartition

/-- Coercion of `equivStrictPartition n μ` to `Nat.Partition n`. -/
theorem equivStrictPartition_apply_coe (n : ℕ)
    (μ : { μ : _root_.YoungDiagram // μ.card = n ∧ μ.IsStrictPartition }) :
    (equivStrictPartition n μ).1 = μ.1.toPartition μ.2.1 := by rfl

@[simp] theorem equivStrictPartition_apply_parts (n : ℕ)
    (μ : { μ : _root_.YoungDiagram // μ.card = n ∧ μ.IsStrictPartition }) :
    (equivStrictPartition n μ).1.parts = μ.1.rowLens := by rfl

/-- Coercion of `(equivStrictPartition n).symm p` to `YoungDiagram`. -/
theorem equivStrictPartition_symm_apply_coe (n : ℕ) (p : Nat.Partition.distincts n) :
    ((equivStrictPartition n).symm p).1 = ofPartition p.1 := by rfl

@[simp] theorem rowLen_equivStrictPartition_symm (n : ℕ) (p : Nat.Partition.distincts n)
    (i : ℕ) : ((equivStrictPartition n).symm p).1.rowLen i =
      (p.1.parts.sort (· ≥ ·)).getD i 0 := rowLen_ofPartition p.1 i

/-- A Young diagram represents an odd partition if every positive row length is odd. -/
def IsOddPartition (μ : _root_.YoungDiagram) : Prop := ∀ i : ℕ, 0 < μ.rowLen i → Odd (μ.rowLen i)

/-- Definitional unfolding of `IsOddPartition`. -/
theorem isOddPartition_def (μ : _root_.YoungDiagram) :
    IsOddPartition μ = (∀ i : ℕ, 0 < μ.rowLen i → Odd (μ.rowLen i)) := by rfl

@[simp, grind =] theorem isOddPartition_iff {μ : _root_.YoungDiagram} :
    IsOddPartition μ ↔ ∀ i : ℕ, 0 < μ.rowLen i → Odd (μ.rowLen i) := Iff.rfl

/-- Characterization of `IsOddPartition` via membership in `μ.rowLens`. -/
theorem isOddPartition_iff_forall_mem_rowLens {μ : _root_.YoungDiagram} :
    IsOddPartition μ ↔ ∀ x ∈ μ.rowLens, Odd x := by
  rw [isOddPartition_iff]; refine ⟨fun h x hx ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [rowLens, List.mem_map] at hx; obtain ⟨i, hi, rfl⟩ := hx
    exact h i (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (List.mem_range.mp hi)))
  · exact h _ (by rw [rowLens, List.mem_map]; exact ⟨i, List.mem_range.mpr
      (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr hi)), rfl⟩)

/-- The empty Young diagram represents an odd partition. -/
theorem isOddPartition_bot : IsOddPartition (⊥ : _root_.YoungDiagram) := by simp

/-- Decidability of `IsOddPartition`. -/
instance instDecidableIsOddPartition (μ : _root_.YoungDiagram) : Decidable (IsOddPartition μ) :=
  decidable_of_iff (∀ x ∈ μ.rowLens, Odd x) isOddPartition_iff_forall_mem_rowLens.symm

/-- Non-degenerate positive witness for `IsOddPartition`: the partition `(3, 1)`. -/
theorem exists_isOddPartition : ∃ μ : _root_.YoungDiagram, μ ≠ ⊥ ∧ IsOddPartition μ := by
  let μ : _root_.YoungDiagram := ofRowLensFin ![3, 1] (by decide)
  refine ⟨μ, ?_, ?_⟩
  · intro h
    have h0 : μ.rowLen 0 = 3 := rowLen_ofRowLensFin (n := 2) _ _ ⟨0, by decide⟩
    simp [h] at h0
  · rw [isOddPartition_iff]
    intro i hi
    by_cases hi2 : i < 2
    · rw [rowLen_ofRowLensFin (n := 2) _ _ ⟨i, hi2⟩] at hi ⊢
      match i with
      | 0 => exact (by decide : Odd 3)
      | 1 => exact (by decide : Odd 1)
      | _ + 2 => omega
    · rw [rowLen_ofRowLensFin_eq_zero_of_le (n := 2) _ _ (not_lt.mp hi2)] at hi
      omega

/-- Negative witness for `IsOddPartition`: the partition `(2)`. -/
theorem exists_not_isOddPartition : ∃ μ : _root_.YoungDiagram, ¬ IsOddPartition μ := by
  let μ : _root_.YoungDiagram := ofRowLensFin ![2] (by decide)
  refine ⟨μ, fun h ↦ ?_⟩
  have h0 := isOddPartition_iff.mp h 0 (by rw [rowLen_ofRowLensFin _ _ ⟨0, by decide⟩]; decide)
  rw [rowLen_ofRowLensFin _ _ ⟨0, by decide⟩] at h0
  revert h0
  decide

/-- Equivalence between odd Young diagrams of size `n` and `Nat.Partition.odds n`. -/
def equivOddPartition (n : ℕ) :
    { μ : _root_.YoungDiagram // μ.card = n ∧ IsOddPartition μ } ≃ Nat.Partition.odds n where
  toFun μ := ⟨μ.1.toPartition μ.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦
    Nat.not_even_iff_odd.mpr (isOddPartition_iff_forall_mem_rowLens.mp μ.2.2 x
      (Multiset.mem_coe.mp hx))⟩⟩
  invFun p := ⟨ofPartition p.1, card_ofPartition p.1, by
    rw [isOddPartition_iff_forall_mem_rowLens, rowLens_ofPartition_eq_sort_parts]
    intro x hx; rw [Multiset.mem_sort] at hx
    exact Nat.not_even_iff_odd.mp ((Finset.mem_filter.mp p.2).2 x hx)⟩
  left_inv μ := Subtype.ext (ofPartition_toPartition μ.2.1)
  right_inv _ := Subtype.ext toPartition_ofPartition

/-- Coercion of `equivOddPartition n μ` to `Nat.Partition n`. -/
theorem equivOddPartition_apply_coe (n : ℕ)
    (μ : { μ : _root_.YoungDiagram // μ.card = n ∧ IsOddPartition μ }) :
    (equivOddPartition n μ).1 = μ.1.toPartition μ.2.1 := by rfl

@[simp] theorem equivOddPartition_apply_parts (n : ℕ)
    (μ : { μ : _root_.YoungDiagram // μ.card = n ∧ IsOddPartition μ }) :
    (equivOddPartition n μ).1.parts = μ.1.rowLens := by rfl

/-- Coercion of `(equivOddPartition n).symm p` to `YoungDiagram`. -/
theorem equivOddPartition_symm_apply_coe (n : ℕ) (p : Nat.Partition.odds n) :
    ((equivOddPartition n).symm p).1 = ofPartition p.1 := by rfl

@[simp] theorem rowLen_equivOddPartition_symm (n : ℕ) (p : Nat.Partition.odds n) (i : ℕ) :
    ((equivOddPartition n).symm p).1.rowLen i = (p.1.parts.sort (· ≥ ·)).getD i 0 :=
  rowLen_ofPartition p.1 i

/-- Shifting `μ` one column to the left, deleting its first column. -/
def shiftLeft (μ : _root_.YoungDiagram) : _root_.YoungDiagram :=
  μ.transpose.eraseFirstRow.transpose

/-- Definitional unfolding of `shiftLeft`. -/
theorem shiftLeft_def (μ : _root_.YoungDiagram) :
    shiftLeft μ = μ.transpose.eraseFirstRow.transpose := by rfl

@[simp, grind =] theorem mem_shiftLeft {μ : _root_.YoungDiagram} {c : ℕ × ℕ} :
    c ∈ shiftLeft μ ↔ (c.1, c.2 + 1) ∈ μ := by
  rw [shiftLeft_def, mem_transpose, mem_eraseFirstRow, mem_transpose]; simp

@[simp, grind =] theorem rowLen_shiftLeft (μ : _root_.YoungDiagram) (i : ℕ) :
    (shiftLeft μ).rowLen i = μ.rowLen i - 1 := by
  rw [shiftLeft_def, rowLen_transpose, colLen_eraseFirstRow, colLen_transpose]

@[simp, grind =] theorem colLen_shiftLeft (μ : _root_.YoungDiagram) (j : ℕ) :
    (shiftLeft μ).colLen j = μ.colLen (j + 1) := by
  rw [shiftLeft_def, colLen_transpose, rowLen_eraseFirstRow, rowLen_transpose]

@[simp] theorem shiftLeft_bot : shiftLeft (⊥ : _root_.YoungDiagram) = ⊥ := by ext ⟨i, j⟩; simp

/-- Shifting `μ` left removes `μ.colLen 0` cells. -/
theorem card_shiftLeft_add_colLen_zero (μ : _root_.YoungDiagram) :
    (shiftLeft μ).card + μ.colLen 0 = μ.card := by
  rw [shiftLeft_def, card_transpose, ← rowLen_transpose μ 0,
    card_eraseFirstRow_add_rowLen_zero, card_transpose]

/-- Diagonal hook length in `shiftLeft μ` equals the shifted hook length in `μ` when
`(i, i + 1) ∈ μ`. -/
theorem hookLength_shiftLeft_diag {μ : _root_.YoungDiagram} {i : ℕ} (h : (i, i + 1) ∈ μ) :
    (shiftLeft μ).hookLength (i, i) = μ.hookLength (i, i + 1) := by
  have := mem_iff_lt_rowLen.mp h
  simp only [hookLength_def, armLength_def, legLength_def, rowLen_shiftLeft, colLen_shiftLeft]
  omega

/-- The Frobenius diagonal hook lengths of `μ` sum to `μ.card`. -/
theorem sum_diag_hookLength (μ : _root_.YoungDiagram) :
    ∑ i ∈ Finset.range μ.durfeeLen, μ.hookLength (i, i) = μ.card := by
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ μ.hookLength (i, i)) μ.durfeeLen,
    card_eq_durfeeLen_add_sum_frobArm_add_frobLeg]
  have hterm : ∀ i : Fin μ.durfeeLen,
      μ.hookLength (i.val, i.val) = 1 + (μ.frobArm i + μ.frobLeg i) := fun i ↦ by
    simp only [hookLength_def, armLength_def, legLength_def, frobArm_apply, frobLeg_apply]; omega
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- Cell membership in `_root_.YoungDiagram.dropRows r μ`. -/
theorem mem_dropRows {r : ℕ} {μ : _root_.YoungDiagram} {c : ℕ × ℕ} :
    c ∈ dropRows r μ ↔ (r + c.1, c.2) ∈ μ := by
  rw [mem_iff_lt_rowLen, rowLen_dropRows, mem_iff_lt_rowLen]

/-- Column lengths of `_root_.YoungDiagram.dropRows r μ`. -/
theorem colLen_dropRows (r : ℕ) (μ : _root_.YoungDiagram) (j : ℕ) :
    (dropRows r μ).colLen j = μ.colLen j - r :=
  eq_of_forall_lt_iff fun _ ↦ by
    rw [← mem_iff_lt_colLen, mem_dropRows, mem_iff_lt_colLen]; dsimp only; omega

/-- Dropping `0` rows leaves `μ` unchanged. -/
theorem dropRows_zero (μ : _root_.YoungDiagram) : dropRows 0 μ = μ :=
  rowLen_injective <| funext fun i ↦ by simp

/-- Dropping `r` rows from `⊥` yields `⊥`. -/
theorem dropRows_bot (r : ℕ) : dropRows r (⊥ : _root_.YoungDiagram) = ⊥ :=
  rowLen_injective <| funext fun i ↦ by simp

/-- Dropping the first `r` rows decomposes `μ.card` into `(dropRows r μ).card` and the top `r`
rows. -/
theorem card_add_sum_take_rowLen (r : ℕ) (μ : _root_.YoungDiagram) :
    (dropRows r μ).card + ∑ i ∈ Finset.range r, μ.rowLen i = μ.card := by
  have hcol : (dropRows r μ).colLen 0 ≤ μ.colLen 0 := by rw [colLen_zero_dropRows]; omega
  rw [card_eq_sum_range_rowLen (dropRows r μ) hcol,
    card_eq_sum_range_rowLen μ (Nat.le_add_left (μ.colLen 0) r), Finset.sum_range_add]
  simp_rw [rowLen_dropRows]; omega

/-- The `(t, r)`-Schmidt weight `∑ k, μ.rowLen (k * t + (r - 1))` (`1`-based offset `r`). -/
def schmidtWeight (t r : ℕ) (μ : _root_.YoungDiagram) : ℕ :=
  ∑ k ∈ Finset.range (μ.colLen 0), μ.rowLen (k * t + (r - 1))

/-- Definitional unfolding of `schmidtWeight`. -/
theorem schmidtWeight_def (t r : ℕ) (μ : _root_.YoungDiagram) :
    schmidtWeight t r μ = ∑ k ∈ Finset.range (μ.colLen 0), μ.rowLen (k * t + (r - 1)) := by rfl

@[simp] theorem schmidtWeight_bot (t r : ℕ) : schmidtWeight t r (⊥ : _root_.YoungDiagram) = 0 := by
  simp [schmidtWeight_def]

/-- Expression for `schmidtWeight t r μ` over any sufficient upper bound `K` (requires `1 ≤ t`). -/
theorem schmidtWeight_eq_sum_range_of_le {t r : ℕ} (ht : 1 ≤ t)
    (μ : _root_.YoungDiagram) {K : ℕ} (hK : μ.colLen 0 ≤ K * t + (r - 1)) :
    schmidtWeight t r μ = ∑ k ∈ Finset.range K, μ.rowLen (k * t + (r - 1)) := by
  rw [schmidtWeight_def]
  rcases le_or_gt K (μ.colLen 0) with hle | hlt
  · refine (Finset.sum_subset (Finset.range_subset_range.mpr hle) fun k _ hk ↦ ?_).symm
    rw [Finset.mem_range, not_lt] at hk; exact rowLen_eq_zero_of_colLen_le (hK.trans (by gcongr))
  · refine Finset.sum_subset (Finset.range_subset_range.mpr hlt.le) fun k _ hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    exact rowLen_eq_zero_of_colLen_le (hk.trans ((Nat.le_mul_of_pos_right k ht).trans
      (Nat.le_add_right _ _)))

/-- For `1 ≤ t`, `schmidtWeight t r μ ≤ μ.card`. -/
theorem schmidtWeight_le_card {t : ℕ} (ht : 1 ≤ t) (r : ℕ) (μ : _root_.YoungDiagram) :
    schmidtWeight t r μ ≤ μ.card := by
  rw [schmidtWeight_def,
    card_eq_sum_range_rowLen μ (le_max_left (μ.colLen 0) (μ.colLen 0 * t + r))]
  have hinj : Function.Injective (fun k : ℕ ↦ k * t + (r - 1)) := fun a b hab ↦
    Nat.mul_right_cancel ht (Nat.add_right_cancel hab)
  rw [← Finset.sum_image (f := fun i ↦ μ.rowLen i) (fun _ _ _ _ h ↦ hinj h)]
  refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  rw [Finset.mem_range] at hk ⊢; rw [lt_max_iff]; right
  have : k * t + t ≤ μ.colLen 0 * t := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right t hk
  omega

/-- If `μ` has fewer than `r` rows, `schmidtWeight t r μ = 0`. -/
theorem schmidtWeight_eq_zero_of_colLen_lt {t r : ℕ} {μ : _root_.YoungDiagram}
    (h : μ.colLen 0 < r) : schmidtWeight t r μ = 0 := by
  rw [schmidtWeight_def]; exact Finset.sum_eq_zero fun k _ ↦ rowLen_eq_zero_of_colLen_le (by omega)

/-- Shifting `s` rows up shifts the offset of `schmidtWeight` from `r` to `r + s`. -/
theorem schmidtWeight_dropRows {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) (s : ℕ)
    (μ : _root_.YoungDiagram) :
    schmidtWeight t r (dropRows s μ) = schmidtWeight t (r + s) μ := by
  let K := μ.colLen 0
  have h1 : (dropRows s μ).colLen 0 ≤ K * t + (r - 1) := by
    rw [colLen_zero_dropRows]
    exact (Nat.sub_le _ _).trans ((Nat.le_mul_of_pos_right K ht).trans (Nat.le_add_right _ _))
  rw [schmidtWeight_eq_sum_range_of_le ht _ h1, schmidtWeight_eq_sum_range_of_le ht _
    ((Nat.le_mul_of_pos_right K ht).trans (Nat.le_add_right _ _))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [rowLen_dropRows, show s + (k * t + (r - 1)) = k * t + (r + s - 1) by omega]

/-- Reduction of `(t, r)`-Schmidt weight (`1 ≤ t`, `1 ≤ r`) to `(t, 1)`-Schmidt weight of
`dropRows (r - 1) μ`. -/
theorem schmidtWeight_dropRows_sub_one {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r)
    (μ : _root_.YoungDiagram) :
    schmidtWeight t 1 (dropRows (r - 1) μ) = schmidtWeight t r μ := by
  rw [schmidtWeight_dropRows ht le_rfl (r - 1) μ, Nat.add_sub_cancel' hr]

/-- Recurrence `schmidtWeight t 1 μ = μ.rowLen 0 + schmidtWeight t 1 (dropRows t μ)` for `1 ≤ t`.
-/
theorem schmidtWeight_one_eq_rowLen_zero_add {t : ℕ} (ht : 1 ≤ t) (μ : _root_.YoungDiagram) :
    schmidtWeight t 1 μ = μ.rowLen 0 + schmidtWeight t 1 (dropRows t μ) := by
  have h1 : μ.colLen 0 ≤ (μ.colLen 0 + 1) * t + (1 - 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ ht)
  have h2 : (dropRows t μ).colLen 0 ≤ μ.colLen 0 * t + (1 - 1) := by
    rw [colLen_zero_dropRows]; exact (Nat.sub_le _ _).trans (Nat.le_mul_of_pos_right _ ht)
  rw [schmidtWeight_eq_sum_range_of_le ht μ h1,
    schmidtWeight_eq_sum_range_of_le ht (dropRows t μ) h2, Finset.sum_range_succ']
  simp only [zero_mul, Nat.sub_self, add_zero, rowLen_dropRows]; rw [add_comm]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_one_mul, add_comm t _]

/-- The unskipped `(t, r)`-weight `μ.card - schmidtWeight t r μ`. -/
def unskippedWeight (t r : ℕ) (μ : _root_.YoungDiagram) : ℕ := μ.card - schmidtWeight t r μ

/-- Definitional unfolding of `unskippedWeight`. -/
theorem unskippedWeight_def (t r : ℕ) (μ : _root_.YoungDiagram) :
    unskippedWeight t r μ = μ.card - schmidtWeight t r μ := by rfl

@[simp] theorem unskippedWeight_bot (t r : ℕ) :
    unskippedWeight t r (⊥ : _root_.YoungDiagram) = 0 := by
  simp [unskippedWeight_def]

/-- For `1 ≤ t`, `unskippedWeight t r μ + schmidtWeight t r μ = μ.card`. -/
theorem unskippedWeight_add_schmidtWeight {t : ℕ} (ht : 1 ≤ t) (r : ℕ)
    (μ : _root_.YoungDiagram) : unskippedWeight t r μ + schmidtWeight t r μ = μ.card :=
  Nat.sub_add_cancel (schmidtWeight_le_card ht r μ)

/-- There are finitely many Young diagrams of cardinality at most `N`. -/
theorem finite_card_le (N : ℕ) : Finite { μ : _root_.YoungDiagram // μ.card ≤ N } := by
  let U : Finset (Finset (ℕ × ℕ)) := (Finset.range N ×ˢ Finset.range N).powerset
  refine Finite.of_injective
    (fun μ : { μ : _root_.YoungDiagram // μ.card ≤ N } ↦ (⟨μ.1.cells, ?_⟩ : U))
    (fun _ _ h ↦ Subtype.ext (_root_.YoungDiagram.ext
      (congrArg (fun x : U ↦ (x : Finset (ℕ × ℕ))) h)))
  simp only [U, Finset.mem_powerset, Finset.subset_iff, Finset.mem_product, Finset.mem_range]
  rintro ⟨i, j⟩ hij
  have hsub : Finset.range (i + 1) ×ˢ Finset.range (j + 1) ⊆ μ.1.cells := by
    rintro ⟨a, b⟩ hab; simp only [Finset.mem_product, Finset.mem_range] at hab
    exact μ.1.up_left_mem (by omega) (by omega) ((mem_cells _).mp hij)
  have hcard := (Finset.card_le_card hsub).trans μ.2
  simp only [Finset.card_product, Finset.card_range] at hcard
  exact ⟨lt_of_lt_of_le (Nat.lt_succ_self i) ((Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans
    hcard), lt_of_lt_of_le (Nat.lt_succ_self j) ((Nat.le_mul_of_pos_left _ (Nat.succ_pos i)).trans
    hcard)⟩

private theorem finite_of_card_bound {P : _root_.YoungDiagram → Prop} (N : ℕ)
    (hN : ∀ μ, P μ → μ.card ≤ N) : Finite { μ : _root_.YoungDiagram // P μ } := by
  have := finite_card_le N
  exact Finite.of_injective (fun μ : { μ : _root_.YoungDiagram // P μ } ↦
    (⟨μ.1, hN μ.1 μ.2⟩ : { ν : _root_.YoungDiagram // ν.card ≤ N }))
    (fun _ _ h ↦ Subtype.ext
      (congrArg (Subtype.val : { ν : _root_.YoungDiagram // ν.card ≤ N } → _) h))

private theorem card_le_mul_schmidtWeight_one {t : ℕ} (ht : 1 ≤ t) (μ : _root_.YoungDiagram) :
    μ.card ≤ t * schmidtWeight t 1 μ := by
  let K := μ.colLen 0; have hK1 : μ.colLen 0 ≤ K * t := Nat.le_mul_of_pos_right K ht
  rw [card_eq_sum_range_rowLen μ hK1,
    schmidtWeight_eq_sum_range_of_le ht μ (by simpa using hK1), Finset.mul_sum]
  calc ∑ i ∈ Finset.range (K * t), μ.rowLen i
      = ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range t, μ.rowLen (k * t + j) := by
        clear hK1; induction K with
        | zero => simp
        | succ K ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    _ ≤ ∑ k ∈ Finset.range K, t * μ.rowLen (k * t + (1 - 1)) :=
        Finset.sum_le_sum fun k _ ↦
          (Finset.sum_le_sum fun j _ ↦ μ.rowLen_anti _ _ (Nat.le_add_right _ _)).trans_eq (by simp)

/-- Finiteness of strict partitions with fixed `(2, 1)`-Schmidt weight `n`. -/
theorem finite_isStrictPartition_schmidtWeight (n : ℕ) :
    Finite { lam : _root_.YoungDiagram // lam.IsStrictPartition ∧ schmidtWeight 2 1 lam = n } :=
  finite_of_card_bound (2 * n) fun lam ⟨_, hn⟩ ↦
    (card_le_mul_schmidtWeight_one (by decide : 1 ≤ 2) lam).trans_eq (by rw [hn])

/-- Finiteness of diagrams with fixed first row `k₁` and `(t, r)`-Schmidt weight `n` (`1 ≤ t`,
`1 ≤ r`). -/
theorem finite_rowLen_zero_and_schmidtWeight {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) (k₁ n : ℕ) :
    Finite { lam : _root_.YoungDiagram // lam.rowLen 0 = k₁ ∧ schmidtWeight t r lam = n } :=
  finite_of_card_bound ((r - 1) * k₁ + t * n) fun lam ⟨hk, hn⟩ ↦ by
    have h1 := (card_add_sum_take_rowLen (r - 1) lam).symm
    have h2 : ∑ i ∈ Finset.range (r - 1), lam.rowLen i ≤ (r - 1) * k₁ :=
      (Finset.sum_le_sum fun i _ ↦ lam.rowLen_anti 0 i (Nat.zero_le i)).trans_eq (by simp [hk])
    have h3 : (dropRows (r - 1) lam).card ≤ t * n := by
      rw [← hn, ← schmidtWeight_dropRows_sub_one ht hr lam]
      exact card_le_mul_schmidtWeight_one ht _
    omega

/-- Finiteness of diagrams with fixed first row `k` and unskipped `(t, r)`-weight `n` (`1 < t`). -/
theorem finite_rowLen_zero_and_unskippedWeight {t : ℕ} (ht : 1 < t) (r k n : ℕ) :
    Finite { lam : _root_.YoungDiagram // lam.rowLen 0 = k ∧ unskippedWeight t r lam = n } :=
  finite_of_card_bound (2 * n + k) fun lam ⟨hk, hn⟩ ↦ by
    have ht1 : 1 ≤ t := ht.le; let K := lam.colLen 0 + 1
    have hK_col : lam.colLen 0 ≤ K * t + (r - 1) := by
      have := Nat.le_mul_of_pos_right K ht1; omega
    have hblock : ∀ m, (∑ j ∈ Finset.range m, lam.rowLen (j * t + (r - 1))) +
        ∑ j ∈ Finset.range m, lam.rowLen (j * t + (r - 1) + 1) ≤
        ∑ i ∈ Finset.range (m * t + (r - 1)), lam.rowLen i := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.succ_mul,
          show m * t + t + (r - 1) = m * t + (r - 1) + t from by omega, Finset.sum_range_add]
        have hle2 := Finset.sum_le_sum_of_subset
          (f := fun x ↦ lam.rowLen (m * t + (r - 1) + x)) (Finset.range_subset_range.mpr ht)
        rw [Finset.sum_range_succ, Finset.sum_range_one, add_zero] at hle2; omega
    have hS := schmidtWeight_eq_sum_range_of_le ht1 lam hK_col
    have hC := card_eq_sum_range_rowLen lam hK_col
    have hle := hblock K; rw [← hS, ← hC] at hle
    have hun := unskippedWeight_add_schmidtWeight ht1 r lam
    have hsch : schmidtWeight t r lam ≤ k + unskippedWeight t r lam := by
      rw [hS, Finset.sum_range_succ']; simp only [zero_mul, zero_add]
      have hr0 : lam.rowLen (r - 1) ≤ k := hk ▸ lam.rowLen_anti 0 (r - 1) (Nat.zero_le _)
      have htail : ∑ m ∈ Finset.range (lam.colLen 0), lam.rowLen ((m + 1) * t + (r - 1)) ≤
          ∑ m ∈ Finset.range K, lam.rowLen (m * t + (r - 1) + 1) :=
        (Finset.sum_le_sum fun m _ ↦ lam.rowLen_anti _ _ (by rw [Nat.add_one_mul]; omega)).trans
          (Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (Nat.le_succ _)))
      omega
    omega

/-- Finiteness of diagrams fitting in at most `R` rows with first row `k₁`. -/
theorem finite_colLen_zero_le_and_rowLen_zero_eq (R k₁ : ℕ) :
    Finite { ν : _root_.YoungDiagram // ν.colLen 0 ≤ R ∧ ν.rowLen 0 = k₁ } :=
  finite_of_card_bound (R * k₁) fun ν ⟨hcol, hrow⟩ ↦ by
    rw [card_eq_sum_range_rowLen ν hcol]
    exact (Finset.sum_le_sum fun i _ ↦ ν.rowLen_anti 0 i (Nat.zero_le i)).trans_eq (by simp [hrow])

end YoungDiagram

end Papers.arxiv_2207_14586
