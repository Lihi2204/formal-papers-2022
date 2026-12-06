/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishay Haviv, Michal Parnas, "The Binary
   Rank of Circulant Block Matrices", arXiv:2204.08942 (v2), https://arxiv.org/abs/2204.08942v2.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BinaryRank

/-!
# General Upper Bound Method for Block Matrices with Off-Diagonal Ones

Combinatorial rectangle-merging method bounding the binary rank of square block matrices whose
diagonal blocks belong to the special rectangle-partition families `\mathcal{M}_{t, r}` and whose
off-diagonal blocks consist entirely of `1`s.

## Main declarations

- `Papers.arxiv_2204_08942.MemSpecialRectFamily`: membership of an `n × n` `{0, 1}`-matrix in the
  special rectangle-partition family `\mathcal{M}_{t, r}`.
- `Papers.arxiv_2204_08942.blockOffDiagOnes`: square block matrix with prescribed diagonal blocks
  `B i` and `1`s in all off-diagonal blocks, dual to `Matrix.blockDiagonal'` under
  `Matrix.zoComplement`.
- `Papers.arxiv_2204_08942.binaryRank_blockOffDiagOnes_le`: upper bound
  `(blockOffDiagOnes B).binaryRank ≤ ∑ i, (t i - r i) + max_i (r i)` when each diagonal block `B i`
  belongs to `\mathcal{M}_{t_i, r_i}`.
- `Papers.arxiv_2204_08942.binaryRank_le_of_diag_memSpecialRectFamily_of_offDiag_eq_one`:
  corresponding upper bound for any block-indexed matrix whose diagonal blocks lie in
  `\mathcal{M}_{t_i, r_i}` and whose off-diagonal block entries equal `1`.

## Source correspondence

- `circulant_block.tex` (Section 3.1, `circulant_block.tex:430-533`, `arXiv:2204.08942v2`):
  - Definition 3.1 (`circulant_block.tex:433-441`):
    `Papers.arxiv_2204_08942.MemSpecialRectFamily`,
    `Papers.arxiv_2204_08942.memSpecialRectFamily_def`,
    `Papers.arxiv_2204_08942.MemSpecialRectFamily.lt`,
    `Papers.arxiv_2204_08942.MemSpecialRectFamily.pos`,
    `Papers.arxiv_2204_08942.MemSpecialRectFamily.isZeroOne`,
    `Papers.arxiv_2204_08942.MemSpecialRectFamily.submatrix_equiv`,
    `Papers.arxiv_2204_08942.memSpecialRectFamily_submatrix_equiv`.
  - Theorem 3.2 (`circulant_block.tex:459-494`):
    `Papers.arxiv_2204_08942.blockOffDiagOnes`,
    `Papers.arxiv_2204_08942.zoComplement_blockDiagonal'`,
    `Papers.arxiv_2204_08942.zoComplement_blockOffDiagOnes`,
    `Papers.arxiv_2204_08942.binaryRank_blockOffDiagOnes_le`,
    `Papers.arxiv_2204_08942.binaryRank_le_of_diag_memSpecialRectFamily_of_offDiag_eq_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_08942

open Matrix
open scoped BigOperators

/-! ### The special rectangle-partition family `\mathcal{M}_{t, r}` -/

section SpecialRectFamily
variable {R : Type*}

/-- Membership of an `n × n` `{0, 1}`-matrix `M : Matrix (Fin n) (Fin n) R` in the special
rectangle-partition family `\mathcal{M}_{t, r}` (`r < t`, `0 < n`). -/
@[nolint defsWithUnderscore]
def MemSpecialRectFamily [Zero R] [One R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (t r : ℕ) : Prop :=
  r < t ∧ 0 < n ∧ M.IsZeroOne ∧
    ∃ (A B : Fin t → Set (Fin n)),
      M.IsOnesRectPartition t A B ∧
      ({l : Fin t | (l : ℕ) < r}.PairwiseDisjoint A) ∧
      (∃ L ⊆ {l : Fin t | r ≤ (l : ℕ)},
        (∀ l ∈ L, (B l).Nonempty) ∧ L.PairwiseDisjoint B ∧ (⋃ l ∈ L, B l) = Set.univ) ∧
      (∀ s : Fin t, (s : ℕ) < r → ∃ Lₛ ⊆ {l : Fin t | r ≤ (l : ℕ)},
        (∀ l ∈ Lₛ, (B l).Nonempty) ∧ Lₛ.PairwiseDisjoint B ∧ (⋃ l ∈ Lₛ, B l) = (B s)ᶜ)

theorem memSpecialRectFamily_def [Zero R] [One R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (t r : ℕ) :
    MemSpecialRectFamily M t r ↔
      r < t ∧ 0 < n ∧ M.IsZeroOne ∧
        ∃ (A B : Fin t → Set (Fin n)),
          M.IsOnesRectPartition t A B ∧
          ({l : Fin t | (l : ℕ) < r}.PairwiseDisjoint A) ∧
          (∃ L ⊆ {l : Fin t | r ≤ (l : ℕ)},
            (∀ l ∈ L, (B l).Nonempty) ∧ L.PairwiseDisjoint B ∧ (⋃ l ∈ L, B l) = Set.univ) ∧
          (∀ s : Fin t, (s : ℕ) < r → ∃ Lₛ ⊆ {l : Fin t | r ≤ (l : ℕ)},
            (∀ l ∈ Lₛ, (B l).Nonempty) ∧ Lₛ.PairwiseDisjoint B ∧ (⋃ l ∈ Lₛ, B l) = (B s)ᶜ) := by
  rfl

/-- Membership in `\mathcal{M}_{t, r}` entails `r < t`. -/
theorem MemSpecialRectFamily.lt [Zero R] [One R] {n t r : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (h : MemSpecialRectFamily M t r) : r < t :=
  h.1

/-- Membership of an `n × n` matrix in `\mathcal{M}_{t, r}` entails `0 < n`. -/
theorem MemSpecialRectFamily.pos [Zero R] [One R] {n t r : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (h : MemSpecialRectFamily M t r) : 0 < n :=
  h.2.1

/-- Every matrix in `\mathcal{M}_{t, r}` is a `{0, 1}`-matrix. -/
theorem MemSpecialRectFamily.isZeroOne [Zero R] [One R] {n t r : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (h : MemSpecialRectFamily M t r) : M.IsZeroOne :=
  h.2.2.1

private lemma preimage_col_partition {α β ι : Type*} (e : α ≃ β) {B : ι → Set β} {L : Set ι}
    {S : Set β} (hne : ∀ l ∈ L, (B l).Nonempty) (hdisj : L.PairwiseDisjoint B)
    (hunion : (⋃ l ∈ L, B l) = S) :
    (∀ l ∈ L, (e ⁻¹' B l).Nonempty) ∧ L.PairwiseDisjoint (fun l ↦ e ⁻¹' B l) ∧
      (⋃ l ∈ L, e ⁻¹' B l) = e ⁻¹' S := by
  refine ⟨fun l hl ↦ let ⟨y, hy⟩ := hne l hl; ⟨e.symm y, by simp [hy]⟩,
    fun l₁ hl₁ l₂ hl₂ h ↦ (hdisj hl₁ hl₂ h).preimage e, ?_⟩
  rw [← Set.preimage_iUnion₂, hunion]

/-- Reindexing the rows and columns of `M` by equivalences preserves membership in
`\mathcal{M}_{t, r}`. -/
theorem MemSpecialRectFamily.submatrix_equiv [Zero R] [One R] {n n' t r : ℕ}
    {M : Matrix (Fin n) (Fin n) R} (h : MemSpecialRectFamily M t r)
    (e₁ e₂ : Fin n' ≃ Fin n) :
    MemSpecialRectFamily (M.submatrix e₁ e₂) t r := by
  rcases h with ⟨hrt, hn, hzo, A, B, hP, hA, ⟨L, hLsub, hLne, hLdisj, hLu⟩, hLs⟩
  refine ⟨hrt, Nat.zero_lt_of_lt (e₁.symm ⟨0, hn⟩).isLt, hzo.submatrix e₁ e₂,
    fun l ↦ e₁ ⁻¹' A l, fun l ↦ e₂ ⁻¹' B l, hP.submatrix_equiv e₁ e₂,
    fun l₁ hl₁ l₂ hl₂ hne ↦ (hA hl₁ hl₂ hne).preimage e₁,
    ⟨L, hLsub, by simpa using preimage_col_partition e₂ hLne hLdisj hLu⟩, fun s hs ↦ ?_⟩
  obtain ⟨Lₛ, hLₛsub, hLₛne, hLₛdisj, hLₛu⟩ := hLs s hs
  exact ⟨Lₛ, hLₛsub, by simpa using preimage_col_partition e₂ hLₛne hLₛdisj hLₛu⟩

@[simp]
theorem memSpecialRectFamily_submatrix_equiv [Zero R] [One R] {n n' : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (e₁ e₂ : Fin n' ≃ Fin n) (t r : ℕ) :
    MemSpecialRectFamily (M.submatrix e₁ e₂) t r ↔ MemSpecialRectFamily M t r :=
  ⟨fun h ↦ by
    have h' := h.submatrix_equiv e₁.symm e₂.symm
    rwa [show (M.submatrix e₁ e₂).submatrix e₁.symm e₂.symm = M by ext; simp] at h',
   fun h ↦ h.submatrix_equiv e₁ e₂⟩

end SpecialRectFamily

/-! ### Block matrices with prescribed diagonal blocks and off-diagonal ones -/

section BlockOffDiagOnes
variable {R : Type*}

/-- The square block matrix indexed by `Σ i, μ i` with diagonal blocks `B i` and `1`s in all
off-diagonal blocks. -/
@[nolint defsWithUnderscore]
def blockOffDiagOnes {ι : Type*} {μ : ι → Type*} [DecidableEq ι] [One R]
    (B : ∀ i, Matrix (μ i) (μ i) R) : Matrix (Σ i, μ i) (Σ i, μ i) R :=
  Matrix.of fun ⟨i, u⟩ ⟨j, v⟩ ↦ if h : i = j then B i u (h ▸ v) else 1

theorem blockOffDiagOnes_def {ι : Type*} {μ : ι → Type*} [DecidableEq ι] [One R]
    (B : ∀ i, Matrix (μ i) (μ i) R) :
    blockOffDiagOnes B =
      Matrix.of fun ⟨i, u⟩ ⟨j, v⟩ ↦ if h : i = j then B i u (h ▸ v) else 1 := by
  rfl

@[simp, grind =]
theorem blockOffDiagOnes_apply_eq {ι : Type*} {μ : ι → Type*} [DecidableEq ι] [One R]
    (B : ∀ i, Matrix (μ i) (μ i) R) (i : ι) (u v : μ i) :
    blockOffDiagOnes B ⟨i, u⟩ ⟨i, v⟩ = B i u v := by
  exact dite_eq_left rfl

/-- Off-diagonal block entries (`i ≠ j`) of `blockOffDiagOnes B` equal `1`. -/
theorem blockOffDiagOnes_apply_ne {ι : Type*} {μ : ι → Type*} [DecidableEq ι] [One R]
    (B : ∀ i, Matrix (μ i) (μ i) R) {i j : ι} (u : μ i) (v : μ j) (h : i ≠ j) :
    blockOffDiagOnes B ⟨i, u⟩ ⟨j, v⟩ = 1 := by
  exact dite_eq_right h

/-- `blockOffDiagOnes B` is a `{0, 1}`-matrix iff every diagonal block `B i` is a
`{0, 1}`-matrix. -/
theorem isZeroOne_blockOffDiagOnes {ι : Type*} {μ : ι → Type*} [DecidableEq ι] [Zero R] [One R]
    (B : ∀ i, Matrix (μ i) (μ i) R) :
    (blockOffDiagOnes B).IsZeroOne ↔ ∀ i, (B i).IsZeroOne := by
  simp only [isZeroOne_iff]
  refine ⟨fun h i u v ↦ by simpa using h ⟨i, u⟩ ⟨i, v⟩, fun h ⟨i, u⟩ ⟨j, v⟩ ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; simpa using h i u v
  · exact Or.inr (blockOffDiagOnes_apply_ne B u v hij)

/-- Taking the `{0, 1}`-complement of a block-diagonal matrix flips off-diagonal blocks to `1`
and takes the `{0, 1}`-complement of each diagonal block. -/
theorem zoComplement_blockDiagonal' {ι : Type*} {μ : ι → Type*} [DecidableEq ι]
    [AddGroup R] [One R] (B : ∀ i, Matrix (μ i) (μ i) R) :
    (blockDiagonal' B).zoComplement = blockOffDiagOnes fun i ↦ (B i).zoComplement := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij; simp
  · rw [zoComplement_apply, blockDiagonal'_apply_ne B u v hij, sub_zero,
      blockOffDiagOnes_apply_ne _ u v hij]

/-- Taking the `{0, 1}`-complement of `blockOffDiagOnes B` yields the block-diagonal matrix whose
diagonal blocks are the `{0, 1}`-complements of `B i`. -/
theorem zoComplement_blockOffDiagOnes {ι : Type*} {μ : ι → Type*} [DecidableEq ι]
    [AddGroup R] [One R] (B : ∀ i, Matrix (μ i) (μ i) R) :
    (blockOffDiagOnes B).zoComplement = blockDiagonal' fun i ↦ (B i).zoComplement := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij; simp
  · rw [zoComplement_apply, blockOffDiagOnes_apply_ne B u v hij, sub_self,
      blockDiagonal'_apply_ne _ u v hij]

end BlockOffDiagOnes

/-! ### General upper bound on the binary rank of `blockOffDiagOnes` -/

section GeneralUpperBound

private lemma binaryRank_le_of_indexed_partition {α β κ R : Type*}
    [Fintype α] [Fintype β] [Fintype κ] [One R]
    {M : Matrix α β R} {d : ℕ} (hd : Fintype.card κ = d)
    {A : κ → Set α} {C : κ → Set β}
    (h1 : ∀ k i j, i ∈ A k → j ∈ C k → M i j = 1)
    (hdisj : ∀ k₁ k₂ i j, i ∈ A k₁ → j ∈ C k₁ → i ∈ A k₂ → j ∈ C k₂ → k₁ = k₂)
    (hcov : ∀ i j, M i j = 1 → ∃ k, i ∈ A k ∧ j ∈ C k) :
    M.binaryRank ≤ d := by
  rw [binaryRank_le_iff_exists_isOnesRectPartition]
  let e : Fin d ≃ κ := (Fintype.equivFinOfCardEq hd).symm
  refine ⟨fun l ↦ A (e l), fun l ↦ C (e l), ?_⟩
  rw [isOnesRectPartition_def]
  exact ⟨fun l i j hi hj ↦ h1 (e l) i j hi hj,
    fun l₁ l₂ i j hi₁ hj₁ hi₂ hj₂ ↦ e.injective (hdisj _ _ i j hi₁ hj₁ hi₂ hj₂),
    fun i j hij ↦ let ⟨k, hi, hj⟩ := hcov i j hij; ⟨e.symm k, by simp [hi], by simp [hj]⟩⟩

private lemma special_row_eq_of_mem {t r n : ℕ} {A : Fin t → Set (Fin n)}
    (hA : {l : Fin t | (l : ℕ) < r}.PairwiseDisjoint A)
    {s₁ s₂ : ℕ} (hs₁ : s₁ < r) (hs₂ : s₂ < r) (hrt : r < t) {u : Fin n}
    (hu₁ : u ∈ A ⟨s₁, hs₁.trans hrt⟩) (hu₂ : u ∈ A ⟨s₂, hs₂.trans hrt⟩) :
    s₁ = s₂ := by
  by_contra hne
  have hfin_ne : (⟨s₁, hs₁.trans hrt⟩ : Fin t) ≠ ⟨s₂, hs₂.trans hrt⟩ :=
    fun h ↦ hne (congrArg Fin.val h)
  exact Set.disjoint_left.mp (hA hs₁ hs₂ hfin_ne) hu₁ hu₂

/-- **General block-merging binary rank upper bound**: if `0 < m` and each diagonal block `B i`
(`i : Fin m`) belongs to `\mathcal{M}_{t_i, r_i}`, then the binary rank of `blockOffDiagOnes B`
is at most `∑ i, (t i - r i) + max_i (r i)`. -/
theorem binaryRank_blockOffDiagOnes_le {R : Type*} [Zero R] [One R]
    {m : ℕ} (hm : 0 < m) {n t r : Fin m → ℕ}
    {B : ∀ i : Fin m, Matrix (Fin (n i)) (Fin (n i)) R}
    (hB : ∀ i : Fin m, MemSpecialRectFamily (B i) (t i) (r i)) :
    (blockOffDiagOnes B).binaryRank ≤
      (∑ i : Fin m, (t i - r i)) +
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) r := by
  classical
  let rmax : ℕ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) r
  have hle_rmax : ∀ i : Fin m, r i ≤ rmax := fun i ↦ Finset.le_sup' r (Finset.mem_univ i)
  have hrt : ∀ i : Fin m, r i < t i := fun i ↦ (hB i).lt
  choose Aᵢ Cᵢ hAC using fun i ↦ (hB i).2.2.2
  have hPᵢ : ∀ i, (B i).IsOnesRectPartition (t i) (Aᵢ i) (Cᵢ i) := fun i ↦ (hAC i).1
  have hA_disj : ∀ i, {l : Fin (t i) | (l : ℕ) < r i}.PairwiseDisjoint (Aᵢ i) :=
    fun i ↦ (hAC i).2.1
  choose L₀ hL₀ using fun i ↦ (hAC i).2.2.1
  choose Lₛ hLₛ using fun (i : Fin m) (s : Fin (r i)) ↦
    (hAC i).2.2.2 ⟨s, s.isLt.trans (hrt i)⟩ s.isLt
  let lOf (j : Fin m) (k : Fin (t j - r j)) : Fin (t j) := ⟨r j + k, by omega⟩
  let Covers (j i : Fin m) (u : Fin (n i)) (s : Fin (r j)) : Prop :=
    ∃ hsi : (s : ℕ) < r i, u ∈ Aᵢ i ⟨s, hsi.trans (hrt i)⟩
  have hCovers_uniq : ∀ {j i : Fin m} {u : Fin (n i)} {s₁ s₂ : Fin (r j)},
      Covers j i u s₁ → Covers j i u s₂ → s₁ = s₂ :=
    fun ⟨hs₁, hu₁⟩ ⟨hs₂, hu₂⟩ ↦ Fin.ext (special_row_eq_of_mem (hA_disj _) hs₁ hs₂ (hrt _) hu₁ hu₂)
  let P_row (s : Fin rmax) : Set (Σ i : Fin m, Fin (n i)) :=
    {x | ∃ hs : (s : ℕ) < r x.1, x.2 ∈ Aᵢ x.1 ⟨s, hs.trans (hrt x.1)⟩}
  let P_col (s : Fin rmax) : Set (Σ i : Fin m, Fin (n i)) :=
    {y | ∃ hs : (s : ℕ) < r y.1, y.2 ∈ Cᵢ y.1 ⟨s, hs.trans (hrt y.1)⟩}
  let Q_row (j : Fin m) (k : Fin (t j - r j)) : Set (Σ i : Fin m, Fin (n i)) :=
    {x | if h : x.1 = j then (h ▸ x.2) ∈ Aᵢ j (lOf j k)
         else if hex : ∃ s : Fin (r j), Covers j x.1 x.2 s
              then lOf j k ∈ Lₛ j (Classical.choose hex)
              else lOf j k ∈ L₀ j}
  let Q_col (j : Fin m) (k : Fin (t j - r j)) : Set (Σ i : Fin m, Fin (n i)) :=
    {y | ∃ hj : y.1 = j, (hj ▸ y.2) ∈ Cᵢ j (lOf j k)}
  let RectA : (Σ j : Fin m, Fin (t j - r j)) ⊕ Fin rmax → Set (Σ i : Fin m, Fin (n i)) :=
    Sum.elim (fun p ↦ Q_row p.1 p.2) P_row
  let RectC : (Σ j : Fin m, Fin (t j - r j)) ⊕ Fin rmax → Set (Σ i : Fin m, Fin (n i)) :=
    Sum.elim (fun p ↦ Q_col p.1 p.2) P_col
  have hnot_both : ∀ (j : Fin m) (k : Fin (t j - r j)) (s : Fin rmax)
      (x y : Σ i : Fin m, Fin (n i)),
      x ∈ Q_row j k → y ∈ Q_col j k → x ∈ P_row s → y ∈ P_col s → False := by
    rintro j k s ⟨i, u⟩ ⟨j', v⟩ hxQ hyQ hxP hyP
    dsimp only [Q_col, P_row, P_col, Set.mem_ofPred_eq] at hyQ hxP hyP
    obtain ⟨rfl, hvQ⟩ := hyQ
    rcases hxP with ⟨hsi, huP⟩
    rcases hyP with ⟨hsj, hvP⟩
    by_cases hij : i = j'
    · subst hij
      have huQ : u ∈ Aᵢ i (lOf i k) := by simpa [Q_row] using hxQ
      have heq := (hPᵢ i).eq_of_mem huQ hvQ huP hvP
      have hval : r i + (k : ℕ) = (s : ℕ) := by simpa [lOf] using congrArg Fin.val heq
      omega
    · have hex : ∃ s' : Fin (r j'), Covers j' i u s' := ⟨⟨s, hsj⟩, hsi, huP⟩
      have hs_eq : Classical.choose hex = ⟨s, hsj⟩ :=
        hCovers_uniq (Classical.choose_spec hex) ⟨hsi, huP⟩
      have hl_mem : lOf j' k ∈ Lₛ j' ⟨s, hsj⟩ := by
        simpa [Q_row, hij, hex, hs_eq] using hxQ
      have hv_compl : v ∈ (Cᵢ j' ⟨s, hsj.trans (hrt j')⟩)ᶜ := by
        rw [← (hLₛ j' ⟨s, hsj⟩).2.2.2]
        exact Set.mem_biUnion hl_mem hvQ
      exact hv_compl hvP
  have hcard : Fintype.card ((Σ j : Fin m, Fin (t j - r j)) ⊕ Fin rmax) =
      (∑ j : Fin m, (t j - r j)) + rmax := by
    simp [Fintype.card_sum, Fintype.card_sigma]
  refine binaryRank_le_of_indexed_partition hcard (A := RectA) (C := RectC) ?_ ?_ ?_
  · rintro (⟨j, k⟩ | s) ⟨i, u⟩ ⟨j', v⟩ hx hy
    · dsimp only [RectC, Sum.elim_inl, Q_col, Set.mem_ofPred_eq] at hy
      obtain ⟨rfl, hv⟩ := hy
      by_cases hij : i = j'
      · subst hij
        have hu : u ∈ Aᵢ i (lOf i k) := by simpa [RectA, Q_row] using hx
        rw [blockOffDiagOnes_apply_eq]
        exact (hPᵢ i).apply_eq_one hu hv
      · exact blockOffDiagOnes_apply_ne B u v hij
    · dsimp only [RectA, RectC, Sum.elim_inr, P_row, P_col, Set.mem_ofPred_eq] at hx hy
      rcases hx with ⟨hsi, hu⟩
      rcases hy with ⟨hsj, hv⟩
      by_cases hij : i = j'
      · subst hij
        rw [blockOffDiagOnes_apply_eq]
        exact (hPᵢ i).apply_eq_one hu hv
      · exact blockOffDiagOnes_apply_ne B u v hij
  · rintro (⟨j₁, k₁⟩ | s₁) (⟨j₂, k₂⟩ | s₂) ⟨i, u⟩ ⟨j', v⟩ hx₁ hy₁ hx₂ hy₂
    · dsimp only [RectC, Sum.elim_inl, Q_col, Set.mem_ofPred_eq] at hy₁ hy₂
      obtain ⟨rfl, hv₁⟩ := hy₁
      obtain ⟨rfl, hv₂⟩ := hy₂
      suffices hk : lOf j' k₁ = lOf j' k₂ by
        have hval : r j' + (k₁ : ℕ) = r j' + (k₂ : ℕ) := by simpa [lOf] using congrArg Fin.val hk
        exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hval))))
      by_cases hij : i = j'
      · subst hij
        have hu₁ : u ∈ Aᵢ i (lOf i k₁) := by simpa [RectA, Q_row] using hx₁
        have hu₂ : u ∈ Aᵢ i (lOf i k₂) := by simpa [RectA, Q_row] using hx₂
        exact (hPᵢ i).eq_of_mem hu₁ hv₁ hu₂ hv₂
      · by_cases hex : ∃ s : Fin (r j'), Covers j' i u s
        · have hl₁ : lOf j' k₁ ∈ Lₛ j' (Classical.choose hex) := by
            simpa [RectA, Q_row, hij, hex] using hx₁
          have hl₂ : lOf j' k₂ ∈ Lₛ j' (Classical.choose hex) := by
            simpa [RectA, Q_row, hij, hex] using hx₂
          by_contra hne
          exact Set.disjoint_left.mp ((hLₛ j' (Classical.choose hex)).2.2.1 hl₁ hl₂ hne) hv₁ hv₂
        · have hl₁ : lOf j' k₁ ∈ L₀ j' := by simpa [RectA, Q_row, hij, hex] using hx₁
          have hl₂ : lOf j' k₂ ∈ L₀ j' := by simpa [RectA, Q_row, hij, hex] using hx₂
          by_contra hne
          exact Set.disjoint_left.mp ((hL₀ j').2.2.1 hl₁ hl₂ hne) hv₁ hv₂
    · exact False.elim (hnot_both j₁ k₁ s₂ ⟨i, u⟩ ⟨j', v⟩ hx₁ hy₁ hx₂ hy₂)
    · exact False.elim (hnot_both j₂ k₂ s₁ ⟨i, u⟩ ⟨j', v⟩ hx₂ hy₂ hx₁ hy₁)
    · dsimp only [RectA, Sum.elim_inr, P_row, Set.mem_ofPred_eq] at hx₁ hx₂
      rcases hx₁ with ⟨hs₁, hu₁⟩
      rcases hx₂ with ⟨hs₂, hu₂⟩
      exact congrArg Sum.inr (Fin.ext (special_row_eq_of_mem (hA_disj i) hs₁ hs₂ (hrt i) hu₁ hu₂))
  · rintro ⟨i, u⟩ ⟨j, v⟩ hxy
    by_cases hij : i = j
    · subst hij
      rw [blockOffDiagOnes_apply_eq] at hxy
      obtain ⟨l, hu, hv⟩ := (hPᵢ i).exists_mem hxy
      by_cases hl : (l : ℕ) < r i
      · refine ⟨Sum.inr ⟨l, hl.trans_le (hle_rmax i)⟩, ⟨hl, hu⟩, ⟨hl, hv⟩⟩
      · let k : Fin (t i - r i) := ⟨(l : ℕ) - r i, by omega⟩
        have hlk : lOf i k = l := Fin.ext (by dsimp [lOf, k]; omega)
        refine ⟨Sum.inl ⟨i, k⟩, ?_, ⟨rfl, by simpa [hlk] using hv⟩⟩
        simpa [RectA, Q_row, hlk] using hu
    · by_cases hex : ∃ s : Fin (r j), Covers j i u s
      · let s₀ : Fin (r j) := Classical.choose hex
        obtain ⟨hs₀i, hu₀⟩ : Covers j i u s₀ := Classical.choose_spec hex
        by_cases hv : v ∈ Cᵢ j ⟨s₀, s₀.isLt.trans (hrt j)⟩
        · exact ⟨Sum.inr ⟨s₀, s₀.isLt.trans_le (hle_rmax j)⟩, ⟨hs₀i, hu₀⟩, ⟨s₀.isLt, hv⟩⟩
        · have hv_mem : v ∈ ⋃ l ∈ Lₛ j s₀, Cᵢ j l := by
            rw [(hLₛ j s₀).2.2.2]; exact hv
          obtain ⟨l, hl_mem, hvl⟩ := Set.mem_iUnion₂.mp hv_mem
          have hrl : r j ≤ (l : ℕ) := (hLₛ j s₀).1 hl_mem
          let k : Fin (t j - r j) := ⟨(l : ℕ) - r j, by omega⟩
          have hlk : lOf j k = l := Fin.ext (by dsimp [lOf, k]; omega)
          refine ⟨Sum.inl ⟨j, k⟩, ?_, ⟨rfl, by simpa [hlk] using hvl⟩⟩
          simpa [RectA, Q_row, hij, hex, s₀, hlk] using hl_mem
      · have hv_mem : v ∈ ⋃ l ∈ L₀ j, Cᵢ j l := by
          rw [(hL₀ j).2.2.2]; trivial
        obtain ⟨l, hl_mem, hvl⟩ := Set.mem_iUnion₂.mp hv_mem
        have hrl : r j ≤ (l : ℕ) := (hL₀ j).1 hl_mem
        let k : Fin (t j - r j) := ⟨(l : ℕ) - r j, by omega⟩
        have hlk : lOf j k = l := Fin.ext (by dsimp [lOf, k]; omega)
        refine ⟨Sum.inl ⟨j, k⟩, ?_, ⟨rfl, by simpa [hlk] using hvl⟩⟩
        simpa [RectA, Q_row, hij, hex, hlk] using hl_mem

/-- If `0 < m`, `M` is a square block matrix indexed by `Σ i : Fin m, Fin (n i)` whose `i`-th
diagonal block lies in `\mathcal{M}_{t_i, r_i}` for every `i : Fin m`, and all off-diagonal block
entries of `M` equal `1`, then `M.binaryRank ≤ ∑ i, (t i - r i) + max_i (r i)`. -/
theorem binaryRank_le_of_diag_memSpecialRectFamily_of_offDiag_eq_one {R : Type*} [Zero R] [One R]
    {m : ℕ} (hm : 0 < m) {n t r : Fin m → ℕ}
    {M : Matrix (Σ i : Fin m, Fin (n i)) (Σ i : Fin m, Fin (n i)) R}
    (hdiag : ∀ i : Fin m,
      MemSpecialRectFamily
        (M.submatrix (fun u : Fin (n i) ↦ ⟨i, u⟩) (fun v : Fin (n i) ↦ ⟨i, v⟩))
        (t i) (r i))
    (hoff : ∀ (i j : Fin m) (u : Fin (n i)) (v : Fin (n j)), i ≠ j → M ⟨i, u⟩ ⟨j, v⟩ = 1) :
    M.binaryRank ≤
      (∑ i : Fin m, (t i - r i)) +
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) r := by
  let B : ∀ i : Fin m, Matrix (Fin (n i)) (Fin (n i)) R :=
    fun i ↦ M.submatrix (fun u : Fin (n i) ↦ ⟨i, u⟩) (fun v : Fin (n i) ↦ ⟨i, v⟩)
  have hM : M = blockOffDiagOnes B := by
    ext ⟨i, u⟩ ⟨j, v⟩
    by_cases hij : i = j
    · subst hij; simp [B]
    · rw [hoff i j u v hij, blockOffDiagOnes_apply_ne B u v hij]
  rw [hM]
  exact binaryRank_blockOffDiagOnes_le hm hdiag

end GeneralUpperBound

end Papers.arxiv_2204_08942
