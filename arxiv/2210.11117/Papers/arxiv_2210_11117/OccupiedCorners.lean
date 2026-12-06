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

public import Papers.arxiv_2210_11117.TableauBijection

/-!
# Occupied Corners and Second-Diagonal Correspondence

This module establishes the exact correspondence between occupied corners of a tree-like tableau
and occupied entries along the second diagonal of the associated upper-diagonal complete
non-ambiguous matrix (CNM), and deduces the restricted bijection between corner-free tree-like
tableaux of size `n` (`0 < n`) and upper-diagonal CNMs of size `n + 1` with zero second diagonal.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.isOccupiedCorner_upperDiagonalCNMEquiv_iff` and
  `isOccupiedCorner_upperDiagonalCNMEquiv_iff_secondDiagEntry`: cell-level characterization of
  occupied corners of `upperDiagonalCNMEquivTreeLikeTableau hn M` in terms of second-diagonal
  entries of `M`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.card_occupiedCorners_upperDiagonalCNMEquiv`: the
  number of occupied corners equals the number of `true` entries on the second diagonal.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.hasNoOccupiedCorners_upperDiagonalCNMEquiv_iff` and
  `tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag`: equivalence between tree-like tableaux
  of size `n` (`0 < n`) with no occupied corners and upper-diagonal CNMs of size `n + 1` whose
  second diagonal is identically `false`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.upperDiagonalZeroSecondDiag_four_nonempty` and
  `card_occupiedCorners_three`: concrete non-vacuity witnesses for zero and nonzero occupied-corner
  counts.

## Source correspondence

- Occupied corners and second-diagonal entries, and reduction of corner-free tree-like tableaux:
  Daniel Chen and Sebastian Ohlig, *Associated Permutations of Complete Non-Ambiguous Trees*,
  `arXiv:2210.11117v2`, Section 4.1.2 (Remark 4.17 after Example 4.16) and Section 4.1.3 (opening
  reduction for the Laborde-Zubieta conjecture).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Occupied-Corner to Second-Diagonal Correspondence -/

/-- Under `upperDiagonalCNMEquivTreeLikeTableau`, a compressed cell `(i.val, j.val)` is an occupied
corner of the resulting tree-like tableau if and only if `(internalRowEmb i, internalColEmb j)` is
an occupied entry lying on the second diagonal `(r i).val + (c j).val + 2 = n` of `M`. -/
theorem isOccupiedCorner_upperDiagonalCNMEquiv_iff {n : ℕ} (hn : 2 ≤ n)
    (M : {M : CNM n // M.IsUpperDiagonal})
    (i : Fin M.1.internalRows.card) (j : Fin M.1.internalCols.card) :
    (upperDiagonalCNMEquivTreeLikeTableau hn M).IsOccupiedCorner (i.val, j.val) ↔
      (M.1.internalRowEmb i, M.1.internalColEmb j) ∈ M.1.vertices ∧
        (M.1.internalRowEmb i).val + (M.1.internalColEmb j).val + 2 = n := by
  rcases n with _ | m
  · omega
  have hm : 0 < m := Nat.succ_le_succ_iff.mp hn
  rw [upperDiagonalCNMEquivTreeLikeTableau_succ]
  let T := upperDiagonalCNMToTableau hm M.1 M.2
  obtain ⟨hR, hC, hr_eq, hc_eq⟩ := numRows_colPos_upperDiagonalCNMToTableau hm M.1 M.2
  have hcorner : T.IsCorner (i.val, j.val) ↔
      (M.1.internalRowEmb i).val + (M.1.internalColEmb j).val + 2 = m + 1 := by
    have hc := T.isCorner_iff_rowPos_add_colPos_eq (Fin.cast hR.symm i) (Fin.cast hC.symm j)
    rw [hr_eq i, hc_eq j] at hc
    simp only [Fin.val_cast] at hc
    rw [hc]
    omega
  have hpt : (i.val, j.val) ∈ T.points ↔
      (M.1.internalRowEmb i, M.1.internalColEmb j) ∈ M.1.internals := by
    rw [mem_points_upperDiagonalCNMToTableau_iff hm M.1 M.2 (i.val, j.val)]
    exact ⟨fun ⟨a, b, ha, hb, hint⟩ ↦ Fin.ext ha ▸ Fin.ext hb ▸ hint,
      fun hint ↦ ⟨i, j, rfl, rfl, hint⟩⟩
  rw [TreeLikeTableau.isOccupiedCorner_iff, hcorner, hpt]
  refine ⟨fun ⟨hsum, hint⟩ ↦ ⟨M.1.internals_subset_vertices hint, hsum⟩,
    fun ⟨hv, hsum⟩ ↦ ⟨hsum, ?_⟩⟩
  rw [M.1.isInternal_iff_lt_of_isUpperDiagonal M.2 _ hv]
  dsimp only
  omega

/-- Under `upperDiagonalCNMEquivTreeLikeTableau`, a compressed cell `(i.val, j.val)` is an occupied
corner of the resulting tree-like tableau if and only if `(internalRowEmb i, internalColEmb j)`
equals `secondDiagPos n k` for a unique index `k : Fin (n - 1)` with `M.1.secondDiagEntry k = true`.
-/
theorem isOccupiedCorner_upperDiagonalCNMEquiv_iff_secondDiagEntry {n : ℕ} (hn : 2 ≤ n)
    (M : {M : CNM n // M.IsUpperDiagonal})
    (i : Fin M.1.internalRows.card) (j : Fin M.1.internalCols.card) :
    (upperDiagonalCNMEquivTreeLikeTableau hn M).IsOccupiedCorner (i.val, j.val) ↔
      ∃! k : Fin (n - 1),
        (M.1.internalRowEmb i, M.1.internalColEmb j) = secondDiagPos n k ∧
          M.1.secondDiagEntry k = true := by
  rw [isOccupiedCorner_upperDiagonalCNMEquiv_iff hn M i j]
  refine ⟨?_, ?_⟩
  · rintro ⟨hv, hsum⟩
    let k : Fin (n - 1) := ⟨(M.1.internalColEmb j).val, by omega⟩
    have hpos : (M.1.internalRowEmb i, M.1.internalColEmb j) = secondDiagPos n k :=
      Prod.ext (Fin.ext (by rw [secondDiagPos_fst_val]; dsimp only [k]; omega))
        (Fin.ext (by rw [secondDiagPos_snd_val]))
    exact ⟨k, ⟨hpos, (CNM.secondDiagEntry_eq_true _ _).mpr (hpos ▸ hv)⟩,
      fun k' ⟨hpos', _⟩ ↦ secondDiagPos_injective n (hpos'.symm.trans hpos)⟩
  · rintro ⟨k, ⟨hpos, hentry⟩, _⟩
    have h1 : (M.1.internalRowEmb i).val = (secondDiagPos n k).1.val :=
      congrArg (fun p : Fin n × Fin n ↦ p.1.val) hpos
    have h2 : (M.1.internalColEmb j).val = (secondDiagPos n k).2.val :=
      congrArg (fun p : Fin n × Fin n ↦ p.2.val) hpos
    have := secondDiagPos_sum n k
    exact ⟨hpos.symm ▸ (CNM.secondDiagEntry_eq_true _ _).mp hentry, by omega⟩

/-- The number of occupied corners of `upperDiagonalCNMEquivTreeLikeTableau hn M` equals the number
of occupied entries (`true` values) on the second diagonal of `M`. -/
theorem card_occupiedCorners_upperDiagonalCNMEquiv {n : ℕ} (hn : 2 ≤ n)
    (M : {M : CNM n // M.IsUpperDiagonal}) :
    (upperDiagonalCNMEquivTreeLikeTableau hn M).occupiedCorners.card =
      (Finset.univ.filter fun k : Fin (n - 1) ↦ M.1.secondDiagEntry k = true).card := by
  rcases n with _ | m
  · omega
  have hm : 0 < m := Nat.succ_le_succ_iff.mp hn
  let T := upperDiagonalCNMEquivTreeLikeTableau hn M
  have hcoords : ∀ d ∈ T.occupiedCorners,
      d.1 < M.1.internalRows.card ∧ d.2 < M.1.internalCols.card := fun d hd ↦ by
    have hpt : d ∈ (upperDiagonalCNMToTableau hm M.1 M.2).points := by
      rw [← upperDiagonalCNMEquivTreeLikeTableau_succ hn M]
      exact ((TreeLikeTableau.isOccupiedCorner_iff T d).mp (T.mem_occupiedCorners.mp hd)).2
    rcases (mem_points_upperDiagonalCNMToTableau_iff hm M.1 M.2 d).mp hpt with
      ⟨a, b, ha, hb, _⟩
    exact ⟨ha ▸ a.isLt, hb ▸ b.isLt⟩
  have hsum : ∀ d (hd : d ∈ T.occupiedCorners),
      (M.1.internalRowEmb ⟨d.1, (hcoords d hd).1⟩).val +
        (M.1.internalColEmb ⟨d.2, (hcoords d hd).2⟩).val + 2 = m + 1 ∧
      (M.1.internalRowEmb ⟨d.1, (hcoords d hd).1⟩,
        M.1.internalColEmb ⟨d.2, (hcoords d hd).2⟩) ∈ M.1.vertices := fun d hd ↦
    ((isOccupiedCorner_upperDiagonalCNMEquiv_iff hn M
      ⟨d.1, (hcoords d hd).1⟩ ⟨d.2, (hcoords d hd).2⟩).mp (T.mem_occupiedCorners.mp hd)).symm
  refine Finset.card_bij (fun d hd ↦ (⟨(M.1.internalColEmb ⟨d.2, (hcoords d hd).2⟩).val,
      by have := (hsum d hd).1; omega⟩ : Fin m))
    (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ heq ↦ ?_) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, CNM.secondDiagEntry_eq_true]
    obtain ⟨hs, hv⟩ := hsum d hd
    have hpos : secondDiagPos (m + 1) ⟨(M.1.internalColEmb ⟨d.2, (hcoords d hd).2⟩).val, by omega⟩ =
        (M.1.internalRowEmb ⟨d.1, (hcoords d hd).1⟩, M.1.internalColEmb ⟨d.2, (hcoords d hd).2⟩) :=
      Prod.ext (Fin.ext (by rw [secondDiagPos_fst_val]; dsimp only; omega))
        (Fin.ext (by rw [secondDiagPos_snd_val]))
    rwa [hpos]
  · obtain ⟨hs₁, _⟩ := hsum d₁ hd₁
    obtain ⟨hs₂, _⟩ := hsum d₂ hd₂
    have hc_val : (M.1.internalColEmb ⟨d₁.2, (hcoords d₁ hd₁).2⟩).val =
        (M.1.internalColEmb ⟨d₂.2, (hcoords d₂ hd₂).2⟩).val := by
      simpa using congrArg Fin.val heq
    have hj_eq : (⟨d₁.2, (hcoords d₁ hd₁).2⟩ : Fin M.1.internalCols.card) =
        ⟨d₂.2, (hcoords d₂ hd₂).2⟩ := M.1.internalColEmb.injective (Fin.ext hc_val)
    have hi_eq : (⟨d₁.1, (hcoords d₁ hd₁).1⟩ : Fin M.1.internalRows.card) =
        ⟨d₂.1, (hcoords d₂ hd₂).1⟩ := M.1.internalRowEmb.injective (Fin.ext (by omega))
    exact Prod.ext (congrArg Fin.val hi_eq) (congrArg Fin.val hj_eq)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, CNM.secondDiagEntry_eq_true] at hk
    have hint := CNM.secondDiagPos_mem_internals M.2 hk
    obtain ⟨i, hi⟩ := CNM.mem_internalRows_iff_exists_internalRowEmb.mp
      (CNM.mem_internalRows.mpr ⟨(secondDiagPos (m + 1) k).2, hint⟩)
    obtain ⟨j, hj⟩ := CNM.mem_internalCols_iff_exists_internalColEmb.mp
      (CNM.mem_internalCols.mpr ⟨(secondDiagPos (m + 1) k).1, hint⟩)
    have hoc : T.IsOccupiedCorner (i.val, j.val) := by
      rw [isOccupiedCorner_upperDiagonalCNMEquiv_iff hn M i j, hi, hj]
      exact ⟨hk, secondDiagPos_sum (m + 1) k⟩
    refine ⟨(i.val, j.val), T.mem_occupiedCorners.mpr hoc, Fin.ext ?_⟩
    dsimp only
    have hj' : M.1.internalColEmb ⟨j.val, j.isLt⟩ = (secondDiagPos (m + 1) k).2 := hj
    rw [hj', secondDiagPos_snd_val]

/-! ### Corner-Free Tableaux and Zero Second Diagonal -/

/-- The tree-like tableau `upperDiagonalCNMEquivTreeLikeTableau hn M` has no occupied corners if
and only if every entry on the second diagonal of `M` is `false` (unoccupied). -/
theorem hasNoOccupiedCorners_upperDiagonalCNMEquiv_iff {n : ℕ} (hn : 2 ≤ n)
    (M : {M : CNM n // M.IsUpperDiagonal}) :
    (upperDiagonalCNMEquivTreeLikeTableau hn M).HasNoOccupiedCorners ↔
      ∀ k : Fin (n - 1), M.1.secondDiagEntry k = false := by
  let T := upperDiagonalCNMEquivTreeLikeTableau hn M
  have h1 : T.HasNoOccupiedCorners ↔ T.occupiedCorners.card = 0 := by
    rw [T.hasNoOccupiedCorners_iff, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact forall_congr' fun c ↦ not_congr T.mem_occupiedCorners.symm
  rw [h1, card_occupiedCorners_upperDiagonalCNMEquiv hn M, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  exact forall_congr' fun k ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]

/-- Restricted equivalence between tree-like tableaux of size `n` (`0 < n`) having no occupied
corners and upper-diagonal complete non-ambiguous matrices of size `n + 1` whose second diagonal
is identically `false`. -/
def tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag (n : ℕ) (hn : 0 < n) :
    {T : TreeLikeTableau n // T.HasNoOccupiedCorners} ≃
      {M : CNM (n + 1) // M.IsUpperDiagonal ∧ ∀ k : Fin n, M.secondDiagEntry k = false} :=
  let hn' : 2 ≤ n + 1 := Nat.succ_le_succ hn
  let e := upperDiagonalCNMEquivTreeLikeTableau hn'
  { toFun := fun T ↦ ⟨(e.symm T.1).1, (e.symm T.1).2,
      (hasNoOccupiedCorners_upperDiagonalCNMEquiv_iff hn' (e.symm T.1)).mp (by simpa [e] using T.2)⟩
    invFun := fun M ↦ ⟨e ⟨M.1, M.2.1⟩,
      (hasNoOccupiedCorners_upperDiagonalCNMEquiv_iff hn' ⟨M.1, M.2.1⟩).mpr M.2.2⟩
    left_inv := fun T ↦ Subtype.ext (e.apply_symm_apply T.1)
    right_inv := fun M ↦ Subtype.ext
      (by dsimp only; exact congrArg Subtype.val (e.symm_apply_apply ⟨M.1, M.2.1⟩)) }

@[simp]
theorem tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag_apply_val
    {n : ℕ} (hn : 0 < n) (T : {T : TreeLikeTableau n // T.HasNoOccupiedCorners}) :
    (tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag n hn T).1 =
      tableauToUpperDiagonalCNM T.1 := by
  rw [tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag, Equiv.coe_fn_mk,
    upperDiagonalCNMEquivTreeLikeTableau_symm_succ]

@[simp]
theorem tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag_symm_apply_val
    {n : ℕ} (hn : 0 < n)
    (M : {M : CNM (n + 1) // M.IsUpperDiagonal ∧ ∀ k : Fin n, M.secondDiagEntry k = false}) :
    ((tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag n hn).symm M).1 =
      upperDiagonalCNMToTableau hn M.1 M.2.1 := by
  rw [tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag, Equiv.coe_fn_symm_mk]
  dsimp only
  rw [upperDiagonalCNMEquivTreeLikeTableau_succ]

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Concrete non-vacuity witness: there exists a `4 × 4` upper-diagonal CNM whose second diagonal
is completely zero, obtained from `TreeLikeTableau.sizeThreeNoCorners`. -/
theorem upperDiagonalZeroSecondDiag_four_nonempty :
    Nonempty {M : CNM 4 // M.IsUpperDiagonal ∧ ∀ k : Fin 3, M.secondDiagEntry k = false} :=
  ⟨tltNoOccupiedCornersEquivUpperDiagonalZeroSecondDiag 3 (by decide)
    ⟨TreeLikeTableau.sizeThreeNoCorners, TreeLikeTableau.sizeThreeNoCorners_hasNoOccupiedCorners⟩⟩

/-- Concrete non-vacuity witness with an occupied corner: the tree-like tableau corresponding to
`CNM.three` has exactly one occupied corner. -/
theorem card_occupiedCorners_three :
    (upperDiagonalCNMEquivTreeLikeTableau (by decide : 2 ≤ 3)
      ⟨CNM.three, CNM.three_isUpperDiagonal⟩).occupiedCorners.card = 1 := by
  rw [card_occupiedCorners_upperDiagonalCNMEquiv]
  have hfilt : (Finset.univ.filter fun k : Fin 2 ↦ CNM.three.secondDiagEntry k = true) =
      {⟨0, by omega⟩} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases k
    · rw [CNM.three_secondDiagEntry_zero]
      simp only
    · rw [CNM.three_secondDiagEntry_one]
      simp only [Bool.false_eq_true, false_iff]
      decide
  rw [hfilt, Finset.card_singleton]

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
