module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v6,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.Basic
public import Papers.arxiv_2210_11117.TreeLikeTableaux

/-!
# Bijection Between Upper-Diagonal CNMs and Tree-Like Tableaux

This module constructs the explicit mutual-inverse bijections between upper-diagonal complete
non-ambiguous matrices (CNMs) of size `n` (`2 ≤ n`) and tree-like tableaux of size `n - 1`.

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.CNM.internalRows`, `CNM.internalCols`,
  `CNM.internalRowEmb`, `CNM.internalColEmb`: rows and columns containing internal vertices of a
  CNM and their order-preserving enumerations.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.upperDiagonalCNMToTableau`,
  `tableauToUpperDiagonalCNM`, `tableauToUpperDiagonalCNM_isUpperDiagonal`,
  `upperDiagonalCNMToTableau_tableauToUpperDiagonalCNM`,
  `tableauToUpperDiagonalCNM_upperDiagonalCNMToTableau`: explicit mutual-inverse maps between
  upper-diagonal `CNM (m + 1)` (`0 < m`) and `TreeLikeTableau m`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.upperDiagonalCNMEquivTreeLikeTableau`,
  `upperDiagonalCNMEquivTreeLikeTableau_two`, and
  `upperDiagonalCNM_one_nonempty_and_tlt_zero_empty`: canonical equivalence for `2 ≤ n`, concrete
  witness at `n = 2`, and boundary sharpness witness at `n = 1`.

## Source correspondence

- Bijection between upper-diagonal CNMs of size `n` and tree-like tableaux of size `n - 1`:
  Daniel Chen and Sebastian Ohlig, *Associated Permutations of Complete Non-Ambiguous Trees*,
  `arXiv:2210.11117v6`, Section 4.1.

## Formalization Notes

- In Theorem 4.15 (`main.tex`, line 633), the hypothesis `2 ≤ n` is omitted: at `n = 1`,
  `CNM.one` is an upper-diagonal `CNM 1`, whereas `TreeLikeTableau 0` is empty
  (`upperDiagonalCNM_one_nonempty_and_tlt_zero_empty`). We require `2 ≤ n` explicitly.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

namespace CNM

section InternalRowCol

variable {n : ℕ}

/-- The finite set of row indices of `M` that contain at least one internal vertex. -/
def internalRows (M : CNM n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ ∃ j, (i, j) ∈ M.internals

/-- The finite set of column indices of `M` that contain at least one internal vertex. -/
def internalCols (M : CNM n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ ∃ i, (i, j) ∈ M.internals

@[simp]
theorem mem_internalRows {M : CNM n} {i : Fin n} :
    i ∈ M.internalRows ↔ ∃ j, (i, j) ∈ M.internals := by
  simp [internalRows]

@[simp]
theorem mem_internalCols {M : CNM n} {j : Fin n} :
    j ∈ M.internalCols ↔ ∃ i, (i, j) ∈ M.internals := by
  simp [internalCols]

/-- Increasing enumeration of the rows of `M` containing an internal vertex. -/
def internalRowEmb (M : CNM n) : Fin M.internalRows.card ↪o Fin n :=
  M.internalRows.orderEmbOfFin rfl

/-- Increasing enumeration of the columns of `M` containing an internal vertex. -/
def internalColEmb (M : CNM n) : Fin M.internalCols.card ↪o Fin n :=
  M.internalCols.orderEmbOfFin rfl

theorem internalRowEmb_mem (M : CNM n) (a : Fin M.internalRows.card) :
    M.internalRowEmb a ∈ M.internalRows :=
  Finset.orderEmbOfFin_mem M.internalRows rfl a

theorem internalColEmb_mem (M : CNM n) (b : Fin M.internalCols.card) :
    M.internalColEmb b ∈ M.internalCols :=
  Finset.orderEmbOfFin_mem M.internalCols rfl b

theorem mem_internalRows_iff_exists_internalRowEmb {M : CNM n} {i : Fin n} :
    i ∈ M.internalRows ↔ ∃ a : Fin M.internalRows.card, M.internalRowEmb a = i := by
  have himg := Finset.image_orderEmbOfFin_univ M.internalRows rfl
  refine ⟨fun hi ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ M.internalRowEmb_mem a⟩
  rcases Finset.mem_image.mp (himg.symm ▸ hi) with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

theorem mem_internalCols_iff_exists_internalColEmb {M : CNM n} {j : Fin n} :
    j ∈ M.internalCols ↔ ∃ b : Fin M.internalCols.card, M.internalColEmb b = j := by
  have himg := Finset.image_orderEmbOfFin_univ M.internalCols rfl
  refine ⟨fun hj ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ M.internalColEmb_mem b⟩
  rcases Finset.mem_image.mp (himg.symm ▸ hj) with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

end InternalRowCol

end CNM

section Helpers

private theorem root_mem_internals_of_isUpperDiagonal {m : ℕ} (hm : 0 < m)
    {M : CNM (m + 1)} (hUD : M.IsUpperDiagonal) :
    ((0 : Fin (m + 1)), (0 : Fin (m + 1))) ∈ M.internals := by
  have hroot : M.root = ((0 : Fin (m + 1)), (0 : Fin (m + 1))) :=
    Prod.ext (Fin.ext M.root_fst_val) (Fin.ext M.root_snd_val)
  have hmem : ((0 : Fin (m + 1)), (0 : Fin (m + 1))) ∈ M.vertices := hroot ▸ M.root_mem_vertices
  rw [M.isInternal_iff_lt_of_isUpperDiagonal hUD _ hmem]
  simp only [Fin.val_zero]
  omega

private theorem internalRows_pos {m : ℕ} (hm : 0 < m) {M : CNM (m + 1)} (hUD : M.IsUpperDiagonal) :
    0 < M.internalRows.card :=
  Finset.card_pos.mpr
    ⟨0, CNM.mem_internalRows.mpr ⟨0, root_mem_internals_of_isUpperDiagonal hm hUD⟩⟩

private theorem internalCols_pos {m : ℕ} (hm : 0 < m) {M : CNM (m + 1)} (hUD : M.IsUpperDiagonal) :
    0 < M.internalCols.card :=
  Finset.card_pos.mpr
    ⟨0, CNM.mem_internalCols.mpr ⟨0, root_mem_internals_of_isUpperDiagonal hm hUD⟩⟩

private theorem internalRowEmb_zero {m : ℕ} (hm : 0 < m)
    {M : CNM (m + 1)} (hUD : M.IsUpperDiagonal) :
    M.internalRowEmb ⟨0, internalRows_pos hm hUD⟩ = 0 := by
  have h0 := CNM.mem_internalRows.mpr ⟨0, root_mem_internals_of_isUpperDiagonal hm hUD⟩
  rw [CNM.internalRowEmb, Finset.orderEmbOfFin_zero rfl (internalRows_pos hm hUD)]
  exact le_antisymm (Finset.min'_le _ 0 h0) (Fin.zero_le _)

private theorem internalColEmb_zero {m : ℕ} (hm : 0 < m)
    {M : CNM (m + 1)} (hUD : M.IsUpperDiagonal) :
    M.internalColEmb ⟨0, internalCols_pos hm hUD⟩ = 0 := by
  have h0 := CNM.mem_internalCols.mpr ⟨0, root_mem_internals_of_isUpperDiagonal hm hUD⟩
  rw [CNM.internalColEmb, Finset.orderEmbOfFin_zero rfl (internalCols_pos hm hUD)]
  exact le_antisymm (Finset.min'_le _ 0 h0) (Fin.zero_le _)

private theorem xor_rev_mem_internalRows_mem_internalCols {m : ℕ} (hm : 0 < m)
    {M : CNM (m + 1)} (hUD : M.IsUpperDiagonal) (s : Fin (m + 1)) :
    Xor (s.rev ∈ M.internalRows) (s ∈ M.internalCols) := by
  have hs := s.isLt
  have hmem : (s.rev, s) ∈ M.vertices :=
    ((M.isUpperDiagonal_iff_leaves.mp hUD s.rev s).mpr (by rw [Fin.val_rev]; omega)).1
  have hne : (s.rev, s) ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) := fun heq ↦ by
    have h1 : s.rev.val = 0 := congrArg Fin.val (Prod.mk.inj heq).1
    have h2 : s.val = 0 := congrArg Fin.val (Prod.mk.inj heq).2
    rw [Fin.val_rev] at h1
    omega
  have hL : (∃ r ∈ M.vertices, r.1 = s.rev ∧ r.2 < s) ↔ s.rev ∈ M.internalRows := by
    rw [CNM.mem_internalRows]
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · rintro ⟨⟨r1, r2⟩, hr, hr1, hr2⟩
      dsimp only at hr1 hr2
      subst r1
      exact ⟨r2, (M.mem_internals_iff_exists_right hr).mpr ⟨(s.rev, s), hmem, rfl, hr2⟩⟩
    · have hjv := M.internals_subset_vertices hj
      have h0 : s.rev.val + j.val + 1 < m + 1 :=
        (M.isInternal_iff_lt_of_isUpperDiagonal hUD (s.rev, j) hjv).mp hj
      rw [Fin.val_rev] at h0
      exact ⟨(s.rev, j), hjv, rfl, Fin.lt_def.mpr (by dsimp only; omega)⟩
  have hU : (∃ r ∈ M.vertices, r.2 = s ∧ r.1 < s.rev) ↔ s ∈ M.internalCols := by
    rw [CNM.mem_internalCols]
    refine ⟨?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rintro ⟨⟨r1, r2⟩, hr, hr2, hr1⟩
      dsimp only at hr2 hr1
      subst r2
      exact ⟨r1, (M.mem_internals_iff_exists_down hr).mpr ⟨(s.rev, s), hmem, rfl, hr1⟩⟩
    · have hiv := M.internals_subset_vertices hi
      have hlt : i.val + s.val + 1 < m + 1 :=
        (M.isInternal_iff_lt_of_isUpperDiagonal hUD (i, s) hiv).mp hi
      exact ⟨(i, s), hiv, rfl, Fin.lt_def.mpr (by dsimp only; rw [Fin.val_rev]; omega)⟩
  rcases M.nonAmbiguous (s.rev, s) hmem hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨hL.mp ha, fun h ↦ hb (hU.mpr h)⟩
  · exact Or.inr ⟨hU.mp ha, fun h ↦ hb (hL.mpr h)⟩

private theorem internalRowEmb_rev_disjoint_internalColEmb {m : ℕ} (hm : 0 < m)
    {M : CNM (m + 1)} (hUD : M.IsUpperDiagonal) :
    ∀ (a : Fin M.internalRows.card) (b : Fin M.internalCols.card),
      (M.internalRowEmb a).rev ≠ M.internalColEmb b := fun a b heq ↦ by
  have hR : (M.internalColEmb b).rev ∈ M.internalRows := by
    rw [← heq, Fin.rev_rev]
    exact M.internalRowEmb_mem a
  rcases xor_rev_mem_internalRows_mem_internalCols hm hUD (M.internalColEmb b) with
    ⟨_, hnoC⟩ | ⟨_, hnoR⟩
  · exact hnoC (M.internalColEmb_mem b)
  · exact hnoR hR

private theorem exists_internalRowEmb_rev_or_internalColEmb {m : ℕ} (hm : 0 < m)
    {M : CNM (m + 1)} (hUD : M.IsUpperDiagonal) (s : Fin (m + 1)) :
    (∃ a : Fin M.internalRows.card, (M.internalRowEmb a).rev = s) ∨
      (∃ b : Fin M.internalCols.card, M.internalColEmb b = s) := by
  rcases xor_rev_mem_internalRows_mem_internalCols hm hUD s with ⟨hR, _⟩ | ⟨hC, _⟩
  · obtain ⟨a, ha⟩ := CNM.mem_internalRows_iff_exists_internalRowEmb.mp hR
    exact Or.inl ⟨a, by rw [ha, Fin.rev_rev]⟩
  · obtain ⟨b, hb⟩ := CNM.mem_internalCols_iff_exists_internalColEmb.mp hC
    exact Or.inr ⟨b, hb⟩

private theorem eq_of_card_filter_lt_eq {α : Type*} [LinearOrder α] [Fintype α] {x y : α}
    (h : (Finset.univ.filter (· < x)).card = (Finset.univ.filter (· < y)).card) : x = y := by
  have haux : ∀ {u v : α}, u < v →
      (Finset.univ.filter (· < u)).card < (Finset.univ.filter (· < v)).card := fun huv ↦
    Finset.card_lt_card ⟨fun z hz ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact lt_trans hz huv,
      fun hsub ↦ lt_irrefl _
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩))).2⟩
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd h (ne_of_lt (haux hxy))
  · rfl
  · exact absurd h (ne_of_gt (haux hyx))

private theorem card_filter_image_univ {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (P : β → Prop) [DecidablePred P]
    (Q : α → Prop) [DecidablePred Q] (hPQ : ∀ a, P (f a) ↔ Q a) :
    ((Finset.univ.image f).filter P).card = (Finset.univ.filter Q).card := by
  rw [← Finset.card_image_of_injective (Finset.univ.filter Q) hf]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, rfl⟩, hx⟩; exact ⟨a, (hPQ a).mp hx, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, rfl⟩, (hPQ a).mpr ha⟩

private theorem card_filter_lt_rev_eq {m kR kC : ℕ}
    {fR : Fin kR → Fin (m + 1)} {fC : Fin kC → Fin (m + 1)}
    (hfR : StrictMono fR) (hfC : StrictMono fC) (hdisj : ∀ a b, (fR a).rev ≠ fC b)
    (hpart : ∀ s : Fin (m + 1), (∃ a, (fR a).rev = s) ∨ (∃ b, fC b = s)) :
    (∀ a : Fin kR, (Finset.univ.filter (· < (fR a).rev)).card =
      (Finset.univ.filter (fun a' : Fin kR ↦ a < a')).card +
        (Finset.univ.filter (fun b : Fin kC ↦ (fR a).val + (fC b).val < m)).card) ∧
    (∀ b : Fin kC, (Finset.univ.filter (· < fC b)).card =
      (Finset.univ.filter (fun a : Fin kR ↦ ¬ ((fR a).val + (fC b).val < m))).card +
        (Finset.univ.filter (fun b' : Fin kC ↦ b' < b)).card) := by
  let A : Finset (Fin (m + 1)) := Finset.univ.image (fun a ↦ (fR a).rev)
  let B : Finset (Fin (m + 1)) := Finset.univ.image fC
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨b, _, hb⟩
    exact hdisj a b hb.symm
  have hAB_union : A ∪ B = Finset.univ := by
    ext s
    simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hpart s
  have hinjR : Function.Injective (fun a : Fin kR ↦ (fR a).rev) :=
    Fin.rev_injective.comp hfR.injective
  have hsplit : ∀ x : Fin (m + 1), (Finset.univ.filter (· < x)).card =
      (A.filter (· < x)).card + (B.filter (· < x)).card := fun x ↦ by
    rw [← hAB_union, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB_disj)]
  refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [hsplit ((fR a).rev),
      card_filter_image_univ hinjR (· < (fR a).rev) (fun a' ↦ a < a')
        (fun _ ↦ Fin.rev_lt_rev.trans hfR.lt_iff_lt),
      card_filter_image_univ hfC.injective (· < (fR a).rev) (fun b ↦ (fR a).val + (fC b).val < m)
        (fun b ↦ by rw [Fin.lt_def, Fin.val_rev]; have := (fR a).isLt; omega)]
  · rw [hsplit (fC b),
      card_filter_image_univ hinjR (· < fC b) (fun a ↦ ¬ ((fR a).val + (fC b).val < m))
        (fun a ↦ by
          have hne : ((fR a).rev).val ≠ (fC b).val := fun hv ↦ hdisj a b (Fin.ext hv)
          rw [Fin.val_rev] at hne; rw [Fin.lt_def, Fin.val_rev]; have := (fR a).isLt; omega),
      card_filter_image_univ hfC.injective (· < fC b) (fun b' ↦ b' < b) (fun _ ↦ hfC.lt_iff_lt)]

private theorem boundary_coords_unique {m kR kC : ℕ}
    {fR gR : Fin kR → Fin (m + 1)} {fC gC : Fin kC → Fin (m + 1)}
    (hfR : StrictMono fR) (hfC : StrictMono fC) (hfdisj : ∀ a b, (fR a).rev ≠ fC b)
    (hfpart : ∀ s : Fin (m + 1), (∃ a, (fR a).rev = s) ∨ (∃ b, fC b = s))
    (hgR : StrictMono gR) (hgC : StrictMono gC) (hgdisj : ∀ a b, (gR a).rev ≠ gC b)
    (hgpart : ∀ s : Fin (m + 1), (∃ a, (gR a).rev = s) ∨ (∃ b, gC b = s))
    (hinc : ∀ a b, (fR a).val + (fC b).val < m ↔ (gR a).val + (gC b).val < m) :
    (∀ a, fR a = gR a) ∧ (∀ b, fC b = gC b) := by
  have hf := card_filter_lt_rev_eq hfR hfC hfdisj hfpart
  have hg := card_filter_lt_rev_eq hgR hgC hgdisj hgpart
  refine ⟨fun a ↦ Fin.rev_injective (eq_of_card_filter_lt_eq ?_),
    fun b ↦ eq_of_card_filter_lt_eq ?_⟩
  · rw [hf.1 a, hg.1 a]
    congr 2
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinc a b]
  · rw [hf.2 b, hg.2 b]
    congr 2
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hinc a b]

end Helpers

/-! ### Explicit Forward Construction: `upperDiagonalCNMToTableau` -/

/-- Compressed cell set in `ℕ × ℕ` obtained from a CNM `M` of size `m + 1` by retaining entries
strictly above the anti-diagonal in internal-occupied rows and columns. -/
def CNM.tableauCells {m : ℕ} (M : CNM (m + 1)) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin M.internalRows.card × Fin M.internalCols.card)).filter
    fun p ↦ (M.internalRowEmb p.1).val + (M.internalColEmb p.2).val < m).image
    fun p ↦ (p.1.val, p.2.val)

/-- Compressed point set in `ℕ × ℕ` obtained from the internal vertices of a CNM `M` of size
`m + 1` via `M.internalRowEmb` and `M.internalColEmb`. -/
def CNM.tableauPoints {m : ℕ} (M : CNM (m + 1)) : Finset (ℕ × ℕ) :=
  ((Finset.univ : Finset (Fin M.internalRows.card × Fin M.internalCols.card)).filter
    fun p ↦ (M.internalRowEmb p.1, M.internalColEmb p.2) ∈ M.internals).image
    fun p ↦ (p.1.val, p.2.val)

theorem CNM.mem_tableauCells_iff {m : ℕ} (M : CNM (m + 1)) (q : ℕ × ℕ) :
    q ∈ M.tableauCells ↔ ∃ (a : Fin M.internalRows.card) (b : Fin M.internalCols.card),
      a.val = q.1 ∧ b.val = q.2 ∧ (M.internalRowEmb a).val + (M.internalColEmb b).val < m := by
  rcases q with ⟨q1, q2⟩
  simp only [CNM.tableauCells, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨a, b, hlt, h1, h2⟩ ↦ ⟨a, b, h1, h2, hlt⟩,
    fun ⟨a, b, h1, h2, hlt⟩ ↦ ⟨a, b, hlt, h1, h2⟩⟩

theorem CNM.mem_tableauPoints_iff {m : ℕ} (M : CNM (m + 1)) (q : ℕ × ℕ) :
    q ∈ M.tableauPoints ↔ ∃ (a : Fin M.internalRows.card) (b : Fin M.internalCols.card),
      a.val = q.1 ∧ b.val = q.2 ∧ (M.internalRowEmb a, M.internalColEmb b) ∈ M.internals := by
  rcases q with ⟨q1, q2⟩
  simp only [CNM.tableauPoints, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨a, b, hint, h1, h2⟩ ↦ ⟨a, b, h1, h2, hint⟩,
    fun ⟨a, b, h1, h2, hint⟩ ↦ ⟨a, b, hint, h1, h2⟩⟩

/-- Forward bijection map constructing a tree-like tableau of size `m` from an upper-diagonal
complete non-ambiguous matrix `M` of size `m + 1` (`0 < m`), by deleting the anti-diagonal leaves
and compressing empty rows and columns via `M.internalRowEmb` and `M.internalColEmb`. -/
def upperDiagonalCNMToTableau {m : ℕ} (hm : 0 < m) (M : CNM (m + 1))
    (hUD : M.IsUpperDiagonal) : TreeLikeTableau m where
  shape :=
    { cells := M.tableauCells
      isLowerSet := fun q q' hle hq ↦ by
        rcases (M.mem_tableauCells_iff q).mp hq with ⟨a, b, ha, hb, hlt⟩
        rcases Prod.mk_le_mk.mp hle with ⟨hle1, hle2⟩
        let a' : Fin M.internalRows.card := ⟨q'.1, lt_of_le_of_lt (ha ▸ hle1) a.isLt⟩
        let b' : Fin M.internalCols.card := ⟨q'.2, lt_of_le_of_lt (hb ▸ hle2) b.isLt⟩
        have hra : (M.internalRowEmb a').val ≤ (M.internalRowEmb a).val :=
          M.internalRowEmb.monotone (Fin.le_iff_val_le_val.mpr (ha ▸ hle1))
        have hcb : (M.internalColEmb b').val ≤ (M.internalColEmb b).val :=
          M.internalColEmb.monotone (Fin.le_iff_val_le_val.mpr (hb ▸ hle2))
        exact (M.mem_tableauCells_iff q').mpr ⟨a', b', rfl, rfl, by omega⟩ }
  points := M.tableauPoints
  points_subset q hq := by
    rcases (M.mem_tableauPoints_iff q).mp hq with ⟨a, b, ha, hb, hint⟩
    have hlt : (M.internalRowEmb a).val + (M.internalColEmb b).val + 1 < m + 1 :=
      (M.isInternal_iff_lt_of_isUpperDiagonal hUD _
        (M.internals_subset_vertices hint)).mp hint
    exact (M.mem_tableauCells_iff q).mpr ⟨a, b, ha, hb, by omega⟩
  card_points := by
    have hinj : Function.Injective
        (fun p : Fin M.internalRows.card × Fin M.internalCols.card ↦ (p.1.val, p.2.val)) :=
      fun _ _ h ↦ Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
    rw [CNM.tableauPoints, Finset.card_image_of_injective _ hinj]
    have hbij : ((Finset.univ : Finset (Fin M.internalRows.card × Fin M.internalCols.card)).filter
          fun p ↦ (M.internalRowEmb p.1, M.internalColEmb p.2) ∈ M.internals).card =
          M.internals.card := by
      refine Finset.card_bij (fun p _ ↦ (M.internalRowEmb p.1, M.internalColEmb p.2))
        (fun _ hp ↦ (Finset.mem_filter.mp hp).2)
        (fun _ _ _ _ heq ↦ Prod.ext (M.internalRowEmb.injective (Prod.mk.inj heq).1)
          (M.internalColEmb.injective (Prod.mk.inj heq).2)) (fun q hq ↦ ?_)
      obtain ⟨a, ha⟩ := CNM.mem_internalRows_iff_exists_internalRowEmb.mp
        (CNM.mem_internalRows.mpr ⟨q.2, hq⟩)
      obtain ⟨b, hb⟩ := CNM.mem_internalCols_iff_exists_internalColEmb.mp
        (CNM.mem_internalCols.mpr ⟨q.1, hq⟩)
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [ha, hb]⟩, Prod.ext ha hb⟩
    rw [hbij, M.card_internals]
    omega
  root_mem := by
    refine (M.mem_tableauPoints_iff (0, 0)).mpr
      ⟨⟨0, internalRows_pos hm hUD⟩, ⟨0, internalCols_pos hm hUD⟩, rfl, rfl, ?_⟩
    rw [internalRowEmb_zero hm hUD, internalColEmb_zero hm hUD]
    exact root_mem_internals_of_isUpperDiagonal hm hUD
  nonAmbiguous p hp hne := by
    rcases (M.mem_tableauPoints_iff p).mp hp with ⟨a, b, ha, hb, hint⟩
    have hpv := M.internals_subset_vertices hint
    have hne_root : (M.internalRowEmb a, M.internalColEmb b) ≠ (⟨0, M.pos⟩, ⟨0, M.pos⟩) :=
      fun heq ↦ by
        have ha' : a = ⟨0, internalRows_pos hm hUD⟩ := M.internalRowEmb.injective
          ((Fin.ext (congrArg Fin.val (Prod.mk.inj heq).1)).trans (internalRowEmb_zero hm hUD).symm)
        have hb' : b = ⟨0, internalCols_pos hm hUD⟩ := M.internalColEmb.injective
          ((Fin.ext (congrArg Fin.val (Prod.mk.inj heq).2)).trans (internalColEmb_zero hm hUD).symm)
        exact hne (Prod.ext (ha.symm.trans (congrArg Fin.val ha'))
          (hb.symm.trans (congrArg Fin.val hb')))
    have hL : (∃ u ∈ M.tableauPoints, u.1 = p.1 ∧ u.2 < p.2) ↔
        (∃ q ∈ M.vertices, q.1 = M.internalRowEmb a ∧ q.2 < M.internalColEmb b) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, hu1, hu2⟩
        rcases (M.mem_tableauPoints_iff u).mp hu with ⟨a', b', ha', hb', hint'⟩
        have ha_eq : a' = a := Fin.ext (ha'.trans (hu1.trans ha.symm))
        subst a'
        exact ⟨(M.internalRowEmb a, M.internalColEmb b'), M.internals_subset_vertices hint',
          rfl, M.internalColEmb.lt_iff_lt.mpr (Fin.lt_def.mpr (by omega))⟩
      · rintro ⟨⟨q1, q2⟩, hq, hq1, hq2⟩
        dsimp only at hq1 hq2
        subst q1
        have hq_int := (M.mem_internals_iff_exists_right hq).mpr
          ⟨(M.internalRowEmb a, M.internalColEmb b), hpv, rfl, hq2⟩
        obtain ⟨b', hb'⟩ := CNM.mem_internalCols_iff_exists_internalColEmb.mp
          (CNM.mem_internalCols.mpr ⟨M.internalRowEmb a, hq_int⟩)
        subst q2
        exact ⟨(a.val, b'.val), (M.mem_tableauPoints_iff _).mpr ⟨a, b', rfl, rfl, hq_int⟩,
          ha, by have := M.internalColEmb.lt_iff_lt.mp hq2; omega⟩
    have hU : (∃ u ∈ M.tableauPoints, u.2 = p.2 ∧ u.1 < p.1) ↔
        (∃ q ∈ M.vertices, q.2 = M.internalColEmb b ∧ q.1 < M.internalRowEmb a) := by
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu, hu2, hu1⟩
        rcases (M.mem_tableauPoints_iff u).mp hu with ⟨a', b', ha', hb', hint'⟩
        have hb_eq : b' = b := Fin.ext (hb'.trans (hu2.trans hb.symm))
        subst b'
        exact ⟨(M.internalRowEmb a', M.internalColEmb b), M.internals_subset_vertices hint',
          rfl, M.internalRowEmb.lt_iff_lt.mpr (Fin.lt_def.mpr (by omega))⟩
      · rintro ⟨⟨q1, q2⟩, hq, hq2, hq1⟩
        dsimp only at hq2 hq1
        subst q2
        have hq_int := (M.mem_internals_iff_exists_down hq).mpr
          ⟨(M.internalRowEmb a, M.internalColEmb b), hpv, rfl, hq1⟩
        obtain ⟨a', ha'⟩ := CNM.mem_internalRows_iff_exists_internalRowEmb.mp
          (CNM.mem_internalRows.mpr ⟨M.internalColEmb b, hq_int⟩)
        subst q1
        exact ⟨(a'.val, b.val), (M.mem_tableauPoints_iff _).mpr ⟨a', b, rfl, rfl, hq_int⟩,
          hb, by have := M.internalRowEmb.lt_iff_lt.mp hq1; omega⟩
    rcases M.nonAmbiguous (M.internalRowEmb a, M.internalColEmb b) hpv hne_root with
      ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨hL.mpr hx, fun h ↦ hy (hU.mp h)⟩
    · exact Or.inr ⟨hU.mpr hx, fun h ↦ hy (hL.mp h)⟩
  row_minimal d hd := by
    rcases (M.mem_tableauCells_iff d).mp hd with ⟨a, _, ha, _, _⟩
    obtain ⟨j, hj⟩ := CNM.mem_internalRows.mp (M.internalRowEmb_mem a)
    obtain ⟨b', hb'⟩ := CNM.mem_internalCols_iff_exists_internalColEmb.mp
      (CNM.mem_internalCols.mpr ⟨M.internalRowEmb a, hj⟩)
    exact ⟨(a.val, b'.val), (M.mem_tableauPoints_iff _).mpr ⟨a, b', rfl, rfl, hb'.symm ▸ hj⟩, ha⟩
  col_minimal d hd := by
    rcases (M.mem_tableauCells_iff d).mp hd with ⟨_, b, _, hb, _⟩
    obtain ⟨i, hi⟩ := CNM.mem_internalCols.mp (M.internalColEmb_mem b)
    obtain ⟨a', ha'⟩ := CNM.mem_internalRows_iff_exists_internalRowEmb.mp
      (CNM.mem_internalRows.mpr ⟨M.internalColEmb b, hi⟩)
    exact ⟨(a'.val, b.val), (M.mem_tableauPoints_iff _).mpr ⟨a', b, rfl, rfl, ha'.symm ▸ hi⟩, hb⟩

theorem mem_shape_upperDiagonalCNMToTableau_iff {m : ℕ} (hm : 0 < m) (M : CNM (m + 1))
    (hUD : M.IsUpperDiagonal) (q : ℕ × ℕ) :
    q ∈ (upperDiagonalCNMToTableau hm M hUD).shape ↔
      ∃ (a : Fin M.internalRows.card) (b : Fin M.internalCols.card),
        a.val = q.1 ∧ b.val = q.2 ∧ (M.internalRowEmb a).val + (M.internalColEmb b).val < m := by
  rw [upperDiagonalCNMToTableau]
  exact M.mem_tableauCells_iff q

theorem mem_points_upperDiagonalCNMToTableau_iff {m : ℕ} (hm : 0 < m) (M : CNM (m + 1))
    (hUD : M.IsUpperDiagonal) (q : ℕ × ℕ) :
    q ∈ (upperDiagonalCNMToTableau hm M hUD).points ↔
      ∃ (a : Fin M.internalRows.card) (b : Fin M.internalCols.card),
        a.val = q.1 ∧ b.val = q.2 ∧ (M.internalRowEmb a, M.internalColEmb b) ∈ M.internals := by
  rw [upperDiagonalCNMToTableau]
  exact M.mem_tableauPoints_iff q

/-! ### Explicit Inverse Construction: `tableauToUpperDiagonalCNM` -/

/-- The anti-diagonal leaf positions `{(s.rev, s)}` in `Fin (m + 1) × Fin (m + 1)`. -/
def antiDiagVertices (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1)) :=
  Finset.univ.image fun s : Fin (m + 1) ↦ (s.rev, s)

/-- The internal vertex positions in `Fin (m + 1) × Fin (m + 1)` obtained by embedding the pointed
cells of a tree-like tableau `T` via its boundary-path coordinates `(T.rowPos, T.colPos)`. -/
def tableauEmbeddedVertices {m : ℕ} (T : TreeLikeTableau m) :
    Finset (Fin (m + 1) × Fin (m + 1)) :=
  ((Finset.univ : Finset (Fin T.numRows × Fin T.numCols)).filter
    fun p ↦ (p.1.val, p.2.val) ∈ T.points).image fun p ↦ (T.rowPos p.1, T.colPos p.2)

theorem mem_antiDiagVertices_iff {m : ℕ} {q : Fin (m + 1) × Fin (m + 1)} :
    q ∈ antiDiagVertices m ↔ q.1.val + q.2.val = m := by
  rcases q with ⟨q1, q2⟩
  simp only [antiDiagVertices, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  refine ⟨?_, fun hsum ↦ ⟨q2, Fin.ext (by rw [Fin.val_rev]; omega), rfl⟩⟩
  rintro ⟨s, rfl, rfl⟩
  rw [Fin.val_rev]
  have := s.isLt
  omega

theorem mem_tableauEmbeddedVertices_iff {m : ℕ} (T : TreeLikeTableau m)
    {q : Fin (m + 1) × Fin (m + 1)} :
    q ∈ tableauEmbeddedVertices T ↔ ∃ (i : Fin T.numRows) (j : Fin T.numCols),
      (i.val, j.val) ∈ T.points ∧ T.rowPos i = q.1 ∧ T.colPos j = q.2 := by
  rcases q with ⟨q1, q2⟩
  simp only [tableauEmbeddedVertices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.mk.injEq, Prod.exists]

private theorem sum_lt_of_mem_tableauEmbeddedVertices {m : ℕ} {T : TreeLikeTableau m}
    {q : Fin (m + 1) × Fin (m + 1)} (hq : q ∈ tableauEmbeddedVertices T) :
    q.1.val + q.2.val < m := by
  rcases (mem_tableauEmbeddedVertices_iff T).mp hq with ⟨i, j, hp, h1, h2⟩
  rw [← h1, ← h2, ← T.mem_shape_iff_rowPos_add_colPos_lt i j]
  exact T.points_subset _ hp

private theorem sum_le_of_mem_tableauVerts {m : ℕ} {T : TreeLikeTableau m}
    {q : Fin (m + 1) × Fin (m + 1)}
    (hq : q ∈ antiDiagVertices m ∪ tableauEmbeddedVertices T) : q.1.val + q.2.val ≤ m :=
  (Finset.mem_union.mp hq).elim (fun hA ↦ le_of_eq (mem_antiDiagVertices_iff.mp hA))
    (fun hE ↦ le_of_lt (sum_lt_of_mem_tableauEmbeddedVertices hE))

private theorem not_mem_antiDiag_of_lt_sum {m : ℕ} {T : TreeLikeTableau m}
    {r p : Fin (m + 1) × Fin (m + 1)} (hr : r ∈ antiDiagVertices m)
    (hp : p ∈ antiDiagVertices m ∪ tableauEmbeddedVertices T)
    (hlt : r.1.val + r.2.val < p.1.val + p.2.val) : False := by
  have := mem_antiDiagVertices_iff.mp hr
  have := sum_le_of_mem_tableauVerts hp
  omega

/-- Inverse bijection map constructing an upper-diagonal complete non-ambiguous matrix of size
`m + 1` from a tree-like tableau `T` of size `m`, placing leaves along `antiDiagVertices m` and
internal vertices at `tableauEmbeddedVertices T`. -/
def tableauToUpperDiagonalCNM {m : ℕ} (T : TreeLikeTableau m) : CNM (m + 1) :=
  let verts := antiDiagVertices m ∪ tableauEmbeddedVertices T
  have hpreL : ∀ p ∈ verts, (∃ r ∈ verts, r.1 = p.1 ∧ r.2 < p.2) ↔
      (∃ r ∈ tableauEmbeddedVertices T, r.1 = p.1 ∧ r.2 < p.2) := by
    intro p hp
    refine ⟨?_, fun ⟨r, hrE, hr1, hr2⟩ ↦ ⟨r, Finset.mem_union_right _ hrE, hr1, hr2⟩⟩
    rintro ⟨r, hr, hr1, hr2⟩
    refine (Finset.mem_union.mp hr).elim (fun hrA ↦ False.elim (not_mem_antiDiag_of_lt_sum hrA hp
      (by have : r.1.val = p.1.val := congrArg Fin.val hr1
          have : r.2.val < p.2.val := hr2
          omega)))
      (fun hrE ↦ ⟨r, hrE, hr1, hr2⟩)
  have hpreU : ∀ p ∈ verts, (∃ r ∈ verts, r.2 = p.2 ∧ r.1 < p.1) ↔
      (∃ r ∈ tableauEmbeddedVertices T, r.2 = p.2 ∧ r.1 < p.1) := by
    intro p hp
    refine ⟨?_, fun ⟨r, hrE, hr2, hr1⟩ ↦ ⟨r, Finset.mem_union_right _ hrE, hr2, hr1⟩⟩
    rintro ⟨r, hr, hr2, hr1⟩
    refine (Finset.mem_union.mp hr).elim (fun hrA ↦ False.elim (not_mem_antiDiag_of_lt_sum hrA hp
      (by have : r.2.val = p.2.val := congrArg Fin.val hr2
          have : r.1.val < p.1.val := hr1
          omega)))
      (fun hrE ↦ ⟨r, hrE, hr2, hr1⟩)
  { pos := Nat.succ_pos m
    vertices := verts
    root_mem := Finset.mem_union_right _ ((mem_tableauEmbeddedVertices_iff T).mpr
      ⟨⟨0, T.numRows_pos⟩, ⟨0, T.numCols_pos⟩, T.root_mem,
        Fin.ext T.rowPos_zero, Fin.ext T.colPos_zero⟩)
    nonAmbiguous := fun p hp hne ↦ by
      have hL := hpreL p hp
      have hU := hpreU p hp
      rcases Finset.mem_union.mp hp with hpA | hpE
      · have hsum : p.1.val + p.2.val = m := mem_antiDiagVertices_iff.mp hpA
        have hp1_eq : p.1 = p.2.rev := Fin.ext (by rw [Fin.val_rev]; omega)
        rcases T.exists_rowPos_rev_or_colPos p.2 with ⟨i, hi⟩ | ⟨j, hj⟩
        · have hp1_row : p.1 = T.rowPos i := by rw [hp1_eq, ← hi, Fin.rev_rev]
          refine Or.inl ⟨hL.mpr ?_, fun hu ↦ ?_⟩
          · obtain ⟨⟨u1, u2⟩, hu, hu1⟩ := T.exists_point_in_row i.isLt
            dsimp only at hu1
            subst u1
            let j : Fin T.numCols := ⟨u2, T.mem_shape_snd_lt (T.points_subset _ hu)⟩
            have hlt_sum := (T.mem_shape_iff_rowPos_add_colPos_lt i j).mp (T.points_subset _ hu)
            have hj_lt : T.colPos j < p.2 := by rw [← hi, Fin.lt_def, Fin.val_rev]; omega
            exact ⟨(T.rowPos i, T.colPos j),
              (mem_tableauEmbeddedVertices_iff T).mpr ⟨i, j, hu, rfl, rfl⟩, hp1_row.symm, hj_lt⟩
          · rcases hU.mp hu with ⟨r, hrE, hr2, _⟩
            rcases (mem_tableauEmbeddedVertices_iff T).mp hrE with ⟨_, j', _, _, hc⟩
            exact T.rowPos_rev_disjoint_colPos i j' (hi.trans (hr2.symm.trans hc.symm))
        · refine Or.inr ⟨hU.mpr ?_, fun hl ↦ ?_⟩
          · obtain ⟨⟨u1, u2⟩, hu, hu2⟩ := T.exists_point_in_col j.isLt
            dsimp only at hu2
            subst u2
            let i : Fin T.numRows := ⟨u1, T.mem_shape_fst_lt (T.points_subset _ hu)⟩
            have hlt_sum := (T.mem_shape_iff_rowPos_add_colPos_lt i j).mp (T.points_subset _ hu)
            have hi_lt : T.rowPos i < p.1 := by rw [hp1_eq, ← hj, Fin.lt_def, Fin.val_rev]; omega
            exact ⟨(T.rowPos i, T.colPos j),
              (mem_tableauEmbeddedVertices_iff T).mpr ⟨i, j, hu, rfl, rfl⟩, hj, hi_lt⟩
          · rcases hL.mp hl with ⟨r, hrE, hr1, _⟩
            rcases (mem_tableauEmbeddedVertices_iff T).mp hrE with ⟨i', _, _, hr, _⟩
            exact T.rowPos_rev_disjoint_colPos i' j (by rw [hr, hr1, hp1_eq, ← hj, Fin.rev_rev])
      · rcases (mem_tableauEmbeddedVertices_iff T).mp hpE with ⟨i, j, hij, hi, hj⟩
        have hne_ij : (i.val, j.val) ≠ (0, 0) := fun h0 ↦ hne (Prod.ext
          (Fin.ext (hi.symm ▸ (Fin.ext (Prod.mk.inj h0).1 : i = ⟨0, T.numRows_pos⟩) ▸
            T.rowPos_zero))
          (Fin.ext (hj.symm ▸ (Fin.ext (Prod.mk.inj h0).2 : j = ⟨0, T.numCols_pos⟩) ▸
            T.colPos_zero)))
        have hL' : (∃ r ∈ tableauEmbeddedVertices T, r.1 = p.1 ∧ r.2 < p.2) ↔
            (∃ u ∈ T.points, u.1 = i.val ∧ u.2 < j.val) := by
          refine ⟨?_, ?_⟩
          · rintro ⟨r, hrE, hr1, hr2⟩
            rcases (mem_tableauEmbeddedVertices_iff T).mp hrE with ⟨i', j', hij', hi', hj'⟩
            have hi_eq : i' = i := T.rowPos_strictMono.injective (hi'.trans (hr1.trans hi.symm))
            subst i'
            exact ⟨(i.val, j'.val), hij', rfl, T.colPos_strictMono.lt_iff_lt.mp (by rwa [hj', hj])⟩
          · rintro ⟨⟨u1, u2⟩, hu, hu1, hu2⟩
            dsimp only at hu1 hu2
            subst u1
            let j' : Fin T.numCols := ⟨u2, lt_trans hu2 j.isLt⟩
            exact ⟨(T.rowPos i, T.colPos j'),
              (mem_tableauEmbeddedVertices_iff T).mpr ⟨i, j', hu, rfl, rfl⟩, hi,
              hj ▸ T.colPos_strictMono (Fin.lt_def.mpr hu2)⟩
        have hU' : (∃ r ∈ tableauEmbeddedVertices T, r.2 = p.2 ∧ r.1 < p.1) ↔
            (∃ u ∈ T.points, u.2 = j.val ∧ u.1 < i.val) := by
          refine ⟨?_, ?_⟩
          · rintro ⟨r, hrE, hr2, hr1⟩
            rcases (mem_tableauEmbeddedVertices_iff T).mp hrE with ⟨i', j', hij', hi', hj'⟩
            have hj_eq : j' = j := T.colPos_strictMono.injective (hj'.trans (hr2.trans hj.symm))
            subst j'
            exact ⟨(i'.val, j.val), hij', rfl, T.rowPos_strictMono.lt_iff_lt.mp (by rwa [hi', hi])⟩
          · rintro ⟨⟨u1, u2⟩, hu, hu2, hu1⟩
            dsimp only at hu2 hu1
            subst u2
            let i' : Fin T.numRows := ⟨u1, lt_trans hu1 i.isLt⟩
            exact ⟨(T.rowPos i', T.colPos j),
              (mem_tableauEmbeddedVertices_iff T).mpr ⟨i', j, hu, rfl, rfl⟩, hj,
              hi ▸ T.rowPos_strictMono (Fin.lt_def.mpr hu1)⟩
        rcases T.nonAmbiguous (i.val, j.val) hij hne_ij with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact Or.inl ⟨hL.mpr (hL'.mpr hx), fun h ↦ hy (hU'.mp (hU.mp h))⟩
        · exact Or.inr ⟨hU.mpr (hU'.mpr hx), fun h ↦ hy (hL'.mp (hL.mp h))⟩
    complete := fun p hp ↦ by
      rcases Finset.mem_union.mp hp with hpA | hpE
      · refine ⟨fun ⟨q, hq, hq1, hq2⟩ ↦ False.elim (not_mem_antiDiag_of_lt_sum hpA hq (by
            have : q.1.val = p.1.val := congrArg Fin.val hq1
            have : p.2.val < q.2.val := hq2
            omega)),
          fun ⟨q, hq, hq2, hq1⟩ ↦ False.elim (not_mem_antiDiag_of_lt_sum hpA hq (by
            have : q.2.val = p.2.val := congrArg Fin.val hq2
            have : p.1.val < q.1.val := hq1
            omega))⟩
      · have hlt := sum_lt_of_mem_tableauEmbeddedVertices hpE
        exact ⟨fun _ ↦ ⟨(p.2.rev, p.2), Finset.mem_union_left _ (mem_antiDiagVertices_iff.mpr
          (by dsimp only; rw [Fin.val_rev]; have := p.2.isLt; omega)), rfl,
          by dsimp only; rw [Fin.lt_def, Fin.val_rev]; omega⟩,
          fun _ ↦ ⟨(p.1, p.1.rev), Finset.mem_union_left _ (mem_antiDiagVertices_iff.mpr
          (by dsimp only; rw [Fin.val_rev]; have := p.1.isLt; omega)), rfl,
          by dsimp only; rw [Fin.lt_def, Fin.val_rev]; omega⟩⟩
    row_nonempty := fun i ↦ ⟨i.rev, Finset.mem_union_left _ (mem_antiDiagVertices_iff.mpr
      (by dsimp only; rw [Fin.val_rev]; have := i.isLt; omega))⟩
    col_nonempty := fun j ↦ ⟨j.rev, Finset.mem_union_left _ (mem_antiDiagVertices_iff.mpr
      (by dsimp only; rw [Fin.val_rev]; have := j.isLt; omega))⟩ }

@[simp]
theorem vertices_tableauToUpperDiagonalCNM {m : ℕ} (T : TreeLikeTableau m) :
    (tableauToUpperDiagonalCNM T).vertices =
      antiDiagVertices m ∪ tableauEmbeddedVertices T := by
  let _ := T.shape
  rw [tableauToUpperDiagonalCNM]

/-- The complete non-ambiguous matrix `tableauToUpperDiagonalCNM T` constructed from any
tree-like tableau `T` is upper-diagonal. -/
theorem tableauToUpperDiagonalCNM_isUpperDiagonal {m : ℕ} (T : TreeLikeTableau m) :
    (tableauToUpperDiagonalCNM T).IsUpperDiagonal := by
  let M := tableauToUpperDiagonalCNM T
  rw [M.isUpperDiagonal_iff_leaves]
  intro i j
  refine ⟨fun hleaf ↦ ?_, fun hsum ↦ ?_⟩
  · rcases Finset.mem_union.mp hleaf.1 with hpA | hpE
    · have : i.val + j.val = m := mem_antiDiagVertices_iff.mp hpA
      omega
    · exfalso
      have hlt : i.val + j.val < m := sum_lt_of_mem_tableauEmbeddedVertices hpE
      have hA : (i, i.rev) ∈ M.vertices := Finset.mem_union_left _
        (mem_antiDiagVertices_iff.mpr (by dsimp only; rw [Fin.val_rev]; have := i.isLt; omega))
      have hle : i.rev ≤ j := hleaf.2.1 (i, i.rev) hA rfl
      rw [Fin.le_iff_val_le_val, Fin.val_rev] at hle
      omega
  · have hmem : (i, j) ∈ M.vertices := Finset.mem_union_left _
      (mem_antiDiagVertices_iff.mpr (by dsimp only; omega))
    rw [M.isLeaf_iff_rightmost hmem]
    intro q hq hq1
    have := sum_le_of_mem_tableauVerts hq
    have : q.1.val = i.val := congrArg Fin.val hq1
    dsimp only
    rw [Fin.le_iff_val_le_val]
    omega

private theorem internals_tableauToUpperDiagonalCNM {m : ℕ} (T : TreeLikeTableau m) :
    (tableauToUpperDiagonalCNM T).internals = tableauEmbeddedVertices T := by
  let M := tableauToUpperDiagonalCNM T
  have hUD := tableauToUpperDiagonalCNM_isUpperDiagonal T
  ext p
  refine ⟨fun hp ↦ ?_, fun hpE ↦ ?_⟩
  · have hpv : p ∈ M.vertices := M.internals_subset_vertices hp
    have := (M.isInternal_iff_lt_of_isUpperDiagonal hUD p hpv).mp hp
    rcases Finset.mem_union.mp hpv with hpA | hpE
    · have := mem_antiDiagVertices_iff.mp hpA
      omega
    · exact hpE
  · have hpv : p ∈ M.vertices := Finset.mem_union_right _ hpE
    rw [M.isInternal_iff_lt_of_isUpperDiagonal hUD p hpv]
    have := sum_lt_of_mem_tableauEmbeddedVertices hpE
    omega

/-! ### Mutual-Inverse Theorems and Boundary-Coordinate Agreement -/

/-- Applying `upperDiagonalCNMToTableau` to `tableauToUpperDiagonalCNM T` recovers `T`. -/
theorem upperDiagonalCNMToTableau_tableauToUpperDiagonalCNM {m : ℕ} (T : TreeLikeTableau m) :
    upperDiagonalCNMToTableau T.size_pos (tableauToUpperDiagonalCNM T)
      (tableauToUpperDiagonalCNM_isUpperDiagonal T) = T := by
  let M := tableauToUpperDiagonalCNM T
  have hUD := tableauToUpperDiagonalCNM_isUpperDiagonal T
  have hint : M.internals = tableauEmbeddedVertices T := internals_tableauToUpperDiagonalCNM T
  have hR_eq : M.internalRows = Finset.univ.image T.rowPos := by
    ext x
    simp only [CNM.mem_internalRows, hint, mem_tableauEmbeddedVertices_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, i, _, _, hi, _⟩ ↦ ⟨i, hi⟩, fun ⟨i, hx⟩ ↦ ?_⟩
    obtain ⟨⟨u1, u2⟩, hu, hu1⟩ := T.exists_point_in_row i.isLt
    dsimp only at hu1
    subst u1 hx
    exact ⟨T.colPos ⟨u2, T.mem_shape_snd_lt (T.points_subset _ hu)⟩, i, _, hu, rfl, rfl⟩
  have hC_eq : M.internalCols = Finset.univ.image T.colPos := by
    ext y
    simp only [CNM.mem_internalCols, hint, mem_tableauEmbeddedVertices_iff, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, _, j, _, _, hj⟩ ↦ ⟨j, hj⟩, fun ⟨j, hy⟩ ↦ ?_⟩
    obtain ⟨⟨u1, u2⟩, hu, hu2⟩ := T.exists_point_in_col j.isLt
    dsimp only at hu2
    subst u2 hy
    exact ⟨T.rowPos ⟨u1, T.mem_shape_fst_lt (T.points_subset _ hu)⟩, _, j, hu, rfl, rfl⟩
  have hR_card : M.internalRows.card = T.numRows := by
    rw [hR_eq, Finset.card_image_of_injective _ T.rowPos_strictMono.injective,
      Finset.card_univ, Fintype.card_fin]
  have hC_card : M.internalCols.card = T.numCols := by
    rw [hC_eq, Finset.card_image_of_injective _ T.colPos_strictMono.injective,
      Finset.card_univ, Fintype.card_fin]
  have hr_eq : ∀ a : Fin M.internalRows.card,
      M.internalRowEmb a = T.rowPos (Fin.cast hR_card a) := fun a ↦
    (congrFun (Finset.orderEmbOfFin_unique rfl
      (fun a' ↦ by
        have hm := Finset.mem_image_of_mem T.rowPos (Finset.mem_univ (Fin.cast hR_card a'))
        rwa [← hR_eq] at hm)
      (T.rowPos_strictMono.comp (Fin.cast_strictMono hR_card))) a).symm
  have hc_eq : ∀ b : Fin M.internalCols.card,
      M.internalColEmb b = T.colPos (Fin.cast hC_card b) := fun b ↦
    (congrFun (Finset.orderEmbOfFin_unique rfl
      (fun b' ↦ by
        have hm := Finset.mem_image_of_mem T.colPos (Finset.mem_univ (Fin.cast hC_card b'))
        rwa [← hC_eq] at hm)
      (T.colPos_strictMono.comp (Fin.cast_strictMono hC_card))) b).symm
  refine TreeLikeTableau.ext (YoungDiagram.ext ?_) ?_
  · ext q
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      mem_shape_upperDiagonalCNMToTableau_iff T.size_pos M hUD q]
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨a, b, ha, hb, hlt⟩
      rw [hr_eq a, hc_eq b,
        ← T.mem_shape_iff_rowPos_add_colPos_lt (Fin.cast hR_card a) (Fin.cast hC_card b)] at hlt
      simpa [ha, hb] using hlt
    · let a : Fin M.internalRows.card := ⟨q.1, hR_card.symm ▸ T.mem_shape_fst_lt hq⟩
      let b : Fin M.internalCols.card := ⟨q.2, hC_card.symm ▸ T.mem_shape_snd_lt hq⟩
      refine ⟨a, b, rfl, rfl, ?_⟩
      rw [hr_eq a, hc_eq b]
      exact (T.mem_shape_iff_rowPos_add_colPos_lt (Fin.cast hR_card a) (Fin.cast hC_card b)).mp hq
  · ext q
    rw [mem_points_upperDiagonalCNMToTableau_iff T.size_pos M hUD q]
    refine ⟨?_, fun hq ↦ ?_⟩
    · rintro ⟨a, b, ha, hb, hmem⟩
      rw [hint, mem_tableauEmbeddedVertices_iff] at hmem
      rcases hmem with ⟨i, j, hij, hi, hj⟩
      have hi_eq : i = Fin.cast hR_card a := T.rowPos_strictMono.injective (hi.trans (hr_eq a))
      have hj_eq : j = Fin.cast hC_card b := T.colPos_strictMono.injective (hj.trans (hc_eq b))
      have hq_eq : (i.val, j.val) = q :=
        Prod.ext ((congrArg Fin.val hi_eq).trans ha) ((congrArg Fin.val hj_eq).trans hb)
      rwa [← hq_eq]
    · have hq_sh := T.points_subset q hq
      let a : Fin M.internalRows.card := ⟨q.1, hR_card.symm ▸ T.mem_shape_fst_lt hq_sh⟩
      let b : Fin M.internalCols.card := ⟨q.2, hC_card.symm ▸ T.mem_shape_snd_lt hq_sh⟩
      refine ⟨a, b, rfl, rfl, ?_⟩
      rw [hint, mem_tableauEmbeddedVertices_iff]
      exact ⟨Fin.cast hR_card a, Fin.cast hC_card b, hq, (hr_eq a).symm, (hc_eq b).symm⟩

/-- The boundary-path coordinates `rowPos` and `colPos` of `upperDiagonalCNMToTableau hm M hUD`
agree with `M.internalRowEmb` and `M.internalColEmb`. -/
theorem numRows_colPos_upperDiagonalCNMToTableau {m : ℕ} (hm : 0 < m) (M : CNM (m + 1))
    (hUD : M.IsUpperDiagonal) :
    ∃ (hR : (upperDiagonalCNMToTableau hm M hUD).numRows = M.internalRows.card)
      (hC : (upperDiagonalCNMToTableau hm M hUD).numCols = M.internalCols.card),
      (∀ a : Fin M.internalRows.card,
        (upperDiagonalCNMToTableau hm M hUD).rowPos (Fin.cast hR.symm a) = M.internalRowEmb a) ∧
      (∀ b : Fin M.internalCols.card,
        (upperDiagonalCNMToTableau hm M hUD).colPos (Fin.cast hC.symm b) = M.internalColEmb b) := by
  let T := upperDiagonalCNMToTableau hm M hUD
  have hR : T.numRows = M.internalRows.card := by
    apply le_antisymm
    · by_contra hgt
      obtain ⟨p, hp, hp1⟩ := T.exists_point_in_row (Nat.lt_of_not_ge hgt)
      rcases (mem_points_upperDiagonalCNMToTableau_iff hm M hUD p).mp hp with ⟨a, _, ha, _, _⟩
      have := a.isLt
      omega
    · by_contra hgt
      let a : Fin M.internalRows.card := ⟨T.numRows, Nat.lt_of_not_ge hgt⟩
      obtain ⟨j, hj⟩ := CNM.mem_internalRows.mp (M.internalRowEmb_mem a)
      obtain ⟨b, hb⟩ := CNM.mem_internalCols_iff_exists_internalColEmb.mp
        (CNM.mem_internalCols.mpr ⟨M.internalRowEmb a, hj⟩)
      exact lt_irrefl T.numRows (T.mem_shape_fst_lt (T.points_subset (T.numRows, b.val)
        ((mem_points_upperDiagonalCNMToTableau_iff hm M hUD (T.numRows, b.val)).mpr
          ⟨a, b, rfl, rfl, hb.symm ▸ hj⟩)))
  have hC : T.numCols = M.internalCols.card := by
    apply le_antisymm
    · by_contra hgt
      obtain ⟨p, hp, hp2⟩ := T.exists_point_in_col (Nat.lt_of_not_ge hgt)
      rcases (mem_points_upperDiagonalCNMToTableau_iff hm M hUD p).mp hp with ⟨_, b, _, hb, _⟩
      have := b.isLt
      omega
    · by_contra hgt
      let b : Fin M.internalCols.card := ⟨T.numCols, Nat.lt_of_not_ge hgt⟩
      obtain ⟨i, hi⟩ := CNM.mem_internalCols.mp (M.internalColEmb_mem b)
      obtain ⟨a, ha⟩ := CNM.mem_internalRows_iff_exists_internalRowEmb.mp
        (CNM.mem_internalRows.mpr ⟨M.internalColEmb b, hi⟩)
      exact lt_irrefl T.numCols (T.mem_shape_snd_lt (T.points_subset (a.val, T.numCols)
        ((mem_points_upperDiagonalCNMToTableau_iff hm M hUD (a.val, T.numCols)).mpr
          ⟨a, b, rfl, rfl, ha.symm ▸ hi⟩)))
  refine ⟨hR, hC, boundary_coords_unique
    (T.rowPos_strictMono.comp (Fin.cast_strictMono hR.symm))
    (T.colPos_strictMono.comp (Fin.cast_strictMono hC.symm))
    (fun a b ↦ T.rowPos_rev_disjoint_colPos (Fin.cast hR.symm a) (Fin.cast hC.symm b))
    (fun s ↦ ?_) M.internalRowEmb.strictMono M.internalColEmb.strictMono
    (internalRowEmb_rev_disjoint_internalColEmb hm hUD)
    (exists_internalRowEmb_rev_or_internalColEmb hm hUD) (fun a b ↦ ?_)⟩
  · rcases T.exists_rowPos_rev_or_colPos s with ⟨i, hi⟩ | ⟨j, hj⟩
    · have hid : Fin.cast hR.symm (Fin.cast hR i) = i := Fin.ext rfl
      exact Or.inl ⟨Fin.cast hR i, by rw [hid, hi]⟩
    · have hid : Fin.cast hC.symm (Fin.cast hC j) = j := Fin.ext rfl
      exact Or.inr ⟨Fin.cast hC j, by rw [hid, hj]⟩
  · rw [← T.mem_shape_iff_rowPos_add_colPos_lt (Fin.cast hR.symm a) (Fin.cast hC.symm b)]
    simp only [Fin.val_cast, T, mem_shape_upperDiagonalCNMToTableau_iff hm M hUD]
    exact ⟨fun ⟨a', b', ha', hb', hlt⟩ ↦ Fin.ext ha' ▸ Fin.ext hb' ▸ hlt,
      fun hlt ↦ ⟨a, b, rfl, rfl, hlt⟩⟩

/-- Applying `tableauToUpperDiagonalCNM` to `upperDiagonalCNMToTableau hm M hUD` recovers `M`. -/
theorem tableauToUpperDiagonalCNM_upperDiagonalCNMToTableau {m : ℕ} (hm : 0 < m)
    (M : CNM (m + 1)) (hUD : M.IsUpperDiagonal) :
    tableauToUpperDiagonalCNM (upperDiagonalCNMToTableau hm M hUD) = M := by
  let T := upperDiagonalCNMToTableau hm M hUD
  obtain ⟨hR, hC, hr_eq, hc_eq⟩ := numRows_colPos_upperDiagonalCNMToTableau hm M hUD
  ext p
  rw [vertices_tableauToUpperDiagonalCNM, ← M.leaves_union_internals,
    Finset.mem_union, Finset.mem_union]
  have hleaves : p ∈ antiDiagVertices m ↔ p ∈ M.leaves := by
    rw [mem_antiDiagVertices_iff, M.mem_leaves, (M.isUpperDiagonal_iff_leaves.mp hUD) p.1 p.2]
    omega
  have hinternals : p ∈ tableauEmbeddedVertices T ↔ p ∈ M.internals := by
    rw [mem_tableauEmbeddedVertices_iff]
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      have hi_cast : i = Fin.cast hR.symm (Fin.cast hR i) := Fin.ext rfl
      have hj_cast : j = Fin.cast hC.symm (Fin.cast hC j) := Fin.ext rfl
      rw [hi_cast, hr_eq] at hi
      rw [hj_cast, hc_eq] at hj
      rcases (mem_points_upperDiagonalCNMToTableau_iff hm M hUD (i.val, j.val)).mp hij with
        ⟨a, b, ha, hb, hint⟩
      have hp_eq : (M.internalRowEmb a, M.internalColEmb b) = p :=
        Prod.ext ((congrArg M.internalRowEmb (Fin.ext ha)).trans hi)
          ((congrArg M.internalColEmb (Fin.ext hb)).trans hj)
      rwa [← hp_eq]
    · obtain ⟨a, ha⟩ := CNM.mem_internalRows_iff_exists_internalRowEmb.mp
        (CNM.mem_internalRows.mpr ⟨p.2, hp⟩)
      obtain ⟨b, hb⟩ := CNM.mem_internalCols_iff_exists_internalColEmb.mp
        (CNM.mem_internalCols.mpr ⟨p.1, hp⟩)
      exact ⟨Fin.cast hR.symm a, Fin.cast hC.symm b,
        (mem_points_upperDiagonalCNMToTableau_iff hm M hUD _).mpr
          ⟨a, b, rfl, rfl, by rwa [ha, hb]⟩, (hr_eq a).trans ha, (hc_eq b).trans hb⟩
  rw [hleaves, hinternals]

/-! ### Main Equivalence (`upperDiagonalCNMEquivTreeLikeTableau`) and Boundary Witnesses -/

/-- Canonical equivalence between upper-diagonal complete non-ambiguous matrices of size `m + 1`
(`0 < m`) and tree-like tableaux of size `m`. -/
def upperDiagonalCNMSuccEquivTreeLikeTableau {m : ℕ} (hm : 0 < m) :
    {M : CNM (m + 1) // M.IsUpperDiagonal} ≃ TreeLikeTableau m where
  toFun M := upperDiagonalCNMToTableau hm M.1 M.2
  invFun T := ⟨tableauToUpperDiagonalCNM T, tableauToUpperDiagonalCNM_isUpperDiagonal T⟩
  left_inv M := Subtype.ext (tableauToUpperDiagonalCNM_upperDiagonalCNMToTableau hm M.1 M.2)
  right_inv T := upperDiagonalCNMToTableau_tableauToUpperDiagonalCNM T

/-- Canonical bijection between upper-diagonal complete non-ambiguous matrices of size `n`
(`2 ≤ n`) and tree-like tableaux of size `n - 1`. -/
def upperDiagonalCNMEquivTreeLikeTableau :
    ∀ {n : ℕ}, 2 ≤ n → {M : CNM n // M.IsUpperDiagonal} ≃ TreeLikeTableau (n - 1)
  | m + 1, hm => upperDiagonalCNMSuccEquivTreeLikeTableau (m := m) (Nat.succ_le_succ_iff.mp hm)

theorem upperDiagonalCNMEquivTreeLikeTableau_succ {m : ℕ} (hm : 2 ≤ m + 1)
    (M : {M : CNM (m + 1) // M.IsUpperDiagonal}) :
    upperDiagonalCNMEquivTreeLikeTableau hm M =
      upperDiagonalCNMToTableau (Nat.succ_le_succ_iff.mp hm) M.1 M.2 := by
  rw [upperDiagonalCNMEquivTreeLikeTableau, upperDiagonalCNMSuccEquivTreeLikeTableau]
  rfl

theorem upperDiagonalCNMEquivTreeLikeTableau_symm_succ {m : ℕ} (hm : 2 ≤ m + 1)
    (T : TreeLikeTableau m) :
    ((upperDiagonalCNMEquivTreeLikeTableau hm).symm T).1 = tableauToUpperDiagonalCNM T := by
  let _ := T.shape
  rw [upperDiagonalCNMEquivTreeLikeTableau, upperDiagonalCNMSuccEquivTreeLikeTableau]
  rfl

/-- Sharpness of the hypothesis `2 ≤ n`: at `n = 1`, there exists an upper-diagonal `1 × 1`
complete non-ambiguous matrix (`CNM.one`), whereas `TreeLikeTableau 0` is empty. -/
theorem upperDiagonalCNM_one_nonempty_and_tlt_zero_empty :
    Nonempty {M : CNM 1 // M.IsUpperDiagonal} ∧ IsEmpty (TreeLikeTableau 0) :=
  ⟨⟨⟨CNM.one, CNM.one_isUpperDiagonal⟩⟩, inferInstance⟩

private theorem mem_vertices_of_isUpperDiagonal_two {M : CNM 2} (hUD : M.IsUpperDiagonal)
    (i j : Fin 2) : (i, j) ∈ M.vertices ↔ i.val + j.val ≤ 1 := by
  refine ⟨fun hmem ↦ ?_, fun hle ↦ ?_⟩
  · have hle := M.mem_of_isUpperDiagonal_lt hUD (i, j) hmem
    dsimp only at hle
    omega
  · rcases Nat.eq_or_lt_of_le hle with hsum | hlt
    · exact ((M.isUpperDiagonal_iff_leaves.mp hUD i j).mpr (by omega)).1
    · have hi0 : i = ⟨0, M.pos⟩ := Fin.ext (by dsimp only; omega)
      have hj0 : j = ⟨0, M.pos⟩ := Fin.ext (by dsimp only; omega)
      rw [hi0, hj0]
      exact M.root_mem

/-- The unique `2 × 2` upper-diagonal CNM corresponds under `upperDiagonalCNMEquivTreeLikeTableau`
to the unique tree-like tableau `TreeLikeTableau.one` of size `1`. -/
theorem upperDiagonalCNMEquivTreeLikeTableau_two :
    upperDiagonalCNMEquivTreeLikeTableau (by decide : 2 ≤ 2) ⟨CNM.two, CNM.two_isUpperDiagonal⟩ =
      TreeLikeTableau.one := by
  apply (upperDiagonalCNMEquivTreeLikeTableau (by decide : 2 ≤ 2)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  ext ⟨i, j⟩
  rw [upperDiagonalCNMEquivTreeLikeTableau_symm_succ,
    mem_vertices_of_isUpperDiagonal_two CNM.two_isUpperDiagonal,
    mem_vertices_of_isUpperDiagonal_two (tableauToUpperDiagonalCNM_isUpperDiagonal _)]

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
