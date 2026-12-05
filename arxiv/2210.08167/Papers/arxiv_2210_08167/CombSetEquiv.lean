module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "Combinations without
   specified separations", arXiv:2210.08167, https://arxiv.org/abs/2210.08167, DOI:
   https://doi.org/10.22049/CCO.2024.29370.1959. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_08167.Defs

/-!
# Comb Cell Masks, Set-Comb Bijection, and Well-Based Classification (`arXiv:2210.08167`)

Establishes the occupied cell representation of one-dimensional combs, the canonical bijection
between combs of length at least `2` and nonempty finite sets of positive integers, formulas for
the leftmost and rightmost tooth widths in terms of allowed differences, and the classification of
all well-based sets of cardinality `3`.

## Main declarations

- **Comb cells and set-comb bijection**: `Comb.cells`, `Comb.zero_mem_cells`,
  `Comb.lt_length_of_mem_cells`, `Comb.length_sub_one_mem_cells`, `Comb.cells_injective`,
  `combCells`, `setOfComb`, `combOfSet`, `cells_combOfSet`, `length_combOfSet`,
  `setOfComb_combOfSet`, `combOfSet_setOfComb`, `combEquivNonemptyPosSet`,
  `existsUnique_comb_of_cells_eq_combCells`, `combOfSet_one_two_four`.
- **Tooth-width formulas**: `firstTooth_combOfSet`, `lastTooth_combOfSet`,
  `firstTooth_combOfSet_eq_head_allowedDiffList`,
  `lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList`.
- **Cardinality-3 well-based classification**: `isWellBased_and_card_eq_three_iff`.

## Source correspondence

Source file: `Comb_R1.tex` (`arXiv:2210.08167v3`):
- Section 1 (well-based sequences of length 3): `isWellBased_and_card_eq_three_iff`.
- Section 2 (`Q = {1, 2, 4}` example and unique comb correspondence): `Comb.cells`,
  `combCells`, `setOfComb`, `combOfSet`, `combEquivNonemptyPosSet`,
  `existsUnique_comb_of_cells_eq_combCells`, `combOfSet_one_two_four`.
- Section 4 ($p_1 = l$ and $p_a = q - r$): `firstTooth_combOfSet`,
  `lastTooth_combOfSet`, `firstTooth_combOfSet_eq_head_allowedDiffList`,
  `lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList`.
-/

public section

namespace Papers.arxiv_2210_08167

open Finset

section WellBasedThree

/-- Exhaustive classification of well-based sets of cardinality `3`: the unique solutions are
`{1, 2, 3}`, `{1, 2, 4}`, `{1, 2, 5}`, and `{1, 3, 5}`. -/
theorem isWellBased_and_card_eq_three_iff (Q : Finset ℕ) :
    (IsWellBased Q ∧ #Q = 3) ↔
      Q ∈ ({{1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 5}} : Finset (Finset ℕ)) := by
  refine ⟨fun ⟨hwb, hcard⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rcases isWellBased_iff_mem_or_sub_mem.mp hwb with ⟨hQ, hpos, -, hkit⟩
    set q := maxSep Q
    have hq_mem : q ∈ Q := maxSep_mem hQ
    have hq_gt1 : 1 < q := by
      by_contra hle
      have hsub1 : Q ⊆ {1} := fun x hx ↦
        Finset.mem_singleton.mpr (le_antisymm ((le_maxSep_of_mem hx).trans (not_lt.mp hle))
          (hpos x hx))
      have hle1 : #Q ≤ 1 := (Finset.card_le_card hsub1).trans (by simp)
      omega
    let R := Q.erase q
    have hR_card : #R = 2 := by rw [Finset.card_erase_of_mem hq_mem, hcard]
    have hIcc_sub : Finset.Icc 1 (q - 1) ⊆ R ∪ R.image (q - ·) := fun d hd ↦ by
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hdq⟩
      rw [Finset.mem_union, Finset.mem_image]
      rcases hkit q hq_mem hq_gt1 d hd with hdQ | hqdQ
      · exact Or.inl (Finset.mem_erase.mpr ⟨by omega, hdQ⟩)
      · exact Or.inr ⟨q - d, Finset.mem_erase.mpr ⟨by omega, hqdQ⟩, by omega⟩
    have hq_bound : q - 1 ≤ 4 :=
      calc q - 1 = #(Finset.Icc 1 (q - 1)) := by simp
        _ ≤ #(R ∪ R.image (q - ·)) := Finset.card_le_card hIcc_sub
        _ ≤ #R + #(R.image (q - ·)) := Finset.card_union_le _ _
        _ ≤ #R + #R := Nat.add_le_add_left Finset.card_image_le _
        _ = 4 := by rw [hR_card]
    have hQ_sub : Q ⊆ Finset.Icc 1 5 := fun x hx ↦
      Finset.mem_Icc.mpr ⟨hpos x hx, (le_maxSep_of_mem hx).trans (by omega)⟩
    have hfin : ∀ S ∈ ((Finset.Icc 1 5).powersetCard 3), IsWellBased S →
        S ∈ ({{1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 5}} : Finset (Finset ℕ)) := by
      intro S hS hSwb
      rw [isWellBased_iff_mem_or_sub_mem] at hSwb
      rcases hSwb with ⟨_, _, h1S, hkit⟩
      have hcardS : #S = 3 := (Finset.mem_powersetCard.mp hS).2
      have hsub5 : S ⊆ Finset.Icc 1 5 := (Finset.mem_powersetCard.mp hS).1
      have hsub_15 : (S.erase 1) ⊆ Finset.Icc 2 5 := fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hx1, hxS⟩
        have := Finset.mem_Icc.mp (hsub5 hxS)
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      have hcard_er : #(S.erase 1) = 2 := by rw [Finset.card_erase_of_mem h1S, hcardS]
      have hS_cases : S.erase 1 ∈ (Finset.Icc 2 5).powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨hsub_15, hcard_er⟩
      have hall_pairs : ∀ R ∈ (Finset.Icc 2 5).powersetCard 2,
          R ∈ ({{2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} :
            Finset (Finset ℕ)) := by decide
      have hmem_pairs := hall_pairs (S.erase 1) hS_cases
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_pairs
      rcases hmem_pairs with hE | hE | hE | hE | hE | hE <;>
        have hSeq : S = insert 1 (S.erase 1) := (Finset.insert_erase h1S).symm
      · rw [hSeq, hE]; decide
      · rw [hSeq, hE]; decide
      · rw [hSeq, hE]; decide
      · have hbad := hkit 4 (hSeq ▸ hE ▸ by decide) (by decide) 2 (by decide)
        exfalso; revert hbad; rw [hSeq, hE]; decide
      · rw [hSeq, hE]; decide
      · have hbad := hkit 4 (hSeq ▸ hE ▸ by decide) (by decide) 2 (by decide)
        exfalso; revert hbad; rw [hSeq, hE]; decide
    exact hfin Q (Finset.mem_powersetCard.mpr ⟨hQ_sub, hcard⟩) hwb
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;>
    · refine ⟨?_, by decide⟩
      rw [isWellBased_iff_mem_or_sub_mem]
      refine ⟨by decide, by decide, by decide, ?_⟩
      decide

end WellBasedThree

namespace Comb

private def combCellsAux : List ℕ → List ℕ → Finset ℕ
  | [], _ => ∅
  | w :: _, [] => Finset.range w
  | w :: ws, g :: gs => Finset.range w ∪ (combCellsAux ws gs).image (· + (w + g))

/-- The `0`-indexed set of occupied cell offsets in `0, …, C.length - 1` of a comb `C`. -/
def cells (C : Comb) : Finset ℕ := combCellsAux C.teeth C.gaps

/-- Definitional unfolding of `Comb.cells` for an omino. -/
@[simp] theorem cells_omino (w : ℕ) (hw : 0 < w) : (omino w hw).cells = Finset.range w := by
  simp [cells, omino_teeth, omino_gaps, combCellsAux]

/-- Definitional unfolding of `Comb.cells` after `Comb.cons`. -/
@[simp] theorem cells_cons (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C : Comb) :
    (cons w g hw hg C).cells = Finset.range w ∪ C.cells.image (· + (w + g)) := by
  simp [cells, cons_teeth, cons_gaps, combCellsAux]

/-- Cell `0` is always occupied in `C.cells`. -/
theorem zero_mem_cells (C : Comb) : 0 ∈ C.cells := by
  induction C using Comb.inductionOn with
  | omino _ hw => simpa using hw
  | cons _ _ hw _ _ _ => simp [hw]

/-- Every occupied cell offset of `C` is strictly less than `C.length`. -/
theorem lt_length_of_mem_cells {C : Comb} {x : ℕ} (hx : x ∈ C.cells) : x < C.length := by
  induction C using Comb.inductionOn generalizing x with
  | omino _ _ => simpa using hx
  | cons w g _ _ C' ih =>
    simp only [cells_cons, Finset.mem_union, Finset.mem_range, Finset.mem_image] at hx
    rw [cons_length]; rcases hx with hlt | ⟨_, hy, rfl⟩
    · omega
    · have := ih hy; omega

/-- The rightmost cell `C.length - 1` is always occupied in `C.cells`. -/
theorem length_sub_one_mem_cells (C : Comb) : C.length - 1 ∈ C.cells := by
  induction C using Comb.inductionOn with
  | omino _ hw => simp; omega
  | cons w g _ _ C' ih =>
    rw [cells_cons, cons_length, Finset.mem_union, Finset.mem_image]
    have := C'.length_pos; exact Or.inr ⟨C'.length - 1, ih, by omega⟩

private lemma cons_gap_notMem_cells (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C : Comb)
    {x : ℕ} (hlo : w ≤ x) (hhi : x < w + g) : x ∉ (cons w g hw hg C).cells := by
  simp only [cells_cons, Finset.mem_union, Finset.mem_range, Finset.mem_image, not_or, not_lt,
    not_exists, not_and]
  exact ⟨hlo, fun _ _ ↦ by omega⟩

private lemma cons_shift_mem_cells_iff (w g : ℕ) (hw : 0 < w) (hg : 0 < g) (C : Comb) (x : ℕ) :
    x + (w + g) ∈ (cons w g hw hg C).cells ↔ x ∈ C.cells := by
  simp only [cells_cons, Finset.mem_union, Finset.mem_range, Finset.mem_image]
  exact ⟨fun h ↦ h.elim (by omega) fun ⟨_, hy, hEq⟩ ↦ (Nat.add_right_cancel hEq) ▸ hy,
    fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩

private lemma omino_cells_ne_cons_cells (w₁ w₂ g₂ : ℕ) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hg₂ : 0 < g₂) (C₂ : Comb) : (omino w₁ hw₁).cells ≠ (cons w₂ g₂ hw₂ hg₂ C₂).cells := by
  intro hEq
  have hw_not := cons_gap_notMem_cells w₂ g₂ hw₂ hg₂ C₂ (x := w₂) le_rfl (by omega)
  have hwg_mem : w₂ + g₂ ∈ (cons w₂ g₂ hw₂ hg₂ C₂).cells := by
    simpa using (cons_shift_mem_cells_iff w₂ g₂ hw₂ hg₂ C₂ 0).mpr C₂.zero_mem_cells
  rw [← hEq, cells_omino, Finset.mem_range] at hw_not hwg_mem; omega

/-- Two combs with identical occupied cell sets `C₁.cells = C₂.cells` are equal. -/
theorem cells_injective : Function.Injective Comb.cells := by
  intro C₁ C₂ hEq
  induction C₁ using Comb.inductionOn generalizing C₂ with
  | omino w₁ hw₁ =>
    induction C₂ using Comb.inductionOn with
    | omino w₂ hw₂ =>
      have hw : w₁ = w₂ := by simpa using congrArg Finset.card hEq
      subst hw; rfl
    | cons w₂ g₂ hw₂ hg₂ C₂' _ => exact (omino_cells_ne_cons_cells _ _ _ _ _ _ _ hEq).elim
  | cons w₁ g₁ hw₁ hg₁ C₁' ih =>
    induction C₂ using Comb.inductionOn with
    | omino w₂ hw₂ => exact (omino_cells_ne_cons_cells _ _ _ _ _ _ _ hEq.symm).elim
    | cons w₂ g₂ hw₂ hg₂ C₂' _ =>
      have hw_le : ∀ a b ga gb ha hb hga hgb (Ca Cb : Comb),
          (cons a ga ha hga Ca).cells = (cons b gb hb hgb Cb).cells → b ≤ a := by
        intro a b ga gb ha hb hga hgb Ca Cb h; by_contra hlt
        have hnot := cons_gap_notMem_cells a ga ha hga Ca (x := a) le_rfl (by omega)
        have hmem : a ∈ (cons b gb hb hgb Cb).cells := by
          rw [cells_cons]; exact Finset.mem_union_left _ (Finset.mem_range.mpr (not_le.mp hlt))
        exact hnot (h ▸ hmem)
      have hw : w₁ = w₂ := le_antisymm (hw_le _ _ _ _ _ _ _ _ _ _ hEq.symm)
        (hw_le _ _ _ _ _ _ _ _ _ _ hEq)
      subst hw
      have hg_le : ∀ ga gb hga hgb (Ca Cb : Comb),
          (cons w₁ ga hw₁ hga Ca).cells = (cons w₁ gb hw₁ hgb Cb).cells → gb ≤ ga := by
        intro ga gb hga hgb Ca Cb h; by_contra hlt
        have hmem : w₁ + ga ∈ (cons w₁ ga hw₁ hga Ca).cells := by
          simpa using (cons_shift_mem_cells_iff w₁ ga hw₁ hga Ca 0).mpr Ca.zero_mem_cells
        exact cons_gap_notMem_cells w₁ gb hw₁ hgb Cb (x := w₁ + ga) (by omega) (by omega)
          (h ▸ hmem)
      have hg : g₁ = g₂ := le_antisymm (hg_le _ _ _ _ _ _ hEq.symm) (hg_le _ _ _ _ _ _ hEq)
      subst hg
      refine congrArg (cons w₁ g₁ hw₁ hg₁) (ih (Finset.ext fun x ↦ ?_))
      rw [← cons_shift_mem_cells_iff w₁ g₁ hw₁ hg₁ C₁' x, hEq,
        cons_shift_mem_cells_iff w₁ g₁ hw₁ hg₁ C₂' x]

end Comb

section CombSetBijection

/-- `0`-indexed cell mask `insert 0 Q` associated to a disallowed-separation set `Q : Finset ℕ`. -/
def combCells (Q : Finset ℕ) : Finset ℕ := insert 0 Q

/-- Definitional unfolding of `combCells`. -/
theorem combCells_def (Q : Finset ℕ) : combCells Q = insert 0 Q := by rfl

@[simp, grind =]
theorem mem_combCells {Q : Finset ℕ} {x : ℕ} :
    x ∈ combCells Q ↔ x = 0 ∨ x ∈ Q := Finset.mem_insert

/-- Nonzero occupied cell offsets `C.cells.erase 0` of a comb `C`. -/
def setOfComb (C : Comb) : Finset ℕ := C.cells.erase 0

/-- Definitional unfolding of `setOfComb`. -/
theorem setOfComb_def (C : Comb) : setOfComb C = C.cells.erase 0 := by rfl

@[simp, grind =]
theorem mem_setOfComb {C : Comb} {x : ℕ} :
    x ∈ setOfComb C ↔ x ≠ 0 ∧ x ∈ C.cells := Finset.mem_erase

private def maskGapStart (M : Finset ℕ) (hG : (Finset.range (M.sup id + 1) \ M).Nonempty) : ℕ :=
  (Finset.range (M.sup id + 1) \ M).min' hG

private lemma maskAfter_nonempty {M : Finset ℕ} (h0 : 0 ∈ M)
    (hG : (Finset.range (M.sup id + 1) \ M).Nonempty) :
    (M.filter (maskGapStart M hG ≤ ·)).Nonempty := by
  have hq_mem : M.sup id ∈ M := maxSep_def M ▸ maxSep_mem ⟨0, h0⟩
  rcases Finset.mem_sdiff.mp (Finset.min'_mem _ hG) with ⟨hr, hnot⟩
  have hlt : maskGapStart M hG < M.sup id + 1 := Finset.mem_range.mp hr
  have hne : maskGapStart M hG ≠ M.sup id := fun h ↦ by
    rw [maskGapStart] at h; rw [h] at hnot; exact hnot hq_mem
  exact ⟨M.sup id, Finset.mem_filter.mpr ⟨hq_mem, by omega⟩⟩

private def maskNextTooth (M : Finset ℕ) (h0 : 0 ∈ M)
    (hG : (Finset.range (M.sup id + 1) \ M).Nonempty) : ℕ :=
  (M.filter (maskGapStart M hG ≤ ·)).min' (maskAfter_nonempty h0 hG)

private lemma maskStep_spec {M : Finset ℕ} (h0 : 0 ∈ M)
    (hG : (Finset.range (M.sup id + 1) \ M).Nonempty) :
    0 < maskGapStart M hG ∧ maskGapStart M hG < maskNextTooth M h0 hG := by
  have hw_not : maskGapStart M hG ∉ M := (Finset.mem_sdiff.mp (Finset.min'_mem _ hG)).2
  have hne0 : maskGapStart M hG ≠ 0 := fun h ↦ hw_not (h ▸ h0)
  rcases Finset.mem_filter.mp (Finset.min'_mem _ (maskAfter_nonempty h0 hG)) with ⟨hmM, hle⟩
  change maskNextTooth M h0 hG ∈ M at hmM
  change maskGapStart M hG ≤ maskNextTooth M h0 hG at hle
  have hne_m : maskGapStart M hG ≠ maskNextTooth M h0 hG := fun h ↦ hw_not (h ▸ hmM)
  exact ⟨by omega, by omega⟩

private def combOfMaskAux : (bound : ℕ) → (M : Finset ℕ) → 0 ∈ M → M.sup id ≤ bound → Comb
  | 0, _, _, _ => Comb.omino 1 Nat.one_pos
  | b + 1, M, h0, hb =>
    if hG : (Finset.range (M.sup id + 1) \ M).Nonempty then
      let w := maskGapStart M hG
      let m := maskNextTooth M h0 hG
      let M' := (M.filter (w ≤ ·)).image (· - m)
      have hsp := maskStep_spec h0 hG
      have h0' : 0 ∈ M' := Finset.mem_image.mpr
        ⟨m, Finset.min'_mem _ (maskAfter_nonempty h0 hG), Nat.sub_self m⟩
      have hb' : M'.sup id ≤ b := Finset.sup_le fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        have hzq : z ≤ M.sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp hz).1
        have hm_pos : 0 < m := lt_trans hsp.1 hsp.2
        change z - m ≤ b; omega
      Comb.cons w (m - w) hsp.1 (by have := hsp.2; change 0 < m - w; omega)
        (combOfMaskAux b M' h0' hb')
    else
      Comb.omino (M.sup id + 1) (Nat.succ_pos _)

private lemma cells_combOfMaskAux (bound : ℕ) (M : Finset ℕ) (h0 : 0 ∈ M) (hb : M.sup id ≤ bound) :
    (combOfMaskAux bound M h0 hb).cells = M := by
  induction bound generalizing M with
  | zero =>
    rw [combOfMaskAux, Comb.cells_omino]; ext x; simp only [Finset.mem_range]
    exact ⟨fun hx ↦ (show x = 0 by omega) ▸ h0,
      fun hx ↦ by have hle : x ≤ M.sup id := Finset.le_sup (f := id) hx; omega⟩
  | succ b ih =>
    simp only [combOfMaskAux]; split_ifs with hG
    · have hwm : maskGapStart M hG < maskNextTooth M h0 hG := (maskStep_spec h0 hG).2
      rw [Comb.cells_cons, ih]; ext x
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun h ↦ ?_, fun hxM ↦ ?_⟩
      · rcases h with hlt | ⟨_, ⟨z, ⟨hzM, hle⟩, rfl⟩, rfl⟩
        · by_contra hxnot
          have hzq : maskGapStart M hG < M.sup id + 1 :=
            Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.min'_mem _ hG)).1
          have hx_in : x ∈ Finset.range (M.sup id + 1) \ M :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hxnot⟩
          have hle_min : maskGapStart M hG ≤ x := Finset.min'_le _ x hx_in
          omega
        · have hmz : maskNextTooth M h0 hG ≤ z :=
            Finset.min'_le _ z (Finset.mem_filter.mpr ⟨hzM, hle⟩)
          rwa [show z - maskNextTooth M h0 hG +
            (maskGapStart M hG + (maskNextTooth M h0 hG - maskGapStart M hG)) = z by omega]
      · by_cases hlt : x < maskGapStart M hG
        · exact Or.inl hlt
        · have hwx : maskGapStart M hG ≤ x := not_lt.mp hlt
          have hmx : maskNextTooth M h0 hG ≤ x :=
            Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hxM, hwx⟩)
          exact Or.inr ⟨x - maskNextTooth M h0 hG, ⟨x, ⟨hxM, hwx⟩, rfl⟩, by omega⟩
    · rw [Comb.cells_omino]
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hG
      exact le_antisymm (fun x hx ↦ hG hx) fun x hx ↦
        Finset.mem_range.mpr (by have hle : x ≤ M.sup id := Finset.le_sup (f := id) hx; omega)

/-- Canonical comb of length `maxSep Q + 1` associated to a nonempty set `Q` of positive integers,
with occupied cells `combCells Q = insert 0 Q`. -/
def combOfSet (Q : Finset ℕ) (_hQ : Q.Nonempty) (_hpos : ∀ x ∈ Q, 1 ≤ x) : Comb :=
  combOfMaskAux ((combCells Q).sup id) (combCells Q) (Finset.mem_insert_self 0 Q) le_rfl

/-- The occupied cells of `combOfSet Q hQ hpos` equal `combCells Q`. -/
@[simp] theorem cells_combOfSet {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    (combOfSet Q hQ hpos).cells = combCells Q := cells_combOfMaskAux _ _ _ _

/-- The total length of `combOfSet Q hQ hpos` is `maxSep Q + 1`. -/
@[simp] theorem length_combOfSet {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    (combOfSet Q hQ hpos).length = maxSep Q + 1 := by
  set C := combOfSet Q hQ hpos
  have hmem : C.length - 1 ∈ combCells Q := cells_combOfSet hQ hpos ▸ C.length_sub_one_mem_cells
  have hlt : maxSep Q < C.length := C.lt_length_of_mem_cells
    (cells_combOfSet hQ hpos ▸ Finset.mem_insert_of_mem (maxSep_mem hQ))
  have hle : C.length - 1 ≤ maxSep Q := (mem_combCells.mp hmem).elim (by omega) le_maxSep_of_mem
  omega

/-- Extracting `setOfComb` from `combOfSet Q hQ hpos` recovers `Q`. -/
@[simp] theorem setOfComb_combOfSet {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    setOfComb (combOfSet Q hQ hpos) = Q := by
  have h0 : 0 ∉ Q := fun h ↦ by have := hpos 0 h; omega
  rw [setOfComb_def, cells_combOfSet, combCells_def, Finset.erase_insert h0]

/-- For every comb `C` with `2 ≤ C.length`, `setOfComb C` is nonempty and consists of positive
integers. -/
theorem setOfComb_nonempty_and_pos {C : Comb} (hC : 2 ≤ C.length) :
    (setOfComb C).Nonempty ∧ ∀ x ∈ setOfComb C, 1 ≤ x :=
  ⟨⟨C.length - 1, mem_setOfComb.mpr ⟨by omega, C.length_sub_one_mem_cells⟩⟩,
    fun _ hx ↦ by have := (mem_setOfComb.mp hx).1; omega⟩

/-- Rebuilding `combOfSet` from `setOfComb C` (`2 ≤ C.length`) recovers `C`. -/
@[simp] theorem combOfSet_setOfComb {C : Comb} (hC : 2 ≤ C.length) :
    combOfSet (setOfComb C) (setOfComb_nonempty_and_pos hC).1
      (setOfComb_nonempty_and_pos hC).2 = C := by
  apply Comb.cells_injective
  rw [cells_combOfSet, combCells_def, setOfComb_def, Finset.insert_erase C.zero_mem_cells]

/-- Canonical bijection between combs of length at least `2` and nonempty finite sets of positive
integers. -/
def combEquivNonemptyPosSet :
    {C : Comb // 2 ≤ C.length} ≃ {Q : Finset ℕ // Q.Nonempty ∧ ∀ x ∈ Q, 1 ≤ x} where
  toFun C := ⟨setOfComb C.1, setOfComb_nonempty_and_pos C.2⟩
  invFun Q := ⟨combOfSet Q.1 Q.2.1 Q.2.2, by
    rw [length_combOfSet]; have := maxSep_pos Q.2.1 Q.2.2; omega⟩
  left_inv C := Subtype.ext (combOfSet_setOfComb C.2)
  right_inv Q := Subtype.ext (setOfComb_combOfSet Q.2.1 Q.2.2)

@[simp] theorem coe_combEquivNonemptyPosSet_apply (C : {C : Comb // 2 ≤ C.length}) :
    (combEquivNonemptyPosSet C : Finset ℕ) = setOfComb C.1 := by rfl

@[simp] theorem coe_combEquivNonemptyPosSet_symm_apply
    (Q : {Q : Finset ℕ // Q.Nonempty ∧ ∀ x ∈ Q, 1 ≤ x}) :
    ((combEquivNonemptyPosSet.symm Q : {C : Comb // 2 ≤ C.length}) : Comb) =
      combOfSet Q.1 Q.2.1 Q.2.2 := by rfl

/-- For every nonempty set `Q` of positive integers, there exists a unique comb `C` whose occupied
cell set is `combCells Q`. -/
theorem existsUnique_comb_of_cells_eq_combCells {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) : ∃! C : Comb, C.cells = combCells Q :=
  ⟨combOfSet Q hQ hpos, cells_combOfSet hQ hpos,
    fun _ hC ↦ Comb.cells_injective (hC.trans (cells_combOfSet hQ hpos).symm)⟩

/-- Concrete benchmark: `Q = {1, 2, 4}` corresponds to the `(3, 1, 1)`-comb with `teeth = [3, 1]`
and `gaps = [1]`. -/
theorem combOfSet_one_two_four :
    combOfSet ({1, 2, 4} : Finset ℕ) (by decide) (by decide) =
      ⟨[3, 1], [1], by decide, by decide, by decide, by decide⟩ :=
  Comb.cells_injective (by rw [cells_combOfSet]; decide)

private lemma range_sdiff_combCells (Q : Finset ℕ) :
    Finset.range (maxSep Q + 1) \ combCells Q = allowedDiffs Q := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_range, mem_combCells, mem_allowedDiffs, not_or]
  exact ⟨fun ⟨hlt, h0, hxQ⟩ ↦ ⟨by omega, by omega, hxQ⟩,
    fun ⟨h1, hle, hxQ⟩ ↦ ⟨by omega, by omega, hxQ⟩⟩

private lemma firstTooth_eq_of_emptyCells (C : Comb) :
    C.firstTooth =
      if h : (Finset.range C.length \ C.cells).Nonempty then
        (Finset.range C.length \ C.cells).min' h
      else C.length := by
  induction C using Comb.inductionOn with
  | omino _ _ => simp
  | cons w g hw hg C' _ =>
    have hw_mem : w ∈ Finset.range (Comb.cons w g hw hg C').length \
        (Comb.cons w g hw hg C').cells :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by rw [Comb.cons_length]; omega),
        Comb.cons_gap_notMem_cells w g hw hg C' (x := w) le_rfl (by omega)⟩
    split_ifs with hne
    · rw [Comb.cons_firstTooth]
      refine le_antisymm ?_ (Finset.min'_le _ w hw_mem)
      by_contra hlt; push Not at hlt
      have hnot := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
      generalize (Finset.range (Comb.cons w g hw hg C').length \
        (Comb.cons w g hw hg C').cells).min' hne = m0 at hlt hnot
      rw [Comb.cells_cons] at hnot
      exact hnot (Finset.mem_union_left _ (Finset.mem_range.mpr hlt))
    · exact (hne ⟨w, hw_mem⟩).elim

private lemma lastTooth_eq_of_emptyCells (C : Comb) :
    C.lastTooth =
      if h : (Finset.range C.length \ C.cells).Nonempty then
        (C.length - 1) - (Finset.range C.length \ C.cells).max' h
      else C.length := by
  induction C using Comb.inductionOn with
  | omino _ _ => simp
  | cons w g hw hg C' ih =>
    set E := Finset.range (Comb.cons w g hw hg C').length \ (Comb.cons w g hw hg C').cells
    set E' := Finset.range C'.length \ C'.cells
    have hE_eq : E = Finset.Ico w (w + g) ∪ E'.image (· + (w + g)) := by
      ext x
      simp only [E, E', Finset.mem_sdiff, Finset.mem_range, Comb.cons_length, Comb.cells_cons,
        Finset.mem_union, Finset.mem_image, Finset.mem_Ico, not_or, not_lt, not_exists, not_and]
      refine ⟨fun ⟨hlt, hge, hnot⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hlt_wg : x < w + g
        · exact Or.inl ⟨hge, hlt_wg⟩
        · exact Or.inr ⟨x - (w + g), ⟨by omega, fun hx' ↦ hnot (x - (w + g)) hx' (by omega)⟩,
            by omega⟩
      · rcases h with ⟨hge, hlt_wg⟩ | ⟨y, ⟨hy_lt, hy_not⟩, rfl⟩
        · exact ⟨by have := C'.length_pos; omega, hge, fun _ _ ↦ by omega⟩
        · exact ⟨by omega, by omega, fun z hz hEq ↦ hy_not (Nat.add_right_cancel hEq ▸ hz)⟩
    have hwg_mem : w + g - 1 ∈ E :=
      hE_eq ▸ Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    split_ifs with hne
    · rw [Comb.cons_lastTooth, Comb.cons_length]
      split_ifs at ih with hE'
      · have hmax_lt : E'.max' hE' < C'.length - 1 := by
          rcases Finset.mem_sdiff.mp (Finset.max'_mem E' hE') with ⟨hr, hnot⟩
          have := Finset.mem_range.mp hr
          have hne_l : E'.max' hE' ≠ C'.length - 1 := fun h ↦
            hnot (h ▸ C'.length_sub_one_mem_cells)
          omega
        have hmax_eq : E.max' hne = E'.max' hE' + (w + g) := by
          refine le_antisymm (Finset.max'_le E _ _ fun x hx ↦ ?_) ?_
          · rcases Finset.mem_union.mp (hE_eq ▸ hx) with hIco | himg
            · have := (Finset.mem_Ico.mp hIco).2; omega
            · rcases Finset.mem_image.mp himg with ⟨y, hy, rfl⟩
              have := Finset.le_max' E' y hy; omega
          · refine Finset.le_max' E _ ?_
            rw [hE_eq]
            exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.max'_mem E' hE'))
        rw [ih, hmax_eq]; omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hE'
        have hmax_eq : E.max' hne = w + g - 1 := by
          refine le_antisymm (Finset.max'_le E _ _ fun x hx ↦ ?_) (Finset.le_max' E _ hwg_mem)
          rw [hE_eq, hE'] at hx
          simp only [Finset.image_empty, Finset.union_empty, Finset.mem_Ico] at hx; omega
        have := C'.length_pos; rw [ih, hmax_eq]; omega
    · exact (hne ⟨w + g - 1, hwg_mem⟩).elim

/-- Leftmost tooth width of `combOfSet Q hQ hpos`: equal to $p_1 = \min(\mathbb{N}_q \setminus Q)$
when `allowedDiffs Q` is nonempty, and `maxSep Q + 1` when `allowedDiffs Q = ∅`. -/
theorem firstTooth_combOfSet {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    (combOfSet Q hQ hpos).firstTooth =
      if h : (allowedDiffs Q).Nonempty then (allowedDiffs Q).min' h else maxSep Q + 1 := by
  rw [firstTooth_eq_of_emptyCells]
  simp only [length_combOfSet, cells_combOfSet, range_sdiff_combCells]

/-- Rightmost tooth width of `combOfSet Q hQ hpos`: equal to
$q - p_a = \max Q - \max(\mathbb{N}_q \setminus Q)$ when `allowedDiffs Q` is nonempty, and
`maxSep Q + 1` when `allowedDiffs Q = ∅`. -/
theorem lastTooth_combOfSet {Q : Finset ℕ} (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) :
    (combOfSet Q hQ hpos).lastTooth =
      if h : (allowedDiffs Q).Nonempty then maxSep Q - (allowedDiffs Q).max' h
      else maxSep Q + 1 := by
  rw [lastTooth_eq_of_emptyCells]
  simp only [length_combOfSet, cells_combOfSet, range_sdiff_combCells, Nat.add_sub_cancel]

/-- When `allowedDiffs Q` is nonempty, the leftmost tooth width $l$ equals the first element $p_1$
of `allowedDiffList Q`. -/
theorem firstTooth_combOfSet_eq_head_allowedDiffList {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) :
    (combOfSet Q hQ hpos).firstTooth = (allowedDiffList Q).head hne := by
  rw [firstTooth_combOfSet hQ hpos]; split_ifs with hA
  · refine le_antisymm (Finset.min'_le _ _ (mem_allowedDiffList.mp (List.head_mem hne))) ?_
    apply Finset.le_min'; intro y hy
    have hy_mem : y ∈ allowedDiffList Q := mem_allowedDiffList.mpr hy
    have hpair := allowedDiffList_sorted Q
    generalize allowedDiffList Q = l at hne hy_mem hpair
    cases l with
    | nil => exact (hne rfl).elim
    | cons a tl =>
      simp only [List.head_cons]
      exact (List.mem_cons.mp hy_mem).elim (fun h ↦ le_of_eq h.symm)
        fun hytl ↦ le_of_lt ((List.pairwise_cons.mp hpair).1 y hytl)
  · rcases List.exists_mem_of_ne_nil _ hne with ⟨d, hd⟩
    exact (hA ⟨d, mem_allowedDiffList.mp hd⟩).elim

/-- When `allowedDiffs Q` is nonempty, the rightmost tooth width $r$ satisfies $r = q - p_a$, where
$p_a$ is the last element of `allowedDiffList Q`. -/
theorem lastTooth_combOfSet_eq_maxSep_sub_getLast_allowedDiffList {Q : Finset ℕ}
    (hQ : Q.Nonempty) (hpos : ∀ x ∈ Q, 1 ≤ x) (hne : allowedDiffList Q ≠ []) :
    (combOfSet Q hQ hpos).lastTooth = maxSep Q - (allowedDiffList Q).getLast hne := by
  rw [lastTooth_combOfSet hQ hpos]; split_ifs with hA
  · congr 1
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
      (Finset.le_max' _ _ (mem_allowedDiffList.mp (List.getLast_mem hne)))
    have hy_mem : y ∈ allowedDiffList Q := mem_allowedDiffList.mpr hy
    rw [← List.dropLast_append_getLast hne] at hy_mem
    rcases List.mem_append.mp hy_mem with hydrop | hylast
    · have hpair := List.dropLast_append_getLast hne ▸ allowedDiffList_sorted Q
      exact le_of_lt (List.pairwise_append.mp hpair |>.2.2 y hydrop _ (List.mem_singleton_self _))
    · exact le_of_eq (List.mem_singleton.mp hylast)
  · rcases List.exists_mem_of_ne_nil _ hne with ⟨d, hd⟩
    exact (hA ⟨d, mem_allowedDiffList.mp hd⟩).elim

/-- The gap list `C.gaps` of a comb `C` is nonempty iff `allowedDiffs (setOfComb C)` is nonempty
(when `2 ≤ C.length`). -/
theorem gaps_nonempty_iff_allowedDiffs_nonempty {Q : Finset ℕ} (hQ : Q.Nonempty)
    (hpos : ∀ x ∈ Q, 1 ≤ x) :
    (combOfSet Q hQ hpos).gaps ≠ [] ↔ (allowedDiffs Q).Nonempty := by
  set C := combOfSet Q hQ hpos
  have hlen : C.length = maxSep Q + 1 := length_combOfSet hQ hpos
  have hcells : C.cells = combCells Q := cells_combOfSet hQ hpos
  have hdiff : Finset.range C.length \ C.cells = allowedDiffs Q := by
    rw [hlen, hcells, range_sdiff_combCells]
  refine ⟨fun hg ↦ ?_, fun hA hg ↦ ?_⟩
  · have hpos_gaps : 0 < C.gaps.sum := by
      cases hs : C.gaps with
      | nil => exact (hg hs).elim
      | cons g gs =>
        have hgpos := C.gaps_pos g (hs ▸ List.mem_cons_self ..)
        rw [List.sum_cons]; omega
    have hlt : C.teeth.sum < C.length := by rw [Comb.length_def]; omega
    have hcard_cells : #C.cells ≤ C.teeth.sum := by
      clear hlen hcells hdiff hg hpos_gaps hlt
      induction C using Comb.inductionOn with
      | omino w _ => simp [Comb.cells_omino]
      | cons w g _ _ C' ih =>
        rw [Comb.cells_cons, Comb.cons_teeth]
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_range, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
        rw [List.sum_cons]; omega
    have hne : (Finset.range C.length \ C.cells).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      have hcard := Finset.card_le_card hempty
      rw [Finset.card_range] at hcard; omega
    rwa [hdiff] at hne
  · have hg0 : C.gaps.length = 0 := by rw [hg]; rfl
    have ht1 : C.teeth.length = 1 := by have := C.gaps_length; omega
    rcases List.length_eq_one_iff.mp ht1 with ⟨w, hw⟩
    have hC_omino : C = Comb.omino w (C.teeth_pos w (by rw [hw]; simp)) := by
      ext <;> simp [hw, hg]
    have hempty : Finset.range C.length \ C.cells = ∅ := by
      rw [hC_omino, Comb.cells_omino, Comb.omino_length, Finset.sdiff_self]
    rw [hdiff] at hempty
    exact hA.ne_empty hempty

end CombSetBijection

end Papers.arxiv_2210_08167
