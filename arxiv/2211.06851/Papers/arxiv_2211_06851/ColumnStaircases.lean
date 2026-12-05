module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Fittouhi, Anthony Joseph, "The
   composition tableau and reconstruction of the canonical Weierstrass section for parabolic
   adjoint action in type A", arXiv:2211.06851, https://arxiv.org/abs/2211.06851, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/


public import Papers.arxiv_2211_06851.PrefixStabilisation

/-!
# Extremal Boxes, Distinct Column Heights, Staircase Profiles, and $\mathscr{T}'$

Characterizes right-extremal boxes, prefix restriction, tall rightmost columns, compositions with
distinct column heights, column staircase profiles, the combinatorial composition map, and the
equality $\mathscr{T}(\infty) = \mathscr{T}'$ under standard Lean axioms.

## Main declarations

- **Extremal boxes & distinct heights**: `isRightExtremalBox_iff_mem_compTableauInf_last`,
  `isRightExtremalBox_iff_mem_compMap`, `isRightExtremalBox_prefixComp_of_isRightExtremalBox`,
  `isRightExtremalBox_dropLast_of_isRightExtremalBox`, `compTableauInf_col_interval`,
  `rightExtremalBox_dropLast_iff_joined_lastCol`, `not_isRightExtremalBox_prefixBox_of_tall`,
  `exists_isRightExtremalBox_dropLast_not_isRightExtremalBox`, `rightmostColGt`,
  `card_hasNoRightAdjacent`, `isRightExtremalBox_iff_of_injective_blocksFun`,
  `card_isRightExtremalBox_of_injective_blocksFun`,
  `compMap_eq_some_iff_hasNoRightAdjacent_of_injective`,
  `compMap_dropLast_eq_some_iff_hasNoRightAdjacent_of_injective`.
- **Staircase profiles**: `staircaseRightBound`, `staircaseProfile`, `profileStaircaseBoxes`,
  `compTableauInf_eq_some_staircaseLeftBox_iff`, `staircaseBoxes_staircaseLeftBox_eq`,
  `finColOf_staircaseLeftBox`, `finRowOf_staircaseLeftBox`,
  `isRightExtremalBox_staircaseLeftBox_iff`,
  `IsRightExtremalStaircase.isRightExtremalBox_staircaseLeftBox`,
  `starSource_eq_staircaseLeftBox`, `rightExtremalStaircase_unique_of_depth`,
  `col_lt_staircase_zero_of_isRightExtremalCol`.
- **Combinatorial $\mathscr{T}'$ & Prop. 4.9**: `staircaseCompMap`,
  `staircaseCompMap_eq_some_of_isRightExtremalStaircase`,
  `staircaseCompMap_eq_some_rightmostColGt`, `staircaseCompMap_eq_none`,
  `compTableauInf_last_eq_staircaseCompMap`, `compTableauPrime`,
  `compTableauInf_eq_compTableauPrime`, `compTableauPrime_col_interval`,
  `compTableauPrime_eq_some_staircaseLeftBox_iff`, `boxAt_staircaseCol_occupied_and_empty`,
  `example121_compTableauPrime_witness`.

## Source correspondence (`main.tex`, `arXiv:2211.06851`)

- §3.3 (Lemma 3.3, L311–333): `rightExtremalBox_dropLast_iff_joined_lastCol`,
  `not_isRightExtremalBox_prefixBox_of_tall`.
- §3.4 (Lemma 3.4, L334–344): `not_hasLeftNeighbour_of_injective_blocksFun`,
  `not_starLine_of_injective_blocksFun`, `oneLine_iff_areAdjacent_of_injective_blocksFun`,
  `isRightExtremalBox_iff_of_injective_blocksFun`,
  `card_isRightExtremalBox_of_injective_blocksFun`,
  `compMap_eq_some_iff_hasNoRightAdjacent_of_injective`,
  `compMap_dropLast_eq_some_iff_hasNoRightAdjacent_of_injective`.
- §3.6 (Remarks, L451–455): `IsRightExtremalStaircase.isRightExtremalBox_staircaseLeftBox`,
  `rightExtremalStaircase_unique_of_depth`, `col_lt_staircase_zero_of_isRightExtremalCol`.
- §§4.1–4.2 (Corollary 4.1 setup & §4.2, L472–496): `rightmostColGt`, `staircaseCompMap`,
  `compTableauPrime`.
- §4.3 (Lemma 4.3, Remark, L510–519): `isRightExtremalBox_dropLast_of_isRightExtremalBox`,
  `exists_isRightExtremalBox_dropLast_not_isRightExtremalBox`.
- §4.4 (Corollary 4.4, L525–528): `compTableauInf_col_interval`, `compTableauPrime_col_interval`.
- §§4.5–4.6 (Definition 4.5, Lemma 4.6.2, Remark 4.6.3, L530–579): `staircaseRightBound`,
  `staircaseProfile`, `profileStaircaseBoxes`, `compTableauPrime_eq_some_staircaseLeftBox_iff`,
  `staircaseBoxes_staircaseLeftBox_eq`, `boxAt_staircaseCol_occupied_and_empty`.
- §4.9 (Proposition 4.9, L665–689): `compTableauInf_last_eq_staircaseCompMap`,
  `compTableauInf_eq_compTableauPrime`.
-/

@[expose] public section

namespace Papers.arxiv_2211_06851

/-! ### Extremal Boxes, Prefix Preservation, Tall Last Columns, and Distinct Heights -/

section ExtremalAndDistinctHeights
variable {n : ℕ}
/-- Over all columns of `c`, `prefixMaxHeight` at `c.length - 1` equals `maxHeight c`. -/
lemma prefixMaxHeight_last (c : Composition n) :
    prefixMaxHeight c (c.length - 1) = maxHeight c := by
  rw [prefixMaxHeight_def, maxHeight_def, heightSet_def, Finset.sup_image]
  have hset : (Finset.univ.filter fun i : Fin c.length ↦ i.val ≤ c.length - 1) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := i.isLt; omega
  rw [hset]; rfl
/-- The maximum height of `dropLastComp c` equals `prefixMaxHeight c (c.length - 2)`. -/
lemma maxHeight_dropLastComp_eq (c : Composition n) (h : 1 < c.length) :
    maxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) =
      prefixMaxHeight c (c.length - 2) := by
  rw [← prefixMaxHeight_last, dropLastComp_length, show c.length - 1 - 1 = c.length - 2 by omega,
    prefixMaxHeight_dropLastComp_eq c h]
/-- Box `b` has no right-adjacent box iff `rightMaxHeightAfter c (colOf c b) ≤ rowOf c b`. -/
lemma hasNoRightAdjacent_iff_rightMaxHeightAfter_le (c : Composition n) (b : Fin n) :
    HasNoRightAdjacent c b ↔ rightMaxHeightAfter c (colOf c b) ≤ rowOf c b := by
  rw [hasNoRightAdjacent_iff, rightMaxHeightAfter_def, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
/-- `compMap` on the full composition agrees with the final column of `compTableauInf`. -/
lemma compMap_last_eq_some_iff (c : Composition n) (h0 : 0 < c.length) (r : ℕ)
    (b : Fin (c.sizeUpTo c.length)) : compMap c h0 le_rfl r = some b ↔
      compTableauInf c ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩ r =
        some (prefixBox c c.length le_rfl b) := by
  rw [← compMap_prefixBox c h0 le_rfl r]
  cases compMap c h0 le_rfl r <;> simp [(prefixBox_injective c c.length le_rfl).eq_iff]
/-- Box `b` is right-extremal in `c` iff it occurs in the final column of `compTableauInf c`. -/
theorem isRightExtremalBox_iff_mem_compTableauInf_last (c : Composition n) (h0 : 0 < c.length)
    (b : Fin n) : IsRightExtremalBox c b ↔
      ∃ r, compTableauInf c ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩ r = some b := by
  rw [isRightExtremalBox_iff_finColOf]; refine ⟨fun hfc ↦ ⟨finRowOf c b, ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  · rw [show (⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩ : Fin c.length) = finColOf c b from
      Fin.ext (by dsimp; omega)]; exact compTableauInf_finColOf_finRowOf c b
  · have h1 : c.length - 1 ≤ (finColOf c b).val := le_finColOf_of_compTableauInf_eq_some hr
    have h2 := (finColOf c b).isLt; omega
/-- Characterization of right-extremal boxes via the image of `compMap` on `r ≤ maxHeight c`. -/
theorem isRightExtremalBox_iff_mem_compMap (c : Composition n) (h0 : 0 < c.length) (b : Fin n) :
    IsRightExtremalBox c b ↔
      ∃ r ≤ maxHeight c, compMap c h0 le_rfl r = some (Fin.cast c.sizeUpTo_length.symm b) := by
  have hpb : prefixBox c c.length le_rfl (Fin.cast c.sizeUpTo_length.symm b) = b := Fin.ext rfl
  simp only [isRightExtremalBox_iff_mem_compTableauInf_last c h0 b, compMap_last_eq_some_iff, hpb]
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r, by_contra fun hgt ↦ ?_, hr⟩, fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩
  have hnone := compTableauInf_eq_none_of_prefixMaxHeight_lt c
    ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩
    (by dsimp; rw [prefixMaxHeight_last c]; exact not_le.mp hgt)
  rw [hnone] at hr; exact absurd hr (by simp)
/-- Right-extremality is preserved under restriction to any prefix diagram. -/
theorem isRightExtremalBox_prefixComp_of_isRightExtremalBox (c : Composition n) {m : ℕ}
    (hm : m ≤ c.length) {b : Fin (c.sizeUpTo m)}
    (hb : IsRightExtremalBox c (prefixBox c m hm b)) : IsRightExtremalBox (prefixComp c m hm) b :=
  fun ⟨b', hb'⟩ ↦ hb ⟨prefixBox c m hm b', (oneLine_prefixComp_iff c hm b b').mp hb'⟩
/-- Deleting the rightmost column of `c` preserves right-extremality of boxes in the prefix. -/
theorem isRightExtremalBox_dropLast_of_isRightExtremalBox (c : Composition n) (h0 : 0 < c.length)
    {b : Fin (c.sizeUpTo (c.length - 1))}
    (hb : IsRightExtremalBox c (prefixBox c (c.length - 1) (Nat.sub_le _ _) b)) :
    IsRightExtremalBox (dropLastComp c h0) b :=
  isRightExtremalBox_prefixComp_of_isRightExtremalBox c (Nat.sub_le _ _) hb
/-- Column-interval continuity in `compTableauInf` for a box `b` starting in `u` and reaching
column `v`. -/
theorem compTableauInf_col_interval (c : Composition n) {b : Fin n} {u v : Fin c.length}
    (hu : colOf c b = u) (hv : ∃ r, compTableauInf c v r = some b) :
    u ≤ v ∧ ∀ j : Fin c.length, u ≤ j → j ≤ v → ∃ r, compTableauInf c j r = some b :=
  let ⟨_, hrv⟩ := hv
  ⟨hu ▸ (compTableauInf_mem_implies_colOf_le c hrv).1, fun _ hju hjv ↦
    let ⟨r', _, _, hr'⟩ := compTableauInf_mem_between c hrv (hu ▸ hju) hjv; ⟨r', hr'⟩⟩
private lemma not_hasLeftNeighbour_last_of_tall (c : Composition n) (h : 1 < c.length)
    (htall : maxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) <
      c.blocksFun ⟨c.length - 1, Nat.sub_lt (Nat.lt_trans zero_lt_one h) zero_lt_one⟩) :
    ¬ HasLeftNeighbour c ⟨c.length - 1, Nat.sub_lt (Nat.lt_trans zero_lt_one h) zero_lt_one⟩ := by
  rintro ⟨i, hilt, hbi⟩; let h0 := Nat.lt_trans zero_lt_one h
  have hle := blocksFun_le_maxHeight (dropLastComp c h0)
    ⟨i.val, by rw [dropLastComp_length]; exact hilt⟩
  rw [dropLastComp_blocksFun, show (⟨i.val, _⟩ : Fin c.length) = i from Fin.ext rfl, hbi] at hle
  exact absurd htall (not_lt.mpr hle)
/-- When the rightmost column is strictly taller than `dropLastComp c`, a prefix box at row `r`
in the final column of `dropLastComp c` has `finColOf` at `c.length - 2`, `finRowOf` at `r`, and
is joined by a $1$-line precisely to the box in the rightmost column at row `r`. -/
lemma oneLine_prefixBox_iff_of_tall (c : Composition n) (h : 1 < c.length)
    (htall : maxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) <
      c.blocksFun ⟨c.length - 1, Nat.sub_lt (Nat.lt_trans zero_lt_one h) zero_lt_one⟩)
    {b : Fin (c.sizeUpTo (c.length - 1))} {r : ℕ}
    (hr : compTableauInf (dropLastComp c (Nat.lt_trans zero_lt_one h))
      ⟨c.length - 2, by rw [dropLastComp_length]; omega⟩ r = some b) :
    let pb := prefixBox c (c.length - 1) (Nat.sub_le _ _)
    let last : Fin c.length := ⟨c.length - 1, Nat.sub_lt (Nat.lt_trans zero_lt_one h) zero_lt_one⟩
    r ≤ maxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) ∧
      finColOf c (pb b) = ⟨c.length - 2, by omega⟩ ∧ finRowOf c (pb b) = r ∧
      ∀ y : Fin n, oneLine c (pb b) y ↔ colOf c y = last ∧ rowOf c y = r := by
  intro pb last; let h0 := Nat.lt_trans zero_lt_one h; let d := dropLastComp c h0
  have hr_le : r ≤ maxHeight d := by_contra fun hgt ↦ by
    have hnone := compTableauInf_eq_none_of_prefixMaxHeight_lt d
      ⟨c.length - 2, by rw [dropLastComp_length]; omega⟩ (by
        dsimp; rw [show c.length - 2 = d.length - 1 by rw [dropLastComp_length]; omega,
          prefixMaxHeight_last d]; exact not_le.mp hgt)
    rw [hnone] at hr; exact absurd hr (by simp)
  have htab : compTableauInf c ⟨c.length - 2, by omega⟩ r = some (pb b) := by
    have hm := compTableauInf_prefixComp c (Nat.sub_le c.length 1)
      ⟨c.length - 2, by rw [prefixComp_length]; omega⟩ r
    change (compTableauInf d ⟨c.length - 2, _⟩ r).map pb = _ at hm
    rw [hr, Option.map_some] at hm; exact hm.symm
  have hr_lt_last : r < c.blocksFun last := lt_of_le_of_lt hr_le htall
  have hlast_eq : last = ⟨c.length - 2 + 1, by omega⟩ :=
    Fin.ext (by change c.length - 1 = c.length - 2 + 1; omega)
  have hnot_last : ∀ r', compTableauInf c last r' ≠ some (pb b) := fun r' hr' ↦ by
    rcases compTableauInf_step_row c (by omega : c.length - 2 + 1 < c.length) htab
        (hlast_eq ▸ hr') with ⟨_, hblk, _⟩ | ⟨_, _, hln⟩
    · rw [← hlast_eq] at hblk; exact absurd hblk (not_le.mpr hr_lt_last)
    · rw [← hlast_eq] at hln; exact not_hasLeftNeighbour_last_of_tall c h htall hln
  have hle_fc : c.length - 2 ≤ (finColOf c (pb b)).val :=
    le_finColOf_of_compTableauInf_eq_some htab
  have hfc : finColOf c (pb b) = ⟨c.length - 2, by omega⟩ := Fin.ext (by
    have := (finColOf c (pb b)).isLt
    have hne : (finColOf c (pb b)).val ≠ c.length - 1 := fun hv ↦ hnot_last (finRowOf c (pb b))
      ((Fin.ext hv : finColOf c (pb b) = last) ▸ compTableauInf_finColOf_finRowOf c (pb b))
    dsimp; omega)
  have hfr : finRowOf c (pb b) = r := (compTableauInf_eq_some_finColOf_iff.mp (hfc ▸ htab)).symm
  refine ⟨hr_le, hfc, hfr, fun y ↦ ?_⟩; rw [oneLine_iff_coords]
  have hj_lt : (finColOf c (pb b)).val + 1 < c.length := by rw [hfc]; dsimp; omega
  have hj_eq : (⟨(finColOf c (pb b)).val + 1, hj_lt⟩ : Fin c.length) = last :=
    Fin.ext (by change (finColOf c (pb b)).val + 1 = c.length - 1; rw [hfc]; dsimp; omega)
  have hne_blk : c.blocksFun last ≠ finRowOf c (pb b) := hfr ▸ ne_of_gt hr_lt_last
  refine ⟨fun ⟨_, hcol, hcases⟩ ↦ ?_, fun ⟨hcol, hrow⟩ ↦
    ⟨hj_lt, hcol.trans hj_eq.symm, Or.inr ⟨hj_eq.symm ▸ hne_blk, hrow.trans hfr.symm⟩⟩⟩
  rw [hj_eq] at hcol hcases
  rcases hcases with ⟨heq, _⟩ | ⟨_, hrow⟩; exacts [absurd heq hne_blk, ⟨hcol, hrow.trans hfr⟩]
/-- When the rightmost column is strictly taller than `dropLastComp c`, no $\ast$-line meets it,
and the prefix boxes joined to it are precisely the right-extremal boxes of `dropLastComp c`. -/
theorem rightExtremalBox_dropLast_iff_joined_lastCol (c : Composition n) (h : 1 < c.length)
    (htall : maxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) <
      c.blocksFun ⟨c.length - 1, Nat.sub_lt (Nat.lt_trans zero_lt_one h) zero_lt_one⟩)
    (b : Fin (c.sizeUpTo (c.length - 1))) :
    let h0 := Nat.lt_trans zero_lt_one h; let d := dropLastComp c h0
    let pb := prefixBox c (c.length - 1) (Nat.sub_le _ _)
    let last : Fin c.length := ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩
    (∀ y : Fin n, colOf c y = last → ¬ starLine c (pb b) y) ∧
    (IsRightExtremalBox d b ↔ ∃ y : Fin n, colOf c y = last ∧ oneLine c (pb b) y) ∧
    (IsRightExtremalBox d b ↔
      ∃ y : Fin n, colOf c y = last ∧ (oneLine c (pb b) y ∨ starLine c (pb b) y)) := by
  intro h0 d pb last
  have hnln_last := not_hasLeftNeighbour_last_of_tall c h htall
  have hnostar : ∀ y : Fin n, colOf c y = last → ¬ starLine c (pb b) y := fun y hy hst ↦
    let ⟨s, _, hs⟩ := (starLine_iff c (pb b) y).mp hst
    have hseq : s.1 = ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
      (colOf_starTarget c s).symm.trans (hs ▸ hy)
    hnln_last (hseq ▸ s.2)
  have hiff : IsRightExtremalBox d b ↔ ∃ y : Fin n, colOf c y = last ∧ oneLine c (pb b) y := by
    refine ⟨fun hre ↦ ?_, fun ⟨y, hycol, hy1⟩ ⟨b', hb'⟩ ↦ ?_⟩
    · obtain ⟨r, hr⟩ := (isRightExtremalBox_iff_mem_compTableauInf_last d
        (by rw [dropLastComp_length]; omega) b).mp hre
      have hr' : compTableauInf d ⟨c.length - 2, by rw [dropLastComp_length]; omega⟩ r =
          some b := by convert hr using 2; ext; dsimp; rw [dropLastComp_length]; omega
      obtain ⟨hr_le, _, _, hone⟩ := oneLine_prefixBox_iff_of_tall c h htall hr'
      let y := c.embedding last ⟨r, lt_of_le_of_lt hr_le htall⟩
      exact ⟨y, colOf_embedding c last _,
        (hone y).mpr ⟨colOf_embedding c last _, rowOf_embedding c last _⟩⟩
    · have heq :=
        oneLine_inj_right c hy1 ((oneLine_prefixComp_iff c (Nat.sub_le _ _) b b').mp hb')
      have hlt := colOf_prefixBox_lt c (Nat.sub_le _ _) b'
      rw [← heq, hycol] at hlt; dsimp [last] at hlt; omega
  exact ⟨hnostar, hiff, hiff.trans ⟨fun ⟨y, hy, h1⟩ ↦ ⟨y, hy, Or.inl h1⟩,
    fun ⟨y, hy, h1s⟩ ↦ ⟨y, hy, h1s.resolve_right (hnostar y hy)⟩⟩⟩
/-- When the rightmost column is strictly taller than `dropLastComp c`, no prefix box is
right-extremal in `c`. -/
theorem not_isRightExtremalBox_prefixBox_of_tall (c : Composition n) (h : 1 < c.length)
    (htall : maxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) <
      c.blocksFun ⟨c.length - 1, Nat.sub_lt (Nat.lt_trans zero_lt_one h) zero_lt_one⟩)
    (b : Fin (c.sizeUpTo (c.length - 1))) :
    ¬ IsRightExtremalBox c (prefixBox c (c.length - 1) (Nat.sub_le _ _) b) := fun hre ↦
  let ⟨y, _, hy1⟩ := (rightExtremalBox_dropLast_iff_joined_lastCol c h htall b).2.1.mp
    (isRightExtremalBox_dropLast_of_isRightExtremalBox c (Nat.lt_trans zero_lt_one h) hre)
  hre ⟨y, hy1⟩
/-- Witness that prefix restriction fails to admit a converse when the last column is taller. -/
theorem exists_isRightExtremalBox_dropLast_not_isRightExtremalBox (c : Composition n)
    (h : 1 < c.length) (htall : maxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) <
      c.blocksFun ⟨c.length - 1, Nat.sub_lt (Nat.lt_trans zero_lt_one h) zero_lt_one⟩) :
    ∃ b : Fin (c.sizeUpTo (c.length - 1)),
      IsRightExtremalBox (dropLastComp c (Nat.lt_trans zero_lt_one h)) b ∧
      ¬ IsRightExtremalBox c (prefixBox c (c.length - 1) (Nat.sub_le _ _) b) := by
  let d := dropLastComp c (Nat.lt_trans zero_lt_one h)
  let b := d.embedding ⟨c.length - 2, by rw [dropLastComp_length]; omega⟩ ⟨0, d.one_le_blocksFun _⟩
  refine ⟨b, isRightExtremalBox_of_colOf_last d ?_,
    not_isRightExtremalBox_prefixBox_of_tall c h htall b⟩
  rw [colOf_embedding]; change c.length - 2 + 1 = d.length; rw [dropLastComp_length]; omega
lemma rightmostColGt_nonempty (c : Composition n) {r : ℕ} (hr : r < maxHeight c) :
    (Finset.univ.filter fun i : Fin c.length ↦ r < c.blocksFun i).Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hle : maxHeight c ≤ r := by
    rw [maxHeight_def, heightSet_def, Finset.sup_image]; refine Finset.sup_le fun i _ ↦ ?_
    by_contra hlt
    have hmem : i ∈ Finset.univ.filter fun k : Fin c.length ↦ r < c.blocksFun k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_le.mp hlt⟩
    rw [hempty] at hmem; exact absurd hmem (Finset.notMem_empty i)
  omega
/-- The rightmost column $C^{r+1}$ of `c` of height $> r$ (for `r < maxHeight c`). -/
def rightmostColGt (c : Composition n) {r : ℕ} (hr : r < maxHeight c) : Fin c.length :=
  (Finset.univ.filter fun i : Fin c.length ↦ r < c.blocksFun i).max'
    (rightmostColGt_nonempty c hr)
lemma rightmostColGt_def (c : Composition n) {r : ℕ} (hr : r < maxHeight c) :
    rightmostColGt c hr = (Finset.univ.filter fun i : Fin c.length ↦ r < c.blocksFun i).max'
      (rightmostColGt_nonempty c hr) := rfl
lemma lt_blocksFun_rightmostColGt (c : Composition n) {r : ℕ} (hr : r < maxHeight c) :
    r < c.blocksFun (rightmostColGt c hr) :=
  (Finset.mem_filter.mp (Finset.max'_mem _ (rightmostColGt_nonempty c hr))).2
lemma blocksFun_le_of_rightmostColGt_lt (c : Composition n) {r : ℕ} (hr : r < maxHeight c)
    {j : Fin c.length} (hj : rightmostColGt c hr < j) : c.blocksFun j ≤ r := by_contra fun hgt ↦ by
  rw [rightmostColGt_def] at hj
  exact absurd (Finset.le_max' (Finset.univ.filter fun i : Fin c.length ↦ r < c.blocksFun i) j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hgt⟩)) (not_le.mpr hj)
lemma rightMaxHeightAfter_rightmostColGt_le (c : Composition n) {r : ℕ} (hr : r < maxHeight c) :
    rightMaxHeightAfter c (rightmostColGt c hr) ≤ r :=
  rightMaxHeightAfter_def c _ ▸ Finset.sup_le fun _ hj ↦
    blocksFun_le_of_rightmostColGt_lt c hr (Finset.mem_filter.mp hj).2
lemma isRightExtremalCol_rightmostColGt (c : Composition n) {r : ℕ} (hr : r < maxHeight c) :
    IsRightExtremalCol c (rightmostColGt c hr) :=
  (rightMaxHeightAfter_lt_iff_isRightExtremalCol c _).mp (lt_of_le_of_lt
    (rightMaxHeightAfter_rightmostColGt_le c hr) (lt_blocksFun_rightmostColGt c hr))
/-- Decidability of `HasNoRightAdjacent c`. -/
instance instDecidablePredHasNoRightAdjacent (c : Composition n) :
    DecidablePred (HasNoRightAdjacent c) := fun _ ↦ Fintype.decidableForallFintype
/-- For each `0`-indexed row `r < maxHeight c`, `rightmostColGt c hr` gives the unique box in
row `r` with no right-adjacent box. -/
theorem existsUnique_hasNoRightAdjacent_of_lt_maxHeight (c : Composition n) {r : ℕ}
    (hr : r < maxHeight c) : ∃! b : Fin n, rowOf c b = r ∧ HasNoRightAdjacent c b := by
  let b0 := c.embedding (rightmostColGt c hr) ⟨r, lt_blocksFun_rightmostColGt c hr⟩
  have hb0 : rowOf c b0 = r ∧ HasNoRightAdjacent c b0 := ⟨rowOf_embedding c _ _, fun j hj ↦ by
    rw [colOf_embedding] at hj; rw [rowOf_embedding]
    exact blocksFun_le_of_rightmostColGt_lt c hr hj⟩
  refine ⟨b0, hb0, fun b ⟨hrow, hno⟩ ↦ ?_⟩
  rcases lt_trichotomy (colOf c b) (colOf c b0) with hlt | heq | hgt
  · have := hno (colOf c b0) hlt; have := rowOf_lt_blocksFun c b0; omega
  · exact eq_of_colOf_eq_of_rowOf_eq c heq (hrow.trans hb0.1.symm)
  · have := hb0.2 (colOf c b) hgt; have := rowOf_lt_blocksFun c b; omega
/-- Across any composition `c`, there are `maxHeight c` boxes with no right-adjacent box. -/
theorem card_hasNoRightAdjacent (c : Composition n) :
    (Finset.univ.filter (HasNoRightAdjacent c)).card = maxHeight c := by
  rw [← Finset.card_range (maxHeight c)]
  refine Finset.card_bij (fun b _ ↦ rowOf c b) (fun b _ ↦ Finset.mem_range.mpr
    (lt_of_lt_of_le (rowOf_lt_blocksFun c b) (blocksFun_le_maxHeight c (colOf c b))))
    (fun b₁ hb₁ b₂ hb₂ hrow ↦ ?_) (fun r hr ↦ ?_)
  · obtain ⟨_, _, huniq⟩ := existsUnique_hasNoRightAdjacent_of_lt_maxHeight c
      (lt_of_lt_of_le (rowOf_lt_blocksFun c b₁) (blocksFun_le_maxHeight c (colOf c b₁)))
    exact (huniq b₁ ⟨rfl, (Finset.mem_filter.mp hb₁).2⟩).trans
      (huniq b₂ ⟨hrow.symm, (Finset.mem_filter.mp hb₂).2⟩).symm
  · obtain ⟨b, ⟨hrow, hno⟩, _⟩ :=
      existsUnique_hasNoRightAdjacent_of_lt_maxHeight c (Finset.mem_range.mp hr)
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hno⟩, hrow⟩
/-- When all columns of `c` have distinct heights, no column admits a left neighbour. -/
theorem not_hasLeftNeighbour_of_injective_blocksFun (c : Composition n)
    (hinj : Function.Injective c.blocksFun) (j : Fin c.length) : ¬ HasLeftNeighbour c j :=
  fun ⟨_, hilt, hbi⟩ ↦ ne_of_lt hilt (hinj hbi)
/-- When all columns of `c` have distinct heights, there are no $\ast$-lines. -/
theorem not_starLine_of_injective_blocksFun (c : Composition n)
    (hinj : Function.Injective c.blocksFun) (a b : Fin n) : ¬ starLine c a b :=
  fun ⟨s, _, _⟩ ↦ not_hasLeftNeighbour_of_injective_blocksFun c hinj s.1 s.2
private lemma compTableauInf_eq_some_iff_of_no_leftNeighbour (c : Composition n)
    (hno : ∀ j : Fin c.length, ¬ HasLeftNeighbour c j) (j : Fin c.length) (r : ℕ) (b : Fin n) :
    compTableauInf c j r = some b ↔ colOf c b ≤ j ∧ rowOf c b = r ∧
      ∀ m : Fin c.length, colOf c b < m → m ≤ j → c.blocksFun m ≤ r := by
  rcases j with ⟨k, hk⟩; induction k with
  | zero =>
    rw [compTableauInf_zero_col, boxAt_eq_some_iff]
    exact ⟨fun ⟨hc, hr⟩ ↦ ⟨le_of_eq hc, hr, fun m hm₁ hm₂ ↦
        absurd (lt_of_lt_of_le (hc ▸ hm₁) hm₂) (lt_irrefl _)⟩,
      fun ⟨hc, hr, _⟩ ↦ ⟨Fin.ext (Nat.eq_zero_of_le_zero hc), hr⟩⟩
  | succ k ih =>
    rw [compTableauInf_succ_col]; have hnln := hno ⟨k + 1, hk⟩
    by_cases hlt : r < c.blocksFun ⟨k + 1, hk⟩
    · simp only [hlt, ↓reduceIte, boxAt_eq_some_iff]
      refine ⟨fun ⟨hc, hr⟩ ↦ ⟨le_of_eq hc, hr, fun m hm₁ hm₂ ↦
        absurd (lt_of_lt_of_le (hc ▸ hm₁) hm₂) (lt_irrefl _)⟩, fun ⟨hc, hr, hmid⟩ ↦ ?_⟩
      exact ⟨by_contra fun hne ↦ absurd (hmid ⟨k + 1, hk⟩ (lt_of_le_of_ne hc hne) le_rfl)
        (not_le.mpr hlt), hr⟩
    · have hle : c.blocksFun ⟨k + 1, hk⟩ ≤ r := not_lt.mp hlt
      have hcoll : (if r = c.blocksFun ⟨k + 1, hk⟩ then
          if HasLeftNeighbour c ⟨k + 1, hk⟩ then
            compTableauInf c ⟨k, Nat.lt_of_succ_lt hk⟩ (c.blocksFun ⟨k + 1, hk⟩ - 1)
          else compTableauInf c ⟨k, Nat.lt_of_succ_lt hk⟩ (c.blocksFun ⟨k + 1, hk⟩)
        else compTableauInf c ⟨k, Nat.lt_of_succ_lt hk⟩ r) =
          compTableauInf c ⟨k, Nat.lt_of_succ_lt hk⟩ r := by
        by_cases heq : r = c.blocksFun ⟨k + 1, hk⟩ <;> simp only [heq, hnln, ↓reduceIte]
      simp only [hlt, ↓reduceIte, hcoll, ih (Nat.lt_of_succ_lt hk)]
      refine ⟨fun ⟨hc, hr, hmid⟩ ↦ ⟨le_trans hc (by simp [Fin.le_def]), hr, fun m hm₁ hm₂ ↦
          (eq_or_lt_of_le hm₂).elim (fun h ↦ h ▸ hle)
            (fun hm_lt ↦ hmid m hm₁ (Fin.le_def.mpr (Nat.le_of_lt_succ hm_lt)))⟩,
        fun ⟨hc, hr, hmid⟩ ↦ ⟨?_, hr, fun m hm₁ hm₂ ↦
          hmid m hm₁ (le_trans hm₂ (by simp [Fin.le_def]))⟩⟩
      have hne : (colOf c b).val ≠ k + 1 := fun hv ↦ by
        have hrb := rowOf_lt_blocksFun c b
        rw [(Fin.ext hv : colOf c b = ⟨k + 1, hk⟩), hr] at hrb; omega
      have hle' : (colOf c b).val ≤ k + 1 := hc
      exact Fin.le_def.mpr (Nat.le_of_lt_succ (lt_of_le_of_ne hle' hne))
/-- When all columns of `c` have distinct heights, the $1$-lines are precisely the right-going
horizontal lines joining adjacent boxes. -/
theorem oneLine_iff_areAdjacent_of_injective_blocksFun (c : Composition n)
    (hinj : Function.Injective c.blocksFun) (a b : Fin n) :
    oneLine c a b ↔ AreAdjacent c a b ∧ colOf c a < colOf c b := by
  have hno := not_hasLeftNeighbour_of_injective_blocksFun c hinj
  have hfina := (compTableauInf_eq_some_iff_of_no_leftNeighbour c hno
    (finColOf c a) (finRowOf c a) a).mp (compTableauInf_finColOf_finRowOf c a)
  refine ⟨fun h1 ↦ ?_, fun ⟨hadj, hlt_ab⟩ ↦ ?_⟩
  · obtain ⟨hj, hcolb, hcases⟩ := (oneLine_iff_coords c a b).mp h1
    let j' : Fin c.length := ⟨(finColOf c a).val + 1, hj⟩
    have hj'_gt : finRowOf c a < c.blocksFun j' := by_contra fun hle ↦
      compTableauInf_ne_some_of_finColOf_lt (by simp [j', Fin.lt_def]) _
        ((compTableauInf_eq_some_iff_of_no_leftNeighbour c hno j' (finRowOf c a) a).mpr
          ⟨le_trans hfina.1 (by simp [j', Fin.le_def]), hfina.2.1, fun m hm₁ hm₂ ↦
            (eq_or_lt_of_le hm₂).elim (fun h ↦ h ▸ not_lt.mp hle)
              (fun hm_lt ↦ hfina.2.2 m hm₁ (Fin.le_def.mpr (Nat.le_of_lt_succ hm_lt)))⟩)
    rcases hcases with ⟨heq, _⟩ | ⟨_, hrowb⟩
    · exact absurd heq (ne_of_gt hj'_gt)
    · have hca_lt : colOf c a < colOf c b := lt_of_le_of_lt hfina.1 (hcolb ▸ by simp [Fin.lt_def])
      refine ⟨⟨hfina.2.1.trans hrowb.symm, Or.inl ⟨hca_lt, fun m hm₁ hm₂ ↦ ?_⟩⟩, hca_lt⟩
      have hm_le : m ≤ finColOf c a := Fin.le_def.mpr (by
        have h1 : m.val < (colOf c b).val := hm₂
        have h2 : (finColOf c a).val + 1 = (colOf c b).val := congrArg Fin.val hcolb.symm; omega)
      exact hfina.2.1 ▸ hfina.2.2 m hm₁ hm_le
  · rcases hadj with ⟨hrow_eq, ⟨_, hmid⟩ | ⟨hba, _⟩⟩
    · have hcb_pos : 0 < (colOf c b).val := lt_of_le_of_lt (Nat.zero_le _) hlt_ab
      let j : Fin c.length := ⟨(colOf c b).val - 1, by omega⟩
      have htab_j : compTableauInf c j (rowOf c a) = some a :=
        (compTableauInf_eq_some_iff_of_no_leftNeighbour c hno j (rowOf c a) a).mpr ⟨Fin.le_def.mpr
          (by dsimp [j]; have : (colOf c a).val < (colOf c b).val := hlt_ab; omega), rfl,
          fun m hm₁ hm₂ ↦ hmid m hm₁
            (Fin.lt_def.mpr (by have : m.val ≤ (colOf c b).val - 1 := hm₂; omega))⟩
      have hfc_lt : finColOf c a < colOf c b := by_contra fun hge ↦ by
        obtain ⟨r', _, _, hr'⟩ := compTableauInf_lt_finColOf c (le_of_lt hlt_ab) (not_lt.mp hge)
        obtain ⟨_, hr_eq, hmid'⟩ :=
          (compTableauInf_eq_some_iff_of_no_leftNeighbour c hno (colOf c b) r' a).mp hr'
        have := hmid' (colOf c b) hlt_ab le_rfl; have := rowOf_lt_blocksFun c b; omega
      have hfc_eq : finColOf c a = j := Fin.ext (by
        have h1 : j.val ≤ (finColOf c a).val := le_finColOf_of_compTableauInf_eq_some htab_j
        have h2 : (finColOf c a).val < (colOf c b).val := hfc_lt; dsimp [j] at h1 ⊢; omega)
      have hj_lt : (finColOf c a).val + 1 < c.length := by
        rw [hfc_eq]; dsimp [j]; have := (colOf c b).isLt; omega
      have hj'_eq : (⟨(finColOf c a).val + 1, hj_lt⟩ : Fin c.length) = colOf c b := Fin.ext
        (by change (finColOf c a).val + 1 = (colOf c b).val; rw [hfc_eq]; dsimp [j]; omega)
      exact (oneLine_iff_coords c a b).mpr ⟨hj_lt, hj'_eq.symm, Or.inr
        ⟨by rw [hj'_eq, ← hfina.2.1, hrow_eq]; exact ne_of_gt (rowOf_lt_blocksFun c b),
          hrow_eq.symm.trans hfina.2.1⟩⟩
    · exact absurd (lt_trans hlt_ab hba) (lt_irrefl _)
/-- When all columns of `c` have distinct heights, a box is right-extremal iff it lies at or
below `rightMaxHeightAfter` of its column, equivalently iff it has no right-adjacent box. -/
theorem isRightExtremalBox_iff_of_injective_blocksFun (c : Composition n)
    (hinj : Function.Injective c.blocksFun) (b : Fin n) :
    (IsRightExtremalBox c b ↔ rightMaxHeightAfter c (colOf c b) ≤ rowOf c b) ∧
    (IsRightExtremalBox c b ↔ HasNoRightAdjacent c b) := by
  have hno := not_hasLeftNeighbour_of_injective_blocksFun c hinj
  have hiff : IsRightExtremalBox c b ↔ HasNoRightAdjacent c b := by
    rw [isRightExtremalBox_iff_mem_compTableauInf_last c (colOf c b).pos b]
    refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun hnr ↦ ⟨rowOf c b, ?_⟩⟩
    · obtain ⟨_, hrow, hmid⟩ := (compTableauInf_eq_some_iff_of_no_leftNeighbour c hno
        ⟨c.length - 1, Nat.sub_lt (colOf c b).pos zero_lt_one⟩ r b).mp hr
      exact fun m hm ↦ hrow ▸ hmid m hm (Fin.le_def.mpr (by dsimp; have := m.isLt; omega))
    · exact (compTableauInf_eq_some_iff_of_no_leftNeighbour c hno
        ⟨c.length - 1, Nat.sub_lt (colOf c b).pos zero_lt_one⟩ (rowOf c b) b).mpr
        ⟨Fin.le_def.mpr (by dsimp; have := (colOf c b).isLt; omega), rfl, fun m hm _ ↦ hnr m hm⟩
  exact ⟨hiff.trans (hasNoRightAdjacent_iff_rightMaxHeightAfter_le c b), hiff⟩
/-- When columns of `c` have distinct heights, there are `maxHeight c` right-extremal boxes. -/
theorem card_isRightExtremalBox_of_injective_blocksFun (c : Composition n)
    (hinj : Function.Injective c.blocksFun) :
    (Finset.univ.filter (IsRightExtremalBox c)).card = maxHeight c := by
  have hset : Finset.univ.filter (IsRightExtremalBox c) =
      Finset.univ.filter (HasNoRightAdjacent c) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      (isRightExtremalBox_iff_of_injective_blocksFun c hinj b).2]
  rw [hset, card_hasNoRightAdjacent]
private lemma compMap_eq_some_iff_hasNoRightAdjacent_aux (c : Composition n) {m : ℕ} (hm0 : 0 < m)
    (hm : m ≤ c.length) (hinj : Function.Injective (prefixComp c m hm).blocksFun) (r : ℕ)
    (b : Fin (c.sizeUpTo m)) : compMap c hm0 hm r = some b ↔
      rowOf (prefixComp c m hm) b = r ∧ HasNoRightAdjacent (prefixComp c m hm) b := by
  let d := prefixComp c m hm; have hno := not_hasLeftNeighbour_of_injective_blocksFun d hinj
  rw [compMap_def]; change compTableauInf d ⟨m - 1, _⟩ r = some b ↔ _
  rw [compTableauInf_eq_some_iff_of_no_leftNeighbour d hno]
  have hdl : d.length = m := prefixComp_length c m hm
  exact ⟨fun ⟨_, hr, hmid⟩ ↦ ⟨hr, fun k hk ↦ hr ▸ hmid k hk
      (Fin.le_def.mpr (by dsimp; have hklt : k.val < d.length := k.isLt; omega))⟩,
    fun ⟨hr, hnr⟩ ↦ ⟨Fin.le_def.mpr (by
        dsimp; have hblt : (colOf d b).val < d.length := (colOf d b).isLt; omega), hr,
      fun k hk _ ↦ hr ▸ hnr k hk⟩⟩
/-- When columns of `c` have distinct heights, `compMap` at `r` selects the unique box in row
`r` with no right-adjacent box. -/
theorem compMap_eq_some_iff_hasNoRightAdjacent_of_injective (c : Composition n)
    (h0 : 0 < c.length) (hinj : Function.Injective c.blocksFun) (r : ℕ)
    (b : Fin (c.sizeUpTo c.length)) : compMap c h0 le_rfl r = some b ↔
      rowOf c (prefixBox c c.length le_rfl b) = r ∧
        HasNoRightAdjacent c (prefixBox c c.length le_rfl b) := by
  have hinj' : Function.Injective (prefixComp c c.length le_rfl).blocksFun := fun i₁ i₂ h ↦ by
    rw [prefixComp_blocksFun, prefixComp_blocksFun] at h; exact Fin.ext (Fin.mk.inj (hinj h))
  have haux := compMap_eq_some_iff_hasNoRightAdjacent_aux c h0 le_rfl hinj' r b
  have hnr : HasNoRightAdjacent (prefixComp c c.length le_rfl) b ↔
      HasNoRightAdjacent c (prefixBox c c.length le_rfl b) := by
    refine ⟨fun hn m hm ↦ ?_, fun hn m hm ↦ ?_⟩
    · have hm' : colOf (prefixComp c c.length le_rfl) b <
          ⟨m.val, (prefixComp_length c c.length le_rfl).symm ▸ m.isLt⟩ := by
        have h1 : (colOf c (prefixBox c c.length le_rfl b)).val < m.val := hm
        rw [colOf_prefixBox] at h1; exact h1
      simpa [prefixComp_blocksFun, rowOf_prefixBox] using hn _ hm'
    · have hml : m.val < c.length := lt_of_lt_of_eq m.isLt (prefixComp_length c c.length le_rfl)
      have hm' : colOf c (prefixBox c c.length le_rfl b) < ⟨m.val, hml⟩ := by
        rw [colOf_prefixBox]; exact hm
      simpa [prefixComp_blocksFun, rowOf_prefixBox] using hn ⟨m.val, hml⟩ hm'
  simpa only [rowOf_prefixBox] using haux.trans (and_congr Iff.rfl hnr)
/-- When columns of `dropLastComp c` have distinct heights, `compMap` on `c.length - 1` columns
selects the unique box in row `r` with no right-adjacent box in `dropLastComp c`. -/
theorem compMap_dropLast_eq_some_iff_hasNoRightAdjacent_of_injective (c : Composition n)
    (h : 1 < c.length)
    (hinj : Function.Injective (dropLastComp c (Nat.lt_trans zero_lt_one h)).blocksFun) (r : ℕ)
    (b : Fin (c.sizeUpTo (c.length - 1))) :
    compMap c (by omega : 0 < c.length - 1) (Nat.sub_le _ _) r = some b ↔
      rowOf (dropLastComp c (Nat.lt_trans zero_lt_one h)) b = r ∧
        HasNoRightAdjacent (dropLastComp c (Nat.lt_trans zero_lt_one h)) b :=
  compMap_eq_some_iff_hasNoRightAdjacent_aux c (by omega) (Nat.sub_le _ _) hinj r b
end ExtremalAndDistinctHeights

/-! ### Staircase Profiles, Propagation of $b(\mathscr{S})$, and Recovery in $\mathscr{T}'$ -/

section StaircaseProfiles
variable {n : ℕ}
/-- Upper column bound $i'_{d+1}$ for the profile of a maximal column staircase: minimum index of
a column after `cols ⟨d - u, _⟩` of height `≥ d`, or `c.length` if none exists. -/
def staircaseRightBound (c : Composition n) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (_hS : IsColumnStaircase c u d cols) : ℕ :=
  let S := Finset.univ.filter fun m : Fin c.length ↦
    cols ⟨d - u, Nat.lt_succ_self _⟩ < m ∧ d ≤ c.blocksFun m
  if h : S.Nonempty then (S.min' h).val else c.length
lemma staircaseRightBound_def (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    staircaseRightBound c hS =
      let S := Finset.univ.filter fun m : Fin c.length ↦
        cols ⟨d - u, Nat.lt_succ_self _⟩ < m ∧ d ≤ c.blocksFun m
      if h : S.Nonempty then (S.min' h).val else c.length := rfl
lemma lt_staircaseRightBound (c : Composition n) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (hS : IsColumnStaircase c u d cols) :
    (cols ⟨d - u, Nat.lt_succ_self _⟩).val < staircaseRightBound c hS := by
  rw [staircaseRightBound_def]; dsimp only; split_ifs with h
  exacts [(Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1,
    (cols ⟨d - u, Nat.lt_succ_self _⟩).isLt]
lemma staircaseRightBound_le_length (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    staircaseRightBound c hS ≤ c.length := by
  rw [staircaseRightBound_def]; dsimp only; split_ifs with h
  exacts [le_of_lt (Finset.min'_mem _ h |> fun _ ↦ (_ : Fin c.length).isLt), le_rfl]
lemma blocksFun_lt_of_lt_staircaseRightBound (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    {m : Fin c.length} (hm₁ : cols ⟨d - u, Nat.lt_succ_self _⟩ < m)
    (hm₂ : m.val < staircaseRightBound c hS) : c.blocksFun m < d := by_contra fun hge ↦ by
  rw [staircaseRightBound_def] at hm₂; dsimp only at hm₂
  have hmem : m ∈ Finset.univ.filter fun k : Fin c.length ↦
      cols ⟨d - u, Nat.lt_succ_self _⟩ < k ∧ d ≤ c.blocksFun k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm₁, not_lt.mp hge⟩
  have hne : (Finset.univ.filter fun k : Fin c.length ↦
      cols ⟨d - u, Nat.lt_succ_self _⟩ < k ∧ d ≤ c.blocksFun k).Nonempty := ⟨m, hmem⟩
  simp only [hne, ↓reduceDIte] at hm₂; exact absurd (Finset.min'_le _ m hmem) (not_le.mpr hm₂)
lemma staircaseRightBound_eq_length_iff (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    staircaseRightBound c hS = c.length ↔ IsRightExtremalStaircase c u d cols := by
  rw [staircaseRightBound_def, isRightExtremalStaircase_iff]; dsimp only; split_ifs with h
  · obtain ⟨_, hgt, hge⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h)
    exact ⟨fun heq ↦ absurd heq (ne_of_lt (_ : Fin c.length).isLt),
      fun ⟨_, hre⟩ ↦ absurd (hre _ hgt) (not_lt.mpr hge)⟩
  · exact ⟨fun _ ↦ ⟨hS, fun j hj ↦ by_contra fun hge ↦
      h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, not_lt.mp hge⟩⟩⟩, fun _ ↦ rfl⟩
private lemma le_blocksFun_staircaseRightBound (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (hlt : staircaseRightBound c hS < c.length) :
    d ≤ c.blocksFun ⟨staircaseRightBound c hS, hlt⟩ := by
  let S := Finset.univ.filter fun m : Fin c.length ↦
    cols ⟨d - u, Nat.lt_succ_self _⟩ < m ∧ d ≤ c.blocksFun m
  have hval := hlt; rw [staircaseRightBound_def] at hval
  change (if h : S.Nonempty then (S.min' h).val else _) < _ at hval; by_cases h : S.Nonempty
  · have hmem := (Finset.mem_filter.mp (Finset.min'_mem S h)).2.2
    have heq : (⟨staircaseRightBound c hS, hlt⟩ : Fin c.length) = S.min' h := Fin.ext (by
      change staircaseRightBound c hS = (S.min' h).val; rw [staircaseRightBound_def]; simp [S, h])
    rwa [heq]
  · simp only [h, ↓reduceDIte, lt_irrefl] at hval
/-- The profile sequence $i'_{u-1} < i'_u < \dots < i'_d < i'_{d+1}$ of a column staircase. -/
def staircaseProfile (c : Composition n) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (hS : IsColumnStaircase c u d cols) (idx : Fin (d - u + 3)) : ℕ :=
  if idx.val = 0 then (staircaseLeftCol c hS).val
  else if h : idx.val - 1 < d - u + 1 then (cols ⟨idx.val - 1, h⟩).val
  else staircaseRightBound c hS
lemma staircaseProfile_def (c : Composition n) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (hS : IsColumnStaircase c u d cols) (idx : Fin (d - u + 3)) : staircaseProfile c hS idx =
      if idx.val = 0 then (staircaseLeftCol c hS).val
      else if h : idx.val - 1 < d - u + 1 then (cols ⟨idx.val - 1, h⟩).val
      else staircaseRightBound c hS := rfl
@[simp] lemma staircaseProfile_zero (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    staircaseProfile c hS 0 = (staircaseLeftCol c hS).val := rfl
@[simp] lemma staircaseProfile_succ (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (t : Fin (d - u + 1)) : staircaseProfile c hS ⟨t.val + 1, by omega⟩ = (cols t).val := by
  simp [staircaseProfile_def, t.isLt]
@[simp] lemma staircaseProfile_last (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    staircaseProfile c hS ⟨d - u + 2, by omega⟩ = staircaseRightBound c hS := by
  simp [staircaseProfile_def]
lemma strictMono_staircaseProfile (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    StrictMono (staircaseProfile c hS) := by
  have step : ∀ k : Fin (d - u + 2), staircaseProfile c hS ⟨k.val, by omega⟩ <
      staircaseProfile c hS ⟨k.val + 1, by omega⟩ := fun k ↦ by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · change (staircaseLeftCol c hS).val <
        staircaseProfile c hS ⟨(0 : Fin (d - u + 1)).val + 1, by omega⟩
      rw [staircaseProfile_succ]; exact staircaseLeftCol_lt c hS
    · by_cases hk' : k'.val + 1 < d - u + 1
      · let t₁ : Fin (d - u + 1) := ⟨k'.val, by omega⟩
        let t₂ : Fin (d - u + 1) := ⟨k'.val + 1, hk'⟩
        rw [show (⟨(k'.succ).val, _⟩ : Fin (d - u + 3)) = ⟨t₁.val + 1, by omega⟩ from rfl,
          show (⟨(k'.succ).val + 1, _⟩ : Fin (d - u + 3)) = ⟨t₂.val + 1, by omega⟩ from rfl,
          staircaseProfile_succ, staircaseProfile_succ]
        exact hS.2.2.1 (Fin.lt_def.mpr (by dsimp [t₁, t₂]; omega))
      · let t₁ : Fin (d - u + 1) := ⟨d - u, Nat.lt_succ_self _⟩
        have ht1 : k'.val = d - u := by have := k'.isLt; omega
        rw [show (⟨(k'.succ).val, _⟩ : Fin (d - u + 3)) = ⟨t₁.val + 1, by omega⟩ from
            Fin.ext (by simp [t₁, ht1]),
          show (⟨(k'.succ).val + 1, _⟩ : Fin (d - u + 3)) = ⟨d - u + 2, by omega⟩ from
            Fin.ext (by simp [ht1]), staircaseProfile_succ, staircaseProfile_last]
        exact lt_staircaseRightBound c hS
  let g : ℕ → ℕ := fun m ↦ if hm : m < d - u + 3 then staircaseProfile c hS ⟨m, hm⟩ else m + n
  have hg : StrictMono g := strictMono_nat_of_lt_succ fun m ↦ by
    by_cases hm : m + 1 < d - u + 3
    · simp only [g, Nat.lt_trans (Nat.lt_succ_self m) hm, ↓reduceDIte, hm]
      exact step ⟨m, by omega⟩
    · simp only [g, show ¬ m + 1 < d - u + 3 from hm, ↓reduceDIte]; split_ifs with hm0
      · have hle : staircaseProfile c hS ⟨m, hm0⟩ ≤ c.length := by
          rw [show (⟨m, hm0⟩ : Fin (d - u + 3)) = ⟨d - u + 2, by omega⟩ from
            Fin.ext (by dsimp; omega), staircaseProfile_last]
          exact staircaseRightBound_le_length c hS
        have := c.length_le; omega
      · omega
  intro a b hab; simpa only [g, a.isLt, b.isLt, ↓reduceDIte] using hg (show a.val < b.val from hab)
/-- The profile staircase of coordinates `(j, r)` traced out by a maximal column staircase. -/
def profileStaircaseBoxes (c : Composition n) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (hS : IsColumnStaircase c u d cols) : Finset (Fin c.length × ℕ) :=
  (Finset.univ : Finset (Fin (d - u + 2))).biUnion fun idx ↦
    (Finset.univ.filter fun j : Fin c.length ↦
      staircaseProfile c hS ⟨idx.val, by omega⟩ ≤ j.val ∧
        j.val < staircaseProfile c hS ⟨idx.val + 1, by omega⟩).image fun j ↦ (j, u - 1 + idx.val)
@[simp] lemma mem_profileStaircaseBoxes_iff (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (jr : Fin c.length × ℕ) : jr ∈ profileStaircaseBoxes c hS ↔
      ∃ idx : Fin (d - u + 2), jr.2 = u - 1 + idx.val ∧
        staircaseProfile c hS ⟨idx.val, by omega⟩ ≤ jr.1.val ∧
        jr.1.val < staircaseProfile c hS ⟨idx.val + 1, by omega⟩ := by
  rcases jr with ⟨j, r⟩
  simp only [profileStaircaseBoxes, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  exact ⟨fun ⟨idx, j', ⟨h₁, h₂⟩, hj, hr⟩ ↦ ⟨idx, hr.symm, hj ▸ h₁, hj ▸ h₂⟩,
    fun ⟨idx, hr, h₁, h₂⟩ ↦ ⟨idx, j, ⟨h₁, h₂⟩, rfl, hr.symm⟩⟩
lemma compTableauInf_flat_propagate (c : Composition n) {j₀ j : Fin c.length} {r : ℕ} {b : Fin n}
    (hj₀ : compTableauInf c j₀ r = some b) (hle : j₀ ≤ j)
    (hmid : ∀ m : Fin c.length, j₀ < m → m ≤ j →
      c.blocksFun m ≤ r ∧ ¬ (c.blocksFun m = r ∧ HasLeftNeighbour c m)) :
    compTableauInf c j r = some b := by
  obtain ⟨k, hk⟩ : ∃ k, j.val = j₀.val + k := Nat.exists_eq_add_of_le hle
  induction k generalizing j with
  | zero => exact (Fin.ext (by omega) : j = j₀) ▸ hj₀
  | succ k ih =>
    have hj_eq : j = ⟨j₀.val + k + 1, by omega⟩ := Fin.ext (by omega)
    have hprev := ih (j := ⟨j₀.val + k, by omega⟩) (by simp [Fin.le_def]) (fun m hm₁ hm₂ ↦
      hmid m hm₁ (Fin.le_def.mpr (by have : m.val ≤ j₀.val + k := hm₂; omega))) rfl
    obtain ⟨hm_le, hm_not⟩ := hmid j (Fin.lt_def.mpr (by omega)) le_rfl
    rw [hj_eq] at hm_le hm_not ⊢; rw [compTableauInf_succ_col]
    split_ifs with h1 h2 h3; exacts [by omega, absurd ⟨h2.symm, h3⟩ hm_not, h2 ▸ hprev, hprev]
private lemma not_blocksFun_eq_pred_and_hasLeftNeighbour_between_staircaseLeftCol
    (c : Composition n) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (hS : IsColumnStaircase c u d cols) {m : Fin c.length}
    (hm₁ : staircaseLeftCol c hS < m) (hm₂ : m < cols ⟨0, Nat.zero_lt_succ _⟩) :
    ¬ (c.blocksFun m = u - 1 ∧ HasLeftNeighbour c m) := by
  rintro ⟨hbm, hlnm⟩; have hu2 : 2 ≤ u := by have := c.one_le_blocksFun m; omega
  let S := Finset.univ.filter fun i' : Fin c.length ↦
    staircaseLeftCol c hS < i' ∧ i' < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
      c.blocksFun i' = u - 1 ∧ HasLeftNeighbour c i'
  have hne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm₁, hm₂, hbm, hlnm⟩⟩
  obtain ⟨hi'1, hi'2, hi'b, hi'ln⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
  refine hS.2.2.2.2.2.1 hu2 ⟨S.max' hne, hi'2, hi'b, hi'ln, fun k hk₁ hk₂ ↦ by_contra fun hge ↦ ?_⟩
  have hkb : c.blocksFun k = u - 1 := by
    have := blocksFun_lt_of_between_staircaseLeftCol c hS (lt_trans hi'1 hk₁) hk₂; omega
  exact absurd (Finset.le_max' S k (Finset.mem_filter.mpr
    ⟨Finset.mem_univ k, lt_trans hi'1 hk₁, hk₂, hkb, ⟨S.max' hne, hk₁, hi'b.trans hkb.symm⟩⟩))
    (not_le.mpr hk₁)
private lemma compTableauInf_staircaseLeftBox_of_idx (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    ∀ (k : ℕ) (hk : k < d - u + 2) (j : Fin c.length),
      staircaseProfile c hS ⟨k, by omega⟩ ≤ j.val →
      j.val < staircaseProfile c hS ⟨k + 1, by omega⟩ →
      compTableauInf c j (u - 1 + k) = some (staircaseLeftBox c hS)
  | 0, _, j, hj₁, hj₂ => by
    simp only [Fin.zero_eta, staircaseProfile_zero] at hj₁
    rw [show (⟨0 + 1, _⟩ : Fin (d - u + 3)) = ⟨(0 : Fin (d - u + 1)).val + 1, by omega⟩ from
      Fin.ext rfl, staircaseProfile_succ] at hj₂; rw [Nat.add_zero]
    obtain ⟨hc, hr⟩ := staircaseLeftBox_coords c hS
    refine compTableauInf_flat_propagate c (hc ▸ hr ▸ compTableauInf_colOf_rowOf c _) hj₁
      fun m hm₁ hm₂ ↦ ?_
    have hm_lt : m < cols ⟨0, Nat.zero_lt_succ _⟩ := Fin.lt_def.mpr (lt_of_le_of_lt hm₂ hj₂)
    exact ⟨Nat.le_sub_one_of_lt (blocksFun_lt_of_between_staircaseLeftCol c hS hm₁ hm_lt),
      not_blocksFun_eq_pred_and_hasLeftNeighbour_between_staircaseLeftCol c hS hm₁ hm_lt⟩
  | t + 1, hk, j, hj₁, hj₂ => by
    have hu := hS.1; have hud := hS.2.1; let tfin : Fin (d - u + 1) := ⟨t, by omega⟩
    have hsucc : (⟨t + 1, by omega⟩ : Fin (d - u + 3)) = ⟨tfin.val + 1, by omega⟩ := Fin.ext rfl
    rw [hsucc, staircaseProfile_succ] at hj₁
    have hprof_lt : staircaseProfile c hS ⟨t, by omega⟩ < (cols tfin).val := by
      simpa only [staircaseProfile_succ] using strictMono_staircaseProfile c hS
        (show (⟨t, by omega⟩ : Fin (d - u + 3)) < ⟨tfin.val + 1, by omega⟩ from
          Fin.lt_def.mpr (by dsimp [tfin]; omega))
    have hprev := compTableauInf_staircaseLeftBox_of_idx c hS t (by omega)
      ⟨(cols tfin).val - 1, by omega⟩ (by dsimp; omega)
      (by rw [hsucc, staircaseProfile_succ]; dsimp; omega)
    have h_at_ct : compTableauInf c (cols tfin) (u + t) = some (staircaseLeftBox c hS) := by
      have hct_eq : cols tfin = ⟨(cols tfin).val - 1 + 1, by omega⟩ :=
        Fin.ext (by change (cols tfin).val = (cols tfin).val - 1 + 1; omega)
      obtain ⟨hblk, hln⟩ := hS.2.2.2.1 tfin; conv_lhs => rw [hct_eq]; rw [compTableauInf_succ_col]
      simpa only [← hct_eq, hblk, show u + tfin.val = u + t from rfl, lt_irrefl, hln, ↓reduceIte,
        show u + t - 1 = u - 1 + t by omega] using hprev
    rw [show u - 1 + (t + 1) = u + t by omega]
    refine compTableauInf_flat_propagate c h_at_ct hj₁ fun m hm₁ hm₂ ↦ ?_
    have hm_lt_ut : c.blocksFun m < u + t := by
      by_cases ht_lt : t < d - u
      · rw [staircaseProfile_succ c hS ⟨t + 1, by omega⟩] at hj₂
        exact hS.2.2.2.2.1 ⟨t, ht_lt⟩ m hm₁ (Fin.lt_def.mpr (lt_of_le_of_lt hm₂ hj₂))
      · rw [show (⟨t + 1 + 1, _⟩ : Fin (d - u + 3)) = ⟨d - u + 2, by omega⟩ from
          Fin.ext (by dsimp; omega), staircaseProfile_last] at hj₂
        have hm₁' : cols ⟨d - u, Nat.lt_succ_self _⟩ < m := by
          rwa [show (⟨d - u, Nat.lt_succ_self _⟩ : Fin (d - u + 1)) = tfin from
            Fin.ext (by dsimp [tfin]; omega)]
        have := blocksFun_lt_of_lt_staircaseRightBound c hS hm₁' (lt_of_le_of_lt hm₂ hj₂); omega
    exact ⟨le_of_lt hm_lt_ut, fun ⟨heq, _⟩ ↦ ne_of_lt hm_lt_ut heq⟩
/-- In column `staircaseRightBound c hS - 1`, row `d` holds `staircaseLeftBox c hS`. -/
lemma compTableauInf_staircaseRightBound_pred (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    compTableauInf c ⟨staircaseRightBound c hS - 1, by
      have := lt_staircaseRightBound c hS
      have := staircaseRightBound_le_length c hS; omega⟩ d = some (staircaseLeftBox c hS) := by
  have hlt := lt_staircaseRightBound c hS; have hu := hS.1; have hud := hS.2.1
  have h1 := compTableauInf_staircaseLeftBox_of_idx c hS (d - u + 1) (by omega)
    ⟨staircaseRightBound c hS - 1, by have := staircaseRightBound_le_length c hS; omega⟩
    (by rw [show (⟨d - u + 1, _⟩ : Fin (d - u + 3)) =
        ⟨(⟨d - u, Nat.lt_succ_self _⟩ : Fin (d - u + 1)).val + 1, by omega⟩ from Fin.ext rfl,
        staircaseProfile_succ]; dsimp; omega)
    (by rw [show (⟨d - u + 1 + 1, _⟩ : Fin (d - u + 3)) = ⟨d - u + 2, by omega⟩ from Fin.ext rfl,
        staircaseProfile_last]; dsimp; omega)
  rwa [show u - 1 + (d - u + 1) = d by omega] at h1
private lemma compTableauInf_staircaseRightBound_ne (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (hlt : staircaseRightBound c hS < c.length) (r : ℕ) :
    compTableauInf c ⟨staircaseRightBound c hS, hlt⟩ r ≠ some (staircaseLeftBox c hS) := by
  intro hr; have hrb_gt := lt_staircaseRightBound c hS
  let m₀ : Fin c.length := ⟨staircaseRightBound c hS, hlt⟩
  have hm₀_gt : cols ⟨d - u, Nat.lt_succ_self _⟩ < m₀ := Fin.lt_def.mpr hrb_gt
  have hprev := compTableauInf_staircaseRightBound_pred c hS
  have hm₀_eq : (⟨staircaseRightBound c hS - 1 + 1, by omega⟩ : Fin c.length) = m₀ :=
    Fin.ext (by change staircaseRightBound c hS - 1 + 1 = staircaseRightBound c hS; omega)
  rcases compTableauInf_step_row c (j := ⟨staircaseRightBound c hS - 1, by omega⟩) (by dsimp; omega)
      hprev (by simpa only [hm₀_eq] using hr) with ⟨_, hblk, hnln⟩ | ⟨_, hblk, hln⟩
  · rw [hm₀_eq] at hblk hnln
    have hbm₀ : c.blocksFun m₀ = d :=
      le_antisymm hblk (le_blocksFun_staircaseRightBound c hS hlt)
    exact hnln ⟨hbm₀, ⟨cols ⟨d - u, Nat.lt_succ_self _⟩, hm₀_gt, by
      have hlast_b := (hS.2.2.2.1 ⟨d - u, Nat.lt_succ_self _⟩).1
      dsimp at hlast_b; have := hS.2.1; omega⟩⟩
  · rw [hm₀_eq] at hblk hln
    exact hS.2.2.2.2.2.2 ⟨m₀, hm₀_gt, hblk, hln, fun m hm₁ hm₂ ↦
      blocksFun_lt_of_lt_staircaseRightBound c hS hm₁ hm₂⟩
/-- Profile recovery in `compTableauInf`: `staircaseLeftBox c hS` occurs precisely at
`profileStaircaseBoxes c hS`. -/
theorem compTableauInf_eq_some_staircaseLeftBox_iff (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (j : Fin c.length) (r : ℕ) : compTableauInf c j r = some (staircaseLeftBox c hS) ↔
      ∃ idx : Fin (d - u + 2), r = u - 1 + idx.val ∧
        staircaseProfile c hS ⟨idx.val, by omega⟩ ≤ j.val ∧
        j.val < staircaseProfile c hS ⟨idx.val + 1, by omega⟩ := by
  refine ⟨fun hjr ↦ ?_, fun ⟨idx, hr, h₁, h₂⟩ ↦
    hr ▸ compTableauInf_staircaseLeftBox_of_idx c hS idx.val idx.isLt j h₁ h₂⟩
  have hcol_le : staircaseLeftCol c hS ≤ j :=
    (staircaseLeftBox_coords c hS).1 ▸ (compTableauInf_mem_implies_colOf_le c hjr).1
  have hj_lt_rb : j.val < staircaseRightBound c hS := by_contra fun hge ↦ by
    have hlt_len : staircaseRightBound c hS < c.length := lt_of_le_of_lt (not_lt.mp hge) j.isLt
    have hcb_le : colOf c (staircaseLeftBox c hS) ≤ ⟨staircaseRightBound c hS, hlt_len⟩ := by
      rw [(staircaseLeftBox_coords c hS).1]
      exact Fin.le_def.mpr (le_of_lt (lt_trans (lt_of_lt_of_le (staircaseLeftCol_lt c hS)
        (hS.2.2.1.monotone (Fin.le_def.mpr (Nat.zero_le _)))) (lt_staircaseRightBound c hS)))
    obtain ⟨r', _, _, hr'⟩ := compTableauInf_mem_between c hjr hcb_le (not_lt.mp hge)
    exact compTableauInf_staircaseRightBound_ne c hS hlt_len r' hr'
  let S := Finset.univ.filter fun k : Fin (d - u + 3) ↦ staircaseProfile c hS k ≤ j.val
  have h0_mem : (0 : Fin (d - u + 3)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [staircaseProfile_zero]; exact hcol_le⟩
  let km := S.max' ⟨_, h0_mem⟩; have hkm_le : staircaseProfile c hS km ≤ j.val :=
    (Finset.mem_filter.mp (Finset.max'_mem S ⟨_, h0_mem⟩)).2
  have hkm_lt : km.val < d - u + 2 := by_contra fun hge ↦ by
    have hkm_eq : km = ⟨d - u + 2, by omega⟩ := Fin.ext (by dsimp; have := km.isLt; omega)
    rw [hkm_eq, staircaseProfile_last] at hkm_le; omega
  have hlt_next : j.val < staircaseProfile c hS ⟨km.val + 1, by omega⟩ := by_contra fun hge ↦ by
    have := Finset.le_max' S ⟨km.val + 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩)
    change km.val + 1 ≤ km.val at this; omega
  exact ⟨⟨km.val, hkm_lt⟩, compTableauInf_col_injective c j hjr
    (compTableauInf_staircaseLeftBox_of_idx c hS km.val hkm_lt j hkm_le hlt_next), hkm_le, hlt_next⟩
/-- `staircaseBoxes` of `staircaseLeftBox c hS` equals `profileStaircaseBoxes c hS`. -/
theorem staircaseBoxes_staircaseLeftBox_eq (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    staircaseBoxes c (staircaseLeftBox c hS) = profileStaircaseBoxes c hS := by
  ext ⟨j, r⟩; rw [mem_staircaseBoxes_iff, mem_profileStaircaseBoxes_iff,
    compTableauInf_eq_some_staircaseLeftBox_iff]
/-- Rightmost column of `staircaseLeftBox c hS` in `compTableauInf` is
`staircaseRightBound - 1`. -/
theorem finColOf_staircaseLeftBox (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    finColOf c (staircaseLeftBox c hS) = ⟨staircaseRightBound c hS - 1, by
      have := lt_staircaseRightBound c hS
      have := staircaseRightBound_le_length c hS; omega⟩ := by
  have h1 : staircaseRightBound c hS - 1 ≤ (finColOf c (staircaseLeftBox c hS)).val :=
    le_finColOf_of_compTableauInf_eq_some (compTableauInf_staircaseRightBound_pred c hS)
  obtain ⟨idx, _, _, hlt_prof⟩ := (compTableauInf_eq_some_staircaseLeftBox_iff c hS
    (finColOf c (staircaseLeftBox c hS)) (finRowOf c (staircaseLeftBox c hS))).mp
    (compTableauInf_finColOf_finRowOf c _)
  have hprof_le : staircaseProfile c hS ⟨idx.val + 1, by omega⟩ ≤ staircaseRightBound c hS := by
    rw [← staircaseProfile_last c hS]; exact (strictMono_staircaseProfile c hS).monotone
      (Fin.le_def.mpr (by dsimp; have := idx.isLt; omega))
  exact Fin.ext (by dsimp; omega)
/-- The final row of `staircaseLeftBox c hS` in `compTableauInf` equals the depth `d` of `hS`. -/
theorem finRowOf_staircaseLeftBox (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    finRowOf c (staircaseLeftBox c hS) = d :=
  (compTableauInf_eq_some_finColOf_iff.mp
    ((finColOf_staircaseLeftBox c hS).symm ▸ compTableauInf_staircaseRightBound_pred c hS)).symm
/-- `staircaseLeftBox c hS` is right-extremal in `c` iff `hS` is right-extremal. -/
theorem isRightExtremalBox_staircaseLeftBox_iff (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    IsRightExtremalBox c (staircaseLeftBox c hS) ↔ IsRightExtremalStaircase c u d cols := by
  rw [isRightExtremalBox_iff_finColOf, finColOf_staircaseLeftBox,
    ← staircaseRightBound_eq_length_iff c hS]
  have := lt_staircaseRightBound c hS; have := staircaseRightBound_le_length c hS; dsimp; omega
/-- If `cols` forms a right-extremal column staircase in `c`, `staircaseLeftBox` is
right-extremal. -/
theorem IsRightExtremalStaircase.isRightExtremalBox_staircaseLeftBox {c : Composition n} {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsRightExtremalStaircase c u d cols) :
    IsRightExtremalBox c (staircaseLeftBox c hS.1) :=
  (isRightExtremalBox_staircaseLeftBox_iff c hS.1).mpr hS
/-- Every $\ast$-line into a staircase column `cols t` has source `staircaseLeftBox c hS`. -/
theorem starSource_eq_staircaseLeftBox (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (s : StarIdx c) {t : Fin (d - u + 1)} (ht : cols t = s.1) :
    starSource c s = staircaseLeftBox c hS := by
  have hspos := starIdxPos c s; have hblk := (hS.2.2.2.1 t).1; rw [ht] at hblk
  have hprof_lt : staircaseProfile c hS ⟨t.val, by omega⟩ < s.1.val := by
    rw [← ht]; simpa only [staircaseProfile_succ] using strictMono_staircaseProfile c hS
      (show (⟨t.val, by omega⟩ : Fin (d - u + 3)) < ⟨t.val + 1, by omega⟩ from
        Fin.lt_def.mpr (Nat.lt_succ_self _))
  have htab : compTableauInf c ⟨s.1.val - 1, by omega⟩ (c.blocksFun s.1 - 1) =
      some (staircaseLeftBox c hS) := by
    have hu := hS.1; rw [hblk, show u + t.val - 1 = u - 1 + t.val by omega]
    refine (compTableauInf_eq_some_staircaseLeftBox_iff c hS ⟨s.1.val - 1, by omega⟩ _).mpr
      ⟨⟨t.val, by omega⟩, rfl, by dsimp; omega, ?_⟩
    rw [show (⟨(⟨t.val, _⟩ : Fin (d - u + 2)).val + 1, _⟩ : Fin (d - u + 3)) =
      ⟨t.val + 1, by omega⟩ from Fin.ext rfl, staircaseProfile_succ, ht]; dsimp; omega
  rw [compTableauInf_prev_starSource c s] at htab; exact Option.some.inj htab
/-- At most one right-extremal column staircase of any given depth `d` exists in `c`. -/
theorem rightExtremalStaircase_unique_of_depth (c : Composition n) {u₁ u₂ d : ℕ}
    {cols₁ : Fin (d - u₁ + 1) → Fin c.length} {cols₂ : Fin (d - u₂ + 1) → Fin c.length}
    (hS₁ : IsRightExtremalStaircase c u₁ d cols₁) (hS₂ : IsRightExtremalStaircase c u₂ d cols₂) :
    (⟨(u₁, d), cols₁⟩ : Σ ud : ℕ × ℕ, Fin (ud.2 - ud.1 + 1) → Fin c.length) =
      ⟨(u₂, d), cols₂⟩ := by
  let j₁ := cols₁ ⟨d - u₁, Nat.lt_succ_self _⟩; let j₂ := cols₂ ⟨d - u₂, Nat.lt_succ_self _⟩
  have hb₁ : c.blocksFun j₁ = d := by
    have h1 := (hS₁.1.2.2.2.1 ⟨d - u₁, Nat.lt_succ_self _⟩).1
    dsimp at h1; have := hS₁.1.2.1; dsimp [j₁]; omega
  have hb₂ : c.blocksFun j₂ = d := by
    have h2 := (hS₂.1.2.2.2.1 ⟨d - u₂, Nat.lt_succ_self _⟩).1
    dsimp at h2; have := hS₂.1.2.1; dsimp [j₂]; omega
  have hj_eq : j₁ = j₂ := by
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    exacts [absurd (hS₁.2 j₂ hlt) (by omega), heq, absurd (hS₂.2 j₁ hgt) (by omega)]
  obtain ⟨_, _, huniq⟩ := existsUnique_columnStaircase_of_hasLeftNeighbour c
    (hS₁.1.2.2.2.1 ⟨d - u₁, Nat.lt_succ_self _⟩).2
  exact (huniq ⟨(u₁, d), cols₁⟩ ⟨hS₁.1, ⟨d - u₁, Nat.lt_succ_self _⟩, rfl⟩).trans
    (huniq ⟨(u₂, d), cols₂⟩ ⟨hS₂.1, ⟨d - u₂, Nat.lt_succ_self _⟩, hj_eq.symm⟩).symm
/-- If `rowOf c b < finRowOf c b`, then `b` is the source of a $\ast$-line into a column of height
`finRowOf c b` between `colOf c b` and `finColOf c b`. -/
lemma exists_starSource_of_rowOf_lt_finRowOf (c : Composition n) {b : Fin n}
    (hlt : rowOf c b < finRowOf c b) : ∃ s : StarIdx c, colOf c b < s.1 ∧ s.1 ≤ finColOf c b ∧
      c.blocksFun s.1 = finRowOf c b ∧ starSource c s = b := by
  let r := finRowOf c b
  let S := Finset.univ.filter fun k : Fin c.length ↦ compTableauInf c k r = some b
  have hfc_mem : finColOf c b ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, compTableauInf_finColOf_finRowOf c b⟩
  let k₀ := S.min' ⟨_, hfc_mem⟩
  have hk₀_tab : compTableauInf c k₀ r = some b := (Finset.mem_filter.mp (S.min'_mem _)).2
  have hk₀_le_fc : k₀ ≤ finColOf c b := Finset.min'_le S _ hfc_mem
  have hcb_lt_k₀ : colOf c b < k₀ := lt_of_le_of_ne
    (compTableauInf_mem_implies_colOf_le c hk₀_tab).1 fun heq ↦ by
      rw [← heq] at hk₀_tab
      have := compTableauInf_col_injective c (colOf c b) hk₀_tab (compTableauInf_colOf_rowOf c b)
      omega
  have hprev_lt : k₀.val - 1 + 1 < c.length := by
    have := lt_of_le_of_lt (Nat.zero_le _) hcb_lt_k₀; have := k₀.isLt; omega
  let prev : Fin c.length := ⟨k₀.val - 1, Nat.lt_of_succ_lt hprev_lt⟩
  have hcb_le_prev : colOf c b ≤ prev := Fin.le_def.mpr (by
    change (colOf c b).val ≤ k₀.val - 1; have : (colOf c b).val < k₀.val := hcb_lt_k₀; omega)
  have hprev_le_fc : prev ≤ finColOf c b := le_trans
    (Fin.le_def.mpr (by change k₀.val - 1 ≤ k₀.val; omega)) hk₀_le_fc
  obtain ⟨r', _, _, hprev_tab⟩ := compTableauInf_lt_finColOf c hcb_le_prev hprev_le_fc
  have hk₀_eq : k₀ = ⟨prev.val + 1, hprev_lt⟩ := Fin.ext (by
    have := lt_of_le_of_lt (Nat.zero_le _) hcb_lt_k₀; dsimp [prev]; omega)
  rcases compTableauInf_step_row c hprev_lt hprev_tab (hk₀_eq ▸ hk₀_tab) with
    ⟨hr_eq, _, _⟩ | ⟨hr_eq, hblk, hln⟩
  · have hle :=
      Finset.min'_le S prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_eq ▸ hprev_tab⟩)
    have := lt_of_le_of_lt (Nat.zero_le _) hcb_lt_k₀; have : k₀.val ≤ k₀.val - 1 := hle; omega
  · let s : StarIdx c := ⟨k₀, hk₀_eq.symm ▸ hln⟩
    have hblk_s : c.blocksFun s.1 = r := by dsimp [s]; rw [hk₀_eq, hblk, hr_eq]
    have hsrc : compTableauInf c ⟨s.1.val - 1, by omega⟩ (c.blocksFun s.1 - 1) = some b := by
      dsimp [s]; rw [hblk_s, hr_eq, Nat.add_sub_cancel]; exact hprev_tab
    rw [compTableauInf_prev_starSource c s] at hsrc
    exact ⟨s, hcb_lt_k₀, hk₀_le_fc, hblk_s, Option.some.inj hsrc⟩
lemma col_lt_staircase_zero_of_blocksFun_gt (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    {i : Fin c.length} (hgt : d < c.blocksFun i) (hilt : i < cols ⟨d - u, Nat.lt_succ_self _⟩) :
    i ≤ staircaseLeftCol c hS ∧ i < cols ⟨0, Nat.zero_lt_succ _⟩ := by
  have hud := hS.2.1
  have hi_lt0 : i < cols ⟨0, Nat.zero_lt_succ _⟩ := by_contra fun hge ↦ by
    let S := Finset.univ.filter fun t : Fin (d - u + 1) ↦ cols t ≤ i
    have h0_mem : (⟨0, Nat.zero_lt_succ _⟩ : Fin (d - u + 1)) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
    let tm := S.max' ⟨_, h0_mem⟩; have htm_isLt := tm.isLt
    have htm_le : cols tm ≤ i := (Finset.mem_filter.mp (Finset.max'_mem S ⟨_, h0_mem⟩)).2
    rcases eq_or_lt_of_le htm_le with htm_eq | htm_lt
    · have hb := (hS.2.2.2.1 tm).1; rw [htm_eq] at hb; omega
    · have htm_ub : tm.val < d - u := by_contra fun htop ↦ by
        have htm_eq : tm = ⟨d - u, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp; omega)
        rw [htm_eq] at htm_lt; exact absurd (lt_trans htm_lt hilt) (lt_irrefl _)
      have hi_lt_next : i < cols ⟨tm.val + 1, by omega⟩ := by_contra fun hge_next ↦ by
        have := Finset.le_max' S ⟨tm.val + 1, by omega⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge_next⟩)
        change tm.val + 1 ≤ tm.val at this; omega
      have := hS.2.2.2.2.1 ⟨tm.val, htm_ub⟩ i htm_lt hi_lt_next; omega
  refine ⟨by_contra fun hlt ↦ ?_, hi_lt0⟩
  have := blocksFun_lt_of_between_staircaseLeftCol c hS (not_le.mp hlt) hi_lt0; omega
/-- Any right-extremal column staircase of depth `rightMaxHeightAfter c i` around a right-extremal
column `i` lies strictly right of `i` (`i < cols 0`), with `i ≤ staircaseLeftCol`. -/
theorem col_lt_staircase_zero_of_isRightExtremalCol (c : Composition n) {i : Fin c.length}
    (hi : IsRightExtremalCol c i) {u : ℕ}
    {cols : Fin (rightMaxHeightAfter c i - u + 1) → Fin c.length}
    (hRE : IsRightExtremalStaircase c u (rightMaxHeightAfter c i) cols) :
    i ≤ staircaseLeftCol c hRE.1 ∧ i < cols ⟨0, Nat.zero_lt_succ _⟩ := by
  have hgt := (rightMaxHeightAfter_lt_iff_isRightExtremalCol c i).mpr hi
  refine col_lt_staircase_zero_of_blocksFun_gt c hRE.1 hgt ?_
  rcases lt_trichotomy i (cols ⟨rightMaxHeightAfter c i - u, Nat.lt_succ_self _⟩) with
    hlt | heq | hgt_col
  · exact hlt
  · have hb := (hRE.1.2.2.2.1 ⟨rightMaxHeightAfter c i - u, Nat.lt_succ_self _⟩).1
    rw [← heq] at hb; dsimp at hb; have := hRE.1.2.1; omega
  · exact absurd (hRE.2 i hgt_col) (not_lt.mpr (le_of_lt hgt))
end StaircaseProfiles

/-! ### The Combinatorial Composition Map, $\mathscr{T}'$, and Proposition 4.9 -/

section CompositionTableauPrime
variable {n : ℕ}

/-- The combinatorial composition map $t \mapsto r_t$ defined purely from right-extremal column
staircases and rightmost columns $C^t$, independently of `compTableauInf`, `oneLine`, and
`starLine`. -/
noncomputable def staircaseCompMap {m : ℕ} (d : Composition m) (r : ℕ) : Option (Fin m) :=
  let _ := Classical.propDecidable (∃ (u : ℕ) (cols : Fin (r - u + 1) → Fin d.length),
    IsRightExtremalStaircase d u r cols)
  if h : ∃ (u : ℕ) (cols : Fin (r - u + 1) → Fin d.length),
      IsRightExtremalStaircase d u r cols then
    some (staircaseLeftBox d h.choose_spec.choose_spec.1)
  else if hr : r < maxHeight d then
    some (d.embedding (rightmostColGt d hr) ⟨r, lt_blocksFun_rightmostColGt d hr⟩)
  else none

/-- Definitional equation for `staircaseCompMap`. -/
lemma staircaseCompMap_def {m : ℕ} (d : Composition m) (r : ℕ) :
    staircaseCompMap d r =
      let _ := Classical.propDecidable (∃ (u : ℕ) (cols : Fin (r - u + 1) → Fin d.length),
        IsRightExtremalStaircase d u r cols)
      if h : ∃ (u : ℕ) (cols : Fin (r - u + 1) → Fin d.length),
          IsRightExtremalStaircase d u r cols then
        some (staircaseLeftBox d h.choose_spec.choose_spec.1)
      else if hr : r < maxHeight d then
        some (d.embedding (rightmostColGt d hr) ⟨r, lt_blocksFun_rightmostColGt d hr⟩)
      else none := rfl

private lemma staircaseLeftBox_eq_of_isRightExtremalStaircase {m : ℕ} (d : Composition m)
    {u₁ u₂ r : ℕ} {cols₁ : Fin (r - u₁ + 1) → Fin d.length}
    {cols₂ : Fin (r - u₂ + 1) → Fin d.length}
    (hRE₁ : IsRightExtremalStaircase d u₁ r cols₁)
    (hRE₂ : IsRightExtremalStaircase d u₂ r cols₂) :
    staircaseLeftBox d hRE₁.1 = staircaseLeftBox d hRE₂.1 := by
  have heq := rightExtremalStaircase_unique_of_depth d hRE₁ hRE₂
  have hu : u₁ = u₂ := congrArg (fun p ↦ p.1.1) heq
  subst hu
  have hcols : cols₁ = cols₂ := eq_of_heq (Sigma.mk.inj heq).2
  subst hcols; rfl

/-- When a right-extremal column staircase of depth `r` exists, `staircaseCompMap d r` equals its
`staircaseLeftBox` (independently of the chosen witness). -/
theorem staircaseCompMap_eq_some_of_isRightExtremalStaircase {m : ℕ} (d : Composition m)
    {u r : ℕ} {cols : Fin (r - u + 1) → Fin d.length}
    (hRE : IsRightExtremalStaircase d u r cols) :
    staircaseCompMap d r = some (staircaseLeftBox d hRE.1) := by
  have hex : ∃ (u : ℕ) (cols : Fin (r - u + 1) → Fin d.length),
      IsRightExtremalStaircase d u r cols := ⟨u, cols, hRE⟩
  rw [staircaseCompMap_def]; simp only [hex, ↓reduceDIte]
  exact congrArg some (staircaseLeftBox_eq_of_isRightExtremalStaircase d
    hex.choose_spec.choose_spec hRE)

/-- When no right-extremal column staircase of depth `r` exists and `r < maxHeight d`,
`staircaseCompMap d r` selects the box at row `r` of the rightmost column of height `> r`. -/
theorem staircaseCompMap_eq_some_rightmostColGt {m : ℕ} (d : Composition m) {r : ℕ}
    (hno : ¬ ∃ (u : ℕ) (cols : Fin (r - u + 1) → Fin d.length),
      IsRightExtremalStaircase d u r cols) (hr : r < maxHeight d) :
    staircaseCompMap d r =
      some (d.embedding (rightmostColGt d hr) ⟨r, lt_blocksFun_rightmostColGt d hr⟩) := by
  rw [staircaseCompMap_def]; simp only [hno, hr, ↓reduceDIte]

/-- When no right-extremal column staircase of depth `r` exists and `maxHeight d ≤ r`,
`staircaseCompMap d r` is `none`. -/
theorem staircaseCompMap_eq_none {m : ℕ} (d : Composition m) {r : ℕ}
    (hno : ¬ ∃ (u : ℕ) (cols : Fin (r - u + 1) → Fin d.length),
      IsRightExtremalStaircase d u r cols) (hr : maxHeight d ≤ r) :
    staircaseCompMap d r = none := by
  rw [staircaseCompMap_def]; simp only [hno, not_lt.mpr hr, ↓reduceDIte]

/-- In the final column of `compTableauInf d`, row `r` coincides with `staircaseCompMap d r`. -/
theorem compTableauInf_last_eq_staircaseCompMap {m : ℕ} (d : Composition m) (h0 : 0 < d.length)
    (r : ℕ) :
    compTableauInf d ⟨d.length - 1, Nat.sub_lt h0 zero_lt_one⟩ r = staircaseCompMap d r := by
  by_cases hRE : ∃ (u : ℕ) (cols : Fin (r - u + 1) → Fin d.length),
      IsRightExtremalStaircase d u r cols
  · obtain ⟨u, cols, hS⟩ := hRE
    rw [staircaseCompMap_eq_some_of_isRightExtremalStaircase d hS]
    have hrb := (staircaseRightBound_eq_length_iff d hS.1).mpr hS
    rw [show (⟨d.length - 1, Nat.sub_lt h0 zero_lt_one⟩ : Fin d.length) =
        ⟨staircaseRightBound d hS.1 - 1, by
          have := lt_staircaseRightBound d hS.1
          have := staircaseRightBound_le_length d hS.1; omega⟩ from
        Fin.ext (by dsimp only; omega)]
    exact compTableauInf_staircaseRightBound_pred d hS.1
  · by_cases hr : r < maxHeight d
    · rw [staircaseCompMap_eq_some_rightmostColGt d hRE hr]
      let ct := rightmostColGt d hr
      let b := d.embedding ct ⟨r, lt_blocksFun_rightmostColGt d hr⟩
      have hstart : compTableauInf d ct r = some b := by
        have h := compTableauInf_colOf_rowOf d b
        rwa [colOf_embedding, rowOf_embedding] at h
      refine compTableauInf_flat_propagate d hstart
        (Fin.le_def.mpr (by dsimp only; have := ct.isLt; omega)) fun k hk₁ _ ↦ ?_
      refine ⟨blocksFun_le_of_rightmostColGt_lt d hr hk₁, fun ⟨hbk, hlnk⟩ ↦ hRE ?_⟩
      let S := Finset.univ.filter fun j : Fin d.length ↦
        ct < j ∧ d.blocksFun j = r ∧ HasLeftNeighbour d j
      have hne : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk₁, hbk, hlnk⟩⟩
      let m₀ := S.max' hne
      obtain ⟨hct_m₀, hbm₀, hln_m₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
      have hlt_after : ∀ j : Fin d.length, m₀ < j → d.blocksFun j < r := fun j hj ↦ by
        have hle := blocksFun_le_of_rightmostColGt_lt d hr (lt_trans hct_m₀ hj)
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hj_mem : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_trans hct_m₀ hj, heq, ⟨m₀, hj, hbm₀.trans heq.symm⟩⟩
        exact absurd (Finset.le_max' S j hj_mem) (not_le.mpr hj)
      obtain ⟨⟨⟨u, d_S⟩, cols⟩, ⟨hS, t, ht⟩, _⟩ :=
        existsUnique_columnStaircase_of_hasLeftNeighbour d hln_m₀
      dsimp only at hS t ht
      have hbt : u + t.val = r := by
        have h := (hS.2.2.2.1 t).1; rw [ht, hbm₀] at h; exact h.symm
      obtain rfl : r = d_S := by
        by_contra hne_d
        have ht_lt : t.val < d_S - u := by have := t.isLt; have := hS.2.1; omega
        have hgt_col : m₀ < cols ⟨t.val + 1, by omega⟩ := by
          change S.max' hne < cols ⟨t.val + 1, by omega⟩
          rw [← ht]; exact hS.2.2.1 (Fin.lt_def.mpr (Nat.lt_succ_self t.val))
        have hblk_next := (hS.2.2.2.1 ⟨t.val + 1, by omega⟩).1
        have := hlt_after _ hgt_col; dsimp only at hblk_next; omega
      have ht_last : cols ⟨r - u, Nat.lt_succ_self _⟩ = m₀ :=
        (congrArg cols (Fin.ext (by dsimp only; have := hS.2.1; omega))).trans ht
      exact ⟨u, cols, hS, fun j hj ↦ hlt_after j (ht_last ▸ hj)⟩
    · rw [staircaseCompMap_eq_none d hRE (not_lt.mp hr)]
      cases htab : compTableauInf d ⟨d.length - 1, Nat.sub_lt h0 zero_lt_one⟩ r with
      | none => rfl
      | some b =>
        exfalso; apply hRE
        have hfc_le : d.length - 1 ≤ (finColOf d b).val :=
          le_finColOf_of_compTableauInf_eq_some htab
        have hfc : finColOf d b = ⟨d.length - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
          Fin.ext (by have := (finColOf d b).isLt; dsimp only; omega)
        have hfr : finRowOf d b = r :=
          (compTableauInf_eq_some_finColOf_iff.mp (hfc ▸ htab)).symm
        have hlt_row : rowOf d b < finRowOf d b := hfr.symm ▸ lt_of_lt_of_le
          (lt_of_lt_of_le (rowOf_lt_blocksFun d b) (blocksFun_le_maxHeight d (colOf d b)))
          (not_lt.mp hr)
        obtain ⟨s, _, _, _, hsrc⟩ := exists_starSource_of_rowOf_lt_finRowOf d hlt_row
        obtain ⟨⟨⟨u, d_S⟩, cols⟩, ⟨hS, t, ht⟩, _⟩ :=
          existsUnique_columnStaircase_of_hasLeftNeighbour d s.2
        dsimp only at hS t ht
        have hb_eq : b = staircaseLeftBox d hS :=
          hsrc.symm.trans (starSource_eq_staircaseLeftBox d hS s ht)
        obtain rfl : d_S = r :=
          (finRowOf_staircaseLeftBox d hS).symm.trans (hb_eq ▸ hfr)
        have hre_b : IsRightExtremalBox d b :=
          (isRightExtremalBox_iff_finColOf d b).mpr (by rw [hfc]; dsimp only; omega)
        exact ⟨u, cols, (isRightExtremalBox_staircaseLeftBox_iff d hS).mp (hb_eq ▸ hre_b)⟩

/-- The completed composition tableau $\mathscr{T}'$, constructed column by column from right to
left by inserting the combinatorial composition map `staircaseCompMap` of each prefix diagram into
its rightmost column. -/
noncomputable def compTableauPrime (c : Composition n) (j : Fin c.length) (r : ℕ) :
    Option (Fin n) :=
  (staircaseCompMap (prefixComp c (j.val + 1) (Nat.succ_le_of_lt j.isLt)) r).map
    (prefixBox c (j.val + 1) (Nat.succ_le_of_lt j.isLt))

/-- Definitional equation for `compTableauPrime`. -/
lemma compTableauPrime_def (c : Composition n) (j : Fin c.length) (r : ℕ) :
    compTableauPrime c j r =
      (staircaseCompMap (prefixComp c (j.val + 1) (Nat.succ_le_of_lt j.isLt)) r).map
        (prefixBox c (j.val + 1) (Nat.succ_le_of_lt j.isLt)) := rfl

/-- The entry-by-entry tableau $\mathscr{T}(\infty)$ coincides with the combinatorially defined
tableau $\mathscr{T}'$. -/
theorem compTableauInf_eq_compTableauPrime (c : Composition n) :
    compTableauInf c = compTableauPrime c := by
  funext j r; rw [compTableauPrime_def]
  let d := prefixComp c (j.val + 1) (Nat.succ_le_of_lt j.isLt)
  have hd_len : d.length = j.val + 1 := prefixComp_length c (j.val + 1) (Nat.succ_le_of_lt j.isLt)
  have h0 : 0 < d.length := by omega
  rw [← compTableauInf_last_eq_staircaseCompMap d h0 r]
  have hpref := compTableauInf_prefixComp c (Nat.succ_le_of_lt j.isLt)
    ⟨d.length - 1, Nat.sub_lt h0 zero_lt_one⟩ r
  have hcol : (⟨(⟨d.length - 1, Nat.sub_lt h0 zero_lt_one⟩ : Fin d.length).val,
      lt_of_lt_of_le (Nat.sub_lt h0 zero_lt_one)
        (by rw [hd_len]; exact Nat.succ_le_of_lt j.isLt)⟩ : Fin c.length) = j :=
    Fin.ext (by dsimp only; omega)
  exact (hpref.trans (by rw [hcol])).symm

/-- Column-interval continuity in $\mathscr{T}'$ from `colOf c b = u` to column `v`. -/
theorem compTableauPrime_col_interval (c : Composition n) {b : Fin n} {u v : Fin c.length}
    (hu : colOf c b = u) (hv : ∃ r, compTableauPrime c v r = some b) :
    u ≤ v ∧ ∀ j : Fin c.length, u ≤ j → j ≤ v → ∃ r, compTableauPrime c j r = some b := by
  simp only [← compTableauInf_eq_compTableauPrime] at hv ⊢
  exact compTableauInf_col_interval c hu hv

/-- Profile recovery in $\mathscr{T}'$: `staircaseLeftBox c hS` occurs precisely along the profile
staircase of `hS`. -/
theorem compTableauPrime_eq_some_staircaseLeftBox_iff (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (j : Fin c.length) (r : ℕ) : compTableauPrime c j r = some (staircaseLeftBox c hS) ↔
      ∃ idx : Fin (d - u + 2), r = u - 1 + idx.val ∧
        staircaseProfile c hS ⟨idx.val, by omega⟩ ≤ j.val ∧
        j.val < staircaseProfile c hS ⟨idx.val + 1, by omega⟩ := by
  rw [← compTableauInf_eq_compTableauPrime]
  exact compTableauInf_eq_some_staircaseLeftBox_iff c hS j r

/-- In each staircase column `cols t`, row `u + t.val - 1` is occupied in $\mathscr{T}$ while row
`u + t.val` is empty in $\mathscr{T}$ and holds `staircaseLeftBox c hS` in $\mathscr{T}'$. -/
theorem boxAt_staircaseCol_occupied_and_empty (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (t : Fin (d - u + 1)) :
    (boxAt c (cols t) (u + t.val - 1)).isSome ∧ boxAt c (cols t) (u + t.val) = none ∧
    compTableauPrime c (cols t) (u + t.val) = some (staircaseLeftBox c hS) := by
  have hu := hS.1; have hblk := (hS.2.2.2.1 t).1
  refine ⟨(boxAt_isSome_iff c _ _).mpr (by omega), boxAt_of_ge c _ (by omega), ?_⟩
  have h1 := staircaseProfile_succ c hS t
  have h2 := strictMono_staircaseProfile c hS (show (⟨t.val + 1, by omega⟩ : Fin (d - u + 3)) <
    ⟨t.val + 1 + 1, by omega⟩ from Fin.lt_def.mpr (Nat.lt_succ_self (t.val + 1)))
  exact (compTableauPrime_eq_some_staircaseLeftBox_iff c hS (cols t) (u + t.val)).mpr
    ⟨⟨t.val + 1, by omega⟩, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩

/-- Concrete witness on $(1, 2, 1)$ evaluating all three branches of `staircaseCompMap` and
confirming $\mathscr{T}' = \mathscr{T}(\infty)$. -/
theorem example121_compTableauPrime_witness :
    staircaseCompMap comp121 0 = some 3 ∧
    staircaseCompMap comp121 1 = some 1 ∧
    staircaseCompMap comp121 2 = none ∧
    compTableauPrime comp121 = compTableauInf comp121 := by
  have htab := example121_compTableauInf
  have hst := example121_stabilisation_and_staircase_witnesses
  obtain ⟨hS, hRE, _, hlb⟩ := hst.2.2.2.2.2.2.2.2.1
  have h0 : 0 < comp121.length := by decide
  refine ⟨?_, ?_, ?_, (compTableauInf_eq_compTableauPrime comp121).symm⟩
  · rw [← compTableauInf_last_eq_staircaseCompMap comp121 h0 0]
    exact htab.2.2.2.2.2.1
  · rw [staircaseCompMap_eq_some_of_isRightExtremalStaircase comp121 hRE, hlb]
  · rw [← compTableauInf_last_eq_staircaseCompMap comp121 h0 2]
    exact htab.2.2.2.2.2.2.2

end CompositionTableauPrime

end Papers.arxiv_2211_06851
