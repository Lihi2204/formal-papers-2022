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


public import Papers.arxiv_2211_06851.ColumnStaircases

/-!
# Replacement Chains, Classification of Right-Extremal Boxes, and Unified Profiles

Formalizes the lower part $C_i^L$ of a right-extremal column, replacement chains for
non-right-extremal top lower boxes, the complete classification of right-extremal boxes, the
characterization of the composition map, the unified profile decomposition in $\mathscr{T}'$,
and concrete examples and counterexample witnesses under standard Lean axioms.

## Main declarations

- **Lower parts & replacement chains**: `IsInLowerPart`, `isRightExtremalCol_of_isInLowerPart`,
  `topLowerBox`, `isRightExtremalBox_lowerPart_iff`,
  `compTableauPrime_eq_some_of_rightExtremal_lowerPart`,
  `oneLine_horizontal_lastCol_of_lowerPart`, `replacementBox`,
  `compTableauInf_last_rightMaxHeightAfter_eq_replacementBox`,
  `isRightExtremalBox_replacementBox`, `exists_replacement_chain`,
  `oneLine_downGoing_lastCol_of_replacement`.
- **Classification & unified profiles**: `exists_staircaseLeftBox_iff_rowOf_lt_finRowOf`,
  `isRightExtremalBox_iff_classification`, `compMap_characterization`,
  `isRightExtremalBox_in_prefixComp_finColOf`, `exists_profile_of_box`.
- **Concrete examples & counterexample**: `comp11`, `comp211`, `comp31212`, `comp3121212`,
  `example11_compMap_at_maxHeight`, `comp121_not_flat_without_lowerPart`,
  `example211_replacement`, `example31212_replacement`, `example3121212_two_staircases`.

## Source correspondence (`main.tex`, `arXiv:2211.06851`)

- §3.5 (§§3.5.1–3.5.4, Lemma 3.5.2, Proposition 3.5.3, Definition 3.5.4, L345–433):
  `IsInLowerPart`, `topLowerBox`, `isRightExtremalBox_lowerPart_iff`, `replacementBox`,
  `oneLine_horizontal_lastCol_of_lowerPart`, `exists_replacement_chain`,
  `compTableauInf_last_rightMaxHeightAfter_eq_replacementBox`,
  `oneLine_downGoing_lastCol_of_replacement`.
- §3.6 (Theorem 3.6, L434–450): `isRightExtremalBox_iff_classification`.
- §3.7 (L458–469): `example211_replacement`, `example31212_replacement`,
  `example3121212_two_staircases`.
- §4.1 (Corollary 4.1, L472–486): `compMap_characterization`, `example11_compMap_at_maxHeight`.
- §4.6 (Lemma 4.6.1, §4.6.3, L544–580): `compTableauPrime_eq_some_of_rightExtremal_lowerPart`,
  `exists_profile_of_box`, `comp121_not_flat_without_lowerPart`.

## Source notes

- §4.6.1 (Lemma 4.6.1, L544) omits `IsInLowerPart c i b` ($b \in C_i^L$). By Remark 3.6 (L451),
  $b(\mathscr{S}) \in C_i \setminus C_i^L$ can still be right-extremal: on `comp121` $(1, 2, 1)$,
  box `1` ($b(2) \in C_2 \cap R_1$) is right-extremal in right-extremal $C_2$, yet lies in
  $C_3 \cap R_2$ (`comp121_not_flat_without_lowerPart`). Adding `IsInLowerPart c i b` gives
  `compTableauPrime_eq_some_of_rightExtremal_lowerPart`.
-/

@[expose] public section

namespace Papers.arxiv_2211_06851

/-! ### Lower Part of a Column, Replacement Chains, Classification, and Unified Profiles -/

section ReplacementAndClassification
variable {n : ℕ}
/-- Box `b` lies in the `rightMaxHeightAfter c i`-lower part $C_i^L$ of column `i`. -/
def IsInLowerPart (c : Composition n) (i : Fin c.length) (b : Fin n) : Prop :=
  colOf c b = i ∧ rightMaxHeightAfter c i ≤ rowOf c b
lemma isInLowerPart_def (c : Composition n) (i : Fin c.length) (b : Fin n) :
    IsInLowerPart c i b = (colOf c b = i ∧ rightMaxHeightAfter c i ≤ rowOf c b) := rfl
@[simp] lemma isInLowerPart_iff (c : Composition n) (i : Fin c.length) (b : Fin n) :
    IsInLowerPart c i b ↔ colOf c b = i ∧ rightMaxHeightAfter c i ≤ rowOf c b := Iff.rfl
/-- Decidability of `IsInLowerPart`. -/
instance instDecidableIsInLowerPart (c : Composition n) (i : Fin c.length) (b : Fin n) :
    Decidable (IsInLowerPart c i b) := inferInstanceAs (Decidable (_ ∧ _))
/-- Any column containing a box in its lower part is right-extremal. -/
lemma isRightExtremalCol_of_isInLowerPart (c : Composition n) {i : Fin c.length} {b : Fin n}
    (hb : IsInLowerPart c i b) : IsRightExtremalCol c i :=
  (rightMaxHeightAfter_lt_iff_isRightExtremalCol c i).mp
    (lt_of_le_of_lt hb.2 (hb.1 ▸ rowOf_lt_blocksFun c b))
/-- Top box $b_0 = b_{c^i + 1, i}$ of the lower part $C_i^L$ of a right-extremal column `i`. -/
def topLowerBox (c : Composition n) (i : Fin c.length) (hi : IsRightExtremalCol c i) : Fin n :=
  c.embedding i
    ⟨rightMaxHeightAfter c i, (rightMaxHeightAfter_lt_iff_isRightExtremalCol c i).mpr hi⟩
lemma topLowerBox_def (c : Composition n) (i : Fin c.length) (hi : IsRightExtremalCol c i) :
    topLowerBox c i hi = c.embedding i
      ⟨rightMaxHeightAfter c i, (rightMaxHeightAfter_lt_iff_isRightExtremalCol c i).mpr hi⟩ := rfl
@[simp] lemma colOf_topLowerBox (c : Composition n) (i : Fin c.length)
    (hi : IsRightExtremalCol c i) : colOf c (topLowerBox c i hi) = i := colOf_embedding c i _
@[simp] lemma rowOf_topLowerBox (c : Composition n) (i : Fin c.length)
    (hi : IsRightExtremalCol c i) : rowOf c (topLowerBox c i hi) = rightMaxHeightAfter c i :=
  rowOf_embedding c i _
lemma isInLowerPart_topLowerBox (c : Composition n) (i : Fin c.length)
    (hi : IsRightExtremalCol c i) : IsInLowerPart c i (topLowerBox c i hi) :=
  ⟨colOf_topLowerBox c i hi, le_of_eq (rowOf_topLowerBox c i hi).symm⟩
/-- Necessary and sufficient criterion for a box `b` in the lower part of column `i` to be
right-extremal: no column strictly right of `i` of height `rowOf d b` has a left neighbour. -/
theorem isRightExtremalBox_lowerPart_iff {m : ℕ} (d : Composition m) (i : Fin d.length)
    {b : Fin m} (hb : IsInLowerPart d i b) :
    IsRightExtremalBox d b ↔
      ¬ ∃ j : Fin d.length, i < j ∧ d.blocksFun j = rowOf d b ∧ HasLeftNeighbour d j := by
  refine ⟨fun hre ⟨j, hij, hbj, hln⟩ ↦ ?_, fun hno ↦ ?_⟩
  · let S := Finset.univ.filter fun k : Fin d.length ↦
      i < k ∧ d.blocksFun k = rowOf d b ∧ HasLeftNeighbour d k
    let j₀ := S.min' ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij, hbj, hln⟩⟩
    obtain ⟨hij₀, hbj₀, hln₀⟩ := (Finset.mem_filter.mp (S.min'_mem _)).2
    have hj₀_pos : 0 < j₀.val := lt_of_le_of_lt (Nat.zero_le _) hij₀
    have hj₀_lt : j₀.val - 1 + 1 < d.length := by have := j₀.isLt; omega
    have hprev : compTableauInf d ⟨j₀.val - 1, Nat.lt_of_succ_lt hj₀_lt⟩ (rowOf d b) =
        some b := by
      refine compTableauInf_flat_propagate d (hb.1 ▸ compTableauInf_colOf_rowOf d b)
        (Fin.le_def.mpr (by dsimp only; have : i.val < j₀.val := hij₀; omega)) fun k hk₁ hk₂ ↦ ?_
      have hk_lt : k < j₀ := Fin.lt_def.mpr (by have : k.val ≤ j₀.val - 1 := hk₂; omega)
      exact ⟨le_trans (blocksFun_le_rightMaxHeightAfter d hk₁) hb.2, fun ⟨hbk, hlnk⟩ ↦
        absurd (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk₁, hbk, hlnk⟩))
          (not_le.mpr hk_lt)⟩
    have hj₀_eq : (⟨j₀.val - 1 + 1, hj₀_lt⟩ : Fin d.length) = j₀ :=
      Fin.ext (by change j₀.val - 1 + 1 = j₀.val; omega)
    have hfc_lt : finColOf d b < j₀ := by_contra fun hge ↦
      let ⟨r', _, _, hr'⟩ := compTableauInf_lt_finColOf d (le_of_lt (hb.1 ▸ hij₀)) (not_lt.mp hge)
      match compTableauInf_step_row d hj₀_lt hprev (hj₀_eq ▸ hr') with
      | Or.inl ⟨_, hblk, hnln⟩ => by rw [hj₀_eq] at hblk hnln; exact hnln ⟨hbj₀, hln₀⟩
      | Or.inr ⟨_, hblk, _⟩ => by rw [hj₀_eq, hbj₀] at hblk; omega
    have hfc_eq := (isRightExtremalBox_iff_finColOf d b).mp hre
    have : (finColOf d b).val < j₀.val := hfc_lt; have := j₀.isLt; omega
  · rw [isRightExtremalBox_iff_mem_compTableauInf_last d i.pos b]
    refine ⟨rowOf d b, compTableauInf_flat_propagate d (hb.1 ▸ compTableauInf_colOf_rowOf d b)
      (Fin.le_def.mpr (by dsimp only; have := i.isLt; omega)) fun k hk₁ _ ↦
        ⟨le_trans (blocksFun_le_rightMaxHeightAfter d hk₁) hb.2,
          fun ⟨hbk, hlnk⟩ ↦ hno ⟨k, hk₁, hbk, hlnk⟩⟩⟩
/-- A right-extremal box lying in the lower part of column `i` occurs in $\mathscr{T}'$ precisely
along its own row across all columns from `i` onward. The lower-part hypothesis
`IsInLowerPart c i b` is essential: a box in the upper part of `i` can still be right-extremal as
`staircaseLeftBox` of a right-extremal staircase and shift to a lower row in $\mathscr{T}'$
(witnessed by `comp121_not_flat_without_lowerPart`). -/
theorem compTableauPrime_eq_some_of_rightExtremal_lowerPart (c : Composition n)
    {i : Fin c.length} {b : Fin n} (hb : IsInLowerPart c i b)
    (hre : IsRightExtremalBox c b) (j : Fin c.length) (r : ℕ) :
    compTableauPrime c j r = some b ↔ i ≤ j ∧ r = rowOf c b := by
  rw [← compTableauInf_eq_compTableauPrime]
  have hno := (isRightExtremalBox_lowerPart_iff c i hb).mp hre
  have hprop : ∀ k : Fin c.length, i ≤ k → compTableauInf c k (rowOf c b) = some b :=
    fun k hik ↦ compTableauInf_flat_propagate c (hb.1 ▸ compTableauInf_colOf_rowOf c b) hik
      fun m hm₁ _ ↦ ⟨le_trans (blocksFun_le_rightMaxHeightAfter c hm₁) hb.2,
        fun ⟨hbm, hlnm⟩ ↦ hno ⟨m, hm₁, hbm, hlnm⟩⟩
  refine ⟨fun hjr ↦ ?_, fun ⟨hij, hr⟩ ↦ hr ▸ hprop j hij⟩
  have hij : i ≤ j := hb.1 ▸ (compTableauInf_mem_implies_colOf_le c hjr).1
  exact ⟨hij, compTableauInf_col_injective c j hjr (hprop j hij)⟩
/-- When `dropLastComp c` is followed by a strictly taller rightmost column, every right-extremal
box in the lower part of a column of `dropLastComp c` is joined by a horizontal $1$-line to the
box at the same row in the rightmost column. -/
theorem oneLine_horizontal_lastCol_of_lowerPart (c : Composition n) (h : 1 < c.length)
    (htall : maxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) <
      c.blocksFun ⟨c.length - 1, Nat.sub_lt (Nat.lt_trans zero_lt_one h) zero_lt_one⟩)
    (i : Fin (dropLastComp c (Nat.lt_trans zero_lt_one h)).length)
    {b : Fin (c.sizeUpTo (c.length - 1))}
    (hb : IsInLowerPart (dropLastComp c (Nat.lt_trans zero_lt_one h)) i b)
    (hre : IsRightExtremalBox (dropLastComp c (Nat.lt_trans zero_lt_one h)) b) :
    let h0 := Nat.lt_trans zero_lt_one h; let d := dropLastComp c h0
    let pb := prefixBox c (c.length - 1) (Nat.sub_le _ _)
    let last : Fin c.length := ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩
    oneLine c (pb b) (c.embedding last ⟨rowOf d b, lt_trans
      (lt_of_lt_of_le (rowOf_lt_blocksFun d b) (blocksFun_le_maxHeight d (colOf d b))) htall⟩) ∧
    rowOf c (pb b) = rowOf c (c.embedding last ⟨rowOf d b, lt_trans
      (lt_of_lt_of_le (rowOf_lt_blocksFun d b) (blocksFun_le_maxHeight d (colOf d b)))
      htall⟩) := by
  intro h0 d pb last
  have hi_lt : i.val < c.length - 1 := lt_of_lt_of_eq i.isLt (dropLastComp_length c h0)
  have htab : compTableauInf d ⟨c.length - 2, by rw [dropLastComp_length]; omega⟩ (rowOf d b) =
      some b := by
    rw [compTableauInf_eq_compTableauPrime]
    exact (compTableauPrime_eq_some_of_rightExtremal_lowerPart d hb hre _ _).mpr
      ⟨Fin.le_def.mpr (by dsimp only; omega), rfl⟩
  obtain ⟨_, _, _, hone⟩ := oneLine_prefixBox_iff_of_tall c h htall htab
  let rfin : Fin (c.blocksFun last) := ⟨rowOf d b, lt_trans
    (lt_of_lt_of_le (rowOf_lt_blocksFun d b) (blocksFun_le_maxHeight d (colOf d b))) htall⟩
  exact ⟨(hone _).mpr ⟨colOf_embedding c last rfin, rowOf_embedding c last rfin⟩,
    (rowOf_prefixBox c (Nat.sub_le _ _) b).trans (rowOf_embedding c last rfin).symm⟩
/-- The replacement in `d` of `topLowerBox d i hi`: equal to `topLowerBox d i hi` if it is already
right-extremal, and to the entry at row `rightMaxHeightAfter d i` in the final column of
`compTableauInf d` otherwise. -/
def replacementBox {m : ℕ} (d : Composition m) (i : Fin d.length) (hi : IsRightExtremalCol d i) :
    Fin m :=
  if IsRightExtremalBox d (topLowerBox d i hi) then topLowerBox d i hi
  else (compTableauInf d ⟨d.length - 1, Nat.sub_lt i.pos zero_lt_one⟩
    (rightMaxHeightAfter d i)).get (by
      apply compTableauInf_isSome_of_lt_prefixMaxHeight
      change rightMaxHeightAfter d i < prefixMaxHeight d (d.length - 1)
      rw [prefixMaxHeight_last d]
      exact lt_of_lt_of_le ((rightMaxHeightAfter_lt_iff_isRightExtremalCol d i).mpr hi)
        (blocksFun_le_maxHeight d i))
lemma replacementBox_of_isRightExtremalBox {m : ℕ} (d : Composition m) (i : Fin d.length)
    (hi : IsRightExtremalCol d i) (hre : IsRightExtremalBox d (topLowerBox d i hi)) :
    replacementBox d i hi = topLowerBox d i hi := ite_eq_left_iff.mpr fun h ↦ absurd hre h
/-- In the final column of `compTableauInf d`, row `rightMaxHeightAfter d i` always holds
`replacementBox d i hi`. -/
theorem compTableauInf_last_rightMaxHeightAfter_eq_replacementBox {m : ℕ} (d : Composition m)
    (i : Fin d.length) (hi : IsRightExtremalCol d i) :
    compTableauInf d ⟨d.length - 1, Nat.sub_lt i.pos zero_lt_one⟩ (rightMaxHeightAfter d i) =
      some (replacementBox d i hi) := by
  by_cases hre : IsRightExtremalBox d (topLowerBox d i hi)
  · rw [replacementBox_of_isRightExtremalBox d i hi hre, compTableauInf_eq_compTableauPrime]
    exact (compTableauPrime_eq_some_of_rightExtremal_lowerPart d
      (isInLowerPart_topLowerBox d i hi) hre _ _).mpr
      ⟨Fin.le_def.mpr (by dsimp only; have := i.isLt; omega), (rowOf_topLowerBox d i hi).symm⟩
  · simp only [replacementBox, hre, ↓reduceIte, Option.some_get]
lemma isRightExtremalBox_replacementBox {m : ℕ} (d : Composition m) (i : Fin d.length)
    (hi : IsRightExtremalCol d i) : IsRightExtremalBox d (replacementBox d i hi) :=
  (isRightExtremalBox_iff_mem_compTableauInf_last d i.pos _).mpr
    ⟨rightMaxHeightAfter d i, compTableauInf_last_rightMaxHeightAfter_eq_replacementBox d i hi⟩
private lemma finRowOf_topLowerBox {m : ℕ} (d : Composition m) (i : Fin d.length)
    (hi : IsRightExtremalCol d i) :
    finRowOf d (topLowerBox d i hi) = rightMaxHeightAfter d i := by_contra fun hne ↦ by
  have hlt : rowOf d (topLowerBox d i hi) < finRowOf d (topLowerBox d i hi) :=
    lt_of_le_of_ne (rowOf_le_finRowOf d _) (by rw [rowOf_topLowerBox]; exact Ne.symm hne)
  obtain ⟨s, hs_gt, _, hs_blk, _⟩ := exists_starSource_of_rowOf_lt_finRowOf d hlt
  have hblk_le := blocksFun_le_rightMaxHeightAfter d (colOf_topLowerBox d i hi ▸ hs_gt)
  rw [rowOf_topLowerBox] at hlt; omega
private lemma replacement_single_step {m : ℕ} (d : Composition m) {i : Fin d.length}
    (hi : IsRightExtremalCol d i) {x : Fin m} (hcol : i ≤ finColOf d x)
    (hrow : finRowOf d x = rightMaxHeightAfter d i) (hnot : ¬ IsRightExtremalBox d x) :
    let ci := rightMaxHeightAfter d i
    1 ≤ ci ∧ ∃ b' x' : Fin m,
      oneLine d x b' ∧ rowOf d b' + 1 = ci ∧ starLine d x' b' ∧
      (finColOf d x).val < (finColOf d x').val ∧ i ≤ finColOf d x' ∧ finRowOf d x' = ci ∧
      ∃ (u : ℕ) (cols : Fin (ci - u + 1) → Fin d.length) (hS : IsColumnStaircase d u ci cols),
        i < cols ⟨0, Nat.zero_lt_succ _⟩ ∧ x' = staircaseLeftBox d hS := by
  intro ci
  have hfc_ne : (finColOf d x).val + 1 ≠ d.length :=
    fun heq ↦ hnot ((isRightExtremalBox_iff_finColOf d x).mpr heq)
  have hj : (finColOf d x).val + 1 < d.length := by have := (finColOf d x).isLt; omega
  let j' : Fin d.length := ⟨(finColOf d x).val + 1, hj⟩
  have hi_lt_j' : i < j' := lt_of_le_of_lt hcol (by simp [j', Fin.lt_def])
  have hblk_ge : ci ≤ d.blocksFun j' := by
    have := finRowOf_le_blocksFun_succ hj; dsimp only [ci, j'] at hrow ⊢; omega
  have hblk : d.blocksFun j' = ci :=
    le_antisymm (blocksFun_le_rightMaxHeightAfter d hi_lt_j') hblk_ge
  let s_star : StarIdx d := ⟨j', hasLeftNeighbour_of_finRowOf_eq_blocksFun_succ hj
    (hrow.trans hblk.symm)⟩
  let b' := starTarget d s_star; let x' := starSource d s_star
  have hrow_b' : rowOf d b' + 1 = ci := by
    have hr : rowOf d b' = d.blocksFun j' - 1 := rowOf_starTarget d s_star
    have hpos := d.one_le_blocksFun j'; omega
  obtain ⟨⟨⟨u, d_S⟩, cols⟩, ⟨hS, t, ht⟩, _⟩ :=
    existsUnique_columnStaircase_of_hasLeftNeighbour d s_star.2
  dsimp only at hS t ht
  have hbt : d.blocksFun j' = u + t.val := by
    have h := (hS.2.2.2.1 t).1; rw [ht] at h; exact h
  have hlast_b : d.blocksFun (cols ⟨d_S - u, Nat.lt_succ_self _⟩) = u + (d_S - u) :=
    (hS.2.2.2.1 ⟨d_S - u, Nat.lt_succ_self _⟩).1
  have ht_le : j' ≤ cols ⟨d_S - u, Nat.lt_succ_self _⟩ := by
    have hmono := hS.2.2.1.monotone (show t ≤ ⟨d_S - u, Nat.lt_succ_self _⟩ from
      Fin.le_def.mpr (by dsimp only; have := t.isLt; omega))
    have ht' : cols t = j' := ht
    exact ht' ▸ hmono
  have hlast_le : d.blocksFun (cols ⟨d_S - u, Nat.lt_succ_self _⟩) ≤ ci :=
    blocksFun_le_rightMaxHeightAfter d (lt_of_lt_of_le hi_lt_j' ht_le)
  have hd_eq : d_S = ci := by have := t.isLt; have := hS.2.1; omega
  subst hd_eq; have ht_eq : t = ⟨ci - u, Nat.lt_succ_self _⟩ := Fin.ext (by dsimp only; omega)
  have hx'_eq : x' = staircaseLeftBox d hS := starSource_eq_staircaseLeftBox d hS s_star ht
  have hfc_lt : (finColOf d x).val < (finColOf d x').val := by
    rw [hx'_eq, finColOf_staircaseLeftBox]; have hrb := lt_staircaseRightBound d hS
    rw [show cols ⟨ci - u, Nat.lt_succ_self _⟩ = j' from ht_eq ▸ ht] at hrb; dsimp [j'] at hrb ⊢
    omega
  exact ⟨hblk ▸ d.one_le_blocksFun j', b', x',
    (oneLine_iff_coords d x b').mpr
      ⟨hj, colOf_starTarget d s_star, Or.inl ⟨hblk.trans hrow.symm, hrow_b'.trans hrow.symm⟩⟩,
    hrow_b', ⟨s_star, rfl, rfl⟩, hfc_lt, le_trans hcol (Fin.le_def.mpr (le_of_lt hfc_lt)),
    hx'_eq ▸ finRowOf_staircaseLeftBox d hS, u, cols, hS,
    (col_lt_staircase_zero_of_blocksFun_gt d hS
      ((rightMaxHeightAfter_lt_iff_isRightExtremalCol d i).mpr hi)
      ((ht_eq ▸ ht).symm ▸ hi_lt_j')).2, hx'_eq⟩
private lemma exists_replacement_chain_from {m : ℕ} (d : Composition m) {i : Fin d.length}
    (hi : IsRightExtremalCol d i) :
    ∀ (fuel : ℕ) (x : Fin m), d.length - (finColOf d x).val ≤ fuel →
      i ≤ finColOf d x → finRowOf d x = rightMaxHeightAfter d i → ¬ IsRightExtremalBox d x →
      let ci := rightMaxHeightAfter d i
      ∃ s : ℕ, 0 < s ∧ ∃ (b_seq : Fin (s + 1) → Fin m) (b'_seq : Fin s → Fin m),
        b_seq ⟨0, Nat.zero_lt_succ s⟩ = x ∧
        (∀ t : Fin s,
          ¬ IsRightExtremalBox d (b_seq ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) ∧
          oneLine d (b_seq ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) (b'_seq t) ∧
          rowOf d (b'_seq t) + 1 = ci ∧
          starLine d (b_seq ⟨t.val + 1, Nat.add_lt_add_right t.isLt 1⟩) (b'_seq t) ∧
          ∃ (u : ℕ) (cols : Fin (ci - u + 1) → Fin d.length) (hS : IsColumnStaircase d u ci cols),
            i < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
            b_seq ⟨t.val + 1, Nat.add_lt_add_right t.isLt 1⟩ = staircaseLeftBox d hS) ∧
        ∃ (u : ℕ) (cols : Fin (ci - u + 1) → Fin d.length)
          (hS_end : IsRightExtremalStaircase d u ci cols),
          i < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
          b_seq ⟨s, Nat.lt_succ_self s⟩ = staircaseLeftBox d hS_end.1 ∧
          IsRightExtremalBox d (b_seq ⟨s, Nat.lt_succ_self s⟩)
  | 0, x, hfuel, _, _, _ => absurd (finColOf d x).isLt (by omega)
  | fuel + 1, x, hfuel, hcol, hrow, hnot => by
    obtain ⟨_, b₁', x₁, hone₁, hrow₁, hstar₁, hfc_lt, hcol₁, hrow_x₁, u₁, cols₁, hS₁, hi_lt0,
      hx₁_eq⟩ := replacement_single_step d hi hcol hrow hnot
    by_cases hre₁ : IsRightExtremalBox d x₁
    · refine ⟨1, zero_lt_one, ![x, x₁], ![b₁'], rfl, fun t ↦ ?_, u₁, cols₁,
        (isRightExtremalBox_staircaseLeftBox_iff d hS₁).mp (hx₁_eq ▸ hre₁), hi_lt0, hx₁_eq, hre₁⟩
      obtain rfl := Subsingleton.elim t 0
      exact ⟨hnot, hone₁, hrow₁, hstar₁, u₁, cols₁, hS₁, hi_lt0, hx₁_eq⟩
    · obtain ⟨s', _, b_tail, b'_tail, hb0_tail, hsteps_tail, u_e, cols_e, hS_e, hi_e, hbe,
        hre_e⟩ := exists_replacement_chain_from d hi fuel x₁
          (by have := (finColOf d x₁).isLt; omega) hcol₁ hrow_x₁ hre₁
      let b_seq : Fin (s' + 1 + 1) → Fin m := Fin.cons x b_tail
      have hb_end : b_seq ⟨s' + 1, Nat.lt_succ_self _⟩ = b_tail ⟨s', Nat.lt_succ_self _⟩ := rfl
      refine ⟨s' + 1, Nat.succ_pos s', b_seq, Fin.cons b₁' b'_tail, rfl, fun t ↦ ?_,
        u_e, cols_e, hS_e, hi_e, hb_end.trans hbe, hb_end ▸ hre_e⟩
      rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t', rfl⟩
      · refine ⟨hnot, hone₁, hrow₁, ?_, u₁, cols₁, hS₁, hi_lt0, ?_⟩
        · change starLine d (b_tail ⟨0, _⟩) b₁'; rwa [hb0_tail]
        · change b_tail ⟨0, _⟩ = _; rwa [hb0_tail]
      · exact hsteps_tail t'
private lemma compTableauInf_last_staircaseLeftBox {m : ℕ} {c : Composition m} (h0 : 0 < c.length)
    {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length} (hS : IsRightExtremalStaircase c u d cols) :
    compTableauInf c ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩ d =
      some (staircaseLeftBox c hS.1) := by
  have hrb := (staircaseRightBound_eq_length_iff c hS.1).mpr hS
  rw [show (⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩ : Fin c.length) =
    ⟨staircaseRightBound c hS.1 - 1, by
      have := lt_staircaseRightBound c hS.1
      have := staircaseRightBound_le_length c hS.1; omega⟩ from Fin.ext (by dsimp only; omega)]
  exact compTableauInf_staircaseRightBound_pred c hS.1
/-- When `topLowerBox d i hi` is not right-extremal in `d`, a finite chain of $1$-lines into row
`rightMaxHeightAfter d i - 1` and $\ast$-lines from column staircases of depth
`rightMaxHeightAfter d i` terminates at `replacementBox d i hi`, which is `staircaseLeftBox` of a
right-extremal column staircase of depth `rightMaxHeightAfter d i`. -/
theorem exists_replacement_chain {m : ℕ} (d : Composition m) (i : Fin d.length)
    (hi : IsRightExtremalCol d i) (hnot : ¬ IsRightExtremalBox d (topLowerBox d i hi)) :
    let ci := rightMaxHeightAfter d i
    1 ≤ ci ∧ ∃ s : ℕ, 0 < s ∧ ∃ (b_seq : Fin (s + 1) → Fin m) (b'_seq : Fin s → Fin m),
      b_seq ⟨0, Nat.zero_lt_succ s⟩ = topLowerBox d i hi ∧
      b_seq ⟨s, Nat.lt_succ_self s⟩ = replacementBox d i hi ∧
      (∀ t : Fin s,
        ¬ IsRightExtremalBox d (b_seq ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) ∧
        oneLine d (b_seq ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩) (b'_seq t) ∧
        rowOf d (b'_seq t) + 1 = ci ∧
        starLine d (b_seq ⟨t.val + 1, Nat.add_lt_add_right t.isLt 1⟩) (b'_seq t) ∧
        ∃ (u : ℕ) (cols : Fin (ci - u + 1) → Fin d.length) (hS : IsColumnStaircase d u ci cols),
          i < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
          b_seq ⟨t.val + 1, Nat.add_lt_add_right t.isLt 1⟩ = staircaseLeftBox d hS) ∧
      ∃ (u : ℕ) (cols : Fin (ci - u + 1) → Fin d.length)
        (hS_end : IsRightExtremalStaircase d u ci cols),
        i < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
        b_seq ⟨s, Nat.lt_succ_self s⟩ = staircaseLeftBox d hS_end.1 ∧
        IsRightExtremalBox d (b_seq ⟨s, Nat.lt_succ_self s⟩) := by
  let b₀ := topLowerBox d i hi
  have hcol₀ : i ≤ finColOf d b₀ := colOf_topLowerBox d i hi ▸ colOf_le_finColOf d b₀
  have hrow₀ := finRowOf_topLowerBox d i hi
  obtain ⟨s, hs, b_seq, b'_seq, hb0, hsteps, u_e, cols_e, hS_e, hi_e, hbe, hre_e⟩ :=
    exists_replacement_chain_from d hi d.length b₀ (Nat.sub_le _ _) hcol₀ hrow₀ hnot
  have htab_end : compTableauInf d ⟨d.length - 1, Nat.sub_lt i.pos zero_lt_one⟩
      (rightMaxHeightAfter d i) = some (b_seq ⟨s, Nat.lt_succ_self s⟩) :=
    hbe ▸ compTableauInf_last_staircaseLeftBox i.pos hS_e
  rw [compTableauInf_last_rightMaxHeightAfter_eq_replacementBox d i hi] at htab_end
  exact ⟨(replacement_single_step d hi hcol₀ hrow₀ hnot).1, s, hs, b_seq, b'_seq, hb0,
    Option.some.inj htab_end.symm, hsteps, u_e, cols_e, hS_e, hi_e, hbe, hre_e⟩
/-- When `dropLastComp c` is followed by a strictly taller rightmost column and `topLowerBox` is
not right-extremal in `dropLastComp c`, its replacement `replacementBox` is joined to row
`rightMaxHeightAfter` of the rightmost column by a strictly down-going $1$-line. -/
theorem oneLine_downGoing_lastCol_of_replacement (c : Composition n) (h : 1 < c.length)
    (htall : maxHeight (dropLastComp c (Nat.lt_trans zero_lt_one h)) <
      c.blocksFun ⟨c.length - 1, Nat.sub_lt (Nat.lt_trans zero_lt_one h) zero_lt_one⟩)
    (i : Fin (dropLastComp c (Nat.lt_trans zero_lt_one h)).length)
    (hi : IsRightExtremalCol (dropLastComp c (Nat.lt_trans zero_lt_one h)) i)
    (hnot : ¬ IsRightExtremalBox (dropLastComp c (Nat.lt_trans zero_lt_one h))
      (topLowerBox (dropLastComp c (Nat.lt_trans zero_lt_one h)) i hi)) :
    let h0 := Nat.lt_trans zero_lt_one h; let d := dropLastComp c h0
    let pb := prefixBox c (c.length - 1) (Nat.sub_le _ _)
    let last : Fin c.length := ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩
    let ci := rightMaxHeightAfter d i
    oneLine c (pb (replacementBox d i hi)) (c.embedding last ⟨ci, lt_trans
      (lt_of_lt_of_le ((rightMaxHeightAfter_lt_iff_isRightExtremalCol d i).mpr hi)
        (blocksFun_le_maxHeight d i)) htall⟩) ∧
    rowOf c (pb (replacementBox d i hi)) < ci := by
  intro h0 d pb last ci
  have htab : compTableauInf d ⟨c.length - 2, by rw [dropLastComp_length]; omega⟩ ci =
      some (replacementBox d i hi) := by
    convert compTableauInf_last_rightMaxHeightAfter_eq_replacementBox d i hi using 2
    ext; dsimp only; rw [dropLastComp_length]; omega
  obtain ⟨_, _, _, hone⟩ := oneLine_prefixBox_iff_of_tall c h htall htab
  obtain ⟨_, _, _, _, _, _, hrep_eq, _, u_e, cols_e, hS_e, _, hbe, _⟩ :=
    exists_replacement_chain d i hi hnot
  refine ⟨(hone _).mpr ⟨colOf_embedding c last _, rowOf_embedding c last _⟩, ?_⟩
  rw [show rowOf c (pb (replacementBox d i hi)) = rowOf d (replacementBox d i hi) from
    rowOf_prefixBox c (Nat.sub_le _ _) _, ← hrep_eq, hbe, (staircaseLeftBox_coords d hS_e.1).2]
  have := hS_e.1.1; have := hS_e.1.2.1; omega
/-- Characterization of boxes occurring as `staircaseLeftBox` of a maximal column staircase of
`c`: they are precisely the boxes shifting downward (`rowOf c b < finRowOf c b`) in $\mathscr{T}'$.
-/
theorem exists_staircaseLeftBox_iff_rowOf_lt_finRowOf (c : Composition n) (b : Fin n) :
    (∃ (u d : ℕ) (cols : Fin (d - u + 1) → Fin c.length) (hS : IsColumnStaircase c u d cols),
      b = staircaseLeftBox c hS) ↔ rowOf c b < finRowOf c b := by
  refine ⟨fun ⟨u, d, cols, hS, hb⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · rw [hb, (staircaseLeftBox_coords c hS).2, finRowOf_staircaseLeftBox c hS]
    have := hS.1; have := hS.2.1; omega
  · obtain ⟨s, _, _, _, hsrc⟩ := exists_starSource_of_rowOf_lt_finRowOf c hlt
    obtain ⟨⟨⟨u, d⟩, cols⟩, ⟨hS, t, ht⟩, _⟩ :=
      existsUnique_columnStaircase_of_hasLeftNeighbour c s.2
    exact ⟨u, d, cols, hS, hsrc.symm.trans (starSource_eq_staircaseLeftBox c hS s ht)⟩
/-- Complete classification of right-extremal boxes in `c`: either `staircaseLeftBox` of a
right-extremal column staircase, or a box in the lower part of a right-extremal column `i` other
than the top box when a right-extremal staircase of depth `rightMaxHeightAfter c i` exists. -/
theorem isRightExtremalBox_iff_classification (c : Composition n) (b : Fin n) :
    IsRightExtremalBox c b ↔
      (∃ (u d : ℕ) (cols : Fin (d - u + 1) → Fin c.length)
        (hS : IsRightExtremalStaircase c u d cols), b = staircaseLeftBox c hS.1) ∨
      (∃ i : Fin c.length, IsRightExtremalCol c i ∧ IsInLowerPart c i b ∧
        ¬ (rowOf c b = rightMaxHeightAfter c i ∧
          ∃ (u : ℕ) (cols : Fin (rightMaxHeightAfter c i - u + 1) → Fin c.length),
            IsRightExtremalStaircase c u (rightMaxHeightAfter c i) cols ∧
            i < cols ⟨0, Nat.zero_lt_succ _⟩)) := by
  refine ⟨fun hre ↦ ?_, fun hcases ↦ ?_⟩
  · rcases lt_or_eq_of_le (rowOf_le_finRowOf c b) with hlt | heq
    · obtain ⟨u, d, cols, hS, hb⟩ := (exists_staircaseLeftBox_iff_rowOf_lt_finRowOf c b).mpr hlt
      exact Or.inl ⟨u, d, cols, (isRightExtremalBox_staircaseLeftBox_iff c hS).mp (hb ▸ hre), hb⟩
    · let i := colOf c b; have hfc := (isRightExtremalBox_iff_finColOf c b).mp hre
      have hprop : ∀ j : Fin c.length, i ≤ j →
          compTableauInf c j (rowOf c b) = some b := fun j hij ↦
        let ⟨r', hr₁, hr₂, hr'⟩ := compTableauInf_lt_finColOf c hij
          (Fin.le_def.mpr (by have := j.isLt; omega))
        by rwa [show r' = rowOf c b by omega] at hr'
      have hrm_le : rightMaxHeightAfter c i ≤ rowOf c b := rightMaxHeightAfter_def c i ▸
        Finset.sup_le fun j hj ↦ by
          have hij : i < j := (Finset.mem_filter.mp hj).2
          have hj_pos : 0 < j.val := lt_of_le_of_lt (Nat.zero_le _) hij
          have hj_lt : j.val - 1 + 1 < c.length := by have := j.isLt; omega
          have hj_eq : j = ⟨j.val - 1 + 1, hj_lt⟩ := Fin.ext (by dsimp; omega)
          have hprev := hprop ⟨j.val - 1, by omega⟩
            (Fin.le_def.mpr (by dsimp only; have : i.val < j.val := hij; omega))
          rcases compTableauInf_step_row c hj_lt hprev (hj_eq ▸ hprop j (le_of_lt hij)) with
            ⟨_, hblk, _⟩ | ⟨hr_eq, _, _⟩
          exacts [by rwa [← hj_eq] at hblk, by omega]
      refine Or.inr ⟨i, (rightMaxHeightAfter_lt_iff_isRightExtremalCol c i).mp
        (lt_of_le_of_lt hrm_le (rowOf_lt_blocksFun c b)), ⟨rfl, hrm_le⟩, ?_⟩
      rintro ⟨hrow_eq, u, cols, hRE, _⟩
      have hfc' := (isRightExtremalBox_iff_finColOf c _).mp hRE.isRightExtremalBox_staircaseLeftBox
      have hbeq : b = staircaseLeftBox c hRE.1 := finColOf_finRowOf_injective c
        (Fin.ext (by omega))
        (heq.symm.trans (hrow_eq.trans (finRowOf_staircaseLeftBox c hRE.1).symm))
      rw [hbeq, (staircaseLeftBox_coords c hRE.1).2] at hrow_eq
      have := hRE.1.1; have := hRE.1.2.1; omega
  · rcases hcases with ⟨u, d, cols, hS, rfl⟩ | ⟨i, hi, hb, hnot⟩
    · exact hS.isRightExtremalBox_staircaseLeftBox
    · by_contra hnot_re
      obtain ⟨j, hij, hbj, _⟩ := (isRightExtremalBox_lowerPart_iff c i hb).not_left.mp hnot_re
      have hrow_eq := le_antisymm (hbj ▸ blocksFun_le_rightMaxHeightAfter c hij) hb.2
      have hb_top : b = topLowerBox c i hi := eq_of_colOf_eq_of_rowOf_eq c
        (hb.1.trans (colOf_topLowerBox c i hi).symm)
        (hrow_eq.trans (rowOf_topLowerBox c i hi).symm)
      obtain ⟨_, _, _, _, _, _, _, _, u_e, cols_e, hS_e, hi_e, _, _⟩ :=
        exists_replacement_chain c i hi (hb_top ▸ hnot_re)
      exact hnot ⟨hrow_eq, u_e, cols_e, hS_e, hi_e⟩
/-- Complete characterization of `compMap c h0 le_rfl r` across all `0`-indexed rows `r`. -/
theorem compMap_characterization (c : Composition n) (h0 : 0 < c.length) (r : ℕ) :
    (∀ hr : r < maxHeight c,
      let ct := rightmostColGt c hr
      let b_ct := c.embedding ct ⟨r, lt_blocksFun_rightmostColGt c hr⟩
      (IsRightExtremalBox c b_ct →
        compMap c h0 le_rfl r = some (Fin.cast c.sizeUpTo_length.symm b_ct)) ∧
      (¬ IsRightExtremalBox c b_ct →
        ∃ (u : ℕ) (cols : Fin (r - u + 1) → Fin c.length)
          (hS : IsRightExtremalStaircase c u r cols),
          compMap c h0 le_rfl r =
            some (Fin.cast c.sizeUpTo_length.symm (staircaseLeftBox c hS.1)))) ∧
    (r = maxHeight c → compMap c h0 le_rfl r = none ∨
      ∃ (u : ℕ) (cols : Fin (maxHeight c - u + 1) → Fin c.length)
        (hS : IsRightExtremalStaircase c u (maxHeight c) cols),
        compMap c h0 le_rfl r =
          some (Fin.cast c.sizeUpTo_length.symm (staircaseLeftBox c hS.1))) ∧
    (maxHeight c < r → compMap c h0 le_rfl r = none) := by
  have hcm_iff : ∀ (k : ℕ) (x : Fin n),
      compMap c h0 le_rfl k = some (Fin.cast c.sizeUpTo_length.symm x) ↔
        compTableauInf c ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩ k = some x :=
    fun k x ↦ compMap_last_eq_some_iff c h0 k (Fin.cast c.sizeUpTo_length.symm x)
  refine ⟨fun hr ↦ ?_, fun hrmax ↦ ?_, fun hrgt ↦
    compMap_eq_none_of_prefixMaxHeight_lt c h0 le_rfl (by rwa [prefixMaxHeight_last c])⟩
  · intro ct b_ct
    have hi_ct := isRightExtremalCol_rightmostColGt c hr
    have hrow_bct : rowOf c b_ct = r := rowOf_embedding c ct ⟨r, lt_blocksFun_rightmostColGt c hr⟩
    have hb_ct : IsInLowerPart c ct b_ct := ⟨colOf_embedding c ct _,
      hrow_bct.symm ▸ rightMaxHeightAfter_rightmostColGt_le c hr⟩
    refine ⟨fun hre ↦ (hcm_iff r b_ct).mpr ?_, fun hnot ↦ ?_⟩
    · rw [compTableauInf_eq_compTableauPrime]
      exact (compTableauPrime_eq_some_of_rightExtremal_lowerPart c hb_ct hre _ _).mpr
        ⟨Fin.le_def.mpr (by dsimp only; have := ct.isLt; omega), hrow_bct.symm⟩
    · obtain ⟨j, hctj, hbj, _⟩ :=
        (isRightExtremalBox_lowerPart_iff c ct hb_ct).not_left.mp hnot
      have hrm_eq : rightMaxHeightAfter c ct = r := le_antisymm
        (rightMaxHeightAfter_rightmostColGt_le c hr)
        (hrow_bct ▸ hbj ▸ blocksFun_le_rightMaxHeightAfter c hctj)
      have htop_eq : b_ct = topLowerBox c ct hi_ct := eq_of_colOf_eq_of_rowOf_eq c
        ((colOf_embedding c ct _).trans (colOf_topLowerBox c ct hi_ct).symm)
        (hrow_bct.trans ((rowOf_topLowerBox c ct hi_ct).trans hrm_eq).symm)
      have aux : ∀ d₀, rightMaxHeightAfter c ct = d₀ →
          ∃ (u : ℕ) (cols : Fin (d₀ - u + 1) → Fin c.length)
            (hS : IsRightExtremalStaircase c u d₀ cols), compMap c h0 le_rfl d₀ =
              some (Fin.cast c.sizeUpTo_length.symm (staircaseLeftBox c hS.1)) := by
        rintro _ rfl
        obtain ⟨_, _, _, _, _, _, hrep_eq, _, u_e, cols_e, hS_e, _, hbe, _⟩ :=
          exists_replacement_chain c ct hi_ct (htop_eq ▸ hnot)
        have htab := compTableauInf_last_rightMaxHeightAfter_eq_replacementBox c ct hi_ct
        rw [← hrep_eq, hbe] at htab; exact ⟨u_e, cols_e, hS_e, (hcm_iff _ _).mpr htab⟩
      exact aux r hrm_eq
  · subst hrmax
    cases hcm : compMap c h0 le_rfl (maxHeight c) with
    | none => exact Or.inl rfl
    | some y =>
      let x := prefixBox c c.length le_rfl y
      have hy_eq : y = Fin.cast c.sizeUpTo_length.symm x := Fin.ext rfl
      have htab := (hcm_iff (maxHeight c) x).mp (hy_eq ▸ hcm)
      have hfc_le : c.length - 1 ≤ (finColOf c x).val :=
        le_finColOf_of_compTableauInf_eq_some htab
      have hfc : finColOf c x = ⟨c.length - 1, Nat.sub_lt h0 zero_lt_one⟩ :=
        Fin.ext (by have := (finColOf c x).isLt; dsimp; omega)
      have hfr : finRowOf c x = maxHeight c :=
        (compTableauInf_eq_some_finColOf_iff.mp (hfc ▸ htab)).symm
      obtain ⟨u, d, cols, hS, hx_eq⟩ := (exists_staircaseLeftBox_iff_rowOf_lt_finRowOf c x).mpr
        (hfr.symm ▸ lt_of_lt_of_le (rowOf_lt_blocksFun c x) (blocksFun_le_maxHeight c (colOf c x)))
      obtain rfl : d = maxHeight c := (finRowOf_staircaseLeftBox c hS).symm.trans (hx_eq ▸ hfr)
      exact Or.inr ⟨u, cols, (isRightExtremalBox_staircaseLeftBox_iff c hS).mp
        (hx_eq ▸ (isRightExtremalBox_iff_finColOf c x).mpr (by rw [hfc]; dsimp; omega)),
        by rw [← hx_eq, ← hy_eq]⟩
/-- Restricting `c` to its first `(finColOf c b).val + 1` columns makes `b` right-extremal
in the prefix diagram. -/
theorem isRightExtremalBox_in_prefixComp_finColOf (c : Composition n) (b : Fin n) :
    let m := (finColOf c b).val + 1
    let hm : m ≤ c.length := Nat.succ_le_of_lt (finColOf c b).isLt
    ∃ bp : Fin (c.sizeUpTo m),
      prefixBox c m hm bp = b ∧ IsRightExtremalBox (prefixComp c m hm) bp := by
  intro m hm
  obtain ⟨bp, hbp⟩ :=
    exists_prefixBox_of_colOf_lt c hm (Nat.lt_succ_of_le (colOf_le_finColOf c b))
  have hp_pos : 0 < (prefixComp c m hm).length := by rw [prefixComp_length]; exact Nat.succ_pos _
  let j_last : Fin (prefixComp c m hm).length :=
    ⟨(prefixComp c m hm).length - 1, Nat.sub_lt hp_pos zero_lt_one⟩
  refine ⟨bp, hbp, (isRightExtremalBox_iff_mem_compTableauInf_last
    (prefixComp c m hm) hp_pos bp).mpr ⟨finRowOf c b, ?_⟩⟩
  have hmap := compTableauInf_prefixComp c hm j_last (finRowOf c b)
  have hcol_eq : (⟨j_last.val, lt_of_lt_of_le j_last.isLt (by rw [prefixComp_length]; exact hm)⟩ :
      Fin c.length) = finColOf c b :=
    Fin.ext (by dsimp only [j_last, m]; rw [prefixComp_length]; omega)
  rw [hcol_eq, compTableauInf_finColOf_finRowOf c b] at hmap
  cases h : compTableauInf (prefixComp c m hm) j_last (finRowOf c b) with
  | none => rw [h] at hmap; exact absurd hmap (by simp)
  | some z =>
    rw [h, Option.map_some, ← hbp] at hmap
    exact congrArg some (prefixBox_injective c m hm (Option.some.inj hmap))
/-- Unified profile decomposition for every box `b` of `c` in $\mathscr{T}'$: either `b` is
`staircaseLeftBox` of a maximal column staircase of `c` and follows its profile staircase, or
`finRowOf c b = rowOf c b` and `b` follows a flat profile along `rowOf c b` from `colOf c b` to
`finColOf c b`. -/
theorem exists_profile_of_box (c : Composition n) (b : Fin n) :
    (∃ (u d : ℕ) (cols : Fin (d - u + 1) → Fin c.length) (hS : IsColumnStaircase c u d cols),
      b = staircaseLeftBox c hS ∧ d = finRowOf c b ∧
      staircaseRightBound c hS = (finColOf c b).val + 1 ∧
      ∀ (j : Fin c.length) (r : ℕ), compTableauPrime c j r = some b ↔
        ∃ idx : Fin (d - u + 2), r = u - 1 + idx.val ∧
          staircaseProfile c hS ⟨idx.val, by omega⟩ ≤ j.val ∧
          j.val < staircaseProfile c hS ⟨idx.val + 1, by omega⟩) ∨
    ((¬ ∃ (u d : ℕ) (cols : Fin (d - u + 1) → Fin c.length) (hS : IsColumnStaircase c u d cols),
        b = staircaseLeftBox c hS) ∧ finRowOf c b = rowOf c b ∧
      ∀ (j : Fin c.length) (r : ℕ),
        compTableauPrime c j r = some b ↔ colOf c b ≤ j ∧ j ≤ finColOf c b ∧ r = rowOf c b) := by
  rcases lt_or_eq_of_le (rowOf_le_finRowOf c b) with hlt | heq
  · obtain ⟨u, d, cols, hS, hb⟩ := (exists_staircaseLeftBox_iff_rowOf_lt_finRowOf c b).mpr hlt
    have hrb : staircaseRightBound c hS = (finColOf c b).val + 1 := by
      have hfc := congrArg Fin.val (hb ▸ finColOf_staircaseLeftBox c hS)
      dsimp only at hfc; have := lt_staircaseRightBound c hS; omega
    exact Or.inl ⟨u, d, cols, hS, hb, (finRowOf_staircaseLeftBox c hS).symm.trans (hb ▸ rfl), hrb,
      fun j r ↦ hb ▸ compTableauPrime_eq_some_staircaseLeftBox_iff c hS j r⟩
  · refine Or.inr ⟨fun hex ↦
        by have := (exists_staircaseLeftBox_iff_rowOf_lt_finRowOf c b).mp hex; omega,
      heq.symm, fun j r ↦ ?_⟩
    rw [← compTableauInf_eq_compTableauPrime]
    have hflat : ∀ k : Fin c.length, colOf c b ≤ k → k ≤ finColOf c b →
        compTableauInf c k (rowOf c b) = some b := fun k hk₁ hk₂ ↦ by
      obtain ⟨r', hr₁, hr₂, hr'⟩ := compTableauInf_lt_finColOf c hk₁ hk₂
      rwa [show r' = rowOf c b by omega] at hr'
    exact ⟨fun hjr ↦ ⟨(compTableauInf_mem_implies_colOf_le c hjr).1,
        le_finColOf_of_compTableauInf_eq_some hjr,
        compTableauInf_col_injective c j hjr (hflat j
          (compTableauInf_mem_implies_colOf_le c hjr).1
          (le_finColOf_of_compTableauInf_eq_some hjr))⟩,
      fun ⟨hj₁, hj₂, hr⟩ ↦ hr ▸ hflat j hj₁ hj₂⟩
end ReplacementAndClassification

/-! ### Concrete Examples and Counterexample Witnesses -/

section Examples
/-- The composition $(1, 1)$ of $2$. -/
def comp11 : Composition 2 := ⟨[1, 1], by decide, by decide⟩
/-- The composition $(2, 1, 1)$ of $4$. -/
def comp211 : Composition 4 := ⟨[2, 1, 1], by decide, by decide⟩
/-- The composition $(3, 1, 2, 1, 2)$ of $9$. -/
def comp31212 : Composition 9 := ⟨[3, 1, 2, 1, 2], by decide, by decide⟩
/-- The composition $(3, 1, 2, 1, 2, 1, 2)$ of $12$. -/
def comp3121212 : Composition 12 := ⟨[3, 1, 2, 1, 2, 1, 2], by decide, by decide⟩
private lemma mk_rightExtremalStaircase_11 {n : ℕ} (c : Composition n) (k : Fin c.length)
    (hk_last : k.val + 1 = c.length) (hblk : c.blocksFun k = 1) (hln : HasLeftNeighbour c k) :
    IsRightExtremalStaircase c 1 1 (fun _ ↦ k) :=
  ⟨⟨le_rfl, le_rfl, fun a b hab ↦ absurd hab (by have := a.isLt; have := b.isLt; omega),
    fun t ↦ ⟨by rw [Nat.lt_one_iff.mp t.isLt]; exact hblk, hln⟩,
    fun t ↦ absurd t.isLt (by omega), fun h2 ↦ by omega,
    fun ⟨i', hi', _⟩ ↦ by have : k.val < i'.val := hi'; have := i'.isLt; omega⟩,
   fun j hj ↦ by have : k.val < j.val := hj; have := j.isLt; omega⟩
private lemma mk_columnStaircase_12_adj {n : ℕ} (c : Composition n) (k₁ k₂ : Fin c.length)
    (hk : k₂.val = k₁.val + 1) (hb₁ : c.blocksFun k₁ = 1) (hl₁ : HasLeftNeighbour c k₁)
    (hb₂ : c.blocksFun k₂ = 2) (hl₂ : HasLeftNeighbour c k₂)
    (hno3 : ∀ i' : Fin c.length, k₂ < i' → c.blocksFun i' ≠ 3) :
    IsColumnStaircase c 1 2 (fun t : Fin 2 ↦ if t.val = 0 then k₁ else k₂) :=
  ⟨le_rfl, by omega,
    fun a b hab ↦ by
      have : a.val < b.val := hab; have ha := a.isLt; have hb := b.isLt
      simp only [show a.val = 0 by omega, show b.val = 1 by omega, ↓reduceIte, one_ne_zero]
      exact Fin.lt_def.mpr (by omega),
    fun t ↦ by
      have ht := t.isLt
      rcases (by omega : t.val = 0 ∨ t.val = 1) with h | h <;>
        simp only [h, ↓reduceIte, one_ne_zero]; exacts [⟨hb₁, hl₁⟩, ⟨hb₂, hl₂⟩],
    fun t m hm₁ hm₂ ↦ by
      have ht : t.val = 0 := by have := t.isLt; omega
      simp only [ht, ↓reduceIte] at hm₁ hm₂
      have : k₁.val < m.val := hm₁; have : m.val < k₂.val := hm₂; omega,
    fun h2 ↦ by omega, fun ⟨i', hi', hbi', _⟩ ↦ hno3 i' hi' hbi'⟩
private lemma mk_rightExtremalStaircase_12_adj {n : ℕ} (c : Composition n) (k₁ k₂ : Fin c.length)
    (hk : k₂.val = k₁.val + 1) (hk₂ : k₂.val + 1 = c.length) (hb₁ : c.blocksFun k₁ = 1)
    (hl₁ : HasLeftNeighbour c k₁) (hb₂ : c.blocksFun k₂ = 2) (hl₂ : HasLeftNeighbour c k₂) :
    IsRightExtremalStaircase c 1 2 (fun t : Fin 2 ↦ if t.val = 0 then k₁ else k₂) :=
  ⟨mk_columnStaircase_12_adj c k₁ k₂ hk hb₁ hl₁ hb₂ hl₂ (fun i' hi' ↦ by
      have : k₂.val < i'.val := hi'; have := i'.isLt; omega),
   fun j hj ↦ by
     simp only [show (2 - 1 : ℕ) ≠ 0 by omega, ↓reduceIte] at hj
     have : k₂.val < j.val := hj; have := j.isLt; omega⟩
private lemma staircaseLeftBox_eq_of_boxAt {n : ℕ} {c : Composition n} {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    (p : Fin c.length) (hp_lt : p < cols ⟨0, Nat.zero_lt_succ _⟩)
    (hp_adj : (cols ⟨0, Nat.zero_lt_succ _⟩).val = p.val + 1) (hp_ge : u ≤ c.blocksFun p)
    {b : Fin n} (hbx : boxAt c p (u - 1) = some b) : staircaseLeftBox c hS = b := by
  have hlt := staircaseLeftCol_lt c hS
  have hlc : staircaseLeftCol c hS = p := le_antisymm (Fin.le_def.mpr (by omega))
    (by_contra fun h ↦ absurd (blocksFun_lt_of_between_staircaseLeftCol c hS (not_le.mp h) hp_lt)
      (not_lt.mpr hp_ge))
  have hc := (boxAt_eq_some_iff c p (u - 1) b).mp hbx
  exact eq_of_colOf_eq_of_rowOf_eq c
    ((staircaseLeftBox_coords c hS).1.trans (hlc.trans hc.1.symm))
    ((staircaseLeftBox_coords c hS).2.trans hc.2.symm)
private lemma topLowerBox_eq_not_re_of_boxAt {n : ℕ} {c : Composition n} {i j : Fin c.length}
    (hi : IsRightExtremalCol c i) {b : Fin n} (hbx : boxAt c i (rightMaxHeightAfter c i) = some b)
    (hij : i < j) (hbj : c.blocksFun j = rightMaxHeightAfter c i) (hln : HasLeftNeighbour c j) :
    topLowerBox c i hi = b ∧ ¬ IsRightExtremalBox c b := by
  have hc := (boxAt_eq_some_iff c i _ b).mp hbx
  have htop : topLowerBox c i hi = b := eq_of_colOf_eq_of_rowOf_eq c
    ((colOf_topLowerBox c i hi).trans hc.1.symm) ((rowOf_topLowerBox c i hi).trans hc.2.symm)
  exact ⟨htop, fun hre ↦ (isRightExtremalBox_lowerPart_iff c i
    (htop ▸ isInLowerPart_topLowerBox c i hi)).mp hre ⟨j, hij, hbj.trans hc.2.symm, hln⟩⟩
private lemma replacementBox_eq_of_staircase {n : ℕ} {c : Composition n} {i : Fin c.length}
    (hi : IsRightExtremalCol c i) {u d : ℕ} {cols : Fin (d - u + 1) → Fin c.length}
    (hS : IsRightExtremalStaircase c u d cols) (hd : rightMaxHeightAfter c i = d) :
    replacementBox c i hi = staircaseLeftBox c hS.1 := by
  have ht1 := compTableauInf_last_rightMaxHeightAfter_eq_replacementBox c i hi; rw [hd] at ht1
  exact Option.some.inj (ht1.symm.trans (compTableauInf_last_staircaseLeftBox i.pos hS))
/-- On $(1, 1)$, `maxHeight comp11 = 1` and `compMap` at row `maxHeight comp11` is `some ⟨0, _⟩`
(coming from the right-extremal column staircase formed by the second column). -/
theorem example11_compMap_at_maxHeight :
    maxHeight comp11 = 1 ∧ compMap comp11 (by decide : 0 < comp11.length) le_rfl 1 =
      some (Fin.cast comp11.sizeUpTo_length.symm 0) := by
  have hS := mk_rightExtremalStaircase_11 comp11 ⟨1, by decide⟩ (by decide) (by decide)
    ⟨⟨0, by decide⟩, by decide, by decide⟩
  have hlb := staircaseLeftBox_eq_of_boxAt hS.1 ⟨0, by decide⟩ (by decide) (by decide) (by decide)
    (by decide : boxAt comp11 ⟨0, by decide⟩ 0 = some 0)
  have htab : compTableauInf comp11 ⟨comp11.length - 1, by decide⟩ 1 = some 0 :=
    hlb ▸ compTableauInf_last_staircaseLeftBox (by decide : 0 < comp11.length) hS
  exact ⟨by rw [maxHeight_def, heightSet_def]; decide,
    (compMap_last_eq_some_iff comp11 (by decide) 1 _).mpr htab⟩
/-- Counterexample showing why `IsInLowerPart` cannot be omitted in
`compTableauPrime_eq_some_of_rightExtremal_lowerPart`: on $(1, 2, 1)$, box `1` ($b(2)$) is
right-extremal and lies in the right-extremal column `1` ($C_2$) at row `0` ($R_1$), but does not
lie in $C_2^L$ and shifts to row `1` ($R_2$) in column `2` ($C_3$) of $\mathscr{T}'$. -/
theorem comp121_not_flat_without_lowerPart :
    IsRightExtremalCol comp121 ⟨1, by decide⟩ ∧ colOf comp121 1 = ⟨1, by decide⟩ ∧
    rowOf comp121 1 = 0 ∧ IsRightExtremalBox comp121 1 ∧
    ¬ IsInLowerPart comp121 ⟨1, by decide⟩ 1 ∧
    compTableauPrime comp121 ⟨2, by decide⟩ 0 ≠ some 1 ∧
    compTableauPrime comp121 ⟨2, by decide⟩ 1 = some 1 := by
  have hst := example121_stabilisation_and_staircase_witnesses
  have htab := example121_compTableauInf
  have hc1 := (boxAt_eq_some_iff comp121 ⟨1, by decide⟩ 0 1).mp (by decide)
  exact ⟨hst.2.2.2.1, hc1.1, hc1.2, hst.2.2.2.2.1,
    by rw [isInLowerPart_iff, hst.2.2.1, hc1.2]; omega,
    by rw [← compTableauInf_eq_compTableauPrime, htab.2.2.2.2.2.1]; decide,
    by rw [← compTableauInf_eq_compTableauPrime, htab.2.2.2.2.2.2.1]⟩
/-- On $(2, 1, 1)$, column `0` is right-extremal with `topLowerBox = 1` ($b(2)$), which is not
right-extremal and is replaced by `2` ($b(3)$), which is right-extremal. -/
theorem example211_replacement :
    ∃ hi0 : IsRightExtremalCol comp211 ⟨0, by decide⟩,
      topLowerBox comp211 ⟨0, by decide⟩ hi0 = 1 ∧ ¬ IsRightExtremalBox comp211 1 ∧
      IsRightExtremalBox comp211 2 ∧ replacementBox comp211 ⟨0, by decide⟩ hi0 = 2 := by
  have hi0 : IsRightExtremalCol comp211 ⟨0, by decide⟩ := by decide
  have hrm0 : rightMaxHeightAfter comp211 ⟨0, by decide⟩ = 1 := by
    rw [rightMaxHeightAfter_def]; decide
  have hln2 : HasLeftNeighbour comp211 ⟨2, by decide⟩ := ⟨⟨1, by decide⟩, by decide, by decide⟩
  obtain ⟨htop, hnot1⟩ := topLowerBox_eq_not_re_of_boxAt hi0
    (by rw [hrm0]; decide : boxAt comp211 ⟨0, by decide⟩ _ = some 1) (by decide)
    (by rw [hrm0]; decide) hln2
  have hS := mk_rightExtremalStaircase_11 comp211 ⟨2, by decide⟩ (by decide) (by decide) hln2
  have hlb := staircaseLeftBox_eq_of_boxAt hS.1 ⟨1, by decide⟩ (by decide) (by decide) (by decide)
    (by decide : boxAt comp211 ⟨1, by decide⟩ 0 = some 2)
  exact ⟨hi0, htop, hnot1, hlb ▸ hS.isRightExtremalBox_staircaseLeftBox,
    (replacementBox_eq_of_staircase hi0 hS hrm0).trans hlb⟩
/-- On $(3, 1, 2, 1, 2)$, box `2` ($b(3)$) is not right-extremal and is replaced by box `4`
($b(5)$), which is `staircaseLeftBox` of the right-extremal column staircase `{C_4, C_5}`. -/
theorem example31212_replacement :
    ∃ (hi0 : IsRightExtremalCol comp31212 ⟨0, by decide⟩)
      (hS : IsRightExtremalStaircase comp31212 1 2
        (fun t : Fin 2 ↦ if t.val = 0 then ⟨3, by decide⟩ else ⟨4, by decide⟩)),
      topLowerBox comp31212 ⟨0, by decide⟩ hi0 = 2 ∧ ¬ IsRightExtremalBox comp31212 2 ∧
      staircaseLeftBox comp31212 hS.1 = 4 ∧ IsRightExtremalBox comp31212 4 ∧
      replacementBox comp31212 ⟨0, by decide⟩ hi0 = 4 := by
  have hi0 : IsRightExtremalCol comp31212 ⟨0, by decide⟩ := by decide
  have hrm0 : rightMaxHeightAfter comp31212 ⟨0, by decide⟩ = 2 := by
    rw [rightMaxHeightAfter_def]; decide
  have hln4 : HasLeftNeighbour comp31212 ⟨4, by decide⟩ := ⟨⟨2, by decide⟩, by decide, by decide⟩
  obtain ⟨htop, hnot2⟩ := topLowerBox_eq_not_re_of_boxAt hi0
    (by rw [hrm0]; decide : boxAt comp31212 ⟨0, by decide⟩ _ = some 2) (by decide)
    (by rw [hrm0]; decide) hln4
  have hS := mk_rightExtremalStaircase_12_adj comp31212 ⟨3, by decide⟩ ⟨4, by decide⟩ rfl
    (by decide) (by decide) ⟨⟨1, by decide⟩, by decide, by decide⟩ (by decide) hln4
  have hlb := staircaseLeftBox_eq_of_boxAt hS.1 ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    (by decide : boxAt comp31212 ⟨2, by decide⟩ 0 = some 4)
  exact ⟨hi0, hS, htop, hnot2, hlb, hlb ▸ hS.isRightExtremalBox_staircaseLeftBox,
    (replacementBox_eq_of_staircase hi0 hS hrm0).trans hlb⟩
/-- On $(3, 1, 2, 1, 2, 1, 2)$, `{C_4, C_5}` remains a maximal column staircase with
`staircaseLeftBox = 4` ($b(5)$) that is no longer right-extremal, while `{C_6, C_7}` forms a
right-extremal column staircase with `staircaseLeftBox = 7` ($b(8)$) replacing `2` ($b(3)$). -/
theorem example3121212_two_staircases :
    ∃ (hi0 : IsRightExtremalCol comp3121212 ⟨0, by decide⟩)
      (hS₁ : IsColumnStaircase comp3121212 1 2
        (fun t : Fin 2 ↦ if t.val = 0 then ⟨3, by decide⟩ else ⟨4, by decide⟩))
      (hS₂ : IsRightExtremalStaircase comp3121212 1 2
        (fun t : Fin 2 ↦ if t.val = 0 then ⟨5, by decide⟩ else ⟨6, by decide⟩)),
      staircaseLeftBox comp3121212 hS₁ = 4 ∧
      ¬ IsRightExtremalStaircase comp3121212 1 2
        (fun t : Fin 2 ↦ if t.val = 0 then ⟨3, by decide⟩ else ⟨4, by decide⟩) ∧
      ¬ IsRightExtremalBox comp3121212 4 ∧
      staircaseLeftBox comp3121212 hS₂.1 = 7 ∧ IsRightExtremalBox comp3121212 7 ∧
      replacementBox comp3121212 ⟨0, by decide⟩ hi0 = 7 := by
  have hi0 : IsRightExtremalCol comp3121212 ⟨0, by decide⟩ := by decide
  have hrm0 : rightMaxHeightAfter comp3121212 ⟨0, by decide⟩ = 2 := by
    rw [rightMaxHeightAfter_def]; decide
  have hS₁ := mk_columnStaircase_12_adj comp3121212 ⟨3, by decide⟩ ⟨4, by decide⟩ rfl (by decide)
    ⟨⟨1, by decide⟩, by decide, by decide⟩ (by decide) ⟨⟨2, by decide⟩, by decide, by decide⟩
    (fun i' hi' hbi' ↦ by
      have : 4 < i'.val := hi'; have : i'.val < 7 := i'.isLt
      rcases (by omega : i'.val = 5 ∨ i'.val = 6) with hv | hv
      · rw [show i' = ⟨5, by decide⟩ from Fin.ext hv] at hbi'; exact absurd hbi' (by decide)
      · rw [show i' = ⟨6, by decide⟩ from Fin.ext hv] at hbi'; exact absurd hbi' (by decide))
  have hS₂ := mk_rightExtremalStaircase_12_adj comp3121212 ⟨5, by decide⟩ ⟨6, by decide⟩ rfl
    (by decide) (by decide) ⟨⟨3, by decide⟩, by decide, by decide⟩ (by decide)
    ⟨⟨4, by decide⟩, by decide, by decide⟩
  have hlb₁ := staircaseLeftBox_eq_of_boxAt hS₁ ⟨2, by decide⟩ (by decide) (by decide) (by decide)
    (by decide : boxAt comp3121212 ⟨2, by decide⟩ 0 = some 4)
  have hnot_re₁ : ¬ IsRightExtremalStaircase comp3121212 1 2
      (fun t : Fin 2 ↦ if t.val = 0 then ⟨3, by decide⟩ else ⟨4, by decide⟩) :=
    fun ⟨_, hre⟩ ↦ absurd (hre ⟨6, by decide⟩ (by decide)) (by decide)
  have hlb₂ := staircaseLeftBox_eq_of_boxAt hS₂.1 ⟨4, by decide⟩ (by decide) (by decide)
    (by decide) (by decide : boxAt comp3121212 ⟨4, by decide⟩ 0 = some 7)
  exact ⟨hi0, hS₁, hS₂, hlb₁, hnot_re₁, fun hre ↦
    hnot_re₁ ((isRightExtremalBox_staircaseLeftBox_iff comp3121212 hS₁).mp (hlb₁.symm ▸ hre)),
    hlb₂, hlb₂ ▸ hS₂.isRightExtremalBox_staircaseLeftBox,
    (replacementBox_eq_of_staircase hi0 hS₂ hrm0).trans hlb₂⟩
end Examples

end Papers.arxiv_2211_06851
