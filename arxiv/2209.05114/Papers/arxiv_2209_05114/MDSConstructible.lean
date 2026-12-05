module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05114.Basic

/-!
# MDS-Constructible Ferrers Pairs and Symmetric Diagonal Equivalence

This module formalizes the asymmetric `m`-diagonal and symmetric `(m + n - 1)`-diagonal notions of
MDS-constructible pairs, the diagonal lower bound on the Etzion–Silberstein bound, and their
equivalence for `n ≤ m` and `2 ≤ d ≤ n` from `arXiv:2209.05114` (`main.tex`, `\label{sec:2}`):

1. **Asymmetric and symmetric MDS-constructibility (`IsMDSConstructibleOrig`,
   `IsMDSConstructible`)**: integer truncation bridge `((a - (d - 1) : ℕ) : ℤ) = max 0 (a - d + 1)`
   for `1 ≤ d`, automatic MDS-constructibility at `d = 1` under the symmetric definition, and
   invariance under anti-diagonal transposition `FerrersBoard.transpose`.
2. **Diagonal lower bound and strictness (`sum_diagCard_sub_le_etzionSilbersteinBound`,
   `exampleMDSBoundStrict`)**: unconditional bound
   `∑ i ∈ Icc 1 (m + n - 1), (diagCard B i - (d - 1)) ≤ B.etzionSilbersteinBound d` for `1 ≤ d`,
   and strictness witness on `FerrersBoard.full 5 6` at `d = 4` (`12 > 6`).
3. **Symmetric diagonal equivalence (`etzionSilbersteinBound_eq_sum_Icc_col_iff_all`,
   `isMDSConstructibleOrig_iff_isMDSConstructible`, `staircaseThreeBoard`)**: proof that when
   `n ≤ m` and `2 ≤ d ≤ n`, equality over the first `m` diagonals holds if and only if equality
   holds over all `m + n - 1` diagonals, together with a non-rectangular staircase witness.

## Main declarations

- `Papers.«arxiv-2209.05114».cast_sub_pred_eq_max`,
  `Papers.«arxiv-2209.05114».IsMDSConstructibleOrig`,
  `Papers.«arxiv-2209.05114».IsMDSConstructible`,
  `Papers.«arxiv-2209.05114».isMDSConstructible_one`,
  `Papers.«arxiv-2209.05114».isMDSConstructible_transpose_iff`.
- `Papers.«arxiv-2209.05114».sum_diagCard_sub_le_etzionSilbersteinBound`,
  `Papers.«arxiv-2209.05114».exampleMDSBoundStrict`.
- `Papers.«arxiv-2209.05114».etzionSilbersteinBound_eq_sum_Icc_col_iff_all`,
  `Papers.«arxiv-2209.05114».isMDSConstructibleOrig_iff_isMDSConstructible`,
  `Papers.«arxiv-2209.05114».staircaseThreeBoard`,
  `Papers.«arxiv-2209.05114».isMDSConstructible_staircaseThreeBoard_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2209.05114`, `\label{sec:2}`):

- `\label{def:mdsconstr}` (`main.tex:572–578`) and `\label{rmk:symm}` (`main.tex:593–606`):
  `IsMDSConstructibleOrig`, `isMDSConstructible_one`, `isMDSConstructible_transpose_iff`.
- `\label{thm:mdsbound}` (`main.tex:970–982`) and example at `main.tex:986–991`:
  `sum_diagCard_sub_le_etzionSilbersteinBound`, `exampleMDSBoundStrict`.
- `\label{prop:newmdsconstr}` (`main.tex:998–1027`) and `\label{def:updates}`
  (`main.tex:1032–1035`): `IsMDSConstructible`,
  `etzionSilbersteinBound_eq_sum_Icc_col_iff_all`,
  `isMDSConstructibleOrig_iff_isMDSConstructible`.
-/

@[expose] public section

namespace Papers.arxiv_2209_05114

open Combinatorics RankMetric

/-- For `1 ≤ d`, the natural-number truncated difference `a - (d - 1)` casts to `ℤ` as
`max 0 (a - d + 1)`. -/
theorem cast_sub_pred_eq_max {a d : ℕ} (hd : 1 ≤ d) :
    ((a - (d - 1) : ℕ) : ℤ) = max 0 ((a : ℤ) - (d : ℤ) + 1) := by
  omega

/-- Asymmetric **MDS-constructibility** predicate on `n × m` Ferrers boards (`n ≤ m`,
`1 ≤ d ≤ n`), requiring `κ(B, d) = ∑_{i = 1}^m max(0, |D_i ∩ B| - d + 1)`. -/
def IsMDSConstructibleOrig {n m : ℕ} (B : FerrersBoard n m) (d : ℕ) : Prop :=
  n ≤ m ∧ 1 ≤ d ∧ d ≤ n ∧
    B.etzionSilbersteinBound d = ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1))

/-- Definitional unfolding of `IsMDSConstructibleOrig`. -/
theorem isMDSConstructibleOrig_def {n m : ℕ} (B : FerrersBoard n m) (d : ℕ) :
    IsMDSConstructibleOrig B d ↔
      n ≤ m ∧ 1 ≤ d ∧ d ≤ n ∧
        B.etzionSilbersteinBound d = ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) := Iff.rfl

@[simp, grind =]
theorem isMDSConstructibleOrig_iff {n m d : ℕ} {B : FerrersBoard n m} :
    IsMDSConstructibleOrig B d ↔
      n ≤ m ∧ 1 ≤ d ∧ d ≤ n ∧
        B.etzionSilbersteinBound d = ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) := Iff.rfl

/-- Symmetric **MDS-constructibility** predicate on `n × m` Ferrers boards (`1 ≤ d ≤ min n m`),
requiring `κ(B, d) = ∑_{i = 1}^{m + n - 1} max(0, |D_i ∩ B| - d + 1)`. -/
def IsMDSConstructible {n m : ℕ} (B : FerrersBoard n m) (d : ℕ) : Prop :=
  1 ≤ d ∧ d ≤ min n m ∧
    B.etzionSilbersteinBound d = ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (d - 1))

/-- Definitional unfolding of `IsMDSConstructible`. -/
theorem isMDSConstructible_def {n m : ℕ} (B : FerrersBoard n m) (d : ℕ) :
    IsMDSConstructible B d ↔
      1 ≤ d ∧ d ≤ min n m ∧
        B.etzionSilbersteinBound d =
          ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (d - 1)) := Iff.rfl

@[simp, grind =]
theorem isMDSConstructible_iff {n m d : ℕ} {B : FerrersBoard n m} :
    IsMDSConstructible B d ↔
      1 ≤ d ∧ d ≤ min n m ∧
        B.etzionSilbersteinBound d =
          ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (d - 1)) := Iff.rfl

/-- Every proper Ferrers board `B` is MDS-constructible at minimum rank `d = 1`. -/
theorem isMDSConstructible_one {n m : ℕ} (B : FerrersBoard n m) [B.IsProper] :
    IsMDSConstructible B 1 := by
  rw [isMDSConstructible_iff]
  refine ⟨le_rfl, le_min B.row_pos B.col_pos, ?_⟩
  simp only [Nat.sub_self, Nat.sub_zero, FerrersBoard.etzionSilbersteinBound_one,
    sum_diagCard_eq_card_cells]

/-- Anti-diagonal transposition preserves `IsMDSConstructible`. -/
theorem isMDSConstructible_transpose_iff {n m d : ℕ} {B : FerrersBoard n m} :
    IsMDSConstructible B.transpose d ↔ IsMDSConstructible B d := by
  simp only [isMDSConstructible_iff, min_comm m n, FerrersBoard.etzionSilbersteinBound_transpose,
    add_comm n m, diagCard_transpose]

/-- Diagonal lower bound on the Etzion–Silberstein bound: for any `n × m` Ferrers board `B` and
`1 ≤ d`, `∑_{i = 1}^{m + n - 1} (diagCard B i - (d - 1)) ≤ B.etzionSilbersteinBound d`. -/
theorem sum_diagCard_sub_le_etzionSilbersteinBound {n m : ℕ} (B : FerrersBoard n m) {d : ℕ}
    (hd : 1 ≤ d) :
    ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (d - 1)) ≤ B.etzionSilbersteinBound d := by
  obtain ⟨j, hj, heq⟩ := B.exists_lt_etzionSilbersteinBound_eq_kappaAt hd
  rw [heq, ← B.card_kappaCells_eq_kappaAt, ← sum_card_inter_boardDiag_eq (B.kappaCells d j)]
  exact Finset.sum_le_sum fun i _ ↦ diagCard_sub_le_card_inter_kappaCells B i hj

/-- Strictness witness for `sum_diagCard_sub_le_etzionSilbersteinBound` on the full `5 × 6` board
at `d = 4`: `κ(full 5 6, 4) = 12`, whereas the diagonal lower bound equals `6`. -/
theorem exampleMDSBoundStrict :
    (FerrersBoard.full 5 6).etzionSilbersteinBound 4 = 12 ∧
      ∑ i ∈ Finset.Icc 1 10, (diagCard (FerrersBoard.full 5 6) i - 3) = 6 := by
  refine ⟨?_, by decide⟩
  rw [FerrersBoard.etzionSilbersteinBound_full (by omega) (by omega)]
  decide

private theorem card_sdiff_kappaCells_le_sub_two {n m : ℕ} (B : FerrersBoard n m) (hmn : n ≤ m)
    {u d j : ℕ} (hu : m + 1 ≤ u) (hd2 : 2 ≤ d) (hj : j < d) :
    (diagCells B u \ (boardDiag n m u ∩ B.kappaCells d j)).card ≤ d - 2 := by
  have hrow_pos : ∀ p ∈ boardDiag n m u, 1 ≤ p.1.1 := by
    intro ⟨a, b⟩ hp
    have heq := mem_boardDiag.mp hp
    dsimp only at heq ⊢
    omega
  have hcol_le : ∀ p ∈ boardDiag n m u, p.2.1 + 2 ≤ m := by
    intro ⟨a, b⟩ hp
    have heq := mem_boardDiag.mp hp
    have ha := a.2
    dsimp only at heq ⊢
    omega
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · have htop : ((boardDiag n m u).filter fun p ↦ p.1.1 < 0) = ∅ := by
      ext p; simp
    let R := (boardDiag n m u).filter fun p ↦ m + 1 + 0 ≤ p.2.1 + d
    have hright : R.card ≤ d - 2 := by
      have hinj : Function.Injective
          (fun x : R ↦
            (⟨m - 2 - x.1.2.1, by
              have h1 := hcol_le x.1 (Finset.mem_filter.mp x.2).1
              have h2 := (Finset.mem_filter.mp x.2).2
              omega⟩ : Fin (d - 2))) := by
        intro x₁ x₂ h
        have hv : m - 2 - x₁.1.2.1 = m - 2 - x₂.1.2.1 := congrArg Fin.val h
        have h1 := hcol_le x₁.1 (Finset.mem_filter.mp x₁.2).1
        have h2 := hcol_le x₂.1 (Finset.mem_filter.mp x₂.2).1
        have hcol : x₁.1.2 = x₂.1.2 := Fin.ext (by omega)
        have hna := isNonAttacking_boardDiag n m u
        by_contra hne
        have hne' : x₁.1 ≠ x₂.1 := fun he ↦ hne (Subtype.ext he)
        exact (hna x₁.1 (Finset.mem_filter.mp x₁.2).1
          x₂.1 (Finset.mem_filter.mp x₂.2).1 hne').2 hcol
      simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
    calc (diagCells B u \ (boardDiag n m u ∩ B.kappaCells d 0)).card
        ≤ (((boardDiag n m u).filter fun p ↦ p.1.1 < 0) ∪ R).card :=
          Finset.card_le_card (sdiff_inter_kappaCells_subset B u d 0)
      _ = R.card := by rw [htop, Finset.empty_union]
      _ ≤ d - 2 := hright
  · let T := (boardDiag n m u).filter fun p ↦ p.1.1 < j
    have htop : T.card ≤ j - 1 := by
      have hinj : Function.Injective
          (fun x : T ↦
            (⟨x.1.1.1 - 1, by
              have h1 := hrow_pos x.1 (Finset.mem_filter.mp x.2).1
              have h2 := (Finset.mem_filter.mp x.2).2
              omega⟩ : Fin (j - 1))) := by
        intro x₁ x₂ h
        have hv : x₁.1.1.1 - 1 = x₂.1.1.1 - 1 := congrArg Fin.val h
        have h1 := hrow_pos x₁.1 (Finset.mem_filter.mp x₁.2).1
        have h2 := hrow_pos x₂.1 (Finset.mem_filter.mp x₂.2).1
        have hrow : x₁.1.1 = x₂.1.1 := Fin.ext (by omega)
        have hna := isNonAttacking_boardDiag n m u
        by_contra hne
        have hne' : x₁.1 ≠ x₂.1 := fun he ↦ hne (Subtype.ext he)
        exact (hna x₁.1 (Finset.mem_filter.mp x₁.2).1
          x₂.1 (Finset.mem_filter.mp x₂.2).1 hne').1 hrow
      simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
    calc (diagCells B u \ (boardDiag n m u ∩ B.kappaCells d j)).card
        ≤ (T ∪ (boardDiag n m u).filter fun p ↦ m + 1 + j ≤ p.2.1 + d).card :=
          Finset.card_le_card (sdiff_inter_kappaCells_subset B u d j)
      _ ≤ T.card + ((boardDiag n m u).filter fun p ↦ m + 1 + j ≤ p.2.1 + d).card :=
          Finset.card_union_le _ _
      _ ≤ (j - 1) + (d - 1 - j) :=
          Nat.add_le_add htop (card_boardDiag_filter_col_ge u d j)
      _ = d - 2 := by omega

/-- For any `n × m` Ferrers board `B` with `n ≤ m` and integer `2 ≤ d`, equality in the diagonal
bound over the first `m` diagonals holds if and only if equality holds over all `m + n - 1`
diagonals. -/
theorem etzionSilbersteinBound_eq_sum_Icc_col_iff_all {n m : ℕ} (B : FerrersBoard n m)
    (hmn : n ≤ m) {d : ℕ} (hd2 : 2 ≤ d) :
    B.etzionSilbersteinBound d = ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) ↔
      B.etzionSilbersteinBound d = ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (d - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : ∀ i, diagCard B i = 0 := fun i ↦ by
      rw [diagCard_def, Finset.card_eq_zero]
      exact Finset.eq_empty_of_isEmpty _
    simp [hzero]
  have hsubIcc : Finset.Icc 1 m ⊆ Finset.Icc 1 (m + n - 1) :=
    Finset.Icc_subset_Icc_right (by omega)
  have hle_sum :
      ∑ i ∈ Finset.Icc 1 m, (diagCard B i - (d - 1)) ≤
        ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (d - 1)) :=
    Finset.sum_le_sum_of_subset hsubIcc
  have hle_kappa := sum_diagCard_sub_le_etzionSilbersteinBound B (by omega : 1 ≤ d)
  constructor
  · intro hcol
    omega
  · intro hall
    obtain ⟨j, hj, heq⟩ := B.exists_lt_etzionSilbersteinBound_eq_kappaAt (by omega : 1 ≤ d)
    have hsum_eq :
        ∑ i ∈ Finset.Icc 1 (m + n - 1), (diagCard B i - (d - 1)) =
          ∑ i ∈ Finset.Icc 1 (m + n - 1), (boardDiag n m i ∩ B.kappaCells d j).card := by
      rw [← hall, heq, ← B.card_kappaCells_eq_kappaAt,
        ← sum_card_inter_boardDiag_eq (B.kappaCells d j)]
    have hterm_eq : ∀ i ∈ Finset.Icc 1 (m + n - 1),
        diagCard B i - (d - 1) = (boardDiag n m i ∩ B.kappaCells d j).card :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ diagCard_sub_le_card_inter_kappaCells B i hj).mp
        hsum_eq
    have htail_zero : ∀ u ∈ Finset.Icc 1 (m + n - 1) \ Finset.Icc 1 m,
        diagCard B u - (d - 1) = 0 := by
      intro u hu
      rcases Finset.mem_sdiff.mp hu with ⟨hu_all, hu_not⟩
      have hu_ge : m + 1 ≤ u := by
        rw [Finset.mem_Icc] at hu_all hu_not
        omega
      by_contra hpos
      have hd_le : d ≤ diagCard B u := by omega
      have hcard_eq := hterm_eq u hu_all
      have hsub_u : boardDiag n m u ∩ B.kappaCells d j ⊆ diagCells B u := by
        intro p hp
        rcases Finset.mem_inter.mp hp with ⟨hpD, hpK⟩
        exact mem_diagCells.mpr ⟨hpD, (FerrersBoard.mem_kappaCells.mp hpK).1⟩
      have hpart := Finset.card_sdiff_add_card_eq_card hsub_u
      rw [← diagCard_def, ← hcard_eq] at hpart
      have hsdiff_le := card_sdiff_kappaCells_le_sub_two B hmn hu_ge hd2 hj
      omega
    rw [hall, ← Finset.sum_sdiff hsubIcc, Finset.sum_eq_zero htail_zero, zero_add]

/-- When `n ≤ m` and `2 ≤ d ≤ n`, the `m`-diagonal definition `IsMDSConstructibleOrig` coincides
with the symmetric `(m + n - 1)`-diagonal definition `IsMDSConstructible`. -/
theorem isMDSConstructibleOrig_iff_isMDSConstructible {n m d : ℕ} (B : FerrersBoard n m)
    (hmn : n ≤ m) (hd2 : 2 ≤ d) (hdn : d ≤ n) :
    IsMDSConstructibleOrig B d ↔ IsMDSConstructible B d := by
  rw [isMDSConstructibleOrig_iff, isMDSConstructible_iff,
    etzionSilbersteinBound_eq_sum_Icc_col_iff_all B hmn hd2]
  exact ⟨fun ⟨_, _, _, hE⟩ ↦ ⟨by omega, le_min hdn (hdn.trans hmn), hE⟩,
    fun ⟨_, _, hE⟩ ↦ ⟨hmn, by omega, hdn, hE⟩⟩

/-- The `3 × 3` proper staircase Ferrers diagram with column heights `[1, 2, 3]`, serving as a
non-rectangular intended-domain witness for MDS-constructibility at `d = 2`. -/
def staircaseThreeBoard : FerrersBoard 3 3 :=
  FerrersBoard.ofColHeights ![1, 2, 3] (by decide) (by decide)

/-- `staircaseThreeBoard` is a proper `3 × 3` Ferrers diagram. -/
instance instIsProperStaircaseThreeBoard : staircaseThreeBoard.IsProper := by decide

/-- Non-vacuity witness: `(staircaseThreeBoard, 2)` is MDS-constructible under both
`IsMDSConstructible` and `IsMDSConstructibleOrig` (`κ = 3`). -/
theorem isMDSConstructible_staircaseThreeBoard_two :
    IsMDSConstructible staircaseThreeBoard 2 ∧ IsMDSConstructibleOrig staircaseThreeBoard 2 := by
  have h : IsMDSConstructible staircaseThreeBoard 2 := by
    rw [isMDSConstructible_iff]
    refine ⟨by omega, by omega, ?_⟩
    decide
  exact ⟨h, (isMDSConstructibleOrig_iff_isMDSConstructible staircaseThreeBoard
    (by omega) (by omega) (by omega)).mpr h⟩

end Papers.arxiv_2209_05114
