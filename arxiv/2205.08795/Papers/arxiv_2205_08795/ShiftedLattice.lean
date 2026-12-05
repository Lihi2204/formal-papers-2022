module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rameez Raja, "Degenerations and order of
   graphs realized by finite abelian groups", arXiv:2205.08795 (v1),
   https://arxiv.org/abs/2205.08795. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.ShiftedPlanePartition

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.Combinatorics.Young.Corner

/-!
# Lattice of Shifted Young Diagrams, Threshold Reconstruction, and Shifted Hook Formula

Combinatorial order and enumerative structure of shifted Young diagrams (`ShiftedYoungDiagram`)
modeling strict threshold eigenvalue partitions in Rameez Raja, *Degenerations and order of
graphs realized by finite abelian groups* (`arXiv:2205.08795v1`), Section 4, inside
`namespace Papers.arxiv_2205_08795`:

1. **Locally finite distributive lattice and covering**: scoped `DistribLattice`,
   `LocallyFiniteOrder`, `LocallyFiniteOrderBot`, and `shiftedCovBy_iff_le_and_card_eq`.
2. **Bounded staircase sublattices and self-duality**: `Bounded m` of size `2 ^ m` with
   self-duality `Bounded.selfDualOrderIso`.
3. **Rank generating function**: `shiftedCard_eq_coeff_prod`.
4. **Saturated chains and Schur's shifted hook-length formula**: `SaturatedChainTo`,
   `shiftedSaturatedChainCount`, top-step covering recursion, and
   `cast_shiftedSaturatedChainCount_eq_schur`.
5. **Threshold diagram reconstruction**: `toThresholdDiagram` recovering row lengths, column
   lengths, diagonal trace `S.numRows`, size `2 * S.card`, and order embedding.

## Main declarations

- `instMaxShiftedYoungDiagram`, `instMinShiftedYoungDiagram`,
  `instDistribLatticeShiftedYoungDiagram`, `instDecidableEqShiftedYoungDiagram`,
  `instDecidableLEShiftedYoungDiagram`, `instDecidableLTShiftedYoungDiagram`,
  `instLocallyFiniteOrderShiftedYoungDiagram`, `instLocallyFiniteOrderBotShiftedYoungDiagram`,
  `instDecidableCovByShiftedYoungDiagram`, `shiftedShape_sup`, `shiftedShape_inf`,
  `shiftedRowLen_sup`, `shiftedRowLen_inf`, `shiftedCells_sup`, `shiftedCells_inf`,
  `shiftedCells_injective`, `shiftedCovBy_iff_le_and_card_eq`.
- `Bounded`, `Bounded.mk`, `Bounded.val`, `Bounded.val_mk`, `Bounded.staircase`,
  `Bounded.orderIsoStrictBoxDiagram`, `Bounded.equivFinsetFin`, `Bounded.card_bounded`,
  `Bounded.dual`, `Bounded.selfDualOrderIso`.
- `shiftedCard_eq_coeff_prod`.
- `SaturatedChainTo`, `SaturatedChainTo.card_chain`, `SaturatedChainTo.instNonempty`,
  `shiftedSaturatedChainCount`, `shiftedSaturatedChainCount_bot`,
  `shiftedSaturatedChainCount_eq_sum_covBy`, `cast_shiftedSaturatedChainCount_eq_schur`.
- `toThresholdDiagram`, `toThresholdDiagram_bot`, `rowLen_toThresholdDiagram_of_lt`,
  `colLen_toThresholdDiagram_of_lt`, `card_diag_filter_toThresholdDiagram`,
  `card_toThresholdDiagram`, `toThresholdDiagram_le_iff`, `toThresholdDiagramOrderEmbedding`.

## Source correspondence

Source file: `Degenerations.tex` (`arXiv:2205.08795v1`)

- Section 4, lines 556–562, 598–602: `instDistribLatticeShiftedYoungDiagram`,
  `instLocallyFiniteOrderShiftedYoungDiagram`, `instLocallyFiniteOrderBotShiftedYoungDiagram`,
  `shiftedCovBy_iff_le_and_card_eq`.
- Section 4, lines 583–587: `Bounded`, `Bounded.selfDualOrderIso`.
- Section 4, lines 589–599: `toThresholdDiagram`, `rowLen_toThresholdDiagram_of_lt`,
  `colLen_toThresholdDiagram_of_lt`, `card_diag_filter_toThresholdDiagram`,
  `card_toThresholdDiagram`, `toThresholdDiagram_le_iff`.
- Section 4, Remark 4.2, lines 604–610: `shiftedCard_eq_coeff_prod`.
- Section 4, lines 622–635, `\label{eq3}`: `SaturatedChainTo`,
  `shiftedSaturatedChainCount`, `shiftedSaturatedChainCount_bot`,
  `shiftedSaturatedChainCount_eq_sum_covBy`, `cast_shiftedSaturatedChainCount_eq_schur`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_08795

/-! ### 1. Locally Finite Distributive Lattice Structure and Covering Relation -/

section ShiftedOrder
open ShiftedYoungDiagram

/-- Pointwise cell-union join on `ShiftedYoungDiagram`. -/
scoped instance instMaxShiftedYoungDiagram : Max ShiftedYoungDiagram where
  max S₁ S₂ := ⟨S₁.shape ⊔ S₂.shape, YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mpr
    fun i hi ↦ by
      have hsup : ∀ r, (S₁.shape ⊔ S₂.shape).rowLen r =
          max (S₁.shape.rowLen r) (S₂.shape.rowLen r) := fun r ↦ by
        have h : ∀ j, j < (S₁.shape ⊔ S₂.shape).rowLen r ↔
            j < max (S₁.shape.rowLen r) (S₂.shape.rowLen r) := fun j ↦ by
          simp only [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_sup, lt_max_iff]
        have := h ((S₁.shape ⊔ S₂.shape).rowLen r)
        have := h (max (S₁.shape.rowLen r) (S₂.shape.rowLen r)); omega
      rw [hsup] at hi; rw [hsup, hsup]
      have h₁ := YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mp S₁.isStrictPartition i
      have h₂ := YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mp S₂.isStrictPartition i
      have := S₁.shape.rowLen_anti i (i + 1) (Nat.le_succ i)
      have := S₂.shape.rowLen_anti i (i + 1) (Nat.le_succ i)
      exact max_lt (by rcases Nat.eq_zero_or_pos (S₁.shape.rowLen i) with _ | hp <;>
        [omega; exact (h₁ hp).trans_le (le_max_left _ _)])
        (by rcases Nat.eq_zero_or_pos (S₂.shape.rowLen i) with _ | hp <;>
        [omega; exact (h₂ hp).trans_le (le_max_right _ _)])⟩

/-- Pointwise cell-intersection meet on `ShiftedYoungDiagram`. -/
scoped instance instMinShiftedYoungDiagram : Min ShiftedYoungDiagram where
  min S₁ S₂ := ⟨S₁.shape ⊓ S₂.shape, YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mpr
    fun i hi ↦ by
      have hinf : ∀ r, (S₁.shape ⊓ S₂.shape).rowLen r =
          min (S₁.shape.rowLen r) (S₂.shape.rowLen r) := fun r ↦ by
        have h : ∀ j, j < (S₁.shape ⊓ S₂.shape).rowLen r ↔
            j < min (S₁.shape.rowLen r) (S₂.shape.rowLen r) := fun j ↦ by
          simp only [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_inf, lt_min_iff]
        have := h ((S₁.shape ⊓ S₂.shape).rowLen r)
        have := h (min (S₁.shape.rowLen r) (S₂.shape.rowLen r)); omega
      rw [hinf] at hi; rw [hinf, hinf]
      exact lt_min ((min_le_left _ _).trans_lt
          (YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mp S₁.isStrictPartition i
            (lt_min_iff.mp hi).1))
        ((min_le_right _ _).trans_lt
          (YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mp S₂.isStrictPartition i
            (lt_min_iff.mp hi).2))⟩

@[scoped simp, scoped grind =] theorem shiftedShape_sup (S₁ S₂ : ShiftedYoungDiagram) :
    (S₁ ⊔ S₂).shape = S₁.shape ⊔ S₂.shape := (rfl)
@[scoped simp, scoped grind =] theorem shiftedShape_inf (S₁ S₂ : ShiftedYoungDiagram) :
    (S₁ ⊓ S₂).shape = S₁.shape ⊓ S₂.shape := (rfl)

@[scoped simp, scoped grind =] theorem shiftedRowLen_sup (S₁ S₂ : ShiftedYoungDiagram) (i : ℕ) :
    (S₁ ⊔ S₂).rowLen i = max (S₁.rowLen i) (S₂.rowLen i) := by
  rw [rowLen_def, rowLen_def, rowLen_def, shiftedShape_sup]
  have h : ∀ j, j < (S₁.shape ⊔ S₂.shape).rowLen i ↔
      j < max (S₁.shape.rowLen i) (S₂.shape.rowLen i) := fun j ↦ by
    simp only [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_sup, lt_max_iff]
  have := h ((S₁.shape ⊔ S₂.shape).rowLen i)
  have := h (max (S₁.shape.rowLen i) (S₂.shape.rowLen i)); omega

@[scoped simp, scoped grind =] theorem shiftedRowLen_inf (S₁ S₂ : ShiftedYoungDiagram) (i : ℕ) :
    (S₁ ⊓ S₂).rowLen i = min (S₁.rowLen i) (S₂.rowLen i) := by
  rw [rowLen_def, rowLen_def, rowLen_def, shiftedShape_inf]
  have h : ∀ j, j < (S₁.shape ⊓ S₂.shape).rowLen i ↔
      j < min (S₁.shape.rowLen i) (S₂.shape.rowLen i) := fun j ↦ by
    simp only [← YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_inf, lt_min_iff]
  have := h ((S₁.shape ⊓ S₂.shape).rowLen i)
  have := h (min (S₁.shape.rowLen i) (S₂.shape.rowLen i)); omega

@[scoped simp, scoped grind =] theorem shiftedCells_sup (S₁ S₂ : ShiftedYoungDiagram) :
    (S₁ ⊔ S₂).cells = S₁.cells ∪ S₂.cells := by
  ext c
  simp only [cells_def, shiftedShape_sup, YoungDiagram.cells_sup, Finset.mem_map,
    Finset.mem_union]
  aesop

@[scoped simp, scoped grind =] theorem shiftedCells_inf (S₁ S₂ : ShiftedYoungDiagram) :
    (S₁ ⊓ S₂).cells = S₁.cells ∩ S₂.cells := by
  ext c
  simp only [cells_def, shiftedShape_inf, YoungDiagram.cells_inf, Finset.mem_map,
    Finset.mem_inter]
  refine ⟨fun ⟨a, ⟨ha₁, ha₂⟩, h⟩ ↦ ⟨⟨a, ha₁, h⟩, ⟨a, ha₂, h⟩⟩, ?_⟩
  rintro ⟨⟨a₁, ha₁, h₁⟩, ⟨_, ha₂, h₂⟩⟩
  exact ⟨a₁, ⟨ha₁, shiftCellEmb.injective (h₁.trans h₂.symm) ▸ ha₂⟩, h₁⟩

/-- `ShiftedYoungDiagram.cells` is injective. -/
theorem shiftedCells_injective : Function.Injective cells :=
  fun _ _ h ↦ SetLike.coe_injective (Finset.coe_inj.mpr h)

/-- Distributive lattice structure on `ShiftedYoungDiagram` induced by cell containment. -/
scoped instance instDistribLatticeShiftedYoungDiagram : DistribLattice ShiftedYoungDiagram :=
  Function.Injective.distribLattice cells shiftedCells_injective .rfl .rfl
    shiftedCells_sup shiftedCells_inf

/-- Constructive decidable equality on `ShiftedYoungDiagram`. -/
scoped instance instDecidableEqShiftedYoungDiagram : DecidableEq ShiftedYoungDiagram :=
  fun S₁ S₂ ↦ decidable_of_iff (S₁.cells = S₂.cells) shiftedCells_injective.eq_iff

/-- Constructive decidable containment on `ShiftedYoungDiagram`. -/
scoped instance instDecidableLEShiftedYoungDiagram : DecidableLE ShiftedYoungDiagram :=
  fun S₁ S₂ ↦ decidable_of_iff (S₁.cells ⊆ S₂.cells) Finset.coe_subset

/-- Constructive decidable strict containment on `ShiftedYoungDiagram`. -/
scoped instance instDecidableLTShiftedYoungDiagram : DecidableLT ShiftedYoungDiagram :=
  fun S₁ S₂ ↦ decidable_of_iff (S₁.cells ⊂ S₂.cells) Finset.coe_ssubset

private theorem le_iff_forall_rowLen_le {S₁ S₂ : ShiftedYoungDiagram} :
    S₁ ≤ S₂ ↔ ∀ i : ℕ, S₁.rowLen i ≤ S₂.rowLen i := by
  rw [le_iff_shape_le, YoungDiagram.le_iff_forall_rowLen_le]
  exact forall_congr' fun i ↦ by rw [rowLen_def, rowLen_def]

/-- Locally finite order structure on `ShiftedYoungDiagram`, built from the finiteness of
`YoungDiagram.StrictBoxDiagram (S₂.rowLen 0)`. -/
scoped instance instLocallyFiniteOrderShiftedYoungDiagram :
    LocallyFiniteOrder ShiftedYoungDiagram :=
  LocallyFiniteOrder.ofIcc' ShiftedYoungDiagram
    (fun S₁ S₂ ↦
      ((Finset.univ : Finset (YoungDiagram.StrictBoxDiagram (S₂.rowLen 0))).map
        ⟨fun σ ↦ ⟨σ.1, YoungDiagram.StrictBoxDiagram.isStrictPartition σ⟩,
          fun _ _ h ↦ Subtype.ext (congrArg shape h)⟩).filter fun S ↦ S₁ ≤ S ∧ S ≤ S₂)
    fun S₁ S₂ S ↦ by
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
      refine ⟨And.right, fun ⟨h₁, h₂⟩ ↦ ⟨⟨⟨S.shape, YoungDiagram.fitsInStrictBox_iff.mpr
        ⟨S.isStrictPartition, ?_⟩⟩, rfl⟩, h₁, h₂⟩⟩
      rw [← rowLen_def]; exact (le_iff_forall_rowLen_le.mp h₂) 0

/-- Locally finite order-bot structure on `ShiftedYoungDiagram`. -/
scoped instance instLocallyFiniteOrderBotShiftedYoungDiagram :
    LocallyFiniteOrderBot ShiftedYoungDiagram :=
  LocallyFiniteOrder.toLocallyFiniteOrderBot

private theorem exists_erase_row_of_ne {S : ShiftedYoungDiagram} {i : ℕ} (hi : i < S.numRows)
    (hne : i + 1 < S.numRows → S.rowLen i - 1 ≠ S.rowLen (i + 1)) :
    ∃ T : ShiftedYoungDiagram, T ≤ S ∧ T.card + 1 = S.card ∧
      T.rowLen = fun r ↦ if r = i then S.rowLen i - 1 else S.rowLen r := by
  have hpos_i : 0 < S.rowLen i := rowLen_pos_iff_lt_numRows.mpr hi
  let c : ℕ × ℕ := (i, S.shape.rowLen i - 1)
  have hc : YoungDiagram.IsCorner S.shape c := by
    simp only [YoungDiagram.isCorner_def, YoungDiagram.mem_iff_lt_rowLen, c]
    have hlt := S.rowLen_strictAnti (by omega : i < i + 1) hpos_i
    rw [rowLen_def, rowLen_def] at hlt; rw [rowLen_def] at hpos_i; omega
  have hstrict : (S.shape.erase c).IsStrictPartition :=
    YoungDiagram.isStrictPartition_iff_rowLen_succ_lt.mpr fun r hr ↦ by
      simp only [hc.rowLen_erase, c] at hr ⊢
      by_cases hir : i = r
      · subst hir; rw [ite_eq_left rfl] at hr ⊢; rw [ite_eq_right (by omega : i ≠ i + 1)]
        by_cases hi1 : i + 1 < S.numRows
        · have hne' := hne hi1; have hlt := S.rowLen_strictAnti (by omega : i < i + 1) hpos_i
          rw [rowLen_def, rowLen_def] at hne' hlt; omega
        · have h0 := S.rowLen_eq_zero_of_numRows_le (not_lt.mp hi1)
          rw [rowLen_def] at h0; omega
      · rw [ite_eq_right hir] at hr ⊢
        have hlt := S.rowLen_strictAnti (by omega : r < r + 1) (by rwa [rowLen_def])
        rw [rowLen_def, rowLen_def] at hlt; split_ifs <;> omega
  refine ⟨⟨S.shape.erase c, hstrict⟩, le_iff_shape_le.mpr (S.shape.erase_le c),
    by rw [card_eq_shape_card, card_eq_shape_card]; exact hc.card_erase, funext fun r ↦ ?_⟩
  rw [rowLen_def, hc.rowLen_erase, ← rowLen_def]; dsimp [c]
  rcases eq_or_ne r i with rfl | hne' <;>
    [simp; rw [ite_eq_right hne'.symm, ite_eq_right hne']]

private theorem exists_le_and_card_succ_of_lt {S₁ S₂ : ShiftedYoungDiagram} (hlt : S₁ < S₂) :
    ∃ U : ShiftedYoungDiagram, S₁ ≤ U ∧ U ≤ S₂ ∧ U.card + 1 = S₂.card := by
  have hle := le_iff_forall_rowLen_le.mp hlt.le
  have hdiff : ∃ i, S₁.rowLen i < S₂.rowLen i := by
    by_contra hno; push Not at hno
    exact hlt.ne (rowLen_injective (funext fun i ↦ le_antisymm (hle i) (hno i)))
  let D : Finset ℕ := (Finset.range S₂.numRows).filter fun i ↦ S₁.rowLen i < S₂.rowLen i
  have hD_ne : D.Nonempty := by
    obtain ⟨i, hi⟩ := hdiff
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (rowLen_pos_iff_lt_numRows.mp (by omega)), hi⟩⟩
  let r := D.max' hD_ne
  have hr_mem : r ∈ D := D.max'_mem hD_ne
  have hr_lt_num : r < S₂.numRows := Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1
  have hr_lt : S₁.rowLen r < S₂.rowLen r := (Finset.mem_filter.mp hr_mem).2
  have hr1_eq : S₂.rowLen (r + 1) = S₁.rowLen (r + 1) := by
    refine le_antisymm ?_ (hle (r + 1)); by_contra hgt; push Not at hgt
    have := D.le_max' (r + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (rowLen_pos_iff_lt_numRows.mp (by omega)), hgt⟩); omega
  obtain ⟨U, hUS₂, hcard, hrl⟩ := exists_erase_row_of_ne hr_lt_num fun hr1 ↦ by
    rw [hr1_eq]; have hp : 0 < S₁.rowLen (r + 1) := hr1_eq ▸ rowLen_pos_iff_lt_numRows.mpr hr1
    have hlt' := S₁.rowLen_strictAnti (by omega : r < r + 1)
      (hp.trans_le (S₁.rowLen_anti (Nat.le_succ r)))
    omega
  refine ⟨U, le_iff_forall_rowLen_le.mpr fun i ↦ ?_, hUS₂, hcard⟩
  rw [congrFun hrl i]; split_ifs with hir <;> [subst hir; exact hle i]; omega

/-- Covering characterization in `ShiftedYoungDiagram`: `S₂` covers `S₁` if and only if
`S₁ ≤ S₂` and `S₂` has one more cell than `S₁`. -/
theorem shiftedCovBy_iff_le_and_card_eq {S₁ S₂ : ShiftedYoungDiagram} :
    S₁ ⋖ S₂ ↔ S₁ ≤ S₂ ∧ S₂.card = S₁.card + 1 := by
  refine ⟨fun h ↦ ⟨h.le, ?_⟩, fun ⟨hle, hcard⟩ ↦ ⟨lt_of_le_of_ne hle fun heq ↦ by
      rw [heq] at hcard; omega, fun U h₁ h₂ ↦ ?_⟩⟩
  · obtain ⟨U, h₁, h₂, hcard⟩ := exists_le_and_card_succ_of_lt h.lt
    have hU_lt : U < S₂ := lt_of_le_of_ne h₂ fun heq ↦ by rw [heq] at hcard; omega
    obtain rfl : S₁ = U := eq_of_le_of_not_lt h₁ fun hlt ↦ h.2 hlt hU_lt; omega
  · have hc₁ : S₁.card < U.card := by
      rw [card_def, card_def]; exact Finset.card_lt_card (Finset.coe_ssubset.mp h₁)
    have hc₂ : U.card < S₂.card := by
      rw [card_def, card_def]; exact Finset.card_lt_card (Finset.coe_ssubset.mp h₂)
    omega

/-- Constructive decidability of the covering relation on `ShiftedYoungDiagram`. -/
scoped instance instDecidableCovByShiftedYoungDiagram (S₁ S₂ : ShiftedYoungDiagram) :
    Decidable (S₁ ⋖ S₂) :=
  decidable_of_iff (S₁ ≤ S₂ ∧ S₂.card = S₁.card + 1) shiftedCovBy_iff_le_and_card_eq.symm

end ShiftedOrder

/-! ### 2. Bounded Staircase Sublattice and Self-Duality -/

section BoundedStaircase
open ShiftedYoungDiagram

/-- Shifted Young diagrams whose top row has length at most `m`. -/
@[expose] def Bounded (m : ℕ) : Type := { S : ShiftedYoungDiagram // S.rowLen 0 ≤ m }

namespace Bounded

/-- Construct an element of `Bounded m` from `S : ShiftedYoungDiagram` and `S.rowLen 0 ≤ m`. -/
def mk {m : ℕ} (S : ShiftedYoungDiagram) (h : S.rowLen 0 ≤ m) : Bounded m := ⟨S, h⟩
/-- Underlying shifted Young diagram of `S : Bounded m`. -/
def val {m : ℕ} (S : Bounded m) : ShiftedYoungDiagram := S.1
@[simp] theorem val_mk {m : ℕ} (S : ShiftedYoungDiagram) (h : S.rowLen 0 ≤ m) :
    (mk S h).val = S := (rfl)
/-- Coercion from `Bounded m` to `ShiftedYoungDiagram`. -/
instance instCoeOut (m : ℕ) : CoeOut (Bounded m) ShiftedYoungDiagram := ⟨val⟩
/-- Top-row bound `S.val.rowLen 0 ≤ m` for `S : Bounded m`. -/
theorem rowLen_zero_le {m : ℕ} (S : Bounded m) : S.val.rowLen 0 ≤ m := S.2

@[ext] theorem ext {m : ℕ} {S₁ S₂ : Bounded m} (h : S₁.val = S₂.val) : S₁ = S₂ := Subtype.ext h

/-- Partial order on `Bounded m` induced by `ShiftedYoungDiagram`. -/
instance instPartialOrder (m : ℕ) : PartialOrder (Bounded m) :=
  PartialOrder.lift val (fun _ _ ↦ Bounded.ext)

@[simp, grind =] theorem le_iff {m : ℕ} {S₁ S₂ : Bounded m} :
    S₁ ≤ S₂ ↔ S₁.val ≤ S₂.val := Iff.rfl
@[simp, grind =] theorem lt_iff {m : ℕ} {S₁ S₂ : Bounded m} :
    S₁ < S₂ ↔ S₁.val < S₂.val := Iff.rfl

/-- Join on `Bounded m`. -/
instance instMax (m : ℕ) : Max (Bounded m) where
  max S₁ S₂ := ⟨S₁.val ⊔ S₂.val, by rw [shiftedRowLen_sup]; exact max_le S₁.2 S₂.2⟩

/-- Meet on `Bounded m`. -/
instance instMin (m : ℕ) : Min (Bounded m) where
  min S₁ S₂ := ⟨S₁.val ⊓ S₂.val, by rw [shiftedRowLen_inf]; exact (min_le_left _ _).trans S₁.2⟩

@[simp, grind =] theorem val_sup {m : ℕ} (S₁ S₂ : Bounded m) :
    (S₁ ⊔ S₂).val = S₁.val ⊔ S₂.val := (rfl)
@[simp, grind =] theorem val_inf {m : ℕ} (S₁ S₂ : Bounded m) :
    (S₁ ⊓ S₂).val = S₁.val ⊓ S₂.val := (rfl)

/-- Distributive lattice structure on `Bounded m`. -/
instance instDistribLattice (m : ℕ) : DistribLattice (Bounded m) :=
  Function.Injective.distribLattice val (fun _ _ ↦ Bounded.ext) .rfl .rfl val_sup val_inf

/-- The shifted `m`-staircase diagram `(m, m - 1, …, 1)`. -/
def staircase (m : ℕ) : ShiftedYoungDiagram :=
  ofRowLensFin (fun i : Fin m ↦ m - i.val)
    (fun i j hij ↦ show m - j.val ≤ m - i.val by have : i.val ≤ j.val := hij; omega)
    (fun i j hij _ ↦ show m - j.val < m - i.val by
      have : i.val < j.val := hij; have := j.isLt; omega)

@[simp, grind =] theorem rowLen_staircase_of_lt {m i : ℕ} (hi : i < m) :
    (staircase m).rowLen i = m - i := rowLen_ofRowLensFin _ _ _ ⟨i, hi⟩
@[simp, grind =] theorem rowLen_staircase_of_le {m i : ℕ} (hi : m ≤ i) :
    (staircase m).rowLen i = 0 := rowLen_ofRowLensFin_eq_zero_of_le _ _ _ hi

/-- Cell membership characterization for `Bounded.staircase m`. -/
@[grind =] theorem mem_staircase_iff {m i j : ℕ} : (i, j) ∈ staircase m ↔ i ≤ j ∧ j < m := by
  rw [mem_iff_lt_add_rowLen]
  by_cases hi : i < m
  · rw [rowLen_staircase_of_lt hi]; omega
  · rw [rowLen_staircase_of_le (not_lt.mp hi)]; omega

private theorem cell_lt_of_mem {m : ℕ} (S : Bounded m) {i j : ℕ} (h : (i, j) ∈ S.val) :
    i ≤ j ∧ j < m := by
  rcases mem_iff.mp h with ⟨hij, hj_lt⟩
  have hsum := S.val.isStrictPartition.add_rowLen_le_of_le (Nat.zero_le i)
    (by omega : 0 < S.val.shape.rowLen i)
  have hm := S.rowLen_zero_le; rw [rowLen_def] at hm; omega

/-- Bounded order structure on `Bounded m`. -/
instance instBoundedOrder (m : ℕ) : BoundedOrder (Bounded m) where
  bot := mk ⊥ (by simp)
  bot_le S := by rw [le_iff, val_mk]; exact bot_le
  top := mk (staircase m) (by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact (rowLen_staircase_of_le le_rfl).le
    · rw [rowLen_staircase_of_lt hm]; omega)
  le_top S := by
    rw [le_iff, val_mk]
    exact fun ⟨i, j⟩ h ↦ mem_staircase_iff.mpr (by
      rcases mem_iff.mp h with ⟨hij, hj_lt⟩
      have := S.val.isStrictPartition.add_rowLen_le_of_le (Nat.zero_le i)
        (by omega : 0 < S.val.shape.rowLen i)
      have hm := S.rowLen_zero_le; rw [rowLen_def] at hm; omega)

@[simp, grind =] theorem val_bot (m : ℕ) : (⊥ : Bounded m).val = ⊥ := (rfl)
@[simp, grind =] theorem val_top (m : ℕ) : (⊤ : Bounded m).val = staircase m := (rfl)
/-- `Bounded m` is inhabited by `⊥`. -/
instance instInhabited (m : ℕ) : Inhabited (Bounded m) := ⟨⊥⟩
/-- Constructive decidable equality on `Bounded m`. -/
instance instDecidableEq (m : ℕ) : DecidableEq (Bounded m) :=
  fun S₁ S₂ ↦ decidable_of_iff (S₁.val = S₂.val) Bounded.ext_iff.symm

/-- Order isomorphism between `Bounded m` and `YoungDiagram.StrictBoxDiagram m`. -/
def orderIsoStrictBoxDiagram (m : ℕ) : Bounded m ≃o YoungDiagram.StrictBoxDiagram m where
  toFun S := ⟨S.val.shape, YoungDiagram.fitsInStrictBox_iff.mpr
    ⟨S.val.isStrictPartition, by rw [← rowLen_def]; exact S.2⟩⟩
  invFun σ := ⟨⟨σ.1, σ.isStrictPartition⟩, by rw [rowLen_def]; exact σ.rowLen_zero_le⟩
  left_inv _ := Bounded.ext (ShiftedYoungDiagram.ext rfl)
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := le_iff_shape_le.symm

@[simp, grind =] theorem coe_orderIsoStrictBoxDiagram_apply {m : ℕ} (S : Bounded m) :
    (orderIsoStrictBoxDiagram m S).1 = S.val.shape := (rfl)
@[simp, grind =] theorem val_orderIsoStrictBoxDiagram_symm_apply {m : ℕ}
    (σ : YoungDiagram.StrictBoxDiagram m) :
    ((orderIsoStrictBoxDiagram m).symm σ).val = ⟨σ.1, σ.isStrictPartition⟩ := (rfl)

/-- Canonical bijection between `Bounded m` and `Finset (Fin m)`. -/
def equivFinsetFin (m : ℕ) : Bounded m ≃ Finset (Fin m) :=
  (orderIsoStrictBoxDiagram m).toEquiv.trans (YoungDiagram.StrictBoxDiagram.equivFinsetFin m)

@[simp, grind =] theorem equivFinsetFin_apply {m : ℕ} (S : Bounded m) :
    equivFinsetFin m S =
      YoungDiagram.StrictBoxDiagram.equivFinsetFin m (orderIsoStrictBoxDiagram m S) := (rfl)

/-- Finite-type instance on `Bounded m`. -/
instance instFintype (m : ℕ) : Fintype (Bounded m) :=
  Fintype.ofEquiv (Finset (Fin m)) (equivFinsetFin m).symm

@[simp] theorem card_bounded (m : ℕ) : Fintype.card (Bounded m) = 2 ^ m := by
  rw [Fintype.card_congr (equivFinsetFin m), Fintype.card_finset, Fintype.card_fin]

/-- For every `0 < m`, `Bounded m` is nontrivial. -/
instance instNontrivial (m : ℕ) [NeZero m] : Nontrivial (Bounded m) :=
  Fintype.one_lt_card_iff_nontrivial.mp <| by
    rw [card_bounded]; exact Nat.one_lt_two_pow NeZero.out

/-- Row-length function `(m - i) - S.val.colLen (m - 1 - i)` for anti-diagonal
complementation. -/
def dualRowLen (m : ℕ) (S : Bounded m) (i : Fin m) : ℕ :=
  (m - i.val) - S.val.colLen (m - 1 - i.val)

/-- Anti-diagonal staircase complement on `Bounded m`. -/
def dual (m : ℕ) (S : Bounded m) : Bounded m :=
  have hcol_iff : ∀ c : ℕ, S.val.colLen c = c + 1 ↔ c < S.val.numRows := fun c ↦ by
    rw [← diag_mem_iff_lt_numRows, mem_iff_lt_colLen]; have := S.val.colLen_le_succ c; omega
  have hstrict : ∀ i j : Fin m, i < j → 0 < dualRowLen m S i →
      dualRowLen m S j < dualRowLen m S i := fun i j hij _ ↦ by
    have hij_lt : i.val < j.val := hij
    rcases Nat.eq_zero_or_pos (dualRowLen m S j) with _ | hfj; · omega
    have hcol_j := S.val.colLen_le_succ (m - 1 - j.val)
    have hnum_le : S.val.numRows ≤ m - 1 - j.val := not_lt.mp (mt (hcol_iff _).mpr
      (by dsimp [dualRowLen] at hfj; have := j.isLt; omega))
    have hcol_le : S.val.colLen (m - 1 - i.val) ≤ S.val.colLen (m - 1 - j.val) := by
      rcases Nat.eq_zero_or_pos (S.val.colLen (m - 1 - i.val)) with _ | hp'; · omega
      have hm : (S.val.colLen (m - 1 - i.val) - 1, m - 1 - i.val) ∈ S.val :=
        mem_iff_lt_colLen.mpr (by omega)
      have := diag_mem_iff_lt_numRows.mp (S.val.up_left_mem le_rfl le_rfl (mem_iff.mp hm).1 hm)
      have := mem_iff_lt_colLen.mp
        (S.val.up_left_mem le_rfl (by omega) (by omega : m - 1 - j.val ≤ m - 1 - i.val) hm)
      omega
    dsimp [dualRowLen] at hfj ⊢; have := j.isLt; omega
  have hanti : Antitone (dualRowLen m S) := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt; · exact le_rfl
    rcases Nat.eq_zero_or_pos (dualRowLen m S i) with h0 | hpos; swap
    · exact (hstrict i j hlt hpos).le
    have hcol_i := S.val.colLen_le_succ (m - 1 - i.val)
    have hi_lt : m - 1 - i.val < S.val.numRows :=
      (hcol_iff _).mp (by dsimp [dualRowLen] at h0; have := i.isLt; omega)
    have heq_j : S.val.colLen (m - 1 - j.val) = (m - 1 - j.val) + 1 :=
      (hcol_iff _).mpr (by omega)
    dsimp [dualRowLen]; have := j.isLt; omega
  ⟨ofRowLensFin (dualRowLen m S) hanti hstrict, by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ _ le_rfl).le
    · rw [rowLen_ofRowLensFin _ _ _ ⟨0, hm⟩]; dsimp [dualRowLen]; omega⟩

private theorem rowLen_dual_of_lt {m : ℕ} (S : Bounded m) {i : ℕ} (hi : i < m) :
    (dual m S).val.rowLen i = (m - i) - S.val.colLen (m - 1 - i) :=
  rowLen_ofRowLensFin (dualRowLen m S) _ _ ⟨i, hi⟩
private theorem rowLen_dual_of_le {m : ℕ} (S : Bounded m) {i : ℕ} (hi : m ≤ i) :
    (dual m S).val.rowLen i = 0 := rowLen_ofRowLensFin_eq_zero_of_le (dualRowLen m S) _ _ hi

/-- Cell membership characterization for `Bounded.dual m S`. -/
@[grind =] theorem mem_dual_iff {m : ℕ} {S : Bounded m} {i j : ℕ} :
    (i, j) ∈ (dual m S).val ↔ i ≤ j ∧ j < m ∧ (m - 1 - j, m - 1 - i) ∉ S.val := by
  rw [mem_iff_lt_add_rowLen]
  by_cases hi : i < m
  · rw [rowLen_dual_of_lt S hi, mem_iff_lt_colLen]
    have := S.val.colLen_le_succ (m - 1 - i); omega
  · rw [rowLen_dual_of_le S (not_lt.mp hi)]; omega

@[simp] theorem dual_dual {m : ℕ} (S : Bounded m) : dual m (dual m S) = S := by
  refine Bounded.ext (SetLike.ext fun ⟨i, j⟩ ↦ ?_)
  rw [mem_dual_iff]
  refine ⟨fun ⟨hij, hjm, hnot⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · by_contra hns
    have hrev : (m - 1 - (m - 1 - i), m - 1 - (m - 1 - j)) = (i, j) :=
      Prod.ext (by omega) (by omega)
    exact hnot (mem_dual_iff.mpr ⟨by omega, by omega, hrev.symm ▸ hns⟩)
  · rcases cell_lt_of_mem S hmem with ⟨hij, hjm⟩
    have hrev : (m - 1 - (m - 1 - i), m - 1 - (m - 1 - j)) = (i, j) :=
      Prod.ext (by omega) (by omega)
    exact ⟨hij, hjm, fun hc ↦ (mem_dual_iff.mp hc).2.2 (hrev.symm ▸ hmem)⟩

/-- `Bounded.dual m` reverses inclusion on `Bounded m`. -/
theorem dual_le_dual_iff {m : ℕ} {S₁ S₂ : Bounded m} :
    dual m S₁ ≤ dual m S₂ ↔ S₂ ≤ S₁ := by
  refine ⟨fun h ⟨i, j⟩ hij ↦ ?_, fun h ⟨i, j⟩ hij ↦ ?_⟩
  · rcases cell_lt_of_mem S₂ hij with ⟨hle, hjm⟩
    have hrev : (m - 1 - (m - 1 - i), m - 1 - (m - 1 - j)) = (i, j) :=
      Prod.ext (by omega) (by omega)
    by_contra hn₁
    have hm₁ : (m - 1 - j, m - 1 - i) ∈ (dual m S₁).val :=
      mem_dual_iff.mpr ⟨by omega, by omega, hrev.symm ▸ hn₁⟩
    exact (mem_dual_iff.mp (h hm₁)).2.2 (hrev.symm ▸ hij)
  · rcases mem_dual_iff.mp hij with ⟨hle, hjm, hn₁⟩
    exact mem_dual_iff.mpr ⟨hle, hjm, fun hm₂ ↦ hn₁ (h hm₂)⟩

/-- Self-duality order isomorphism `Bounded m ≃o (Bounded m)ᵒᵈ` given by anti-diagonal
complementation inside the shifted `m`-staircase. -/
def selfDualOrderIso (m : ℕ) : Bounded m ≃o (Bounded m)ᵒᵈ where
  toFun S := OrderDual.toDual (dual m S)
  invFun S := dual m (OrderDual.ofDual S)
  left_inv := dual_dual
  right_inv S := congrArg OrderDual.toDual (dual_dual (OrderDual.ofDual S))
  map_rel_iff' {S₁ S₂} := by change dual m S₂ ≤ dual m S₁ ↔ S₁ ≤ S₂; exact dual_le_dual_iff

@[simp, grind =] theorem ofDual_selfDualOrderIso_apply {m : ℕ} (S : Bounded m) :
    OrderDual.ofDual (selfDualOrderIso m S) = dual m S := (rfl)
@[simp, grind =] theorem selfDualOrderIso_symm_apply {m : ℕ} (S : (Bounded m)ᵒᵈ) :
    (selfDualOrderIso m).symm S = dual m (OrderDual.ofDual S) := (rfl)

end Bounded
end BoundedStaircase

/-! ### 3. Rank Generating Function of Shifted Diagrams -/

section RankGeneratingFunction
open ShiftedYoungDiagram

private theorem sum_equivFinsetIcc_eq_card {q : ℕ} (σ : YoungDiagram.StrictBoxDiagram q) :
    ∑ t ∈ (YoungDiagram.StrictBoxDiagram.equivFinsetIcc q σ).1, t = σ.1.card := by
  let P : Finset (Fin q) := Finset.univ.filter fun i : Fin q ↦ 0 < σ.1.rowLen i.val
  have hA : (YoungDiagram.StrictBoxDiagram.equivFinsetIcc q σ).1 =
      P.image (fun i : Fin q ↦ σ.1.rowLen i.val) := by
    ext p; simp only [YoungDiagram.StrictBoxDiagram.mem_equivFinsetIcc_iff, Finset.mem_image, P,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hp, i, hi⟩ ↦ ⟨i, hi ▸ hp, hi⟩, fun ⟨i, hi, hp⟩ ↦ ⟨hp ▸ hi, i, hp⟩⟩
  have hinj : Set.InjOn (fun i : Fin q ↦ σ.1.rowLen i.val) P := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    dsimp only at heq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · have := YoungDiagram.isStrictPartition_iff.mp σ.isStrictPartition i₁.val i₂.val hlt hi₁
      omega
    · rfl
    · have := YoungDiagram.isStrictPartition_iff.mp σ.isStrictPartition i₂.val i₁.val hgt hi₂
      omega
  rw [hA, Finset.sum_image hinj, ← σ.sum_part_eq_card]; simp_rw [σ.part_apply]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by simpa [P] using hi

/-- **Rank generating function of shifted Young diagrams**: for every `q : ℕ`, the number of
shifted Young diagrams of size `q` equals the `X ^ q`-coefficient of
`∏_{t=1}^q (1 + X ^ t)`. -/
theorem shiftedCard_eq_coeff_prod (q : ℕ) :
    Nat.card { S : ShiftedYoungDiagram // S.card = q } =
      (∏ t ∈ Finset.Icc 1 q, (1 + Polynomial.X ^ t : Polynomial ℕ)).coeff q := by
  let target : Finset (Finset ℕ) := (Finset.Icc 1 q).powerset.filter fun A ↦ ∑ t ∈ A, t = q
  have hrow0 : ∀ S : ShiftedYoungDiagram, S.rowLen 0 ≤ S.card := fun S ↦ by
    rw [rowLen_def, S.shape.rowLen_eq_card, card_eq_shape_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  let e₁ : { S : ShiftedYoungDiagram // S.card = q } ≃
      { σ : YoungDiagram.StrictBoxDiagram q // σ.1.card = q } :=
    { toFun := fun S ↦ ⟨⟨S.1.shape, YoungDiagram.fitsInStrictBox_iff.mpr
        ⟨S.1.isStrictPartition, by rw [← rowLen_def]; exact (hrow0 S.1).trans_eq S.2⟩⟩,
        by rw [← S.1.card_eq_shape_card, S.2]⟩
      invFun := fun σ ↦ ⟨⟨σ.1.1, σ.1.isStrictPartition⟩, by rw [card_eq_shape_card, σ.2]⟩
      left_inv := fun _ ↦ Subtype.ext (ShiftedYoungDiagram.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  let e₂ : { σ : YoungDiagram.StrictBoxDiagram q // σ.1.card = q } ≃
      { A : Finset ℕ // A ∈ target } :=
    { toFun := fun σ ↦ ⟨(YoungDiagram.StrictBoxDiagram.equivFinsetIcc q σ.1).1,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (YoungDiagram.StrictBoxDiagram.equivFinsetIcc q σ.1).2,
          (sum_equivFinsetIcc_eq_card σ.1).trans σ.2⟩⟩
      invFun := fun A ↦
        let σ := (YoungDiagram.StrictBoxDiagram.equivFinsetIcc q).symm
          ⟨A.1, Finset.mem_powerset.mp (Finset.mem_filter.mp A.2).1⟩
        ⟨σ, by
          have hsum := sum_equivFinsetIcc_eq_card σ
          rw [Equiv.apply_symm_apply] at hsum
          exact hsum.symm.trans (Finset.mem_filter.mp A.2).2⟩
      left_inv := fun σ ↦ Subtype.ext (Equiv.symm_apply_apply _ σ.1)
      right_inv := fun A ↦ Subtype.ext <| by
        dsimp only; exact congrArg Subtype.val (Equiv.apply_symm_apply
          (YoungDiagram.StrictBoxDiagram.equivFinsetIcc q)
          ⟨A.1, Finset.mem_powerset.mp (Finset.mem_filter.mp A.2).1⟩) }
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.prod_one_add]
  have hpow : ∀ A : Finset ℕ, (∏ t ∈ A, (Polynomial.X ^ t : Polynomial ℕ)) =
      Polynomial.X ^ (∑ t ∈ A, t) := fun A ↦ Finset.prod_pow_eq_pow_sum A id Polynomial.X
  simp_rw [hpow]; simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext A
  simp only [target, Finset.mem_filter, eq_comm]

end RankGeneratingFunction

/-! ### 4. Saturated Chains and Schur's Shifted Hook-Length Formula -/

section SaturatedChains
open ShiftedYoungDiagram

/-- A **saturated chain** in `ShiftedYoungDiagram` from `⊥` to `S`, necessarily of length
`S.card` (`S.card + 1` vertices). -/
@[ext]
structure SaturatedChainTo (S : ShiftedYoungDiagram) where
  /-- Sequence of `S.card + 1` shifted Young diagrams along the chain. -/
  chain : Fin (S.card + 1) → ShiftedYoungDiagram
  /-- The chain starts at `⊥`. -/
  chain_zero : chain 0 = ⊥
  /-- The chain ends at `S`. -/
  chain_last : chain (Fin.last S.card) = S
  /-- Every consecutive step in the chain is a covering relation. -/
  chain_covBy : ∀ i : Fin S.card, chain i.castSucc ⋖ chain i.succ

namespace SaturatedChainTo

/-- Step `k` of a saturated chain from `⊥` to `S` has cell cardinality `k`. -/
theorem card_chain {S : ShiftedYoungDiagram} (C : SaturatedChainTo S)
    (k : Fin (S.card + 1)) : (C.chain k).card = k.val := by
  induction k using Fin.induction with
  | zero => rw [C.chain_zero, card_bot, Fin.val_zero]
  | succ i ih =>
    rw [(shiftedCovBy_iff_le_and_card_eq.mp (C.chain_covBy i)).2, ih, Fin.val_castSucc,
      Fin.val_succ]

/-- Constructive decidable equality on `SaturatedChainTo S`. -/
instance instDecidableEq (S : ShiftedYoungDiagram) : DecidableEq (SaturatedChainTo S) :=
  fun C₁ C₂ ↦ decidable_of_iff (C₁.chain = C₂.chain) SaturatedChainTo.ext_iff.symm

/-- Finite-type structure on `SaturatedChainTo S`. -/
instance instFintype (S : ShiftedYoungDiagram) : Fintype (SaturatedChainTo S) :=
  Fintype.ofEquiv
    { f : Fin (S.card + 1) → { T : ShiftedYoungDiagram // T ∈ Finset.Iic S } //
      (f 0).1 = ⊥ ∧ (f (Fin.last S.card)).1 = S ∧
        ∀ i : Fin S.card, (f i.castSucc).1 ⋖ (f i.succ).1 }
    { toFun := fun f ↦ ⟨fun k ↦ (f.1 k).1, f.2.1, f.2.2.1, f.2.2.2⟩
      invFun := fun C ↦ ⟨fun k ↦ ⟨C.chain k, Finset.mem_Iic.mpr
        (((Fin.strictMono_iff_lt_succ.mpr fun i ↦ (C.chain_covBy i).lt).monotone
          (Fin.le_last k)).trans_eq C.chain_last)⟩, C.chain_zero, C.chain_last, C.chain_covBy⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ SaturatedChainTo.ext rfl }

end SaturatedChainTo

/-- Number `ℓ(S)` of saturated chains in `ShiftedYoungDiagram` from `⊥` to `S`. -/
def shiftedSaturatedChainCount (S : ShiftedYoungDiagram) : ℕ :=
  Fintype.card (SaturatedChainTo S)
theorem shiftedSaturatedChainCount_def (S : ShiftedYoungDiagram) :
    shiftedSaturatedChainCount S = Fintype.card (SaturatedChainTo S) := (rfl)

@[simp] theorem shiftedSaturatedChainCount_bot :
    shiftedSaturatedChainCount ⊥ = 1 := by
  rw [shiftedSaturatedChainCount_def]
  refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ ⊥, rfl, rfl, fun i ↦
    absurd (i.isLt.trans_eq card_bot) (Nat.not_lt_zero _)⟩, fun C ↦ ?_⟩
  ext k; have hk_lt := k.isLt.trans_eq (congrArg (· + 1) card_bot)
  rw [show k = 0 from Fin.ext (by dsimp; omega), C.chain_zero]

/-- Top-step recursion for `shiftedSaturatedChainCount`: for any non-empty shifted diagram
`S ≠ ⊥`,
`shiftedSaturatedChainCount S = ∑ T ∈ (Finset.Iic S).filter (· ⋖ S),`
`shiftedSaturatedChainCount T`. -/
theorem shiftedSaturatedChainCount_eq_sum_covBy {S : ShiftedYoungDiagram} (hS : S ≠ ⊥) :
    shiftedSaturatedChainCount S =
      ∑ T ∈ (Finset.Iic S).filter (· ⋖ S), shiftedSaturatedChainCount T := by
  have hpos : 0 < S.card := by
    by_contra h0; rw [card_def] at h0
    exact hS (SetLike.coe_injective (Finset.coe_inj.mpr
      ((Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)).trans cells_bot.symm)))
  let ilast : Fin S.card := ⟨S.card - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hilast_succ : ilast.succ = Fin.last S.card := Fin.ext (by dsimp [ilast]; omega)
  let L := (Finset.Iic S).filter (· ⋖ S)
  rw [shiftedSaturatedChainCount_def, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise
      (f := fun C : SaturatedChainTo S ↦ C.chain ilast.castSucc)
      (t := L) fun C _ ↦ by
        have hc := C.chain_covBy ilast; rw [hilast_succ, C.chain_last] at hc
        exact Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hc.le, hc⟩]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hcov : T ⋖ S := (Finset.mem_filter.mp hT).2
  have hcard : S.card = T.card + 1 := (shiftedCovBy_iff_le_and_card_eq.mp hcov).2
  rw [shiftedSaturatedChainCount_def, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun C ↦
        { chain := fun k ↦ C.1.chain ⟨k.val, by omega⟩
          chain_zero := C.1.chain_zero
          chain_last := (congrArg C.1.chain (Fin.ext (by dsimp [ilast]; omega))).trans
            (Finset.mem_filter.mp C.2).2
          chain_covBy := fun i ↦ C.1.chain_covBy ⟨i.val, by omega⟩ }
      invFun := fun D ↦
        ⟨{ chain := fun k ↦ if hk : k.val < T.card + 1 then D.chain ⟨k.val, hk⟩ else S
           chain_zero := by simp only [Fin.val_zero, Nat.succ_pos]; exact D.chain_zero
           chain_last := dite_eq_right (by dsimp [Fin.last]; omega)
           chain_covBy := fun i ↦ by
             by_cases hi : i.val < T.card
             · rw [dite_eq_left (by dsimp; omega), dite_eq_left (by dsimp; omega)]
               exact D.chain_covBy ⟨i.val, hi⟩
             · rw [dite_eq_left (by dsimp; omega), dite_eq_right (by dsimp; omega),
                 show (⟨i.castSucc.val, by dsimp; omega⟩ : Fin (T.card + 1)) =
                   Fin.last T.card from Fin.ext (by have := i.isLt; dsimp [Fin.last]; omega),
                 D.chain_last]
               exact hcov },
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
           dsimp only; have hlt : ilast.castSucc.val < T.card + 1 := by dsimp [ilast]; omega
           rw [dite_eq_left hlt, show (⟨ilast.castSucc.val, hlt⟩ : Fin (T.card + 1)) =
             Fin.last T.card from Fin.ext (by dsimp [ilast]; omega), D.chain_last]⟩⟩
      left_inv := fun C ↦ Subtype.ext <| SaturatedChainTo.ext <| funext fun k ↦ by
        dsimp only; split_ifs with hk
        · rfl
        · rw [show k = Fin.last S.card from
              Fin.ext (by have := k.isLt; dsimp [Fin.last]; omega),
            C.1.chain_last]
      right_inv := fun D ↦ SaturatedChainTo.ext <| funext fun k ↦ by
        dsimp only; rw [dite_eq_left k.isLt] }

private noncomputable def schurTerm (n m : ℕ) (x : ℕ → ℕ) : ℚ :=
  ((n.factorial : ℚ) / ∏ i ∈ Finset.range m, ((x i).factorial : ℚ)) *
    ∏ r ∈ Finset.range m, ∏ s ∈ Finset.Ico (r + 1) m,
      ((x r : ℚ) - (x s : ℚ)) / ((x r : ℚ) + (x s : ℚ))

private theorem schurTerm_extend_zero (n f : ℕ) (x : ℕ → ℕ)
    (hpos : ∀ r < f, 0 < x r) (hf0 : x f = 0) :
    schurTerm n (f + 1) x = schurTerm n f x := by
  simp only [schurTerm]
  rw [Finset.prod_range_succ, hf0, Nat.factorial_zero, Nat.cast_one, mul_one]; congr 1
  rw [Finset.prod_range_succ, show (∏ s ∈ Finset.Ico (f + 1) (f + 1),
      ((x f : ℚ) - (x s : ℚ)) / ((x f : ℚ) + (x s : ℚ))) = 1 by simp, mul_one]
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  have hr_lt := Finset.mem_range.mp hr
  rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt hr_lt), hf0, Nat.cast_zero, sub_zero, add_zero,
    div_self (Nat.cast_ne_zero.mpr (hpos r hr_lt).ne'), mul_one]

private theorem sum_schur_weights_eq_sum {f : ℕ} (hf : 0 < f) (x : ℕ → ℚ)
    (hx_ge : ∀ i < f, 1 ≤ x i) (hx_anti : ∀ i j, i < j → j < f → x j + 1 ≤ x i) :
    let u : ℕ → ℚ := fun j ↦ x j ^ 2 - x j
    let v : ℕ → ℚ := fun j ↦ x j ^ 2 + x j
    ∑ i ∈ Finset.range f, x i * (∏ j ∈ (Finset.range f).erase i, (u i - v j) / (u i - u j)) =
      ∑ i ∈ Finset.range f, x i := by
  intro u v
  let α : ℕ → ℚ := fun i ↦ x i * ∏ j ∈ (Finset.range f).erase i, (u i - v j) / (u i - u j)
  have hu_ne : ∀ {i j : ℕ}, i < f → j < f → i ≠ j → u i - u j ≠ 0 := by
    intro i j hi hj hne
    rw [show u i - u j = (x i - x j) * (x i + x j - 1) by dsimp [u]; ring]
    rcases lt_or_gt_of_ne hne with hij | hji
    · have := hx_anti i j hij hj; have := hx_ge j hj
      exact mul_ne_zero (by linarith) (by linarith)
    · have := hx_anti j i hji hi; have := hx_ge i hi
      exact mul_ne_zero (by linarith) (by linarith)
  let P : Polynomial ℚ := ∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (v j))
  let Q : Polynomial ℚ := ∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (u j))
  let L : ℕ → Polynomial ℚ := fun i ↦
    ∏ j ∈ (Finset.range f).erase i, (Polynomial.X - Polynomial.C (u j))
  let R : Polynomial ℚ := Q - Polynomial.C 2 * ∑ i ∈ Finset.range f, Polynomial.C (α i) * L i
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = f := by
    dsimp only [P]; rw [Polynomial.natDegree_prod_of_monic (h := fun _ _ ↦
      Polynomial.monic_X_sub_C _)]; simp
  have hQ_deg : Q.natDegree = f := by
    dsimp only [Q]; rw [Polynomial.natDegree_prod_of_monic (h := fun _ _ ↦
      Polynomial.monic_X_sub_C _)]; simp
  have hL_monic : ∀ i ∈ Finset.range f, (L i).Monic := fun _ _ ↦
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hL_deg : ∀ i ∈ Finset.range f, (L i).natDegree = f - 1 := fun i hi ↦ by
    dsimp only [L]; rw [Polynomial.natDegree_prod_of_monic (h := fun _ _ ↦
      Polynomial.monic_X_sub_C _)]; simp [Finset.card_erase_of_mem hi]
  have hPR_deg : (P - R).natDegree < f := by
    refine Nat.lt_of_le_of_lt (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_)
      (Nat.sub_lt hf Nat.one_pos)
    have hdf : f ≤ d := by omega
    simp only [R, sub_sub_eq_add_sub, Polynomial.coeff_sub, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have hL0 : ∑ i ∈ Finset.range f, α i * (L i).coeff d = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hL_deg i hi]; omega), mul_zero]
    rcases eq_or_lt_of_le hdf with rfl | hgt
    · rw [show P.coeff f = 1 by rw [← hP_deg]; exact hP_monic.leadingCoeff,
        show Q.coeff f = 1 by rw [← hQ_deg]; exact hQ_monic.leadingCoeff, hL0]; ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hQ_deg ▸ hgt), hL0]; ring
  have hu_inj : Function.Injective (fun k : Fin f ↦ u k.val) := fun k₁ k₂ heq ↦ by
    by_contra hne; exact hu_ne k₁.isLt k₂.isLt (fun hv ↦ hne (Fin.ext hv)) (by linarith)
  have heval : ∀ k : Fin f, (P - R).eval (u k.val) = 0 := fun k ↦ by
    have hk_mem : k.val ∈ Finset.range f := Finset.mem_range.mpr k.isLt
    simp only [Polynomial.eval_sub, P, Q, R, L, Polynomial.eval_prod, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_finsetSum]
    have hQ0 : ∏ j ∈ Finset.range f, (u k.val - u j) = 0 :=
      Finset.prod_eq_zero hk_mem (sub_self _)
    have hsum : (∑ i ∈ Finset.range f, α i * ∏ j ∈ (Finset.range f).erase i, (u k.val - u j)) =
        α k.val * ∏ j ∈ (Finset.range f).erase k.val, (u k.val - u j) := by
      rw [← Finset.add_sum_erase _ _ hk_mem, Finset.sum_eq_zero fun i hi ↦ ?_, add_zero]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1.symm, hk_mem⟩)
        (sub_self _), mul_zero]
    rw [hQ0, hsum]; dsimp only [α]
    rw [mul_assoc, ← Finset.prod_mul_distrib, show (∏ j ∈ (Finset.range f).erase k.val,
        ((u k.val - v j) / (u k.val - u j) * (u k.val - u j))) =
        ∏ j ∈ (Finset.range f).erase k.val, (u k.val - v j) from
      Finset.prod_congr rfl fun j hj ↦ div_mul_cancel₀ _
        (hu_ne k.isLt (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
          (Finset.mem_erase.mp hj).1.symm),
      ← Finset.mul_prod_erase _ _ hk_mem,
      show u k.val - v k.val = -2 * x k.val by dsimp [u, v]; ring]; ring
  have hP_eq_R : P = R := sub_eq_zero.mp <|
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - R) hu_inj heval
      (by simpa using hPR_deg)
  have hP_coeff : P.coeff (f - 1) = -∑ j ∈ Finset.range f, v j := by
    simpa [P] using Polynomial.prod_X_sub_C_coeff_card_pred (Finset.range f) v (by simpa using hf)
  have hQ_coeff : Q.coeff (f - 1) = -∑ j ∈ Finset.range f, u j := by
    simpa [Q] using Polynomial.prod_X_sub_C_coeff_card_pred (Finset.range f) u (by simpa using hf)
  have hR_coeff : R.coeff (f - 1) =
      (-∑ j ∈ Finset.range f, u j) - 2 * ∑ i ∈ Finset.range f, α i := by
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
      hQ_coeff]
    congr 2; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show (L i).coeff (f - 1) = 1 by rw [← hL_deg i hi]; exact (hL_monic i hi).leadingCoeff,
      mul_one]
  have heq_coeff := congrArg (fun p : Polynomial ℚ ↦ p.coeff (f - 1)) hP_eq_R
  rw [hP_coeff, hR_coeff] at heq_coeff
  have hdiff_sum : (∑ j ∈ Finset.range f, v j) - (∑ j ∈ Finset.range f, u j) =
      2 * ∑ j ∈ Finset.range f, x j := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [u, v]; ring
  linarith

private theorem schurTerm_update_pred_eq {S : ShiftedYoungDiagram} (hcard_pos : 0 < S.card)
    {i : ℕ} (hi : i < S.numRows) :
    let f := S.numRows
    let x : ℕ → ℚ := fun r ↦ (S.rowLen r : ℚ)
    let u : ℕ → ℚ := fun r ↦ x r ^ 2 - x r
    let v : ℕ → ℚ := fun r ↦ x r ^ 2 + x r
    schurTerm (S.card - 1) f (fun r ↦ if r = i then S.rowLen i - 1 else S.rowLen r) =
      schurTerm S.card f S.rowLen *
        ((x i / (S.card : ℚ)) * ∏ j ∈ (Finset.range f).erase i, (u i - v j) / (u i - u j)) := by
  intro f x u v
  let y : ℕ → ℕ := fun r ↦ if r = i then S.rowLen i - 1 else S.rowLen r
  have hi_mem : i ∈ Finset.range f := Finset.mem_range.mpr hi
  have hrow_pos : ∀ r < f, 0 < S.rowLen r := fun r hr ↦ rowLen_pos_iff_lt_numRows.mpr hr
  have hx_gt : ∀ {r s : ℕ}, r < s → s < f → (S.rowLen s : ℚ) + 1 ≤ (S.rowLen r : ℚ) :=
    fun hrs hsf ↦ by
      exact_mod_cast Nat.succ_le_of_lt (S.rowLen_strictAnti hrs (hrow_pos _ (hrs.trans hsf)))
  have hy_cast : ∀ r, (y r : ℚ) = if r = i then x i - 1 else x r := fun r ↦ by
    dsimp [y, x]; split_ifs with hri
    · subst hri; rw [Nat.cast_sub (Nat.succ_le_of_lt (hrow_pos r hi)), Nat.cast_one]
    · rfl
  have hfact_part : (((S.card - 1).factorial : ℚ) / ∏ r ∈ Finset.range f, ((y r).factorial : ℚ)) =
      ((S.card.factorial : ℚ) / ∏ r ∈ Finset.range f, ((S.rowLen r).factorial : ℚ)) *
        (x i / (S.card : ℚ)) := by
    have hfact_S : (S.card.factorial : ℚ) = (S.card : ℚ) * ((S.card - 1).factorial : ℚ) := by
      rw [← Nat.cast_mul, Nat.mul_factorial_pred hcard_pos.ne']
    have hfact_row : ∏ r ∈ Finset.range f, ((S.rowLen r).factorial : ℚ) =
        x i * ∏ r ∈ Finset.range f, ((y r).factorial : ℚ) := by
      rw [← Finset.mul_prod_erase _ _ hi_mem,
        ← Finset.mul_prod_erase (Finset.range f) (fun r ↦ ((y r).factorial : ℚ)) hi_mem,
        ← mul_assoc]
      refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun r hr ↦ ?_)
      · dsimp [y, x]
        rw [ite_eq_left rfl, ← Nat.cast_mul, Nat.mul_factorial_pred (hrow_pos i hi).ne']
      · dsimp [y]; rw [ite_eq_right (Finset.ne_of_mem_erase hr)]
    have : (S.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have : x i ≠ 0 := Nat.cast_ne_zero.mpr (hrow_pos i hi).ne'
    have : (∏ r ∈ Finset.range f, ((y r).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfact_S, hfact_row]; field_simp
  let g : ℕ → ℚ := fun j ↦ (u i - v j) / (u i - u j)
  have hpair : ∀ r ∈ Finset.range f, ∀ s ∈ Finset.Ico (r + 1) f,
      ((y r : ℚ) - (y s : ℚ)) / ((y r : ℚ) + (y s : ℚ)) =
        ((x r - x s) / (x r + x s)) * (if s = i then g r else if r = i then g s else 1) := by
    intro r _ s hs
    rcases Finset.mem_Ico.mp hs with ⟨hrs, hs_lt_f⟩
    have h1 : x s + 1 ≤ x r := hx_gt hrs hs_lt_f
    have h2 : (1 : ℚ) ≤ x s := Nat.one_le_cast.mpr (hrow_pos s hs_lt_f)
    rw [hy_cast r, hy_cast s]; dsimp only [g]
    by_cases hsi : s = i
    · subst hsi
      rw [ite_eq_right (Nat.ne_of_lt hrs), ite_eq_left rfl, ite_eq_left rfl, div_mul_div_comm]
      have hu_sr : u s - u r ≠ 0 := by
        rw [show u s - u r = (x s - x r) * (x s + x r - 1) by dsimp [u]; ring]
        exact mul_ne_zero (by linarith) (by linarith)
      rw [div_eq_div_iff (by linarith) (mul_ne_zero (by linarith) hu_sr)]; dsimp [u, v]; ring
    · rw [ite_eq_right hsi, ite_eq_right hsi]
      by_cases hri : r = i
      · subst hri; rw [ite_eq_left rfl, ite_eq_left rfl, div_mul_div_comm]
        have hu_rs : u r - u s ≠ 0 := by
          rw [show u r - u s = (x r - x s) * (x r + x s - 1) by dsimp [u]; ring]
          exact mul_ne_zero (by linarith) (by linarith)
        rw [div_eq_div_iff (by linarith) (mul_ne_zero (by linarith) hu_rs)]; dsimp [u, v]; ring
      · rw [ite_eq_right hri, ite_eq_right hri, mul_one]
  have hprod_split :
      (∏ r ∈ Finset.range f, ∏ s ∈ Finset.Ico (r + 1) f,
        (if s = i then g r else if r = i then g s else (1 : ℚ))) =
        ∏ j ∈ (Finset.range f).erase i, g j := by
    have hinner : ∀ r ∈ Finset.range f,
        (∏ s ∈ Finset.Ico (r + 1) f, (if s = i then g r else if r = i then g s else 1)) =
          if r < i then g r else if r = i then ∏ s ∈ Finset.Ico (i + 1) f, g s else 1 := by
      intro r _; rcases lt_trichotomy r i with hlt | heq | hgt
      · rw [ite_eq_left hlt, ← Finset.mul_prod_erase _ _ (Finset.mem_Ico.mpr ⟨hlt, hi⟩),
          ite_eq_left rfl, Finset.prod_eq_one fun s hs ↦ by
            rw [ite_eq_right (Finset.mem_erase.mp hs).1, ite_eq_right hlt.ne], mul_one]
      · subst heq; rw [ite_eq_right (lt_irrefl r), ite_eq_left rfl]
        exact Finset.prod_congr rfl fun s hs ↦ by
          have hrs : r < s := (Finset.mem_Ico.mp hs).1; rw [ite_eq_right hrs.ne', ite_eq_left rfl]
      · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hgt.ne']
        exact Finset.prod_eq_one fun s hs ↦ by
          have hrs : r < s := (Finset.mem_Ico.mp hs).1
          rw [ite_eq_right (hgt.trans hrs).ne', ite_eq_right hgt.ne']
    have herase : (Finset.range f).erase i = Finset.range i ∪ Finset.Ico (i + 1) f := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [Finset.prod_congr rfl hinner, herase,
      Finset.prod_union (Finset.disjoint_left.mpr fun j h₁ h₂ ↦ by
        have := Finset.mem_range.mp h₁; have := (Finset.mem_Ico.mp h₂).1; omega),
      show Finset.range f = Finset.range (i + 1) ∪ Finset.Ico (i + 1) f by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega,
      Finset.prod_union (Finset.disjoint_left.mpr fun j h₁ h₂ ↦ by
        have := Finset.mem_range.mp h₁; have := (Finset.mem_Ico.mp h₂).1; omega),
      Finset.prod_range_succ,
      show (∏ r ∈ Finset.range i,
        if r < i then g r else if r = i then ∏ s ∈ Finset.Ico (i + 1) f, g s else 1) =
        ∏ r ∈ Finset.range i, g r from
        Finset.prod_congr rfl fun r hr ↦ ite_eq_left (Finset.mem_range.mp hr),
      show (∏ r ∈ Finset.Ico (i + 1) f,
        if r < i then g r else if r = i then ∏ s ∈ Finset.Ico (i + 1) f, g s else 1) = 1 from
        Finset.prod_eq_one fun r hr ↦ by
          have hgt : i < r := (Finset.mem_Ico.mp hr).1
          rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hgt.ne'],
      mul_one, ite_eq_right (lt_irrefl i), ite_eq_left rfl]
  simp only [schurTerm]
  have hprod_all : (∏ r ∈ Finset.range f, ∏ s ∈ Finset.Ico (r + 1) f,
      ((y r : ℚ) - (y s : ℚ)) / ((y r : ℚ) + (y s : ℚ))) =
      (∏ r ∈ Finset.range f, ∏ s ∈ Finset.Ico (r + 1) f, ((x r - x s) / (x r + x s))) *
        (∏ j ∈ (Finset.range f).erase i, g j) := by
    rw [Finset.prod_congr rfl fun r hr ↦ Finset.prod_congr rfl fun s hs ↦ hpair r hr s hs]
    simp only [Finset.prod_mul_distrib, hprod_split]
  rw [hfact_part, hprod_all]; dsimp only [x, g]; ring

private theorem covBy_exists_row {T S : ShiftedYoungDiagram} (hcov : T ⋖ S) :
    ∃ i ∈ Finset.range S.numRows,
      T.rowLen = fun r ↦ if r = i then S.rowLen i - 1 else S.rowLen r := by
  rcases shiftedCovBy_iff_le_and_card_eq.mp hcov with ⟨hle, hScard⟩
  have hshape_le : T.shape ≤ S.shape := le_iff_shape_le.mp hle
  have hsdiff : (S.shape.cells \ T.shape.cells).card = 1 := by
    rw [Finset.card_sdiff_of_subset hshape_le]
    have := S.card_eq_shape_card; have := T.card_eq_shape_card
    change S.shape.card - T.shape.card = 1; omega
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hsdiff
  obtain ⟨hcS, hcT⟩ := Finset.mem_sdiff.mp (hc_eq ▸ Finset.mem_singleton_self c)
  have hmemT : ∀ d ∈ S.shape, d ≠ c → d ∈ T.shape := fun d hd hne ↦ by
    by_contra hdT; exact hne (Finset.mem_singleton.mp (hc_eq ▸ Finset.mem_sdiff.mpr ⟨hd, hdT⟩))
  have hc_corner : YoungDiagram.IsCorner S.shape c :=
    (YoungDiagram.isCorner_def S.shape c).mpr ⟨hcS,
      fun hm ↦ hcT (T.shape.up_left_mem le_rfl (Nat.le_succ _)
        (hmemT _ hm fun heq ↦ by have := congrArg Prod.snd heq; omega)),
      fun hm ↦ hcT (T.shape.up_left_mem (Nat.le_succ _) le_rfl
        (hmemT _ hm fun heq ↦ by have := congrArg Prod.fst heq; omega))⟩
  have hT_erase : T.shape = S.shape.erase c := by
    ext d; rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, hc_corner.mem_erase_iff]
    exact ⟨fun hd ↦ ⟨hshape_le hd, fun heq ↦ hcT (heq ▸ hd)⟩, fun ⟨hd, hne⟩ ↦ hmemT d hd hne⟩
  refine ⟨c.1, Finset.mem_range.mpr (by rw [numRows_def]; exact hc_corner.fst_lt_colLen_zero),
    funext fun r ↦ ?_⟩
  rw [rowLen_def, hT_erase, hc_corner.rowLen_erase, ← rowLen_def]
  rcases eq_or_ne r c.1 with rfl | hne <;> [simp; rw [ite_eq_right hne.symm, ite_eq_right hne]]

/-- **Schur's shifted hook-length formula**: the number of saturated chains from `⊥` to `S` in
`ShiftedYoungDiagram` equals
`(S.card! / ∏ i < S.numRows, (S.rowLen i)!) * ∏_{r < s < S.numRows} (λ_r - λ_s) / (λ_r + λ_s)`,
where `λ_i = S.rowLen i`. -/
theorem cast_shiftedSaturatedChainCount_eq_schur (S : ShiftedYoungDiagram) :
    (shiftedSaturatedChainCount S : ℚ) =
      ((S.card.factorial : ℚ) / ∏ i ∈ Finset.range S.numRows, ((S.rowLen i).factorial : ℚ)) *
        ∏ r ∈ Finset.range S.numRows, ∏ s ∈ Finset.Ico (r + 1) S.numRows,
          ((S.rowLen r : ℚ) - (S.rowLen s : ℚ)) / ((S.rowLen r : ℚ) + (S.rowLen s : ℚ)) := by
  change (shiftedSaturatedChainCount S : ℚ) = schurTerm S.card S.numRows S.rowLen
  suffices ∀ n : ℕ, ∀ S : ShiftedYoungDiagram, S.card = n →
      (shiftedSaturatedChainCount S : ℚ) = schurTerm S.card S.numRows S.rowLen from
    this S.card S rfl
  intro n; induction n with
  | zero =>
    intro S h0; rw [card_def] at h0
    obtain rfl : S = ⊥ := SetLike.coe_injective (Finset.coe_inj.mpr
      ((Finset.card_eq_zero.mp h0).trans cells_bot.symm))
    rw [shiftedSaturatedChainCount_bot, schurTerm, card_bot, numRows_bot]; simp
  | succ m ih =>
    intro S hcard
    have hS_ne : S ≠ ⊥ := fun hbot ↦ by rw [hbot, card_bot] at hcard; omega
    have hcard_pos : 0 < S.card := by omega
    have hf_pos : 0 < S.numRows := by
      by_contra hf0
      have h0 : S.card = 0 := by
        rw [card_eq_shape_card,
          S.shape.card_eq_sum_range_rowLen (N := 0) (by rw [← numRows_def]; omega),
          Finset.sum_range_zero]
      omega
    rw [shiftedSaturatedChainCount_eq_sum_covBy hS_ne, Nat.cast_sum]
    let f := S.numRows
    let L := (Finset.Iic S).filter (· ⋖ S)
    let term : ℕ → ℚ := fun i ↦
      schurTerm (S.card - 1) f (fun r ↦ if r = i then S.rowLen i - 1 else S.rowLen r)
    let rowOf : ShiftedYoungDiagram → ℕ := fun T ↦
      ∑ i ∈ (Finset.range f).filter (fun i ↦ T.rowLen i < S.rowLen i), i
    have hfilt_eq : ∀ (T : ShiftedYoungDiagram) (i : ℕ), i ∈ Finset.range f →
        (T.rowLen = fun r ↦ if r = i then S.rowLen i - 1 else S.rowLen r) →
        (Finset.range f).filter (fun r ↦ T.rowLen r < S.rowLen r) = {i} := fun T i hi hfun ↦ by
      ext r; simp only [Finset.mem_filter, Finset.mem_singleton]; rw [congrFun hfun r]
      refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hr ↦ ?_⟩
      · by_contra hri; rw [ite_eq_right hri] at hlt; exact lt_irrefl _ hlt
      · subst hr; have := rowLen_pos_iff_lt_numRows.mpr (Finset.mem_range.mp hi)
        exact ⟨hi, by rw [ite_eq_left rfl]; omega⟩
    have hrowOf_spec : ∀ T ∈ L, rowOf T ∈ Finset.range f ∧
        T.rowLen = fun r ↦ if r = rowOf T then S.rowLen (rowOf T) - 1 else S.rowLen r := by
      intro T hT; obtain ⟨i, hi, hfun⟩ := covBy_exists_row (Finset.mem_filter.mp hT).2
      have hrow_eq : rowOf T = i := by simp [rowOf, hfilt_eq T i hi hfun]
      rw [hrow_eq]; exact ⟨hi, hfun⟩
    have hrowOf_inj : Set.InjOn rowOf L := fun T₁ hT₁ T₂ hT₂ heq ↦
      rowLen_injective ((hrowOf_spec T₁ hT₁).2.trans (heq ▸ (hrowOf_spec T₂ hT₂).2.symm))
    have himg_sub : L.image rowOf ⊆ Finset.range f := fun i hi ↦ by
      rcases Finset.mem_image.mp hi with ⟨T, hT, rfl⟩; exact (hrowOf_spec T hT).1
    have hterm_T : ∀ T ∈ L, (shiftedSaturatedChainCount T : ℚ) = term (rowOf T) := by
      intro T hT
      have hcov : T ⋖ S := (Finset.mem_filter.mp hT).2
      rw [ih T (by have := (shiftedCovBy_iff_le_and_card_eq.mp hcov).2; omega)]
      obtain ⟨_, hT_rl⟩ := hrowOf_spec T hT
      have hT_numRows_le : T.numRows ≤ f := by
        dsimp [f]; rw [numRows_def, numRows_def]
        exact YoungDiagram.colLen_le_of_le (le_iff_shape_le.mp hcov.le) 0
      dsimp only [term]
      rw [show S.card - 1 = T.card by
          have := (shiftedCovBy_iff_le_and_card_eq.mp hcov).2; omega, ← hT_rl]
      rcases eq_or_lt_of_le hT_numRows_le with heq_num | hlt_num; · rw [heq_num]
      have hT_pos_prev : ∀ r < f - 1, 0 < T.rowLen r := fun r hr ↦ by
        rw [congrFun hT_rl r]; split_ifs with hri
        · rw [← hri]; have := rowLen_pos_iff_lt_numRows.mpr (by omega : r + 1 < f)
          have := S.rowLen_strictAnti (by omega : r < r + 1)
            (rowLen_pos_iff_lt_numRows.mpr (by omega)); omega
        · exact rowLen_pos_iff_lt_numRows.mpr (by omega)
      have hf_sub : f - 1 ≤ T.numRows := by
        rcases Nat.eq_zero_or_pos (f - 1) with _ | _ <;>
          [omega; (have := rowLen_pos_iff_lt_numRows.mp (hT_pos_prev (f - 2) (by omega)); omega)]
      rw [show T.numRows = f - 1 by omega,
        ← schurTerm_extend_zero T.card (f - 1) T.rowLen hT_pos_prev
          (T.rowLen_eq_zero_of_numRows_le (by omega)), show (f - 1) + 1 = f by omega]
    have hzero_noncover : ∀ i ∈ Finset.range f, i ∉ L.image rowOf → term i = 0 := by
      intro i hi hni
      have hadj : i + 1 < f ∧ S.rowLen i - 1 = S.rowLen (i + 1) := by
        by_contra hnot; push Not at hnot
        obtain ⟨T, hTS, hTcard, hTrl⟩ := exists_erase_row_of_ne (Finset.mem_range.mp hi) hnot
        have hTmem : T ∈ L := Finset.mem_filter.mpr
          ⟨Finset.mem_Iic.mpr hTS, shiftedCovBy_iff_le_and_card_eq.mpr ⟨hTS, hTcard.symm⟩⟩
        exact hni (Finset.mem_image.mpr ⟨T, hTmem, by simp [rowOf, hfilt_eq T i hi hTrl]⟩)
      rcases hadj with ⟨hi1_lt, heq_adj⟩; dsimp only [term, schurTerm]
      have hinner0 : (∏ s ∈ Finset.Ico (i + 1) f,
          ((((if i = i then S.rowLen i - 1 else S.rowLen i : ℕ) : ℚ) -
            ((if s = i then S.rowLen i - 1 else S.rowLen s : ℕ) : ℚ)) /
          (((if i = i then S.rowLen i - 1 else S.rowLen i : ℕ) : ℚ) +
            ((if s = i then S.rowLen i - 1 else S.rowLen s : ℕ) : ℚ)))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_Ico.mpr ⟨le_rfl, hi1_lt⟩) ?_
        rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_self i), heq_adj, sub_self, zero_div]
      have houter0 : (∏ r ∈ Finset.range f, ∏ s ∈ Finset.Ico (r + 1) f,
          ((((if r = i then S.rowLen i - 1 else S.rowLen r : ℕ) : ℚ) -
            ((if s = i then S.rowLen i - 1 else S.rowLen s : ℕ) : ℚ)) /
          (((if r = i then S.rowLen i - 1 else S.rowLen r : ℕ) : ℚ) +
            ((if s = i then S.rowLen i - 1 else S.rowLen s : ℕ) : ℚ)))) = 0 :=
        Finset.prod_eq_zero hi hinner0
      rw [houter0, mul_zero]
    calc
      ∑ T ∈ L, (shiftedSaturatedChainCount T : ℚ)
        = ∑ T ∈ L, term (rowOf T) := Finset.sum_congr rfl hterm_T
      _ = ∑ i ∈ L.image rowOf, term i := (Finset.sum_image hrowOf_inj).symm
      _ = ∑ i ∈ Finset.range f, term i := Finset.sum_subset himg_sub hzero_noncover
      _ = (schurTerm S.card f S.rowLen / (S.card : ℚ)) *
            ∑ i ∈ Finset.range f, (S.rowLen i : ℚ) *
              ∏ j ∈ (Finset.range f).erase i,
                (((S.rowLen i : ℚ) ^ 2 - (S.rowLen i : ℚ)) -
                  ((S.rowLen j : ℚ) ^ 2 + (S.rowLen j : ℚ))) /
                (((S.rowLen i : ℚ) ^ 2 - (S.rowLen i : ℚ)) -
                  ((S.rowLen j : ℚ) ^ 2 - (S.rowLen j : ℚ))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          dsimp only [term]
          rw [schurTerm_update_pred_eq hcard_pos (Finset.mem_range.mp hi)]; ring
      _ = (schurTerm S.card f S.rowLen / (S.card : ℚ)) *
            ∑ i ∈ Finset.range f, (S.rowLen i : ℚ) := by
          rw [sum_schur_weights_eq_sum hf_pos (fun i ↦ (S.rowLen i : ℚ))
            (fun i hi ↦ Nat.one_le_cast.mpr (rowLen_pos_iff_lt_numRows.mpr hi))
            (fun i j hij hj ↦ by
              exact_mod_cast Nat.succ_le_of_lt
                (S.rowLen_strictAnti hij (rowLen_pos_iff_lt_numRows.mpr (hij.trans hj))))]
      _ = schurTerm S.card f S.rowLen := by
          have hsum_card : ∑ i ∈ Finset.range f, (S.rowLen i : ℚ) = (S.card : ℚ) := by
            rw [← Nat.cast_sum]; congr 1; dsimp [f]; simp_rw [rowLen_def]
            rw [numRows_def, ← S.shape.card_eq_sum_range_rowLen le_rfl, ← S.card_eq_shape_card]
          rw [hsum_card, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hcard_pos.ne')]

namespace SaturatedChainTo

/-- `SaturatedChainTo S` is always nonempty. -/
instance instNonempty (S : ShiftedYoungDiagram) : Nonempty (SaturatedChainTo S) := by
  refine Fintype.card_pos_iff.mp (Nat.cast_pos (α := ℚ).mp ?_)
  change (0 : ℚ) < (shiftedSaturatedChainCount S : ℚ)
  rw [cast_shiftedSaturatedChainCount_eq_schur]
  refine mul_pos (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)))
    (Finset.prod_pos fun r _ ↦ Finset.prod_pos fun s hs ↦ ?_)
  rcases Finset.mem_Ico.mp hs with ⟨hrs, hs_lt⟩
  have hgt := S.rowLen_strictAnti (show r < s from hrs)
    (rowLen_pos_iff_lt_numRows.mpr (by omega))
  have := rowLen_pos_iff_lt_numRows.mpr hs_lt
  exact div_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt)) (by positivity)

end SaturatedChainTo
end SaturatedChains

/-! ### 5. Reconstruction of Threshold Diagrams from `ShiftedYoungDiagram` -/

section ThresholdReconstruction
open ShiftedYoungDiagram

private theorem numRows_le_add_rowLen {S : ShiftedYoungDiagram} {r : ℕ} (hr : r < S.numRows) :
    S.numRows ≤ r + S.rowLen r := by
  have hlast_pos : 0 < S.shape.rowLen (S.numRows - 1) := by
    rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr (by omega)
  have hle := S.isStrictPartition.add_rowLen_le_of_le (by omega : r ≤ S.numRows - 1) hlast_pos
  rw [← rowLen_def, ← rowLen_def] at hle; rw [← rowLen_def] at hlast_pos; omega

/-- Reconstruct the **threshold Young diagram** `Y(π)` associated to its shifted upper-diagonal
division `S`, with cells `{(i, j) | (i < S.numRows ∧ j < i + 1 + S.rowLen i) ∨
(j < S.numRows ∧ i < j + S.rowLen j)}`. -/
def toThresholdDiagram (S : ShiftedYoungDiagram) : YoungDiagram where
  cells := ((Finset.range (S.rowLen 0 + 1)) ×ˢ (Finset.range (S.rowLen 0 + 1))).filter fun c ↦
    (c.1 < S.numRows ∧ c.2 < c.1 + 1 + S.rowLen c.1) ∨
      (c.2 < S.numRows ∧ c.1 < c.2 + S.rowLen c.2)
  isLowerSet := by
    rintro ⟨i₂, j₂⟩ ⟨i₁, j₁⟩ hle hmem
    rcases Prod.mk_le_mk.mp hle with ⟨hi, hj⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rcases hmem.2 with ⟨hi₂, hj₂⟩ | ⟨hj₂, hi₂⟩
    · have hb := S.isStrictPartition.add_rowLen_le_of_le hi
        (by rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr hi₂)
      rw [← rowLen_def, ← rowLen_def] at hb; exact Or.inl ⟨by omega, by omega⟩
    · have hb := S.isStrictPartition.add_rowLen_le_of_le hj
        (by rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr hj₂)
      rw [← rowLen_def, ← rowLen_def] at hb; exact Or.inr ⟨by omega, by omega⟩

theorem toThresholdDiagram_def (S : ShiftedYoungDiagram) :
    (toThresholdDiagram S).cells =
      ((Finset.range (S.rowLen 0 + 1)) ×ˢ (Finset.range (S.rowLen 0 + 1))).filter fun c ↦
        (c.1 < S.numRows ∧ c.2 < c.1 + 1 + S.rowLen c.1) ∨
          (c.2 < S.numRows ∧ c.1 < c.2 + S.rowLen c.2) := (rfl)

@[simp, grind =] theorem mem_toThresholdDiagram {S : ShiftedYoungDiagram} {i j : ℕ} :
    (i, j) ∈ toThresholdDiagram S ↔
      (i < S.numRows ∧ j < i + 1 + S.rowLen i) ∨ (j < S.numRows ∧ i < j + S.rowLen j) := by
  rw [← YoungDiagram.mem_cells, toThresholdDiagram_def, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_range]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  rcases h with ⟨hi, _⟩ | ⟨hj, _⟩
  · have hb := S.isStrictPartition.add_rowLen_le_of_le (Nat.zero_le i)
      (by rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr hi)
    rw [← rowLen_def, ← rowLen_def] at hb; exact ⟨by omega, by omega⟩
  · have hb := S.isStrictPartition.add_rowLen_le_of_le (Nat.zero_le j)
      (by rw [← rowLen_def]; exact rowLen_pos_iff_lt_numRows.mpr hj)
    rw [← rowLen_def, ← rowLen_def] at hb; exact ⟨by omega, by omega⟩

@[simp] theorem toThresholdDiagram_bot : toThresholdDiagram ⊥ = ⊥ := by
  ext ⟨_, _⟩; simp

private theorem mem_toThresholdDiagram_of_lt {S : ShiftedYoungDiagram} {i j : ℕ} (hij : i < j) :
    (i, j) ∈ toThresholdDiagram S ↔ (i, j - 1) ∈ S := by
  rw [mem_toThresholdDiagram, mem_iff_lt_add_rowLen]
  by_cases hi : i < S.numRows
  · have := numRows_le_add_rowLen hi
    exact ⟨fun h ↦ ⟨by omega, by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩,
      fun ⟨_, _⟩ ↦ Or.inl ⟨hi, by omega⟩⟩
  · rw [S.rowLen_eq_zero_of_numRows_le (not_lt.mp hi)]
    exact ⟨fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, fun ⟨_, _⟩ ↦ by omega⟩

private theorem mem_toThresholdDiagram_of_le {S : ShiftedYoungDiagram} {i j : ℕ} (hji : j ≤ i) :
    (i, j) ∈ toThresholdDiagram S ↔ (j, i) ∈ S := by
  rw [mem_toThresholdDiagram, mem_iff_lt_add_rowLen]
  by_cases hj : j < S.numRows
  · have := numRows_le_add_rowLen hj
    exact ⟨fun h ↦ ⟨hji, by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩,
      fun ⟨_, hi⟩ ↦ Or.inr ⟨hj, hi⟩⟩
  · rw [S.rowLen_eq_zero_of_numRows_le (not_lt.mp hj)]
    exact ⟨fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, fun ⟨_, _⟩ ↦ by omega⟩

private def upperShiftEmb : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c ↦ (c.1, c.2 + 1), fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)⟩

private def swapCellEmb : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
  ⟨fun c ↦ (c.2, c.1), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1⟩

private theorem cells_toThresholdDiagram_eq_union (S : ShiftedYoungDiagram) :
    (toThresholdDiagram S).cells = S.cells.map upperShiftEmb ∪ S.cells.map swapCellEmb := by
  ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, Finset.mem_union, Finset.mem_map, mem_cells]
  rcases lt_or_ge i j with hij | hji
  · rw [mem_toThresholdDiagram_of_lt hij]
    refine ⟨fun h ↦ Or.inl ⟨(i, j - 1), h,
      Prod.ext rfl (Nat.sub_add_cancel ((Nat.zero_le i).trans_lt hij))⟩, ?_⟩
    rintro (⟨⟨_, _⟩, hab, heq⟩ | ⟨⟨_, _⟩, hab, heq⟩)
    · dsimp [upperShiftEmb] at heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simpa using hab
    · dsimp [swapCellEmb] at heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have := (mem_iff.mp hab).1; omega
  · rw [mem_toThresholdDiagram_of_le hji]
    refine ⟨fun h ↦ Or.inr ⟨(j, i), h, rfl⟩, ?_⟩
    rintro (⟨⟨_, _⟩, hab, heq⟩ | ⟨⟨_, _⟩, hab, heq⟩)
    · dsimp [upperShiftEmb] at heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have := (mem_iff.mp hab).1; omega
    · dsimp [swapCellEmb] at heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hab

/-- For every `i < S.numRows`, row `i` of `toThresholdDiagram S` has length
`i + 1 + S.rowLen i`. -/
@[simp, grind =] theorem rowLen_toThresholdDiagram_of_lt (S : ShiftedYoungDiagram) {i : ℕ}
    (hi : i < S.numRows) : (toThresholdDiagram S).rowLen i = i + 1 + S.rowLen i := by
  have := numRows_le_add_rowLen hi
  have h : ∀ j, j < (toThresholdDiagram S).rowLen i ↔ j < i + 1 + S.rowLen i := fun j ↦ by
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_toThresholdDiagram]
    exact ⟨fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, fun hj ↦ Or.inl ⟨hi, hj⟩⟩
  have := h ((toThresholdDiagram S).rowLen i); have := h (i + 1 + S.rowLen i); omega

/-- For every `j < S.numRows`, column `j` of `toThresholdDiagram S` has length
`j + S.rowLen j`. -/
@[simp, grind =] theorem colLen_toThresholdDiagram_of_lt (S : ShiftedYoungDiagram) {j : ℕ}
    (hj : j < S.numRows) : (toThresholdDiagram S).colLen j = j + S.rowLen j := by
  have := numRows_le_add_rowLen hj
  have h : ∀ i, i < (toThresholdDiagram S).colLen j ↔ i < j + S.rowLen j := fun i ↦ by
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_toThresholdDiagram]
    exact ⟨fun h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ <;> omega, fun hi ↦ Or.inr ⟨hj, hi⟩⟩
  have := h ((toThresholdDiagram S).colLen j); have := h (j + S.rowLen j); omega

/-- The Durfee trace (number of main-diagonal cells) of `toThresholdDiagram S` equals
`S.numRows`. -/
theorem card_diag_filter_toThresholdDiagram (S : ShiftedYoungDiagram) :
    ((toThresholdDiagram S).cells.filter fun c ↦ c.1 = c.2).card = S.numRows := by
  have heq : ((toThresholdDiagram S).cells.filter fun c ↦ c.1 = c.2) =
      (Finset.range S.numRows).image fun i ↦ (i, i) := by
    ext ⟨i, j⟩; simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_toThresholdDiagram,
      Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
    refine ⟨fun ⟨hm, h⟩ ↦ ?_, fun ⟨r, hr, h₁, h₂⟩ ↦ ?_⟩
    · subst h; exact ⟨i, by rcases hm with ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi, rfl, rfl⟩
    · subst h₁ h₂; exact ⟨Or.inl ⟨hr, by omega⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Finset.card_range]

/-- The reconstructed threshold diagram `toThresholdDiagram S` has `2 * S.card` cells. -/
@[simp] theorem card_toThresholdDiagram (S : ShiftedYoungDiagram) :
    (toThresholdDiagram S).card = 2 * S.card := by
  rw [YoungDiagram.card, S.card_def, cells_toThresholdDiagram_eq_union,
    Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, two_mul]
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  rcases Finset.mem_map.mp hc₁ with ⟨⟨_, _⟩, h₁, heq₁⟩
  rcases Finset.mem_map.mp hc₂ with ⟨⟨_, _⟩, h₂, heq₂⟩
  have := (mem_iff.mp (mem_cells.mp h₁)).1; have := (mem_iff.mp (mem_cells.mp h₂)).1
  have heq := heq₁.trans heq₂.symm; dsimp [upperShiftEmb, swapCellEmb] at heq
  rcases Prod.mk.inj heq with ⟨_, _⟩; omega

/-- Containment of reconstructed threshold diagrams is equivalent to containment of shifted Young
diagrams. -/
@[scoped simp, scoped grind =] theorem toThresholdDiagram_le_iff {S T : ShiftedYoungDiagram} :
    toThresholdDiagram S ≤ toThresholdDiagram T ↔ S ≤ T := by
  refine ⟨fun h ⟨i, j⟩ hij ↦ ?_, fun h ↦ ?_⟩
  · have hij_le := (mem_iff.mp hij).1
    exact (mem_toThresholdDiagram_of_le hij_le).mp
      (h ((mem_toThresholdDiagram_of_le hij_le).mpr hij))
  · change (toThresholdDiagram S).cells ⊆ (toThresholdDiagram T).cells
    rw [cells_toThresholdDiagram_eq_union, cells_toThresholdDiagram_eq_union]
    have hsub : S.cells ⊆ T.cells := Finset.coe_subset.mp h
    exact Finset.union_subset_union (Finset.map_subset_map.mpr hsub)
      (Finset.map_subset_map.mpr hsub)

/-- Order embedding `S ↦ toThresholdDiagram S` from `ShiftedYoungDiagram` into
`YoungDiagram`. -/
def toThresholdDiagramOrderEmbedding : ShiftedYoungDiagram ↪o YoungDiagram :=
  OrderEmbedding.ofMapLEIff toThresholdDiagram fun _ _ ↦ toThresholdDiagram_le_iff

@[simp, grind =] theorem toThresholdDiagramOrderEmbedding_apply (S : ShiftedYoungDiagram) :
    toThresholdDiagramOrderEmbedding S = toThresholdDiagram S := (rfl)

end ThresholdReconstruction

end Papers.arxiv_2205_08795
