module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2208_09310.RscOrder
public import Papers.arxiv_2208_09310.SlopeStatistics

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Hook–Boundary Slope Identities, Inversion Formulas, and Successor Differences

Formalizes the foot–hand slope-difference characterization of $\mathrm{crit}^+$, $\mathrm{mid}$,
and $\mathrm{crit}^-$, their multigraph inversion formulas, prefix/suffix edge counts, and the
$<'_{r,s,c}$-successor difference formulas for $\mathrm{mid}$ and $\mathrm{crit}^+ +
\mathrm{crit}^-$ from Eve Vidalis, *A Combinatorial Proof of Buryak-Feigin-Nakajima*
(`arXiv:2208.09310v2`).

## Main declarations
- `boxSlopeDiff`, `armLength_sub_legLength_eq_sub_boxSlopeDiff`, `mem_critPlus_iff_boxSlopeDiff`,
  `mem_midStat_iff_boxSlopeDiff`, `mem_critMinus_iff_boxSlopeDiff`,
  `critPlusCellsEquivBoundaryInversions`, `midStatCellsEquivBoundaryInversions`,
  `critMinusCellsEquivBoundaryInversions`.
- `critPlus_eq_tsum_invCount_arrivalWordSeq`, `critPlus_eq_sum_range_invCount_arrivalWordSeq`,
  `critMinus_eq_tsum_invCount_departureWordSeq`,
  `critMinus_eq_sum_range_invCount_departureWordSeq`.
- `mrscEinBefore`..`mrscSoutAfter`, `isRscSucc_three_one_two_four_one_iff`,
  `example_six_two_counts`, `midStat_addCorner_sub`, `midStat_addCorner_sub_of_two_le`,
  `middifference_counterexample_c_eq_one`, `mrscEin_eq_zero_of_min_addableCorner`,
  `mrscSout_eq_zero_of_min_addableCorner`, `critPlus_addCorner_sub`, `critMinus_addCorner_sub`,
  `critPlus_add_critMinus_addCorner_sub`.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`)
- Prop. 4.1 (`motivate Mrsc`, 1190–1234), Cors. 4.5–4.6 (`firstcritformulae`, 1403–1419), & Cor.
  4.13 (1591).
- Notn. 6.1 (`arrivalwordsuccessors`, 2076), Ex. 6.2 (2083), Prop. 6.3 (`middifference`, 2113), &
  Prop. 6.5 (`crittotdiff`, 2190).

## Formalization notes
1. Prop. 6.3 (line 2114) omits $+ 1$ when $c = 1$: the added corner box has hook length $1$, so
   $c \mid 1 \iff c = 1$ (`midStat_addCorner_sub`, `middifference_counterexample_c_eq_one`).
2. Ex. 6.2 (line 2108) has $\mathrm{Eout}^+(7, [1]) = 2$ from $(1, 2)$ and $(7, 0)$ on $(4, 2)$,
   giving $\mathrm{Ein}^{\to s_1} \mathrm{Sout}^{s_1 \to} + \mathrm{Eout}^+ = 3$
   (`example_six_two_counts`).
-/

public section
open scoped BigOperators
namespace Papers.arxiv_2208_09310
open YoungDiagram
local notation "mG" => mrscAmbientGraph
local notation "mT" => mrscTour
local notation "bT" => boundaryTour
local notation "bS" => boundarySeq
local notation "vM" => mrscVertexMap

/-! ### Foot–hand slope differences and boundary-inversion bijections -/
/-- The boundary tour at `footIndex lam row col` is the east step at `(col, lam.colLen col)`. -/
@[grind =] theorem boundaryTour_footIndex (lam : YoungDiagram) (row col : ℕ) :
    boundaryTour lam (footIndex lam row col) =
      .east col (lam.colLen col) (isBoundaryEastStep_iff.mpr rfl) := by
  rw [← show boundaryEdgeIndex (.east col (lam.colLen col) (isBoundaryEastStep_iff.mpr rfl)) =
    footIndex lam row col by rw [boundaryEdgeIndex_east, footIndex_apply],
    boundaryTour_boundaryEdgeIndex]
/-- The boundary tour at `handIndex lam row col` is the south step at `(lam.rowLen row, row)`. -/
@[grind =] theorem boundaryTour_handIndex (lam : YoungDiagram) (row col : ℕ) :
    boundaryTour lam (handIndex lam row col) =
      .south (lam.rowLen row) row (isBoundarySouthStep_iff.mpr rfl) := by
  rw [← show boundaryEdgeIndex (.south (lam.rowLen row) row (isBoundarySouthStep_iff.mpr rfl)) =
    handIndex lam row col by rw [boundaryEdgeIndex_south, handIndex_apply],
    boundaryTour_boundaryEdgeIndex]
/-- Slope-weight difference $t = r(y_1 - y_2) + s(x_1 - x_2)$ between foot and hand targets. -/
def boxSlopeDiff (r s : ℕ) (lam : YoungDiagram) (b : ℕ × ℕ) : ℤ :=
  (r : ℤ) * ((lam.colLen b.2 : ℤ) - (b.1 : ℤ)) + (s : ℤ) * ((b.2 : ℤ) + 1 - (lam.rowLen b.1 : ℤ))
theorem boxSlopeDiff_def (r s : ℕ) (lam : YoungDiagram) (b : ℕ × ℕ) : boxSlopeDiff r s lam b =
    (r : ℤ) * ((lam.colLen b.2 : ℤ) - (b.1 : ℤ)) +
      (s : ℤ) * ((b.2 : ℤ) + 1 - (lam.rowLen b.1 : ℤ)) := by rfl
@[simp, grind =] theorem boxSlopeDiff_apply (r s : ℕ) (lam : YoungDiagram) (b : ℕ × ℕ) :
    boxSlopeDiff r s lam b = (r : ℤ) * ((lam.colLen b.2 : ℤ) - (b.1 : ℤ)) +
      (s : ℤ) * ((b.2 : ℤ) + 1 - (lam.rowLen b.1 : ℤ)) := by rfl
/-- `boxSlopeDiff r s lam b` equals the weight difference of `mrscVertexMap` on foot and hand. -/
theorem boxSlopeDiff_eq_mrscVertexMap_sub (r s c : ℕ) (lam : YoungDiagram) (b : ℕ × ℕ) :
    boxSlopeDiff r s lam b = (mrscVertexMap r s c (b.2 + 1, lam.colLen b.2)).1 -
      (mrscVertexMap r s c (lam.rowLen b.1, b.1)).1 := by
  simp only [boxSlopeDiff_apply, mrscVertexMap_apply, Nat.cast_add, Nat.cast_one]; ring
/-- `boxSlopeDiff` equals the target-weight difference at `footIndex` and `handIndex`. -/
theorem boxSlopeDiff_eq_mrscAmbientGraph_tgt_sub (r s c : ℕ) (lam : YoungDiagram) (b : ℕ × ℕ) :
    boxSlopeDiff r s lam b =
      ((mrscAmbientGraph r s c lam).tgt (boundaryTour lam (footIndex lam b.1 b.2))).1 -
        ((mrscAmbientGraph r s c lam).tgt (boundaryTour lam (handIndex lam b.1 b.2))).1 := by
  rw [boundaryTour_footIndex, boundaryTour_handIndex, mrscAmbientGraph_tgt, mrscAmbientGraph_tgt,
    BoundaryEdge.tgtPt_east, BoundaryEdge.tgtPt_south, boxSlopeDiff_eq_mrscVertexMap_sub r s c]
/-- Fundamental arm–leg slope identity $s a(\square) - r l(\square) = r - t$ for `b ∈ lam`. -/
theorem armLength_sub_legLength_eq_sub_boxSlopeDiff (r s : ℕ) {lam : YoungDiagram} {b : ℕ × ℕ}
    (hb : b ∈ lam) : (s : ℤ) * (lam.armLength b : ℤ) - (r : ℤ) * (lam.legLength b : ℤ) =
      (r : ℤ) - boxSlopeDiff r s lam b := by
  have := mem_iff_lt_rowLen.mp hb; have := mem_iff_lt_colLen.mp hb
  rw [armLength_def, legLength_def, boxSlopeDiff_apply,
    show ((lam.rowLen b.1 - b.2 - 1 : ℕ) : ℤ) = (lam.rowLen b.1 : ℤ) - (b.2 : ℤ) - 1 by omega,
    show ((lam.colLen b.2 - b.1 - 1 : ℕ) : ℤ) = (lam.colLen b.2 : ℤ) - (b.1 : ℤ) - 1 by omega]; ring
/-- For `b ∈ lam` and any `c : ℕ`, `c ∣ lam.hookLength b` iff foot and hand agree modulo `c`. -/
theorem dvd_hookLength_iff_footIndex_zmod_eq {c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ}
    (hb : b ∈ lam) : c ∣ lam.hookLength b ↔
      (footIndex lam b.1 b.2 : ZMod c) = (handIndex lam b.1 b.2 : ZMod c) := by
  rw [← Int.ofNat_dvd, ← handIndex_sub_footIndex hb, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub, sub_eq_zero, eq_comm]
/-- Cell `b ∈ lam` contributes to `critPlus` iff `boxSlopeDiff = 0` and foot/hand agree mod `c`. -/
theorem mem_critPlus_iff_boxSlopeDiff {r s c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ}
    (hb : b ∈ lam) : (c ∣ lam.hookLength b ∧ s * lam.armLength b = r * (lam.legLength b + 1)) ↔
      boxSlopeDiff r s lam b = 0 ∧
        (footIndex lam b.1 b.2 : ZMod c) = (handIndex lam b.1 b.2 : ZMod c) := by
  have := armLength_sub_legLength_eq_sub_boxSlopeDiff r s hb
  rw [dvd_hookLength_iff_footIndex_zmod_eq hb, and_comm, ← Int.ofNat_inj]; push_cast
  exact and_congr_left fun _ ↦ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
/-- Cell `b ∈ lam` contributes to `midStat` iff `0 < boxSlopeDiff < r + s` and foot/hand agree mod
`c`. -/
theorem mem_midStat_iff_boxSlopeDiff {r s c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ} (hb : b ∈ lam) :
    (c ∣ lam.hookLength b ∧ -(s : ℤ) < (s : ℤ) * lam.armLength b - (r : ℤ) * lam.legLength b ∧
        (s : ℤ) * lam.armLength b - (r : ℤ) * lam.legLength b < (r : ℤ)) ↔
      0 < boxSlopeDiff r s lam b ∧ boxSlopeDiff r s lam b < (r : ℤ) + (s : ℤ) ∧
        (footIndex lam b.1 b.2 : ZMod c) = (handIndex lam b.1 b.2 : ZMod c) := by
  have := armLength_sub_legLength_eq_sub_boxSlopeDiff r s hb
  rw [dvd_hookLength_iff_footIndex_zmod_eq hb]
  exact ⟨fun ⟨hm, _, _⟩ ↦ ⟨by linarith, by linarith, hm⟩,
    fun ⟨_, _, hm⟩ ↦ ⟨hm, by linarith, by linarith⟩⟩
/-- Cell `b ∈ lam` contributes to `critMinus` iff `boxSlopeDiff = r + s` and foot/hand agree mod
`c`. -/
theorem mem_critMinus_iff_boxSlopeDiff {r s c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ}
    (hb : b ∈ lam) : (c ∣ lam.hookLength b ∧ s * (lam.armLength b + 1) = r * lam.legLength b) ↔
      boxSlopeDiff r s lam b = (r : ℤ) + (s : ℤ) ∧
        (footIndex lam b.1 b.2 : ZMod c) = (handIndex lam b.1 b.2 : ZMod c) := by
  have := armLength_sub_legLength_eq_sub_boxSlopeDiff r s hb
  rw [dvd_hookLength_iff_footIndex_zmod_eq hb, and_comm, ← Int.ofNat_inj]; push_cast
  exact and_congr_left fun _ ↦ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
@[grind =] private theorem tgt_bT_snd (r s c : ℕ) (lam : YoungDiagram) (j : ℤ) :
    ((mG r s c lam).tgt (bT lam j)).2 = (j : ZMod c) := by
  rw [mrscAmbientGraph_tgt, mrscVertexMap_apply, ← boundaryEdgeIndex_def,
    boundaryEdgeIndex_boundaryTour]
private noncomputable def filterCellsEquivInversions {lam : YoungDiagram} (P : ℕ × ℕ → Prop)
    [DecidablePred P] (Q : ℤ × ℤ → Prop)
    (hPQ : ∀ x : lam.cells, P x.1 ↔ Q (footIndex lam x.1.1 x.1.2, handIndex lam x.1.1 x.1.2)) :
    {b ∈ lam.cells | P b} ≃
      {p : ℤ × ℤ // p.1 < p.2 ∧ bS lam p.1 = .east ∧ bS lam p.2 = .south ∧ Q p} :=
  (⟨fun x ↦ ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩, (Finset.mem_filter.mp x.2).2⟩,
    fun x ↦ ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2, x.2⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
    {b ∈ lam.cells | P b} ≃ {x : lam.cells // P x.1}).trans <|
    ((cellsEquivBoundaryInversions lam).subtypeEquiv (q := fun q ↦ Q q.1) hPQ).trans
      ⟨fun q ↦ ⟨q.1.1, q.1.2.1, q.1.2.2.1, q.1.2.2.2, q.2⟩,
        fun p ↦ ⟨⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩, p.2.2.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
section
variable (r s c : ℕ) (lam : YoungDiagram)
/-- Bijection between `critPlus` cells and boundary inversions with equal target vertices. -/
noncomputable def critPlusCellsEquivBoundaryInversions :
    {b ∈ lam.cells | c ∣ lam.hookLength b ∧ s * lam.armLength b = r * (lam.legLength b + 1)} ≃
      {p : ℤ × ℤ // p.1 < p.2 ∧ boundarySeq lam p.1 = .east ∧ boundarySeq lam p.2 = .south ∧
        (mrscAmbientGraph r s c lam).tgt (boundaryTour lam p.1) =
          (mrscAmbientGraph r s c lam).tgt (boundaryTour lam p.2)} :=
  filterCellsEquivInversions _ _ fun x ↦ by
    rw [mem_critPlus_iff_boxSlopeDiff ((mem_cells _).mp x.2),
      boxSlopeDiff_eq_mrscAmbientGraph_tgt_sub r s c, sub_eq_zero, Prod.ext_iff, tgt_bT_snd,
      tgt_bT_snd]
/-- Bijection between `midStat` cells and boundary inversions with `0 < v - w < r + s`. -/
noncomputable def midStatCellsEquivBoundaryInversions :
    {b ∈ lam.cells | c ∣ lam.hookLength b ∧
        -(s : ℤ) < (s : ℤ) * lam.armLength b - (r : ℤ) * lam.legLength b ∧
        (s : ℤ) * lam.armLength b - (r : ℤ) * lam.legLength b < (r : ℤ)} ≃
      {p : ℤ × ℤ // p.1 < p.2 ∧ boundarySeq lam p.1 = .east ∧ boundarySeq lam p.2 = .south ∧
        0 < ((mrscAmbientGraph r s c lam).tgt (boundaryTour lam p.1)).1 -
            ((mrscAmbientGraph r s c lam).tgt (boundaryTour lam p.2)).1 ∧
        ((mrscAmbientGraph r s c lam).tgt (boundaryTour lam p.1)).1 -
            ((mrscAmbientGraph r s c lam).tgt (boundaryTour lam p.2)).1 < (r : ℤ) + (s : ℤ) ∧
        ((mrscAmbientGraph r s c lam).tgt (boundaryTour lam p.1)).2 =
          ((mrscAmbientGraph r s c lam).tgt (boundaryTour lam p.2)).2} :=
  filterCellsEquivInversions _ _ fun x ↦ by
    rw [mem_midStat_iff_boxSlopeDiff ((mem_cells _).mp x.2),
      boxSlopeDiff_eq_mrscAmbientGraph_tgt_sub r s c, tgt_bT_snd, tgt_bT_snd]
/-- Bijection between `critMinus` cells and boundary inversions with equal source vertices. -/
noncomputable def critMinusCellsEquivBoundaryInversions :
    {b ∈ lam.cells | c ∣ lam.hookLength b ∧ s * (lam.armLength b + 1) = r * lam.legLength b} ≃
      {p : ℤ × ℤ // p.1 < p.2 ∧ boundarySeq lam p.1 = .east ∧ boundarySeq lam p.2 = .south ∧
        (mrscAmbientGraph r s c lam).src (boundaryTour lam p.1) =
          (mrscAmbientGraph r s c lam).src (boundaryTour lam p.2)} :=
  filterCellsEquivInversions _ _ fun x ↦ by
    have hE : (mG r s c lam).dir (bT lam (footIndex lam x.1.1 x.1.2)) = .east :=
      boundarySeq_footIndex lam x.1.1 x.1.2
    have hS : (mG r s c lam).dir (bT lam (handIndex lam x.1.1 x.1.2)) = .south :=
      boundarySeq_handIndex lam x.1.1 x.1.2
    rw [mem_critMinus_iff_boxSlopeDiff ((mem_cells _).mp x.2),
      boxSlopeDiff_eq_mrscAmbientGraph_tgt_sub r s c, mrscAmbientGraph_src_of_dir_east hE,
      mrscAmbientGraph_src_of_dir_south hS, Prod.mk.injEq, tgt_bT_snd, tgt_bT_snd, sub_left_inj]
    exact and_congr_left fun _ ↦ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
private theorem critPlus_card : critPlus r s c lam = Nat.card {p : ℤ × ℤ // p.1 < p.2 ∧
    bS lam p.1 = .east ∧ bS lam p.2 = .south ∧
    (mG r s c lam).tgt (bT lam p.1) = (mG r s c lam).tgt (bT lam p.2)} := by
  rw [critPlus_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (critPlusCellsEquivBoundaryInversions r s c lam)
private theorem midStat_card : midStat r s c lam = Nat.card {p : ℤ × ℤ // p.1 < p.2 ∧
    bS lam p.1 = .east ∧ bS lam p.2 = .south ∧
    0 < ((mG r s c lam).tgt (bT lam p.1)).1 - ((mG r s c lam).tgt (bT lam p.2)).1 ∧
    ((mG r s c lam).tgt (bT lam p.1)).1 - ((mG r s c lam).tgt (bT lam p.2)).1 < (r : ℤ) + s ∧
    ((mG r s c lam).tgt (bT lam p.1)).2 = ((mG r s c lam).tgt (bT lam p.2)).2} := by
  rw [midStat_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (midStatCellsEquivBoundaryInversions r s c lam)
private theorem critMinus_card : critMinus r s c lam = Nat.card {p : ℤ × ℤ // p.1 < p.2 ∧
    bS lam p.1 = .east ∧ bS lam p.2 = .south ∧
    (mG r s c lam).src (bT lam p.1) = (mG r s c lam).src (bT lam p.2)} := by
  rw [critMinus_def, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (critMinusCellsEquivBoundaryInversions r s c lam)
end

/-! ### Arrival and departure inversion-count formulas -/
@[simp, grind =] theorem invCount_mrscGraph_arrivalWordSeq (r s c : ℕ) (lam : YoungDiagram)
    (u : MrscVert r s c lam) :
    SEDir.invCount ((mrscGraph r s c lam).arrivalWordSeq (mrscTour r s c lam) u) =
      SEDir.invCount ((mrscAmbientGraph r s c lam).arrivalWordSeq (mrscTour r s c lam) u.1) :=
  SEDir.invCount_comp_orderIso (⟨⟨fun j ↦ ⟨j.1, congrArg Subtype.val j.2⟩,
    fun j ↦ ⟨j.1, Subtype.ext j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ :
    (mrscGraph r s c lam).arrivalIndexSet (mT r s c lam) u ≃o
      (mG r s c lam).arrivalIndexSet (mT r s c lam) u.1)
    ((mG r s c lam).arrivalWordSeq (mT r s c lam) u.1)
@[simp, grind =] theorem invCount_mrscGraph_departureWordSeq (r s c : ℕ) (lam : YoungDiagram)
    (u : MrscVert r s c lam) :
    SEDir.invCount ((mrscGraph r s c lam).departureWordSeq (mrscTour r s c lam) u) =
      SEDir.invCount ((mrscAmbientGraph r s c lam).departureWordSeq (mrscTour r s c lam) u.1) :=
  SEDir.invCount_comp_orderIso (⟨⟨fun j ↦ ⟨j.1, congrArg Subtype.val j.2⟩,
    fun j ↦ ⟨j.1, Subtype.ext j.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩ :
    (mrscGraph r s c lam).departureIndexSet (mT r s c lam) u ≃o
      (mG r s c lam).departureIndexSet (mT r s c lam) u.1)
    ((mG r s c lam).departureWordSeq (mT r s c lam) u.1)
private theorem finite_filtered_inversions (lam : YoungDiagram) (R : ℤ × ℤ → Prop) :
    Finite {q : ℤ × ℤ // q.1 < q.2 ∧ bS lam q.1 = .east ∧ bS lam q.2 = .south ∧ R q} := by
  have _ := (isEventuallySE_boundarySeq lam).finite_inversions
  exact Finite.of_injective (fun x ↦ (⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩ :
    SEDir.InversionSet (bS lam))) fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
private theorem hasSum_invCount_ep {α : Type*} (lam : YoungDiagram) (ep : BoundaryEdge lam → α) :
    HasSum (fun u : α ↦ SEDir.invCount (fun x : {j : ℤ // ep (bT lam j) = u} ↦ bS lam x.1))
      (Nat.card {p : ℤ × ℤ // p.1 < p.2 ∧ bS lam p.1 = .east ∧ bS lam p.2 = .south ∧
        ep (bT lam p.1) = ep (bT lam p.2)}) := by
  classical
  let w (u : α) (x : {j : ℤ // ep (bT lam j) = u}) := bS lam x.1
  let X := (u : α) × SEDir.InversionSet (w u)
  let e : X ≃ {p : ℤ × ℤ // p.1 < p.2 ∧ bS lam p.1 = .east ∧ bS lam p.2 = .south ∧
      ep (bT lam p.1) = ep (bT lam p.2)} :=
    ⟨fun x ↦ ⟨(x.2.1.1.1, x.2.1.2.1), x.2.2.1, x.2.2.2.1, x.2.2.2.2,
      x.2.1.1.2.trans x.2.1.2.2.symm⟩, fun p ↦ ⟨ep (bT lam p.1.1),
      ⟨(⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.2.2.2.symm⟩), p.2.1, p.2.2.1, p.2.2.2.1⟩⟩,
      fun ⟨_, ⟨⟨_, h⟩, ⟨_, _⟩⟩, _, _, _⟩ ↦ by subst h; rfl, fun _ ↦ rfl⟩
  have _ := finite_filtered_inversions lam fun p ↦ ep (bT lam p.1) = ep (bT lam p.2)
  have _ : Finite X := Finite.of_equiv _ e.symm; let _ : Fintype X := Fintype.ofFinite X
  have _ : ∀ u, Finite (SEDir.InversionSet (w u)) :=
    fun u ↦ Finite.of_injective (fun y ↦ (⟨u, y⟩ : X)) fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  let S : Finset α := (Finset.univ : Finset X).image Sigma.fst
  rw [← Nat.card_congr e, ← show (∑ u ∈ S, SEDir.invCount (w u)) = Nat.card X by
    simp_rw [SEDir.invCount_def]
    rw [← Finset.sum_attach S, ← Finset.univ_eq_attach, ← Nat.card_sigma]
    exact Nat.card_congr ⟨fun ⟨a, y⟩ ↦ ⟨a.1, y⟩,
      fun ⟨a, y⟩ ↦ ⟨⟨a, Finset.mem_image.mpr ⟨⟨a, y⟩, Finset.mem_univ _, rfl⟩⟩, y⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩]
  exact hasSum_sum_of_ne_finset_zero fun u hu ↦ Nat.card_eq_zero.mpr (Or.inl ⟨fun y ↦
    hu (Finset.mem_image.mpr ⟨⟨u, y⟩, Finset.mem_univ _, rfl⟩)⟩)
private theorem hasSum_mrscVert_of_card {r s c n : ℕ} {lam : YoungDiagram}
    (epG : BoundaryEdge lam → MrscVert r s c lam)
    (hn : n = Nat.card {p : ℤ × ℤ // p.1 < p.2 ∧ bS lam p.1 = .east ∧ bS lam p.2 = .south ∧
      (epG (bT lam p.1)).1 = (epG (bT lam p.2)).1}) :
    HasSum (fun u : MrscVert r s c lam ↦
      SEDir.invCount (fun x : {j : ℤ // epG (bT lam j) = u} ↦ bS lam x.1)) n := by
  convert hasSum_invCount_ep lam epG using 1; rw [hn]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ Subtype.ext_iff.symm)
section
variable (r s c : ℕ) (lam : YoungDiagram)
/-- `HasSum` guard for arrival-word inversion counts over `MrscVert r s c lam`. -/
theorem hasSum_mrscVert_invCount_arrivalWordSeq : HasSum (fun u : MrscVert r s c lam ↦
    SEDir.invCount ((mrscGraph r s c lam).arrivalWordSeq (mrscTour r s c lam) u))
    (critPlus r s c lam) := hasSum_mrscVert_of_card _ (critPlus_card r s c lam)
/-- Arrival-word inversion counts are summable over `MrscVert r s c lam`. -/
theorem summable_mrscVert_invCount_arrivalWordSeq : Summable (fun u : MrscVert r s c lam ↦
    SEDir.invCount ((mrscGraph r s c lam).arrivalWordSeq (mrscTour r s c lam) u)) :=
  (hasSum_mrscVert_invCount_arrivalWordSeq r s c lam).summable
/-- $\mathrm{crit}^+_{r/s, c}(\lambda)$ equals the sum of arrival-word inversion counts. -/
theorem critPlus_eq_tsum_invCount_arrivalWordSeq : critPlus r s c lam = ∑' u : MrscVert r s c lam,
    SEDir.invCount ((mrscGraph r s c lam).arrivalWordSeq (mrscTour r s c lam) u) :=
  (hasSum_mrscVert_invCount_arrivalWordSeq r s c lam).tsum_eq.symm
/-- `HasSum` guard for departure-word inversion counts over `MrscVert r s c lam`. -/
theorem hasSum_mrscVert_invCount_departureWordSeq : HasSum (fun u : MrscVert r s c lam ↦
    SEDir.invCount ((mrscGraph r s c lam).departureWordSeq (mrscTour r s c lam) u))
    (critMinus r s c lam) := hasSum_mrscVert_of_card _ (critMinus_card r s c lam)
/-- Departure-word inversion counts are summable over `MrscVert r s c lam`. -/
theorem summable_mrscVert_invCount_departureWordSeq : Summable (fun u : MrscVert r s c lam ↦
    SEDir.invCount ((mrscGraph r s c lam).departureWordSeq (mrscTour r s c lam) u)) :=
  (hasSum_mrscVert_invCount_departureWordSeq r s c lam).summable
/-- $\mathrm{crit}^-_{r/s, c}(\lambda)$ equals the sum of departure-word inversion counts. -/
theorem critMinus_eq_tsum_invCount_departureWordSeq : critMinus r s c lam =
    ∑' u : MrscVert r s c lam,
      SEDir.invCount ((mrscGraph r s c lam).departureWordSeq (mrscTour r s c lam) u) :=
  (hasSum_mrscVert_invCount_departureWordSeq r s c lam).tsum_eq.symm
end
private theorem south_src_fst_le_of_inv {r s c : ℕ} {lam : YoungDiagram} {i j : ℤ} (hij : i < j)
    (hE : bS lam i = .east) (hS : bS lam j = .south) : ((mG r s c lam).src (bT lam j)).1 ≤
      (s : ℤ) * (lam.rowLen 0 : ℤ) + (r : ℤ) * (lam.colLen 0 : ℤ) := by
  let b := (cellsEquivBoundaryInversions lam).symm ⟨(i, j), hij, hE, hS⟩
  have hj_eq : handIndex lam b.1.1 b.1.2 = j := congrArg Prod.snd (congrArg Subtype.val
    ((cellsEquivBoundaryInversions lam).apply_symm_apply ⟨(i, j), hij, hE, hS⟩))
  rw [← hj_eq, boundaryTour_handIndex, mrscAmbientGraph_src, BoundaryEdge.srcPt_south,
    mrscVertexMap_apply]; dsimp only
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left s (lam.rowLen_anti 0 b.1.1 (Nat.zero_le _)))
    (Nat.mul_le_mul_left r ((mem_iff_lt_colLen.mp ((mem_cells _).mp b.2)).trans_le
      (lam.colLen_anti 0 b.1.2 (Nat.zero_le _))))
private theorem natCard_inversions_eq_sum_range {c : ℕ} [NeZero c] (lam : YoungDiagram)
    (ep : BoundaryEdge lam → ℤ × ZMod c) {V : ℕ} (hlo : ∀ j : ℤ, 0 ≤ (ep (bT lam j)).1)
    (hhi : ∀ i j : ℤ, i < j → bS lam i = .east → bS lam j = .south →
      (ep (bT lam j)).1 ≤ (V : ℤ)) :
    Nat.card {p : ℤ × ℤ // p.1 < p.2 ∧ bS lam p.1 = .east ∧ bS lam p.2 = .south ∧
        ep (bT lam p.1) = ep (bT lam p.2)} =
      ∑ v ∈ Finset.range (V + 1), ∑ i : ZMod c,
        SEDir.invCount (fun x : {j : ℤ // ep (bT lam j) = ((v : ℤ), i)} ↦ bS lam x.1) := by
  let S : Finset (ℤ × ZMod c) :=
    (Finset.range (V + 1)).map ⟨Nat.cast, Nat.cast_injective⟩ ×ˢ Finset.univ
  rw [(hasSum_invCount_ep lam ep).unique (hasSum_sum_of_ne_finset_zero (s := S) fun u hu ↦
    Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨⟨⟨i, _⟩, ⟨j, hj⟩⟩, hij, hE, hS⟩ ↦ hu <|
      Finset.mem_product.mpr ⟨Finset.mem_map.mpr ⟨u.1.toNat, Finset.mem_range.mpr
        (by have := hhi i j hij hE hS; rw [hj] at this; omega),
        Int.toNat_of_nonneg (hj ▸ hlo j)⟩, Finset.mem_univ _⟩⟩)),
    Finset.sum_product, Finset.sum_map]; rfl
/-- Bounded finite-sum formula for `critPlus` over `Finset.range (V + 1)` and `ZMod c`. -/
theorem critPlus_eq_sum_range_invCount_arrivalWordSeq (r s c : ℕ) [NeZero c] (lam : YoungDiagram)
    {V : ℕ} (hV : s * lam.rowLen 0 + r * lam.colLen 0 ≤ V) :
    critPlus r s c lam = ∑ v ∈ Finset.range (V + 1), ∑ i : ZMod c,
      SEDir.invCount
        ((mrscAmbientGraph r s c lam).arrivalWordSeq (mrscTour r s c lam) ((v : ℤ), i)) := by
  rw [critPlus_card]
  refine natCard_inversions_eq_sum_range lam (mG r s c lam).tgt
    (fun j ↦ mrscVertexMap_fst_nonneg r s c (bT lam j).tgtPt) fun i j hij hE hS ↦ ?_
  have := congrArg Prod.fst (mrscAmbientGraph_tgt_of_dir_south (r := r) (s := s) (c := c)
    (show (mG r s c lam).dir (bT lam j) = .south from hS))
  exact (by omega : ((mG r s c lam).tgt (bT lam j)).1 ≤ ((mG r s c lam).src (bT lam j)).1).trans
    ((south_src_fst_le_of_inv hij hE hS).trans (by exact_mod_cast hV))
/-- Bounded finite-sum formula for `critMinus` over `Finset.range (V + 1)` and `ZMod c`. -/
theorem critMinus_eq_sum_range_invCount_departureWordSeq (r s c : ℕ) [NeZero c]
    (lam : YoungDiagram) {V : ℕ} (hV : s * lam.rowLen 0 + r * lam.colLen 0 ≤ V) :
    critMinus r s c lam = ∑ v ∈ Finset.range (V + 1), ∑ i : ZMod c,
      SEDir.invCount
        ((mrscAmbientGraph r s c lam).departureWordSeq (mrscTour r s c lam) ((v : ℤ), i)) := by
  rw [critMinus_card]
  exact natCard_inversions_eq_sum_range lam (mG r s c lam).src
    (fun j ↦ mrscVertexMap_fst_nonneg r s c (bT lam j).srcPt) fun i j hij hE hS ↦
      (south_src_fst_le_of_inv hij hE hS).trans (by exact_mod_cast hV)

/-! ### Prefix/suffix edge counts, source–target shifts, flow conservation, and worked example -/
section
variable (r s c : ℕ) (lam : YoungDiagram) (idx : ℤ) (u : ℤ × ZMod c)
/-- Number $\mathrm{Ein}^{\to e}(u)$ of east edges arriving at `u` strictly before `idx`. -/
noncomputable def mrscEinBefore : ℕ := Nat.card {j : ℤ // j < idx ∧
  (mG r s c lam).tgt (mT r s c lam j) = u ∧ (mG r s c lam).dir (mT r s c lam j) = .east}
/-- Number $\mathrm{Sin}^{\to e}(u)$ of south edges arriving at `u` strictly before `idx`. -/
noncomputable def mrscSinBefore : ℕ := Nat.card {j : ℤ // j < idx ∧
  (mG r s c lam).tgt (mT r s c lam j) = u ∧ (mG r s c lam).dir (mT r s c lam j) = .south}
/-- Number $\mathrm{Ein}^{e \to}(u)$ of east edges arriving at `u` strictly after `idx`. -/
noncomputable def mrscEinAfter : ℕ := Nat.card {j : ℤ // idx < j ∧
  (mG r s c lam).tgt (mT r s c lam j) = u ∧ (mG r s c lam).dir (mT r s c lam j) = .east}
/-- Number $\mathrm{Sin}^{e \to}(u)$ of south edges arriving at `u` strictly after `idx`. -/
noncomputable def mrscSinAfter : ℕ := Nat.card {j : ℤ // idx < j ∧
  (mG r s c lam).tgt (mT r s c lam j) = u ∧ (mG r s c lam).dir (mT r s c lam j) = .south}
/-- Number $\mathrm{Eout}^{\to e}(u)$ of east edges departing `u` strictly before `idx`. -/
noncomputable def mrscEoutBefore : ℕ := Nat.card {j : ℤ // j < idx ∧
  (mG r s c lam).src (mT r s c lam j) = u ∧ (mG r s c lam).dir (mT r s c lam j) = .east}
/-- Number $\mathrm{Sout}^{\to e}(u)$ of south edges departing `u` strictly before `idx`. -/
noncomputable def mrscSoutBefore : ℕ := Nat.card {j : ℤ // j < idx ∧
  (mG r s c lam).src (mT r s c lam j) = u ∧ (mG r s c lam).dir (mT r s c lam j) = .south}
/-- Number $\mathrm{Eout}^{e \to}(u)$ of east edges departing `u` strictly after `idx`. -/
noncomputable def mrscEoutAfter : ℕ := Nat.card {j : ℤ // idx < j ∧
  (mG r s c lam).src (mT r s c lam j) = u ∧ (mG r s c lam).dir (mT r s c lam j) = .east}
/-- Number $\mathrm{Sout}^{e \to}(u)$ of south edges departing `u` strictly after `idx`. -/
noncomputable def mrscSoutAfter : ℕ := Nat.card {j : ℤ // idx < j ∧
  (mG r s c lam).src (mT r s c lam j) = u ∧ (mG r s c lam).dir (mT r s c lam j) = .south}
theorem mrscEinBefore_def : mrscEinBefore r s c lam idx u = Nat.card {j : ℤ // j < idx ∧
    (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = .east} := by rfl
theorem mrscSinBefore_def : mrscSinBefore r s c lam idx u = Nat.card {j : ℤ // j < idx ∧
    (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = .south} := by rfl
theorem mrscEinAfter_def : mrscEinAfter r s c lam idx u = Nat.card {j : ℤ // idx < j ∧
    (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = .east} := by rfl
theorem mrscSinAfter_def : mrscSinAfter r s c lam idx u = Nat.card {j : ℤ // idx < j ∧
    (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam j) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = .south} := by rfl
theorem mrscEoutBefore_def : mrscEoutBefore r s c lam idx u = Nat.card {j : ℤ // j < idx ∧
    (mrscAmbientGraph r s c lam).src (mrscTour r s c lam j) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = .east} := by rfl
theorem mrscSoutBefore_def : mrscSoutBefore r s c lam idx u = Nat.card {j : ℤ // j < idx ∧
    (mrscAmbientGraph r s c lam).src (mrscTour r s c lam j) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = .south} := by rfl
theorem mrscEoutAfter_def : mrscEoutAfter r s c lam idx u = Nat.card {j : ℤ // idx < j ∧
    (mrscAmbientGraph r s c lam).src (mrscTour r s c lam j) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = .east} := by rfl
theorem mrscSoutAfter_def : mrscSoutAfter r s c lam idx u = Nat.card {j : ℤ // idx < j ∧
    (mrscAmbientGraph r s c lam).src (mrscTour r s c lam j) = u ∧
    (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam j) = .south} := by rfl
end
private theorem finite_subtype_of_imp {α : Type*} {P Q : α → Prop} [Finite {a : α // P a}]
    (hPQ : ∀ a, Q a → P a) : Finite {a : α // Q a} :=
  Finite.of_injective (fun x ↦ (⟨x.1, hPQ x.1 x.2⟩ : {a : α // P a}))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
private theorem natCard_iff {α : Type*} {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    Nat.card {a : α // P a} = Nat.card {a : α // Q a} :=
  Nat.card_congr (Equiv.subtypeEquivRight h)
private theorem natCard_eq_pt {α : Type*} {P : α → Prop} (a₀ : α) [Decidable (P a₀)] :
    Nat.card {a : α // P a ∧ a = a₀} = if P a₀ then 1 else 0 := by
  split_ifs with h
  · have _ : Unique {a : α // P a ∧ a = a₀} := ⟨⟨⟨a₀, h, rfl⟩⟩, fun ⟨_, _, ha⟩ ↦ Subtype.ext ha⟩
    exact Nat.card_unique
  · exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨_, hp, rfl⟩ ↦ h hp⟩)
private theorem natCard_add_not {α : Type*} (S Q : α → Prop) [Finite {a : α // S a}] :
    Nat.card {a : α // S a ∧ Q a} + Nat.card {a : α // S a ∧ ¬ Q a} =
      Nat.card {a : α // S a} := by
  classical
  have _ : Finite {a : α // S a ∧ Q a} := finite_subtype_of_imp fun _ ↦ And.left
  have _ : Finite {a : α // S a ∧ ¬ Q a} := finite_subtype_of_imp fun _ ↦ And.left
  rw [← Nat.card_sum]
  exact Nat.card_congr ⟨fun | .inl ⟨a, h⟩ => ⟨a, h.1⟩ | .inr ⟨a, h⟩ => ⟨a, h.1⟩,
    fun ⟨a, hS⟩ ↦ if hQ : Q a then .inl ⟨a, hS, hQ⟩ else .inr ⟨a, hS, hQ⟩,
    fun | .inl ⟨_, _, _⟩ => by dsimp only; split_ifs; rfl
        | .inr ⟨_, _, _⟩ => by dsimp only; split_ifs; rfl,
    fun ⟨_, _⟩ ↦ by dsimp only; split_ifs <;> rfl⟩
private theorem natCard_lt_add_one {Q P : ℤ → Prop} [Finite {j : ℤ // Q j}] (hPQ : ∀ j, P j → Q j)
    (idx : ℤ) [Decidable (P idx)] : Nat.card {j : ℤ // j < idx + 1 ∧ P j} =
      Nat.card {j : ℤ // j < idx ∧ P j} + (if P idx then 1 else 0) := by
  have _ : Finite {j : ℤ // j < idx + 1 ∧ P j} :=
    have _ := finite_subtype_of_imp hPQ; finite_subtype_of_imp fun _ ↦ And.right
  rw [← natCard_add_not (fun j ↦ j < idx + 1 ∧ P j) (· < idx), ← natCard_eq_pt (P := P) idx]
  exact congrArg₂ (· + ·)
    (natCard_iff fun _ ↦ ⟨fun ⟨⟨_, hP⟩, h⟩ ↦ ⟨h, hP⟩, fun ⟨h, hP⟩ ↦ ⟨⟨by omega, hP⟩, h⟩⟩)
    (natCard_iff fun _ ↦ ⟨fun ⟨⟨_, hP⟩, h⟩ ↦ ⟨hP, by omega⟩,
      fun ⟨hP, rfl⟩ ↦ ⟨⟨by omega, hP⟩, by omega⟩⟩)
private theorem natCard_lt_add_gt {Q P : ℤ → Prop} [Finite {j : ℤ // Q j}] (hPQ : ∀ j, P j → Q j)
    (idx : ℤ) [Decidable (P idx)] : Nat.card {j : ℤ // j < idx ∧ P j} +
      (if P idx then 1 else 0) + Nat.card {j : ℤ // idx < j ∧ P j} = Nat.card {j : ℤ // P j} := by
  have _ : Finite {j : ℤ // P j} := finite_subtype_of_imp hPQ
  rw [← natCard_lt_add_one hPQ idx, ← natCard_add_not P (· < idx + 1)]
  exact congrArg₂ (· + ·) (natCard_iff fun _ ↦ and_comm)
    (natCard_iff fun _ ↦ ⟨fun ⟨h, hP⟩ ↦ ⟨hP, by omega⟩, fun ⟨hP, h⟩ ↦ ⟨by omega, hP⟩⟩)
private theorem natCard_eq_add_dir {α : Type*} (P : α → Prop) (d : α → SEDir)
    [Finite {a : α // P a}] : Nat.card {a : α // P a} =
      Nat.card {a : α // P a ∧ d a = .east} + Nat.card {a : α // P a ∧ d a = .south} := by
  rw [← natCard_add_not P (fun a ↦ d a = .east)]
  exact congrArg (_ + ·) (natCard_iff fun a ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ (SEDir.eq_south_or_eq_east (d a)).resolve_right h,
     fun h hE ↦ by rw [h] at hE; cases hE⟩)
section
variable {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ) (lam : YoungDiagram) (idx : ℤ)
  (u : ℤ × ZMod c)
include hr hs
/-- Splitting of `mrscEin` into arrivals strictly before, at, and strictly after `idx`. -/
theorem mrscEinBefore_add_mrscEinAfter : mrscEinBefore r s c lam idx u +
    (if (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam idx) = u ∧
        (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam idx) = .east then 1 else 0) +
    mrscEinAfter r s c lam idx u = mrscEin r s c lam u := by
  classical have _ := finite_arrivalIndexSet_mrscTour hr hs lam u
  exact natCard_lt_add_gt (fun _ ↦ And.left) idx
/-- Splitting of `mrscSin` into arrivals strictly before, at, and strictly after `idx`. -/
theorem mrscSinBefore_add_mrscSinAfter : mrscSinBefore r s c lam idx u +
    (if (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam idx) = u ∧
        (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam idx) = .south then 1 else 0) +
    mrscSinAfter r s c lam idx u = mrscSin r s c lam u := by
  classical have _ := finite_arrivalIndexSet_mrscTour hr hs lam u
  exact natCard_lt_add_gt (fun _ ↦ And.left) idx
/-- Splitting of `mrscEout` into departures strictly before, at, and strictly after `idx`. -/
theorem mrscEoutBefore_add_mrscEoutAfter : mrscEoutBefore r s c lam idx u +
    (if (mrscAmbientGraph r s c lam).src (mrscTour r s c lam idx) = u ∧
        (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam idx) = .east then 1 else 0) +
    mrscEoutAfter r s c lam idx u = mrscEout r s c lam u := by
  classical have _ := finite_departureIndexSet_mrscTour hr hs lam u
  exact natCard_lt_add_gt (fun _ ↦ And.left) idx
/-- Splitting of `mrscSout` into departures strictly before, at, and strictly after `idx`. -/
theorem mrscSoutBefore_add_mrscSoutAfter : mrscSoutBefore r s c lam idx u +
    (if (mrscAmbientGraph r s c lam).src (mrscTour r s c lam idx) = u ∧
        (mrscAmbientGraph r s c lam).dir (mrscTour r s c lam idx) = .south then 1 else 0) +
    mrscSoutAfter r s c lam idx u = mrscSout r s c lam u := by
  classical have _ := finite_departureIndexSet_mrscTour hr hs lam u
  exact natCard_lt_add_gt (fun _ ↦ And.left) idx
/-- Arrivals at `u` before `idx` equal departures from `u` before `idx + 1`. -/
theorem mrscEinBefore_add_mrscSinBefore_eq :
    mrscEinBefore r s c lam idx u + mrscSinBefore r s c lam idx u =
      mrscEoutBefore r s c lam (idx + 1) u + mrscSoutBefore r s c lam (idx + 1) u := by
  have _ := finite_arrivalIndexSet_mrscTour hr hs lam u
  have _ := finite_departureIndexSet_mrscTour hr hs lam u
  have _ : Finite {j : ℤ // j < idx ∧ (mG r s c lam).tgt (mT r s c lam j) = u} :=
    finite_subtype_of_imp fun _ ↦ And.right
  have _ : Finite {j : ℤ // j < idx + 1 ∧ (mG r s c lam).src (mT r s c lam j) = u} :=
    finite_subtype_of_imp fun _ ↦ And.right
  rw [mrscEinBefore_def, mrscSinBefore_def, mrscEoutBefore_def, mrscSoutBefore_def]
  simp_rw [← and_assoc]; rw [← natCard_eq_add_dir, ← natCard_eq_add_dir]
  exact Nat.card_congr <| (Equiv.addRight (1 : ℤ)).subtypeEquiv fun j ↦ by
    dsimp only [Equiv.coe_addRight]; rw [← (isCompleteCircuit_mrscAmbientTour r s c lam).2 j]
    exact and_congr_left fun _ ↦ ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩
private theorem mrscOutBefore_step :
    (mrscEoutBefore r s c lam (idx + 1) u = mrscEoutBefore r s c lam idx u +
      if (mG r s c lam).src (mT r s c lam idx) = u ∧
        (mG r s c lam).dir (mT r s c lam idx) = .east then 1 else 0) ∧
    (mrscSoutBefore r s c lam (idx + 1) u = mrscSoutBefore r s c lam idx u +
      if (mG r s c lam).src (mT r s c lam idx) = u ∧
        (mG r s c lam).dir (mT r s c lam idx) = .south then 1 else 0) := by
  classical have _ := finite_departureIndexSet_mrscTour hr hs lam u
  exact ⟨natCard_lt_add_one (fun _ ↦ And.left) idx, natCard_lt_add_one (fun _ ↦ And.left) idx⟩
end
/-- When `u` is not the target of step `idx`, arrivals and departures at `u` after `idx` agree. -/
theorem mrscEinAfter_add_mrscSinAfter_eq_of_tgt_ne {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    (lam : YoungDiagram) (idx : ℤ) {u : ℤ × ZMod c}
    (hu : (mrscAmbientGraph r s c lam).tgt (mrscTour r s c lam idx) ≠ u) :
    mrscEinAfter r s c lam idx u + mrscSinAfter r s c lam idx u =
      mrscEoutAfter r s c lam idx u + mrscSoutAfter r s c lam idx u := by
  classical
  have := mrscEin_add_mrscSin_eq_mrscEout_add_mrscSout hr hs c lam u
  have := mrscEinBefore_add_mrscSinBefore_eq hr hs c lam idx u
  have he1 := mrscEinBefore_add_mrscEinAfter hr hs c lam idx u
  have hs1 := mrscSinBefore_add_mrscSinAfter hr hs c lam idx u
  have := mrscEoutBefore_add_mrscEoutAfter hr hs c lam idx u
  have := mrscSoutBefore_add_mrscSoutAfter hr hs c lam idx u
  obtain ⟨_, _⟩ := mrscOutBefore_step hr hs c lam idx u
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hu] at he1 hs1; omega
private theorem tgt_east_iff {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (hE : (mG r s c lam).dir e = .east) (v : ℤ) (i : ZMod c) :
    (mG r s c lam).tgt e = (v + (s : ℤ), i + 1) ↔ (mG r s c lam).src e = (v, i) := by
  rw [mrscAmbientGraph_tgt_of_dir_east hE, Prod.mk.injEq, Prod.ext_iff]
  exact ⟨fun ⟨_, h2⟩ ↦ ⟨by omega, add_right_cancel h2⟩,
    fun ⟨_, h2⟩ ↦ ⟨by omega, congrArg (· + 1) h2⟩⟩
private theorem tgt_south_iff {r s c : ℕ} {lam : YoungDiagram} {e : BoundaryEdge lam}
    (hS : (mG r s c lam).dir e = .south) (v : ℤ) (i : ZMod c) :
    (mG r s c lam).tgt e = (v - (r : ℤ), i + 1) ↔ (mG r s c lam).src e = (v, i) := by
  rw [mrscAmbientGraph_tgt_of_dir_south hS, Prod.mk.injEq, Prod.ext_iff]
  exact ⟨fun ⟨_, h2⟩ ↦ ⟨by omega, add_right_cancel h2⟩,
    fun ⟨_, h2⟩ ↦ ⟨by omega, congrArg (· + 1) h2⟩⟩
section
variable (r s c : ℕ) (lam : YoungDiagram) (idx v : ℤ) (i : ZMod c)
@[simp, grind =] theorem mrscEinBefore_add_east :
    mrscEinBefore r s c lam idx (v + (s : ℤ), i + 1) = mrscEoutBefore r s c lam idx (v, i) :=
  natCard_iff fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun hE ↦ tgt_east_iff hE v i
@[simp, grind =] theorem mrscEinAfter_add_east :
    mrscEinAfter r s c lam idx (v + (s : ℤ), i + 1) = mrscEoutAfter r s c lam idx (v, i) :=
  natCard_iff fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun hE ↦ tgt_east_iff hE v i
@[simp, grind =] theorem mrscSinBefore_sub_south :
    mrscSinBefore r s c lam idx (v - (r : ℤ), i + 1) = mrscSoutBefore r s c lam idx (v, i) :=
  natCard_iff fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun hS ↦ tgt_south_iff hS v i
@[simp, grind =] theorem mrscSinAfter_sub_south :
    mrscSinAfter r s c lam idx (v - (r : ℤ), i + 1) = mrscSoutAfter r s c lam idx (v, i) :=
  natCard_iff fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun hS ↦ tgt_south_iff hS v i
end
private theorem rowLen_ofRowLens_getD {w : List ℕ} {hw : w.SortedGE} (y : ℕ) :
    (ofRowLens w hw).rowLen y = w.getD y 0 := by
  by_cases hy : y < w.length
  · rw [List.getD_eq_getElem _ _ hy]; exact rowLen_ofRowLens ⟨y, hy⟩
  · rw [List.getD_eq_default _ _ (not_lt.mp hy)]; by_contra h0
    exact hy ((mem_ofRowLens.mp (mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h0))).1)
/-- The diagram `(4, 2)` is the unique `<'_{3,1,2}`-successor of `(4, 1)`, via corner `(1, 1)`. -/
theorem isRscSucc_three_one_two_four_one_iff (μ : YoungDiagram) :
    IsRscSucc 3 1 2 (ofRowLens [4, 1] (by decide)) μ ↔ μ = ofRowLens [4, 2] (by decide) := by
  set lam := ofRowLens [4, 1] (by decide)
  have hmem : ∀ q, IsAddableCorner lam q ↔ q = (4, 0) ∨ q = (1, 1) ∨ q = (0, 2) := fun ⟨_, y⟩ ↦ by
    rw [isAddableCorner_def, rowLen_ofRowLens_getD, rowLen_ofRowLens_getD]
    rcases y with _ | _ | _ | _ <;> simp [List.getD]; omega
  have hp11 : IsAddableCorner lam (1, 1) := (hmem (1, 1)).mpr (Or.inr (Or.inl rfl))
  have hadd : addCorner lam (1, 1) hp11 = ofRowLens [4, 2] (by decide) :=
    YoungDiagram.ext (by rw [cells_addCorner]; decide)
  refine ⟨fun ⟨p, hp, hmin, hμ⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · subst hμ; rcases (hmem p).mp hp with rfl | rfl | rfl
    · exact absurd (Or.inr ⟨rfl, rfl, by decide⟩ : rscPointLt 3 1 2 (1, 1) (4, 0)) (hmin _ hp11)
    · exact hadd
    · exact absurd (Or.inl (by decide) : rscPointLt 3 1 2 (1, 1) (0, 2)) (hmin _ hp11)
  · subst hμ; refine ⟨(1, 1), hp11, fun q hq ↦ ?_, hadd.symm⟩
    rcases (hmem q).mp hq with rfl | rfl | rfl <;> rw [rscPointLt_def] <;> decide
/-- Edge-multiplicity evaluation on `lam = (4, 1)` and `lam' = (4, 2)` for `(r, s, c) = (3, 1, 2)`
at `(7, [1])`: `Ein^{→ 0} = 1`, `Sout^{0 →} = 1`, `Eout = 1`, `Eout⁺ = 2`, and `1 * 1 + 2 = 3`. -/
theorem example_six_two_counts :
    let lam := ofRowLens [4, 1] (by decide); let lam' := ofRowLens [4, 2] (by decide)
    mrscVertexMap 3 1 2 (1, 1) = (4, 0) ∧ mrscEinBefore 3 1 2 lam 0 (7, 1) = 1 ∧
      mrscSoutAfter 3 1 2 lam 0 (7, 1) = 1 ∧ mrscEout 3 1 2 lam (7, 1) = 1 ∧
      mrscEout 3 1 2 lam' (7, 1) = 2 ∧
      mrscEinBefore 3 1 2 lam 0 (7, 1) * mrscSoutAfter 3 1 2 lam 0 (7, 1) +
        mrscEout 3 1 2 lam' (7, 1) = 3 := by
  dsimp only
  have hcol (b : ℕ) (hb : List.SortedGE [4, b]) (hb12 : b = 1 ∨ b = 2) (x : ℕ) :
      (ofRowLens [4, b] hb).colLen x = if x < b then 2 else if x < 4 then 1 else 0 :=
    eq_of_forall_lt_iff fun y ↦ by
      rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_ofRowLens_getD]
      rcases hb12 with rfl | rfl <;> rcases y with _ | _ | _ <;>
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.getD_some, Option.getD_none] <;> split_ifs <;> omega
  have heast (ν : YoungDiagram) (j : ℤ) (x : ℕ) (hj : j = (x : ℤ) + 1 - (ν.colLen x : ℤ)) :
      bT ν j = .east x (ν.colLen x) (isBoundaryEastStep_iff.mpr rfl) :=
    hj ▸ by simpa [footIndex_apply] using boundaryTour_footIndex ν 0 x
  have hcard1 {P : ℤ → Prop} (k : ℤ) (h : ∀ j, P j ↔ j = k) : Nat.card {j : ℤ // P j} = 1 := by
    rw [natCard_iff fun j ↦ (h j).trans (and_iff_right trivial).symm,
      natCard_eq_pt (P := fun _ ↦ True) k]; rfl
  have hein : mrscEinBefore 3 1 2 (ofRowLens [4, 1] (by decide)) 0 (7, 1) = 1 :=
    hcard1 (-1) fun j ↦ ⟨fun ⟨_, _, hE⟩ ↦ by
      obtain ⟨x, hx⟩ := (boundarySeq_eq_east_iff_exists_colLen _ j).mp hE
      rw [hcol 1 (by decide) (Or.inl rfl)] at hx; split_ifs at hx <;> omega, fun hj ↦ by
      subst hj; rw [mrscTour_apply, heast _ (-1) 0 (by rw [hcol 1 (by decide) (Or.inl rfl)]; rfl),
        mrscAmbientGraph_tgt, BoundaryEdge.tgtPt_east, mrscAmbientGraph_dir,
        BoundaryEdge.dir_east, mrscVertexMap_apply, hcol 1 (by decide) (Or.inl rfl)]; decide⟩
  have hsout : mrscSoutAfter 3 1 2 (ofRowLens [4, 1] (by decide)) 0 (7, 1) = 1 :=
    hcard1 4 fun j ↦ ⟨fun ⟨_, _, hS⟩ ↦ by
      obtain ⟨y, hy⟩ := (boundarySeq_eq_south_iff _ j).mp hS
      rw [intBetaNumber_apply, rowLen_ofRowLens_getD] at hy
      rcases y with _ | _ | _ <;> simp [List.getD] at hy <;> omega, fun hj ↦ by
      subst hj; have hj4 : handIndex (ofRowLens [4, 1] (by decide)) 0 0 = 4 := by
        rw [handIndex_apply, rowLen_ofRowLens_getD]; rfl
      rw [mrscTour_apply, ← hj4, boundaryTour_handIndex, mrscAmbientGraph_src,
        BoundaryEdge.srcPt_south, mrscAmbientGraph_dir, BoundaryEdge.dir_south,
        mrscVertexMap_apply, rowLen_ofRowLens_getD, hj4]; decide⟩
  have heout_iff (b : ℕ) (hb : List.SortedGE [4, b]) (hb12 : b = 1 ∨ b = 2) (j : ℤ) :
      ((mG 3 1 2 (ofRowLens [4, b] hb)).src (mT 3 1 2 (ofRowLens [4, b] hb) j) = (7, 1) ∧
        (mG 3 1 2 (ofRowLens [4, b] hb)).dir (mT 3 1 2 (ofRowLens [4, b] hb) j) = .east) ↔
      (b = 2 ∧ j = 0) ∨ j = 8 := ⟨fun ⟨hsrc, hE⟩ ↦ by
      obtain ⟨x, hx⟩ := (boundarySeq_eq_east_iff_exists_colLen _ j).mp hE
      have h1 : (x : ℤ) + 3 * ((ofRowLens [4, b] hb).colLen x : ℤ) = 7 := by
        have := congrArg Prod.fst hsrc; rw [mrscTour_apply, heast _ j x hx, mrscAmbientGraph_src,
          BoundaryEdge.srcPt_east, mrscVertexMap_apply] at this; dsimp only at this; omega
      rw [hcol b hb hb12] at hx h1; rcases hb12 with rfl | rfl <;> split_ifs at hx h1 <;> omega,
    fun hj ↦ by
      rcases hj with ⟨rfl, rfl⟩ | rfl
      · rw [mrscTour_apply, heast _ 0 1 (by rw [hcol 2 hb hb12]; rfl), mrscAmbientGraph_src,
          BoundaryEdge.srcPt_east, mrscAmbientGraph_dir, BoundaryEdge.dir_east,
          mrscVertexMap_apply, hcol 2 hb hb12]; decide
      · rcases hb12 with rfl | rfl <;>
          (rw [mrscTour_apply, heast _ 8 7 (by rw [hcol _ hb (by decide)]; rfl),
            mrscAmbientGraph_src, BoundaryEdge.srcPt_east, mrscAmbientGraph_dir,
            BoundaryEdge.dir_east, mrscVertexMap_apply, hcol _ hb (by decide)]; decide)⟩
  have heout1 : mrscEout 3 1 2 (ofRowLens [4, 1] (by decide)) (7, 1) = 1 :=
    hcard1 8 fun j ↦ (heout_iff 1 (by decide) (Or.inl rfl) j).trans (by omega)
  have heout2 : mrscEout 3 1 2 (ofRowLens [4, 2] (by decide)) (7, 1) = 2 := by
    rw [mrscEout_def, Nat.card_congr ((Equiv.subtypeEquivRight fun j ↦
        (heout_iff 2 (by decide) (Or.inr rfl) j).trans (or_congr_left (and_iff_right rfl))).trans
      ⟨fun x ↦ decide (x.1 = 8), fun b ↦ if b then ⟨8, Or.inr rfl⟩ else ⟨0, Or.inl rfl⟩,
        fun ⟨_, hj⟩ ↦ by rcases hj with rfl | rfl <;> rfl, fun b ↦ by cases b <;> rfl⟩),
      Nat.card_eq_fintype_card]; decide
  exact ⟨by decide, hein, hsout, heout1, heout2, by rw [hein, hsout, heout2]⟩

/-! ### Successor difference for $\mathrm{mid}$ and the $c = 1$ counterexample -/
private theorem bT_eq_of_idx {ν : YoungDiagram} {e : BoundaryEdge ν} {k : ℤ}
    (h : boundaryEdgeIndex e = k) : bT ν k = e := h ▸ boundaryTour_boundaryEdgeIndex e
private theorem boundaryTour_addCorner_steps {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) :
    (∃ hs he, bT lam ((p.1 : ℤ) - (p.2 : ℤ)) = .south p.1 p.2 hs ∧
      bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ)) = .east p.1 (p.2 + 1) he) ∧
    (∃ he hs, bT lam ((p.1 : ℤ) - (p.2 : ℤ) + 1) = .east p.1 p.2 he ∧
      bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ) + 1) = .south (p.1 + 1) p.2 hs) := by
  obtain ⟨hs₀, he₀⟩ := isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mp hp
  have he' : IsBoundaryEastStep (addCorner lam p hp) p.1 (p.2 + 1) := isBoundaryEastStep_iff.mpr
    (by rw [colLen_addCorner, ite_eq_left_iff.mpr (absurd rfl), ← isBoundaryEastStep_iff.mp he₀])
  have hs' : IsBoundarySouthStep (addCorner lam p hp) (p.1 + 1) p.2 := isBoundarySouthStep_iff.mpr
    (by rw [rowLen_addCorner, ite_eq_left_iff.mpr (absurd rfl), ← isBoundarySouthStep_iff.mp hs₀])
  exact ⟨⟨hs₀, he', bT_eq_of_idx (boundaryEdgeIndex_south ..),
      bT_eq_of_idx (by rw [boundaryEdgeIndex_east]; push_cast; ring)⟩,
    ⟨he₀, hs', bT_eq_of_idx (by rw [boundaryEdgeIndex_east]; ring),
      bT_eq_of_idx (by rw [boundaryEdgeIndex_south]; push_cast; ring)⟩⟩
private theorem boundaryTour_addCorner_of_ne {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) {k : ℤ}
    (hk₁ : k ≠ (p.1 : ℤ) - (p.2 : ℤ)) (hk₂ : k ≠ (p.1 : ℤ) - (p.2 : ℤ) + 1) :
    (bT (addCorner lam p hp) k).srcPt = (bT lam k).srcPt ∧
      (bT (addCorner lam p hp) k).tgtPt = (bT lam k).tgtPt ∧
      bS (addCorner lam p hp) k = bS lam k := by
  obtain ⟨hs₀, he₀⟩ := isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mp hp
  have hp1 := isBoundarySouthStep_iff.mp hs₀; have hp2 := isBoundaryEastStep_iff.mp he₀
  have hk := boundaryEdgeIndex_boundaryTour lam k
  cases he : bT lam k with
  | south x y hs =>
    rw [he, boundaryEdgeIndex_south] at hk; have hx := isBoundarySouthStep_iff.mp hs
    have hs' : IsBoundarySouthStep (addCorner lam p hp) x y := isBoundarySouthStep_iff.mpr (by
      rw [rowLen_addCorner, ite_eq_right_iff.mpr fun h ↦
        absurd (by subst h; rw [← hk, hx, hp1]) hk₁, hx])
    rw [boundarySeq_apply, boundarySeq_apply, he,
      bT_eq_of_idx (e := .south x y hs') ((boundaryEdgeIndex_south ..).trans hk)]
    exact ⟨rfl, rfl, rfl⟩
  | east x y he_step =>
    rw [he, boundaryEdgeIndex_east] at hk; have hy := isBoundaryEastStep_iff.mp he_step
    have he' : IsBoundaryEastStep (addCorner lam p hp) x y := isBoundaryEastStep_iff.mpr (by
      rw [colLen_addCorner, ite_eq_right_iff.mpr fun h ↦
        absurd (by subst h; rw [← hk, hy, hp2]; ring) hk₂, hy])
    rw [boundarySeq_apply, boundarySeq_apply, he,
      bT_eq_of_idx (e := .east x y he') ((boundaryEdgeIndex_east ..).trans hk)]
    exact ⟨rfl, rfl, rfl⟩
private theorem mrscAddCorner_tgt (r s c : ℕ) {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) :
    (mG r s c lam).tgt (bT lam ((p.1 : ℤ) - (p.2 : ℤ))) = ((vM r s c p).1, (vM r s c p).2) ∧
      (mG r s c lam).tgt (bT lam ((p.1 : ℤ) - (p.2 : ℤ) + 1)) =
        ((vM r s c p).1 + (s : ℤ), (vM r s c p).2 + 1) ∧
      (mG r s c (addCorner lam p hp)).tgt (bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ))) =
        ((vM r s c p).1 + (r : ℤ) + (s : ℤ), (vM r s c p).2) ∧
      (mG r s c (addCorner lam p hp)).tgt (bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ) + 1)) =
        ((vM r s c p).1 + (s : ℤ), (vM r s c p).2 + 1) := by
  obtain ⟨⟨_, _, ht₁, ht₁'⟩, ⟨_, _, ht₂, ht₂'⟩⟩ := boundaryTour_addCorner_steps hp
  exact ⟨by rw [ht₁]; rfl, by rw [ht₂]; ext <;> simp <;> ring,
    by rw [ht₁']; ext <;> simp; ring, by rw [ht₂']; ext <;> simp <;> ring⟩
private theorem mrscAddCorner_src (r s c : ℕ) {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) :
    (mG r s c lam).src (bT lam ((p.1 : ℤ) - (p.2 : ℤ))) =
        ((vM r s c p).1 + (r : ℤ), (vM r s c p).2 - 1) ∧
      (mG r s c lam).src (bT lam ((p.1 : ℤ) - (p.2 : ℤ) + 1)) = ((vM r s c p).1, (vM r s c p).2) ∧
      (mG r s c (addCorner lam p hp)).src (bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ))) =
        ((vM r s c p).1 + (r : ℤ), (vM r s c p).2 - 1) ∧
      (mG r s c (addCorner lam p hp)).src (bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ) + 1)) =
        ((vM r s c p).1 + (r : ℤ) + (s : ℤ), (vM r s c p).2) := by
  obtain ⟨⟨_, _, ht₁, ht₁'⟩, ⟨_, _, ht₂, ht₂'⟩⟩ := boundaryTour_addCorner_steps hp
  exact ⟨by rw [ht₁]; ext <;> simp <;> ring, by rw [ht₂]; rfl,
    by rw [ht₁']; ext <;> simp <;> ring, by rw [ht₂']; ext <;> simp; ring⟩
private theorem natCard_fst_iff (P : ℤ × ℤ → Prop) (Q : ℤ → Prop) (k : ℤ)
    (h : ∀ j, P (k, j) ↔ Q j) :
    Nat.card {q : ℤ × ℤ // P q ∧ q.1 = k} = Nat.card {j : ℤ // Q j} :=
  Nat.card_congr ⟨fun ⟨⟨_, j⟩, hP, h1⟩ ↦ ⟨j, (h j).mp (h1 ▸ hP)⟩,
    fun ⟨j, hQ⟩ ↦ ⟨(k, j), (h j).mpr hQ, rfl⟩,
    fun ⟨⟨_, _⟩, _, h1⟩ ↦ Subtype.ext (Prod.ext h1.symm rfl), fun _ ↦ rfl⟩
private theorem natCard_snd_iff (P : ℤ × ℤ → Prop) (Q : ℤ → Prop) (k : ℤ)
    (h : ∀ i, P (i, k) ↔ Q i) :
    Nat.card {q : ℤ × ℤ // P q ∧ q.2 = k} = Nat.card {i : ℤ // Q i} :=
  Nat.card_congr ⟨fun ⟨⟨i, _⟩, hP, h2⟩ ↦ ⟨i, (h i).mp (h2 ▸ hP)⟩,
    fun ⟨i, hQ⟩ ↦ ⟨(i, k), (h i).mpr hQ, rfl⟩,
    fun ⟨⟨_, _⟩, _, h2⟩ ↦ Subtype.ext (Prod.ext rfl h2.symm), fun _ ↦ rfl⟩
private theorem inv_swap_sub {α : Type*} {d₁ d₂ : ℤ → SEDir} {f₁ f₂ : ℤ → α} {i₁ : ℤ}
    (R : α → α → Prop) [∀ a b, Decidable (R a b)]
    [Finite {q : ℤ × ℤ // q.1 < q.2 ∧ d₁ q.1 = .east ∧ d₁ q.2 = .south ∧ R (f₁ q.1) (f₁ q.2)}]
    [Finite {q : ℤ × ℤ // q.1 < q.2 ∧ d₂ q.1 = .east ∧ d₂ q.2 = .south ∧ R (f₂ q.1) (f₂ q.2)}]
    (hd : d₁ i₁ = .south ∧ d₁ (i₁ + 1) = .east ∧ d₂ i₁ = .east ∧ d₂ (i₁ + 1) = .south)
    (hS : ∀ {k : ℤ}, k ≠ i₁ → k ≠ i₁ + 1 → d₂ k = d₁ k ∧ f₂ k = f₁ k) :
    (Nat.card {q : ℤ × ℤ // q.1 < q.2 ∧ d₂ q.1 = .east ∧ d₂ q.2 = .south ∧
        R (f₂ q.1) (f₂ q.2)} : ℤ) -
      (Nat.card {q : ℤ × ℤ // q.1 < q.2 ∧ d₁ q.1 = .east ∧ d₁ q.2 = .south ∧
        R (f₁ q.1) (f₁ q.2)} : ℤ) =
      (if R (f₂ i₁) (f₂ (i₁ + 1)) then 1 else 0) +
        (Nat.card {j : ℤ // i₁ < j ∧ d₁ j = .south ∧ R (f₂ i₁) (f₁ j)} : ℤ) +
        (Nat.card {j : ℤ // j < i₁ + 1 ∧ d₁ j = .east ∧ R (f₁ j) (f₂ (i₁ + 1))} : ℤ) -
        (Nat.card {j : ℤ // j < i₁ ∧ d₁ j = .east ∧ R (f₁ j) (f₁ i₁)} : ℤ) -
        (Nat.card {j : ℤ // i₁ + 1 < j ∧ d₁ j = .south ∧ R (f₁ (i₁ + 1)) (f₁ j)} : ℤ) := by
  let i₂ := i₁ + 1; obtain ⟨hd₁, hd₂, hd₁', hd₂'⟩ := hd
  let ML (q : ℤ × ℤ) := q.1 < q.2 ∧ d₁ q.1 = .east ∧ d₁ q.2 = .south ∧ R (f₁ q.1) (f₁ q.2)
  let MR (q : ℤ × ℤ) := q.1 < q.2 ∧ d₂ q.1 = .east ∧ d₂ q.2 = .south ∧ R (f₂ q.1) (f₂ q.2)
  have _ : Finite {q : ℤ × ℤ // ML q ∧ ¬ q.1 = i₂} := finite_subtype_of_imp fun _ ↦ And.left
  have _ : Finite {q : ℤ × ℤ // MR q ∧ ¬ q = (i₁, i₂)} := finite_subtype_of_imp fun _ ↦ And.left
  have _ : Finite {q : ℤ × ℤ // (MR q ∧ ¬ q = (i₁, i₂)) ∧ ¬ q.1 = i₁} :=
    finite_subtype_of_imp fun _ ↦ And.left
  have hL := (natCard_add_not ML (fun q ↦ q.1 = i₂)).symm
  rw [← natCard_add_not (fun q ↦ ML q ∧ ¬ q.1 = i₂) (fun q ↦ q.2 = i₁),
    natCard_fst_iff ML (fun j ↦ i₂ < j ∧ d₁ j = .south ∧ R (f₁ i₂) (f₁ j)) i₂
      (fun _ ↦ ⟨fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2⟩, fun ⟨h1, hs, hR⟩ ↦ ⟨h1, hd₂, hs, hR⟩⟩),
    natCard_snd_iff (fun q ↦ ML q ∧ ¬ q.1 = i₂)
      (fun j ↦ j < i₁ ∧ d₁ j = .east ∧ R (f₁ j) (f₁ i₁)) i₁
      (fun _ ↦ ⟨fun ⟨h, _⟩ ↦ ⟨h.1, h.2.1, h.2.2.2⟩,
        fun ⟨h1, he, hR⟩ ↦ ⟨⟨h1, he, hd₁, hR⟩, by omega⟩⟩)] at hL
  have hR := (natCard_add_not MR (fun q ↦ q = (i₁, i₂))).symm
  rw [← natCard_add_not (fun q ↦ MR q ∧ ¬ q = (i₁, i₂)) (fun q ↦ q.1 = i₁),
    ← natCard_add_not (fun q ↦ (MR q ∧ ¬ q = (i₁, i₂)) ∧ ¬ q.1 = i₁) (fun q ↦ q.2 = i₂),
    natCard_eq_pt (P := MR) (i₁, i₂),
    if_congr (⟨fun h ↦ h.2.2.2, fun h ↦ ⟨by omega, hd₁', hd₂', h⟩⟩ : MR (i₁, i₂) ↔ _) rfl rfl,
    natCard_fst_iff (fun q ↦ MR q ∧ ¬ q = (i₁, i₂))
      (fun j ↦ i₁ < j ∧ d₁ j = .south ∧ R (f₂ i₁) (f₁ j)) i₁ (fun j ↦
      ⟨fun ⟨hM, hne⟩ ↦ have hj₂ : j ≠ i₂ := fun h ↦ hne (congrArg _ h)
        ⟨hM.1, (hS (by have := hM.1; omega) hj₂).1 ▸ hM.2.2.1,
          (hS (by have := hM.1; omega) hj₂).2 ▸ hM.2.2.2⟩,
       fun ⟨hj, hs, hr⟩ ↦ have hj₂ : j ≠ i₂ := fun h ↦ by rw [h, hd₂] at hs; cases hs
        ⟨⟨hj, hd₁', (hS (by omega) hj₂).1.trans hs,
          by rw [(hS (by omega) hj₂).2]; exact hr⟩, fun h ↦ hj₂ (congrArg Prod.snd h)⟩⟩),
    natCard_snd_iff (fun q ↦ (MR q ∧ ¬ q = (i₁, i₂)) ∧ ¬ q.1 = i₁)
      (fun j ↦ j < i₂ ∧ d₁ j = .east ∧ R (f₁ j) (f₂ i₂)) i₂ (fun j ↦
      ⟨fun ⟨⟨hM, _⟩, hj₁⟩ ↦ ⟨hM.1, (hS hj₁ (by have := hM.1; omega)).1 ▸ hM.2.1,
          (hS hj₁ (by have := hM.1; omega)).2 ▸ hM.2.2.2⟩,
       fun ⟨hj, he, hr⟩ ↦ have hj₁ : j ≠ i₁ := fun h ↦ by rw [h, hd₁] at he; cases he
        ⟨⟨⟨hj, (hS hj₁ (by omega)).1.trans he, hd₂', by rw [(hS hj₁ (by omega)).2]; exact hr⟩,
          fun h ↦ hj₁ (congrArg Prod.fst h)⟩, hj₁⟩⟩)] at hR
  have hMRL {q : ℤ × ℤ} (h1 : q.1 ≠ i₁) (h2 : q.1 ≠ i₂) (h3 : q.2 ≠ i₁) (h4 : q.2 ≠ i₂) :
      MR q ↔ ML q := by
    dsimp only [MR, ML]; rw [(hS h1 h2).1, (hS h1 h2).2, (hS h3 h4).1, (hS h3 h4).2]
  have hcore : Nat.card {q : ℤ × ℤ // ((MR q ∧ ¬ q = (i₁, i₂)) ∧ ¬ q.1 = i₁) ∧ ¬ q.2 = i₂} =
      Nat.card {q : ℤ × ℤ // (ML q ∧ ¬ q.1 = i₂) ∧ ¬ q.2 = i₁} :=
    natCard_iff fun q ↦ ⟨fun ⟨⟨⟨hM, _⟩, h1⟩, h4⟩ ↦
      have h2 : q.1 ≠ i₂ := fun h ↦ by have := hM.2.1; rw [h, hd₂'] at this; cases this
      have h3 : q.2 ≠ i₁ := fun h ↦ by have := hM.2.2.1; rw [h, hd₁'] at this; cases this
      ⟨⟨(hMRL h1 h2 h3 h4).mp hM, h2⟩, h3⟩,
     fun ⟨⟨hM, h2⟩, h3⟩ ↦
      have h1 : q.1 ≠ i₁ := fun h ↦ by have := hM.2.1; rw [h, hd₁] at this; cases this
      have h4 : q.2 ≠ i₂ := fun h ↦ by have := hM.2.2.1; rw [h, hd₂] at this; cases this
      ⟨⟨⟨(hMRL h1 h2 h3 h4).mpr hM, fun h ↦ h1 (congrArg Prod.fst h)⟩, h1⟩, h4⟩⟩
  change (Nat.card {q : ℤ × ℤ // MR q} : ℤ) - (Nat.card {q : ℤ × ℤ // ML q} : ℤ) = _
  rw [hR, hL, hcore]; push_cast; ring
private theorem addCorner_hd {lam : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddableCorner lam p) :
    bS lam ((p.1 : ℤ) - (p.2 : ℤ)) = .south ∧ bS lam ((p.1 : ℤ) - (p.2 : ℤ) + 1) = .east ∧
      bS (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ)) = .east ∧
      bS (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ) + 1) = .south := by
  obtain ⟨⟨_, _, ht₁, ht₁'⟩, ⟨_, _, ht₂, ht₂'⟩⟩ := boundaryTour_addCorner_steps hp
  exact ⟨by rw [boundarySeq_apply, ht₁]; rfl, by rw [boundarySeq_apply, ht₂]; rfl,
    by rw [boundarySeq_apply, ht₁']; rfl, by rw [boundarySeq_apply, ht₂']; rfl⟩
private theorem inv_swap_sub_eq {α : Type*} [DecidableEq α] {lam : YoungDiagram} {p : ℕ × ℕ}
    (hp : IsAddableCorner lam p) (ep : BoundaryEdge lam → α)
    (ep' : BoundaryEdge (addCorner lam p hp) → α)
    (hep : ∀ {k : ℤ}, k ≠ (p.1 : ℤ) - (p.2 : ℤ) → k ≠ (p.1 : ℤ) - (p.2 : ℤ) + 1 →
      ep' (bT (addCorner lam p hp) k) = ep (bT lam k)) :
    (Nat.card {q : ℤ × ℤ // q.1 < q.2 ∧ bS (addCorner lam p hp) q.1 = .east ∧
        bS (addCorner lam p hp) q.2 = .south ∧
        ep' (bT (addCorner lam p hp) q.1) = ep' (bT (addCorner lam p hp) q.2)} : ℤ) -
      (Nat.card {q : ℤ × ℤ // q.1 < q.2 ∧ bS lam q.1 = .east ∧ bS lam q.2 = .south ∧
        ep (bT lam q.1) = ep (bT lam q.2)} : ℤ) =
      (if ep' (bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ))) =
          ep' (bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ) + 1)) then 1 else 0) +
        (Nat.card {j : ℤ // (p.1 : ℤ) - (p.2 : ℤ) < j ∧
          ep (bT lam j) = ep' (bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ))) ∧
          bS lam j = .south} : ℤ) +
        (Nat.card {j : ℤ // j < (p.1 : ℤ) - (p.2 : ℤ) + 1 ∧
          ep (bT lam j) = ep' (bT (addCorner lam p hp) ((p.1 : ℤ) - (p.2 : ℤ) + 1)) ∧
          bS lam j = .east} : ℤ) -
        (Nat.card {j : ℤ // j < (p.1 : ℤ) - (p.2 : ℤ) ∧
          ep (bT lam j) = ep (bT lam ((p.1 : ℤ) - (p.2 : ℤ))) ∧ bS lam j = .east} : ℤ) -
        (Nat.card {j : ℤ // (p.1 : ℤ) - (p.2 : ℤ) + 1 < j ∧
          ep (bT lam j) = ep (bT lam ((p.1 : ℤ) - (p.2 : ℤ) + 1)) ∧ bS lam j = .south} : ℤ) := by
  have _ := finite_filtered_inversions lam fun q ↦ ep (bT lam q.1) = ep (bT lam q.2)
  have _ := finite_filtered_inversions (addCorner lam p hp) fun q ↦
    ep' (bT (addCorner lam p hp) q.1) = ep' (bT (addCorner lam p hp) q.2)
  rw [inv_swap_sub (f₁ := fun k ↦ ep (bT lam k))
    (f₂ := fun k ↦ ep' (bT (addCorner lam p hp) k)) (· = ·) (addCorner_hd hp)
    fun h1 h2 ↦ ⟨(boundaryTour_addCorner_of_ne hp h1 h2).2.2, hep h1 h2⟩]
  have hs1 {c₀ : ℤ → Prop} {u : α} :
      Nat.card {j : ℤ // c₀ j ∧ bS lam j = .south ∧ u = ep (bT lam j)} =
      Nat.card {j : ℤ // c₀ j ∧ ep (bT lam j) = u ∧ bS lam j = .south} :=
    natCard_iff fun _ ↦ and_congr_right fun _ ↦
      ⟨fun ⟨h, e⟩ ↦ ⟨e.symm, h⟩, fun ⟨e, h⟩ ↦ ⟨h, e.symm⟩⟩
  have he1 {c₀ : ℤ → Prop} {u : α} :
      Nat.card {j : ℤ // c₀ j ∧ bS lam j = .east ∧ ep (bT lam j) = u} =
      Nat.card {j : ℤ // c₀ j ∧ ep (bT lam j) = u ∧ bS lam j = .east} :=
    natCard_iff fun _ ↦ and_congr_right fun _ ↦ and_comm
  rw [hs1, hs1, he1, he1]
private theorem natCard_tgt_Icc {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ) (lam : YoungDiagram)
    (C : ℤ → Prop) (d : SEDir) (a b : ℤ) (i₀ : ZMod c) :
    Nat.card {j : ℤ // C j ∧ bS lam j = d ∧ a ≤ ((mG r s c lam).tgt (bT lam j)).1 ∧
        ((mG r s c lam).tgt (bT lam j)).1 ≤ b ∧ ((mG r s c lam).tgt (bT lam j)).2 = i₀} =
      ∑ w ∈ Finset.Icc a b, Nat.card {j : ℤ // C j ∧
        (mG r s c lam).tgt (mT r s c lam j) = (w, i₀) ∧
        (mG r s c lam).dir (mT r s c lam j) = d} := by
  let F (w : ℤ) := {j : ℤ // C j ∧ (mG r s c lam).tgt (mT r s c lam j) = (w, i₀) ∧
    (mG r s c lam).dir (mT r s c lam j) = d}
  have _ (w : Finset.Icc a b) : Finite (F w.1) := by
    have _ := finite_arrivalIndexSet_mrscTour hr hs lam (w.1, i₀)
    exact finite_subtype_of_imp fun _ h ↦ h.2.1
  rw [Nat.card_congr (⟨fun ⟨j, hC, hd, hlo, hhi, h2⟩ ↦
        ⟨⟨((mG r s c lam).tgt (bT lam j)).1, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩,
          ⟨j, hC, Prod.ext rfl h2, hd⟩⟩,
      fun ⟨⟨_, hw⟩, ⟨j, hC, htgt, hd⟩⟩ ↦ ⟨j, hC, hd,
        (congrArg Prod.fst htgt).symm ▸ (Finset.mem_Icc.mp hw).1,
        (congrArg Prod.fst htgt).symm ▸ (Finset.mem_Icc.mp hw).2, congrArg Prod.snd htgt⟩,
      fun _ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _, htgt, _⟩⟩ ↦ by
        dsimp only; have hw := congrArg Prod.fst htgt; subst hw; rfl⟩ :
      _ ≃ (w : Finset.Icc a b) × F w.1),
    Nat.card_sigma, Finset.univ_eq_attach,
    Finset.sum_attach (Finset.Icc a b) (fun w ↦ Nat.card (F w))]
private theorem natCard_south_sub_lt_eq_sum {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    (lam : YoungDiagram) (idx A : ℤ) (i₀ : ZMod c) :
    Nat.card {j : ℤ // idx < j ∧ bS lam j = .south ∧ 0 < A - ((mG r s c lam).tgt (bT lam j)).1 ∧
        A - ((mG r s c lam).tgt (bT lam j)).1 < (r : ℤ) + (s : ℤ) ∧
        i₀ = ((mG r s c lam).tgt (bT lam j)).2} =
      ∑ w ∈ Finset.Icc (A - (r : ℤ) - (s : ℤ) + 1) (A - 1),
        mrscSinAfter r s c lam idx (w, i₀) := by
  simp_rw [mrscSinAfter_def]
  rw [← natCard_tgt_Icc hr hs c lam (idx < ·) .south (A - (r : ℤ) - (s : ℤ) + 1) (A - 1) i₀]
  exact natCard_iff fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, _, h3⟩ ↦ ⟨by omega, by omega, h3.symm⟩,
     fun ⟨_, _, h3⟩ ↦ ⟨by omega, by omega, h3.symm⟩⟩
private theorem natCard_east_sub_lt_eq_sum {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    (lam : YoungDiagram) (idx A : ℤ) (i₀ : ZMod c) :
    Nat.card {j : ℤ // j < idx ∧ bS lam j = .east ∧ 0 < ((mG r s c lam).tgt (bT lam j)).1 - A ∧
        ((mG r s c lam).tgt (bT lam j)).1 - A < (r : ℤ) + (s : ℤ) ∧
        ((mG r s c lam).tgt (bT lam j)).2 = i₀} =
      ∑ w ∈ Finset.Icc (A + 1) (A + (s : ℤ) + (r : ℤ) - 1),
        mrscEinBefore r s c lam idx (w, i₀) := by
  simp_rw [mrscEinBefore_def]
  rw [← natCard_tgt_Icc hr hs c lam (· < idx) .east (A + 1) (A + (s : ℤ) + (r : ℤ) - 1) i₀]
  exact natCard_iff fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨_, _, h3⟩ ↦ ⟨by omega, by omega, h3⟩, fun ⟨_, _, h3⟩ ↦ ⟨by omega, by omega, h3⟩⟩
private theorem sum_Icc_shift (a₁ b₁ a₂ b₂ k : ℤ) {f g : ℤ → ℕ}
    (ha : a₁ = a₂ + k) (hb : b₁ = b₂ + k) (hfg : ∀ w, f (w + k) = g w) :
    (∑ v ∈ Finset.Icc a₁ b₁, f v) = ∑ w ∈ Finset.Icc a₂ b₂, g w :=
  (Finset.sum_bij (fun w _ ↦ w + k)
    (fun _ hw ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hw; omega))
    (fun _ _ _ _ _ ↦ by omega)
    (fun v hv ↦ ⟨v - k, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hv; omega), by omega⟩)
    fun w _ ↦ (hfg w).symm).symm
/-- Adding any addable corner `p` at `(l, [i])` changes `midStat r s c` by
`(if c = 1 then 1 else 0)` plus
$\sum_{w = l + 1}^{l + s + r - 1} (\mathrm{Eout}(w, [i]) - \mathrm{Ein}(w, [i]))$. -/
theorem midStat_addCorner_sub {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (c : ℕ)
    (lam : YoungDiagram) (p : ℕ × ℕ) (hp : IsAddableCorner lam p) :
    (midStat r s c (addCorner lam p hp) : ℤ) - (midStat r s c lam : ℤ) =
      (if c = 1 then 1 else 0) +
        ∑ w ∈ Finset.Icc ((mrscVertexMap r s c p).1 + 1)
            ((mrscVertexMap r s c p).1 + (s : ℤ) + (r : ℤ) - 1),
          ((mrscEout r s c lam (w, (mrscVertexMap r s c p).2) : ℤ) -
            (mrscEin r s c lam (w, (mrscVertexMap r s c p).2) : ℤ)) := by
  classical
  obtain ⟨⟨_, _, ht₁, _⟩, ⟨_, _, ht₂, _⟩⟩ := boundaryTour_addCorner_steps hp
  obtain ⟨htgt₁, htgt₂, htgt₁', htgt₂'⟩ := mrscAddCorner_tgt r s c hp
  let Rmid (u v : ℤ × ZMod c) := 0 < u.1 - v.1 ∧ u.1 - v.1 < (r : ℤ) + (s : ℤ) ∧ u.2 = v.2
  have _ := finite_filtered_inversions lam fun q ↦
    Rmid ((mG r s c lam).tgt (bT lam q.1)) ((mG r s c lam).tgt (bT lam q.2))
  have _ := finite_filtered_inversions (addCorner lam p hp) fun q ↦
    Rmid ((mG r s c (addCorner lam p hp)).tgt (bT (addCorner lam p hp) q.1))
      ((mG r s c (addCorner lam p hp)).tgt (bT (addCorner lam p hp) q.2))
  rw [midStat_card, midStat_card, inv_swap_sub (f₁ := fun k ↦ (mG r s c lam).tgt (bT lam k))
    (f₂ := fun k ↦ (mG r s c (addCorner lam p hp)).tgt (bT (addCorner lam p hp) k)) Rmid
    (addCorner_hd hp) (fun h1 h2 ↦ ⟨(boundaryTour_addCorner_of_ne hp h1 h2).2.2,
      congrArg (vM r s c) (boundaryTour_addCorner_of_ne hp h1 h2).2.1⟩)]
  dsimp only [Rmid]; rw [htgt₁, htgt₂, htgt₁', htgt₂']
  set l : ℤ := (vM r s c p).1; set i : ZMod c := (vM r s c p).2
  set idx₁ : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
  have hc_iff : (0 < (l + (r : ℤ) + (s : ℤ)) - (l + (s : ℤ)) ∧
      (l + (r : ℤ) + (s : ℤ)) - (l + (s : ℤ)) < (r : ℤ) + (s : ℤ) ∧ i = i + 1) ↔ c = 1 := by
    rw [and_iff_right (by omega), and_iff_right (by omega),
      show (i = i + 1) ↔ ((1 : ℕ) : ZMod c) = 0 from
        ⟨fun h ↦ by simpa using add_left_cancel (a := i) (h.symm.trans (add_zero i).symm),
         fun h ↦ by rw [Nat.cast_one] at h; rw [h, add_zero]⟩, ZMod.natCast_eq_zero_iff]
    exact ⟨Nat.eq_one_of_dvd_one, fun h ↦ h ▸ dvd_rfl⟩
  rw [if_congr hc_iff rfl rfl, natCard_south_sub_lt_eq_sum hr hs c lam idx₁ _ i,
    natCard_east_sub_lt_eq_sum hr hs c lam (idx₁ + 1) (l + (s : ℤ)) (i + 1),
    natCard_east_sub_lt_eq_sum hr hs c lam idx₁ l i,
    natCard_south_sub_lt_eq_sum hr hs c lam (idx₁ + 1) (l + (s : ℤ)) (i + 1),
    show Finset.Icc (l + (r : ℤ) + (s : ℤ) - (r : ℤ) - (s : ℤ) + 1) (l + (r : ℤ) + (s : ℤ) - 1) =
      Finset.Icc (l + 1) (l + (s : ℤ) + (r : ℤ) - 1) by congr 1 <;> ring,
    sum_Icc_shift (l + (s : ℤ) + 1) (l + (s : ℤ) + (s : ℤ) + (r : ℤ) - 1) (l + 1)
      (l + (s : ℤ) + (r : ℤ) - 1) (s : ℤ) (by ring) (by ring)
      (fun w ↦ mrscEinBefore_add_east r s c lam (idx₁ + 1) w i),
    sum_Icc_shift (l + (s : ℤ) - (r : ℤ) - (s : ℤ) + 1) (l + (s : ℤ) - 1) (l + 1)
      (l + (s : ℤ) + (r : ℤ) - 1) (-(r : ℤ)) (by ring) (by ring)
      (fun w ↦ by simpa [sub_eq_add_neg] using mrscSinAfter_sub_south r s c lam (idx₁ + 1) w i)]
  push_cast
  have hd₁_ne : (mG r s c lam).dir (mT r s c lam idx₁) ≠ .east := by simp [mrscTour_apply, ht₁]
  have hd₂_ne : (mG r s c lam).dir (mT r s c lam (idx₁ + 1)) ≠ .south := by
    simp [mrscTour_apply, ht₂]
  have hterm : ∀ w ∈ Finset.Icc (l + 1) (l + (s : ℤ) + (r : ℤ) - 1),
      (mrscSinAfter r s c lam idx₁ (w, i) : ℤ) +
        (mrscEoutBefore r s c lam (idx₁ + 1) (w, i) : ℤ) -
        (mrscEinBefore r s c lam idx₁ (w, i) : ℤ) -
        (mrscSoutAfter r s c lam (idx₁ + 1) (w, i) : ℤ) =
      (mrscEout r s c lam (w, i) : ℤ) - (mrscEin r s c lam (w, i) : ℤ) := fun w hw ↦ by
    have := mrscEinAfter_add_mrscSinAfter_eq_of_tgt_ne hr hs c lam idx₁ (u := (w, i)) fun h ↦ by
      rw [mrscTour_apply, htgt₁] at h; have := congrArg Prod.fst h
      have := (Finset.mem_Icc.mp hw).1; omega
    have hein_tot := mrscEinBefore_add_mrscEinAfter hr hs c lam idx₁ (w, i)
    have heout_tot := mrscEoutBefore_add_mrscEoutAfter hr hs c lam idx₁ (w, i)
    have := mrscSoutBefore_add_mrscSoutAfter hr hs c lam idx₁ (w, i)
    have hsout_tot₂ := mrscSoutBefore_add_mrscSoutAfter hr hs c lam (idx₁ + 1) (w, i)
    obtain ⟨heout_step, _⟩ := mrscOutBefore_step hr hs c lam idx₁ (w, i)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hd₁_ne] at hein_tot heout_tot heout_step
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hd₂_ne] at hsout_tot₂; omega
  rw [← Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]; ring
/-- For `2 ≤ c`, adding any addable corner `p` at `(l, [i])` changes `midStat r s c` by
$\sum_{w = l + 1}^{l + s + r - 1} (\mathrm{Eout}(w, [i]) - \mathrm{Ein}(w, [i]))$. -/
theorem midStat_addCorner_sub_of_two_le {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 2 ≤ c)
    (lam : YoungDiagram) (p : ℕ × ℕ) (hp : IsAddableCorner lam p) :
    (midStat r s c (addCorner lam p hp) : ℤ) - (midStat r s c lam : ℤ) =
      ∑ w ∈ Finset.Icc ((mrscVertexMap r s c p).1 + 1)
          ((mrscVertexMap r s c p).1 + (s : ℤ) + (r : ℤ) - 1),
        ((mrscEout r s c lam (w, (mrscVertexMap r s c p).2) : ℤ) -
          (mrscEin r s c lam (w, (mrscVertexMap r s c p).2) : ℤ)) := by
  rw [midStat_addCorner_sub hr hs c lam p hp, ite_eq_right_iff.mpr (by omega), zero_add]
/-- Minimal-corner witness and `midStat` difference along an `IsRscSucc` step. -/
theorem IsRscSucc.exists_midStat_sub {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {c : ℕ}
    {lam μ : YoungDiagram} (h : IsRscSucc r s c lam μ) :
    ∃ p, ∃ hp : IsAddableCorner lam p, (∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) ∧
      μ = addCorner lam p hp ∧ (midStat r s c μ : ℤ) - (midStat r s c lam : ℤ) =
        (if c = 1 then 1 else 0) +
          ∑ w ∈ Finset.Icc ((mrscVertexMap r s c p).1 + 1)
              ((mrscVertexMap r s c p).1 + (s : ℤ) + (r : ℤ) - 1),
            ((mrscEout r s c lam (w, (mrscVertexMap r s c p).2) : ℤ) -
              (mrscEin r s c lam (w, (mrscVertexMap r s c p).2) : ℤ)) := by
  obtain ⟨p, hp, hmin, rfl⟩ := (isRscSucc_def r s c lam μ).mp h
  exact ⟨p, hp, hmin, rfl, midStat_addCorner_sub hr hs c lam p hp⟩
/-- At `(r, s, c) = (1, 1, 1)`, `lam = ⊥`, and `lam' = (1)`, `IsRscSucc 1 1 1 lam lam'` holds via
`(0, 0)` at `(0, [0])`, yet `midStat 1 1 1 lam' - midStat 1 1 1 lam = 1` whereas the sum is `0`. -/
theorem middifference_counterexample_c_eq_one :
    let lam := (⊥ : YoungDiagram); let lam' := ofRowLens [1] (by decide)
    Nat.Coprime 1 1 ∧ IsRscSucc 1 1 1 lam lam' ∧ mrscVertexMap 1 1 1 (0, 0) = (0, 0) ∧
      (midStat 1 1 1 lam' : ℤ) - (midStat 1 1 1 lam : ℤ) = 1 ∧
      (∑ w ∈ Finset.Icc (1 : ℤ) 1,
        ((mrscEout 1 1 1 lam (w, 0) : ℤ) - (mrscEin 1 1 1 lam (w, 0) : ℤ))) = 0 ∧
      (midStat 1 1 1 lam' : ℤ) - (midStat 1 1 1 lam : ℤ) ≠
        ∑ w ∈ Finset.Icc (1 : ℤ) 1,
          ((mrscEout 1 1 1 lam (w, 0) : ℤ) - (mrscEin 1 1 1 lam (w, 0) : ℤ)) := by
  dsimp only; set lam' := ofRowLens [1] (by decide)
  have hp00 : IsAddableCorner (⊥ : YoungDiagram) (0, 0) :=
    (isAddableCorner_def _ _).mpr ⟨(rowLen_bot 0).symm, Or.inl rfl⟩
  have hadd : addCorner (⊥ : YoungDiagram) (0, 0) hp00 = lam' :=
    YoungDiagram.ext (by rw [cells_addCorner]; decide)
  have hsucc : IsRscSucc 1 1 1 ⊥ lam' := ⟨(0, 0), hp00, fun ⟨_, _⟩ hq ↦ by
    rw [isAddableCorner_def, rowLen_bot, rowLen_bot] at hq
    rcases hq with ⟨rfl, rfl | hlt⟩
    · exact rscPointLt_irrefl 1 1 1 (0, 0)
    · exact absurd hlt (Nat.not_lt_zero _), hadd.symm⟩
  have hmid_lam' : midStat 1 1 1 lam' = 1 := by
    have hc : lam'.cells = {(0, 0)} := by decide
    have hr : lam'.rowLen 0 = 1 := by rw [rowLen_ofRowLens_getD]; rfl
    have hcl : lam'.colLen 0 = 1 := eq_of_forall_lt_iff fun y ↦ by
      rw [← mem_iff_lt_colLen, ← mem_cells, hc, Finset.mem_singleton, Prod.mk.injEq]; omega
    rw [midStat_def, hc, Finset.filter_singleton,
      ite_eq_left_iff.mpr fun h ↦ absurd (by simp [hookLength_def, armLength_def, legLength_def,
        hr, hcl]) h, Finset.card_singleton]
  have hdiff : (midStat 1 1 1 lam' : ℤ) - (midStat 1 1 1 ⊥ : ℤ) = 1 := by
    rw [hmid_lam', midStat_bot]; rfl
  have hgen := midStat_addCorner_sub Nat.one_pos Nat.one_pos 1 ⊥ (0, 0) hp00
  rw [hadd, show mrscVertexMap 1 1 1 (0, 0) = ((0 : ℤ), (0 : ZMod 1)) by decide, hdiff] at hgen
  change (1 : ℤ) = 1 + ∑ w ∈ Finset.Icc 1 1, _ at hgen
  have hsum : (∑ w ∈ Finset.Icc (1 : ℤ) 1,
      ((mrscEout 1 1 1 ⊥ (w, 0) : ℤ) - (mrscEin 1 1 1 ⊥ (w, 0) : ℤ))) = 0 := by linarith
  exact ⟨by decide, hsucc, by decide, hdiff, hsum, by rw [hdiff, hsum]; decide⟩

/-! ### Minimal-corner vanishing and successor differences for $\mathrm{crit}^+$ and
$\mathrm{crit}^-$ -/
private theorem exists_corner_le_of_not_mem {r s c : ℕ} {lam : YoungDiagram} {p : ℕ × ℕ}
    (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) {x y : ℕ} (hnm : (y, x) ∉ lam) :
    ∃ q, IsAddableCorner lam q ∧ q.1 ≤ x ∧ q.2 ≤ y ∧ s * p.1 + r * p.2 ≤ s * q.1 + r * q.2 := by
  set x₀ := lam.rowLen y; set y₀ := lam.colLen x₀
  have hx₀ : x₀ ≤ x := not_lt.mp fun h ↦ hnm (mem_iff_lt_rowLen.mpr h)
  have hy₀ : y₀ ≤ y := not_lt.mp fun h ↦
    (lt_irrefl x₀) (mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr h))
  have hc₀ : IsAddableCorner lam (x₀, y₀) :=
    isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mpr
      ⟨isBoundarySouthStep_iff.mpr (le_antisymm (lam.rowLen_anti y₀ y hy₀)
        (not_lt.mp fun h ↦ (lt_irrefl y₀) (mem_iff_lt_colLen.mp (mem_iff_lt_rowLen.mpr h)))),
       isBoundaryEastStep_iff.mpr rfl⟩
  have hnlt := hmin (x₀, y₀) hc₀; rw [rscPointLt_def] at hnlt; dsimp only at hnlt
  exact ⟨(x₀, y₀), hc₀, hx₀, hy₀, by dsimp only; omega⟩
private theorem east_of_min {r s c : ℕ} {lam : YoungDiagram} {p : ℕ × ℕ}
    (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) {x y : ℕ}
    (he : IsBoundaryEastStep lam x y) : s * p.1 + r * p.2 ≤ s * x + r * y ∧
      (0 < s → s * x + r * y = s * p.1 + r * p.2 → IsAddableCorner lam (x, y)) := by
  have hy := isBoundaryEastStep_iff.mp he
  obtain ⟨⟨qx, qy⟩, hcq, hqx, hqy, hwt⟩ := exists_corner_le_of_not_mem hmin (x := x) (y := y)
    fun hm ↦ not_lt.mpr hy.ge (mem_iff_lt_colLen.mp hm)
  dsimp only at hqx hqy hwt; refine ⟨by nlinarith, fun hs heq ↦ ?_⟩
  have hqy' : qy = lam.colLen qx := isBoundaryEastStep_iff.mp
    (isAddableCorner_iff_isBoundarySouthStep_and_eastStep.mp hcq).2
  have hyq : y ≤ qy := by rw [hy, hqy']; exact lam.colLen_anti qx x hqx
  obtain rfl : qy = y := by omega
  obtain rfl : qx = x := by nlinarith
  exact hcq
private theorem south_of_min {r s c : ℕ} {lam : YoungDiagram} {p : ℕ × ℕ}
    (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) {x y : ℕ}
    (hs : IsBoundarySouthStep lam x y) : s * p.1 + r * p.2 ≤ s * x + r * y ∧
      (0 < r → s * x + r * y = s * p.1 + r * p.2 → IsAddableCorner lam (x, y)) := by
  have hx := isBoundarySouthStep_iff.mp hs
  obtain ⟨⟨qx, qy⟩, hcq, hqx, hqy, hwt⟩ := exists_corner_le_of_not_mem hmin (x := x) (y := y)
    fun hm ↦ not_lt.mpr hx.ge (mem_iff_lt_rowLen.mp hm)
  dsimp only at hqx hqy hwt; refine ⟨by nlinarith, fun hr heq ↦ ?_⟩
  have hqx' : qx = lam.rowLen qy := ((isAddableCorner_def _ _).mp hcq).1
  have hxq : x ≤ qx := by rw [hx, hqx']; exact lam.rowLen_anti qy y hqy
  obtain rfl : qx = x := by omega
  obtain rfl : qy = y := by nlinarith
  exact hcq
/-- At any `<_{r,s,c}`-minimal addable corner `p` of `lam`, `mrscEin` vanishes at its vertex. -/
theorem mrscEin_eq_zero_of_min_addableCorner {r s c : ℕ} (hs : 0 < s) {lam : YoungDiagram}
    {p : ℕ × ℕ} (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) :
    mrscEin r s c lam (mrscVertexMap r s c p) = 0 := by
  rw [mrscEin_eq_card_edges]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨e, htgt, hE⟩ ↦ ?_⟩)
  cases e with | south _ _ _ => cases hE | east x y he =>
    have := (east_of_min hmin he).1; have ht := congrArg Prod.fst htgt
    simp only [mrscAmbientGraph_tgt, BoundaryEdge.tgtPt_east, mrscVertexMap_apply, Nat.cast_add,
      Nat.cast_one] at ht
    have : s * (x + 1) + r * y = s * p.1 + r * p.2 := by exact_mod_cast ht
    nlinarith
/-- At any `<_{r,s,c}`-minimal addable corner `p` of `lam`, `mrscSout` vanishes at its vertex. -/
theorem mrscSout_eq_zero_of_min_addableCorner {r s c : ℕ} (hr : 0 < r) {lam : YoungDiagram}
    {p : ℕ × ℕ} (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) :
    mrscSout r s c lam (mrscVertexMap r s c p) = 0 := by
  rw [mrscSout_eq_card_edges]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨e, hsrc, hS⟩ ↦ ?_⟩)
  cases e with | east _ _ _ => cases hS | south x y hs =>
    have := (south_of_min hmin hs).1; have ht := congrArg Prod.fst hsrc
    simp only [mrscAmbientGraph_src, BoundaryEdge.srcPt_south, mrscVertexMap_apply, Nat.cast_add,
      Nat.cast_one] at ht
    have : s * x + r * (y + 1) = s * p.1 + r * p.2 := by exact_mod_cast ht
    nlinarith
private theorem mrscSinBefore_eq_zero_of_min {r s c : ℕ} (hr : 0 < r) {lam : YoungDiagram}
    {p : ℕ × ℕ} (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) :
    mrscSinBefore r s c lam ((p.1 : ℤ) - (p.2 : ℤ)) (vM r s c p) = 0 := by
  rw [mrscSinBefore_def]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨j, hj_lt, htgt, hS⟩ ↦ ?_⟩)
  have hj_idx := boundaryEdgeIndex_boundaryTour lam j
  cases he : bT lam j with
  | east _ _ _ => rw [mrscTour_apply, he] at hS; cases hS
  | south x y hs =>
    rw [mrscTour_apply, he] at htgt; rw [he, boundaryEdgeIndex_south] at hj_idx
    have ht := congrArg Prod.fst htgt
    simp only [mrscAmbientGraph_tgt, BoundaryEdge.tgtPt_south, mrscVertexMap_apply] at ht
    exact hmin (x, y) ((south_of_min hmin hs).2 hr (by exact_mod_cast ht))
      (rscPointLt_iff_mrscVertexMap.mpr (Or.inr ⟨htgt, hj_idx ▸ hj_lt⟩))
private theorem mrscEoutBefore_eq_zero_of_min {r s c : ℕ} (hs : 0 < s) {lam : YoungDiagram}
    {p : ℕ × ℕ} (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) :
    mrscEoutBefore r s c lam ((p.1 : ℤ) - (p.2 : ℤ) + 1) (vM r s c p) = 0 := by
  rw [mrscEoutBefore_def]; refine Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨j, hj_lt, hsrc, hE⟩ ↦ ?_⟩)
  have hj_idx := boundaryEdgeIndex_boundaryTour lam j
  cases he : bT lam j with
  | south _ _ _ => rw [mrscTour_apply, he] at hE; cases hE
  | east x y he_step =>
    rw [mrscTour_apply, he] at hsrc; rw [he, boundaryEdgeIndex_east] at hj_idx
    have ht := congrArg Prod.fst hsrc
    simp only [mrscAmbientGraph_src, BoundaryEdge.srcPt_east, mrscVertexMap_apply] at ht
    exact hmin (x, y) ((east_of_min hmin he_step).2 hs (by exact_mod_cast ht))
      (rscPointLt_iff_mrscVertexMap.mpr (Or.inr ⟨hsrc, by omega⟩))
/-- For a `<_{r,s,c}`-minimal addable corner `p` of `lam` at `(l, [i])`, adding `p` changes
`critPlus` by $\mathrm{Sin}^{s_1 \to}(l + r + s, i) - \mathrm{Sout}^{s_2 \to}(l + r + s, i)$. -/
theorem critPlus_addCorner_sub {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddableCorner lam p)
    (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) :
    (critPlus r s c (addCorner lam p hp) : ℤ) - (critPlus r s c lam : ℤ) =
      (mrscSinAfter r s c lam ((p.1 : ℤ) - (p.2 : ℤ))
          ((mrscVertexMap r s c p).1 + (r : ℤ) + (s : ℤ), (mrscVertexMap r s c p).2) : ℤ) -
        (mrscSoutAfter r s c lam ((p.1 : ℤ) - (p.2 : ℤ) + 1)
          ((mrscVertexMap r s c p).1 + (r : ℤ) + (s : ℤ), (mrscVertexMap r s c p).2) : ℤ) := by
  classical
  obtain ⟨htgt₁, htgt₂, htgt₁', htgt₂'⟩ := mrscAddCorner_tgt r s c hp
  rw [critPlus_card, critPlus_card,
    inv_swap_sub_eq hp (mG r s c lam).tgt (mG r s c (addCorner lam p hp)).tgt
      (fun h1 h2 ↦ congrArg (vM r s c) (boundaryTour_addCorner_of_ne hp h1 h2).2.1),
    htgt₁, htgt₂, htgt₁', htgt₂']
  set l : ℤ := (vM r s c p).1; set i : ZMod c := (vM r s c p).2
  set idx₁ : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
  change (if ((l + (r : ℤ) + (s : ℤ), i) : ℤ × ZMod c) = (l + (s : ℤ), i + 1) then 1 else 0) +
    (mrscSinAfter r s c lam idx₁ (l + (r : ℤ) + (s : ℤ), i) : ℤ) +
    (mrscEinBefore r s c lam (idx₁ + 1) (l + (s : ℤ), i + 1) : ℤ) -
    (mrscEinBefore r s c lam idx₁ (l, i) : ℤ) -
    (mrscSinAfter r s c lam (idx₁ + 1) (l + (s : ℤ), i + 1) : ℤ) = _
  have hne : ((l + (r : ℤ) + (s : ℤ), i) : ℤ × ZMod c) ≠ (l + (s : ℤ), i + 1) := fun h ↦ by
    have := congrArg Prod.fst h; omega
  have hein := mrscEinBefore_add_mrscEinAfter hr hs c lam idx₁ (vM r s c p)
  rw [mrscEin_eq_zero_of_min_addableCorner hs hmin] at hein
  have hein0 : mrscEinBefore r s c lam idx₁ (l, i) = 0 := by
    rw [show (l, i) = vM r s c p from Prod.mk.eta]; omega
  have hsin_sh : mrscSinAfter r s c lam (idx₁ + 1) (l + (s : ℤ), i + 1) =
      mrscSoutAfter r s c lam (idx₁ + 1) (l + (r : ℤ) + (s : ℤ), i) := by
    rw [← mrscSinAfter_sub_south, show l + (r : ℤ) + (s : ℤ) - (r : ℤ) = l + (s : ℤ) by ring]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mrscEinBefore_add_east,
    show (l, i) = vM r s c p from Prod.mk.eta, mrscEoutBefore_eq_zero_of_min hs hmin,
    ← show (l, i) = vM r s c p from Prod.mk.eta, hein0, hsin_sh]; ring
/-- For a `<_{r,s,c}`-minimal addable corner `p` of `lam` at `(l, [i])`, adding `p` changes
`critMinus` by
$\mathrm{Sin}(l, i) - 1 + (\mathrm{Sin}^{\to s_1} - \mathrm{Sout}^{\to s_2})(l + r + s, i)$. -/
theorem critMinus_addCorner_sub {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddableCorner lam p)
    (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) :
    (critMinus r s c (addCorner lam p hp) : ℤ) - (critMinus r s c lam : ℤ) =
      (mrscSin r s c lam (mrscVertexMap r s c p) : ℤ) - 1 +
        ((mrscSinBefore r s c lam ((p.1 : ℤ) - (p.2 : ℤ))
            ((mrscVertexMap r s c p).1 + (r : ℤ) + (s : ℤ), (mrscVertexMap r s c p).2) : ℤ) -
          (mrscSoutBefore r s c lam ((p.1 : ℤ) - (p.2 : ℤ) + 1)
            ((mrscVertexMap r s c p).1 + (r : ℤ) + (s : ℤ), (mrscVertexMap r s c p).2) : ℤ)) := by
  classical
  obtain ⟨⟨_, _, ht₁, _⟩, _⟩ := boundaryTour_addCorner_steps hp
  obtain ⟨hsrc₁, hsrc₂, hsrc₁', hsrc₂'⟩ := mrscAddCorner_src r s c hp
  rw [critMinus_card, critMinus_card,
    inv_swap_sub_eq hp (mG r s c lam).src (mG r s c (addCorner lam p hp)).src
      (fun h1 h2 ↦ congrArg (vM r s c) (boundaryTour_addCorner_of_ne hp h1 h2).1),
    hsrc₁, hsrc₂, hsrc₁', hsrc₂']
  set l : ℤ := (vM r s c p).1; set i : ZMod c := (vM r s c p).2
  set idx₁ : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
  change (if ((l + (r : ℤ), i - 1) : ℤ × ZMod c) = (l + (r : ℤ) + (s : ℤ), i) then 1 else 0) +
    (mrscSoutAfter r s c lam idx₁ (l + (r : ℤ), i - 1) : ℤ) +
    (mrscEoutBefore r s c lam (idx₁ + 1) (l + (r : ℤ) + (s : ℤ), i) : ℤ) -
    (mrscEoutBefore r s c lam idx₁ (l + (r : ℤ), i - 1) : ℤ) -
    (mrscSoutAfter r s c lam (idx₁ + 1) (l, i) : ℤ) = _
  have hne : ((l + (r : ℤ), i - 1) : ℤ × ZMod c) ≠ (l + (r : ℤ) + (s : ℤ), i) := fun h ↦ by
    have := congrArg Prod.fst h; omega
  have hsout_sh : mrscSoutAfter r s c lam idx₁ (l + (r : ℤ), i - 1) =
      mrscSinAfter r s c lam idx₁ (vM r s c p) := by
    rw [← Prod.mk.eta (p := vM r s c p), ← mrscSinAfter_sub_south, add_sub_cancel_right,
      sub_add_cancel]
  have heout_sh : mrscEoutBefore r s c lam idx₁ (l + (r : ℤ), i - 1) =
      mrscEinBefore r s c lam idx₁ (l + (r : ℤ) + (s : ℤ), i) := by
    rw [← mrscEinBefore_add_east, sub_add_cancel]
  have hsout := mrscSoutBefore_add_mrscSoutAfter hr hs c lam (idx₁ + 1) (vM r s c p)
  rw [mrscSout_eq_zero_of_min_addableCorner hr hmin] at hsout
  have hsout0 : mrscSoutAfter r s c lam (idx₁ + 1) (l, i) = 0 := by
    rw [show (l, i) = vM r s c p from Prod.mk.eta]; omega
  have hsin_li := mrscSinBefore_add_mrscSinAfter hr hs c lam idx₁ (vM r s c p)
  have htgt_idx₁ : (mG r s c lam).tgt (mT r s c lam idx₁) = vM r s c p ∧
      (mG r s c lam).dir (mT r s c lam idx₁) = .south := by
    rw [mrscTour_apply, ht₁]; exact ⟨rfl, rfl⟩
  rw [mrscSinBefore_eq_zero_of_min hr hmin,
    ite_eq_left_iff.mpr fun h ↦ absurd htgt_idx₁ h] at hsin_li
  have := mrscEinBefore_add_mrscSinBefore_eq hr hs c lam idx₁ (l + (r : ℤ) + (s : ℤ), i)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hsout_sh, heout_sh, hsout0]; omega
/-- For a `<_{r,s,c}`-minimal addable corner `p` of `lam` at `(l, [i])`, adding `p` changes
`critPlus + critMinus` by $\mathrm{Sin}(l, i) - 1 + (\mathrm{Sin} - \mathrm{Sout})(l + r + s, i)$.
-/
theorem critPlus_add_critMinus_addCorner_sub {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam : YoungDiagram} {p : ℕ × ℕ} (hp : IsAddableCorner lam p)
    (hmin : ∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) :
    ((critPlus r s c (addCorner lam p hp) + critMinus r s c (addCorner lam p hp) : ℕ) : ℤ) -
        ((critPlus r s c lam + critMinus r s c lam : ℕ) : ℤ) =
      (mrscSin r s c lam (mrscVertexMap r s c p) : ℤ) - 1 +
        ((mrscSin r s c lam
            ((mrscVertexMap r s c p).1 + (r : ℤ) + (s : ℤ), (mrscVertexMap r s c p).2) : ℤ) -
          (mrscSout r s c lam
            ((mrscVertexMap r s c p).1 + (r : ℤ) + (s : ℤ), (mrscVertexMap r s c p).2) : ℤ)) := by
  have hplus := critPlus_addCorner_sub hr hs hp hmin
  have hminus := critMinus_addCorner_sub hr hs hp hmin
  set u₂ : ℤ × ZMod c := ((vM r s c p).1 + (r : ℤ) + (s : ℤ), (vM r s c p).2)
  set idx₁ : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
  have hsin_tot := mrscSinBefore_add_mrscSinAfter hr hs c lam idx₁ u₂
  have hsout_tot := mrscSoutBefore_add_mrscSoutAfter hr hs c lam (idx₁ + 1) u₂
  rw [ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ by
    rw [mrscTour_apply, (mrscAddCorner_tgt r s c hp).1] at h
    have := congrArg Prod.fst h; dsimp only [u₂] at this; omega] at hsin_tot
  rw [ite_eq_right_iff.mpr fun ⟨h, _⟩ ↦ by
    rw [mrscTour_apply, (mrscAddCorner_src r s c hp).2.1] at h
    have := congrArg Prod.fst h; dsimp only [u₂] at this; omega] at hsout_tot
  push_cast at *; linarith
/-- Minimal-corner witness and `critPlus + critMinus` difference along an `IsRscSucc` step. -/
theorem IsRscSucc.exists_critPlus_add_critMinus_sub {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    {lam μ : YoungDiagram} (h : IsRscSucc r s c lam μ) :
    ∃ p, ∃ hp : IsAddableCorner lam p, (∀ q, IsAddableCorner lam q → ¬ rscPointLt r s c q p) ∧
      μ = addCorner lam p hp ∧
      ((critPlus r s c μ + critMinus r s c μ : ℕ) : ℤ) -
          ((critPlus r s c lam + critMinus r s c lam : ℕ) : ℤ) =
        (mrscSin r s c lam (mrscVertexMap r s c p) : ℤ) - 1 +
          ((mrscSin r s c lam
              ((mrscVertexMap r s c p).1 + (r : ℤ) + (s : ℤ), (mrscVertexMap r s c p).2) : ℤ) -
            (mrscSout r s c lam
              ((mrscVertexMap r s c p).1 + (r : ℤ) + (s : ℤ), (mrscVertexMap r s c p).2) : ℤ)) := by
  obtain ⟨p, hp, hmin, rfl⟩ := (isRscSucc_def r s c lam μ).mp h
  exact ⟨p, hp, hmin, rfl, critPlus_add_critMinus_addCorner_sub hr hs hp hmin⟩

end Papers.arxiv_2208_09310
end
