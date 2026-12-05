module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10100.ChordCut

import PaperLib.Geometry.Convex.HausdorffSymmDiff
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Competitor Closed Half-Plane Cuts of Planar Convex Bodies

Admissibility, boundary partition, perimeter reduction, boundary-distance integral monotonicity, and
area reduction identities for the closed half-plane cut
`S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` of a planar convex body `S` along a non-flat boundary
chord `[w₁, w₂]` (`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `isCompact_chordHalfPlaneCut`, `convex_chordHalfPlaneCut`,
  `nonempty_interior_chordHalfPlaneCut`, `dimH_chordHalfPlaneCut`
- `frontier_chordHalfPlaneCut`, `euclideanHausdorffMeasure_one_segment`,
  `euclideanHausdorffMeasure_one_frontier_chordCut`,
  `toReal_euclideanHausdorffMeasure_one_frontier_sub`
- `setIntegral_infDist_frontier_rpow_chordCut_le`, `volume_real_sub_chordHalfPlaneCut`

## Source correspondence

- Section 4 (competitor domain geometry for Lemma , `\eqref{comp}`–`\eqref{De}`,
  lines 1023–1040, and Lemma , `\eqref{De2}`–`\eqref{Da2}`, lines 1106–1127)

## Formalization Notes

None.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2201_10100

open Convex

/-! ### 3. Competitor Closed Half-Plane Cut Decomposition -/

section HalfPlaneCut

private lemma interior_nonneg_inner_eq_pos_inner (w₁ : EuclideanSpace ℝ (Fin 2))
    {n : EuclideanSpace ℝ (Fin 2)} (hn : ‖n‖ = 1) :
    interior {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ ⟪x - w₁, n⟫} =
      {x : EuclideanSpace ℝ (Fin 2) | 0 < ⟪x - w₁, n⟫} := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ ⟪x - w₁, n⟫ :=
    (continuous_id.sub continuous_const).inner continuous_const
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (fun _ (h : 0 < _) ↦ show 0 ≤ _ from h.le) (isOpen_lt continuous_const hcont))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hy_ball : x - (δ / 2) • n ∈ ball x δ := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), hn, mul_one]; linarith
  have hy_ge : 0 ≤ ⟪(x - (δ / 2) • n) - w₁, n⟫ := interior_subset (hδ_ball hy_ball)
  have hy_eq : ⟪(x - (δ / 2) • n) - w₁, n⟫ = ⟪x - w₁, n⟫ - δ / 2 := by
    rw [sub_right_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring
  change 0 < ⟪x - w₁, n⟫; linarith

private lemma isCompact_segment_real (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (segment ℝ w₁ w₂) := by
  rw [segment_eq_image ℝ w₁ w₂]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

/-- For any compact planar set `S`, the closed half-plane cut
`S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` is compact. -/
theorem isCompact_chordHalfPlaneCut {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_comp : IsCompact S)
    (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}) :=
  hS_comp.inter_right
    (isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const))

/-- For any convex planar set `S`, the closed half-plane cut
`S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` is convex. -/
theorem convex_chordHalfPlaneCut {S : Set (EuclideanSpace ℝ (Fin 2))} (hS_conv : Convex ℝ S)
    (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}) := by
  rintro x ⟨hxS, hx_ge : 0 ≤ _⟩ y ⟨hyS, hy_ge : 0 ≤ _⟩ a b ha hb hab
  refine ⟨hS_conv hxS hyS ha hb hab, show 0 ≤ _ from ?_⟩
  have hsub : a • x + b • y - w₁ = a • (x - w₁) + b • (y - w₁) := by
    calc a • x + b • y - w₁ = a • x + b • y - (a + b) • w₁ := by rw [hab, one_smul]
      _ = a • (x - w₁) + b • (y - w₁) := by module
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]; positivity

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the closed half-plane cut
`S⁺ = S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` has nonempty interior. -/
theorem nonempty_interior_chordHalfPlaneCut {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    (interior (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫})).Nonempty := by
  obtain ⟨⟨x₁, hx₁_int, hx₁_pos⟩, -⟩ :=
    exists_mem_interior_pos_and_neg hS_comp hS_conv hw₁ hw₂ hw hcut
  refine ⟨x₁, ?_⟩
  rw [interior_inter,
    interior_nonneg_inner_eq_pos_inner w₁ (norm_perpUnit (sub_ne_zero.mpr hw.symm))]
  exact ⟨hx₁_int, hx₁_pos⟩

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the closed half-plane cut
`S⁺ = S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` has Hausdorff dimension `2`. -/
theorem dimH_chordHalfPlaneCut {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    dimH (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}) = 2 := by
  simpa [finrank_euclideanSpace_fin] using
    (nonempty_interior_iff_dimH_eq_finrank (convex_chordHalfPlaneCut hS_conv w₁ w₂)).mp
      (nonempty_interior_chordHalfPlaneCut hS_comp hS_conv hw₁ hw₂ hw hcut)

/-- The surviving open-half-plane arc `frontier S ∩ {x | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` is
disjoint from the chord `segment ℝ w₁ w₂` (including both endpoints `w₁, w₂`). -/
theorem disjoint_frontier_inter_pos_segment (S : Set (EuclideanSpace ℝ (Fin 2)))
    (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    Disjoint (frontier S ∩ {x | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}) (segment ℝ w₁ w₂) :=
  Set.disjoint_left.mpr fun _ hx hseg ↦
    hx.2.ne' (inner_sub_perpUnit_eq_zero_of_mem_segment w₁ w₂ hseg)

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the boundary of the closed half-plane cut
`S⁺ = S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` decomposes into the surviving open-half-plane
boundary arc `frontier S ∩ {x | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` and the chord
`segment ℝ w₁ w₂`. -/
theorem frontier_chordHalfPlaneCut {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    frontier (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}) =
      (frontier S ∩ {x | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}) ∪ segment ℝ w₁ w₂ := by
  set n : EuclideanSpace ℝ (Fin 2) := perpUnit (w₂ - w₁)
  have hn : ‖n‖ = 1 := norm_perpUnit (sub_ne_zero.mpr hw.symm)
  have hclosed : IsClosed (S ∩ {x | 0 ≤ ⟪x - w₁, n⟫}) :=
    (isCompact_chordHalfPlaneCut hS_comp w₁ w₂).isClosed
  have hint_eq : interior (S ∩ {x | 0 ≤ ⟪x - w₁, n⟫}) = interior S ∩ {x | 0 < ⟪x - w₁, n⟫} := by
    rw [interior_inter, interior_nonneg_inner_eq_pos_inner w₁ hn]
  have hseg_eq : S ∩ {x | ⟪x - w₁, n⟫ = 0} = segment ℝ w₁ w₂ :=
    inter_inner_perpUnit_eq_zero_eq_segment hS_comp hS_conv hw₁ hw₂ hw hcut
  ext x; rw [frontier, hclosed.closure_eq, hint_eq]
  simp only [mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨⟨hxS, hx_ge⟩, hnot_int⟩
    rcases lt_or_eq_of_le hx_ge with hx_pos | hx_zero
    · exact Or.inl ⟨⟨subset_closure hxS, fun hx_int ↦ hnot_int ⟨hx_int, hx_pos⟩⟩, hx_pos⟩
    · exact Or.inr (hseg_eq ▸ ⟨hxS, hx_zero.symm⟩)
  · rintro (⟨⟨hx_cl, hx_nint⟩, hx_pos⟩ | hx_seg)
    · exact ⟨⟨hS_comp.isClosed.closure_eq ▸ hx_cl, hx_pos.le⟩, fun h ↦ hx_nint h.1⟩
    · rw [← hseg_eq] at hx_seg
      exact ⟨⟨hx_seg.1, hx_seg.2.ge⟩, fun h ↦ lt_irrefl (0 : ℝ) (hx_seg.2 ▸ h.2)⟩

/-- The `1`-dimensional Euclidean Hausdorff measure of `segment ℝ w₁ w₂` in `ℝ²` equals the
Euclidean chord length `ENNReal.ofReal ‖w₂ - w₁‖`. -/
theorem euclideanHausdorffMeasure_one_segment (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    μHE[1] (segment ℝ w₁ w₂) = ENNReal.ofReal ‖w₂ - w₁‖ := by
  rw [MeasureTheory.Measure.euclideanHausdorffMeasure_one, hausdorffMeasure_segment, edist_dist,
    dist_comm, dist_eq_norm]

/-- Under `¬ segment ℝ w₁ w₂ ⊆ frontier S`, the `1`-dimensional Euclidean Hausdorff measure of
`frontier (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫})` equals the measure of the surviving upper
boundary arc plus the chord length `ENNReal.ofReal ‖w₂ - w₁‖`. -/
theorem euclideanHausdorffMeasure_one_frontier_chordCut {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) :
    μHE[1] (frontier (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫})) =
      μHE[1] (frontier S ∩ {x | 0 < ⟪x - w₁, perpUnit (w₂ - w₁)⟫}) +
        ENNReal.ofReal ‖w₂ - w₁‖ := by
  rw [frontier_chordHalfPlaneCut hS_comp hS_conv hw₁ hw₂ hw hcut,
    measure_union (disjoint_frontier_inter_pos_segment S w₁ w₂)
      (isCompact_segment_real w₁ w₂).isClosed.measurableSet,
    euclideanHausdorffMeasure_one_segment]

/-- Every compact convex subset `S ⊆ ℝ²` with `dimH S = 2` has finite `1`-dimensional Euclidean
Hausdorff boundary measure `μHE[1] (frontier S) < ⊤`. -/
theorem euclideanHausdorffMeasure_one_frontier_lt_top {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) (hS_dim : dimH S = 2) :
    μHE[1] (frontier S) < ⊤ := by
  have hint : (interior S).Nonempty := (nonempty_interior_iff_dimH_eq_finrank hS_conv).mpr
    (by simpa [finrank_euclideanSpace_fin] using hS_dim)
  have hfr_eq : frontier S = frontier (interior S) := by
    rw [frontier, frontier, hS_conv.closure_interior_eq_closure_of_nonempty_interior hint,
      interior_interior]
  rw [hfr_eq]
  simpa [finrank_euclideanSpace_fin] using
    hS_conv.interior.euclideanHausdorffMeasure_frontier_lt_top_of_isOpen isOpen_interior
      (hS_comp.isBounded.subset interior_subset)

/-- **Real perimeter difference identity** for a planar half-plane chord cut: when
`μHE[1] (frontier S) < ⊤` and `¬ segment ℝ w₁ w₂ ⊆ frontier S`, cutting `S` to
`S⁺ = S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` reduces perimeter by the length of the removed
closed-half-plane boundary arc `frontier S ∩ {x | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ ≤ 0}` minus the
chord length `‖w₂ - w₁‖`. -/
theorem toReal_euclideanHausdorffMeasure_one_frontier_sub {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {w₁ w₂ : EuclideanSpace ℝ (Fin 2)}
    (hw₁ : w₁ ∈ frontier S) (hw₂ : w₂ ∈ frontier S) (hw : w₁ ≠ w₂)
    (hcut : ¬ segment ℝ w₁ w₂ ⊆ frontier S) (hperim : μHE[1] (frontier S) < ⊤) :
    (μHE[1] (frontier S)).toReal -
        (μHE[1] (frontier (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}))).toReal =
      (μHE[1] (frontier S ∩ {x | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ ≤ 0})).toReal - ‖w₂ - w₁‖ := by
  set n : EuclideanSpace ℝ (Fin 2) := perpUnit (w₂ - w₁)
  set Fpos : Set (EuclideanSpace ℝ (Fin 2)) := frontier S ∩ {x | 0 < ⟪x - w₁, n⟫}
  set Fneg : Set (EuclideanSpace ℝ (Fin 2)) := frontier S ∩ {x | ⟪x - w₁, n⟫ ≤ 0}
  have hpart : frontier S = Fpos ∪ Fneg := by
    ext x; simp only [Fpos, Fneg, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ (lt_or_ge 0 ⟪x - w₁, n⟫).imp (⟨hx, ·⟩) (⟨hx, ·⟩),
      fun hx ↦ hx.elim And.left And.left⟩
  have hdisj : Disjoint Fpos Fneg := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
    not_lt_of_ge (show ⟪z - w₁, n⟫ ≤ 0 from hz₂.2) (show 0 < ⟪z - w₁, n⟫ from hz₁.2)
  have hmeas_neg : MeasurableSet Fneg := (isClosed_frontier.inter
    (isClosed_le ((continuous_id.sub continuous_const).inner continuous_const)
      continuous_const)).measurableSet
  have hFpos_fin : μHE[1] Fpos ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hperim).ne
  have hFneg_fin : μHE[1] Fneg ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt hperim).ne
  rw [hpart, measure_union hdisj hmeas_neg,
    euclideanHausdorffMeasure_one_frontier_chordCut hS_comp hS_conv hw₁ hw₂ hw hcut,
    ENNReal.toReal_add hFpos_fin hFneg_fin, ENNReal.toReal_add hFpos_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (norm_nonneg _)]
  ring

/-- Cutting any compact planar set `S` to `S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` decreases
the `p`-th power boundary-distance integral for every `p ≥ 0`. -/
theorem setIntegral_infDist_frontier_rpow_chordCut_le {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) {p : ℝ} (hp : 0 ≤ p) :
    ∫ x in S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫},
        infDist x (frontier (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫})) ^ p ≤
      ∫ x in S, infDist x (frontier S) ^ p := by
  have hhalf : {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫} =
      {x : EuclideanSpace ℝ (Fin 2) |
        ⟪w₁, perpUnit (w₂ - w₁)⟫ ≤ ⟪x, perpUnit (w₂ - w₁)⟫} := by
    ext x; simp only [mem_ofPred_eq, inner_sub_left, sub_nonneg]
  rw [hhalf]
  exact setIntegral_infDist_frontier_rpow_inter_halfSpace_le hS_comp (perpUnit (w₂ - w₁))
    ⟪w₁, perpUnit (w₂ - w₁)⟫ hp

/-- Real area reduction identity under a planar half-plane chord cut of a compact set `S`: the
area lost when replacing `S` by `S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}` equals the area of
the excised open-half-plane cap `{x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0}` (where `volume`
coincides with `μHE[2]` on `EuclideanSpace ℝ (Fin 2)`). -/
theorem volume_real_sub_chordHalfPlaneCut {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_comp : IsCompact S) (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    volume.real S - volume.real (S ∩ {x | 0 ≤ ⟪x - w₁, perpUnit (w₂ - w₁)⟫}) =
      volume.real {x ∈ S | ⟪x - w₁, perpUnit (w₂ - w₁)⟫ < 0} := by
  set n : EuclideanSpace ℝ (Fin 2) := perpUnit (w₂ - w₁)
  set Spos : Set (EuclideanSpace ℝ (Fin 2)) := S ∩ {x | 0 ≤ ⟪x - w₁, n⟫}
  set Sneg : Set (EuclideanSpace ℝ (Fin 2)) := S ∩ {x | ⟪x - w₁, n⟫ < 0}
  have hSneg_eq : {x ∈ S | ⟪x - w₁, n⟫ < 0} = Sneg := rfl
  rw [hSneg_eq]
  have hpart : S = Spos ∪ Sneg := by
    ext x; simp only [Spos, Sneg, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hx ↦ (le_or_gt 0 ⟪x - w₁, n⟫).imp (⟨hx, ·⟩) (⟨hx, ·⟩),
      fun hx ↦ hx.elim And.left And.left⟩
  have hdisj : Disjoint Spos Sneg := Set.disjoint_left.mpr fun z hz₁ hz₂ ↦
    not_lt_of_ge (show 0 ≤ ⟪z - w₁, n⟫ from hz₁.2) (show ⟪z - w₁, n⟫ < 0 from hz₂.2)
  have hmeas_neg : MeasurableSet Sneg := hS_comp.isClosed.measurableSet.inter
    (isOpen_lt ((continuous_id.sub continuous_const).inner continuous_const)
      continuous_const).measurableSet
  have hSpos_fin : volume Spos ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hS_comp.measure_lt_top).ne
  have hSneg_fin : volume Sneg ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt hS_comp.measure_lt_top).ne
  have hvol : volume.real S = volume.real Spos + volume.real Sneg := by
    rw [hpart, measureReal_union hdisj hmeas_neg hSpos_fin hSneg_fin]
  linarith

end HalfPlaneCut

end Papers.arxiv_2201_10100
