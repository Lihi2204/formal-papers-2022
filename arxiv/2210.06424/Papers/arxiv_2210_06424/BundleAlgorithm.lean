module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Computing Persistence
   Diagram Bundles", arXiv:2210.06424 (arXiv:2210.06424v2), https://arxiv.org/abs/2210.06424.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06424.AppendixLineSegments

/-!
# End-to-End Piecewise-Linear Persistence Diagram Bundle Algorithm and Witnesses

This module formalizes the three-stage algorithm for computing piecewise-linear persistence diagram
bundles from Section 3 of Abigail Hickok, *Computing Persistence Diagram Bundles*
(`arXiv:2210.06424v2`), together with unconditional non-degenerate joint-hypothesis witnesses on a
two-triangle triangulated square, under standard Lean axioms.

## Main declarations

* **Genericity assumptions and chord uniqueness** (`sec:2D`):
  `Papers.arxiv_2210_06424.IsVertexGeneric`,
  `Papers.arxiv_2210_06424.simplexEqualValueLocus_of_isVertexGeneric`,
  `Papers.arxiv_2210_06424.step1Dict3_eq_empty_of_isVertexGeneric`,
  `Papers.arxiv_2210_06424.HasDisjointChordEndpoints`, and
  `Papers.arxiv_2210_06424.hasDisjointChordEndpoints_unique_pair`.
* **Step 1 — Edge-restriction vineyards** (`sec:findpolygons`):
  `Papers.arxiv_2210_06424.edgeRestrictionFiltration`,
  `Papers.arxiv_2210_06424.edgeRestrictionFiltration_eq_val_realizationLineMap`, and
  `Papers.arxiv_2210_06424.edgeRestriction_crossing_eq_edgeZeroPoint`.
* **Step 2 — Dual-graph walk vineyard $RU$ propagation and polygon merging** (`sec:simplexpairs`):
  `Papers.arxiv_2210_06424.pairsFromR`,
  `Papers.arxiv_2210_06424.unpairedFromR`,
  `Papers.arxiv_2210_06424.CellRUState`,
  `Papers.arxiv_2210_06424.CellRUState.ValidForPoint`,
  `Papers.arxiv_2210_06424.initCellRUState`,
  `Papers.arxiv_2210_06424.stepCellSingleSwap`,
  `Papers.arxiv_2210_06424.stepCellMultiSwap`,
  `Papers.arxiv_2210_06424.runDualWalk`,
  `Papers.arxiv_2210_06424.runDualWalk_valid`, and
  `Papers.arxiv_2210_06424.mergedRegion_templateDiagramSet_eq`.
* **Step 3 — Point-location bundle query and end-to-end correctness** (`sec:query`):
  `Papers.arxiv_2210_06424.PDBundleAtlas`,
  `Papers.arxiv_2210_06424.canonicalPDBundleAtlas`,
  `Papers.arxiv_2210_06424.queryPDBundleMultiset`,
  `Papers.arxiv_2210_06424.queryPDBundleOffDiagonal`,
  `Papers.arxiv_2210_06424.queryPDBundleSet`, and
  `Papers.arxiv_2210_06424.queryPDBundle_correct`.
* **Unconditional non-degenerate witnesses**:
  `Papers.arxiv_2210_06424.triangulatedSquare`,
  `Papers.arxiv_2210_06424.genericSquareFiltration`,
  `Papers.arxiv_2210_06424.exists_generic_pdBundle_witness`,
  `Papers.arxiv_2210_06424.interiorEdgeSquareFiltration`, and
  `Papers.arxiv_2210_06424.exists_interiorEdge_multiSwap_witness`.

## Source correspondence

* `arXiv:2210.06424v2`, `computing.tex` L1–16: three-part overview of the
  piecewise-linear PD bundle algorithm.
* `arXiv:2210.06424v2`, `computing.tex` L46–52: genericity assumptions (1) and
  (2), non-vertex chord dichotomy, and unique unordered simplex pair per chord.
* `arXiv:2210.06424v2`, `computing.tex` L58–103: $1$-skeleton edge
  restriction to $1$-parameter vineyards and exact crossing-point correspondence.
* `arXiv:2210.06424v2`, `computing.tex` L104–119: dual-graph walk
  initialization and single/multi-transposition vineyard $RU$ updates, plus polygon merging when
  `(birth, death)` simplex pairs do not change.
* `arXiv:2210.06424v2`, `computing.tex` L120–126: point-location template
  evaluation and exact recovery of every fiber persistence diagram and bundle total space.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_06424

open Set

/-! ### Section 3.1: Genericity assumptions (1) and (2) and chord uniqueness -/

section Genericity

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- **Genericity Assumption (1)** (`computing.tex` L48): for all distinct simplices `σ, τ ∈ K` and
all vertices `v` of `B`, `F.val σ (B.vertex v) ≠ F.val τ (B.vertex v)`. -/
def IsVertexGeneric (K : PreAbstractSimplicialComplex V) (B : AbstractSimplicialComplex W)
    (F : PLFiberedFiltration K B) : Prop :=
  ∀ ⦃σ τ : Finset V⦄, σ ∈ K → τ ∈ K → σ ≠ τ →
    ∀ v : W, F.val σ (B.vertex v) ≠ F.val τ (B.vertex v)

theorem isVertexGeneric_def (K : PreAbstractSimplicialComplex V) (B : AbstractSimplicialComplex W)
    (F : PLFiberedFiltration K B) :
    IsVertexGeneric K B F =
      ∀ ⦃σ τ : Finset V⦄, σ ∈ K → τ ∈ K → σ ≠ τ →
        ∀ v : W, F.val σ (B.vertex v) ≠ F.val τ (B.vertex v) := by rfl

/-- Helper constructing `IsTriangleChord` from interior points of two distinct edges of `Δ`. -/
theorem isTriangleChord_of_mem_faceInterior_edges {Δ : Finset W} (hΔ : Δ ∈ B) (hcard : Δ.card = 3)
    {e₁ e₂ : Finset W} (he₁ : e₁ ∈ Δ.powersetCard 2) (he₂ : e₂ ∈ Δ.powersetCard 2)
    (hne : e₁ ≠ e₂) {x y : B.Realization} (hx : x ∈ faceInterior B e₁)
    (hy : y ∈ faceInterior B e₂) : IsTriangleChord B Δ x y := by
  have he₁_sub := (Finset.mem_powersetCard.mp he₁).1
  have he₁_card := (Finset.mem_powersetCard.mp he₁).2
  have he₂_sub := (Finset.mem_powersetCard.mp he₂).1
  have he₂_card := (Finset.mem_powersetCard.mp he₂).2
  have hx_supp : x.1.support = e₁ := mem_faceInterior_iff.mp hx
  have hy_supp : y.1.support = e₂ := mem_faceInterior_iff.mp hy
  have hxy : x ≠ y := fun hEq ↦ hne (hx_supp.symm.trans ((congrArg (fun p : B.Realization ↦
    p.1.support) hEq).trans hy_supp))
  have hx_bdry : x ∈ faceBoundary B Δ := mem_faceBoundary_iff.mpr
    (hx_supp ▸ Finset.ssubset_iff_subset_ne.mpr
      ⟨he₁_sub, fun hEq ↦ by rw [hEq] at he₁_card; omega⟩)
  have hy_bdry : y ∈ faceBoundary B Δ := mem_faceBoundary_iff.mpr
    (hy_supp ▸ Finset.ssubset_iff_subset_ne.mpr
      ⟨he₂_sub, fun hEq ↦ by rw [hEq] at he₂_card; omega⟩)
  rw [isTriangleChord_def]
  refine ⟨hΔ, hcard, hxy, hx_bdry, hy_bdry, fun e he ⟨hxe, hye⟩ ↦ hne ?_⟩
  have he_card := (Finset.mem_powersetCard.mp he).2
  have h1 : e₁ = e := Finset.eq_of_subset_of_card_le
    (hx_supp ▸ mem_faceRealization_iff.mp hxe) (by rw [he_card, he₁_card])
  have h2 : e₂ = e := Finset.eq_of_subset_of_card_le
    (hy_supp ▸ mem_faceRealization_iff.mp hye) (by rw [he_card, he₂_card])
  exact h1.trans h2.symm

/-- **Genericity Assumption (1) Consequence** (`computing.tex` L48–49): under `IsVertexGeneric`,
for every triangle `Δ ∈ B` (`Δ.card = 3`) and distinct simplices `σ, τ ∈ K`, the intersection
`simplexEqualValueLocus F σ τ Δ` is either empty or an interior chord (`IsTriangleChord`) between
open-interior points of two distinct edges of `Δ` (neither endpoint being a vertex of `B`). -/
theorem simplexEqualValueLocus_of_isVertexGeneric {F : PLFiberedFiltration K B}
    (hgen : IsVertexGeneric K B F) {σ τ : Finset V} (hσ : σ ∈ K) (hτ : τ ∈ K) (hστ : σ ≠ τ)
    {Δ : Finset W} (hΔ : Δ ∈ B) (hcard : Δ.card = 3) :
    simplexEqualValueLocus F σ τ Δ = ∅ ∨
      ∃ e₁ ∈ Δ.powersetCard 2, ∃ e₂ ∈ Δ.powersetCard 2, e₁ ≠ e₂ ∧
        ∃ x ∈ faceInterior B e₁, ∃ y ∈ faceInterior B e₂,
          IsTriangleChord B Δ x y ∧
          (∀ v : W, x ≠ B.vertex v) ∧ (∀ v : W, y ≠ B.vertex v) ∧
          simplexEqualValueLocus F σ τ Δ = realizationSegment B x y := by
  have hh := F.isSimplicialPiecewiseLinear_sub hσ hτ
  have hne : ∀ v ∈ Δ, (fun p ↦ F.val σ p - F.val τ p) (B.vertex v) ≠ 0 :=
    fun v _ ↦ sub_ne_zero.mpr (hgen hσ hτ hστ v)
  rcases simplexZeroLocus_triangle_of_vertex_ne_zero hh hΔ hcard hne with hemp |
    ⟨e₁, he₁, e₂, he₂, hne_e, x, hx, y, hy, _, hxv, hyv, hseg⟩
  · exact Or.inl ((simplexEqualValueLocus_eq_simplexZeroLocus F σ τ Δ).trans hemp)
  · exact Or.inr ⟨e₁, he₁, e₂, he₂, hne_e, x, hx, y, hy,
      isTriangleChord_of_mem_faceInterior_edges hΔ hcard he₁ he₂ hne_e hx hy,
      hxv, hyv, (simplexEqualValueLocus_eq_simplexZeroLocus F σ τ Δ).trans hseg⟩

/-- Under `IsVertexGeneric`, isolated single-vertex detections in a triangle never occur, so
`step1Dict3` is empty at every point `v` of every triangle `Δ ∈ B`. -/
theorem step1Dict3_eq_empty_of_isVertexGeneric {n : ℕ} (idx₀ : SimplexIndexing K n)
    {F : PLFiberedFiltration K B} (hgen : IsVertexGeneric K B F) {Δ : Finset W}
    (hΔ : Δ ∈ B) (hcard : Δ.card = 3) (v : B.Realization) :
    step1Dict3 K idx₀ F Δ v = ∅ := by
  classical
  rw [step1Dict3_def]
  ext ⟨σ, τ⟩
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hsing
  have hv_in : v ∈ step1Dict1 K idx₀ F Δ σ τ := hsing ▸ mem_singleton v
  rw [step1Dict1_def, mem_ofPred_eq] at hv_in
  obtain ⟨e₁, he₁_pow, hv_det⟩ := hv_in
  rw [isVertexDetectedAlongEdge_def] at hv_det
  have hστ : σ.1 ≠ τ.1 :=
    fun hEq ↦ hv_det.2.2.2.choose_spec.2.choose_spec.2.ne (Subtype.ext hEq)
  rcases simplexEqualValueLocus_of_isVertexGeneric hgen σ.2 τ.2 hστ hΔ hcard with hemp |
    ⟨_, _, _, _, _, x, _, y, _, hc, _, _, hseg⟩
  · have hv_Δ : v ∈ simplexEqualValueLocus F σ.1 τ.1 Δ :=
      mem_simplexEqualValueLocus_iff.mpr ⟨(mem_simplexEqualValueLocus_iff.mp hv_det.2.2.1).1,
        faceRealization_mono (Finset.mem_powersetCard.mp he₁_pow).1
          (mem_simplexEqualValueLocus_iff.mp hv_det.2.2.1).2⟩
    rw [hemp] at hv_Δ; exact hv_Δ
  · have hswap_chord : SwapsAlongChord K idx₀ F Δ x y σ τ :=
      (swapsAlongChord_iff_simplexEqualValueLocus_eq hc).mpr hseg
    have hdet_seg := (swapsAlongChord_iff_isSegmentDetectedInTriangleFor hc).mp hswap_chord
    rw [isSegmentDetectedInTriangleFor_def] at hdet_seg
    have hx_in : x ∈ step1Dict1 K idx₀ F Δ σ τ := by
      rw [step1Dict1_def, mem_ofPred_eq]; exact hdet_seg.2.1
    have hy_in : y ∈ step1Dict1 K idx₀ F Δ σ τ := by
      rw [step1Dict1_def, mem_ofPred_eq]; exact hdet_seg.2.2
    rw [hsing, mem_singleton_iff] at hx_in hy_in
    exact hc.ne (hx_in.trans hy_in.symm)

/-- **Genericity Assumption (2)** (`computing.tex` L50–51): for any two distinct unordered pairs of
distinct simplices in `K` and any triangle `Δ ∈ B`, their equal-value slices in `Δ` share no
endpoints on `faceBoundary B Δ`. -/
def HasDisjointChordEndpoints (K : PreAbstractSimplicialComplex V)
    (B : AbstractSimplicialComplex W) (F : PLFiberedFiltration K B) : Prop :=
  ∀ ⦃Δ : Finset W⦄, Δ ∈ B → Δ.card = 3 →
    ∀ ⦃σ₁ τ₁ σ₂ τ₂ : K.faces⦄, σ₁ ≠ τ₁ → σ₂ ≠ τ₂ →
      (s(σ₁, τ₁) : Sym2 K.faces) ≠ s(σ₂, τ₂) →
      Disjoint (simplexEqualValueLocus F σ₁.1 τ₁.1 Δ ∩ faceBoundary B Δ)
               (simplexEqualValueLocus F σ₂.1 τ₂.1 Δ ∩ faceBoundary B Δ)

theorem hasDisjointChordEndpoints_def (K : PreAbstractSimplicialComplex V)
    (B : AbstractSimplicialComplex W) (F : PLFiberedFiltration K B) :
    HasDisjointChordEndpoints K B F =
      ∀ ⦃Δ : Finset W⦄, Δ ∈ B → Δ.card = 3 →
        ∀ ⦃σ₁ τ₁ σ₂ τ₂ : K.faces⦄, σ₁ ≠ τ₁ → σ₂ ≠ τ₂ →
          (s(σ₁, τ₁) : Sym2 K.faces) ≠ s(σ₂, τ₂) →
          Disjoint (simplexEqualValueLocus F σ₁.1 τ₁.1 Δ ∩ faceBoundary B Δ)
                   (simplexEqualValueLocus F σ₂.1 τ₂.1 Δ ∩ faceBoundary B Δ) := by rfl

/-- **Generic Chord Uniqueness** (`computing.tex` L6, L102): under `HasDisjointChordEndpoints`,
every triangle chord `(v, w)` is associated in `step1Dict2` with at most one unordered pair
`s(σ, τ)` of simplices. -/
theorem hasDisjointChordEndpoints_unique_pair {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} (hdisj : HasDisjointChordEndpoints K B F)
    {Δ : Finset W} {v w : B.Realization} (hc : IsTriangleChord B Δ v w)
    {p₁ p₂ : K.faces × K.faces} (hp₁ : p₁ ∈ step1Dict2 K idx₀ F Δ v w)
    (hp₂ : p₂ ∈ step1Dict2 K idx₀ F Δ v w) :
    (s(p₁.1, p₁.2) : Sym2 K.faces) = s(p₂.1, p₂.2) := by
  by_contra hne
  have hs₁ := (mem_step1Dict2_iff_swapsAlongChord hc).mp hp₁
  have hs₂ := (mem_step1Dict2_iff_swapsAlongChord hc).mp hp₂
  rw [swapsAlongChord_def] at hs₁ hs₂
  have hne₁ : p₁.1 ≠ p₁.2 := by
    rcases hs₁.2 with ⟨Q₁, Q₂, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, _, _, hsw⟩
    exact (hsw q₁ hq₁ q₂ hq₂).ne
  have hne₂ : p₂.1 ≠ p₂.2 := by
    rcases hs₂.2 with ⟨Q₁, Q₂, ⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, _, _, hsw⟩
    exact (hsw q₁ hq₁ q₂ hq₂).ne
  have hv₁ : v ∈ simplexEqualValueLocus F p₁.1.1 p₁.2.1 Δ ∩ faceBoundary B Δ :=
    ⟨hs₁.1 ▸ left_mem_realizationSegment B v w, hc.left_mem_faceBoundary⟩
  have hv₂ : v ∈ simplexEqualValueLocus F p₂.1.1 p₂.2.1 Δ ∩ faceBoundary B Δ :=
    ⟨hs₂.1 ▸ left_mem_realizationSegment B v w, hc.left_mem_faceBoundary⟩
  exact disjoint_left.mp (hdisj hc.mem hc.card_eq hne₁ hne₂ hne) hv₁ hv₂

end Genericity

/-! ### Section 3.1.1: Step 1 — Edge restriction to 1-parameter vineyards -/

section Step1EdgeVineyards

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- Restriction of a piecewise-linear fibered filtration `F` to the linear edge segment from
`B.vertex u` (`t = 0`) to `B.vertex w` (`t = 1`), viewed as a `OneParamFiltration K 0 1`
(`computing.tex` L86). -/
noncomputable def edgeRestrictionFiltration (F : PLFiberedFiltration K B) (u w : W) :
    OneParamFiltration K 0 1 where
  val σ t := plEdgeInterp 0 1 (F.val σ (B.vertex u)) (F.val σ (B.vertex w)) t
  mono t ht := by
    rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]
    intro σ τ hσ hτne hτσ
    have hlin : ∀ y₀ y₁ : ℝ, plEdgeInterp 0 1 y₀ y₁ t = (1 - t) * y₀ + t * y₁ :=
      fun y₀ y₁ ↦ by rw [plEdgeInterp_apply]; ring
    rw [hlin, hlin]
    have hmu := (PreAbstractSimplicialComplex.isFaceMonotone_iff.mp (F.mono (B.vertex u)))
      hσ hτne hτσ
    have hmw := (PreAbstractSimplicialComplex.isFaceMonotone_iff.mp (F.mono (B.vertex w)))
      hσ hτne hτσ
    have ht₀ : 0 ≤ t := ht.1
    have ht₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    nlinarith

theorem edgeRestrictionFiltration_val (F : PLFiberedFiltration K B) (u w : W) (σ : Finset V)
    (t : ℝ) :
    (edgeRestrictionFiltration F u w).val σ t =
      plEdgeInterp 0 1 (F.val σ (B.vertex u)) (F.val σ (B.vertex w)) t := by rfl

/-- Along any edge `{u, w} ∈ B`, `edgeRestrictionFiltration F u w` agrees identically on `[0, 1]`
with evaluating `F.val σ` along `realizationLineMap` (`computing.tex` L86). -/
theorem edgeRestrictionFiltration_eq_val_realizationLineMap [DecidableEq W]
    (F : PLFiberedFiltration K B) {u w : W} (huw : ({u, w} : Finset W) ∈ B) {σ : Finset V}
    (hσ : σ ∈ K) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (edgeRestrictionFiltration F u w).val σ t =
      F.val σ (realizationLineMap huw
        (vertex_mem_faceRealization (Finset.mem_insert_self u {w}))
        (vertex_mem_faceRealization (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
        ht₀ ht₁) := by
  have hpl := isSimplicialPiecewiseLinear_def B (F.val σ) ▸ F.piecewiseLinear σ hσ
  rw [hpl huw _ _ ht₀ ht₁, edgeRestrictionFiltration_val, plEdgeInterp_apply]
  ring

/-- **Edge Vineyard Crossing Correspondence** (`computing.tex` L86): when `F.val σ - F.val τ`
strictly changes sign across an edge `{u, w} ∈ B`, the unique open-interval crossing time
`t_* ∈ (0, 1)` of `edgeRestrictionFiltration F u w` maps via `realizationLineMap` to the exact
geometric intersection point `edgeZeroPoint` in `I(σ, τ) ∩ {u, w}`. -/
theorem edgeRestriction_crossing_eq_edgeZeroPoint [DecidableEq W] (F : PLFiberedFiltration K B)
    {u w : W} (huw : ({u, w} : Finset W) ∈ B) {σ τ : Finset V}
    (hneg : (F.val σ (B.vertex u) - F.val τ (B.vertex u)) *
      (F.val σ (B.vertex w) - F.val τ (B.vertex w)) < 0) :
    let tStar := (F.val τ (B.vertex u) - F.val σ (B.vertex u)) /
      ((F.val σ (B.vertex w) - F.val σ (B.vertex u)) -
        (F.val τ (B.vertex w) - F.val τ (B.vertex u)))
    ∃ ht : tStar ∈ Set.Ioo (0 : ℝ) 1,
      (edgeRestrictionFiltration F u w).val σ tStar =
        (edgeRestrictionFiltration F u w).val τ tStar ∧
      realizationLineMap huw
        (vertex_mem_faceRealization (Finset.mem_insert_self u {w}))
        (vertex_mem_faceRealization (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
        ht.1.le ht.2.le =
          edgeZeroPoint (B := B) (h := fun p ↦ F.val σ p - F.val τ p) huw hneg := by
  intro tStar
  have ht01 : (0 : ℝ) < 1 := zero_lt_one
  have hmem0 := plEdgeInterp_crossing_mem_Ioo ht01 hneg
  have htEq : 0 + tStar * (1 - 0) = tStar := by ring
  have ht : tStar ∈ Set.Ioo (0 : ℝ) 1 := htEq ▸ hmem0
  refine ⟨ht, ?_, ?_⟩
  · exact (plEdgeInterp_eq_iff ht01 hneg).mpr htEq.symm
  · apply Subtype.ext; ext z
    have hparam : tStar = (F.val σ (B.vertex u) - F.val τ (B.vertex u)) /
        ((F.val σ (B.vertex u) - F.val τ (B.vertex u)) -
          (F.val σ (B.vertex w) - F.val τ (B.vertex w))) := by
      have hden : (F.val σ (B.vertex u) - F.val τ (B.vertex u)) -
          (F.val σ (B.vertex w) - F.val τ (B.vertex w)) ≠ 0 := by
        rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      have hden' : (F.val σ (B.vertex w) - F.val σ (B.vertex u)) -
          (F.val τ (B.vertex w) - F.val τ (B.vertex u)) =
            -((F.val σ (B.vertex u) - F.val τ (B.vertex u)) -
              (F.val σ (B.vertex w) - F.val τ (B.vertex w))) := by ring
      dsimp only [tStar]
      rw [hden', show F.val τ (B.vertex u) - F.val σ (B.vertex u) =
        -(F.val σ (B.vertex u) - F.val τ (B.vertex u)) by ring, neg_div_neg_eq]
    have huw_ne : u ≠ w := fun hEq ↦ by
      subst hEq; nlinarith [mul_self_nonneg (F.val σ (B.vertex u) - F.val τ (B.vertex u))]
    by_cases hzu : z = u
    · subst hzu
      rw [realizationLineMap_apply, edgeZeroPoint_apply_left huw hneg, hparam]
      simp only [AbstractSimplicialComplex.vertex_val, Finsupp.single_apply, ite_true,
        ite_eq_right_iff.mpr fun h : w = z ↦ (huw_ne h.symm).elim, mul_one, mul_zero, add_zero]
      have hden : (F.val σ (B.vertex z) - F.val τ (B.vertex z)) -
          (F.val σ (B.vertex w) - F.val τ (B.vertex w)) ≠ 0 := by
        rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      field_simp [hden]; ring
    · by_cases hzw : z = w
      · subst hzw
        rw [realizationLineMap_apply, edgeZeroPoint_apply_right huw hneg, hparam]
        simp [huw_ne]
      · rw [realizationLineMap_apply, edgeZeroPoint_apply_of_ne huw hneg hzu hzw]
        simp [Ne.symm hzu, Ne.symm hzw]

end Step1EdgeVineyards

/-! ### Section 3.1.2: Step 2 — Dual-graph walk vineyard $RU$ propagation and polygon merging -/

section Step2WalkAndMerge

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- Extract `(birth, death)` simplex pairs directly from the reduced matrix `R` of an $RU$
decomposition under simplex indexing `idx`. -/
noncomputable def pairsFromR {n : ℕ} (idx : SimplexIndexing K n)
    (R : Matrix (Fin n) (Fin n) (ZMod 2)) : Finset (K.faces × K.faces) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ R.colLow p.2 = some p.1).map
    (idx.symm.prodCongr idx.symm).toEmbedding

/-- Extract unpaired birth simplices directly from the reduced matrix `R` of an $RU$ decomposition
under simplex indexing `idx`. -/
noncomputable def unpairedFromR {n : ℕ} (idx : SimplexIndexing K n)
    (R : Matrix (Fin n) (Fin n) (ZMod 2)) : Finset K.faces :=
  (Finset.univ.filter fun i : Fin n ↦ R.colLow i = none ∧ ∀ j : Fin n, R.colLow j ≠ some i).map
    idx.symm.toEmbedding

theorem pairsFromR_eq_birthDeathPairs {n : ℕ} {idx : SimplexIndexing K n}
    {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hRU : (K.orderedBoundaryMatrix idx).IsRUDecomposition R U) :
    pairsFromR idx R = birthDeathPairs K idx := by
  rw [birthDeathPairs_def, ← hRU.colLow_eq_persistencePairing]; rfl

theorem unpairedFromR_eq_unpairedBirthSimplices {n : ℕ} {idx : SimplexIndexing K n}
    {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hRU : (K.orderedBoundaryMatrix idx).IsRUDecomposition R U) :
    unpairedFromR idx R = unpairedBirthSimplices K idx := by
  rw [unpairedBirthSimplices_def, ← hRU.colLow_eq_persistencePairing]; rfl

/-- Algorithm state stored for a polyhedral cell during Step 2 (`computing.tex` L114–117):
simplex indexing `idx`, $RU$-decomposition matrices `(matR, matU)`, `(birth, death)` simplex pairs
`pairs`, and unpaired birth simplices `unpaired`. -/
@[ext]
structure CellRUState (K : PreAbstractSimplicialComplex V) (n : ℕ) where
  /-- Simplex indexing `idx` valid in the polyhedron. -/
  idx : SimplexIndexing K n
  /-- Reduced matrix `R` of `D = R * U`. -/
  matR : Matrix (Fin n) (Fin n) (ZMod 2)
  /-- Upper-unitriangular matrix `U` of `D = R * U`. -/
  matU : Matrix (Fin n) (Fin n) (ZMod 2)
  /-- Precomputed `(birth, death)` simplex pairs in the polyhedron. -/
  pairs : Finset (K.faces × K.faces)
  /-- Precomputed unpaired birth simplices in the polyhedron. -/
  unpaired : Finset K.faces

/-- Validity invariant of a `CellRUState` at a base point `p : B.Realization`. -/
def CellRUState.ValidForPoint (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (p : B.Realization) (st : CellRUState K n) : Prop :=
  st.idx = inducedBundleIndexing K idx₀ F p ∧
    (K.orderedBoundaryMatrix st.idx).IsRUDecomposition st.matR st.matU ∧
    st.pairs = bundleBirthDeathPairs K idx₀ F p ∧
    st.unpaired = bundleUnpairedSimplices K idx₀ F p

/-- By Proposition 2.7 (`inducedBundleIndexing_eq_of_isPreconnected`), a `CellRUState` valid at
`p₁ ∈ P` is valid at **every** point `p₂ ∈ P` of any preconnected cell `P` disjoint from
`subdivisionWallSet K F`. -/
theorem CellRUState.ValidForPoint.of_isPreconnected {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {P : Set B.Realization} (hP_conn : IsPreconnected P)
    (hP_disj : Disjoint P (subdivisionWallSet K F)) {p₁ p₂ : B.Realization}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) {st : CellRUState K n}
    (hv : CellRUState.ValidForPoint K idx₀ F p₁ st) :
    CellRUState.ValidForPoint K idx₀ F p₂ st := by
  have hidx := inducedBundleIndexing_eq_of_isPreconnected idx₀ F hP_conn hP_disj hp₁ hp₂
  rcases hv with ⟨h1, h2, h3, h4⟩
  exact ⟨h1.trans hidx, h2,
    h3.trans (bundleBirthDeathPairs_eq_of_isPreconnected idx₀ F hP_conn hP_disj hp₁ hp₂),
    h4.trans (bundleUnpairedSimplices_eq_of_isPreconnected idx₀ F hP_conn hP_disj hp₁ hp₂)⟩

/-- Construct the initial Step 2 cell state at base point `p_*` from an initial $RU$ decomposition
`(R₀, U₀)` (`computing.tex` L10, L114). -/
noncomputable def initCellRUState {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (pStar : B.Realization)
    (R₀ U₀ : Matrix (Fin n) (Fin n) (ZMod 2)) : CellRUState K n :=
  let idx := inducedBundleIndexing K idx₀ F pStar
  { idx := idx
    matR := R₀
    matU := U₀
    pairs := pairsFromR idx R₀
    unpaired := unpairedFromR idx R₀ }

theorem initCellRUState_valid {n : ℕ} (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B)
    (pStar : B.Realization) {R₀ U₀ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hRU : (K.orderedBoundaryMatrix (inducedBundleIndexing K idx₀ F pStar)).IsRUDecomposition
      R₀ U₀) :
    CellRUState.ValidForPoint K idx₀ F pStar (initCellRUState idx₀ F pStar R₀ U₀) :=
  ⟨rfl, hRU,
    (pairsFromR_eq_birthDeathPairs hRU).trans (bundleBirthDeathPairs_def K idx₀ F pStar).symm,
    (unpairedFromR_eq_unpairedBirthSimplices hRU).trans
      (bundleUnpairedSimplices_def K idx₀ F pStar).symm⟩

/-- Every base point `p_* : B.Realization` unconditionally admits a valid initial `CellRUState`. -/
theorem exists_initCellRUState_valid {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (pStar : B.Realization) :
    ∃ st : CellRUState K n, CellRUState.ValidForPoint K idx₀ F pStar st := by
  obtain ⟨R₀, U₀, -, hRU, -, -, -⟩ :=
    K.exists_homogeneous_isRUDecomposition_orderedBoundaryMatrix
      (inducedBundleIndexing K idx₀ F pStar)
  exact ⟨initCellRUState idx₀ F pStar R₀ U₀, initCellRUState_valid idx₀ F pStar hRU⟩

/-- **Generic Single-Transposition Step 2 Update** (`computing.tex` L116): update `CellRUState`
across a generic wall labeled by a single adjacent simplex pair `(σ, τ)` using the vineyard
$RU$ update operator. -/
noncomputable def stepCellSingleSwap {n : ℕ} (st : CellRUState K n) (σ τ : K.faces)
    (hadj : AreAdjacentIndices st.idx σ τ) : CellRUState K n :=
  let idx' := transposeIndexing st.idx σ τ
  let k := min (st.idx σ) (st.idx τ)
  let R' := Matrix.vineyardUpdateR st.matR st.matU k hadj.min_add_one_lt
  let U' := Matrix.vineyardUpdateU st.matR st.matU k hadj.min_add_one_lt
  { idx := idx'
    matR := R'
    matU := U'
    pairs := pairsFromR idx' R'
    unpaired := unpairedFromR idx' R' }

/-- Correctness of `stepCellSingleSwap` across a generic single-transposition wall between `p₁` and
`p₂` (`computing.tex` L116). -/
theorem stepCellSingleSwap_valid {n : ℕ} {idx₀ : SimplexIndexing K n}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) {F : PLFiberedFiltration K B}
    {p₁ p₂ : B.Realization} {st : CellRUState K n}
    (hv : CellRUState.ValidForPoint K idx₀ F p₁ st) {σ τ : K.faces}
    (hadj : AreAdjacentIndices st.idx σ τ)
    (htrans : inducedBundleIndexing K idx₀ F p₂ = transposeIndexing st.idx σ τ) :
    CellRUState.ValidForPoint K idx₀ F p₂ (stepCellSingleSwap st σ τ hadj) := by
  have hfc₁ : K.IsFaceCompatibleIndexing st.idx := hv.1 ▸
    (isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F p₁).isFaceCompatibleIndexing
  have hfc₂ : K.IsFaceCompatibleIndexing (transposeIndexing st.idx σ τ) := htrans ▸
    (isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F p₂).isFaceCompatibleIndexing
  have hinv : IsInvertedPair st.idx (transposeIndexing st.idx σ τ) σ τ := by
    rw [isInvertedPair_iff]
    have hne_idx : (st.idx σ : ℕ) ≠ (st.idx τ : ℕ) := by
      rcases areAdjacentIndices_iff.mp hadj with h | h <;> omega
    rcases lt_or_gt_of_ne (Fin.ne_of_val_ne hne_idx) with hlt | hgt
    · exact Or.inl ⟨hlt, by rw [transposeIndexing_left, transposeIndexing_right]; exact hlt⟩
    · exact Or.inr ⟨hgt, by rw [transposeIndexing_left, transposeIndexing_right]; exact hgt⟩
  have hRU' : (K.orderedBoundaryMatrix (transposeIndexing st.idx σ τ)).IsRUDecomposition
      (Matrix.vineyardUpdateR st.matR st.matU (min (st.idx σ) (st.idx τ)) hadj.min_add_one_lt)
      (Matrix.vineyardUpdateU st.matR st.matU (min (st.idx σ) (st.idx τ)) hadj.min_add_one_lt) := by
    rw [orderedBoundaryMatrix_transposeIndexing_adj hadj]
    exact (Matrix.isRUDecomposition_vineyardUpdate
      (K.isStrictlyUpperTriangular_orderedBoundaryMatrix hfc₁)
      (K.orderedBoundaryMatrix_mul_self st.idx) hv.2.1
      (orderedBoundaryMatrix_adj_eq_zero_of_inverted hfc₁ hfc₂ hinv hadj)).2
  refine ⟨htrans.symm, hRU', ?_, ?_⟩
  · dsimp [stepCellSingleSwap]
    rw [pairsFromR_eq_birthDeathPairs hRU', ← htrans, bundleBirthDeathPairs_def]
  · dsimp [stepCellSingleSwap]
    rw [unpairedFromR_eq_unpairedBirthSimplices hRU', ← htrans, bundleUnpairedSimplices_def]

/-- **General Multi-Transposition Step 2 Update** (`computing.tex` L10 & `appendix.tex` L184–192):
update `CellRUState` across an arbitrary wall whose stored simplex-pair queue `qwall` represents the
inversion set between adjacent polyhedra. -/
noncomputable def stepCellMultiSwap {n : ℕ} (st : CellRUState K n)
    (qwall : List (K.faces × K.faces)) : CellRUState K n :=
  let res := runStep2Queue st.idx st.matR st.matU qwall
  { idx := res.idx
    matR := res.matR
    matU := res.matU
    pairs := pairsFromR res.idx res.matR
    unpaired := unpairedFromR res.idx res.matR }

/-- Correctness of `stepCellMultiSwap` across any wall between `p₁` and `p₂` whose label list
`qwall` satisfies `RepresentsInversionSet` (`computing.tex` L10 & `appendix.tex` L184–192). -/
theorem stepCellMultiSwap_valid {n : ℕ} {idx₀ : SimplexIndexing K n}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) {F : PLFiberedFiltration K B}
    {p₁ p₂ : B.Realization} {st : CellRUState K n}
    (hv : CellRUState.ValidForPoint K idx₀ F p₁ st) {qwall : List (K.faces × K.faces)}
    (hrep : RepresentsInversionSet (inducedBundleIndexing K idx₀ F p₁)
      (inducedBundleIndexing K idx₀ F p₂) qwall) :
    CellRUState.ValidForPoint K idx₀ F p₂ (stepCellMultiSwap st qwall) := by
  have hfc₁ : K.IsFaceCompatibleIndexing st.idx := hv.1 ▸
    (isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F p₁).isFaceCompatibleIndexing
  have hfc₂ : K.IsFaceCompatibleIndexing (inducedBundleIndexing K idx₀ F p₂) :=
    (isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F p₂).isFaceCompatibleIndexing
  have hrep' : RepresentsInversionSet st.idx (inducedBundleIndexing K idx₀ F p₂) qwall :=
    hv.1.symm ▸ hrep
  obtain ⟨_, hidx, hRU₂, _⟩ := runStep2Queue_correct hfc₁ hfc₂ hv.2.1 hrep'
  have hRU_res :
      (K.orderedBoundaryMatrix (runStep2Queue st.idx st.matR st.matU qwall).idx).IsRUDecomposition
        (runStep2Queue st.idx st.matR st.matU qwall).matR
        (runStep2Queue st.idx st.matR st.matU qwall).matU := hidx.symm ▸ hRU₂
  refine ⟨hidx, hRU_res, ?_, ?_⟩
  · dsimp [stepCellMultiSwap]
    rw [pairsFromR_eq_birthDeathPairs hRU_res, hidx, bundleBirthDeathPairs_def]
  · dsimp [stepCellMultiSwap]
    rw [unpairedFromR_eq_unpairedBirthSimplices hRU_res, hidx, bundleUnpairedSimplices_def]

/-- Predicate that a dual-graph walk `Γ = [(p₁, q₁), (p₂, q₂), ...]` starting at `p₀` carries valid
inversion-set wall queues on every transition (`computing.tex` L105–117). -/
def IsValidDualWalk {n : ℕ} (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) :
    B.Realization → List (B.Realization × List (K.faces × K.faces)) → Prop
  | _, [] => True
  | p, (p', qwall) :: rest =>
      RepresentsInversionSet (inducedBundleIndexing K idx₀ F p)
        (inducedBundleIndexing K idx₀ F p') qwall ∧
      IsValidDualWalk idx₀ F p' rest

/-- Execute Step 2 along a dual-graph walk `Γ`, returning the list of visited `(point, CellRUState)`
pairs (`computing.tex` L114–117). -/
noncomputable def runDualWalk {n : ℕ} (st : CellRUState K n) :
    B.Realization → List (B.Realization × List (K.faces × K.faces)) →
      List (B.Realization × CellRUState K n)
  | p, [] => [(p, st)]
  | p, (p', qwall) :: rest => (p, st) :: runDualWalk (stepCellMultiSwap st qwall) p' rest

/-- **Dual-Graph Walk Propagation Theorem** (`computing.tex` L105–117): along any valid dual-graph
walk `Γ` starting from a valid initial state `st₀` at `p₀`, **every** visited cell entry `(p, st)`
produced by `runDualWalk` satisfies `CellRUState.ValidForPoint`. -/
theorem runDualWalk_valid {n : ℕ} {idx₀ : SimplexIndexing K n}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) {F : PLFiberedFiltration K B}
    {p₀ : B.Realization} {st₀ : CellRUState K n}
    (hv₀ : CellRUState.ValidForPoint K idx₀ F p₀ st₀)
    {Γ : List (B.Realization × List (K.faces × K.faces))}
    (hΓ : IsValidDualWalk idx₀ F p₀ Γ) :
    ∀ entry ∈ runDualWalk st₀ p₀ Γ,
      CellRUState.ValidForPoint K idx₀ F entry.1 entry.2 := by
  induction Γ generalizing p₀ st₀ with
  | nil =>
    intro entry hentry
    rcases List.mem_singleton.mp hentry with rfl
    exact hv₀
  | cons step rest ih =>
    rcases step with ⟨p', qwall⟩
    rcases hΓ with ⟨hrep, hrest⟩
    intro entry hentry
    rcases List.mem_cons.mp hentry with rfl | htail
    · exact hv₀
    · exact ih (stepCellMultiSwap_valid h₀ hv₀ hrep) hrest entry htail

/-- **Polygon Merging Space-Optimization Theorem** (`computing.tex` L118–119): when two polyhedra
`P₁ ⊆ closedIndexPolyhedron K B idx₁ F Δ₁` and `P₂ ⊆ closedIndexPolyhedron K B idx₂ F Δ₂` (including
any shared boundary edge/face) have identical `(birthDeathPairs, unpairedBirthSimplices)` templates,
deleting their shared boundary and storing a single shared template evaluates to the exact
`persistenceDiagramSet` across the entire merged region `P₁ ∪ P₂`. -/
theorem mergedRegion_templateDiagramSet_eq {n : ℕ} {idx₀ idx₁ idx₂ : SimplexIndexing K n}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) (h₁ : K.IsFaceCompatibleIndexing idx₁)
    (h₂ : K.IsFaceCompatibleIndexing idx₂) {F : PLFiberedFiltration K B}
    {Δ₁ Δ₂ : Finset W} {P₁ P₂ : Set B.Realization}
    (hP₁ : P₁ ⊆ closedIndexPolyhedron K B idx₁ F Δ₁)
    (hP₂ : P₂ ⊆ closedIndexPolyhedron K B idx₂ F Δ₂)
    (hpairs : birthDeathPairs K idx₁ = birthDeathPairs K idx₂)
    (hunp : unpairedBirthSimplices K idx₁ = unpairedBirthSimplices K idx₂)
    {p : B.Realization} (hp : p ∈ P₁ ∪ P₂) (q : ℕ) :
    templateDiagramSet (fun σ ↦ F.val σ p)
      (birthDeathPairs K idx₁) (unpairedBirthSimplices K idx₁) q =
        persistenceDiagramSet K (inducedBundleIndexing K idx₀ F p)
          (fun σ ↦ F.val σ p) q := by
  rcases hp with hp₁ | hp₂
  · exact templateDiagramSet_eq_of_mem_closedIndexPolyhedron h₀ h₁ (hP₁ hp₁) q
  · rw [hpairs, hunp]
    exact templateDiagramSet_eq_of_mem_closedIndexPolyhedron h₀ h₂ (hP₂ hp₂) q

end Step2WalkAndMerge

/-! ### Section 3.1.3: Step 3 — Point-location bundle query and end-to-end correctness -/

section Step3Query

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- Precomputed polyhedral bundle atlas covering `B.Realization` by closed polyhedra equipped with
verified `(birth, death)` and unpaired simplex templates (`computing.tex` L14–15, L120–126). -/
structure PDBundleAtlas (K : PreAbstractSimplicialComplex V) (B : AbstractSimplicialComplex W)
    (n : ℕ) (F : PLFiberedFiltration K B) where
  /-- Index type of precomputed polyhedral cells. -/
  CellId : Type*
  /-- Host simplex `Δ ∈ B` containing cell `c`. -/
  face : CellId → Finset W
  /-- Proof that `face c ∈ B`. -/
  face_mem : ∀ c, face c ∈ B
  /-- Face-compatible simplex indexing valid across cell `c`. -/
  idx : CellId → SimplexIndexing K n
  /-- Face-compatibility of `idx c`. -/
  faceCompatible : ∀ c, K.IsFaceCompatibleIndexing (idx c)
  /-- Precomputed `(birth, death)` simplex pair template for cell `c`. -/
  pairs : CellId → Finset (K.faces × K.faces)
  /-- Precomputed unpaired birth simplex template for cell `c`. -/
  unpaired : CellId → Finset K.faces
  /-- Exactness of `pairs c`. -/
  pairs_eq : ∀ c, pairs c = birthDeathPairs K (idx c)
  /-- Exactness of `unpaired c`. -/
  unpaired_eq : ∀ c, unpaired c = unpairedBirthSimplices K (idx c)
  /-- Point-location coverage: every `p : B.Realization` belongs to at least one closed polyhedron.
  -/
  covers : ∀ p : B.Realization, ∃ c : CellId, p ∈ closedIndexPolyhedron K B (idx c) F (face c)

/-- Every piecewise-linear fibered filtration `F` over `B` with a face-compatible reference indexing
`idx₀` admits a finite-cell `PDBundleAtlas` whenever `B.faces` is finite. -/
noncomputable def canonicalPDBundleAtlas {n : ℕ} {idx₀ : SimplexIndexing K n}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) (F : PLFiberedFiltration K B) :
    PDBundleAtlas K B n F where
  CellId := B.faces × {idx : SimplexIndexing K n // K.IsFaceCompatibleIndexing idx}
  face c := c.1.1
  face_mem c := c.1.2
  idx c := c.2.1
  faceCompatible c := c.2.2
  pairs c := birthDeathPairs K c.2.1
  unpaired c := unpairedBirthSimplices K c.2.1
  pairs_eq _ := rfl
  unpaired_eq _ := rfl
  covers p :=
    ⟨(⟨p.1.support, B.support_mem p⟩,
      ⟨inducedBundleIndexing K idx₀ F p,
        (isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F p).isFaceCompatibleIndexing⟩),
      self_mem_closedIndexPolyhedron h₀ F (mem_faceRealization_iff.mpr (Finset.Subset.refl _))⟩

/-- Finiteness of the cell index set of `canonicalPDBundleAtlas` when `B.faces` is finite. -/
theorem finite_canonicalPDBundleAtlas_cellId {n : ℕ} {idx₀ : SimplexIndexing K n}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) (hB : B.faces.Finite) (F : PLFiberedFiltration K B) :
    Finite (canonicalPDBundleAtlas h₀ F).CellId := by
  let _ : Finite B.faces := Set.finite_coe_iff.mpr hB
  let _ : Finite K.faces := Finite.of_equiv (Fin n) idx₀.symm
  dsimp only [canonicalPDBundleAtlas]
  exact inferInstance

/-- Point-location multiset query of a `PDBundleAtlas` at base point `p` and homology degree `q`
(`computing.tex` L14–15, L125). -/
noncomputable def queryPDBundleMultiset {n : ℕ} {F : PLFiberedFiltration K B}
    (atlas : PDBundleAtlas K B n F) (p : B.Realization) (q : ℕ) : Multiset ExtendedPlane :=
  let c := (atlas.covers p).choose
  templateDiagramMultiset (fun σ ↦ F.val σ p) (atlas.pairs c) (atlas.unpaired c) q

/-- Point-location strict off-diagonal multiset query of a `PDBundleAtlas` at `p` in degree `q`. -/
noncomputable def queryPDBundleOffDiagonal {n : ℕ} {F : PLFiberedFiltration K B}
    (atlas : PDBundleAtlas K B n F) (p : B.Realization) (q : ℕ) : Multiset ExtendedPlane :=
  let c := (atlas.covers p).choose
  (((atlas.pairs c).filter fun pair ↦
      pair.1.1.card = q + 1 ∧ F.val pair.1.1 p < F.val pair.2.1 p).val.map
    fun pair ↦ ((F.val pair.1.1 p : EReal), (F.val pair.2.1 p : EReal))) +
    (((atlas.unpaired c).filter fun σ ↦ σ.1.card = q + 1).val.map
      fun σ ↦ ((F.val σ.1 p : EReal), (⊤ : EReal)))

/-- Point-location extended-plane diagram set query of a `PDBundleAtlas` at `p` in degree `q`
(`computing.tex` L14–15, L125). -/
noncomputable def queryPDBundleSet {n : ℕ} {F : PLFiberedFiltration K B}
    (atlas : PDBundleAtlas K B n F) (p : B.Realization) (q : ℕ) : Set ExtendedPlane :=
  let c := (atlas.covers p).choose
  templateDiagramSet (fun σ ↦ F.val σ p) (atlas.pairs c) (atlas.unpaired c) q

/-- **End-to-End PL Persistence Diagram Bundle Query Theorem** (`computing.tex` L3–15, L120–126):
for any `PDBundleAtlas` of `F`, querying any base point `p : B.Realization` in any degree `q : ℕ`
recovers:
1. the exact `offDiagonalPersistenceDiagram` multiset (with homological multiplicities),
2. the exact `persistenceDiagramSet` in `ExtendedPlane`, and
3. the exact fiber of the persistence diagram bundle total space `pdBundleTotalSpace` (and
   `FiberedFiltration.totalSpace`). -/
theorem queryPDBundle_correct {n : ℕ} {idx₀ : SimplexIndexing K n}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) {F : PLFiberedFiltration K B}
    (atlas : PDBundleAtlas K B n F) (p : B.Realization) (q : ℕ) :
    queryPDBundleOffDiagonal atlas p q =
      offDiagonalPersistenceDiagram K (inducedBundleIndexing K idx₀ F p)
        (fun σ ↦ F.val σ p) q ∧
    queryPDBundleSet atlas p q =
      persistenceDiagramSet K (inducedBundleIndexing K idx₀ F p)
        (fun σ ↦ F.val σ p) q ∧
    ∀ z : ExtendedPlane,
      ((p, z) ∈ pdBundleTotalSpace K idx₀ F.toConstantFiberedFiltration q ↔
        z ∈ queryPDBundleSet atlas p q) := by
  let c := (atlas.covers p).choose
  have hc_mem : p ∈ closedIndexPolyhedron K B (atlas.idx c) F (atlas.face c) :=
    (atlas.covers p).choose_spec
  have hoff : queryPDBundleOffDiagonal atlas p q =
      offDiagonalPersistenceDiagram K (inducedBundleIndexing K idx₀ F p)
        (fun σ ↦ F.val σ p) q := by
    rw [← offDiagonalPersistenceDiagram_eq_of_mem_closedIndexPolyhedron h₀
      (atlas.faceCompatible c) hc_mem q,
      offDiagonalPersistenceDiagram_def, essentialDiagramMultiset_def]
    unfold queryPDBundleOffDiagonal
    change (((atlas.pairs c).filter fun pair ↦
        pair.1.1.card = q + 1 ∧ F.val pair.1.1 p < F.val pair.2.1 p).val.map
      fun pair ↦ ((F.val pair.1.1 p : EReal), (F.val pair.2.1 p : EReal))) +
      (((atlas.unpaired c).filter fun σ ↦ σ.1.card = q + 1).val.map
        fun σ ↦ ((F.val σ.1 p : EReal), (⊤ : EReal))) = _
    rw [atlas.pairs_eq, atlas.unpaired_eq]
  have hset : queryPDBundleSet atlas p q =
      persistenceDiagramSet K (inducedBundleIndexing K idx₀ F p)
        (fun σ ↦ F.val σ p) q := by
    unfold queryPDBundleSet
    change templateDiagramSet (fun σ ↦ F.val σ p) (atlas.pairs c) (atlas.unpaired c) q = _
    rw [atlas.pairs_eq, atlas.unpaired_eq]
    exact templateDiagramSet_eq_of_mem_closedIndexPolyhedron h₀ (atlas.faceCompatible c) hc_mem q
  refine ⟨hoff, hset, fun z ↦ ?_⟩
  rw [hset, mem_pdBundleTotalSpace_iff]
  dsimp only
  rw [PLFiberedFiltration.toConstantFiberedFiltration_val, inducedBundleIndexing_apply]

end Step3Query

/-! ### Unconditional non-degenerate joint-hypothesis witnesses on a triangulated square -/

section ConcreteWitnesses

/-- Concrete two-triangle triangulated square `B` on `Fin 4` consisting of maximal triangles
`Δ₁ = {0, 1, 2}` and `Δ₂ = {0, 2, 3}` sharing the interior diagonal `{0, 2}`. -/
def triangulatedSquare : AbstractSimplicialComplex (Fin 4) where
  faces := {s : Finset (Fin 4) | s.Nonempty ∧ (s ⊆ {0, 1, 2} ∨ s ⊆ {0, 2, 3})}
  isRelLowerSet_faces := fun {_} ⟨hne, hsub⟩ ↦
    ⟨hne, fun _ ht hne' ↦ ⟨hne', hsub.imp (Finset.Subset.trans ht) (Finset.Subset.trans ht)⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by fin_cases v <;> decide⟩

/-- The two triangles `{0, 1, 2}` and `{0, 2, 3}` of `triangulatedSquare` share the interior edge
`{0, 2}`. -/
theorem isSharedInteriorEdge_triangulatedSquare :
    IsSharedInteriorEdge triangulatedSquare {0, 1, 2} {0, 2, 3} 0 2 := by
  rw [isSharedInteriorEdge_def]
  refine ⟨⟨by decide, Or.inl (Finset.Subset.refl _)⟩,
    ⟨by decide, Or.inr (Finset.Subset.refl _)⟩, by decide, by decide, by decide, by decide⟩

private def genericVertexVal (w : Fin 4) (σ : Finset (Fin 2)) : ℝ :=
  if σ.card ≤ 1 then
    match w with
    | 0 => if σ = {0} then 0 else 1
    | 1 => if σ = {0} then 2 else 0
    | 2 => if σ = {0} then 0 else 2
    | 3 => if σ = {0} then 3 else 0
  else
    5 + (w.1 : ℝ)

private lemma mem_top_finTwo_three_cases (σ : Finset (Fin 2)) (hne : σ.Nonempty) :
    σ = {0} ∨ σ = {1} ∨ σ = {0, 1} := by
  revert σ hne; decide

private lemma genericVertexVal_mono (w : Fin 4) :
    (⊤ : PreAbstractSimplicialComplex (Fin 2)).IsFaceMonotone (genericVertexVal w) := by
  rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]
  intro σ τ _ hτne hτσ
  rcases mem_top_finTwo_three_cases σ (hτne.mono hτσ) with rfl | rfl | rfl <;>
    rcases mem_top_finTwo_three_cases τ hτne with rfl | rfl | rfl <;>
    fin_cases w <;>
    first
    | exact absurd hτσ (by decide)
    | (dsimp [genericVertexVal]; norm_num)

/-- Concrete generic piecewise-linear fibered filtration on `K = ⊤` (`Fin 2`) over
`triangulatedSquare`. -/
noncomputable def genericSquareFiltration :
    PLFiberedFiltration (⊤ : PreAbstractSimplicialComplex (Fin 2)) triangulatedSquare :=
  PLFiberedFiltration.ofVertexValues _ _ genericVertexVal genericVertexVal_mono

/-- `genericSquareFiltration` satisfies `IsVertexGeneric`. -/
theorem isVertexGeneric_genericSquareFiltration :
    IsVertexGeneric (⊤ : PreAbstractSimplicialComplex (Fin 2))
      triangulatedSquare genericSquareFiltration := by
  intro σ τ hσ hτ hστ w
  rw [genericSquareFiltration, PLFiberedFiltration.ofVertexValues_val_vertex,
    PLFiberedFiltration.ofVertexValues_val_vertex]
  rcases mem_top_finTwo_three_cases σ hσ with rfl | rfl | rfl <;>
    rcases mem_top_finTwo_three_cases τ hτ with rfl | rfl | rfl <;>
    fin_cases w <;>
    first
    | exact (hστ rfl).elim
    | (dsimp [genericVertexVal]; norm_num)

private lemma genericSquareFiltration_edge_gt_vertex
    (p : triangulatedSquare.Realization) (v : Fin 2) :
    genericSquareFiltration.val {v} p < genericSquareFiltration.val {0, 1} p := by
  rw [genericSquareFiltration, PLFiberedFiltration.ofVertexValues_val,
    PLFiberedFiltration.ofVertexValues_val, barycentricExtend_apply, barycentricExtend_apply]
  have hsum1 := AbstractSimplicialComplex.Realization.sum_eq_one triangulatedSquare p
  simp_rw [Finsupp.sum] at hsum1 ⊢
  have hle3 : ∑ w ∈ p.1.support, p.1 w * genericVertexVal w {v} ≤
      ∑ w ∈ p.1.support, p.1 w * 3 := by
    refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_
      (AbstractSimplicialComplex.Realization.nonneg triangulatedSquare p w)
    fin_cases w <;> fin_cases v <;> (dsimp [genericVertexVal]; norm_num)
  have hge5 : ∑ w ∈ p.1.support, p.1 w * 5 ≤
      ∑ w ∈ p.1.support, p.1 w * genericVertexVal w {0, 1} := by
    refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_
      (AbstractSimplicialComplex.Realization.nonneg triangulatedSquare p w)
    fin_cases w <;> (dsimp [genericVertexVal]; norm_num)
  rw [← Finset.sum_mul, hsum1] at hle3 hge5
  linarith

private lemma equalValueLocus_genericSquare_eq_empty_of_edge {σ τ : Finset (Fin 2)}
    (hσ : σ.Nonempty) (hτ : τ.Nonempty) (hστ : σ ≠ τ) (hpair : σ = {0, 1} ∨ τ = {0, 1}) :
    equalValueLocus genericSquareFiltration σ τ = ∅ := by
  ext p
  simp only [mem_equalValueLocus_iff, mem_empty_iff_false, iff_false]
  rcases hpair with rfl | rfl
  · rcases mem_top_finTwo_three_cases τ hτ with rfl | rfl | rfl
    · exact (genericSquareFiltration_edge_gt_vertex p 0).ne'
    · exact (genericSquareFiltration_edge_gt_vertex p 1).ne'
    · exact (hστ rfl).elim
  · rcases mem_top_finTwo_three_cases σ hσ with rfl | rfl | rfl
    · exact (genericSquareFiltration_edge_gt_vertex p 0).ne
    · exact (genericSquareFiltration_edge_gt_vertex p 1).ne
    · exact (hστ rfl).elim

/-- `genericSquareFiltration` satisfies `HasDisjointChordEndpoints`. -/
theorem hasDisjointChordEndpoints_genericSquareFiltration :
    HasDisjointChordEndpoints (⊤ : PreAbstractSimplicialComplex (Fin 2))
      triangulatedSquare genericSquareFiltration := by
  intro Δ _ _ σ₁ τ₁ σ₂ τ₂ h1 h2 hsym
  have hedge : (σ₁.1 = {0, 1} ∨ τ₁.1 = {0, 1}) ∨ (σ₂.1 = {0, 1} ∨ τ₂.1 = {0, 1}) := by
    by_contra hno; push Not at hno
    rcases hno with ⟨⟨hs1, ht1⟩, ⟨hs2, ht2⟩⟩
    rcases mem_top_finTwo_three_cases σ₁.1 σ₁.2 with hσ₁ | hσ₁ | hσ₁
    · rcases mem_top_finTwo_three_cases τ₁.1 τ₁.2 with hτ₁ | hτ₁ | hτ₁
      · exact h1 (Subtype.ext (hσ₁.trans hτ₁.symm))
      · rcases mem_top_finTwo_three_cases σ₂.1 σ₂.2 with hσ₂ | hσ₂ | hσ₂
        · rcases mem_top_finTwo_three_cases τ₂.1 τ₂.2 with hτ₂ | hτ₂ | hτ₂
          · exact h2 (Subtype.ext (hσ₂.trans hτ₂.symm))
          · exact hsym (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (hσ₁.trans hσ₂.symm),
              Subtype.ext (hτ₁.trans hτ₂.symm)⟩))
          · exact ht2 hτ₂
        · rcases mem_top_finTwo_three_cases τ₂.1 τ₂.2 with hτ₂ | hτ₂ | hτ₂
          · exact hsym (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (hσ₁.trans hτ₂.symm),
              Subtype.ext (hτ₁.trans hσ₂.symm)⟩))
          · exact h2 (Subtype.ext (hσ₂.trans hτ₂.symm))
          · exact ht2 hτ₂
        · exact hs2 hσ₂
      · exact ht1 hτ₁
    · rcases mem_top_finTwo_three_cases τ₁.1 τ₁.2 with hτ₁ | hτ₁ | hτ₁
      · rcases mem_top_finTwo_three_cases σ₂.1 σ₂.2 with hσ₂ | hσ₂ | hσ₂
        · rcases mem_top_finTwo_three_cases τ₂.1 τ₂.2 with hτ₂ | hτ₂ | hτ₂
          · exact h2 (Subtype.ext (hσ₂.trans hτ₂.symm))
          · exact hsym (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext (hσ₁.trans hτ₂.symm),
              Subtype.ext (hτ₁.trans hσ₂.symm)⟩))
          · exact ht2 hτ₂
        · rcases mem_top_finTwo_three_cases τ₂.1 τ₂.2 with hτ₂ | hτ₂ | hτ₂
          · exact hsym (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext (hσ₁.trans hσ₂.symm),
              Subtype.ext (hτ₁.trans hτ₂.symm)⟩))
          · exact h2 (Subtype.ext (hσ₂.trans hτ₂.symm))
          · exact ht2 hτ₂
        · exact hs2 hσ₂
      · exact h1 (Subtype.ext (hσ₁.trans hτ₁.symm))
      · exact ht1 hτ₁
    · exact hs1 hσ₁
  rcases hedge with hpair1 | hpair2
  · have hemp := equalValueLocus_genericSquare_eq_empty_of_edge σ₁.2 τ₁.2
      (Subtype.coe_ne_coe.mpr h1) hpair1
    simp [simplexEqualValueLocus_def, hemp]
  · have hemp := equalValueLocus_genericSquare_eq_empty_of_edge σ₂.2 τ₂.2
      (Subtype.coe_ne_coe.mpr h2) hpair2
    simp [simplexEqualValueLocus_def, hemp]

/-- **Unconditional Joint-Hypothesis Witness (Generic Case)**: `genericSquareFiltration` satisfies
both `IsVertexGeneric` and `HasDisjointChordEndpoints`, induces a genuine interior triangle chord in
`Δ₁ = {0, 1, 2}` across which simplices `{0}` and `{1}` swap, and admits a finite `PDBundleAtlas`
whose `0`-dimensional off-diagonal persistence diagram is non-empty and varies non-trivially across
the base space. -/
theorem exists_generic_pdBundle_witness :
    let K := (⊤ : PreAbstractSimplicialComplex (Fin 2))
    let idx₀ := PreAbstractSimplicialComplex.finTwoEdgeIndexing
    let F := genericSquareFiltration
    K.IsFaceCompatibleIndexing idx₀ ∧
    IsVertexGeneric K triangulatedSquare F ∧
    HasDisjointChordEndpoints K triangulatedSquare F ∧
    (∃ v w : triangulatedSquare.Realization,
      IsTriangleChord triangulatedSquare {0, 1, 2} v w ∧
      SwapsAlongChord K idx₀ F {0, 1, 2} v w
        ⟨{0}, Finset.singleton_nonempty 0⟩ ⟨{1}, Finset.singleton_nonempty 1⟩) ∧
    (offDiagonalPersistenceDiagram K
      (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0))
      (fun σ ↦ F.val σ (triangulatedSquare.vertex 0)) 0).card > 0 ∧
    offDiagonalPersistenceDiagram K
      (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0))
      (fun σ ↦ F.val σ (triangulatedSquare.vertex 0)) 0 ≠
    offDiagonalPersistenceDiagram K
      (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 1))
      (fun σ ↦ F.val σ (triangulatedSquare.vertex 1)) 0 := by
  let K := (⊤ : PreAbstractSimplicialComplex (Fin 2))
  let idx₀ := PreAbstractSimplicialComplex.finTwoEdgeIndexing
  let F := genericSquareFiltration
  have h₀ : K.IsFaceCompatibleIndexing idx₀ :=
    PreAbstractSimplicialComplex.IsFiltrationCompatibleIndexing.isFaceCompatibleIndexing
      PreAbstractSimplicialComplex.isFiltrationCompatibleIndexing_finTwoEdgeIndexing
  have hgen := isVertexGeneric_genericSquareFiltration
  have hdisj := hasDisjointChordEndpoints_genericSquareFiltration
  have hΔ₁ : ({0, 1, 2} : Finset (Fin 4)) ∈ triangulatedSquare :=
    ⟨by decide, Or.inl (Finset.Subset.refl _)⟩
  let σ₀ : K.faces := ⟨{0}, Finset.singleton_nonempty 0⟩
  let σ₁ : K.faces := ⟨{1}, Finset.singleton_nonempty 1⟩
  have hchord : ∃ v w : triangulatedSquare.Realization,
      IsTriangleChord triangulatedSquare {0, 1, 2} v w ∧
      SwapsAlongChord K idx₀ F {0, 1, 2} v w σ₀ σ₁ := by
    rcases simplexEqualValueLocus_of_isVertexGeneric hgen σ₀.2 σ₁.2 (by decide) hΔ₁ (by decide)
      with hemp | ⟨_, _, _, _, _, v, _, w, _, hc, _, _, hseg⟩
    · exfalso
      have he01 : ({0, 1} : Finset (Fin 4)) ∈ triangulatedSquare :=
        ⟨by decide, Or.inl (by decide)⟩
      have hneg : (F.val {0} (triangulatedSquare.vertex 0) -
          F.val {1} (triangulatedSquare.vertex 0)) *
          (F.val {0} (triangulatedSquare.vertex 1) -
            F.val {1} (triangulatedSquare.vertex 1)) < 0 := by
        simp only [F, genericSquareFiltration, PLFiberedFiltration.ofVertexValues_val_vertex,
          genericVertexVal]
        norm_num
      have hmem : edgeZeroPoint (B := triangulatedSquare)
          (h := fun p ↦ F.val {0} p - F.val {1} p) he01 hneg ∈
          simplexEqualValueLocus F {0} {1} {0, 1, 2} := by
        rw [simplexEqualValueLocus_eq_simplexZeroLocus]
        exact simplexZeroLocus_mono (by decide : ({0, 1} : Finset (Fin 4)) ⊆ {0, 1, 2})
          (edgeZeroPoint_mem_simplexZeroLocus
            (F.isSimplicialPiecewiseLinear_sub σ₀.2 σ₁.2) he01 hneg)
      rw [hemp] at hmem; exact hmem
    · exact ⟨v, w, hc, (swapsAlongChord_iff_simplexEqualValueLocus_eq hc).mpr hseg⟩
  have hidx_v0 : inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0) = idx₀ := by
    have hcomp : K.IsFiltrationCompatibleIndexing
        (fun σ ↦ F.val σ (triangulatedSquare.vertex 0)) idx₀ := by
      rw [PreAbstractSimplicialComplex.isFiltrationCompatibleIndexing_iff]
      refine ⟨h₀, fun τ σ hlt ↦ ?_⟩
      dsimp only [F, idx₀, genericSquareFiltration] at hlt ⊢
      rw [PLFiberedFiltration.ofVertexValues_val_vertex,
        PLFiberedFiltration.ofVertexValues_val_vertex] at hlt
      rw [PreAbstractSimplicialComplex.finTwoEdgeIndexing_apply,
        PreAbstractSimplicialComplex.finTwoEdgeIndexing_apply]
      rcases mem_top_finTwo_three_cases τ.1 τ.2 with hτ | hτ | hτ <;>
        rcases mem_top_finTwo_three_cases σ.1 σ.2 with hσ | hσ | hσ <;>
        (rw [hτ, hσ] at hlt ⊢; first | decide | (dsimp [genericVertexVal] at hlt; norm_num at hlt))
    apply Equiv.ext; intro ρ
    have h1 : K.IsFiltrationCompatibleIndexing
        (fun σ ↦ F.val σ (triangulatedSquare.vertex 0))
        (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0)) :=
      isCompatibleSimplexIndexing_def K _ _ ▸
        isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F (triangulatedSquare.vertex 0)
    by_contra hne
    have hlt_iff : ∀ a b : K.faces,
        inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0) a <
          inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0) b ↔
          idx₀ a < idx₀ b := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have hval_ne := hgen a.2 b.2 (Subtype.coe_ne_coe.mpr hab) 0
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact iff_of_true (h1.lt_of_weight_lt hlt) (hcomp.lt_of_weight_lt hlt)
        · exact iff_of_false (not_lt_of_gt (h1.lt_of_weight_lt hgt))
            (not_lt_of_gt (hcomp.lt_of_weight_lt hgt))
    let e₁ := inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0)
    have hcard : ∀ (e : K.faces ≃ Fin 3) (x : K.faces),
        (Finset.univ.filter fun j : Fin 3 ↦ j < e x).card = (e x).1 := fun e x ↦ by
      have heq' : Finset.univ.filter (fun j : Fin 3 ↦ j < e x) = Finset.Iio (e x) := by
        ext j; simp
      rw [heq', Fin.card_Iio]
    apply hne; apply Fin.ext; rw [← hcard e₁ ρ, ← hcard idx₀ ρ]
    refine Finset.card_bij (fun j _ ↦ idx₀ (e₁.symm j)) ?_
      (fun _ _ _ _ h ↦ e₁.symm.injective (idx₀.injective h)) ?_
    · intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hj' : e₁ (e₁.symm j) < e₁ ρ := by simpa using (Finset.mem_filter.mp hj).2
      exact (hlt_iff (e₁.symm j) ρ).mp hj'
    · intro j hj
      refine ⟨e₁ (idx₀.symm j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have hj' : idx₀ (idx₀.symm j) < idx₀ ρ := by simpa using (Finset.mem_filter.mp hj).2
      exact (hlt_iff (idx₀.symm j) ρ).mpr hj'
  rcases PreAbstractSimplicialComplex.persistencePairing_finTwoEdgeIndexing with ⟨hp0, hp1, hp2⟩
  have hunp0 : σ₀ ∈ unpairedBirthSimplices K idx₀ := by
    rw [mem_unpairedBirthSimplices_iff]
    have hi0 : idx₀ σ₀ = 0 := by
      dsimp only [idx₀, σ₀]
      rw [PreAbstractSimplicialComplex.finTwoEdgeIndexing_apply]; decide
    rw [hi0]
    dsimp only [K, idx₀]
    refine ⟨hp0, fun j ↦ ?_⟩
    fin_cases j
    · simp [hp0]
    · simp [hp1]
    · simp [hp2]
  have hmem_v0 : ((0 : EReal), (⊤ : EReal)) ∈ offDiagonalPersistenceDiagram K
      (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0))
      (fun σ ↦ F.val σ (triangulatedSquare.vertex 0)) 0 := by
    rw [hidx_v0, offDiagonalPersistenceDiagram_def, essentialDiagramMultiset_def, Multiset.mem_add]
    refine Or.inr (Multiset.mem_map.mpr ⟨σ₀, Finset.mem_val.mpr
      (Finset.mem_filter.mpr ⟨hunp0, by decide⟩), ?_⟩)
    dsimp only [F, genericSquareFiltration, σ₀]
    rw [PLFiberedFiltration.ofVertexValues_val_vertex]
    dsimp [genericVertexVal]
  have hpos_card : 0 < (offDiagonalPersistenceDiagram K
      (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0))
      (fun σ ↦ F.val σ (triangulatedSquare.vertex 0)) 0).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨_, hmem_v0⟩
  have hne_diag : offDiagonalPersistenceDiagram K
      (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0))
      (fun σ ↦ F.val σ (triangulatedSquare.vertex 0)) 0 ≠
    offDiagonalPersistenceDiagram K
      (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 1))
      (fun σ ↦ F.val σ (triangulatedSquare.vertex 1)) 0 := by
    let σ₂ : K.faces := ⟨{0, 1}, Finset.insert_nonempty 0 {1}⟩
    have hmem_fin_v0 : ((1 : EReal), (5 : EReal)) ∈ offDiagonalPersistenceDiagram K
        (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 0))
        (fun σ ↦ F.val σ (triangulatedSquare.vertex 0)) 0 := by
      rw [hidx_v0, offDiagonalPersistenceDiagram_def, Multiset.mem_add]
      refine Or.inl (Multiset.mem_map.mpr ⟨(σ₁, σ₂), Finset.mem_val.mpr
        (Finset.mem_filter.mpr ⟨?_, by decide, ?_⟩), ?_⟩)
      · rw [mem_birthDeathPairs_iff]
        have hi1 : idx₀ σ₁ = 1 := by
          dsimp only [idx₀, σ₁]
          rw [PreAbstractSimplicialComplex.finTwoEdgeIndexing_apply]; decide
        have hi2 : idx₀ σ₂ = 2 := by
          dsimp only [idx₀, σ₂]
          rw [PreAbstractSimplicialComplex.finTwoEdgeIndexing_apply]; decide
        rw [hi1, hi2]; exact hp2
      · dsimp only [F, genericSquareFiltration, σ₁, σ₂]
        rw [PLFiberedFiltration.ofVertexValues_val_vertex,
          PLFiberedFiltration.ofVertexValues_val_vertex]
        dsimp [genericVertexVal]; norm_num
      · dsimp only [F, genericSquareFiltration, σ₁, σ₂]
        rw [PLFiberedFiltration.ofVertexValues_val_vertex,
          PLFiberedFiltration.ofVertexValues_val_vertex]
        dsimp [genericVertexVal]; norm_num; norm_cast
    intro hEq
    have hmem_v1 : ((1 : EReal), (5 : EReal)) ∈ offDiagonalPersistenceDiagram K
        (inducedBundleIndexing K idx₀ F (triangulatedSquare.vertex 1))
        (fun σ ↦ F.val σ (triangulatedSquare.vertex 1)) 0 := hEq ▸ hmem_fin_v0
    rw [offDiagonalPersistenceDiagram_def, essentialDiagramMultiset_def,
      Multiset.mem_add] at hmem_v1
    rcases hmem_v1 with hfin | hess
    · obtain ⟨⟨b, d⟩, hp_mem, hp_eq⟩ := Multiset.mem_map.mp hfin
      have hd_val : (F.val d.1 (triangulatedSquare.vertex 1) : EReal) = (5 : EReal) :=
        congrArg Prod.snd hp_eq
      have hd_real : F.val d.1 (triangulatedSquare.vertex 1) = 5 := EReal.coe_eq_coe_iff.mp hd_val
      simp only [F, genericSquareFiltration,
        PLFiberedFiltration.ofVertexValues_val_vertex] at hd_real
      rcases mem_top_finTwo_three_cases d.1 d.2 with hd | hd | hd <;>
        (rw [hd] at hd_real; dsimp [genericVertexVal] at hd_real; norm_num at hd_real)
    · obtain ⟨b, _, hp_eq⟩ := Multiset.mem_map.mp hess
      exact EReal.coe_ne_top 5 (congrArg Prod.snd hp_eq).symm
  exact ⟨h₀, hgen, hdisj, hchord, hpos_card, hne_diag⟩

private def interiorEdgeVertexVal (w : Fin 4) (σ : Finset (Fin 2)) : ℝ :=
  if σ.card ≤ 1 then
    match w with
    | 0 => 1
    | 1 => if σ = {0} then 0 else 2
    | 2 => 1
    | 3 => if σ = {0} then 2 else 0
  else
    5

private lemma interiorEdgeVertexVal_mono (w : Fin 4) :
    (⊤ : PreAbstractSimplicialComplex (Fin 2)).IsFaceMonotone (interiorEdgeVertexVal w) := by
  rw [PreAbstractSimplicialComplex.isFaceMonotone_iff]
  intro σ τ _ hτne hτσ
  rcases mem_top_finTwo_three_cases σ (hτne.mono hτσ) with rfl | rfl | rfl <;>
    rcases mem_top_finTwo_three_cases τ hτne with rfl | rfl | rfl <;>
    fin_cases w <;>
    first
    | exact absurd hτσ (by decide)
    | (dsimp [interiorEdgeVertexVal]; norm_num)

/-- Concrete non-generic piecewise-linear fibered filtration on `K = ⊤` (`Fin 2`) over
`triangulatedSquare` exhibiting a shared interior-edge swap along `{0, 2}`. -/
noncomputable def interiorEdgeSquareFiltration :
    PLFiberedFiltration (⊤ : PreAbstractSimplicialComplex (Fin 2)) triangulatedSquare :=
  PLFiberedFiltration.ofVertexValues _ _ interiorEdgeVertexVal interiorEdgeVertexVal_mono

/-- **Unconditional Joint-Hypothesis Witness (Non-Generic Interior-Edge & Step 2 Queue Case)**:
`interiorEdgeSquareFiltration` exhibits a non-empty XOR interior-edge swap queue across the shared
diagonal `{0, 2}` of `triangulatedSquare`, satisfies `RepresentsInversionSet` between
`B.vertex 1 ∈ Δ₁ \ {0, 2}` and `B.vertex 3 ∈ Δ₂ \ {0, 2}`, and `stepCellMultiSwap` (`runStep2Queue`)
terminates with a valid `CellRUState` at `B.vertex 3`. -/
theorem exists_interiorEdge_multiSwap_witness :
    let K := (⊤ : PreAbstractSimplicialComplex (Fin 2))
    let idx₀ := PreAbstractSimplicialComplex.finTwoEdgeIndexing
    let F := interiorEdgeSquareFiltration
    let p₁ := triangulatedSquare.vertex 1
    let p₂ := triangulatedSquare.vertex 3
    let labels := step1InteriorEdgeLabels K idx₀ F {0, 1, 2} {0, 2, 3} 0 2
    IsSharedInteriorEdge triangulatedSquare {0, 1, 2} {0, 2, 3} 0 2 ∧
    labels.Nonempty ∧
    RepresentsInversionSet (inducedBundleIndexing K idx₀ F p₁)
      (inducedBundleIndexing K idx₀ F p₂) labels.toList ∧
    ∃ st₁ : CellRUState K 3,
      CellRUState.ValidForPoint K idx₀ F p₁ st₁ ∧
      CellRUState.ValidForPoint K idx₀ F p₂ (stepCellMultiSwap st₁ labels.toList) := by
  let K := (⊤ : PreAbstractSimplicialComplex (Fin 2))
  let idx₀ := PreAbstractSimplicialComplex.finTwoEdgeIndexing
  let F := interiorEdgeSquareFiltration
  let p₁ := triangulatedSquare.vertex 1
  let p₂ := triangulatedSquare.vertex 3
  let σ₀ : K.faces := ⟨{0}, Finset.singleton_nonempty 0⟩
  let σ₁ : K.faces := ⟨{1}, Finset.singleton_nonempty 1⟩
  have h₀ : K.IsFaceCompatibleIndexing idx₀ :=
    PreAbstractSimplicialComplex.IsFiltrationCompatibleIndexing.isFaceCompatibleIndexing
      PreAbstractSimplicialComplex.isFiltrationCompatibleIndexing_finTwoEdgeIndexing
  have hsh := isSharedInteriorEdge_triangulatedSquare
  have hp₁_diff : p₁ ∈ faceRealization triangulatedSquare {0, 1, 2} \
      faceRealization triangulatedSquare {0, 2} :=
    ⟨vertex_mem_faceRealization (by decide), fun hm ↦ by
      have h1 := vertex_mem_faceRealization_iff.mp hm; revert h1; decide⟩
  have hp₂_diff : p₂ ∈ faceRealization triangulatedSquare {0, 2, 3} \
      faceRealization triangulatedSquare {0, 2} :=
    ⟨vertex_mem_faceRealization (by decide), fun hm ↦ by
      have h3 := vertex_mem_faceRealization_iff.mp hm; revert h3; decide⟩
  have h0_lt : idx₀ σ₀ < idx₀ σ₁ := by
    dsimp only [idx₀, σ₀, σ₁]
    rw [PreAbstractSimplicialComplex.finTwoEdgeIndexing_apply,
      PreAbstractSimplicialComplex.finTwoEdgeIndexing_apply]
    decide
  have hswap01 : SwapsAlongInteriorEdge K idx₀ F {0, 1, 2} {0, 2, 3} 0 2 σ₀ σ₁ := by
    rw [swapsAlongInteriorEdge_iff_xor_detected hsh]
    have he03 : ({0, 3} : Finset (Fin 4)) ∈ triangulatedSquare := ⟨by decide, Or.inr (by decide)⟩
    have he23 : ({2, 3} : Finset (Fin 4)) ∈ triangulatedSquare := ⟨by decide, Or.inr (by decide)⟩
    have hnot_det₁ : ¬ IsSegmentDetectedInTriangleFor K idx₀ F {0, 1, 2}
        (triangulatedSquare.vertex 0) (triangulatedSquare.vertex 2) σ₀ σ₁ := by
      rw [isSegmentDetectedInTriangleFor_def]
      rintro ⟨_, ⟨e, he_pow, hdet⟩, _⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he_pow).2
      have ha_mem := (Finset.mem_powersetCard.mp he_pow).1 (Finset.mem_insert_self a {b})
      have hb_mem := (Finset.mem_powersetCard.mp he_pow).1
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      have he_mem : ({a, b} : Finset (Fin 4)) ∈ triangulatedSquare :=
        (isVertexDetectedAlongEdge_def K idx₀ F {a, b} _ σ₀ σ₁ ▸ hdet).1
      have hs := (exists_isVertexDetectedAlongEdge_iff he_mem hab).mp ⟨_, hdet⟩
      rw [swapsAcrossPoints_iff_of_idx₀_lt h0_lt] at hs
      have hle_Δ₁ : ∀ u ∈ ({0, 1, 2} : Finset (Fin 4)),
          F.val σ₀.1 (triangulatedSquare.vertex u) ≤
            F.val σ₁.1 (triangulatedSquare.vertex u) := by
        intro u hu
        dsimp only [F, interiorEdgeSquareFiltration, σ₀, σ₁]
        rw [PLFiberedFiltration.ofVertexValues_val_vertex,
          PLFiberedFiltration.ofVertexValues_val_vertex]
        fin_cases u <;> simp_all [interiorEdgeVertexVal]
      rcases hs with ⟨_, hgt⟩ | ⟨hgt, _⟩
      · exact not_le_of_gt hgt (hle_Δ₁ b hb_mem)
      · exact not_le_of_gt hgt (hle_Δ₁ a ha_mem)
    have hdet₂ : IsSegmentDetectedInTriangleFor K idx₀ F {0, 2, 3}
        (triangulatedSquare.vertex 0) (triangulatedSquare.vertex 2) σ₀ σ₁ := by
      rw [isSegmentDetectedInTriangleFor_def]
      refine ⟨fun hEq ↦ (by decide : (0 : Fin 4) ≠ 2) (triangulatedSquare.vertex_injective hEq),
        ⟨{0, 3}, by decide, by
          rw [isVertexDetectedAlongEdge_def]
          refine ⟨he03, by decide, mem_simplexEqualValueLocus_iff.mpr ⟨?_,
            vertex_mem_faceRealization (by decide)⟩,
            triangulatedSquare.vertex 0, vertex_mem_faceRealization (by decide),
            triangulatedSquare.vertex 3, vertex_mem_faceRealization (by decide),
            (swapsAcrossPoints_iff_of_idx₀_lt h0_lt).mpr (Or.inl ⟨?_, ?_⟩)⟩
          · dsimp only [F, interiorEdgeSquareFiltration, σ₀, σ₁]
            rw [PLFiberedFiltration.ofVertexValues_val_vertex,
              PLFiberedFiltration.ofVertexValues_val_vertex]
            dsimp [interiorEdgeVertexVal]
          · dsimp only [F, interiorEdgeSquareFiltration, σ₀, σ₁]
            rw [PLFiberedFiltration.ofVertexValues_val_vertex,
              PLFiberedFiltration.ofVertexValues_val_vertex]
            dsimp [interiorEdgeVertexVal]; norm_num
          · dsimp only [F, interiorEdgeSquareFiltration, σ₀, σ₁]
            rw [PLFiberedFiltration.ofVertexValues_val_vertex,
              PLFiberedFiltration.ofVertexValues_val_vertex]
            dsimp [interiorEdgeVertexVal]; norm_num⟩,
        ⟨{2, 3}, by decide, by
          rw [isVertexDetectedAlongEdge_def]
          refine ⟨he23, by decide, mem_simplexEqualValueLocus_iff.mpr ⟨?_,
            vertex_mem_faceRealization (by decide)⟩,
            triangulatedSquare.vertex 2, vertex_mem_faceRealization (by decide),
            triangulatedSquare.vertex 3, vertex_mem_faceRealization (by decide),
            (swapsAcrossPoints_iff_of_idx₀_lt h0_lt).mpr (Or.inl ⟨?_, ?_⟩)⟩
          · dsimp only [F, interiorEdgeSquareFiltration, σ₀, σ₁]
            rw [PLFiberedFiltration.ofVertexValues_val_vertex,
              PLFiberedFiltration.ofVertexValues_val_vertex]
            dsimp [interiorEdgeVertexVal]
          · dsimp only [F, interiorEdgeSquareFiltration, σ₀, σ₁]
            rw [PLFiberedFiltration.ofVertexValues_val_vertex,
              PLFiberedFiltration.ofVertexValues_val_vertex]
            dsimp [interiorEdgeVertexVal]; norm_num
          · dsimp only [F, interiorEdgeSquareFiltration, σ₀, σ₁]
            rw [PLFiberedFiltration.ofVertexValues_val_vertex,
              PLFiberedFiltration.ofVertexValues_val_vertex]
            dsimp [interiorEdgeVertexVal]; norm_num⟩⟩
    exact Or.inr ⟨hdet₂, hnot_det₁⟩
  have hmem_lbl : (σ₀, σ₁) ∈ step1InteriorEdgeLabels K idx₀ F {0, 1, 2} {0, 2, 3} 0 2 :=
    (mem_step1InteriorEdgeLabels_iff_swapsAlongInteriorEdge hsh).mpr
      ⟨h0_lt, hswap01⟩
  have hwall : ∀ σ τ : K.faces, SwapsAcrossPoints K idx₀ F σ τ p₁ p₂ →
      SwapsAlongInteriorEdge K idx₀ F {0, 1, 2} {0, 2, 3} 0 2 σ τ := by
    intro σ τ hsw
    have hne : σ ≠ τ := hsw.ne
    have hnot_edge : σ.1 ≠ {0, 1} ∧ τ.1 ≠ {0, 1} := by
      have hlt_edge : ∀ (v : Fin 2) (q : triangulatedSquare.Realization),
          F.val {v} q < F.val {0, 1} q := by
        intro v q
        dsimp only [F]
        rw [interiorEdgeSquareFiltration, PLFiberedFiltration.ofVertexValues_val,
          PLFiberedFiltration.ofVertexValues_val, barycentricExtend_apply, barycentricExtend_apply]
        have hsum1 := AbstractSimplicialComplex.Realization.sum_eq_one triangulatedSquare q
        simp_rw [Finsupp.sum] at hsum1 ⊢
        have hle2 : ∑ w ∈ q.1.support, q.1 w * interiorEdgeVertexVal w {v} ≤
            ∑ w ∈ q.1.support, q.1 w * 2 := by
          refine Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left ?_
            (AbstractSimplicialComplex.Realization.nonneg triangulatedSquare q w)
          fin_cases w <;> fin_cases v <;> (dsimp [interiorEdgeVertexVal]; norm_num)
        have heq5 : ∑ w ∈ q.1.support, q.1 w * interiorEdgeVertexVal w {0, 1} =
            ∑ w ∈ q.1.support, q.1 w * 5 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          fin_cases w <;> dsimp [interiorEdgeVertexVal]
        rw [← Finset.sum_mul, hsum1] at hle2 heq5
        linarith
      refine ⟨fun hσ2 ↦ ?_, fun hτ2 ↦ ?_⟩
      · rcases mem_top_finTwo_three_cases τ.1 τ.2 with hτ | hτ | hτ
        · have h1 := (inducedSimplexIndexing_lt_iff K idx₀ (fun s ↦ F.val s p₁)).mpr
            (Or.inl (hτ ▸ hσ2 ▸ hlt_edge 0 p₁))
          have h2 := (inducedSimplexIndexing_lt_iff K idx₀ (fun s ↦ F.val s p₂)).mpr
            (Or.inl (hτ ▸ hσ2 ▸ hlt_edge 0 p₂))
          rw [swapsAcrossPoints_def, isInvertedPair_iff, inducedBundleIndexing_apply,
            inducedBundleIndexing_apply] at hsw
          rcases hsw with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact lt_asymm ha h1
          · exact lt_asymm hb h2
        · have h1 := (inducedSimplexIndexing_lt_iff K idx₀ (fun s ↦ F.val s p₁)).mpr
            (Or.inl (hτ ▸ hσ2 ▸ hlt_edge 1 p₁))
          have h2 := (inducedSimplexIndexing_lt_iff K idx₀ (fun s ↦ F.val s p₂)).mpr
            (Or.inl (hτ ▸ hσ2 ▸ hlt_edge 1 p₂))
          rw [swapsAcrossPoints_def, isInvertedPair_iff, inducedBundleIndexing_apply,
            inducedBundleIndexing_apply] at hsw
          rcases hsw with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact lt_asymm ha h1
          · exact lt_asymm hb h2
        · exact hne (Subtype.ext (hσ2.trans hτ.symm))
      · rcases mem_top_finTwo_three_cases σ.1 σ.2 with hσ | hσ | hσ
        · have h1 := (inducedSimplexIndexing_lt_iff K idx₀ (fun s ↦ F.val s p₁)).mpr
            (Or.inl (hσ ▸ hτ2 ▸ hlt_edge 0 p₁))
          have h2 := (inducedSimplexIndexing_lt_iff K idx₀ (fun s ↦ F.val s p₂)).mpr
            (Or.inl (hσ ▸ hτ2 ▸ hlt_edge 0 p₂))
          rw [swapsAcrossPoints_def, isInvertedPair_iff, inducedBundleIndexing_apply,
            inducedBundleIndexing_apply] at hsw
          rcases hsw with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact lt_asymm hb h2
          · exact lt_asymm ha h1
        · have h1 := (inducedSimplexIndexing_lt_iff K idx₀ (fun s ↦ F.val s p₁)).mpr
            (Or.inl (hσ ▸ hτ2 ▸ hlt_edge 1 p₁))
          have h2 := (inducedSimplexIndexing_lt_iff K idx₀ (fun s ↦ F.val s p₂)).mpr
            (Or.inl (hσ ▸ hτ2 ▸ hlt_edge 1 p₂))
          rw [swapsAcrossPoints_def, isInvertedPair_iff, inducedBundleIndexing_apply,
            inducedBundleIndexing_apply] at hsw
          rcases hsw with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact lt_asymm hb h2
          · exact lt_asymm ha h1
        · exact hne (Subtype.ext (hσ.trans hτ2.symm))
    rcases mem_top_finTwo_three_cases σ.1 σ.2 with hσ | hσ | hσ
    · rcases mem_top_finTwo_three_cases τ.1 τ.2 with hτ | hτ | hτ
      · exact (hne (Subtype.ext (hσ.trans hτ.symm))).elim
      · have hs : σ = σ₀ := Subtype.ext hσ
        have ht : τ = σ₁ := Subtype.ext hτ
        rwa [hs, ht]
      · exact (hnot_edge.2 hτ).elim
    · rcases mem_top_finTwo_three_cases τ.1 τ.2 with hτ | hτ | hτ
      · have hs : σ = σ₁ := Subtype.ext hσ
        have ht : τ = σ₀ := Subtype.ext hτ
        rw [hs, ht]
        exact swapsAlongInteriorEdge_comm_simplices.mp hswap01
      · exact (hne (Subtype.ext (hσ.trans hτ.symm))).elim
      · exact (hnot_edge.2 hτ).elim
    · exact (hnot_edge.1 hσ).elim
  have hrep := representsInversionSet_step1InteriorEdgeQueue hsh hp₁_diff hp₂_diff hwall
  obtain ⟨st₁, hst₁⟩ := exists_initCellRUState_valid idx₀ F p₁
  exact ⟨hsh, ⟨(σ₀, σ₁), hmem_lbl⟩, hrep, st₁, hst₁, stepCellMultiSwap_valid h₀ hst₁ hrep⟩

end ConcreteWitnesses

end Papers.arxiv_2210_06424
