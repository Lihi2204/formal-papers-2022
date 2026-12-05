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

public import Papers.arxiv_2210_06424.PolyhedralSubdivision
public import Papers.arxiv_2210_06424.AppendixTranspositions

/-!
# Edge/Segment Swap Detection, Triangle Swap Characterizations, and Step 1 Dictionary Updates

This module formalizes the non-generic swap geometry, vertex and line-segment detection along the
$1$-skeleton of a triangulated base space $B$, both parts of the line-segment swap characterization
lemma, and the modified Step 1 dictionary and XOR interior-edge labeling algorithm from Appendix A
(Sections A.1.1 and A.1.2) of Abigail Hickok, *Computing Persistence Diagram Bundles*
(`arXiv:2210.06424v2`), under standard Lean axioms.

## Main declarations

* **Relative-order swaps along chords and interior edges**:
  `Papers.arxiv_2210_06424.SwapsAcrossPoints`,
  `Papers.arxiv_2210_06424.IsTriangleChord`,
  `Papers.arxiv_2210_06424.IsTriangleChord.unique_triangle`,
  `Papers.arxiv_2210_06424.SwapsAlongChord`,
  `Papers.arxiv_2210_06424.IsSharedInteriorEdge`, and
  `Papers.arxiv_2210_06424.SwapsAlongInteriorEdge`.
* **Edge and triangle detection and line-segment swap characterizations**:
  `Papers.arxiv_2210_06424.IsVertexDetectedAlongEdge`,
  `Papers.arxiv_2210_06424.exists_isVertexDetectedAlongEdge_iff`,
  `Papers.arxiv_2210_06424.existsUnique_isVertexDetectedAlongEdge_of_swaps`,
  `Papers.arxiv_2210_06424.IsSegmentDetectedInTriangleFor`,
  `Papers.arxiv_2210_06424.IsSegmentDetectedInTriangle`,
  `Papers.arxiv_2210_06424.swapsAlongChord_iff_isSegmentDetectedInTriangleFor`, and
  `Papers.arxiv_2210_06424.swapsAlongInteriorEdge_iff_xor_detected`.
* **Modified Step 1 dictionaries and XOR interior-edge labels**:
  `Papers.arxiv_2210_06424.step1Dict1`,
  `Papers.arxiv_2210_06424.step1Dict2`,
  `Papers.arxiv_2210_06424.step1Dict3`,
  `Papers.arxiv_2210_06424.togglePair`,
  `Papers.arxiv_2210_06424.step1InteriorEdgeLabels`,
  `Papers.arxiv_2210_06424.mem_step1Dict2_iff_swapsAlongChord`,
  `Papers.arxiv_2210_06424.mem_step1InteriorEdgeLabels_iff_swapsAlongInteriorEdge`, and
  `Papers.arxiv_2210_06424.representsInversionSet_step1InteriorEdgeQueue`.

## Source correspondence

* `arXiv:2210.06424v2`, `appendix.tex` L4–53 and L54–125: swaps along chords and interior edges,
  vertex detection
  along edges, segment detection in triangles, and full characterization of swaps in both cases.
* `arXiv:2210.06424v2`, `appendix.tex` L147–183: dictionaries
  $\mathcal{D}_1, \mathcal{D}_2, \mathcal{D}_3$ and the XOR interior-edge toggle producing the
  inversion queue consumed by Step 2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_06424

open Set

/-! ### Relative-order swaps across points, chords, and shared interior edges -/

section SwapDefinitions

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- Two simplices `σ, τ : K.faces` swap relative order between base points `p₁, p₂ : B.Realization`
when $(\mathrm{idx}_f(\sigma, p_1) - \mathrm{idx}_f(\tau, p_1))
(\mathrm{idx}_f(\sigma, p_2) - \mathrm{idx}_f(\tau, p_2)) < 0$. -/
def SwapsAcrossPoints (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W}
    {n : ℕ} (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) (σ τ : K.faces)
    (p₁ p₂ : B.Realization) : Prop :=
  IsInvertedPair (inducedBundleIndexing K idx₀ F p₁) (inducedBundleIndexing K idx₀ F p₂) σ τ

theorem swapsAcrossPoints_def (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (σ τ : K.faces) (p₁ p₂ : B.Realization) :
    SwapsAcrossPoints K idx₀ F σ τ p₁ p₂ =
      IsInvertedPair (inducedBundleIndexing K idx₀ F p₁)
        (inducedBundleIndexing K idx₀ F p₂) σ τ := by rfl

theorem swapsAcrossPoints_comm_simplices {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {σ τ : K.faces} {p₁ p₂ : B.Realization} :
    SwapsAcrossPoints K idx₀ F σ τ p₁ p₂ ↔ SwapsAcrossPoints K idx₀ F τ σ p₁ p₂ :=
  isInvertedPair_comm

theorem swapsAcrossPoints_comm_points {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {σ τ : K.faces} {p₁ p₂ : B.Realization} :
    SwapsAcrossPoints K idx₀ F σ τ p₁ p₂ ↔ SwapsAcrossPoints K idx₀ F σ τ p₂ p₁ := by
  simp only [SwapsAcrossPoints, isInvertedPair_iff, and_comm, or_comm]

theorem SwapsAcrossPoints.ne {n : ℕ} {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B}
    {σ τ : K.faces} {p₁ p₂ : B.Realization} (h : SwapsAcrossPoints K idx₀ F σ τ p₁ p₂) :
    σ ≠ τ :=
  IsInvertedPair.ne h

/-- When `idx₀ σ < idx₀ τ`, `inducedBundleIndexing` places `σ` before `τ` at `p` iff
`F.val σ.1 p ≤ F.val τ.1 p`, and `τ` before `σ` iff `F.val τ.1 p < F.val σ.1 p`. -/
theorem inducedBundleIndexing_lt_iff_of_idx₀_lt {n : ℕ} {idx₀ : SimplexIndexing K n}
    (F : PLFiberedFiltration K B) {σ τ : K.faces} (h₀ : idx₀ σ < idx₀ τ) (p : B.Realization) :
    (inducedBundleIndexing K idx₀ F p σ < inducedBundleIndexing K idx₀ F p τ ↔
      F.val σ.1 p ≤ F.val τ.1 p) ∧
    (inducedBundleIndexing K idx₀ F p τ < inducedBundleIndexing K idx₀ F p σ ↔
      F.val τ.1 p < F.val σ.1 p) := by
  have hnot : ¬ idx₀ τ < idx₀ σ := lt_asymm h₀
  simp [inducedBundleIndexing_apply, inducedSimplexIndexing_lt_iff, h₀, hnot, le_iff_lt_or_eq]

/-- Explicit filtration-inequality criterion for `SwapsAcrossPoints` when `idx₀ σ < idx₀ τ`. -/
theorem swapsAcrossPoints_iff_of_idx₀_lt {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {σ τ : K.faces} (h₀ : idx₀ σ < idx₀ τ)
    {p₁ p₂ : B.Realization} :
    SwapsAcrossPoints K idx₀ F σ τ p₁ p₂ ↔
      (F.val σ.1 p₁ ≤ F.val τ.1 p₁ ∧ F.val τ.1 p₂ < F.val σ.1 p₂) ∨
      (F.val τ.1 p₁ < F.val σ.1 p₁ ∧ F.val σ.1 p₂ ≤ F.val τ.1 p₂) := by
  rw [SwapsAcrossPoints, isInvertedPair_iff,
    (inducedBundleIndexing_lt_iff_of_idx₀_lt F h₀ p₁).1,
    (inducedBundleIndexing_lt_iff_of_idx₀_lt F h₀ p₁).2,
    (inducedBundleIndexing_lt_iff_of_idx₀_lt F h₀ p₂).1,
    (inducedBundleIndexing_lt_iff_of_idx₀_lt F h₀ p₂).2]

/-- A pair of distinct boundary points `v, w ∈ faceBoundary B Δ` forms an interior chord of a
triangle `Δ ∈ B` (`Δ.card = 3`) if `v` and `w` do not both lie on any single edge of `Δ`. -/
def IsTriangleChord (B : AbstractSimplicialComplex W) (Δ : Finset W)
    (v w : B.Realization) : Prop :=
  Δ ∈ B ∧ Δ.card = 3 ∧ v ≠ w ∧ v ∈ faceBoundary B Δ ∧ w ∈ faceBoundary B Δ ∧
    ∀ e ∈ Δ.powersetCard 2, ¬ (v ∈ faceRealization B e ∧ w ∈ faceRealization B e)

theorem isTriangleChord_def (B : AbstractSimplicialComplex W) (Δ : Finset W)
    (v w : B.Realization) :
    IsTriangleChord B Δ v w =
      (Δ ∈ B ∧ Δ.card = 3 ∧ v ≠ w ∧ v ∈ faceBoundary B Δ ∧ w ∈ faceBoundary B Δ ∧
        ∀ e ∈ Δ.powersetCard 2, ¬ (v ∈ faceRealization B e ∧ w ∈ faceRealization B e)) := by rfl

theorem IsTriangleChord.mem {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) : Δ ∈ B := hc.1

theorem IsTriangleChord.card_eq {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) : Δ.card = 3 := hc.2.1

theorem IsTriangleChord.ne {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) : v ≠ w := hc.2.2.1

theorem IsTriangleChord.left_mem_faceBoundary {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) : v ∈ faceBoundary B Δ := hc.2.2.2.1

theorem IsTriangleChord.right_mem_faceBoundary {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) : w ∈ faceBoundary B Δ := hc.2.2.2.2.1

theorem IsTriangleChord.not_both_mem_edge {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) :
    ∀ e ∈ Δ.powersetCard 2, ¬ (v ∈ faceRealization B e ∧ w ∈ faceRealization B e) :=
  hc.2.2.2.2.2

/-- The midpoint of any triangle chord lies in the open interior `faceInterior B Δ`. -/
theorem IsTriangleChord.midpoint_mem_faceInterior {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) :
    realizationLineMap hc.mem (faceBoundary_subset_faceRealization hc.left_mem_faceBoundary)
      (faceBoundary_subset_faceRealization hc.right_mem_faceBoundary)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) ∈ faceInterior B Δ := by
  classical
  rw [mem_faceInterior_iff_forall_pos]
  have hv_face := faceBoundary_subset_faceRealization hc.left_mem_faceBoundary
  have hw_face := faceBoundary_subset_faceRealization hc.right_mem_faceBoundary
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · simp only [realizationLineMap_apply]
    have hvu_nn := AbstractSimplicialComplex.Realization.nonneg B v u
    have hwu_nn := AbstractSimplicialComplex.Realization.nonneg B w u
    by_contra hle
    have hvu0 : v.1 u = 0 := by linarith
    have hwu0 : w.1 u = 0 := by linarith
    have he_pow : Δ.erase u ∈ Δ.powersetCard 2 :=
      Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset u Δ, by rw [Finset.card_erase_of_mem hu, hc.card_eq]⟩
    apply hc.not_both_mem_edge (Δ.erase u) he_pow
    refine ⟨mem_faceRealization_iff.mpr fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxu ↦ Finsupp.mem_support_iff.mp hx (hxu ▸ hvu0), mem_faceRealization_iff.mp hv_face hx⟩,
      mem_faceRealization_iff.mpr fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun hxu ↦ Finsupp.mem_support_iff.mp hx (hxu ▸ hwu0),
        mem_faceRealization_iff.mp hw_face hx⟩⟩
  · simp only [realizationLineMap_apply,
      mem_faceRealization_iff_forall_eq_zero.mp hv_face u hu,
      mem_faceRealization_iff_forall_eq_zero.mp hw_face u hu, mul_zero, add_zero]

/-- A triangle chord `(v, w)` is contained in a **unique** triangle `Δ ∈ B`, and `v` and `w`
cannot both be vertices of `B` (so `(v, w)` is not an edge of `B`). -/
theorem IsTriangleChord.unique_triangle {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) :
    (∀ Δ' ∈ B, Δ'.card = 3 → realizationSegment B v w ⊆ faceRealization B Δ' → Δ' = Δ) ∧
    ¬ ∃ a b : W, v = B.vertex a ∧ w = B.vertex b := by
  classical
  refine ⟨fun Δ' _ hcard' hseg ↦ ?_, ?_⟩
  · let m := realizationLineMap hc.mem
      (faceBoundary_subset_faceRealization hc.left_mem_faceBoundary)
      (faceBoundary_subset_faceRealization hc.right_mem_faceBoundary)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hm_int : m ∈ faceInterior B Δ := hc.midpoint_mem_faceInterior
    have hm_seg : m ∈ realizationSegment B v w :=
      realizationLineMap_mem_realizationSegment hc.mem _ _ _ _
    have hsub : Δ ⊆ Δ' :=
      (mem_faceInterior_iff.mp hm_int) ▸ mem_faceRealization_iff.mp (hseg hm_seg)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard', hc.card_eq])).symm
  · rintro ⟨a, b, rfl, rfl⟩
    have haΔ : a ∈ Δ := vertex_mem_faceRealization_iff.mp
      (faceBoundary_subset_faceRealization hc.left_mem_faceBoundary)
    have hbΔ : b ∈ Δ := vertex_mem_faceRealization_iff.mp
      (faceBoundary_subset_faceRealization hc.right_mem_faceBoundary)
    have hab : a ≠ b := fun hEq ↦ hc.ne (hEq ▸ rfl)
    have he : ({a, b} : Finset W) ∈ Δ.powersetCard 2 :=
      Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨haΔ, Finset.singleton_subset_iff.mpr hbΔ⟩,
          Finset.card_pair hab⟩
    exact hc.not_both_mem_edge {a, b} he
      ⟨vertex_mem_faceRealization (by simp), vertex_mem_faceRealization (by simp)⟩

/-- A pair `(σ, τ)` swaps along a chord `(v, w)` in triangle `Δ` when $I(\sigma, \tau) \cap \Delta$
equals `realizationSegment B v w` and subdivides `Δ \ [v, w]` into two nonempty disjoint regions
`Q₁, Q₂` across which `(σ, τ)` swaps relative order. -/
def SwapsAlongChord (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W}
    {n : ℕ} (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) (Δ : Finset W)
    (v w : B.Realization) (σ τ : K.faces) : Prop :=
  simplexEqualValueLocus F σ.1 τ.1 Δ = realizationSegment B v w ∧
    ∃ Q₁ Q₂ : Set B.Realization,
      Q₁.Nonempty ∧ Q₂.Nonempty ∧ Disjoint Q₁ Q₂ ∧
      faceRealization B Δ \ realizationSegment B v w = Q₁ ∪ Q₂ ∧
      ∀ p₁ ∈ Q₁, ∀ p₂ ∈ Q₂, SwapsAcrossPoints K idx₀ F σ τ p₁ p₂

theorem swapsAlongChord_def (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W}
    {n : ℕ} (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) (Δ : Finset W)
    (v w : B.Realization) (σ τ : K.faces) :
    SwapsAlongChord K idx₀ F Δ v w σ τ =
      (simplexEqualValueLocus F σ.1 τ.1 Δ = realizationSegment B v w ∧
        ∃ Q₁ Q₂ : Set B.Realization,
          Q₁.Nonempty ∧ Q₂.Nonempty ∧ Disjoint Q₁ Q₂ ∧
          faceRealization B Δ \ realizationSegment B v w = Q₁ ∪ Q₂ ∧
          ∀ p₁ ∈ Q₁, ∀ p₂ ∈ Q₂, SwapsAcrossPoints K idx₀ F σ τ p₁ p₂) := by rfl

theorem swapsAlongChord_comm_simplices {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {Δ : Finset W} {v w : B.Realization} {σ τ : K.faces} :
    SwapsAlongChord K idx₀ F Δ v w σ τ ↔ SwapsAlongChord K idx₀ F Δ v w τ σ := by
  simp only [SwapsAlongChord, simplexEqualValueLocus_comm F σ.1 τ.1 Δ]
  refine ⟨fun ⟨hseg, Q₁, Q₂, h1, h2, hdisj, hunion, hswap⟩ ↦
      ⟨hseg, Q₁, Q₂, h1, h2, hdisj, hunion,
        fun p₁ hp₁ p₂ hp₂ ↦ swapsAcrossPoints_comm_simplices.mp (hswap p₁ hp₁ p₂ hp₂)⟩,
    fun ⟨hseg, Q₁, Q₂, h1, h2, hdisj, hunion, hswap⟩ ↦
      ⟨hseg, Q₁, Q₂, h1, h2, hdisj, hunion,
        fun p₁ hp₁ p₂ hp₂ ↦ swapsAcrossPoints_comm_simplices.mp (hswap p₁ hp₁ p₂ hp₂)⟩⟩

private lemma not_three_vertices_mem_segment {a b c : W} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (v w : B.Realization) :
    ¬ (B.vertex a ∈ realizationSegment B v w ∧
       B.vertex b ∈ realizationSegment B v w ∧
       B.vertex c ∈ realizationSegment B v w) := by
  have h_end : ∀ z : W, B.vertex z ∈ realizationSegment B v w →
      v = B.vertex z ∨ w = B.vertex z := by
    intro z hz_mem
    rcases mem_realizationSegment_iff.mp hz_mem with ⟨α, β, hα, hβ, hαβ, hz⟩
    have hcoord : α * v.1 z + β * w.1 z = 1 := by
      simpa using congrArg (fun f : W →₀ ℝ ↦ f z) hz
    have hv_le : v.1 z ≤ 1 := AbstractSimplicialComplex.Realization.le_one B v z
    have hw_le : w.1 z ≤ 1 := AbstractSimplicialComplex.Realization.le_one B w z
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hw1 : w.1 z = 1 := by nlinarith
      exact Or.inr ((AbstractSimplicialComplex.Realization.eq_vertex_iff B w z).mpr hw1)
    · have hv1 : v.1 z = 1 := by nlinarith
      exact Or.inl ((AbstractSimplicialComplex.Realization.eq_vertex_iff B v z).mpr hv1)
  rintro ⟨ha, hb, hc⟩
  rcases h_end a ha with hva | hwa <;>
    rcases h_end b hb with hvb | hwb <;>
    rcases h_end c hc with hvc | hwc
  · exact hab (B.vertex_injective (hva.symm.trans hvb))
  · exact hab (B.vertex_injective (hva.symm.trans hvb))
  · exact hac (B.vertex_injective (hva.symm.trans hvc))
  · exact hbc (B.vertex_injective (hwb.symm.trans hwc))
  · exact hbc (B.vertex_injective (hvb.symm.trans hvc))
  · exact hac (B.vertex_injective (hwa.symm.trans hwc))
  · exact hab (B.vertex_injective (hwa.symm.trans hwb))
  · exact hab (B.vertex_injective (hwa.symm.trans hwb))

/-- For any triangle chord `IsTriangleChord B Δ v w`, `SwapsAlongChord` holds if and only if
`simplexEqualValueLocus F σ.1 τ.1 Δ = realizationSegment B v w`. -/
theorem swapsAlongChord_iff_simplexEqualValueLocus_eq {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) {σ τ : K.faces} :
    SwapsAlongChord K idx₀ F Δ v w σ τ ↔
      simplexEqualValueLocus F σ.1 τ.1 Δ = realizationSegment B v w := by
  refine ⟨fun h ↦ h.1, fun hseg ↦ ⟨hseg, ?_⟩⟩
  let Q₁ : Set B.Realization := {p ∈ faceRealization B Δ | F.val σ.1 p < F.val τ.1 p}
  let Q₂ : Set B.Realization := {p ∈ faceRealization B Δ | F.val τ.1 p < F.val σ.1 p}
  let h : B.Realization → ℝ := fun p ↦ F.val σ.1 p - F.val τ.1 p
  have hh : IsSimplicialPiecewiseLinear B h := F.isSimplicialPiecewiseLinear_sub σ.2 τ.2
  let m := realizationLineMap hc.mem
    (faceBoundary_subset_faceRealization hc.left_mem_faceBoundary)
    (faceBoundary_subset_faceRealization hc.right_mem_faceBoundary)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hm_int : m ∈ faceInterior B Δ := hc.midpoint_mem_faceInterior
  have hm_zero : h m = 0 := by
    have hm_mem : m ∈ simplexEqualValueLocus F σ.1 τ.1 Δ :=
      hseg ▸ realizationLineMap_mem_realizationSegment hc.mem _ _ _ _
    exact sub_eq_zero.mpr (mem_simplexEqualValueLocus_iff.mp hm_mem).1
  have hm_sum : ∑ u ∈ Δ, m.1 u * h (B.vertex u) = 0 :=
    (hh.eq_sum_of_mem_faceRealization (faceInterior_subset_faceRealization hm_int)).symm.trans
      hm_zero
  have hnot_all_zero : ¬ ∀ u ∈ Δ, h (B.vertex u) = 0 := by
    intro hall
    classical
    obtain ⟨a, b, c, hab, hac, hbc, hΔ_eq⟩ := Finset.card_eq_three.mp hc.card_eq
    apply not_three_vertices_mem_segment (B := B) hab hac hbc v w
    have hmem : ∀ u ∈ Δ, B.vertex u ∈ realizationSegment B v w := fun u hu ↦ by
      rw [← hseg]
      exact mem_simplexEqualValueLocus_iff.mpr
        ⟨sub_eq_zero.mp (hall u hu), vertex_mem_faceRealization hu⟩
    exact ⟨hmem a (hΔ_eq ▸ by simp), hmem b (hΔ_eq ▸ by simp), hmem c (hΔ_eq ▸ by simp)⟩
  have hQ₁_ne : Q₁.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hge : ∀ u ∈ Δ, 0 ≤ h (B.vertex u) := fun u hu ↦ by
      by_contra hlt
      have hmem : B.vertex u ∈ Q₁ := ⟨vertex_mem_faceRealization hu, by linarith⟩
      rw [hemp] at hmem; exact hmem
    apply hnot_all_zero
    intro u hu
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
      mul_nonneg (AbstractSimplicialComplex.Realization.nonneg B m x) (hge x hx)).mp hm_sum u hu
    exact (mul_eq_zero.mp hterm0).resolve_left
      ((mem_faceInterior_iff_forall_pos.mp hm_int).1 u hu).ne'
  have hQ₂_ne : Q₂.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hle : ∀ u ∈ Δ, h (B.vertex u) ≤ 0 := fun u hu ↦ by
      by_contra hgt
      have hmem : B.vertex u ∈ Q₂ := ⟨vertex_mem_faceRealization hu, by linarith⟩
      rw [hemp] at hmem; exact hmem
    apply hnot_all_zero
    intro u hu
    have hsum_neg : ∑ x ∈ Δ, m.1 x * (-h (B.vertex x)) = 0 := by
      simpa [Finset.sum_neg_distrib] using congrArg Neg.neg hm_sum
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦
      mul_nonneg (AbstractSimplicialComplex.Realization.nonneg B m x)
        (neg_nonneg.mpr (hle x hx))).mp hsum_neg u hu
    exact neg_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left
      ((mem_faceInterior_iff_forall_pos.mp hm_int).1 u hu).ne')
  refine ⟨Q₁, Q₂, hQ₁_ne, hQ₂_ne,
    disjoint_left.mpr fun _ h₁ h₂ ↦ lt_asymm h₁.2 h₂.2, ?_, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  · ext p
    simp only [mem_sdiff, mem_union, Q₁, Q₂]
    rw [← hseg, mem_simplexEqualValueLocus_iff]
    refine ⟨fun ⟨hpΔ, hnot⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy (F.val σ.1 p) (F.val τ.1 p) with hlt | heq | hgt
      · exact Or.inl ⟨hpΔ, hlt⟩
      · exact (hnot ⟨heq, hpΔ⟩).elim
      · exact Or.inr ⟨hpΔ, hgt⟩
    · rintro (⟨hpΔ, hlt⟩ | ⟨hpΔ, hgt⟩)
      · exact ⟨hpΔ, fun ⟨heq, _⟩ ↦ (ne_of_lt hlt) heq⟩
      · exact ⟨hpΔ, fun ⟨heq, _⟩ ↦ (ne_of_gt hgt) heq⟩
  · rw [SwapsAcrossPoints, isInvertedPair_iff, inducedBundleIndexing_apply,
      inducedBundleIndexing_apply]
    exact Or.inl ⟨(inducedSimplexIndexing_lt_iff K idx₀ _).mpr (Or.inl hp₁.2),
      (inducedSimplexIndexing_lt_iff K idx₀ _).mpr (Or.inl hp₂.2)⟩

/-- Predicate that two triangles `Δ₁, Δ₂ ∈ B` (`Δ₁.card = Δ₂.card = 3`) share an interior edge
`{v, w}` (`v ≠ w`, `Δ₁ ∩ Δ₂ = {v, w}`). -/
def IsSharedInteriorEdge [DecidableEq W] (B : AbstractSimplicialComplex W) (Δ₁ Δ₂ : Finset W)
    (v w : W) : Prop :=
  Δ₁ ∈ B ∧ Δ₂ ∈ B ∧ Δ₁.card = 3 ∧ Δ₂.card = 3 ∧ v ≠ w ∧ Δ₁ ∩ Δ₂ = {v, w}

theorem isSharedInteriorEdge_def [DecidableEq W] (B : AbstractSimplicialComplex W)
    (Δ₁ Δ₂ : Finset W) (v w : W) :
    IsSharedInteriorEdge B Δ₁ Δ₂ v w =
      (Δ₁ ∈ B ∧ Δ₂ ∈ B ∧ Δ₁.card = 3 ∧ Δ₂.card = 3 ∧ v ≠ w ∧ Δ₁ ∩ Δ₂ = {v, w}) := by rfl

/-- A pair `(σ, τ)` swaps along a shared interior edge `{v, w}` between adjacent triangles
`Δ₁` and `Δ₂` when `{v, w} ⊆ I(σ, τ)` and `(σ, τ)` has opposite relative orders across
`Δ₁ \ {v, w}` and `Δ₂ \ {v, w}`. -/
def SwapsAlongInteriorEdge [DecidableEq W] (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (Δ₁ Δ₂ : Finset W) (v w : W) (σ τ : K.faces) : Prop :=
  faceRealization B {v, w} ⊆
      simplexEqualValueLocus F σ.1 τ.1 Δ₁ ∩ simplexEqualValueLocus F σ.1 τ.1 Δ₂ ∧
    ∀ p₁ ∈ faceRealization B Δ₁ \ faceRealization B {v, w},
      ∀ p₂ ∈ faceRealization B Δ₂ \ faceRealization B {v, w},
        SwapsAcrossPoints K idx₀ F σ τ p₁ p₂

theorem swapsAlongInteriorEdge_comm_simplices [DecidableEq W] {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B} {Δ₁ Δ₂ : Finset W} {v w : W}
    {σ τ : K.faces} :
    SwapsAlongInteriorEdge K idx₀ F Δ₁ Δ₂ v w σ τ ↔
      SwapsAlongInteriorEdge K idx₀ F Δ₁ Δ₂ v w τ σ := by
  simp only [SwapsAlongInteriorEdge, simplexEqualValueLocus_comm F σ.1 τ.1]
  refine ⟨fun ⟨he, hswap⟩ ↦
      ⟨he, fun p₁ hp₁ p₂ hp₂ ↦ swapsAcrossPoints_comm_simplices.mp (hswap p₁ hp₁ p₂ hp₂)⟩,
    fun ⟨he, hswap⟩ ↦
      ⟨he, fun p₁ hp₁ p₂ hp₂ ↦ swapsAcrossPoints_comm_simplices.mp (hswap p₁ hp₁ p₂ hp₂)⟩⟩

end SwapDefinitions

/-! ### Vertex and segment detection and the two-part line-segment swap lemma -/

section DetectionAndLemma

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- A vertex `v : B.Realization` is detected along an edge `e ∈ B` (`e.card = 2`) for `(σ, τ)`
when `v ∈ I(σ, τ) ∩ e` and the relative order of `(σ, τ)` changes along `e`. -/
def IsVertexDetectedAlongEdge (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (e : Finset W) (v : B.Realization) (σ τ : K.faces) : Prop :=
  e ∈ B ∧ e.card = 2 ∧ v ∈ simplexEqualValueLocus F σ.1 τ.1 e ∧
    ∃ p₁ ∈ faceRealization B e, ∃ p₂ ∈ faceRealization B e,
      SwapsAcrossPoints K idx₀ F σ τ p₁ p₂

theorem isVertexDetectedAlongEdge_def (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (e : Finset W) (v : B.Realization) (σ τ : K.faces) :
    IsVertexDetectedAlongEdge K idx₀ F e v σ τ =
      (e ∈ B ∧ e.card = 2 ∧ v ∈ simplexEqualValueLocus F σ.1 τ.1 e ∧
        ∃ p₁ ∈ faceRealization B e, ∃ p₂ ∈ faceRealization B e,
          SwapsAcrossPoints K idx₀ F σ τ p₁ p₂) := by rfl

theorem isVertexDetectedAlongEdge_comm {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {e : Finset W} {v : B.Realization} {σ τ : K.faces} :
    IsVertexDetectedAlongEdge K idx₀ F e v σ τ ↔
      IsVertexDetectedAlongEdge K idx₀ F e v τ σ := by
  simp only [IsVertexDetectedAlongEdge, simplexEqualValueLocus_comm F σ.1 τ.1 e]
  refine ⟨fun ⟨he, hc, hv, p₁, hp₁, p₂, hp₂, hs⟩ ↦
      ⟨he, hc, hv, p₁, hp₁, p₂, hp₂, swapsAcrossPoints_comm_simplices.mp hs⟩,
    fun ⟨he, hc, hv, p₁, hp₁, p₂, hp₂, hs⟩ ↦
      ⟨he, hc, hv, p₁, hp₁, p₂, hp₂, swapsAcrossPoints_comm_simplices.mp hs⟩⟩

private lemma swaps_endpoints_iff_exists_on_pair [DecidableEq W] {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B} {a b : W} (hab : a ≠ b)
    {σ τ : K.faces} (h₀ : idx₀ σ < idx₀ τ) :
    (∃ p₁ ∈ faceRealization B {a, b}, ∃ p₂ ∈ faceRealization B {a, b},
      SwapsAcrossPoints K idx₀ F σ τ p₁ p₂) ↔
      SwapsAcrossPoints K idx₀ F σ τ (B.vertex a) (B.vertex b) := by
  refine ⟨?_, fun hs ↦ ⟨B.vertex a, vertex_mem_faceRealization (by simp),
    B.vertex b, vertex_mem_faceRealization (by simp), hs⟩⟩
  rintro ⟨p₁, hp₁, p₂, hp₂, hs⟩
  let h : B.Realization → ℝ := fun p ↦ F.val σ.1 p - F.val τ.1 p
  have hh : IsSimplicialPiecewiseLinear B h := F.isSimplicialPiecewiseLinear_sub σ.2 τ.2
  have hex : (∃ q₁ ∈ faceRealization B {a, b}, h q₁ ≤ 0) ∧
      (∃ q₂ ∈ faceRealization B {a, b}, 0 < h q₂) := by
    rcases (swapsAcrossPoints_iff_of_idx₀_lt h₀).mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨p₁, hp₁, sub_nonpos.mpr h1⟩, ⟨p₂, hp₂, sub_pos.mpr h2⟩⟩
    · exact ⟨⟨p₂, hp₂, sub_nonpos.mpr h2⟩, ⟨p₁, hp₁, sub_pos.mpr h1⟩⟩
  rcases hex with ⟨⟨q₁, hq₁, hle⟩, ⟨q₂, hq₂, hgt⟩⟩
  rw [swapsAcrossPoints_iff_of_idx₀_lt h₀]
  have hsum1 := sum_faceRealization_eq_one hq₁
  rw [Finset.sum_pair hab] at hsum1
  have hval1 := hh.eq_sum_of_mem_faceRealization hq₁
  rw [Finset.sum_pair hab] at hval1
  have hval2 := hh.eq_sum_of_mem_faceRealization hq₂
  rw [Finset.sum_pair hab] at hval2
  have hq₁a := AbstractSimplicialComplex.Realization.nonneg B q₁ a
  have hq₁b := AbstractSimplicialComplex.Realization.nonneg B q₁ b
  have hq₂a := AbstractSimplicialComplex.Realization.nonneg B q₂ a
  have hq₂b := AbstractSimplicialComplex.Realization.nonneg B q₂ b
  have hnot_both_le : ¬ (h (B.vertex a) ≤ 0 ∧ h (B.vertex b) ≤ 0) := by
    rintro ⟨ha, hb⟩
    linarith [mul_nonpos_of_nonneg_of_nonpos hq₂a ha, mul_nonpos_of_nonneg_of_nonpos hq₂b hb]
  have hnot_both_pos : ¬ (0 < h (B.vertex a) ∧ 0 < h (B.vertex b)) := by
    rintro ⟨ha, hb⟩
    rcases eq_or_lt_of_le hq₁a with h0 | hpos
    · have : q₁.1 b = 1 := by linarith
      nlinarith
    · linarith [mul_pos hpos ha, mul_nonneg hq₁b hb.le]
  by_cases ha : h (B.vertex a) ≤ 0
  · have hb : 0 < h (B.vertex b) := not_le.mp fun hb ↦ hnot_both_le ⟨ha, hb⟩
    exact Or.inl ⟨by dsimp [h] at ha; linarith, by dsimp [h] at hb; linarith⟩
  · have ha' : 0 < h (B.vertex a) := not_le.mp ha
    have hb : h (B.vertex b) ≤ 0 := le_of_not_gt fun hb ↦ hnot_both_pos ⟨ha', hb⟩
    exact Or.inr ⟨by dsimp [h] at ha'; linarith, by dsimp [h] at hb; linarith⟩

private lemma singleton_zeroLocus_of_le_of_pos [DecidableEq W]
    {F : PLFiberedFiltration K B} {a b : W} (hab_mem : ({a, b} : Finset W) ∈ B) {σ τ : K.faces}
    (ha : F.val σ.1 (B.vertex a) ≤ F.val τ.1 (B.vertex a))
    (hb : F.val τ.1 (B.vertex b) < F.val σ.1 (B.vertex b)) :
    ∃ x : B.Realization, x ≠ B.vertex b ∧
      simplexEqualValueLocus F σ.1 τ.1 {a, b} = {x} ∧
      (F.val σ.1 (B.vertex a) = F.val τ.1 (B.vertex a) → x = B.vertex a) ∧
      (F.val σ.1 (B.vertex a) < F.val τ.1 (B.vertex a) → x ∈ faceInterior B {a, b}) := by
  let h : B.Realization → ℝ := fun p ↦ F.val σ.1 p - F.val τ.1 p
  have hh : IsSimplicialPiecewiseLinear B h := F.isSimplicialPiecewiseLinear_sub σ.2 τ.2
  have hb_pos : 0 < h (B.vertex b) := sub_pos.mpr hb
  rcases eq_or_lt_of_le ha with heq | hlt
  · have ha0 : h (B.vertex a) = 0 := sub_eq_zero.mpr heq
    refine ⟨B.vertex a, fun hEq ↦ ?_, ?_, fun _ ↦ rfl, fun hlt' ↦ (ne_of_lt hlt' heq).elim⟩
    · rw [hEq] at ha0; linarith
    · rw [simplexEqualValueLocus_eq_simplexZeroLocus]
      exact simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero hh ha0 hb_pos.ne'
  · have ha_neg : h (B.vertex a) < 0 := sub_neg.mpr hlt
    have hneg : h (B.vertex a) * h (B.vertex b) < 0 := mul_neg_of_neg_of_pos ha_neg hb_pos
    refine ⟨edgeZeroPoint (h := h) hab_mem hneg, edgeZeroPoint_ne_vertex hab_mem hneg b, ?_,
      fun heq ↦ (ne_of_lt hlt heq).elim, fun _ ↦ edgeZeroPoint_mem_faceInterior hab_mem hneg⟩
    rw [simplexEqualValueLocus_eq_simplexZeroLocus]
    exact simplexZeroLocus_pair_eq_singleton_edgeZeroPoint hh hab_mem hneg

/-- **Endpoint Swap Equivalence**: a vertex is detected along an edge `{a, b} ∈ B` (`a ≠ b`) for
`(σ, τ)` if and only if `σ` and `τ` have opposite relative orders at `B.vertex a` and
`B.vertex b`. -/
theorem exists_isVertexDetectedAlongEdge_iff [DecidableEq W] {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B} {a b : W}
    (hab_mem : ({a, b} : Finset W) ∈ B) (hab : a ≠ b) {σ τ : K.faces} :
    (∃ v : B.Realization, IsVertexDetectedAlongEdge K idx₀ F {a, b} v σ τ) ↔
      SwapsAcrossPoints K idx₀ F σ τ (B.vertex a) (B.vertex b) := by
  by_cases hστ : σ = τ
  · subst hστ
    refine iff_of_false ?_ fun hs ↦ hs.ne rfl
    rintro ⟨_, _, _, _, p₁, _, p₂, _, hs⟩
    exact hs.ne rfl
  · suffices ∀ {σ' τ' : K.faces}, idx₀ σ' < idx₀ τ' →
        ((∃ v, IsVertexDetectedAlongEdge K idx₀ F {a, b} v σ' τ') ↔
          SwapsAcrossPoints K idx₀ F σ' τ' (B.vertex a) (B.vertex b)) by
      rcases lt_or_gt_of_ne (idx₀.injective.ne hστ) with hlt | hgt
      · exact this hlt
      · simp_rw [isVertexDetectedAlongEdge_comm (σ := σ), swapsAcrossPoints_comm_simplices (σ := σ)]
        exact this hgt
    intro σ' τ' h₀
    constructor
    · rintro ⟨v, _, _, _, hex⟩
      exact (swaps_endpoints_iff_exists_on_pair hab h₀).mp hex
    · intro hswap
      have hex := (swaps_endpoints_iff_exists_on_pair hab h₀).mpr hswap
      rcases (swapsAcrossPoints_iff_of_idx₀_lt h₀).mp hswap with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain ⟨x, _, hx_eq, _, _⟩ := singleton_zeroLocus_of_le_of_pos hab_mem ha hb
        exact ⟨x, hab_mem, Finset.card_pair hab, hx_eq ▸ mem_singleton x, hex⟩
      · have hba_mem : ({b, a} : Finset W) ∈ B := Finset.pair_comm a b ▸ hab_mem
        obtain ⟨x, _, hx_eq, _, _⟩ := singleton_zeroLocus_of_le_of_pos hba_mem hb ha
        rw [Finset.pair_comm b a] at hx_eq
        exact ⟨x, hab_mem, Finset.card_pair hab, hx_eq ▸ mem_singleton x, hex⟩

/-- When `σ` and `τ` swap across the endpoints of an edge `{a, b} ∈ B` (`a ≠ b`), there is a
unique vertex `v` detected along `{a, b}` for `(σ, τ)`. -/
theorem existsUnique_isVertexDetectedAlongEdge_of_swaps [DecidableEq W] {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B} {a b : W}
    (hab_mem : ({a, b} : Finset W) ∈ B) (hab : a ≠ b) {σ τ : K.faces}
    (hswap : SwapsAcrossPoints K idx₀ F σ τ (B.vertex a) (B.vertex b)) :
    ∃! v : B.Realization, IsVertexDetectedAlongEdge K idx₀ F {a, b} v σ τ := by
  suffices ∀ {σ' τ' : K.faces}, idx₀ σ' < idx₀ τ' →
      SwapsAcrossPoints K idx₀ F σ' τ' (B.vertex a) (B.vertex b) →
      ∃! v, IsVertexDetectedAlongEdge K idx₀ F {a, b} v σ' τ' by
    rcases lt_or_gt_of_ne (idx₀.injective.ne hswap.ne) with hlt | hgt
    · exact this hlt hswap
    · simp_rw [isVertexDetectedAlongEdge_comm (σ := σ)]
      exact this hgt (swapsAcrossPoints_comm_simplices.mp hswap)
  intro σ' τ' h₀ hs
  have hex := (swaps_endpoints_iff_exists_on_pair hab h₀).mpr hs
  rcases (swapsAcrossPoints_iff_of_idx₀_lt h₀).mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨x, _, hx_eq, _, _⟩ := singleton_zeroLocus_of_le_of_pos hab_mem ha hb
    refine ⟨x, ⟨hab_mem, Finset.card_pair hab, hx_eq ▸ mem_singleton x, hex⟩,
      fun y ⟨_, _, hy, _⟩ ↦ ?_⟩
    rwa [hx_eq, mem_singleton_iff] at hy
  · have hba_mem : ({b, a} : Finset W) ∈ B := Finset.pair_comm a b ▸ hab_mem
    obtain ⟨x, _, hx_eq, _, _⟩ := singleton_zeroLocus_of_le_of_pos hba_mem hb ha
    rw [Finset.pair_comm b a] at hx_eq
    refine ⟨x, ⟨hab_mem, Finset.card_pair hab, hx_eq ▸ mem_singleton x, hex⟩,
      fun y ⟨_, _, hy, _⟩ ↦ ?_⟩
    rwa [hx_eq, mem_singleton_iff] at hy

/-- A line segment `(v, w)` is detected in triangle `Δ` for a specific simplex pair `(σ, τ)` when
`v ≠ w` and both `v` and `w` are detected along edges of `Δ` for `(σ, τ)`. -/
def IsSegmentDetectedInTriangleFor (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (Δ : Finset W) (v w : B.Realization) (σ τ : K.faces) : Prop :=
  v ≠ w ∧
    (∃ e₁ ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e₁ v σ τ) ∧
    (∃ e₂ ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e₂ w σ τ)

theorem isSegmentDetectedInTriangleFor_def (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (Δ : Finset W) (v w : B.Realization) (σ τ : K.faces) :
    IsSegmentDetectedInTriangleFor K idx₀ F Δ v w σ τ =
      (v ≠ w ∧
        (∃ e₁ ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e₁ v σ τ) ∧
        (∃ e₂ ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e₂ w σ τ)) := by rfl

/-- Existential form of segment detection in triangle `Δ`: there exists a simplex pair `(σ, τ)` for
which `(v, w)` is detected in `Δ`. -/
def IsSegmentDetectedInTriangle (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (Δ : Finset W) (v w : B.Realization) : Prop :=
  ∃ σ τ : K.faces, IsSegmentDetectedInTriangleFor K idx₀ F Δ v w σ τ

theorem isSegmentDetectedInTriangleFor_comm_simplices {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {Δ : Finset W} {v w : B.Realization} {σ τ : K.faces} :
    IsSegmentDetectedInTriangleFor K idx₀ F Δ v w σ τ ↔
      IsSegmentDetectedInTriangleFor K idx₀ F Δ v w τ σ := by
  simp only [IsSegmentDetectedInTriangleFor, isVertexDetectedAlongEdge_comm (σ := σ)]

private lemma mem_powersetCard_two_triple' [DecidableEq W] {a b c : W} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {e : Finset W} :
    e ∈ ({a, b, c} : Finset W).powersetCard 2 ↔ e = {a, b} ∨ e = {a, c} ∨ e = {b, c} := by
  have ha : a ∉ ({b, c} : Finset W) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset W) := by simp [hbc]
  rw [Finset.powersetCard_succ_insert ha, Finset.powersetCard_succ_insert hb]
  simp [Finset.powersetCard_one, or_comm]

private lemma segment_endpoints_eq_of_eq {v w x y : B.Realization} (hvw : v ≠ w)
    (hseg : realizationSegment B v w = realizationSegment B x y) :
    (v = x ∧ w = y) ∨ (v = y ∧ w = x) := by
  have hvw_val : v.1 ≠ w.1 := fun h ↦ hvw (Subtype.ext h)
  have hex_u : ∃ u : W, v.1 u ≠ w.1 u := by
    by_contra hno; push Not at hno; exact hvw_val (Finsupp.ext hno)
  obtain ⟨u, hu⟩ := hex_u
  have hv_mem : v ∈ realizationSegment B x y := hseg ▸ left_mem_realizationSegment B v w
  have hw_mem : w ∈ realizationSegment B x y := hseg ▸ right_mem_realizationSegment B v w
  have hx_mem : x ∈ realizationSegment B v w := hseg.symm ▸ left_mem_realizationSegment B x y
  have hy_mem : y ∈ realizationSegment B v w := hseg.symm ▸ right_mem_realizationSegment B x y
  rcases mem_realizationSegment_iff.mp hv_mem with ⟨a₁, b₁, ha₁, hb₁, hab₁, hv_eq⟩
  rcases mem_realizationSegment_iff.mp hw_mem with ⟨a₂, b₂, ha₂, hb₂, hab₂, hw_eq⟩
  rcases mem_realizationSegment_iff.mp hx_mem with ⟨c₁, d₁, hc₁, hd₁, hcd₁, hx_eq⟩
  rcases mem_realizationSegment_iff.mp hy_mem with ⟨c₂, d₂, hc₂, hd₂, hcd₂, hy_eq⟩
  have hvu : a₁ * x.1 u + b₁ * y.1 u = v.1 u :=
    congrArg (fun f : W →₀ ℝ ↦ f u) hv_eq
  have hwu : a₂ * x.1 u + b₂ * y.1 u = w.1 u :=
    congrArg (fun f : W →₀ ℝ ↦ f u) hw_eq
  have hxu : c₁ * v.1 u + d₁ * w.1 u = x.1 u :=
    congrArg (fun f : W →₀ ℝ ↦ f u) hx_eq
  have hyu : c₂ * v.1 u + d₂ * w.1 u = y.1 u :=
    congrArg (fun f : W →₀ ℝ ↦ f u) hy_eq
  have hprod1 : a₁ * d₁ + b₁ * d₂ = 0 := by
    have hdiff : v.1 u - w.1 u ≠ 0 := sub_ne_zero.mpr hu
    have hlin : (a₁ * d₁ + b₁ * d₂) * (v.1 u - w.1 u) = 0 := by
      calc (a₁ * d₁ + b₁ * d₂) * (v.1 u - w.1 u)
          = v.1 u - (a₁ * (c₁ * v.1 u + d₁ * w.1 u) + b₁ * (c₂ * v.1 u + d₂ * w.1 u)) := by
              rw [show c₁ = 1 - d₁ by linarith, show c₂ = 1 - d₂ by linarith,
                show a₁ = 1 - b₁ by linarith]; ring
        _ = 0 := by rw [hxu, hyu, hvu, sub_self]
    exact (mul_eq_zero.mp hlin).resolve_right hdiff
  have hprod2 : a₂ * c₁ + b₂ * c₂ = 0 := by
    have hdiff : v.1 u - w.1 u ≠ 0 := sub_ne_zero.mpr hu
    have hlin : (a₂ * c₁ + b₂ * c₂) * (v.1 u - w.1 u) = 0 := by
      calc (a₂ * c₁ + b₂ * c₂) * (v.1 u - w.1 u)
          = (a₂ * (c₁ * v.1 u + d₁ * w.1 u) + b₂ * (c₂ * v.1 u + d₂ * w.1 u)) - w.1 u := by
              rw [show d₁ = 1 - c₁ by linarith, show d₂ = 1 - c₂ by linarith,
                show a₂ = 1 - b₂ by linarith]; ring
        _ = 0 := by rw [hxu, hyu, hwu, sub_self]
    exact (mul_eq_zero.mp hlin).resolve_right hdiff
  have ha₁_cases : a₁ = 0 ∨ b₁ = 0 := by
    by_contra hboth; push Not at hboth
    have ha₁_pos : 0 < a₁ := lt_of_le_of_ne ha₁ hboth.1.symm
    have hb₁_pos : 0 < b₁ := lt_of_le_of_ne hb₁ hboth.2.symm
    have hd₁0 : d₁ = 0 := by nlinarith [mul_nonneg ha₁ hd₁, mul_nonneg hb₁ hd₂]
    have hd₂0 : d₂ = 0 := by nlinarith [mul_nonneg ha₁ hd₁, mul_nonneg hb₁ hd₂]
    have hc₁1 : c₁ = 1 := by linarith
    have hc₂1 : c₂ = 1 := by linarith
    linarith [show a₂ * c₁ + b₂ * c₂ = 1 by rw [hc₁1, hc₂1]; linarith]
  have ha₂_cases : a₂ = 0 ∨ b₂ = 0 := by
    by_contra hboth; push Not at hboth
    have ha₂_pos : 0 < a₂ := lt_of_le_of_ne ha₂ hboth.1.symm
    have hb₂_pos : 0 < b₂ := lt_of_le_of_ne hb₂ hboth.2.symm
    have hc₁0 : c₁ = 0 := by nlinarith [mul_nonneg ha₂ hc₁, mul_nonneg hb₂ hc₂]
    have hc₂0 : c₂ = 0 := by nlinarith [mul_nonneg ha₂ hc₁, mul_nonneg hb₂ hc₂]
    have hd₁1 : d₁ = 1 := by linarith
    have hd₂1 : d₂ = 1 := by linarith
    linarith [show a₁ * d₁ + b₁ * d₂ = 1 by rw [hd₁1, hd₂1]; linarith]
  rcases ha₁_cases with ha₁0 | hb₁0 <;> rcases ha₂_cases with ha₂0 | hb₂0
  · have hb₁1 : b₁ = 1 := by linarith
    have hb₂1 : b₂ = 1 := by linarith
    have hv_y : v.1 = y.1 := by simpa [ha₁0, hb₁1] using hv_eq.symm
    have hw_y : w.1 = y.1 := by simpa [ha₂0, hb₂1] using hw_eq.symm
    exact (hvw_val (hv_y.trans hw_y.symm)).elim
  · have hb₁1 : b₁ = 1 := by linarith
    have ha₂1 : a₂ = 1 := by linarith
    exact Or.inr ⟨Subtype.ext (by simpa [ha₁0, hb₁1] using hv_eq.symm),
      Subtype.ext (by simpa [ha₂1, hb₂0] using hw_eq.symm)⟩
  · have ha₁1 : a₁ = 1 := by linarith
    have hb₂1 : b₂ = 1 := by linarith
    exact Or.inl ⟨Subtype.ext (by simpa [ha₁1, hb₁0] using hv_eq.symm),
      Subtype.ext (by simpa [ha₂0, hb₂1] using hw_eq.symm)⟩
  · have ha₁1 : a₁ = 1 := by linarith
    have ha₂1 : a₂ = 1 := by linarith
    have hv_x : v.1 = x.1 := by simpa [ha₁1, hb₁0] using hv_eq.symm
    have hw_x : w.1 = x.1 := by simpa [ha₂1, hb₂0] using hw_eq.symm
    exact (hvw_val (hv_x.trans hw_x.symm)).elim

private lemma detected_set_one_pos [DecidableEq W] {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {Δ : Finset W} (hΔ : Δ ∈ B) {u₀ u₁ u₂ : W}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂) (hΔ_eq : ({u₀, u₁, u₂} : Finset W) = Δ)
    {σ τ : K.faces} (h₀ : idx₀ σ < idx₀ τ)
    (hle0 : F.val σ.1 (B.vertex u₀) ≤ F.val τ.1 (B.vertex u₀))
    (hle1 : F.val σ.1 (B.vertex u₁) ≤ F.val τ.1 (B.vertex u₁))
    (hgt2 : F.val τ.1 (B.vertex u₂) < F.val σ.1 (B.vertex u₂)) :
    ∃ x₀ x₁ : B.Realization, x₀ ≠ x₁ ∧
      {z | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e z σ τ} = {x₀, x₁} ∧
      simplexEqualValueLocus F σ.1 τ.1 Δ = realizationSegment B x₀ x₁ ∧
      (F.val σ.1 (B.vertex u₀) = F.val τ.1 (B.vertex u₀) → x₀ = B.vertex u₀) ∧
      (F.val σ.1 (B.vertex u₁) = F.val τ.1 (B.vertex u₁) → x₁ = B.vertex u₁) := by
  have he01_mem : ({u₀, u₁} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (hΔ_eq ▸ by intro x hx; simp at hx ⊢; tauto) (by simp)
  have he02_mem : ({u₀, u₂} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (hΔ_eq ▸ by intro x hx; simp at hx ⊢; tauto) (by simp)
  have he12_mem : ({u₁, u₂} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (hΔ_eq ▸ by intro x hx; simp at hx ⊢; tauto) (by simp)
  obtain ⟨x₀, hx₀_ne, hx₀_loc, hx₀_eq, _⟩ :=
    singleton_zeroLocus_of_le_of_pos he02_mem hle0 hgt2
  obtain ⟨x₁, _, hx₁_loc, hx₁_eq, _⟩ :=
    singleton_zeroLocus_of_le_of_pos he12_mem hle1 hgt2
  have hx01_ne : x₀ ≠ x₁ := by
    intro hEq
    have hx₀_f : x₀ ∈ faceRealization B {u₀, u₂} :=
      (mem_simplexEqualValueLocus_iff.mp (hx₀_loc ▸ mem_singleton x₀)).2
    have hx₁_f : x₀ ∈ faceRealization B {u₁, u₂} := by
      rw [hEq]
      exact (mem_simplexEqualValueLocus_iff.mp (hx₁_loc ▸ mem_singleton x₁)).2
    have hinter : ({u₀, u₂} : Finset W) ∩ {u₁, u₂} = {u₂} := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ by
        rcases h1 with rfl | rfl
        · rcases h2 with h01' | h02'
          · exact (h01 h01').elim
          · exact h02'
        · rfl, fun hz ↦ by subst hz; simp⟩
    have hmem_inter : x₀ ∈ faceRealization B ({u₀, u₂} ∩ {u₁, u₂}) :=
      faceRealization_inter B _ _ ▸ ⟨hx₀_f, hx₁_f⟩
    rw [hinter, faceRealization_singleton, mem_singleton_iff] at hmem_inter
    exact hx₀_ne hmem_inter
  have hno01 : ¬ ∃ z, IsVertexDetectedAlongEdge K idx₀ F {u₀, u₁} z σ τ := by
    rw [exists_isVertexDetectedAlongEdge_iff he01_mem h01, swapsAcrossPoints_iff_of_idx₀_lt h₀]
    rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
  have hs02 : SwapsAcrossPoints K idx₀ F σ τ (B.vertex u₀) (B.vertex u₂) :=
    (swapsAcrossPoints_iff_of_idx₀_lt h₀).mpr (Or.inl ⟨hle0, hgt2⟩)
  have hs12 : SwapsAcrossPoints K idx₀ F σ τ (B.vertex u₁) (B.vertex u₂) :=
    (swapsAcrossPoints_iff_of_idx₀_lt h₀).mpr (Or.inl ⟨hle1, hgt2⟩)
  have hdet02 : ∀ z, IsVertexDetectedAlongEdge K idx₀ F {u₀, u₂} z σ τ ↔ z = x₀ := by
    intro z
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ ⟨he02_mem, Finset.card_pair h02,
      hx₀_loc ▸ mem_singleton x₀, B.vertex u₀, vertex_mem_faceRealization (by simp),
      B.vertex u₂, vertex_mem_faceRealization (by simp), hs02⟩⟩
    have hmem := hz.2.2.1; rwa [hx₀_loc, mem_singleton_iff] at hmem
  have hdet12 : ∀ z, IsVertexDetectedAlongEdge K idx₀ F {u₁, u₂} z σ τ ↔ z = x₁ := by
    intro z
    refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ ⟨he12_mem, Finset.card_pair h12,
      hx₁_loc ▸ mem_singleton x₁, B.vertex u₁, vertex_mem_faceRealization (by simp),
      B.vertex u₂, vertex_mem_faceRealization (by simp), hs12⟩⟩
    have hmem := hz.2.2.1; rwa [hx₁_loc, mem_singleton_iff] at hmem
  have hD_eq : {z | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e z σ τ} =
      {x₀, x₁} := by
    ext z
    simp only [mem_ofPred_eq, ← hΔ_eq, mem_powersetCard_two_triple' h01 h02 h12,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl | rfl | rfl, hz⟩
      · exact (hno01 ⟨z, hz⟩).elim
      · exact Or.inl ((hdet02 z).mp hz)
      · exact Or.inr ((hdet12 z).mp hz)
    · rintro (hz | hz)
      · rw [hz]; exact ⟨{u₀, u₂}, Or.inr (Or.inl rfl), (hdet02 x₀).mpr rfl⟩
      · rw [hz]; exact ⟨{u₁, u₂}, Or.inr (Or.inr rfl), (hdet12 x₁).mpr rfl⟩
  have hseg_eq : simplexEqualValueLocus F σ.1 τ.1 Δ = realizationSegment B x₀ x₁ := by
    let h : B.Realization → ℝ := fun p ↦ F.val σ.1 p - F.val τ.1 p
    have hh : IsSimplicialPiecewiseLinear B h := F.isSimplicialPiecewiseLinear_sub σ.2 τ.2
    have hcard2 : 2 ≤ Δ.card := by
      rw [← hΔ_eq, Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]; omega
    have he01_sub : simplexEqualValueLocus F σ.1 τ.1 {u₀, u₁} ⊆ realizationSegment B x₀ x₁ := by
      rw [simplexEqualValueLocus_eq_simplexZeroLocus]
      rcases eq_or_lt_of_le hle0 with h0_eq | h0_lt <;>
        rcases eq_or_lt_of_le hle1 with h1_eq | h1_lt
      · rw [simplexZeroLocus_pair_of_eq_zero hh (sub_eq_zero.mpr h0_eq) (sub_eq_zero.mpr h1_eq),
          faceRealization_pair_eq_realizationSegment, hx₀_eq h0_eq, hx₁_eq h1_eq]
      · rw [simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero hh
          (sub_eq_zero.mpr h0_eq) (sub_neg.mpr h1_lt).ne, hx₀_eq h0_eq, singleton_subset_iff]
        exact left_mem_realizationSegment B _ _
      · rw [Finset.pair_comm u₀ u₁, simplexZeroLocus_pair_of_left_eq_zero_of_right_ne_zero hh
          (sub_eq_zero.mpr h1_eq) (sub_neg.mpr h0_lt).ne, hx₁_eq h1_eq, singleton_subset_iff]
        exact right_mem_realizationSegment B _ _
      · rw [simplexZeroLocus_pair_of_mul_pos hh
          (mul_pos_of_neg_of_neg (sub_neg.mpr h0_lt) (sub_neg.mpr h1_lt))]
        exact empty_subset _
    let U := ⋃ e ∈ Δ.powersetCard 2, simplexEqualValueLocus F σ.1 τ.1 e
    have hx₀U : x₀ ∈ U := mem_iUnion₂.mpr ⟨{u₀, u₂},
      hΔ_eq ▸ (mem_powersetCard_two_triple' h01 h02 h12).mpr (Or.inr (Or.inl rfl)),
      hx₀_loc ▸ mem_singleton x₀⟩
    have hx₁U : x₁ ∈ U := mem_iUnion₂.mpr ⟨{u₁, u₂},
      hΔ_eq ▸ (mem_powersetCard_two_triple' h01 h02 h12).mpr (Or.inr (Or.inr rfl)),
      hx₁_loc ▸ mem_singleton x₁⟩
    have hU_sub : U ⊆ realizationSegment B x₀ x₁ := by
      intro q hq
      obtain ⟨e, he, hqe⟩ := mem_iUnion₂.mp hq
      rw [← hΔ_eq, mem_powersetCard_two_triple' h01 h02 h12] at he
      rcases he with rfl | rfl | rfl
      · exact he01_sub hqe
      · rw [hx₀_loc, mem_singleton_iff] at hqe
        exact hqe ▸ left_mem_realizationSegment B x₀ x₁
      · rw [hx₁_loc, mem_singleton_iff] at hqe
        exact hqe ▸ right_mem_realizationSegment B x₀ x₁
    ext p
    rw [simplexEqualValueLocus_eq_convexHull_edge_intersections F σ.2 τ.2 hΔ hcard2 p,
      mem_realizationSegment_iff, ← convexHull_pair]
    refine ⟨fun hp ↦ convexHull_min ?_ (convex_convexHull ℝ _) hp, fun hp ↦ convexHull_mono ?_ hp⟩
    · rintro _ ⟨q, hq, rfl⟩; rw [convexHull_pair]; exact mem_realizationSegment_iff.mp (hU_sub hq)
    · rintro _ (rfl | rfl)
      · exact ⟨x₀, hx₀U, rfl⟩
      · exact ⟨x₁, hx₁U, rfl⟩
  exact ⟨x₀, x₁, hx01_ne, hD_eq, hseg_eq, hx₀_eq, hx₁_eq⟩

private lemma detected_set_two_pos [DecidableEq W] {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {Δ : Finset W} (hΔ : Δ ∈ B) {u₀ u₁ u₂ : W}
    (h01 : u₀ ≠ u₁) (h02 : u₀ ≠ u₂) (h12 : u₁ ≠ u₂) (hΔ_eq : ({u₀, u₁, u₂} : Finset W) = Δ)
    {σ τ : K.faces} (h₀ : idx₀ σ < idx₀ τ)
    (hle0 : F.val σ.1 (B.vertex u₀) ≤ F.val τ.1 (B.vertex u₀))
    (hgt1 : F.val τ.1 (B.vertex u₁) < F.val σ.1 (B.vertex u₁))
    (hgt2 : F.val τ.1 (B.vertex u₂) < F.val σ.1 (B.vertex u₂)) :
    (F.val σ.1 (B.vertex u₀) = F.val τ.1 (B.vertex u₀) →
      {z | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e z σ τ} =
        {B.vertex u₀} ∧
      simplexEqualValueLocus F σ.1 τ.1 Δ = {B.vertex u₀}) ∧
    (F.val σ.1 (B.vertex u₀) < F.val τ.1 (B.vertex u₀) →
      ∃ x₁ x₂ : B.Realization, x₁ ≠ x₂ ∧
        {z | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e z σ τ} = {x₁, x₂} ∧
        simplexEqualValueLocus F σ.1 τ.1 Δ = realizationSegment B x₁ x₂) := by
  have he01_mem : ({u₀, u₁} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (hΔ_eq ▸ by intro x hx; simp at hx ⊢; tauto) (by simp)
  have he02_mem : ({u₀, u₂} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (hΔ_eq ▸ by intro x hx; simp at hx ⊢; tauto) (by simp)
  have he12_mem : ({u₁, u₂} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (hΔ_eq ▸ by intro x hx; simp at hx ⊢; tauto) (by simp)
  obtain ⟨x₁, _, hx₁_loc, hx₁_eq, hx₁_int⟩ :=
    singleton_zeroLocus_of_le_of_pos he01_mem hle0 hgt1
  obtain ⟨x₂, _, hx₂_loc, hx₂_eq, hx₂_int⟩ :=
    singleton_zeroLocus_of_le_of_pos he02_mem hle0 hgt2
  have hno12 : ¬ ∃ z, IsVertexDetectedAlongEdge K idx₀ F {u₁, u₂} z σ τ := by
    rw [exists_isVertexDetectedAlongEdge_iff he12_mem h12, swapsAcrossPoints_iff_of_idx₀_lt h₀]
    rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
  have hs01 : SwapsAcrossPoints K idx₀ F σ τ (B.vertex u₀) (B.vertex u₁) :=
    (swapsAcrossPoints_iff_of_idx₀_lt h₀).mpr (Or.inl ⟨hle0, hgt1⟩)
  have hs02 : SwapsAcrossPoints K idx₀ F σ τ (B.vertex u₀) (B.vertex u₂) :=
    (swapsAcrossPoints_iff_of_idx₀_lt h₀).mpr (Or.inl ⟨hle0, hgt2⟩)
  have hD_pair : {z | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e z σ τ} =
      {x₁, x₂} := by
    ext z
    simp only [mem_ofPred_eq, ← hΔ_eq, mem_powersetCard_two_triple' h01 h02 h12,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl | rfl | rfl, hz⟩
      · have hm := hz.2.2.1; rw [hx₁_loc, mem_singleton_iff] at hm; exact Or.inl hm
      · have hm := hz.2.2.1; rw [hx₂_loc, mem_singleton_iff] at hm; exact Or.inr hm
      · exact (hno12 ⟨z, hz⟩).elim
    · rintro (hz | hz)
      · rw [hz]; exact ⟨{u₀, u₁}, Or.inl rfl, he01_mem, Finset.card_pair h01,
          hx₁_loc ▸ mem_singleton x₁, B.vertex u₀, vertex_mem_faceRealization (by simp),
          B.vertex u₁, vertex_mem_faceRealization (by simp), hs01⟩
      · rw [hz]; exact ⟨{u₀, u₂}, Or.inr (Or.inl rfl), he02_mem, Finset.card_pair h02,
          hx₂_loc ▸ mem_singleton x₂, B.vertex u₀, vertex_mem_faceRealization (by simp),
          B.vertex u₂, vertex_mem_faceRealization (by simp), hs02⟩
  let h : B.Realization → ℝ := fun p ↦ F.val σ.1 p - F.val τ.1 p
  have hh : IsSimplicialPiecewiseLinear B h := F.isSimplicialPiecewiseLinear_sub σ.2 τ.2
  have hcard2 : 2 ≤ Δ.card := by
    rw [← hΔ_eq, Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]; omega
  have he12_empty : simplexEqualValueLocus F σ.1 τ.1 {u₁, u₂} = ∅ := by
    rw [simplexEqualValueLocus_eq_simplexZeroLocus]
    exact simplexZeroLocus_pair_of_mul_pos hh
      (mul_pos (sub_pos.mpr hgt1) (sub_pos.mpr hgt2))
  have hU_eq : (⋃ e ∈ Δ.powersetCard 2, simplexEqualValueLocus F σ.1 τ.1 e) = {x₁, x₂} := by
    ext q
    simp only [mem_iUnion, ← hΔ_eq, mem_powersetCard_two_triple' h01 h02 h12,
      mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨e, rfl | rfl | rfl, hq⟩
      · rw [hx₁_loc, mem_singleton_iff] at hq; exact Or.inl hq
      · rw [hx₂_loc, mem_singleton_iff] at hq; exact Or.inr hq
      · rw [he12_empty] at hq; exact hq.elim
    · rintro (hq | hq)
      · rw [hq]; exact ⟨{u₀, u₁}, Or.inl rfl, hx₁_loc ▸ mem_singleton x₁⟩
      · rw [hq]; exact ⟨{u₀, u₂}, Or.inr (Or.inl rfl), hx₂_loc ▸ mem_singleton x₂⟩
  refine ⟨fun h0_eq ↦ ?_, fun h0_lt ↦ ?_⟩
  · have hx10 := hx₁_eq h0_eq
    have hx20 := hx₂_eq h0_eq
    refine ⟨by rw [hD_pair, hx10, hx20, pair_eq_singleton], ?_⟩
    ext p
    rw [simplexEqualValueLocus_eq_convexHull_edge_intersections F σ.2 τ.2 hΔ hcard2 p,
      hU_eq, hx10, hx20, pair_eq_singleton, image_singleton, convexHull_singleton,
      mem_singleton_iff, mem_singleton_iff]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  · have hx12_ne : x₁ ≠ x₂ := by
      have he_ne : ({u₀, u₁} : Finset W) ≠ {u₀, u₂} := fun hEq ↦ by
        have hu₁ : u₁ ∈ ({u₀, u₂} : Finset W) := hEq ▸ by simp
        rcases Finset.mem_insert.mp hu₁ with rfl | h12'
        · exact h01 rfl
        · exact h12 (Finset.mem_singleton.mp h12')
      exact fun hEq ↦ (disjoint_left.mp (disjoint_faceInterior_of_ne he_ne))
        (hx₁_int h0_lt) (hEq ▸ hx₂_int h0_lt)
    refine ⟨x₁, x₂, hx12_ne, hD_pair, ?_⟩
    ext p
    rw [simplexEqualValueLocus_eq_convexHull_edge_intersections F σ.2 τ.2 hΔ hcard2 p,
      hU_eq, mem_realizationSegment_iff, ← convexHull_pair]
    simp [image_insert_eq]

private lemma detected_set_empty_of_same {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {Δ : Finset W} (hΔ : Δ ∈ B) {σ τ : K.faces}
    (h₀ : idx₀ σ < idx₀ τ)
    (hsame : (∀ u ∈ Δ, F.val σ.1 (B.vertex u) ≤ F.val τ.1 (B.vertex u)) ∨
             (∀ u ∈ Δ, F.val τ.1 (B.vertex u) < F.val σ.1 (B.vertex u))) :
    {z | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e z σ τ} = ∅ := by
  classical
  ext z
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
  intro e he hz
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2
  have haΔ : a ∈ Δ := (Finset.mem_powersetCard.mp he).1 (by simp)
  have hbΔ : b ∈ Δ := (Finset.mem_powersetCard.mp he).1 (by simp)
  have he_mem : ({a, b} : Finset W) ∈ B :=
    B.isRelLowerSet_faces.mem_of_le hΔ (Finset.mem_powersetCard.mp he).1 (by simp)
  have hs := (exists_isVertexDetectedAlongEdge_iff he_mem hab).mp ⟨z, hz⟩
  rw [swapsAcrossPoints_iff_of_idx₀_lt h₀] at hs
  rcases hsame with hall_le | hall_pos
  · rcases hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact not_le_of_gt h2 (hall_le b hbΔ)
    · exact not_le_of_gt h1 (hall_le a haΔ)
  · rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact not_le_of_gt (hall_pos a haΔ) h1
    · exact not_le_of_gt (hall_pos b hbΔ) h2

/-- **Line-Segment Swap Characterization (Part 1 — Interior Chord of a Triangle)**: for any
chord `(v, w)` of a triangle `Δ ∈ B` (`IsTriangleChord B Δ v w`) and any pair `(σ, τ)` of
simplices in `K`, `(σ, τ)` swaps along `(v, w)` in `Δ` if and only if `(v, w)` is detected in
`Δ` for `(σ, τ)`. -/
theorem swapsAlongChord_iff_isSegmentDetectedInTriangleFor {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B} {Δ : Finset W}
    {v w : B.Realization} (hc : IsTriangleChord B Δ v w) {σ τ : K.faces} :
    SwapsAlongChord K idx₀ F Δ v w σ τ ↔
      IsSegmentDetectedInTriangleFor K idx₀ F Δ v w σ τ := by
  classical
  by_cases hστ : σ = τ
  · subst hστ
    refine iff_of_false ?_ ?_
    · rintro ⟨_, Q₁, Q₂, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, _, _, hswap⟩
      exact (hswap p₁ hp₁ p₂ hp₂).ne rfl
    · rintro ⟨_, ⟨e₁, _, _, _, _, p₁, _, p₂, _, hs⟩, _⟩
      exact hs.ne rfl
  · suffices ∀ {σ' τ' : K.faces}, idx₀ σ' < idx₀ τ' →
        (SwapsAlongChord K idx₀ F Δ v w σ' τ' ↔
          IsSegmentDetectedInTriangleFor K idx₀ F Δ v w σ' τ') by
      rcases lt_or_gt_of_ne (idx₀.injective.ne hστ) with hlt | hgt
      · exact this hlt
      · rw [swapsAlongChord_comm_simplices, isSegmentDetectedInTriangleFor_comm_simplices]
        exact this hgt
    intro σ' τ' h₀
    let D := {z | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e z σ' τ'}
    have hdet_iff : IsSegmentDetectedInTriangleFor K idx₀ F Δ v w σ' τ' ↔
        v ≠ w ∧ v ∈ D ∧ w ∈ D := Iff.rfl
    rw [hdet_iff]
    let posSet := Δ.filter fun u ↦ F.val τ'.1 (B.vertex u) < F.val σ'.1 (B.vertex u)
    have hcard_le : posSet.card ≤ 3 :=
      hc.card_eq ▸ Finset.card_le_card (Finset.filter_subset _ Δ)
    have hcases : posSet.card = 0 ∨ posSet.card = 1 ∨ posSet.card = 2 ∨ posSet.card = 3 := by
      omega
    rcases hcases with hc0 | hc1 | hc2 | hc3
    · have hall_le : ∀ u ∈ Δ, F.val σ'.1 (B.vertex u) ≤ F.val τ'.1 (B.vertex u) := by
        intro u hu
        by_contra hgt
        have hmem : u ∈ posSet := Finset.mem_filter.mpr ⟨hu, not_le.mp hgt⟩
        rw [Finset.card_eq_zero.mp hc0] at hmem; exact Finset.notMem_empty u hmem
      have hD0 : D = ∅ := detected_set_empty_of_same hc.mem h₀ (Or.inl hall_le)
      refine iff_of_false ?_ (by simp [hD0])
      rintro ⟨_, Q₁, Q₂, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, _, hunion, hswap⟩
      have hp₁Δ : p₁ ∈ faceRealization B Δ :=
        ((hunion.symm ▸ mem_union_left Q₂ hp₁) : p₁ ∈ faceRealization B Δ \ _).1
      have hp₂Δ : p₂ ∈ faceRealization B Δ :=
        ((hunion.symm ▸ mem_union_right Q₁ hp₂) : p₂ ∈ faceRealization B Δ \ _).1
      have hle_all : ∀ p ∈ faceRealization B Δ, F.val σ'.1 p ≤ F.val τ'.1 p := fun p hp ↦ by
        have hsub := (F.isSimplicialPiecewiseLinear_sub σ'.2 τ'.2).eq_sum_of_mem_faceRealization hp
        have hnonpos : ∑ u ∈ Δ, p.1 u * (F.val σ'.1 (B.vertex u) - F.val τ'.1 (B.vertex u)) ≤ 0 :=
          Finset.sum_nonpos fun u hu ↦ mul_nonpos_of_nonneg_of_nonpos
            (AbstractSimplicialComplex.Realization.nonneg B p u) (sub_nonpos.mpr (hall_le u hu))
        linarith
      rcases (swapsAcrossPoints_iff_of_idx₀_lt h₀).mp (hswap p₁ hp₁ p₂ hp₂) with
        ⟨_, h2⟩ | ⟨h1, _⟩
      · exact not_le_of_gt h2 (hle_all p₂ hp₂Δ)
      · exact not_le_of_gt h1 (hle_all p₁ hp₁Δ)
    · obtain ⟨u₂, hu₂_eq⟩ := Finset.card_eq_one.mp hc1
      have hu₂_pos : u₂ ∈ posSet := hu₂_eq ▸ Finset.mem_singleton_self u₂
      have hu₂Δ : u₂ ∈ Δ := (Finset.mem_filter.mp hu₂_pos).1
      have hgt2 : F.val τ'.1 (B.vertex u₂) < F.val σ'.1 (B.vertex u₂) :=
        (Finset.mem_filter.mp hu₂_pos).2
      obtain ⟨u₀, u₁, h01, herase⟩ := Finset.card_eq_two.mp
        (show (Δ.erase u₂).card = 2 by rw [Finset.card_erase_of_mem hu₂Δ, hc.card_eq])
      have h02 : u₀ ≠ u₂ := Finset.ne_of_mem_erase (by rw [herase]; simp)
      have h12 : u₁ ≠ u₂ := Finset.ne_of_mem_erase (by rw [herase]; simp)
      have hΔ_eq : ({u₀, u₁, u₂} : Finset W) = Δ := by
        ext z; rw [← Finset.insert_erase hu₂Δ, herase]; simp; tauto
      have hle0 : F.val σ'.1 (B.vertex u₀) ≤ F.val τ'.1 (B.vertex u₀) := by
        by_contra hgt
        have hm : u₀ ∈ posSet := Finset.mem_filter.mpr ⟨hΔ_eq ▸ by simp, not_le.mp hgt⟩
        exact h02 (Finset.mem_singleton.mp (hu₂_eq ▸ hm))
      have hle1 : F.val σ'.1 (B.vertex u₁) ≤ F.val τ'.1 (B.vertex u₁) := by
        by_contra hgt
        have hm : u₁ ∈ posSet := Finset.mem_filter.mpr ⟨hΔ_eq ▸ by simp, not_le.mp hgt⟩
        exact h12 (Finset.mem_singleton.mp (hu₂_eq ▸ hm))
      obtain ⟨x₀, x₁, _, hD_eq, hseg_eq, _, _⟩ :=
        detected_set_one_pos hc.mem h01 h02 h12 hΔ_eq h₀ hle0 hle1 hgt2
      dsimp only [D]
      rw [swapsAlongChord_iff_simplexEqualValueLocus_eq hc, hseg_eq, hD_eq]
      constructor
      · intro hseg
        rcases segment_endpoints_eq_of_eq hc.ne hseg.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hc.ne, by simp, by simp⟩
        · exact ⟨hc.ne, by simp, by simp⟩
      · rintro ⟨hvw, hv_mem, hw_mem⟩
        rcases hv_mem with hv | hv <;> rcases hw_mem with hw | hw
        · exact (hvw (hv.trans hw.symm)).elim
        · rw [hv, hw]
        · rw [hv, hw, realizationSegment_comm]
        · exact (hvw (hv.trans hw.symm)).elim
    · have herase_card : (Δ \ posSet).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ Δ),
          hc.card_eq, hc2]
      obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp herase_card
      have hu₀_sdiff : u₀ ∈ Δ \ posSet := hu₀_eq ▸ Finset.mem_singleton_self u₀
      have hu₀Δ : u₀ ∈ Δ := (Finset.mem_sdiff.mp hu₀_sdiff).1
      have hle0 : F.val σ'.1 (B.vertex u₀) ≤ F.val τ'.1 (B.vertex u₀) := by
        by_contra hgt
        exact (Finset.mem_sdiff.mp hu₀_sdiff).2
          (Finset.mem_filter.mpr ⟨hu₀Δ, not_le.mp hgt⟩)
      obtain ⟨u₁, u₂, h12, hpos_eq⟩ := Finset.card_eq_two.mp hc2
      have hu₁_pos : u₁ ∈ posSet := hpos_eq ▸ by simp
      have hu₂_pos : u₂ ∈ posSet := hpos_eq ▸ by simp
      have h01 : u₀ ≠ u₁ := fun hEq ↦ (Finset.mem_sdiff.mp hu₀_sdiff).2 (hEq ▸ hu₁_pos)
      have h02 : u₀ ≠ u₂ := fun hEq ↦ (Finset.mem_sdiff.mp hu₀_sdiff).2 (hEq ▸ hu₂_pos)
      have hΔ_eq : ({u₀, u₁, u₂} : Finset W) = Δ := by
        ext z
        have hpart : Δ \ posSet ∪ posSet = Δ :=
          Finset.sdiff_union_of_subset (Finset.filter_subset _ Δ)
        rw [← hpart, hu₀_eq, hpos_eq]; simp; tauto
      obtain ⟨h_eq_case, h_lt_case⟩ := detected_set_two_pos hc.mem h01 h02 h12 hΔ_eq h₀ hle0
        (Finset.mem_filter.mp hu₁_pos).2 (Finset.mem_filter.mp hu₂_pos).2
      rcases eq_or_lt_of_le hle0 with h0_eq | h0_lt
      · obtain ⟨hD_sing, hseg_sing⟩ := h_eq_case h0_eq
        dsimp only [D]
        rw [swapsAlongChord_iff_simplexEqualValueLocus_eq hc, hseg_sing, hD_sing]
        refine iff_of_false ?_ ?_
        · intro hseg
          have hv_mem : v ∈ ({B.vertex u₀} : Set B.Realization) :=
            hseg ▸ left_mem_realizationSegment B v w
          have hw_mem : w ∈ ({B.vertex u₀} : Set B.Realization) :=
            hseg ▸ right_mem_realizationSegment B v w
          exact hc.ne (hv_mem.trans hw_mem.symm)
        · rintro ⟨hvw, hv, hw⟩
          exact hvw (hv.trans hw.symm)
      · obtain ⟨x₁, x₂, _, hD_eq, hseg_eq⟩ := h_lt_case h0_lt
        dsimp only [D]
        rw [swapsAlongChord_iff_simplexEqualValueLocus_eq hc, hseg_eq, hD_eq]
        constructor
        · intro hseg
          rcases segment_endpoints_eq_of_eq hc.ne hseg.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hc.ne, by simp, by simp⟩
          · exact ⟨hc.ne, by simp, by simp⟩
        · rintro ⟨hvw, hv_mem, hw_mem⟩
          rcases hv_mem with hv | hv <;> rcases hw_mem with hw | hw
          · exact (hvw (hv.trans hw.symm)).elim
          · rw [hv, hw]
          · rw [hv, hw, realizationSegment_comm]
          · exact (hvw (hv.trans hw.symm)).elim
    · have hpos_all : posSet = Δ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Δ) (by rw [hc.card_eq, hc3])
      have hall_pos : ∀ u ∈ Δ, F.val τ'.1 (B.vertex u) < F.val σ'.1 (B.vertex u) := by
        intro u hu
        have hm : u ∈ posSet := hpos_all.symm ▸ hu
        exact (Finset.mem_filter.mp hm).2
      have hD0 : D = ∅ := detected_set_empty_of_same hc.mem h₀ (Or.inr hall_pos)
      refine iff_of_false ?_ (by simp [hD0])
      rw [swapsAlongChord_iff_simplexEqualValueLocus_eq hc]
      intro hseg
      have hv_zero : v ∈ simplexEqualValueLocus F σ'.1 τ'.1 Δ :=
        hseg ▸ left_mem_realizationSegment B v w
      have hv_face : v ∈ faceRealization B Δ := (mem_simplexEqualValueLocus_iff.mp hv_zero).2
      have hval :=
        (F.isSimplicialPiecewiseLinear_sub σ'.2 τ'.2).eq_sum_of_mem_faceRealization hv_face
      have hv_supp_ne : v.1.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
        have hs := AbstractSimplicialComplex.Realization.sum_eq_one B v
        simp [Finsupp.sum, he] at hs
      obtain ⟨w₀, hw₀⟩ := hv_supp_ne
      have hw₀Δ : w₀ ∈ Δ := mem_faceRealization_iff.mp hv_face hw₀
      have hgt0 : 0 < ∑ x ∈ Δ, v.1 x * (F.val σ'.1 (B.vertex x) - F.val τ'.1 (B.vertex x)) :=
        Finset.sum_pos'
          (fun x hx ↦ mul_nonneg (AbstractSimplicialComplex.Realization.nonneg B v x)
            (sub_pos.mpr (hall_pos x hx)).le)
          ⟨w₀, hw₀Δ, mul_pos
            (AbstractSimplicialComplex.Realization.pos_of_mem_support B v hw₀)
            (sub_pos.mpr (hall_pos w₀ hw₀Δ))⟩
      linarith [sub_eq_zero.mpr (mem_simplexEqualValueLocus_iff.mp hv_zero).1]

private lemma detected_edge_in_triangle_iff [DecidableEq W] {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B} {Δ : Finset W} (hΔ : Δ ∈ B)
    {v w u : W} (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u)
    (hΔ_eq : ({v, w, u} : Finset W) = Δ) {σ τ : K.faces} (h₀ : idx₀ σ < idx₀ τ) :
    IsSegmentDetectedInTriangleFor K idx₀ F Δ (B.vertex v) (B.vertex w) σ τ ↔
      F.val σ.1 (B.vertex v) = F.val τ.1 (B.vertex v) ∧
      F.val σ.1 (B.vertex w) = F.val τ.1 (B.vertex w) ∧
      F.val τ.1 (B.vertex u) < F.val σ.1 (B.vertex u) := by
  let D := {z | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e z σ τ}
  have hvv_ne : B.vertex v ≠ B.vertex w := fun hEq ↦ hvw (B.vertex_injective hEq)
  constructor
  · rintro ⟨_, ⟨e₁, _, hv_det⟩, ⟨e₂, _, hw_det⟩⟩
    have hv_eq : F.val σ.1 (B.vertex v) = F.val τ.1 (B.vertex v) :=
      (mem_simplexEqualValueLocus_iff.mp hv_det.2.2.1).1
    have hw_eq : F.val σ.1 (B.vertex w) = F.val τ.1 (B.vertex w) :=
      (mem_simplexEqualValueLocus_iff.mp hw_det.2.2.1).1
    refine ⟨hv_eq, hw_eq, ?_⟩
    by_contra hnot_gt
    have hall_le : ∀ z ∈ Δ, F.val σ.1 (B.vertex z) ≤ F.val τ.1 (B.vertex z) := by
      intro z hz
      rw [← hΔ_eq] at hz
      rcases Finset.mem_insert.mp hz with rfl | hzw
      · exact hv_eq.le
      · rcases Finset.mem_insert.mp hzw with rfl | hzu
        · exact hw_eq.le
        · rw [Finset.mem_singleton.mp hzu]; exact le_of_not_gt hnot_gt
    have hD0 : D = ∅ := detected_set_empty_of_same hΔ h₀ (Or.inl hall_le)
    have hvD : B.vertex v ∈ D := ⟨e₁, ‹_›, hv_det⟩
    rw [hD0] at hvD; exact hvD
  · rintro ⟨hv_eq, hw_eq, hu_gt⟩
    obtain ⟨x₀, x₁, _, hD_eq, _, hx₀_eq, hx₁_eq⟩ :=
      detected_set_one_pos hΔ hvw hvu hwu hΔ_eq h₀ hv_eq.le hw_eq.le hu_gt
    rw [hx₀_eq hv_eq, hx₁_eq hw_eq] at hD_eq
    have hvD : B.vertex v ∈ D := by dsimp only [D]; rw [hD_eq]; simp
    have hwD : B.vertex w ∈ D := by dsimp only [D]; rw [hD_eq]; simp
    exact ⟨hvv_ne, hvD, hwD⟩

private lemma third_vertex_of_shared_edge [DecidableEq W] {Δ : Finset W} (hcard : Δ.card = 3)
    {v w : W} (hvw : v ≠ w) (hsub : ({v, w} : Finset W) ⊆ Δ) :
    ∃ u : W, v ≠ u ∧ w ≠ u ∧ ({v, w, u} : Finset W) = Δ := by
  have hsdiff : (Δ \ {v, w}).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard, Finset.card_pair hvw]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hsdiff
  have hu_mem : u ∈ Δ \ {v, w} := hu_eq ▸ Finset.mem_singleton_self u
  have hvu : v ≠ u := fun hEq ↦ (Finset.mem_sdiff.mp hu_mem).2 (by simp [hEq])
  have hwu : w ≠ u := fun hEq ↦ (Finset.mem_sdiff.mp hu_mem).2 (by simp [hEq])
  refine ⟨u, hvu, hwu, ?_⟩
  ext z
  have hpart : Δ \ {v, w} ∪ {v, w} = Δ := Finset.sdiff_union_of_subset hsub
  rw [← hpart, hu_eq]; simp; tauto

/-- **Line-Segment Swap Characterization (Part 2 — Shared Interior Edge of `B`)**: for any
interior edge `{v, w}` shared by two triangles `Δ₁, Δ₂ ∈ B` (`IsSharedInteriorEdge B Δ₁ Δ₂ v w`)
and any pair `(σ, τ)` of simplices in `K`, `(σ, τ)` swaps along `{v, w}` between `Δ₁` and `Δ₂`
if and only if `(B.vertex v, B.vertex w)` is detected in **exactly one** of `Δ₁, Δ₂`. -/
theorem swapsAlongInteriorEdge_iff_xor_detected [DecidableEq W] {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B} {Δ₁ Δ₂ : Finset W} {v w : W}
    (hsh : IsSharedInteriorEdge B Δ₁ Δ₂ v w) {σ τ : K.faces} :
    SwapsAlongInteriorEdge K idx₀ F Δ₁ Δ₂ v w σ τ ↔
      Xor (IsSegmentDetectedInTriangleFor K idx₀ F Δ₁ (B.vertex v) (B.vertex w) σ τ)
          (IsSegmentDetectedInTriangleFor K idx₀ F Δ₂ (B.vertex v) (B.vertex w) σ τ) := by
  rcases hsh with ⟨hΔ₁, hΔ₂, hc₁, hc₂, hvw, hinter⟩
  have hsub₁ : ({v, w} : Finset W) ⊆ Δ₁ := hinter ▸ Finset.inter_subset_left
  have hsub₂ : ({v, w} : Finset W) ⊆ Δ₂ := hinter ▸ Finset.inter_subset_right
  obtain ⟨u₁, hvu₁, hwu₁, hΔ₁_eq⟩ := third_vertex_of_shared_edge hc₁ hvw hsub₁
  obtain ⟨u₂, hvu₂, hwu₂, hΔ₂_eq⟩ := third_vertex_of_shared_edge hc₂ hvw hsub₂
  by_cases hστ : σ = τ
  · subst hστ
    refine iff_of_false ?_ ?_
    · rintro ⟨_, hswap⟩
      have hu₁_mem : B.vertex u₁ ∈ faceRealization B Δ₁ \ faceRealization B {v, w} :=
        ⟨vertex_mem_faceRealization (hΔ₁_eq ▸ by simp), fun hm ↦ by
          rw [vertex_mem_faceRealization_iff] at hm; simp [hvu₁.symm, hwu₁.symm] at hm⟩
      have hu₂_mem : B.vertex u₂ ∈ faceRealization B Δ₂ \ faceRealization B {v, w} :=
        ⟨vertex_mem_faceRealization (hΔ₂_eq ▸ by simp), fun hm ↦ by
          rw [vertex_mem_faceRealization_iff] at hm; simp [hvu₂.symm, hwu₂.symm] at hm⟩
      exact (hswap _ hu₁_mem _ hu₂_mem).ne rfl
    · rintro (⟨⟨_, ⟨_, _, _, _, _, _, _, _, _, hs⟩, _⟩, _⟩ |
              ⟨⟨_, ⟨_, _, _, _, _, _, _, _, _, hs⟩, _⟩, _⟩) <;> exact hs.ne rfl
  · suffices ∀ {σ' τ' : K.faces}, idx₀ σ' < idx₀ τ' →
        (SwapsAlongInteriorEdge K idx₀ F Δ₁ Δ₂ v w σ' τ' ↔
          Xor (IsSegmentDetectedInTriangleFor K idx₀ F Δ₁ (B.vertex v) (B.vertex w) σ' τ')
              (IsSegmentDetectedInTriangleFor K idx₀ F Δ₂ (B.vertex v) (B.vertex w) σ' τ')) by
      rcases lt_or_gt_of_ne (idx₀.injective.ne hστ) with hlt | hgt
      · exact this hlt
      · rw [swapsAlongInteriorEdge_comm_simplices,
          isSegmentDetectedInTriangleFor_comm_simplices (Δ := Δ₁),
          isSegmentDetectedInTriangleFor_comm_simplices (Δ := Δ₂)]
        exact this hgt
    intro σ' τ' h₀
    rw [detected_edge_in_triangle_iff hΔ₁ hvw hvu₁ hwu₁ hΔ₁_eq h₀,
      detected_edge_in_triangle_iff hΔ₂ hvw hvu₂ hwu₂ hΔ₂_eq h₀]
    let h : B.Realization → ℝ := fun p ↦ F.val σ'.1 p - F.val τ'.1 p
    have hh : IsSimplicialPiecewiseLinear B h := F.isSimplicialPiecewiseLinear_sub σ'.2 τ'.2
    have hedge_iff : faceRealization B {v, w} ⊆
        simplexEqualValueLocus F σ'.1 τ'.1 Δ₁ ∩ simplexEqualValueLocus F σ'.1 τ'.1 Δ₂ ↔
        F.val σ'.1 (B.vertex v) = F.val τ'.1 (B.vertex v) ∧
        F.val σ'.1 (B.vertex w) = F.val τ'.1 (B.vertex w) := by
      constructor
      · intro hsub
        have hv_mem := hsub (vertex_mem_faceRealization (v := v) (Finset.mem_insert_self v {w}))
        have hw_mem := hsub (vertex_mem_faceRealization (v := w)
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self w)))
        exact ⟨(mem_simplexEqualValueLocus_iff.mp hv_mem.1).1,
          (mem_simplexEqualValueLocus_iff.mp hw_mem.1).1⟩
      · rintro ⟨hv0, hw0⟩ p hp
        have hp0 : h p = 0 := by
          rw [hh.eq_sum_of_mem_faceRealization hp, Finset.sum_pair hvw]
          dsimp only [h]
          rw [sub_eq_zero.mpr hv0, sub_eq_zero.mpr hw0]; ring
        exact ⟨mem_simplexEqualValueLocus_iff.mpr
            ⟨sub_eq_zero.mp hp0, faceRealization_mono hsub₁ hp⟩,
          mem_simplexEqualValueLocus_iff.mpr
            ⟨sub_eq_zero.mp hp0, faceRealization_mono hsub₂ hp⟩⟩
    have hval_on_diff : ∀ {Δ : Finset W} {u : W}
        (hvu : v ≠ u) (hwu : w ≠ u) (hΔ_eq : ({v, w, u} : Finset W) = Δ)
        (hv0 : F.val σ'.1 (B.vertex v) = F.val τ'.1 (B.vertex v))
        (hw0 : F.val σ'.1 (B.vertex w) = F.val τ'.1 (B.vertex w))
        {p : B.Realization} (hp : p ∈ faceRealization B Δ \ faceRealization B {v, w}),
        0 < p.1 u ∧ h p = p.1 u * h (B.vertex u) := by
      intro Δ u hvu' hwu' hΔ_eq' hv0 hw0 p ⟨hpΔ, hp_not⟩
      have hpu_ne : p.1 u ≠ 0 := by
        intro hpu0
        apply hp_not
        rw [mem_faceRealization_iff_forall_eq_zero]
        intro z hz
        by_cases hzu : z = u
        · exact hzu ▸ hpu0
        · exact mem_faceRealization_iff_forall_eq_zero.mp hpΔ z
            (by rw [← hΔ_eq']; simp [hzu]; simpa using hz)
      have hpu_pos : 0 < p.1 u := lt_of_le_of_ne
        (AbstractSimplicialComplex.Realization.nonneg B p u) hpu_ne.symm
      refine ⟨hpu_pos, ?_⟩
      rw [hh.eq_sum_of_mem_faceRealization hpΔ, ← hΔ_eq',
        Finset.sum_insert (by simp [hvw, hvu']), Finset.sum_pair hwu']
      have h1 : h (B.vertex v) = 0 := sub_eq_zero.mpr hv0
      have h2 : h (B.vertex w) = 0 := sub_eq_zero.mpr hw0
      rw [h1, h2]; ring
    constructor
    · rintro ⟨hedge, hswap⟩
      rcases hedge_iff.mp hedge with ⟨hv0, hw0⟩
      have hu₁_mem : B.vertex u₁ ∈ faceRealization B Δ₁ \ faceRealization B {v, w} :=
        ⟨vertex_mem_faceRealization (hΔ₁_eq ▸ by simp), fun hm ↦ by
          rw [vertex_mem_faceRealization_iff] at hm; simp [hvu₁.symm, hwu₁.symm] at hm⟩
      have hu₂_mem : B.vertex u₂ ∈ faceRealization B Δ₂ \ faceRealization B {v, w} :=
        ⟨vertex_mem_faceRealization (hΔ₂_eq ▸ by simp), fun hm ↦ by
          rw [vertex_mem_faceRealization_iff] at hm; simp [hvu₂.symm, hwu₂.symm] at hm⟩
      rcases (swapsAcrossPoints_iff_of_idx₀_lt h₀).mp (hswap _ hu₁_mem _ hu₂_mem) with
        ⟨hle₁, hgt₂⟩ | ⟨hgt₁, hle₂⟩
      · exact Or.inr ⟨⟨hv0, hw0, hgt₂⟩, fun ⟨_, _, hc⟩ ↦ not_le_of_gt hc hle₁⟩
      · exact Or.inl ⟨⟨hv0, hw0, hgt₁⟩, fun ⟨_, _, hc⟩ ↦ not_le_of_gt hc hle₂⟩
    · rintro (⟨⟨hv0, hw0, hgt₁⟩, hnot₂⟩ | ⟨⟨hv0, hw0, hgt₂⟩, hnot₁⟩)
      · have hle₂ : F.val σ'.1 (B.vertex u₂) ≤ F.val τ'.1 (B.vertex u₂) :=
          le_of_not_gt fun hgt₂ ↦ hnot₂ ⟨hv0, hw0, hgt₂⟩
        refine ⟨hedge_iff.mpr ⟨hv0, hw0⟩, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
        obtain ⟨hp₁u, hp₁_eq⟩ := hval_on_diff hvu₁ hwu₁ hΔ₁_eq hv0 hw0 hp₁
        obtain ⟨hp₂u, hp₂_eq⟩ := hval_on_diff hvu₂ hwu₂ hΔ₂_eq hv0 hw0 hp₂
        have hp₁_pos : 0 < h p₁ := hp₁_eq ▸ mul_pos hp₁u (sub_pos.mpr hgt₁)
        have hp₂_np : h p₂ ≤ 0 :=
          hp₂_eq ▸ mul_nonpos_of_nonneg_of_nonpos hp₂u.le (sub_nonpos.mpr hle₂)
        exact (swapsAcrossPoints_iff_of_idx₀_lt h₀).mpr
          (Or.inr ⟨sub_pos.mp hp₁_pos, sub_nonpos.mp hp₂_np⟩)
      · have hle₁ : F.val σ'.1 (B.vertex u₁) ≤ F.val τ'.1 (B.vertex u₁) :=
          le_of_not_gt fun hgt₁ ↦ hnot₁ ⟨hv0, hw0, hgt₁⟩
        refine ⟨hedge_iff.mpr ⟨hv0, hw0⟩, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
        obtain ⟨hp₁u, hp₁_eq⟩ := hval_on_diff hvu₁ hwu₁ hΔ₁_eq hv0 hw0 hp₁
        obtain ⟨hp₂u, hp₂_eq⟩ := hval_on_diff hvu₂ hwu₂ hΔ₂_eq hv0 hw0 hp₂
        have hp₁_np : h p₁ ≤ 0 :=
          hp₁_eq ▸ mul_nonpos_of_nonneg_of_nonpos hp₁u.le (sub_nonpos.mpr hle₁)
        have hp₂_pos : 0 < h p₂ := hp₂_eq ▸ mul_pos hp₂u (sub_pos.mpr hgt₂)
        exact (swapsAcrossPoints_iff_of_idx₀_lt h₀).mpr
          (Or.inl ⟨sub_nonpos.mp hp₁_np, sub_pos.mp hp₂_pos⟩)

end DetectionAndLemma

/-! ### Modified Step 1 dictionaries and XOR interior-edge labels -/

section Step1Algorithm

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- Dictionary $\mathcal{D}_1(\Delta)[(\sigma, \tau)]$: set of vertices in `B.Realization` detected
along the edges of triangle `Δ` for simplex pair `(σ, τ)`. -/
def step1Dict1 (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W} {n : ℕ}
    (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) (Δ : Finset W)
    (σ τ : K.faces) : Set B.Realization :=
  {v : B.Realization | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e v σ τ}

theorem step1Dict1_def (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W}
    {n : ℕ} (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) (Δ : Finset W)
    (σ τ : K.faces) :
    step1Dict1 K idx₀ F Δ σ τ =
      {v : B.Realization | ∃ e ∈ Δ.powersetCard 2, IsVertexDetectedAlongEdge K idx₀ F e v σ τ} := by
  rfl

/-- Dictionary $\mathcal{D}_2(\Delta)[(v, w)]$: set of simplex pairs `(σ, τ)` for which a
non-edge chord `(v, w)` (`v ≠ w`) has both endpoints in `step1Dict1 K idx₀ F Δ σ τ`. -/
def step1Dict2 (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W} {n : ℕ}
    (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) (Δ : Finset W)
    (v w : B.Realization) : Set (K.faces × K.faces) :=
  {p : K.faces × K.faces |
    v ≠ w ∧ v ∈ step1Dict1 K idx₀ F Δ p.1 p.2 ∧ w ∈ step1Dict1 K idx₀ F Δ p.1 p.2}

theorem step1Dict2_def (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W}
    {n : ℕ} (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) (Δ : Finset W)
    (v w : B.Realization) :
    step1Dict2 K idx₀ F Δ v w =
      {p : K.faces × K.faces |
        v ≠ w ∧ v ∈ step1Dict1 K idx₀ F Δ p.1 p.2 ∧ w ∈ step1Dict1 K idx₀ F Δ p.1 p.2} := by rfl

/-- Dictionary $\mathcal{D}_3(\Delta)[v]$: set of simplex pairs `(σ, τ)` for which `v` is the sole
detected vertex in `step1Dict1 K idx₀ F Δ σ τ` (no second vertex `w ≠ v` exists in `Δ`). -/
def step1Dict3 (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W} {n : ℕ}
    (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) (Δ : Finset W)
    (v : B.Realization) : Set (K.faces × K.faces) :=
  {p : K.faces × K.faces | step1Dict1 K idx₀ F Δ p.1 p.2 = {v}}

theorem step1Dict3_def (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W}
    {n : ℕ} (idx₀ : SimplexIndexing K n) (F : PLFiberedFiltration K B) (Δ : Finset W)
    (v : B.Realization) :
    step1Dict3 K idx₀ F Δ v = {p : K.faces × K.faces | step1Dict1 K idx₀ F Δ p.1 p.2 = {v}} := by
  rfl

/-- **Step 1 Chord Dictionary Correctness**: for any chord `IsTriangleChord B Δ v w`, a pair
`(σ, τ)` belongs to `step1Dict2 K idx₀ F Δ v w` if and only if `(σ, τ)` swaps along `(v, w)`. -/
theorem mem_step1Dict2_iff_swapsAlongChord {n : ℕ} {idx₀ : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {Δ : Finset W} {v w : B.Realization}
    (hc : IsTriangleChord B Δ v w) {p : K.faces × K.faces} :
    p ∈ step1Dict2 K idx₀ F Δ v w ↔ SwapsAlongChord K idx₀ F Δ v w p.1 p.2 :=
  (swapsAlongChord_iff_isSegmentDetectedInTriangleFor hc).symm

/-- Symmetric-difference (XOR) toggle of an element `a` in a `Finset`, removing `a` if already
present and inserting `a` otherwise. -/
def togglePair {α : Type*} [DecidableEq α] (S : Finset α) (a : α) : Finset α :=
  if a ∈ S then S.erase a else insert a S

@[simp]
theorem mem_togglePair_iff {α : Type*} [DecidableEq α] {S : Finset α} {a x : α} :
    x ∈ togglePair S a ↔ (if x = a then a ∉ S else x ∈ S) := by
  dsimp [togglePair]
  split_ifs with ha hxa hxa
  · subst hxa; simp [ha]
  · simp [Finset.mem_erase, hxa]
  · subst hxa; simp [ha]
  · simp [hxa]

/-- Step 1 XOR interior-edge label accumulator across the two adjacent triangles `[Δ₁, Δ₂]` of an
interior edge `{v, w}`: starts empty and toggles every canonically ordered pair `(σ, τ)` (`idx₀ σ
< idx₀ τ`) for which `(B.vertex v, B.vertex w)` is detected in `Δ₁` and then in `Δ₂`. -/
noncomputable def step1InteriorEdgeLabels (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (Δ₁ Δ₂ : Finset W) (v w : W) :
    Finset (K.faces × K.faces) := by
  classical
  let pairs : Finset (K.faces × K.faces) :=
    (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2).map
      (idx₀.symm.prodCongr idx₀.symm).toEmbedding
  let stepTri (S : Finset (K.faces × K.faces)) (Δ : Finset W) :
      Finset (K.faces × K.faces) :=
    pairs.toList.foldl
      (fun acc p ↦
        if IsSegmentDetectedInTriangleFor K idx₀ F Δ (B.vertex v) (B.vertex w) p.1 p.2 then
          togglePair acc p
        else acc) S
  exact stepTri (stepTri ∅ Δ₁) Δ₂

private lemma mem_foldl_toggle_iff {α : Type*} [DecidableEq α] (P : α → Prop)
    [DecidablePred P] (L : List α) (hnd : L.Nodup) (S : Finset α) (x : α) :
    x ∈ L.foldl (fun acc p ↦ if P p then togglePair acc p else acc) S ↔
      ((x ∈ L ∧ P x) ∧ x ∉ S) ∨ (¬ (x ∈ L ∧ P x) ∧ x ∈ S) := by
  induction L generalizing S with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, ht_nd⟩
    simp only [List.foldl_cons, ih ht_nd]
    by_cases hxa : x = a
    · subst hxa
      by_cases hPa : P x <;> simp [hPa, ha_not]
    · by_cases hPa : P a <;> by_cases hxt : x ∈ t <;> by_cases hPx : P x <;>
        simp [hPa, hxa, hxt, hPx]

/-- **Step 1 Interior-Edge Label Correctness**: for any shared interior edge
`IsSharedInteriorEdge B Δ₁ Δ₂ v w`, a pair `p = (σ, τ)` belongs to
`step1InteriorEdgeLabels K idx₀ F Δ₁ Δ₂ v w` if and only if `idx₀ p.1 < idx₀ p.2` and `(p.1, p.2)`
swaps along `{v, w}` between `Δ₁` and `Δ₂`. -/
theorem mem_step1InteriorEdgeLabels_iff_swapsAlongInteriorEdge [DecidableEq W] {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B} {Δ₁ Δ₂ : Finset W} {v w : W}
    (hsh : IsSharedInteriorEdge B Δ₁ Δ₂ v w) {p : K.faces × K.faces} :
    p ∈ step1InteriorEdgeLabels K idx₀ F Δ₁ Δ₂ v w ↔
      idx₀ p.1 < idx₀ p.2 ∧ SwapsAlongInteriorEdge K idx₀ F Δ₁ Δ₂ v w p.1 p.2 := by
  classical
  let pairs : Finset (K.faces × K.faces) :=
    (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 < q.2).map
      (idx₀.symm.prodCongr idx₀.symm).toEmbedding
  have hpairs_iff : ∀ x : K.faces × K.faces, x ∈ pairs ↔ idx₀ x.1 < idx₀ x.2 := by
    intro x
    simp only [pairs, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun hlt ↦ ⟨(idx₀ x.1, idx₀ x.2), hlt, by simp⟩⟩
    rintro ⟨⟨i, j⟩, hij, hx⟩
    have h1 : idx₀.symm i = x.1 := congrArg Prod.fst hx
    have h2 : idx₀.symm j = x.2 := congrArg Prod.snd hx
    rw [← h1, ← h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hij
  change p ∈ pairs.toList.foldl _ (pairs.toList.foldl _ ∅) ↔ _
  rw [mem_foldl_toggle_iff _ pairs.toList (Finset.nodup_toList _) _ p,
    mem_foldl_toggle_iff _ pairs.toList (Finset.nodup_toList _) ∅ p,
    Finset.mem_toList, hpairs_iff, swapsAlongInteriorEdge_iff_xor_detected hsh]
  by_cases hlt : idx₀ p.1 < idx₀ p.2 <;>
    by_cases hd₁ : IsSegmentDetectedInTriangleFor K idx₀ F Δ₁ (B.vertex v) (B.vertex w) p.1 p.2 <;>
    by_cases hd₂ : IsSegmentDetectedInTriangleFor K idx₀ F Δ₂ (B.vertex v) (B.vertex w) p.1 p.2 <;>
    simp [hlt, hd₁, hd₂, Xor]

/-- **Step 1-to-Step 2 Bridge Theorem**: when `e = {v, w}` is the sole equal-value locus separating
two points `p₁ ∈ Δ₁ \ {v, w}` and `p₂ ∈ Δ₂ \ {v, w}` across a shared interior edge (i.e., every
pair `(σ, τ)` inverted between `p₁` and `p₂` satisfies `{v, w} ⊆ I(σ, τ)`), the Step 1 XOR edge
label list `toList` represents the exact inversion set `(idx_f(·, p₁), idx_f(·, p₂))` required by
`runStep2Queue_correct`. -/
theorem representsInversionSet_step1InteriorEdgeQueue [DecidableEq W] {n : ℕ}
    {idx₀ : SimplexIndexing K n} {F : PLFiberedFiltration K B} {Δ₁ Δ₂ : Finset W} {v w : W}
    (hsh : IsSharedInteriorEdge B Δ₁ Δ₂ v w)
    {p₁ p₂ : B.Realization}
    (hp₁ : p₁ ∈ faceRealization B Δ₁ \ faceRealization B {v, w})
    (hp₂ : p₂ ∈ faceRealization B Δ₂ \ faceRealization B {v, w})
    (hwall : ∀ σ τ : K.faces, SwapsAcrossPoints K idx₀ F σ τ p₁ p₂ →
      SwapsAlongInteriorEdge K idx₀ F Δ₁ Δ₂ v w σ τ) :
    RepresentsInversionSet (inducedBundleIndexing K idx₀ F p₁)
      (inducedBundleIndexing K idx₀ F p₂)
      (step1InteriorEdgeLabels K idx₀ F Δ₁ Δ₂ v w).toList := by
  classical
  let S := step1InteriorEdgeLabels K idx₀ F Δ₁ Δ₂ v w
  rw [representsInversionSet_iff]
  refine ⟨?_, ?_, ?_⟩
  · have hnd := Finset.nodup_toList S
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij hsym
    have hne_get : S.toList[i] ≠ S.toList[j] := by
      rw [List.nodup_iff_injective_getElem] at hnd
      intro heq
      have hfin : (⟨i, hi⟩ : Fin S.toList.length) = ⟨j, hj⟩ := hnd heq
      exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
    have hi_lt : idx₀ S.toList[i].1 < idx₀ S.toList[i].2 :=
      ((mem_step1InteriorEdgeLabels_iff_swapsAlongInteriorEdge hsh).mp
        (Finset.mem_toList.mp (List.getElem_mem hi))).1
    have hj_lt : idx₀ S.toList[j].1 < idx₀ S.toList[j].2 :=
      ((mem_step1InteriorEdgeLabels_iff_swapsAlongInteriorEdge hsh).mp
        (Finset.mem_toList.mp (List.getElem_mem hj))).1
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne_get (Prod.ext h1 h2)
    · rw [h1, h2] at hi_lt; exact lt_asymm hi_lt hj_lt
  · intro p hp
    rcases ((mem_step1InteriorEdgeLabels_iff_swapsAlongInteriorEdge hsh).mp
      (Finset.mem_toList.mp hp)).2 with ⟨_, hswap⟩
    exact hswap p₁ hp₁ p₂ hp₂
  · intro σ τ hinv
    have hsw : SwapsAlongInteriorEdge K idx₀ F Δ₁ Δ₂ v w σ τ := hwall σ τ hinv
    rcases lt_or_gt_of_ne (idx₀.injective.ne hinv.ne) with hlt | hgt
    · refine ⟨(σ, τ), Finset.mem_toList.mpr
        ((mem_step1InteriorEdgeLabels_iff_swapsAlongInteriorEdge hsh).mpr ⟨hlt, hsw⟩), rfl⟩
    · refine ⟨(τ, σ), Finset.mem_toList.mpr
        ((mem_step1InteriorEdgeLabels_iff_swapsAlongInteriorEdge hsh).mpr
          ⟨hgt, swapsAlongInteriorEdge_comm_simplices.mp hsw⟩), Sym2.eq_swap⟩

end Step1Algorithm

end Papers.arxiv_2210_06424
