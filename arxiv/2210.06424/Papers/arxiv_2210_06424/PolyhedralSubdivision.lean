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

public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2210_06424.Defs

/-!
# Polyhedral Subdivision of the Base Space and Simplex-Indexing Constancy

This module formalizes the equal-value hyperplane loci $I(\sigma, \tau)$, the polyhedral
subdivision wall set of a simplicial base space $B$, the simplex-indexing constancy theorem on
polyhedral cells, closed-polyhedron template validity, and the higher-dimensional face-induction
characterization from Sections 2.3 and 3.2 of Abigail Hickok, *Computing Persistence Diagram
Bundles* (`arXiv:2210.06424v2`), under standard Lean axioms.

## Main declarations

* **Equal-value loci and higher-dimensional hyperplane slices**:
  `Papers.arxiv_2210_06424.equalValueLocus`,
  `Papers.arxiv_2210_06424.simplexEqualValueLocus`,
  `Papers.arxiv_2210_06424.isConvexPolyhedron_simplexEqualValueLocusCoords`,
  `Papers.arxiv_2210_06424.simplexEqualValueLocus_dichotomy`,
  `Papers.arxiv_2210_06424.simplexEqualValueLocus_inter_faceBoundary_eq_biUnion_facets`, and
  `Papers.arxiv_2210_06424.simplexEqualValueLocus_eq_convexHull_edge_intersections`.
* **Polyhedral subdivision wall set and open-cell constancy**:
  `Papers.arxiv_2210_06424.IsMaximalSimplex`,
  `Papers.arxiv_2210_06424.isClosed_faceRealization`,
  `Papers.arxiv_2210_06424.isOpen_faceInterior_of_isMaximalSimplex`,
  `Papers.arxiv_2210_06424.IsProperEqualValueSlice`,
  `Papers.arxiv_2210_06424.subdivisionWallSet`,
  `Papers.arxiv_2210_06424.openIndexCell`,
  `Papers.arxiv_2210_06424.isClosed_subdivisionWallSet`,
  `Papers.arxiv_2210_06424.isLocallyConstant_inducedBundleIndexing_compl`,
  `Papers.arxiv_2210_06424.inducedBundleIndexing_eq_of_isPreconnected`,
  `Papers.arxiv_2210_06424.bundleBirthDeathPairs_eq_of_isPreconnected`,
  `Papers.arxiv_2210_06424.bundleUnpairedSimplices_eq_of_isPreconnected`, and
  `Papers.arxiv_2210_06424.frontier_openIndexCell_subset_subdivisionWallSet`.
* **Closed polyhedral cells and universal template evaluation**:
  `Papers.arxiv_2210_06424.closedIndexPolyhedron`,
  `Papers.arxiv_2210_06424.closedIndexPolyhedronCoords`,
  `Papers.arxiv_2210_06424.isConvexPolyhedron_closedIndexPolyhedronCoords`,
  `Papers.arxiv_2210_06424.iUnion_closedIndexPolyhedron_eq_univ`,
  `Papers.arxiv_2210_06424.isCompatibleSimplexIndexing_of_mem_closedIndexPolyhedron`,
  `Papers.arxiv_2210_06424.offDiagonalPersistenceDiagram_eq_of_mem_closedIndexPolyhedron`, and
  `Papers.arxiv_2210_06424.templateDiagramSet_eq_of_mem_closedIndexPolyhedron`.

## Source correspondence

* `arXiv:2210.06424v2`, `background.tex` L78–94: equal-value loci $I(\sigma, \tau)$, polyhedral
  subdivision
  boundaries, constancy of $\mathrm{idx}_f$ and `(birth, death)` simplex pairs on polyhedral
  cells, and closed-polyhedron template evaluation.
* `arXiv:2210.06424v2`, `computing.tex` L127–145: higher-dimensional
  hyperplane-simplex intersections $P_{\sigma, \tau, \Delta}$, inductive $(m - 1)$-face boundary
  decomposition, and determination from $1$-skeleton edge intersections.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_06424

open Set

/-! ### Equal-value loci and higher-dimensional simplex hyperplane slices -/

section EqualValueLocus

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- Equal-value locus $I(\sigma, \tau) = \{p \in B \mid f(\sigma, p) = f(\tau, p)\}$ of two
simplices `σ, τ` under a piecewise-linear fibered filtration `F`. -/
def equalValueLocus (F : PLFiberedFiltration K B) (σ τ : Finset V) : Set B.Realization :=
  {p : B.Realization | F.val σ p = F.val τ p}

theorem equalValueLocus_def (F : PLFiberedFiltration K B) (σ τ : Finset V) :
    equalValueLocus F σ τ = {p : B.Realization | F.val σ p = F.val τ p} := by rfl

@[simp]
theorem mem_equalValueLocus_iff {F : PLFiberedFiltration K B} {σ τ : Finset V}
    {p : B.Realization} :
    p ∈ equalValueLocus F σ τ ↔ F.val σ p = F.val τ p := by rfl

@[simp]
theorem equalValueLocus_self (F : PLFiberedFiltration K B) (σ : Finset V) :
    equalValueLocus F σ σ = Set.univ := by
  ext p; simp

theorem equalValueLocus_comm (F : PLFiberedFiltration K B) (σ τ : Finset V) :
    equalValueLocus F σ τ = equalValueLocus F τ σ := by
  ext p; simp [eq_comm]

/-- For simplices `σ, τ ∈ K`, the equal-value locus `equalValueLocus F σ τ` is closed in
`B.Realization`. -/
theorem isClosed_equalValueLocus (F : PLFiberedFiltration K B) {σ τ : Finset V}
    (hσ : σ ∈ K) (hτ : τ ∈ K) : IsClosed (equalValueLocus F σ τ) :=
  isClosed_eq (F.continuous_val hσ) (F.continuous_val hτ)

/-- Difference function `p ↦ F.val σ p - F.val τ p` is simplicial piecewise-linear whenever
`σ, τ ∈ K`. -/
theorem PLFiberedFiltration.isSimplicialPiecewiseLinear_sub (F : PLFiberedFiltration K B)
    {σ τ : Finset V} (hσ : σ ∈ K) (hτ : τ ∈ K) :
    IsSimplicialPiecewiseLinear B (fun p ↦ F.val σ p - F.val τ p) :=
  (F.piecewiseLinear σ hσ).sub (F.piecewiseLinear τ hτ)

/-- Intersection $P_{\sigma, \tau, \Delta} = I(\sigma, \tau) \cap \Delta$ of an equal-value locus
with a closed geometric simplex `faceRealization B Δ`. -/
def simplexEqualValueLocus (F : PLFiberedFiltration K B) (σ τ : Finset V) (Δ : Finset W) :
    Set B.Realization :=
  equalValueLocus F σ τ ∩ faceRealization B Δ

theorem simplexEqualValueLocus_def (F : PLFiberedFiltration K B) (σ τ : Finset V)
    (Δ : Finset W) :
    simplexEqualValueLocus F σ τ Δ = equalValueLocus F σ τ ∩ faceRealization B Δ := by rfl

@[simp]
theorem mem_simplexEqualValueLocus_iff {F : PLFiberedFiltration K B} {σ τ : Finset V}
    {Δ : Finset W} {p : B.Realization} :
    p ∈ simplexEqualValueLocus F σ τ Δ ↔ F.val σ p = F.val τ p ∧ p ∈ faceRealization B Δ := by
  rfl

/-- `simplexEqualValueLocus F σ τ Δ` coincides with the zero locus of `F.val σ - F.val τ` on `Δ`.
-/
theorem simplexEqualValueLocus_eq_simplexZeroLocus (F : PLFiberedFiltration K B)
    (σ τ : Finset V) (Δ : Finset W) :
    simplexEqualValueLocus F σ τ Δ =
      simplexZeroLocus B (fun p ↦ F.val σ p - F.val τ p) Δ := by
  ext p
  simp [sub_eq_zero, and_comm]

theorem simplexEqualValueLocus_comm (F : PLFiberedFiltration K B) (σ τ : Finset V)
    (Δ : Finset W) :
    simplexEqualValueLocus F σ τ Δ = simplexEqualValueLocus F τ σ Δ := by
  rw [simplexEqualValueLocus_def, equalValueLocus_comm, ← simplexEqualValueLocus_def]

/-- In simplex barycentric coordinates `Δ → ℝ`, the hyperplane intersection slice of `(σ, τ)` on
`Δ` is a convex polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_simplexEqualValueLocusCoords (F : PLFiberedFiltration K B)
    (σ τ : Finset V) (Δ : Finset W) :
    TauCeti.IsConvexPolyhedron
      (simplexZeroLocusCoords B (fun p ↦ F.val σ p - F.val τ p) Δ) :=
  isConvexPolyhedron_simplexZeroLocusCoords B (fun p ↦ F.val σ p - F.val τ p) Δ

/-- Inductive boundary-face decomposition for higher-dimensional hyperplane slices: on any face
`τ` of `B`, the boundary of $P_{\sigma, \rho, \tau}$ is the union of $P_{\sigma, \rho, \eta}$ over
all codimension-one faces `η` of `τ`. -/
theorem simplexEqualValueLocus_inter_faceBoundary_eq_biUnion_facets
    (F : PLFiberedFiltration K B) (σ ρ : Finset V) (τ : Finset W) :
    simplexEqualValueLocus F σ ρ τ ∩ faceBoundary B τ =
      ⋃ η ∈ τ.powersetCard (τ.card - 1), simplexEqualValueLocus F σ ρ η := by
  simp_rw [simplexEqualValueLocus_eq_simplexZeroLocus]
  exact simplexZeroLocus_inter_faceBoundary_eq_biUnion_facets B _ τ

/-- Higher-dimensional edge-intersection theorem: for any simplex `Δ ∈ B` with `2 ≤ Δ.card` and
any `σ, ρ ∈ K`, the polyhedral slice `simplexEqualValueLocus F σ ρ Δ` is completely determined as
the convex hull of its intersections with the $1$-dimensional edges (`Δ.powersetCard 2`) of `Δ`. -/
theorem simplexEqualValueLocus_eq_convexHull_edge_intersections (F : PLFiberedFiltration K B)
    {σ ρ : Finset V} (hσ : σ ∈ K) (hρ : ρ ∈ K) {Δ : Finset W} (hΔ : Δ ∈ B)
    (hcard : 2 ≤ Δ.card) (p : B.Realization) :
    p ∈ simplexEqualValueLocus F σ ρ Δ ↔
      p.1 ∈ convexHull ℝ
        ((Subtype.val : B.Realization → (W →₀ ℝ)) ''
          (⋃ e ∈ Δ.powersetCard 2, simplexEqualValueLocus F σ ρ e)) := by
  simp_rw [simplexEqualValueLocus_eq_simplexZeroLocus]
  exact simplexZeroLocus_eq_convexHull_edge_intersections
    (F.isSimplicialPiecewiseLinear_sub hσ hρ) hΔ hcard p

/-- Four-way classification of $I(\sigma, \tau) \cap \Delta$ on an arbitrary simplex `Δ ∈ B`:
it is empty, all of `faceRealization B Δ`, a single vertex `{B.vertex v}` (`v ∈ Δ`), or a proper
hyperplane slice `∅ ⊂ I(σ, τ) ∩ Δ ⊂ Δ` (which moreover contains at least two distinct points
whenever `3 ≤ Δ.card`). -/
theorem simplexEqualValueLocus_dichotomy (F : PLFiberedFiltration K B) {σ τ : Finset V}
    (hσ : σ ∈ K) (hρ : τ ∈ K) {Δ : Finset W} (hΔ : Δ ∈ B) :
    simplexEqualValueLocus F σ τ Δ = ∅ ∨
      simplexEqualValueLocus F σ τ Δ = faceRealization B Δ ∨
      (∃ v ∈ Δ, simplexEqualValueLocus F σ τ Δ = {B.vertex v}) ∨
      ((simplexEqualValueLocus F σ τ Δ).Nonempty ∧
        simplexEqualValueLocus F σ τ Δ ⊂ faceRealization B Δ ∧
        (3 ≤ Δ.card → ∃ x ∈ simplexEqualValueLocus F σ τ Δ,
          ∃ y ∈ simplexEqualValueLocus F σ τ Δ, x ≠ y)) := by
  classical
  let S := simplexEqualValueLocus F σ τ Δ
  by_cases hemp : S = ∅
  · exact Or.inl hemp
  · by_cases hfull : S = faceRealization B Δ
    · exact Or.inr (Or.inl hfull)
    · by_cases hvert : ∃ v ∈ Δ, S = {B.vertex v}
      · exact Or.inr (Or.inr (Or.inl hvert))
      · right; right; right
        have hne : S.Nonempty := nonempty_iff_ne_empty.mpr hemp
        have hsub : S ⊆ faceRealization B Δ := fun _ hp ↦ hp.2
        refine ⟨hne, ssubset_of_subset_of_ne hsub hfull, fun hcard ↦ ?_⟩
        obtain ⟨p₀, hp₀⟩ := hne
        by_contra huniq
        push Not at huniq
        have hS_eq : S = {p₀} := by
          ext q; simp only [mem_singleton_iff]
          exact ⟨fun hq ↦ huniq q hq p₀ hp₀, fun hq ↦ hq ▸ hp₀⟩
        let h : B.Realization → ℝ := fun p ↦ F.val σ p - F.val τ p
        have hh : IsSimplicialPiecewiseLinear B h := F.isSimplicialPiecewiseLinear_sub hσ hρ
        have hp₀_zero : p₀ ∈ simplexZeroLocus B h Δ := by
          rwa [← simplexEqualValueLocus_eq_simplexZeroLocus]
        by_cases hsupp1 : p₀.1.support.card ≤ 1
        · have hpos : 0 < p₀.1.support.card := by
            by_contra h0
            have hsum := AbstractSimplicialComplex.Realization.sum_eq_one B p₀
            simp [Finsupp.sum, Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)] at hsum
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : p₀.1.support.card = 1)
          have hp₀_v : p₀ = B.vertex v :=
            AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq B p₀ hv
          have hvΔ : v ∈ Δ :=
            (mem_faceRealization_iff.mp hp₀.2) (hv ▸ Finset.mem_singleton_self v)
          exact hvert ⟨v, hvΔ, hp₀_v ▸ hS_eq⟩
        · push Not at hsupp1
          by_cases hall0 : ∀ v ∈ p₀.1.support, h (B.vertex v) = 0
          · obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp hsupp1
            have huS : B.vertex u ∈ S := by
              dsimp only [S]
              rw [simplexEqualValueLocus_eq_simplexZeroLocus, vertex_mem_simplexZeroLocus_iff]
              exact ⟨(mem_faceRealization_iff.mp hp₀.2) hu, hall0 u hu⟩
            have hwS : B.vertex w ∈ S := by
              dsimp only [S]
              rw [simplexEqualValueLocus_eq_simplexZeroLocus, vertex_mem_simplexZeroLocus_iff]
              exact ⟨(mem_faceRealization_iff.mp hp₀.2) hw, hall0 w hw⟩
            exact huw (B.vertex_injective (huniq _ huS _ hwS))
          · push Not at hall0
            obtain ⟨u₀, hu₀_supp, hu₀_ne⟩ := hall0
            have hsum0 : ∑ v ∈ p₀.1.support, p₀.1 v * h (B.vertex v) = 0 :=
              (hh.eq_sum_of_mem_faceRealization
                (mem_faceRealization_iff.mpr (Finset.Subset.refl _))).symm.trans
                (mem_simplexZeroLocus_iff.mp hp₀_zero).2
            have hex_pos_neg : (∃ u ∈ p₀.1.support, 0 < h (B.vertex u)) ∧
                (∃ w ∈ p₀.1.support, h (B.vertex w) < 0) := by
              rcases lt_or_gt_of_ne hu₀_ne with hneg | hpos
              · refine ⟨?_, ⟨u₀, hu₀_supp, hneg⟩⟩
                by_contra hno; push Not at hno
                have hle : ∀ v ∈ p₀.1.support, p₀.1 v * h (B.vertex v) ≤ 0 := fun v hv ↦
                  mul_nonpos_of_nonneg_of_nonpos
                    (AbstractSimplicialComplex.Realization.nonneg B p₀ v) (hno v hv)
                have hlt : p₀.1 u₀ * h (B.vertex u₀) < 0 :=
                  mul_neg_of_pos_of_neg
                    (AbstractSimplicialComplex.Realization.pos_of_mem_support B p₀ hu₀_supp) hneg
                have hlt_sum := Finset.sum_lt_sum hle ⟨u₀, hu₀_supp, hlt⟩
                simp only [Finset.sum_const_zero] at hlt_sum
                linarith
              · refine ⟨⟨u₀, hu₀_supp, hpos⟩, ?_⟩
                by_contra hno; push Not at hno
                have hge : ∀ v ∈ p₀.1.support, 0 ≤ p₀.1 v * h (B.vertex v) := fun v hv ↦
                  mul_nonneg (AbstractSimplicialComplex.Realization.nonneg B p₀ v) (hno v hv)
                have hgt : 0 < p₀.1 u₀ * h (B.vertex u₀) :=
                  mul_pos
                    (AbstractSimplicialComplex.Realization.pos_of_mem_support B p₀ hu₀_supp) hpos
                linarith [Finset.sum_pos' hge ⟨u₀, hu₀_supp, hgt⟩]
            obtain ⟨⟨u, hu_supp, hu_pos⟩, ⟨w, hw_supp, hw_neg⟩⟩ := hex_pos_neg
            have huΔ : u ∈ Δ := (mem_faceRealization_iff.mp hp₀.2) hu_supp
            have hwΔ : w ∈ Δ := (mem_faceRealization_iff.mp hp₀.2) hw_supp
            have huw : u ≠ w := fun hEq ↦ by rw [hEq] at hu_pos; linarith
            have hrem : 0 < (Δ \ {u, w}).card := by
              have hsub_uw : ({u, w} : Finset W) ⊆ Δ :=
                Finset.insert_subset_iff.mpr ⟨huΔ, Finset.singleton_subset_iff.mpr hwΔ⟩
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_uw, Finset.card_pair huw]
              omega
            obtain ⟨z, hz_mem⟩ := Finset.card_pos.mp hrem
            have hzΔ : z ∈ Δ := (Finset.mem_sdiff.mp hz_mem).1
            have hzu : z ≠ u := fun hEq ↦ (Finset.mem_sdiff.mp hz_mem).2 (by simp [hEq])
            have hzw : z ≠ w := fun hEq ↦ (Finset.mem_sdiff.mp hz_mem).2 (by simp [hEq])
            have huw_mem : ({u, w} : Finset W) ∈ B :=
              B.isRelLowerSet_faces.mem_of_le hΔ
                (Finset.insert_subset_iff.mpr ⟨huΔ, Finset.singleton_subset_iff.mpr hwΔ⟩)
                (by simp)
            let q₁ := edgeZeroPoint (h := h) huw_mem (mul_neg_of_pos_of_neg hu_pos hw_neg)
            have hq₁_S : q₁ ∈ S := by
              dsimp only [S]
              rw [simplexEqualValueLocus_eq_simplexZeroLocus]
              exact simplexZeroLocus_mono
                (Finset.insert_subset_iff.mpr ⟨huΔ, Finset.singleton_subset_iff.mpr hwΔ⟩)
                (edgeZeroPoint_mem_simplexZeroLocus hh huw_mem _)
            have hq₁_supp : q₁.1.support = {u, w} :=
              mem_faceInterior_iff.mp
                (edgeZeroPoint_mem_faceInterior huw_mem (mul_neg_of_pos_of_neg hu_pos hw_neg))
            rcases lt_trichotomy (h (B.vertex z)) 0 with hz_neg | hz_zero | hz_pos
            · have huz_mem : ({u, z} : Finset W) ∈ B :=
                B.isRelLowerSet_faces.mem_of_le hΔ
                  (Finset.insert_subset_iff.mpr ⟨huΔ, Finset.singleton_subset_iff.mpr hzΔ⟩)
                  (by simp)
              let q₂ := edgeZeroPoint (h := h) huz_mem (mul_neg_of_pos_of_neg hu_pos hz_neg)
              have hq₂_S : q₂ ∈ S := by
                dsimp only [S]
                rw [simplexEqualValueLocus_eq_simplexZeroLocus]
                exact simplexZeroLocus_mono
                  (Finset.insert_subset_iff.mpr ⟨huΔ, Finset.singleton_subset_iff.mpr hzΔ⟩)
                  (edgeZeroPoint_mem_simplexZeroLocus hh huz_mem _)
              have hq₂_supp : q₂.1.support = {u, z} :=
                mem_faceInterior_iff.mp
                  (edgeZeroPoint_mem_faceInterior huz_mem (mul_neg_of_pos_of_neg hu_pos hz_neg))
              have h12 : q₁ = q₂ := huniq q₁ hq₁_S q₂ hq₂_S
              have hz_in : z ∈ ({u, w} : Finset W) := by
                rw [← hq₁_supp, h12, hq₂_supp]; simp
              rcases Finset.mem_insert.mp hz_in with rfl | hzw'
              · exact hzu rfl
              · exact hzw (Finset.mem_singleton.mp hzw')
            · have hq₂_S : B.vertex z ∈ S := by
                dsimp only [S]
                rw [simplexEqualValueLocus_eq_simplexZeroLocus, vertex_mem_simplexZeroLocus_iff]
                exact ⟨hzΔ, hz_zero⟩
              have h12 : q₁ = B.vertex z := huniq q₁ hq₁_S (B.vertex z) hq₂_S
              exact edgeZeroPoint_ne_vertex huw_mem (mul_neg_of_pos_of_neg hu_pos hw_neg) z h12
            · have hzw_mem : ({z, w} : Finset W) ∈ B :=
                B.isRelLowerSet_faces.mem_of_le hΔ
                  (Finset.insert_subset_iff.mpr ⟨hzΔ, Finset.singleton_subset_iff.mpr hwΔ⟩)
                  (by simp)
              let q₂ := edgeZeroPoint (h := h) hzw_mem (mul_neg_of_pos_of_neg hz_pos hw_neg)
              have hq₂_S : q₂ ∈ S := by
                dsimp only [S]
                rw [simplexEqualValueLocus_eq_simplexZeroLocus]
                exact simplexZeroLocus_mono
                  (Finset.insert_subset_iff.mpr ⟨hzΔ, Finset.singleton_subset_iff.mpr hwΔ⟩)
                  (edgeZeroPoint_mem_simplexZeroLocus hh hzw_mem _)
              have hq₂_supp : q₂.1.support = {z, w} :=
                mem_faceInterior_iff.mp
                  (edgeZeroPoint_mem_faceInterior hzw_mem (mul_neg_of_pos_of_neg hz_pos hw_neg))
              have h12 : q₁ = q₂ := huniq q₁ hq₁_S q₂ hq₂_S
              have hz_in : z ∈ ({u, w} : Finset W) := by
                rw [← hq₁_supp, h12, hq₂_supp]; simp
              rcases Finset.mem_insert.mp hz_in with rfl | hzw'
              · exact hzu rfl
              · exact hzw (Finset.mem_singleton.mp hzw')

end EqualValueLocus

/-! ### Topological properties of faces, subdivision walls, and open-cell constancy -/

section SubdivisionConstancy

variable {V W : Type*}

/-- A simplex `Δ ∈ B` is maximal (a facet of `B`) if no simplex of `B` strictly contains `Δ`. -/
def IsMaximalSimplex (B : AbstractSimplicialComplex W) (Δ : Finset W) : Prop :=
  Δ ∈ B ∧ ∀ ⦃Δ' : Finset W⦄, Δ' ∈ B → ¬ Δ ⊂ Δ'

theorem isMaximalSimplex_def (B : AbstractSimplicialComplex W) (Δ : Finset W) :
    IsMaximalSimplex B Δ = (Δ ∈ B ∧ ∀ ⦃Δ' : Finset W⦄, Δ' ∈ B → ¬ Δ ⊂ Δ') := by rfl

@[simp]
theorem isMaximalSimplex_iff {B : AbstractSimplicialComplex W} {Δ : Finset W} :
    IsMaximalSimplex B Δ ↔ Δ ∈ B ∧ ∀ ⦃Δ' : Finset W⦄, Δ' ∈ B → ¬ Δ ⊂ Δ' := by rfl

/-- Every closed geometric face `faceRealization B Δ` is closed in `B.Realization`. -/
theorem isClosed_faceRealization (B : AbstractSimplicialComplex W) (Δ : Finset W) :
    IsClosed (faceRealization B Δ) := by
  classical
  rw [AbstractSimplicialComplex.isClosed_iff_faceInclusion]
  intro σ
  have hpre : B.faceInclusion σ ⁻¹' faceRealization B Δ =
      ⋂ v ∈ σ.1 \ Δ, {x : AbstractSimplicialComplex.StandardSimplex σ.1 | x.1 v = 0} := by
    ext x
    simp only [mem_preimage, mem_faceRealization_iff_forall_eq_zero, mem_iInter,
      Finset.mem_sdiff]
    constructor
    · intro hx v ⟨_, hvΔ⟩
      have hval := congrArg (fun f : W →₀ ℝ ↦ f v) (B.faceInclusion_val σ x)
      exact hval.symm.trans (hx v hvΔ)
    · intro hx v hvΔ
      have hval := congrArg (fun f : W →₀ ℝ ↦ f v) (B.faceInclusion_val σ x)
      by_cases hvσ : v ∈ σ.1
      · exact hval.trans (hx v ⟨hvσ, hvΔ⟩)
      · exact hval.trans (Finsupp.notMem_support_iff.mp fun hm ↦
          hvσ (AbstractSimplicialComplex.StandardSimplex.support_subset x hm))
  rw [hpre]
  refine isClosed_biInter fun v _ ↦ isClosed_eq ?_ continuous_const
  exact ((continuous_apply v).comp
    (B.continuous_realization_coe.comp (B.continuous_faceInclusion σ))).congr
    fun x ↦ congrArg (fun f : W →₀ ℝ ↦ f v) (B.faceInclusion_val σ x)

/-- For every maximal simplex `Δ` of `B`, its open interior `faceInterior B Δ` is an open subset
of `B.Realization`. -/
theorem isOpen_faceInterior_of_isMaximalSimplex {B : AbstractSimplicialComplex W} {Δ : Finset W}
    (hmax : IsMaximalSimplex B Δ) : IsOpen (faceInterior B Δ) := by
  classical
  rw [← isClosed_compl_iff, AbstractSimplicialComplex.isClosed_iff_faceInclusion]
  intro σ
  by_cases hsub : Δ ⊆ σ.1
  · have hσ_eq : σ.1 = Δ := by
      by_contra hne
      exact hmax.2 σ.2 (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
    have hpre : B.faceInclusion σ ⁻¹' (faceInterior B Δ)ᶜ =
        ⋃ v ∈ Δ, {x : AbstractSimplicialComplex.StandardSimplex σ.1 | x.1 v = 0} := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_faceInterior_iff, mem_iUnion]
      have hx_sub : (B.faceInclusion σ x).1.support ⊆ Δ := by
        simpa [hσ_eq] using AbstractSimplicialComplex.StandardSimplex.support_subset x
      have hx_val : ∀ v : W, (B.faceInclusion σ x).1 v = x.1 v :=
        fun v ↦ congrArg (fun f : W →₀ ℝ ↦ f v) (B.faceInclusion_val σ x)
      constructor
      · intro hne_supp
        obtain ⟨v, hvΔ, hvn⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hx_sub, hne_supp⟩)
        exact ⟨v, hvΔ, (hx_val v).symm.trans (Finsupp.notMem_support_iff.mp hvn)⟩
      · rintro ⟨v, hvΔ, hxv0⟩ heq
        exact Finsupp.mem_support_iff.mp (heq ▸ hvΔ) ((hx_val v).trans hxv0)
    rw [hpre]
    refine isClosed_biUnion_finset fun v _ ↦ isClosed_eq ?_ continuous_const
    exact ((continuous_apply v).comp
      (B.continuous_realization_coe.comp (B.continuous_faceInclusion σ))).congr
      fun x ↦ congrArg (fun f : W →₀ ℝ ↦ f v) (B.faceInclusion_val σ x)
  · have hpre : B.faceInclusion σ ⁻¹' (faceInterior B Δ)ᶜ = Set.univ := by
      ext x
      simp only [mem_preimage, mem_compl_iff, mem_faceInterior_iff, mem_univ, iff_true]
      intro heq
      apply hsub
      rw [← heq]
      simpa [B.faceInclusion_val σ x] using
        AbstractSimplicialComplex.StandardSimplex.support_subset x
    rw [hpre]
    exact isClosed_univ

/-- Predicate that $I(\sigma, \tau) \cap \Delta$ is a nonempty proper subset of `faceRealization B
Δ`, corresponding to $\emptyset \subsetneq (I(\sigma, \tau) \cap \Delta) \subsetneq \Delta$. -/
def IsProperEqualValueSlice {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} (F : PLFiberedFiltration K B)
    (σ τ : Finset V) (Δ : Finset W) : Prop :=
  (simplexEqualValueLocus F σ τ Δ).Nonempty ∧
    simplexEqualValueLocus F σ τ Δ ≠ faceRealization B Δ

theorem isProperEqualValueSlice_def {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} (F : PLFiberedFiltration K B)
    (σ τ : Finset V) (Δ : Finset W) :
    IsProperEqualValueSlice F σ τ Δ =
      ((simplexEqualValueLocus F σ τ Δ).Nonempty ∧
        simplexEqualValueLocus F σ τ Δ ≠ faceRealization B Δ) := by rfl

/-- Boundary wall set of the polyhedral subdivision of `B.Realization` induced by `F`:
$\bigcup_{\Delta \in B} \partial \Delta \cup \bigcup_{\Delta \in B} \bigcup_{\sigma, \tau \in K}
\{I(\sigma, \tau) \cap \Delta \mid \emptyset \subsetneq I(\sigma, \tau) \cap \Delta \subsetneq
\Delta\}$. -/
def subdivisionWallSet (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W}
    (F : PLFiberedFiltration K B) : Set B.Realization :=
  (⋃ Δ ∈ B, faceBoundary B Δ) ∪
    ⋃ Δ ∈ B, ⋃ σ : K.faces, ⋃ τ : K.faces,
      ⋃ (_ : IsProperEqualValueSlice F σ.1 τ.1 Δ), simplexEqualValueLocus F σ.1 τ.1 Δ

theorem subdivisionWallSet_def (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} (F : PLFiberedFiltration K B) :
    subdivisionWallSet K F =
      (⋃ Δ ∈ B, faceBoundary B Δ) ∪
        ⋃ Δ ∈ B, ⋃ σ : K.faces, ⋃ τ : K.faces,
          ⋃ (_ : IsProperEqualValueSlice F σ.1 τ.1 Δ), simplexEqualValueLocus F σ.1 τ.1 Δ := by
  rfl

/-- If `p ∉ subdivisionWallSet K F`, then `p.1.support` is a maximal simplex of `B`. -/
theorem isMaximalSimplex_support_of_notMem_subdivisionWallSet
    {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}
    {F : PLFiberedFiltration K B} {p : B.Realization} (hp : p ∉ subdivisionWallSet K F) :
    IsMaximalSimplex B p.1.support := by
  refine ⟨B.support_mem p, fun Δ' hΔ' hssub ↦ hp (Or.inl ?_)⟩
  exact mem_iUnion₂.mpr ⟨Δ', hΔ', mem_faceBoundary_iff.mpr hssub⟩

/-- If `p ∉ subdivisionWallSet K F` and `p ∈ faceRealization B Δ` with `Δ ∈ B`, then
`p ∈ faceInterior B Δ` and any equal-value relation `F.val σ.1 p = F.val τ.1 p` holds identically
across `faceRealization B Δ`. -/
theorem eq_on_faceRealization_of_notMem_subdivisionWallSet
    {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}
    {F : PLFiberedFiltration K B} {p : B.Realization} (hp : p ∉ subdivisionWallSet K F)
    {Δ : Finset W} (hΔ : Δ ∈ B) (hpΔ : p ∈ faceRealization B Δ) :
    p ∈ faceInterior B Δ ∧
      ∀ ⦃σ τ : K.faces⦄, F.val σ.1 p = F.val τ.1 p →
        ∀ q ∈ faceRealization B Δ, F.val σ.1 q = F.val τ.1 q := by
  have hp_int : p ∈ faceInterior B Δ := by
    rcases (faceRealization_eq_faceInterior_union_faceBoundary B Δ ▸ hpΔ) with hint | hbdry
    · exact hint
    · exact (hp (Or.inl (mem_iUnion₂.mpr ⟨Δ, hΔ, hbdry⟩))).elim
  refine ⟨hp_int, fun σ τ heq q hq ↦ ?_⟩
  by_contra hne_q
  have hprop : IsProperEqualValueSlice F σ.1 τ.1 Δ := by
    refine ⟨⟨p, heq, hpΔ⟩, fun hfull ↦ ?_⟩
    have hq_mem : q ∈ simplexEqualValueLocus F σ.1 τ.1 Δ := hfull ▸ hq
    exact hne_q hq_mem.1
  exact hp (Or.inr (mem_iUnion₂.mpr ⟨Δ, hΔ, mem_iUnion.mpr ⟨σ, mem_iUnion.mpr ⟨τ,
    mem_iUnion.mpr ⟨hprop, heq, hpΔ⟩⟩⟩⟩))

/-- Open polyhedral cell around a base point `p₀ : B.Realization`, defined inside
`faceInterior B p₀.1.support` by preserving all strict filtration inequalities holding at `p₀`. -/
def openIndexCell (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W}
    (F : PLFiberedFiltration K B) (p₀ : B.Realization) : Set B.Realization :=
  faceInterior B p₀.1.support ∩
    ⋂ p : K.faces × K.faces,
      ⋂ (_ : F.val p.1.1 p₀ < F.val p.2.1 p₀),
        {q : B.Realization | F.val p.1.1 q < F.val p.2.1 q}

theorem openIndexCell_def (K : PreAbstractSimplicialComplex V) {B : AbstractSimplicialComplex W}
    (F : PLFiberedFiltration K B) (p₀ : B.Realization) :
    openIndexCell K F p₀ =
      faceInterior B p₀.1.support ∩
        ⋂ p : K.faces × K.faces,
          ⋂ (_ : F.val p.1.1 p₀ < F.val p.2.1 p₀),
            {q : B.Realization | F.val p.1.1 q < F.val p.2.1 q} := by rfl

theorem self_mem_openIndexCell (K : PreAbstractSimplicialComplex V)
    {B : AbstractSimplicialComplex W} (F : PLFiberedFiltration K B) (p₀ : B.Realization) :
    p₀ ∈ openIndexCell K F p₀ :=
  ⟨mem_faceInterior_iff.mpr rfl, mem_iInter.mpr fun _ ↦ mem_iInter.mpr fun h ↦ h⟩

/-- When `K.faces` is finite (witnessed by `idx₀ : SimplexIndexing K n`) and
`p₀ ∉ subdivisionWallSet K F`, `openIndexCell K F p₀` is an open subset of `B.Realization`. -/
theorem isOpen_openIndexCell {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    {F : PLFiberedFiltration K B} {p₀ : B.Realization} (hp₀ : p₀ ∉ subdivisionWallSet K F) :
    IsOpen (openIndexCell K F p₀) := by
  let _ : Finite K.faces := Finite.of_equiv (Fin n) idx₀.symm
  refine (isOpen_faceInterior_of_isMaximalSimplex
    (isMaximalSimplex_support_of_notMem_subdivisionWallSet hp₀)).inter
    (isOpen_iInter_of_finite fun p ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (F.continuous_val p.1.2) (F.continuous_val p.2.2))

/-- Every point of `openIndexCell K F p₀` lies outside `subdivisionWallSet K F` and shares the
exact induced simplex indexing of `p₀` whenever `p₀ ∉ subdivisionWallSet K F`. -/
theorem openIndexCell_subset_compl_and_indexing_eq {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    {F : PLFiberedFiltration K B} {p₀ : B.Realization} (hp₀ : p₀ ∉ subdivisionWallSet K F) :
    openIndexCell K F p₀ ⊆ (subdivisionWallSet K F)ᶜ ∧
      ∀ q ∈ openIndexCell K F p₀,
        inducedBundleIndexing K idx₀ F q = inducedBundleIndexing K idx₀ F p₀ := by
  let Δ₀ := p₀.1.support
  have hmax : IsMaximalSimplex B Δ₀ := isMaximalSimplex_support_of_notMem_subdivisionWallSet hp₀
  have hp₀_eq :=
    (eq_on_faceRealization_of_notMem_subdivisionWallSet hp₀ hmax.1
      (mem_faceRealization_iff.mpr (Finset.Subset.refl Δ₀))).2
  have hrel : ∀ q ∈ openIndexCell K F p₀, ∀ τ σ : K.faces,
      (F.val τ.1 p₀ < F.val σ.1 p₀ → F.val τ.1 q < F.val σ.1 q) ∧
      (F.val τ.1 p₀ = F.val σ.1 p₀ → F.val τ.1 q = F.val σ.1 q) := by
    intro q ⟨hq_int, hq_lt⟩ τ σ
    refine ⟨fun hlt ↦ mem_iInter.mp (mem_iInter.mp hq_lt (τ, σ)) hlt,
      fun heq ↦ hp₀_eq heq q (faceInterior_subset_faceRealization hq_int)⟩
  refine ⟨fun q hq hq_wall ↦ ?_, fun q hq ↦ ?_⟩
  · have hq_supp : q.1.support = Δ₀ := mem_faceInterior_iff.mp hq.1
    rcases hq_wall with hbdry | hslice
    · obtain ⟨Δ', hΔ', hq_bdry⟩ := mem_iUnion₂.mp hbdry
      rw [mem_faceBoundary_iff, hq_supp] at hq_bdry
      exact hmax.2 hΔ' hq_bdry
    · obtain ⟨Δ', hΔ', h1⟩ := mem_iUnion₂.mp hslice
      obtain ⟨σ, h2⟩ := mem_iUnion.mp h1
      obtain ⟨τ, h3⟩ := mem_iUnion.mp h2
      obtain ⟨hprop, hq_loc⟩ := mem_iUnion.mp h3
      have hΔ_sub : Δ₀ ⊆ Δ' := hq_supp ▸ mem_faceRealization_iff.mp hq_loc.2
      have hΔ_eq : Δ' = Δ₀ := by
        by_contra hne
        exact hmax.2 hΔ' (Finset.ssubset_iff_subset_ne.mpr ⟨hΔ_sub, Ne.symm hne⟩)
      subst hΔ_eq
      rcases lt_trichotomy (F.val σ.1 p₀) (F.val τ.1 p₀) with hlt | heq | hgt
      · exact (ne_of_lt ((hrel q hq σ τ).1 hlt)) hq_loc.1
      · apply hprop.2
        ext r
        simp only [mem_simplexEqualValueLocus_iff, and_iff_right_iff_imp]
        exact hp₀_eq heq r
      · exact (ne_of_gt ((hrel q hq τ σ).1 hgt)) hq_loc.1
  · apply Equiv.ext
    intro ρ
    have hlt_iff : ∀ τ σ : K.faces,
        inducedBundleIndexing K idx₀ F q τ < inducedBundleIndexing K idx₀ F q σ ↔
          inducedBundleIndexing K idx₀ F p₀ τ < inducedBundleIndexing K idx₀ F p₀ σ := by
      intro τ σ
      simp only [inducedBundleIndexing_apply, inducedSimplexIndexing_lt_iff]
      constructor
      · rintro (hlt_q | ⟨heq_q, h₀_lt⟩)
        · rcases lt_trichotomy (F.val τ.1 p₀) (F.val σ.1 p₀) with hlt | heq | hgt
          · exact Or.inl hlt
          · exact absurd ((hrel q hq τ σ).2 heq) (ne_of_lt hlt_q)
          · exact absurd hlt_q (not_lt_of_gt ((hrel q hq σ τ).1 hgt))
        · rcases lt_trichotomy (F.val τ.1 p₀) (F.val σ.1 p₀) with hlt | heq | hgt
          · exact absurd heq_q (ne_of_lt ((hrel q hq τ σ).1 hlt))
          · exact Or.inr ⟨heq, h₀_lt⟩
          · exact absurd heq_q (ne_of_gt ((hrel q hq σ τ).1 hgt))
      · rintro (hlt | ⟨heq, h₀_lt⟩)
        · exact Or.inl ((hrel q hq τ σ).1 hlt)
        · exact Or.inr ⟨(hrel q hq τ σ).2 heq, h₀_lt⟩
    let e₁ := inducedBundleIndexing K idx₀ F q
    let e₂ := inducedBundleIndexing K idx₀ F p₀
    have hcard : ∀ (e : K.faces ≃ Fin n) (a : K.faces),
        (Finset.univ.filter fun j : Fin n ↦ j < e a).card = (e a).1 := fun e a ↦ by
      have heq : Finset.univ.filter (fun j : Fin n ↦ j < e a) = Finset.Iio (e a) := by
        ext j; simp
      rw [heq, Fin.card_Iio]
    apply Fin.ext
    rw [← hcard e₁ ρ, ← hcard e₂ ρ]
    refine Finset.card_bij (fun j _ ↦ e₂ (e₁.symm j)) ?_ ?_ ?_
    · intro j hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hj' : e₁ (e₁.symm j) < e₁ ρ := by simpa using (Finset.mem_filter.mp hj).2
      exact (hlt_iff (e₁.symm j) ρ).mp hj'
    · intro j₁ _ j₂ _ heq
      exact e₁.symm.injective (e₂.injective heq)
    · intro j hj
      refine ⟨e₁ (e₂.symm j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      have hj' : e₂ (e₂.symm j) < e₂ ρ := by simpa using (Finset.mem_filter.mp hj).2
      exact (hlt_iff (e₂.symm j) ρ).mpr hj'

/-- When `K` is finite, the subdivision wall set `subdivisionWallSet K F` is closed in
`B.Realization` (and its complement is open). -/
theorem isClosed_subdivisionWallSet {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) : IsClosed (subdivisionWallSet K F) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p₀ hp₀
  exact ⟨openIndexCell K F p₀,
    (openIndexCell_subset_compl_and_indexing_eq idx₀ hp₀).1,
    isOpen_openIndexCell idx₀ hp₀, self_mem_openIndexCell K F p₀⟩

/-- **Simplex-Indexing Local Constancy Theorem**: on the open complement of `subdivisionWallSet K
F`, the induced simplex indexing `p ↦ inducedBundleIndexing K idx₀ F p` is locally constant. -/
theorem isLocallyConstant_inducedBundleIndexing_compl {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) :
    IsLocallyConstant (fun x : ↥(subdivisionWallSet K F)ᶜ ↦
      inducedBundleIndexing K idx₀ F x.1) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Subtype.val ⁻¹' openIndexCell K F x.1,
    (isOpen_openIndexCell idx₀ x.2).preimage continuous_subtype_val,
    self_mem_openIndexCell K F x.1, fun y hy ↦ ?_⟩
  exact (openIndexCell_subset_compl_and_indexing_eq idx₀ x.2).2 y.1 hy

/-- **Polyhedral Subdivision Constancy Proposition**: for any preconnected subset `P ⊆
B.Realization` disjoint from `subdivisionWallSet K F` (in particular, any open polyhedral cell or
connected component of the subdivision complement), `inducedBundleIndexing K idx₀ F` is constant
on `P`. -/
theorem inducedBundleIndexing_eq_of_isPreconnected {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) {P : Set B.Realization} (hP_conn : IsPreconnected P)
    (hP_disj : Disjoint P (subdivisionWallSet K F)) {p₁ p₂ : B.Realization}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) :
    inducedBundleIndexing K idx₀ F p₁ = inducedBundleIndexing K idx₀ F p₂ := by
  have hsub : P ⊆ (subdivisionWallSet K F)ᶜ := disjoint_left.mp hP_disj
  let S : Set ↥(subdivisionWallSet K F)ᶜ := Subtype.val ⁻¹' P
  have hemb : Topology.IsInducing (Subtype.val : ↥(subdivisionWallSet K F)ᶜ → B.Realization) :=
    Topology.IsInducing.subtypeVal
  have hS_conn : IsPreconnected S := by
    have himg : (Subtype.val : ↥(subdivisionWallSet K F)ᶜ → B.Realization) '' S = P := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hsub hx⟩, hx, rfl⟩⟩
    exact (hemb.isPreconnected_image (s := S)).mp (himg ▸ hP_conn)
  exact (isLocallyConstant_inducedBundleIndexing_compl idx₀ F).apply_eq_of_isPreconnected hS_conn
    (x := ⟨p₁, hsub hp₁⟩) (y := ⟨p₂, hsub hp₂⟩) hp₁ hp₂

/-- Within any preconnected polyhedral cell `P` disjoint from `subdivisionWallSet K F`, the set of
`(birth, death)` simplex pairs is constant across `P`. -/
theorem bundleBirthDeathPairs_eq_of_isPreconnected {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) {P : Set B.Realization} (hP_conn : IsPreconnected P)
    (hP_disj : Disjoint P (subdivisionWallSet K F)) {p₁ p₂ : B.Realization}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) :
    bundleBirthDeathPairs K idx₀ F p₁ = bundleBirthDeathPairs K idx₀ F p₂ := by
  simp only [bundleBirthDeathPairs_def,
    inducedBundleIndexing_eq_of_isPreconnected idx₀ F hP_conn hP_disj hp₁ hp₂]

/-- Within any preconnected polyhedral cell `P` disjoint from `subdivisionWallSet K F`, the set of
unpaired birth simplices is constant across `P`. -/
theorem bundleUnpairedSimplices_eq_of_isPreconnected {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) {P : Set B.Realization} (hP_conn : IsPreconnected P)
    (hP_disj : Disjoint P (subdivisionWallSet K F)) {p₁ p₂ : B.Realization}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) :
    bundleUnpairedSimplices K idx₀ F p₁ = bundleUnpairedSimplices K idx₀ F p₂ := by
  simp only [bundleUnpairedSimplices_def,
    inducedBundleIndexing_eq_of_isPreconnected idx₀ F hP_conn hP_disj hp₁ hp₂]

/-- Every boundary point of an open polyhedral cell `openIndexCell K F p₀` (`p₀ ∉
subdivisionWallSet K F`) lies in `subdivisionWallSet K F` (so every cell face is a subset of
`∂Δ` or of some proper slice `I(σ, τ) ∩ Δ`). -/
theorem frontier_openIndexCell_subset_subdivisionWallSet {K : PreAbstractSimplicialComplex V}
    {B : AbstractSimplicialComplex W} {n : ℕ} (idx₀ : SimplexIndexing K n)
    {F : PLFiberedFiltration K B} {p₀ : B.Realization} (hp₀ : p₀ ∉ subdivisionWallSet K F) :
    frontier (openIndexCell K F p₀) ⊆ subdivisionWallSet K F := by
  intro q hq
  rw [(isOpen_openIndexCell idx₀ hp₀).frontier_eq] at hq
  rcases hq with ⟨hq_cl, hq_not_mem⟩
  let Δ₀ := p₀.1.support
  have hΔ₀ : Δ₀ ∈ B := B.support_mem p₀
  have hsub_face : openIndexCell K F p₀ ⊆ faceRealization B Δ₀ :=
    fun _ hx ↦ faceInterior_subset_faceRealization hx.1
  have hq_face : q ∈ faceRealization B Δ₀ :=
    (isClosed_faceRealization B Δ₀).closure_subset_iff.mpr hsub_face hq_cl
  rcases (faceRealization_eq_faceInterior_union_faceBoundary B Δ₀ ▸ hq_face) with hq_int | hq_bdry
  · have hnot_all : ¬ ∀ p : K.faces × K.faces,
        F.val p.1.1 p₀ < F.val p.2.1 p₀ → F.val p.1.1 q < F.val p.2.1 q := by
      intro hall
      exact hq_not_mem ⟨hq_int, mem_iInter.mpr fun p ↦ mem_iInter.mpr (hall p)⟩
    push Not at hnot_all
    obtain ⟨⟨τ, σ⟩, hlt_p₀, hge_q⟩ := hnot_all
    have hle_on_cell : openIndexCell K F p₀ ⊆
        {r : B.Realization | F.val τ.1 r ≤ F.val σ.1 r} :=
      fun _ hr ↦ mem_ofPred.mpr (le_of_lt (mem_iInter.mp (mem_iInter.mp hr.2 (τ, σ)) hlt_p₀))
    have hle_q : F.val τ.1 q ≤ F.val σ.1 q :=
      (isClosed_le (F.continuous_val τ.2) (F.continuous_val σ.2)).closure_subset_iff.mpr
        hle_on_cell hq_cl
    have heq_q : F.val τ.1 q = F.val σ.1 q := le_antisymm hle_q hge_q
    have hprop : IsProperEqualValueSlice F τ.1 σ.1 Δ₀ := by
      refine ⟨⟨q, heq_q, hq_face⟩, fun hfull ↦ ?_⟩
      have hp₀_mem : p₀ ∈ simplexEqualValueLocus F τ.1 σ.1 Δ₀ :=
        hfull ▸ mem_faceRealization_iff.mpr (Finset.Subset.refl Δ₀)
      exact (ne_of_lt hlt_p₀) hp₀_mem.1
    exact Or.inr (mem_iUnion₂.mpr ⟨Δ₀, hΔ₀, mem_iUnion.mpr ⟨τ, mem_iUnion.mpr ⟨σ,
      mem_iUnion.mpr ⟨hprop, heq_q, hq_face⟩⟩⟩⟩)
  · exact Or.inl (mem_iUnion₂.mpr ⟨Δ₀, hΔ₀, hq_bdry⟩)

end SubdivisionConstancy

/-! ### Closed polyhedral cells and universal template evaluation -/

section ClosedPolyhedra

variable {V W : Type*} {K : PreAbstractSimplicialComplex V} {B : AbstractSimplicialComplex W}

/-- Closed polyhedral region in `faceRealization B Δ` associated with a simplex indexing `idx`,
cut out by the weak linear inequalities `idx τ < idx σ → F.val τ.1 p ≤ F.val σ.1 p`. -/
def closedIndexPolyhedron (K : PreAbstractSimplicialComplex V) (B : AbstractSimplicialComplex W)
    {n : ℕ} (idx : SimplexIndexing K n) (F : PLFiberedFiltration K B) (Δ : Finset W) :
    Set B.Realization :=
  {p ∈ faceRealization B Δ |
    ∀ ⦃τ σ : K.faces⦄, idx τ < idx σ → F.val τ.1 p ≤ F.val σ.1 p}

theorem closedIndexPolyhedron_def (K : PreAbstractSimplicialComplex V)
    (B : AbstractSimplicialComplex W) {n : ℕ} (idx : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (Δ : Finset W) :
    closedIndexPolyhedron K B idx F Δ =
      {p ∈ faceRealization B Δ |
        ∀ ⦃τ σ : K.faces⦄, idx τ < idx σ → F.val τ.1 p ≤ F.val σ.1 p} := by rfl

@[simp]
theorem mem_closedIndexPolyhedron_iff {n : ℕ} {idx : SimplexIndexing K n}
    {F : PLFiberedFiltration K B} {Δ : Finset W} {p : B.Realization} :
    p ∈ closedIndexPolyhedron K B idx F Δ ↔
      p ∈ faceRealization B Δ ∧
        ∀ ⦃τ σ : K.faces⦄, idx τ < idx σ → F.val τ.1 p ≤ F.val σ.1 p := by rfl

/-- Coordinate representation of `closedIndexPolyhedron K B idx F Δ` inside `Δ → ℝ`. -/
def closedIndexPolyhedronCoords (K : PreAbstractSimplicialComplex V)
    (B : AbstractSimplicialComplex W) {n : ℕ} (idx : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (Δ : Finset W) : Set (Δ → ℝ) :=
  {x : Δ → ℝ | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧
    ∀ i j : Fin n, i < j →
      ∑ v : Δ, x v *
        (F.val (idx.symm i).1 (B.vertex v.1) - F.val (idx.symm j).1 (B.vertex v.1)) ≤ 0}

theorem closedIndexPolyhedronCoords_def (K : PreAbstractSimplicialComplex V)
    (B : AbstractSimplicialComplex W) {n : ℕ} (idx : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (Δ : Finset W) :
    closedIndexPolyhedronCoords K B idx F Δ =
      {x : Δ → ℝ | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧
        ∀ i j : Fin n, i < j →
          ∑ v : Δ, x v *
            (F.val (idx.symm i).1 (B.vertex v.1) - F.val (idx.symm j).1 (B.vertex v.1)) ≤ 0} := by
  rfl

/-- Every `closedIndexPolyhedronCoords K B idx F Δ` is a convex polyhedron
(`TauCeti.IsConvexPolyhedron`) in `Δ → ℝ`. -/
theorem isConvexPolyhedron_closedIndexPolyhedronCoords (K : PreAbstractSimplicialComplex V)
    (B : AbstractSimplicialComplex W) {n : ℕ} (idx : SimplexIndexing K n)
    (F : PLFiberedFiltration K B) (Δ : Finset W) :
    TauCeti.IsConvexPolyhedron (closedIndexPolyhedronCoords K B idx F Δ) := by
  let sumCLM : (Δ → ℝ) →L[ℝ] ℝ := ∑ v : Δ, ContinuousLinearMap.proj (R := ℝ) v
  let gNonneg (v : Δ) : (Δ → ℝ) →ᴬ[ℝ] ℝ :=
    (-(ContinuousLinearMap.proj (R := ℝ) v)).toContinuousAffineMap
  let gSumLe : (Δ → ℝ) →ᴬ[ℝ] ℝ :=
    sumCLM.toContinuousAffineMap - ContinuousAffineMap.const ℝ (Δ → ℝ) 1
  let gSumGe : (Δ → ℝ) →ᴬ[ℝ] ℝ :=
    ContinuousAffineMap.const ℝ (Δ → ℝ) 1 - sumCLM.toContinuousAffineMap
  let diffCLM (p : {p : Fin n × Fin n // p.1 < p.2}) : (Δ → ℝ) →ᴬ[ℝ] ℝ :=
    (∑ v : Δ, (F.val (idx.symm p.1.1).1 (B.vertex v.1) -
      F.val (idx.symm p.1.2).1 (B.vertex v.1)) •
        ContinuousLinearMap.proj (R := ℝ) v).toContinuousAffineMap
  have hsum : ∀ x : Δ → ℝ, sumCLM.toContinuousAffineMap x = ∑ v : Δ, x v :=
    fun x ↦ by simp [sumCLM]
  have hdiff : ∀ (p : {p : Fin n × Fin n // p.1 < p.2}) (x : Δ → ℝ),
      diffCLM p x = ∑ v : Δ, x v *
        (F.val (idx.symm p.1.1).1 (B.vertex v.1) -
          F.val (idx.symm p.1.2).1 (B.vertex v.1)) := fun p x ↦ by
    simp only [diffCLM, ContinuousLinearMap.coe_toContinuousAffineMap,
      sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  convert ((TauCeti.isConvexPolyhedron_setOf_forall gNonneg).inter
    ((TauCeti.isConvexPolyhedron_setOf_le gSumLe).inter
      (TauCeti.isConvexPolyhedron_setOf_le gSumGe))).inter
    (TauCeti.isConvexPolyhedron_setOf_forall diffCLM) using 1
  ext x
  simp only [closedIndexPolyhedronCoords_def, mem_inter_iff, mem_ofPred_eq, gNonneg, gSumLe,
    gSumGe, ContinuousLinearMap.coe_toContinuousAffineMap, neg_apply,
    ContinuousLinearMap.proj_apply, ContinuousAffineMap.sub_apply,
    ContinuousAffineMap.coe_const, Function.const_apply, hsum, hdiff, neg_nonpos]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, by linarith, by linarith⟩, fun p ↦ h3 p.1.1 p.1.2 p.2⟩,
    fun ⟨⟨h1, h2a, h2b⟩, h3⟩ ↦ ⟨h1, by linarith, fun i j hij ↦ h3 ⟨(i, j), hij⟩⟩⟩

/-- Every base point `p ∈ faceRealization B Δ` lies in `closedIndexPolyhedron` for its own
induced simplex indexing. -/
theorem self_mem_closedIndexPolyhedron {n : ℕ} {idx₀ : SimplexIndexing K n}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) (F : PLFiberedFiltration K B) {Δ : Finset W}
    {p : B.Realization} (hp : p ∈ faceRealization B Δ) :
    p ∈ closedIndexPolyhedron K B (inducedBundleIndexing K idx₀ F p) F Δ :=
  ⟨hp, fun _ _ hlt ↦ (isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F p).le_of_lt hlt⟩

/-- The closed index polyhedra over faces `Δ ∈ B` and face-compatible indexings `idx` cover all of
`B.Realization`. -/
theorem iUnion_closedIndexPolyhedron_eq_univ {n : ℕ} {idx₀ : SimplexIndexing K n}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) (F : PLFiberedFiltration K B) :
    (⋃ Δ ∈ B, ⋃ (idx : SimplexIndexing K n) (_ : K.IsFaceCompatibleIndexing idx),
      closedIndexPolyhedron K B idx F Δ) = Set.univ := by
  ext p
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨p.1.support, B.support_mem p, inducedBundleIndexing K idx₀ F p,
    (isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F p).isFaceCompatibleIndexing,
    self_mem_closedIndexPolyhedron h₀ F (mem_faceRealization_iff.mpr (Finset.Subset.refl _))⟩

/-- **Closed-Polyhedron Compatibility Theorem**: if `idx` is face-compatible, then `idx` is a
compatible simplex indexing for `F` at **every** point `p ∈ closedIndexPolyhedron K B idx F Δ`
(including boundary points on `subdivisionWallSet K F`). -/
theorem isCompatibleSimplexIndexing_of_mem_closedIndexPolyhedron {n : ℕ}
    {idx : SimplexIndexing K n} (hidx : K.IsFaceCompatibleIndexing idx)
    {F : PLFiberedFiltration K B} {Δ : Finset W} {p : B.Realization}
    (hp : p ∈ closedIndexPolyhedron K B idx F Δ) :
    IsCompatibleSimplexIndexing K (fun σ ↦ F.val σ p) idx := by
  rw [isCompatibleSimplexIndexing_iff]
  refine ⟨hidx, fun τ σ hlt ↦ ?_⟩
  by_contra hnot
  rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
  · rw [idx.injective heq] at hlt
    exact lt_irrefl _ hlt
  · exact not_le_of_gt hlt (hp.2 hgt)

/-- **Closed-Polyhedron Off-Diagonal Diagram Theorem**: for any face-compatible `idx` and
`idx₀`, at every point `p ∈ closedIndexPolyhedron K B idx F Δ` (including boundary points),
`idx` produces the exact off-diagonal persistence diagram of `F` at `p`. -/
theorem offDiagonalPersistenceDiagram_eq_of_mem_closedIndexPolyhedron {n : ℕ}
    {idx₀ idx : SimplexIndexing K n} (h₀ : K.IsFaceCompatibleIndexing idx₀)
    (hidx : K.IsFaceCompatibleIndexing idx) {F : PLFiberedFiltration K B} {Δ : Finset W}
    {p : B.Realization} (hp : p ∈ closedIndexPolyhedron K B idx F Δ) (q : ℕ) :
    offDiagonalPersistenceDiagram K idx (fun σ ↦ F.val σ p) q =
      offDiagonalPersistenceDiagram K (inducedBundleIndexing K idx₀ F p)
        (fun σ ↦ F.val σ p) q :=
  offDiagonalPersistenceDiagram_eq_of_isCompatible (F.mono p)
    (isCompatibleSimplexIndexing_of_mem_closedIndexPolyhedron hidx hp)
    (isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F p) q

/-- **Closed-Polyhedron Template Evaluation Theorem**: for any face-compatible `idx` and `idx₀`,
evaluating the fixed template `(birthDeathPairs K idx, unpairedBirthSimplices K idx)` at any point
`p ∈ closedIndexPolyhedron K B idx F Δ` (including boundary walls) recovers the exact
`persistenceDiagramSet` of `F` at `p`. -/
theorem templateDiagramSet_eq_of_mem_closedIndexPolyhedron {n : ℕ}
    {idx₀ idx : SimplexIndexing K n} (h₀ : K.IsFaceCompatibleIndexing idx₀)
    (hidx : K.IsFaceCompatibleIndexing idx) {F : PLFiberedFiltration K B} {Δ : Finset W}
    {p : B.Realization} (hp : p ∈ closedIndexPolyhedron K B idx F Δ) (q : ℕ) :
    templateDiagramSet (fun σ ↦ F.val σ p)
      (birthDeathPairs K idx) (unpairedBirthSimplices K idx) q =
        persistenceDiagramSet K (inducedBundleIndexing K idx₀ F p)
          (fun σ ↦ F.val σ p) q := by
  rw [templateDiagramSet_eq_persistenceDiagramSet]
  exact persistenceDiagramSet_eq_of_isCompatible (F.mono p)
    (isCompatibleSimplexIndexing_of_mem_closedIndexPolyhedron hidx hp)
    (isCompatibleSimplexIndexing_inducedBundleIndexing h₀ F p) q

end ClosedPolyhedra

end Papers.arxiv_2210_06424
