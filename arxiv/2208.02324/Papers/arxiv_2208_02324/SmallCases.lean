module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Dunajski, "Maximising the number of
   regions when embedding a N-cycle graph", arXiv:2208.02324, https://arxiv.org/abs/2208.02324.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_02324.EvenConstruction
public import Papers.arxiv_2208_02324.OddConstruction

/-!
# Classification and Concrete Realizations for `N = 3` and `N = 4`

Proves the complete classification of straight-line cycle drawings for `N = 3` and `N = 4` together
with explicit complex-plane realizations of the convex quadrilateral (`F = 1, V = 4, E = 4`) and
crossing hourglass (`F = 2, V = 5, E = 6`) arrangements from Adam Dunajski, "Maximising the number
of regions when embedding a N-cycle graph" (`arXiv:2208.02324`).

## Main declarations

- Complete `N = 3` classification:
  `IsStraightLineCycleDrawing.isSimpleDrawing_three`,
  `IsStraightLineCycleDrawing.isSplitter_three`,
  `IsStraightLineCycleDrawing.ncard_intersectingEdgePairs_three`,
  `IsStraightLineCycleDrawing.ncard_subdivisionVertices_three`,
  `IsStraightLineCycleDrawing.ncard_subdivisionGraph_edgeSet_three`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_three`, `maxCycleRegions_three`.
- Complete `N = 4` classification:
  `IsStraightLineCycleDrawing.isSimpleDrawing_four`,
  `IsStraightLineCycleDrawing.not_both_opposite_edges_inter_four`,
  `IsStraightLineCycleDrawing.four_dichotomy`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_four_eq_one_or_two`, `maxCycleRegions_four`.
- Concrete `N = 4` quadrilateral and hourglass realizations:
  `quadPlacement`, `quadPlacement_def`, `isStraightLineCycleDrawing_quadPlacement`,
  `isSimpleDrawing_quadPlacement`, `isOneOffSplitter_quadPlacement`, `not_isSplitter_quadPlacement`,
  `ncard_subdivisionVertices_quadPlacement`, `ncard_subdivisionGraph_edgeSet_quadPlacement`,
  `enclosedRegionCount_quadPlacement`, `hourglassPlacement`, `hourglassPlacement_def`,
  `isStraightLineCycleDrawing_hourglassPlacement`, `isSimpleDrawing_hourglassPlacement`,
  `isSplitter_hourglassPlacement`, `isOneOffSplitter_hourglassPlacement`,
  `ncard_subdivisionVertices_hourglassPlacement`,
  `ncard_subdivisionGraph_edgeSet_hourglassPlacement`, `enclosedRegionCount_hourglassPlacement`,
  `ncard_subdivisionVertices_evenOptPlacement_two`,
  `ncard_subdivisionGraph_edgeSet_evenOptPlacement_two`,
  `enclosedRegionCount_evenOptPlacement_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`), Section "The
Problem." (lines 49–56, , and ):
- Every straight-line `3`-cycle embedding forms a non-degenerate triangle with `V = 3`, `E = 3`,
  and `F = 1`, giving `f(3) = 1`.
- Every straight-line `4`-cycle embedding is simple and either has disjoint opposite segments
  (`V = 4`, `E = 4`, `F = 1`) or has a single pair of crossing opposite segments (`V = 5`,
  `E = 6`, `F = 2`), giving `f(4) = 2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. Complete Classification of Straight-Line `3`-Cycle Embeddings -/

section ThreeCycle

private lemma fin3_cycle_edge_cases {e : Sym2 (Fin 3)} (he : e ∈ (cycleGraph 3).edgeSet) :
    e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 0) := by
  induction e using Sym2.ind with | _ u v =>
  have hadj : (cycleGraph 3).Adj u v := he
  fin_cases u <;> fin_cases v <;>
    first
    | exact (by exfalso; revert hadj; decide)
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inl (by decide))
    | exact Or.inr (Or.inr (by decide))

private lemma fin3_edges_share_corner {e₁ e₂ : Sym2 (Fin 3)}
    (he₁ : e₁ ∈ (cycleGraph 3).edgeSet) (he₂ : e₂ ∈ (cycleGraph 3).edgeSet) :
    ∃ w : Fin 3, w ∈ e₁ ∧ w ∈ e₂ := by
  rcases fin3_cycle_edge_cases he₁ with rfl | rfl | rfl <;>
    rcases fin3_cycle_edge_cases he₂ with rfl | rfl | rfl
  all_goals first
    | exact ⟨0, by decide, by decide⟩
    | exact ⟨1, by decide, by decide⟩
    | exact ⟨2, by decide, by decide⟩

/-- Every straight-line drawing of `cycleGraph 3` is automatically simple (crossing-free). -/
theorem IsStraightLineCycleDrawing.isSimpleDrawing_three {ν : Fin 3 → ℂ}
    (hD : IsStraightLineCycleDrawing 3 ν) :
    (cycleGraph 3).IsSimpleDrawing ν (straightLineArc ν) := by
  rw [isSimpleDrawing_iff]
  refine ⟨hD.isGoodDrawing, ?_, ?_⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hdisj := hD.disjoint_openSegment_of_incident h₁ h₂ hne (fin3_edges_share_corner h₁ h₂)
    rw [straightLineArc_image_Ioo, straightLineArc_image_Ioo,
      Set.disjoint_iff_inter_eq_empty.mp hdisj]
    exact Set.finite_empty
  · intro u₁ v₁ u₂ v₂ _ _ h₁ h₂ _ h12 _ _
    have hdisj := hD.disjoint_openSegment_of_incident h₁ h₂ h12 (fin3_edges_share_corner h₁ h₂)
    rw [straightLineArc_image_Ioo, straightLineArc_image_Ioo,
      Set.disjoint_iff_inter_eq_empty.mp hdisj, Set.empty_inter]

/-- Every edge in any straight-line drawing of `cycleGraph 3` is a splitter. -/
theorem IsStraightLineCycleDrawing.isSplitter_three {ν : Fin 3 → ℂ}
    (_hD : IsStraightLineCycleDrawing 3 ν) {e : Sym2 (Fin 3)} (he : e ∈ (cycleGraph 3).edgeSet) :
    IsSplitter ν e := by
  refine isSplitter_iff.mpr ⟨he, fun e' he' _ ↦ ?_⟩
  obtain ⟨w, hw, hw'⟩ := fin3_edges_share_corner he he'
  exact ⟨ν w, mem_edgeSegment_of_mem hw, mem_edgeSegment_of_mem hw'⟩

/-- Every straight-line drawing of `cycleGraph 3` has `3` intersecting edge pairs. -/
theorem IsStraightLineCycleDrawing.ncard_intersectingEdgePairs_three {ν : Fin 3 → ℂ}
    (hD : IsStraightLineCycleDrawing 3 ν) :
    (intersectingEdgePairs 3 ν).ncard = 3 := by
  have h2 := twice_ncard_intersectingEdgePairs 3 ν
  have hcard : (cycleGraph 3).edgeFinset.card = 3 := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_cycleGraph hD.three_le]
  have hcongr : ∑ e ∈ (cycleGraph 3).edgeFinset,
      {e' ∈ (cycleGraph 3).edgeSet | e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard =
      ∑ _e ∈ (cycleGraph 3).edgeFinset, 2 := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    exact (hD.isSplitter_three (mem_edgeFinset.mp he)).ncard_edgeSet_inter_eq hD.three_le
  rw [hcongr, Finset.sum_const, smul_eq_mul, hcard] at h2
  omega

/-- Every straight-line drawing of `cycleGraph 3` has `3` planarization vertices. -/
theorem IsStraightLineCycleDrawing.ncard_subdivisionVertices_three {ν : Fin 3 → ℂ}
    (hD : IsStraightLineCycleDrawing 3 ν) :
    (subdivisionVertices 3 ν).ncard = 3 := by
  rw [hD.ncard_subdivisionVertices_eq_intersectingEdgePairs hD.isSimpleDrawing_three,
    hD.ncard_intersectingEdgePairs_three]

/-- Every straight-line drawing of `cycleGraph 3` has `3` planarization subedges. -/
theorem IsStraightLineCycleDrawing.ncard_subdivisionGraph_edgeSet_three {ν : Fin 3 → ℂ}
    (hD : IsStraightLineCycleDrawing 3 ν) :
    (subdivisionGraph 3 ν).edgeSet.ncard = 3 := by
  have h := hD.ncard_subdivisionGraph_edgeSet_of_isSimple hD.isSimpleDrawing_three
  rw [hD.ncard_subdivisionVertices_three] at h
  omega

/-- Every straight-line drawing of `cycleGraph 3` encloses `1` bounded region (`main.tex:50`). -/
theorem IsStraightLineCycleDrawing.enclosedRegionCount_three {ν : Fin 3 → ℂ}
    (hD : IsStraightLineCycleDrawing 3 ν) :
    enclosedRegionCount (cycleGraph 3) ν (straightLineArc ν) = 1 := by
  have h := hD.enclosedRegionCount_of_isSimple hD.isSimpleDrawing_three
  rw [hD.ncard_intersectingEdgePairs_three] at h
  omega

/-- Exact value `f(3) = 1` (`main.tex:50`). -/
theorem maxCycleRegions_three : maxCycleRegions 3 = 1 := by
  simpa using maxCycleRegions_odd (N := 3) ⟨1, rfl⟩ (by omega)

end ThreeCycle

/-! ### 2. Complete Classification of Straight-Line `4`-Cycle Embeddings -/

section FourCycle

private lemma fin4_cycle_edge_cases {e : Sym2 (Fin 4)} (he : e ∈ (cycleGraph 4).edgeSet) :
    e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(2, 3) ∨ e = s(3, 0) := by
  induction e using Sym2.ind with | _ u v =>
  have hadj : (cycleGraph 4).Adj u v := he
  fin_cases u <;> fin_cases v <;>
    first
    | exact (by exfalso; revert hadj; decide)
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inl (by decide))
    | exact Or.inr (Or.inr (Or.inl (by decide)))
    | exact Or.inr (Or.inr (Or.inr (by decide)))

private lemma fin4_three_edges_share_corner {e₁ e₂ e₃ : Sym2 (Fin 4)}
    (he₁ : e₁ ∈ (cycleGraph 4).edgeSet) (he₂ : e₂ ∈ (cycleGraph 4).edgeSet)
    (he₃ : e₃ ∈ (cycleGraph 4).edgeSet) (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (∃ w : Fin 4, w ∈ e₁ ∧ w ∈ e₂) ∨ (∃ w : Fin 4, w ∈ e₁ ∧ w ∈ e₃) := by
  rcases fin4_cycle_edge_cases he₁ with rfl | rfl | rfl | rfl <;>
    rcases fin4_cycle_edge_cases he₂ with rfl | rfl | rfl | rfl <;>
    rcases fin4_cycle_edge_cases he₃ with rfl | rfl | rfl | rfl
  all_goals first
    | exact (h12 rfl).elim
    | exact (h13 rfl).elim
    | exact (h23 rfl).elim
    | exact Or.inl ⟨0, by decide, by decide⟩
    | exact Or.inl ⟨1, by decide, by decide⟩
    | exact Or.inl ⟨2, by decide, by decide⟩
    | exact Or.inl ⟨3, by decide, by decide⟩
    | exact Or.inr ⟨0, by decide, by decide⟩
    | exact Or.inr ⟨1, by decide, by decide⟩
    | exact Or.inr ⟨2, by decide, by decide⟩
    | exact Or.inr ⟨3, by decide, by decide⟩

/-- Every straight-line drawing of `cycleGraph 4` is automatically simple (has no triple interior
crossing). -/
theorem IsStraightLineCycleDrawing.isSimpleDrawing_four {ν : Fin 4 → ℂ}
    (hD : IsStraightLineCycleDrawing 4 ν) :
    (cycleGraph 4).IsSimpleDrawing ν (straightLineArc ν) := by
  rw [isSimpleDrawing_iff]
  refine ⟨hD.isGoodDrawing, ?_, ?_⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hsub : (straightLineArc ν h₁ '' Ioo (0 : I) 1) ∩
        (straightLineArc ν h₂ '' Ioo (0 : I) 1) ⊆
        edgeSegment ν s(u₁, v₁) ∩ edgeSegment ν s(u₂, v₂) := by
      rw [straightLineArc_image_Ioo, straightLineArc_image_Ioo, edgeSegment_mk, edgeSegment_mk]
      exact Set.inter_subset_inter (openSegment_subset_segment ℝ _ _)
        (openSegment_subset_segment ℝ _ _)
    exact (hD.subsingleton_inter_edgeSegment h₁ h₂ hne).finite.subset hsub
  · intro u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨hz₁, hz₂⟩, hz₃⟩
    rw [straightLineArc_image_Ioo] at hz₁ hz₂ hz₃
    rcases fin4_three_edges_share_corner h₁ h₂ h₃ h12 h13 h23 with hw | hw
    · exact Set.disjoint_left.mp (hD.disjoint_openSegment_of_incident h₁ h₂ h12 hw) hz₁ hz₂
    · exact Set.disjoint_left.mp (hD.disjoint_openSegment_of_incident h₁ h₃ h13 hw) hz₁ hz₃

/-- In any straight-line drawing of `cycleGraph 4`, the two pairs of opposite edges cannot both
intersect. -/
theorem IsStraightLineCycleDrawing.not_both_opposite_edges_inter_four {ν : Fin 4 → ℂ}
    (hD : IsStraightLineCycleDrawing 4 ν) :
    ¬ ((edgeSegment ν s(0, 1) ∩ edgeSegment ν s(2, 3)).Nonempty ∧
        (edgeSegment ν s(1, 2) ∩ edgeSegment ν s(3, 0)).Nonempty) := by
  rintro ⟨h02, h13⟩
  have hall : ∀ e ∈ (cycleGraph 4).edgeSet, IsSplitter ν e := by
    intro e he
    have hint_adj : ∀ {a b c d : Fin 4} (w : Fin 4), w ∈ s(a, b) → w ∈ s(c, d) →
        (edgeSegment ν s(a, b) ∩ edgeSegment ν s(c, d)).Nonempty :=
      fun w hw1 hw2 ↦ ⟨ν w, mem_edgeSegment_of_mem hw1, mem_edgeSegment_of_mem hw2⟩
    refine isSplitter_iff.mpr ⟨he, fun e' he' hne ↦ ?_⟩
    rcases fin4_cycle_edge_cases he with rfl | rfl | rfl | rfl <;>
      rcases fin4_cycle_edge_cases he' with rfl | rfl | rfl | rfl
    all_goals first
      | exact (hne rfl).elim
      | exact h02
      | exact (by rw [inter_comm]; exact h02)
      | exact h13
      | exact (by rw [inter_comm]; exact h13)
      | exact hint_adj 0 (by decide) (by decide)
      | exact hint_adj 1 (by decide) (by decide)
      | exact hint_adj 2 (by decide) (by decide)
      | exact hint_adj 3 (by decide) (by decide)
  have hset : {e ∈ (cycleGraph 4).edgeSet | IsSplitter ν e} = (cycleGraph 4).edgeSet :=
    Set.sep_eq_self_iff_mem_true.mpr hall
  have hle := ncard_splitters_le_two_of_even hD ⟨2, rfl⟩ (by omega)
  rw [hset, ncard_edgeSet_cycleGraph hD.three_le] at hle
  omega

private def fin4AdjEdgePairs : Finset (Sym2 (Sym2 (Fin 4))) :=
  {s(s(0, 1), s(1, 2)), s(s(1, 2), s(2, 3)), s(s(2, 3), s(3, 0)), s(s(3, 0), s(0, 1))}

private lemma fin4AdjEdgePairs_subset (ν : Fin 4 → ℂ) :
    (fin4AdjEdgePairs : Set (Sym2 (Sym2 (Fin 4)))) ⊆ intersectingEdgePairs 4 ν := by
  intro q hq
  have hinc : ∀ (e₁ e₂ : Sym2 (Fin 4)) (w : Fin 4),
      e₁ ∈ (cycleGraph 4).edgeSet → e₂ ∈ (cycleGraph 4).edgeSet → e₁ ≠ e₂ →
      w ∈ e₁ → w ∈ e₂ → s(e₁, e₂) ∈ intersectingEdgePairs 4 ν := by
    intro e₁ e₂ w he₁ he₂ hne hw₁ hw₂
    exact mem_intersectingEdgePairs_iff.mpr ⟨e₁, he₁, e₂, he₂, hne, rfl,
      ⟨ν w, mem_edgeSegment_of_mem hw₁, mem_edgeSegment_of_mem hw₂⟩⟩
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, fin4AdjEdgePairs] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact hinc _ _ 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hinc _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hinc _ _ 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hinc _ _ 0 (by decide) (by decide) (by decide) (by decide) (by decide)

private lemma mem_intersectingEdgePairs_four_cases {ν : Fin 4 → ℂ} {q : Sym2 (Sym2 (Fin 4))}
    (hq : q ∈ intersectingEdgePairs 4 ν) :
    q ∈ (fin4AdjEdgePairs : Set (Sym2 (Sym2 (Fin 4)))) ∨
      (q = s(s(0, 1), s(2, 3)) ∧ (edgeSegment ν s(0, 1) ∩ edgeSegment ν s(2, 3)).Nonempty) ∨
      (q = s(s(1, 2), s(3, 0)) ∧ (edgeSegment ν s(1, 2) ∩ edgeSegment ν s(3, 0)).Nonempty) := by
  obtain ⟨e₁, he₁, e₂, he₂, hne, rfl, hinter⟩ := mem_intersectingEdgePairs_iff.mp hq
  rcases fin4_cycle_edge_cases he₁ with rfl | rfl | rfl | rfl <;>
    rcases fin4_cycle_edge_cases he₂ with rfl | rfl | rfl | rfl
  all_goals first
    | exact (hne rfl).elim
    | exact Or.inr (Or.inl ⟨by decide, hinter⟩)
    | exact Or.inr (Or.inl ⟨by decide, by rwa [inter_comm]⟩)
    | exact Or.inr (Or.inr ⟨by decide, hinter⟩)
    | exact Or.inr (Or.inr ⟨by decide, by rwa [inter_comm]⟩)
    | exact Or.inl (by decide)

/-- **Complete Dichotomy for Straight-Line `4`-Cycle Embeddings** (`main.tex:51–56`):
every straight-line drawing of `cycleGraph 4` is either:
1. a non-crossing quadrilateral (both opposite edge pairs disjoint, `V = 4`, `E = 4`, `F = 1`), or
2. an hourglass with a single crossing opposite edge pair (`V = 5`, `E = 6`, `F = 2`). -/
theorem IsStraightLineCycleDrawing.four_dichotomy {ν : Fin 4 → ℂ}
    (hD : IsStraightLineCycleDrawing 4 ν) :
    (Disjoint (edgeSegment ν s(0, 1)) (edgeSegment ν s(2, 3)) ∧
      Disjoint (edgeSegment ν s(1, 2)) (edgeSegment ν s(3, 0)) ∧
      (subdivisionVertices 4 ν).ncard = 4 ∧
      (subdivisionGraph 4 ν).edgeSet.ncard = 4 ∧
      enclosedRegionCount (cycleGraph 4) ν (straightLineArc ν) = 1) ∨
    ((((edgeSegment ν s(0, 1) ∩ edgeSegment ν s(2, 3)).Nonempty ∧
        Disjoint (edgeSegment ν s(1, 2)) (edgeSegment ν s(3, 0))) ∨
      (Disjoint (edgeSegment ν s(0, 1)) (edgeSegment ν s(2, 3)) ∧
        (edgeSegment ν s(1, 2) ∩ edgeSegment ν s(3, 0)).Nonempty)) ∧
      (subdivisionVertices 4 ν).ncard = 5 ∧
      (subdivisionGraph 4 ν).edgeSet.ncard = 6 ∧
      enclosedRegionCount (cycleGraph 4) ν (straightLineArc ν) = 2) := by
  have hS := hD.isSimpleDrawing_four
  have hnot_both := hD.not_both_opposite_edges_inter_four
  have hV := hD.ncard_subdivisionVertices_eq_intersectingEdgePairs hS
  have hE := hD.ncard_subdivisionGraph_edgeSet_of_isSimple hS
  have hF := hD.enclosedRegionCount_of_isSimple hS
  by_cases h02 : (edgeSegment ν s(0, 1) ∩ edgeSegment ν s(2, 3)).Nonempty
  · have hd13 : Disjoint (edgeSegment ν s(1, 2)) (edgeSegment ν s(3, 0)) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
      exact fun h13 ↦ hnot_both ⟨h02, h13⟩
    have hset : intersectingEdgePairs 4 ν =
        ((insert s(s(0, 1), s(2, 3)) fin4AdjEdgePairs : Finset _) : Set _) := by
      ext q
      simp only [Finset.coe_insert, Set.mem_insert_iff]
      constructor
      · intro hq
        rcases mem_intersectingEdgePairs_four_cases hq with hadj | ⟨rfl, _⟩ | ⟨_, h13⟩
        · exact Or.inr hadj
        · exact Or.inl rfl
        · exact (Set.not_disjoint_iff_nonempty_inter.mpr h13 hd13).elim
      · rintro (rfl | hadj)
        · exact mem_intersectingEdgePairs_iff.mpr
            ⟨s(0, 1), by decide, s(2, 3), by decide, by decide, rfl, h02⟩
        · exact fin4AdjEdgePairs_subset ν hadj
    have hI : (intersectingEdgePairs 4 ν).ncard = 5 := by
      rw [hset, Set.ncard_coe_finset]; decide
    exact Or.inr ⟨Or.inl ⟨h02, hd13⟩, by omega, by omega, by omega⟩
  · have hd02 : Disjoint (edgeSegment ν s(0, 1)) (edgeSegment ν s(2, 3)) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h02)
    by_cases h13 : (edgeSegment ν s(1, 2) ∩ edgeSegment ν s(3, 0)).Nonempty
    · have hset : intersectingEdgePairs 4 ν =
          ((insert s(s(1, 2), s(3, 0)) fin4AdjEdgePairs : Finset _) : Set _) := by
        ext q
        simp only [Finset.coe_insert, Set.mem_insert_iff]
        constructor
        · intro hq
          rcases mem_intersectingEdgePairs_four_cases hq with hadj | ⟨_, h02'⟩ | ⟨rfl, _⟩
          · exact Or.inr hadj
          · exact (h02 h02').elim
          · exact Or.inl rfl
        · rintro (rfl | hadj)
          · exact mem_intersectingEdgePairs_iff.mpr
              ⟨s(1, 2), by decide, s(3, 0), by decide, by decide, rfl, h13⟩
          · exact fin4AdjEdgePairs_subset ν hadj
      have hI : (intersectingEdgePairs 4 ν).ncard = 5 := by
        rw [hset, Set.ncard_coe_finset]; decide
      exact Or.inr ⟨Or.inr ⟨hd02, h13⟩, by omega, by omega, by omega⟩
    · have hd13 : Disjoint (edgeSegment ν s(1, 2)) (edgeSegment ν s(3, 0)) :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h13)
      have hset : intersectingEdgePairs 4 ν = (fin4AdjEdgePairs : Set _) := by
        ext q
        constructor
        · intro hq
          rcases mem_intersectingEdgePairs_four_cases hq with hadj | ⟨_, h02'⟩ | ⟨_, h13'⟩
          · exact hadj
          · exact (h02 h02').elim
          · exact (h13 h13').elim
        · exact fun hadj ↦ fin4AdjEdgePairs_subset ν hadj
      have hI : (intersectingEdgePairs 4 ν).ncard = 4 := by
        rw [hset, Set.ncard_coe_finset]; decide
      exact Or.inl ⟨hd02, hd13, by omega, by omega, by omega⟩

/-- Every straight-line drawing of `cycleGraph 4` encloses either `1` or `2` bounded regions
(`main.tex:51–56`). -/
theorem IsStraightLineCycleDrawing.enclosedRegionCount_four_eq_one_or_two {ν : Fin 4 → ℂ}
    (hD : IsStraightLineCycleDrawing 4 ν) :
    enclosedRegionCount (cycleGraph 4) ν (straightLineArc ν) = 1 ∨
      enclosedRegionCount (cycleGraph 4) ν (straightLineArc ν) = 2 := by
  rcases hD.four_dichotomy with ⟨_, _, _, _, h1⟩ | ⟨_, _, _, h2⟩
  · exact Or.inl h1
  · exact Or.inr h2

/-- Exact value `f(4) = 2` (`main.tex:56`). -/
theorem maxCycleRegions_four : maxCycleRegions 4 = 2 := by
  simpa using maxCycleRegions_even (N := 4) ⟨2, rfl⟩ (by omega)

end FourCycle

/-! ### 3. Concrete `N = 4` Quadrilateral and Hourglass Realizations -/

section ConcreteFin4

/-- Explicit `N = 4` convex square placement `[1, I, -1, -I]` enclosing `1` bounded region. -/
def quadPlacement : Fin 4 → ℂ
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | 3 => -Complex.I

/-- Definitional expansion of `quadPlacement`. -/
theorem quadPlacement_def :
    quadPlacement = fun | 0 => 1 | 1 => Complex.I | 2 => -1 | 3 => -Complex.I := by
  rfl

private lemma quadPlacement_norm (i : Fin 4) : ‖quadPlacement i‖ = 1 := by
  fin_cases i <;> simp [quadPlacement]

private lemma quadPlacement_injective : Injective quadPlacement := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; norm_num [quadPlacement, Complex.ext_iff] at hij)

/-- `quadPlacement` is a straight-line cycle drawing of `cycleGraph 4`. -/
theorem isStraightLineCycleDrawing_quadPlacement :
    IsStraightLineCycleDrawing 4 quadPlacement :=
  isStraightLineCycleDrawing_of_norm_eq_one (by omega) quadPlacement_injective quadPlacement_norm

/-- `quadPlacement` is a simple drawing of `cycleGraph 4`. -/
theorem isSimpleDrawing_quadPlacement :
    (cycleGraph 4).IsSimpleDrawing quadPlacement (straightLineArc quadPlacement) :=
  isStraightLineCycleDrawing_quadPlacement.isSimpleDrawing_four

private lemma disjoint_edgeSegment_of_linear (ν : Fin 4 → ℂ) (u₁ v₁ u₂ v₂ : Fin 4)
    (f : ℂ → ℝ) (c₁ c₂ : ℝ) (hc : c₁ ≠ c₂)
    (h1 : ∀ s : ℝ, f (AffineMap.lineMap (ν u₁) (ν v₁) s) = c₁)
    (h2 : ∀ t : ℝ, f (AffineMap.lineMap (ν u₂) (ν v₂) t) = c₂) :
    Disjoint (edgeSegment ν s(u₁, v₁)) (edgeSegment ν s(u₂, v₂)) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rw [edgeSegment_mk, segment_eq_image_lineMap] at hz1 hz2
  obtain ⟨s, -, rfl⟩ := hz1
  obtain ⟨t, -, hzt⟩ := hz2
  exact hc ((h1 s).symm.trans (hzt ▸ h2 t))

private lemma quadPlacement_opp_01_23 :
    Disjoint (edgeSegment quadPlacement s(0, 1)) (edgeSegment quadPlacement s(2, 3)) :=
  disjoint_edgeSegment_of_linear quadPlacement 0 1 2 3 (fun z ↦ z.re + z.im) 1 (-1) (by norm_num)
    (fun s ↦ by simp [quadPlacement, AffineMap.lineMap_apply_module, Complex.real_smul])
    (fun t ↦ by simp [quadPlacement, AffineMap.lineMap_apply_module, Complex.real_smul]; ring)

private lemma quadPlacement_opp_12_30 :
    Disjoint (edgeSegment quadPlacement s(1, 2)) (edgeSegment quadPlacement s(3, 0)) :=
  disjoint_edgeSegment_of_linear quadPlacement 1 2 3 0 (fun z ↦ z.im - z.re) 1 (-1) (by norm_num)
    (fun s ↦ by simp [quadPlacement, AffineMap.lineMap_apply_module, Complex.real_smul])
    (fun t ↦ by simp [quadPlacement, AffineMap.lineMap_apply_module, Complex.real_smul])

/-- Every edge of `cycleGraph 4` is a one-off splitter under `quadPlacement`. -/
theorem isOneOffSplitter_quadPlacement {e : Sym2 (Fin 4)} (he : e ∈ (cycleGraph 4).edgeSet) :
    IsOneOffSplitter quadPlacement e := by
  have hint_adj : ∀ {a b c d : Fin 4} (w : Fin 4),
      w ∈ s(a, b) → w ∈ s(c, d) →
      (edgeSegment quadPlacement s(a, b) ∩ edgeSegment quadPlacement s(c, d)).Nonempty :=
    fun w hw1 hw2 ↦ ⟨_, mem_edgeSegment_of_mem hw1, mem_edgeSegment_of_mem hw2⟩
  refine isOneOffSplitter_iff.mpr ⟨he, ?_⟩
  rcases fin4_cycle_edge_cases he with rfl | rfl | rfl | rfl
  · refine ⟨s(2, 3), ⟨by decide, by decide, quadPlacement_opp_01_23⟩, ?_⟩
    rintro e' ⟨he', hne', hdisj'⟩
    rcases fin4_cycle_edge_cases he' with rfl | rfl | rfl | rfl
    · exact (hne' rfl).elim
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 1 (by decide) (by decide)) hdisj').elim
    · rfl
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 0 (by decide) (by decide)) hdisj').elim
  · refine ⟨s(3, 0), ⟨by decide, by decide, quadPlacement_opp_12_30⟩, ?_⟩
    rintro e' ⟨he', hne', hdisj'⟩
    rcases fin4_cycle_edge_cases he' with rfl | rfl | rfl | rfl
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 1 (by decide) (by decide)) hdisj').elim
    · exact (hne' rfl).elim
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 2 (by decide) (by decide)) hdisj').elim
    · rfl
  · refine ⟨s(0, 1), ⟨by decide, by decide, quadPlacement_opp_01_23.symm⟩, ?_⟩
    rintro e' ⟨he', hne', hdisj'⟩
    rcases fin4_cycle_edge_cases he' with rfl | rfl | rfl | rfl
    · rfl
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 2 (by decide) (by decide)) hdisj').elim
    · exact (hne' rfl).elim
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 3 (by decide) (by decide)) hdisj').elim
  · refine ⟨s(1, 2), ⟨by decide, by decide, quadPlacement_opp_12_30.symm⟩, ?_⟩
    rintro e' ⟨he', hne', hdisj'⟩
    rcases fin4_cycle_edge_cases he' with rfl | rfl | rfl | rfl
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 0 (by decide) (by decide)) hdisj').elim
    · rfl
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 3 (by decide) (by decide)) hdisj').elim
    · exact (hne' rfl).elim

/-- No edge of `cycleGraph 4` is a splitter under `quadPlacement`. -/
theorem not_isSplitter_quadPlacement (e : Sym2 (Fin 4)) : ¬ IsSplitter quadPlacement e :=
  fun hs ↦ hs.not_isOneOffSplitter (isOneOffSplitter_quadPlacement hs.mem_edgeSet)

private lemma quadPlacement_counts :
    (subdivisionVertices 4 quadPlacement).ncard = 4 ∧
      (subdivisionGraph 4 quadPlacement).edgeSet.ncard = 4 ∧
      enclosedRegionCount (cycleGraph 4) quadPlacement (straightLineArc quadPlacement) = 1 := by
  rcases isStraightLineCycleDrawing_quadPlacement.four_dichotomy with
    ⟨_, _, hV, hE, hF⟩ | ⟨hcross, _, _, _⟩
  · exact ⟨hV, hE, hF⟩
  · rcases hcross with ⟨h02, _⟩ | ⟨_, h13⟩
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr h02 quadPlacement_opp_01_23).elim
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr h13 quadPlacement_opp_12_30).elim

/-- The convex quadrilateral `quadPlacement` has `4` planarization vertices. -/
theorem ncard_subdivisionVertices_quadPlacement :
    (subdivisionVertices 4 quadPlacement).ncard = 4 :=
  quadPlacement_counts.1

/-- The convex quadrilateral `quadPlacement` has `4` planarization subedges. -/
theorem ncard_subdivisionGraph_edgeSet_quadPlacement :
    (subdivisionGraph 4 quadPlacement).edgeSet.ncard = 4 :=
  quadPlacement_counts.2.1

/-- The convex quadrilateral `quadPlacement` encloses `F = 1` bounded region (`main.tex:53`). -/
theorem enclosedRegionCount_quadPlacement :
    enclosedRegionCount (cycleGraph 4) quadPlacement (straightLineArc quadPlacement) = 1 :=
  quadPlacement_counts.2.2

/-- Explicit `N = 4` hourglass placement `[1, -1, I, -I]` with opposite edges crossing at `0`. -/
def hourglassPlacement : Fin 4 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => Complex.I
  | 3 => -Complex.I

/-- Definitional expansion of `hourglassPlacement`. -/
theorem hourglassPlacement_def :
    hourglassPlacement = fun | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I := by
  rfl

private lemma hourglassPlacement_norm (i : Fin 4) : ‖hourglassPlacement i‖ = 1 := by
  fin_cases i <;> simp [hourglassPlacement]

private lemma hourglassPlacement_injective : Injective hourglassPlacement := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (exfalso; norm_num [hourglassPlacement, Complex.ext_iff] at hij)

/-- `hourglassPlacement` is a straight-line cycle drawing of `cycleGraph 4`. -/
theorem isStraightLineCycleDrawing_hourglassPlacement :
    IsStraightLineCycleDrawing 4 hourglassPlacement :=
  isStraightLineCycleDrawing_of_norm_eq_one (by omega) hourglassPlacement_injective
    hourglassPlacement_norm

/-- `hourglassPlacement` is a simple drawing of `cycleGraph 4`. -/
theorem isSimpleDrawing_hourglassPlacement :
    (cycleGraph 4).IsSimpleDrawing hourglassPlacement (straightLineArc hourglassPlacement) :=
  isStraightLineCycleDrawing_hourglassPlacement.isSimpleDrawing_four

private lemma hourglassPlacement_inter_01_23 :
    (edgeSegment hourglassPlacement s(0, 1) ∩ edgeSegment hourglassPlacement s(2, 3)).Nonempty := by
  refine ⟨0, ?_, ?_⟩ <;> rw [edgeSegment_mk, segment_eq_image_lineMap] <;>
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  · simp [hourglassPlacement, AffineMap.lineMap_apply_module, Complex.real_smul]; norm_num
  · simp [hourglassPlacement, AffineMap.lineMap_apply_module, Complex.real_smul]; norm_num

private lemma hourglassPlacement_opp_12_30 :
    Disjoint (edgeSegment hourglassPlacement s(1, 2)) (edgeSegment hourglassPlacement s(3, 0)) :=
  disjoint_edgeSegment_of_linear hourglassPlacement 1 2 3 0 (fun z ↦ z.im - z.re) 1 (-1)
    (by norm_num)
    (fun s ↦ by simp [hourglassPlacement, AffineMap.lineMap_apply_module, Complex.real_smul])
    (fun t ↦ by simp [hourglassPlacement, AffineMap.lineMap_apply_module, Complex.real_smul])

/-- Both crossing edges `s(0, 1)` and `s(2, 3)` are splitters under `hourglassPlacement`. -/
theorem isSplitter_hourglassPlacement {e : Sym2 (Fin 4)} (he : e = s(0, 1) ∨ e = s(2, 3)) :
    IsSplitter hourglassPlacement e := by
  have hint_adj : ∀ {a b c d : Fin 4} (w : Fin 4),
      w ∈ s(a, b) → w ∈ s(c, d) →
      (edgeSegment hourglassPlacement s(a, b) ∩ edgeSegment hourglassPlacement s(c, d)).Nonempty :=
    fun w hw1 hw2 ↦ ⟨_, mem_edgeSegment_of_mem hw1, mem_edgeSegment_of_mem hw2⟩
  rcases he with rfl | rfl
  · refine isSplitter_iff.mpr ⟨by decide, fun e' he' hne ↦ ?_⟩
    rcases fin4_cycle_edge_cases he' with rfl | rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hint_adj 1 (by decide) (by decide)
    · exact hourglassPlacement_inter_01_23
    · exact hint_adj 0 (by decide) (by decide)
  · refine isSplitter_iff.mpr ⟨by decide, fun e' he' hne ↦ ?_⟩
    rcases fin4_cycle_edge_cases he' with rfl | rfl | rfl | rfl
    · exact by rw [inter_comm]; exact hourglassPlacement_inter_01_23
    · exact hint_adj 2 (by decide) (by decide)
    · exact (hne rfl).elim
    · exact hint_adj 3 (by decide) (by decide)

/-- The non-crossing edges `s(1, 2)` and `s(3, 0)` are one-off splitters under
`hourglassPlacement`. -/
theorem isOneOffSplitter_hourglassPlacement {e : Sym2 (Fin 4)}
    (he : e = s(1, 2) ∨ e = s(3, 0)) :
    IsOneOffSplitter hourglassPlacement e := by
  have hint_adj : ∀ {a b c d : Fin 4} (w : Fin 4),
      w ∈ s(a, b) → w ∈ s(c, d) →
      (edgeSegment hourglassPlacement s(a, b) ∩ edgeSegment hourglassPlacement s(c, d)).Nonempty :=
    fun w hw1 hw2 ↦ ⟨_, mem_edgeSegment_of_mem hw1, mem_edgeSegment_of_mem hw2⟩
  rcases he with rfl | rfl
  · refine isOneOffSplitter_iff.mpr
      ⟨by decide, s(3, 0), ⟨by decide, by decide, hourglassPlacement_opp_12_30⟩, ?_⟩
    rintro e' ⟨he', hne', hdisj'⟩
    rcases fin4_cycle_edge_cases he' with rfl | rfl | rfl | rfl
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 1 (by decide) (by decide)) hdisj').elim
    · exact (hne' rfl).elim
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 2 (by decide) (by decide)) hdisj').elim
    · rfl
  · refine isOneOffSplitter_iff.mpr
      ⟨by decide, s(1, 2), ⟨by decide, by decide, hourglassPlacement_opp_12_30.symm⟩, ?_⟩
    rintro e' ⟨he', hne', hdisj'⟩
    rcases fin4_cycle_edge_cases he' with rfl | rfl | rfl | rfl
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 0 (by decide) (by decide)) hdisj').elim
    · rfl
    · exact (Set.not_disjoint_iff_nonempty_inter.mpr
        (hint_adj 3 (by decide) (by decide)) hdisj').elim
    · exact (hne' rfl).elim

private lemma hourglassPlacement_counts :
    (subdivisionVertices 4 hourglassPlacement).ncard = 5 ∧
      (subdivisionGraph 4 hourglassPlacement).edgeSet.ncard = 6 ∧
      enclosedRegionCount (cycleGraph 4) hourglassPlacement
        (straightLineArc hourglassPlacement) = 2 := by
  rcases isStraightLineCycleDrawing_hourglassPlacement.four_dichotomy with
    ⟨hd02, _, _, _, _⟩ | ⟨_, hV, hE, hF⟩
  · exact (Set.not_disjoint_iff_nonempty_inter.mpr hourglassPlacement_inter_01_23 hd02).elim
  · exact ⟨hV, hE, hF⟩

/-- The explicit hourglass placement has `V = 5` planarization vertices (`main.tex:49`). -/
theorem ncard_subdivisionVertices_hourglassPlacement :
    (subdivisionVertices 4 hourglassPlacement).ncard = 5 :=
  hourglassPlacement_counts.1

/-- The explicit hourglass placement has `E = 6` planarization subedges (`main.tex:49`). -/
theorem ncard_subdivisionGraph_edgeSet_hourglassPlacement :
    (subdivisionGraph 4 hourglassPlacement).edgeSet.ncard = 6 :=
  hourglassPlacement_counts.2.1

/-- The explicit hourglass placement encloses `F = 2` bounded regions (`main.tex:54–56`). -/
theorem enclosedRegionCount_hourglassPlacement :
    enclosedRegionCount (cycleGraph 4) hourglassPlacement
      (straightLineArc hourglassPlacement) = 2 :=
  hourglassPlacement_counts.2.2

/-- For `N = 4` (`k = 2`), `evenOptPlacement 2 (by omega)` has `V = 5` planarization vertices
(`main.tex:49`). -/
theorem ncard_subdivisionVertices_evenOptPlacement_two :
    (subdivisionVertices 4 (evenOptPlacement 2 (by omega))).ncard = 5 := by
  simpa using ncard_subdivisionVertices_evenOptPlacement 2 (by omega)

/-- For `N = 4` (`k = 2`), `evenOptPlacement 2 (by omega)` has `E = 6` planarization subedges
(`main.tex:49`). -/
theorem ncard_subdivisionGraph_edgeSet_evenOptPlacement_two :
    (subdivisionGraph 4 (evenOptPlacement 2 (by omega))).edgeSet.ncard = 6 := by
  simpa using ncard_subdivisionGraph_edgeSet_evenOptPlacement 2 (by omega)

/-- For `N = 4` (`k = 2`), `evenOptPlacement 2 (by omega)` encloses `F = 2` bounded regions
(`main.tex:53–56`). -/
theorem enclosedRegionCount_evenOptPlacement_two :
    enclosedRegionCount (cycleGraph 4) (evenOptPlacement 2 (by omega))
      (straightLineArc (evenOptPlacement 2 (by omega))) = 2 := by
  simpa using enclosedRegionCount_evenOptPlacement 2 (by omega)

end ConcreteFin4

end Papers.arxiv_2208_02324

end
