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

public import Papers.arxiv_2208_02324.Subdivision

import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula

/-!
# Planarization Planarity, Connectedness, and Euler's Formula

Proves that the straight-line placement of `subdivisionGraph N ν` is a connected topological
planar drawing in `ℂ` with the exact same planar drawing trace as `(cycleGraph N, ν)`, derives the
enclosed-region Euler identity `F + V = E + 1` (equivalently `F = E + 1 - V`), and expresses
`enclosedRegionCount + N` as the vertex-multiplicity sum `∑ p, (μ(p) - 1) + 1` for
`arXiv:2208.02324`.

## Main declarations

- Planarization trace, planarity, and connectedness:
  `IsStraightLineCycleDrawing.planarDrawingSet_subdivisionGraph`,
  `IsStraightLineCycleDrawing.isPlanarDrawing_subdivisionGraph`,
  `IsStraightLineCycleDrawing.connected_subdivisionGraph`.
- Euler's formula and incidence double counting:
  `IsStraightLineCycleDrawing.euler_formula`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_eq_sub`,
  `sum_ncard_edgeVertices_eq`,
  `IsStraightLineCycleDrawing.ncard_subdivisionGraph_edgeSet_add`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_add_eq_sum`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`):
- Equation  and surrounding discussion (lines 70–76):
  `IsStraightLineCycleDrawing.euler_formula`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_eq_sub`, and
  `IsStraightLineCycleDrawing.enclosedRegionCount_add_eq_sum`.
- Footnote  (line 49):
  `IsStraightLineCycleDrawing.planarDrawingSet_subdivisionGraph`,
  `IsStraightLineCycleDrawing.isPlanarDrawing_subdivisionGraph`,
  `IsStraightLineCycleDrawing.connected_subdivisionGraph`, and
  `IsStraightLineCycleDrawing.ncard_subdivisionGraph_edgeSet_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. Planarity and Connectedness of the Subdivision Graph -/

section PlanarConnected

/-- The straight-line planar drawing trace of `subdivisionGraph N ν` equals that of
`cycleGraph N`. -/
theorem IsStraightLineCycleDrawing.planarDrawingSet_subdivisionGraph {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    planarDrawingSet (subdivisionGraph N ν) Subtype.val (straightLineArc Subtype.val) =
      planarDrawingSet (cycleGraph N) ν (straightLineArc ν) := by
  rw [planarDrawingSet_straightLineArc, planarDrawingSet_straightLineArc, Subtype.range_coe]
  refine Subset.antisymm ?_ ?_
  · rintro z (hzV | hzE)
    · rcases mem_subdivisionVertices_iff.mp hzV with hzR | ⟨e₁, he₁, _, _, _, heq⟩
      · exact Or.inl hzR
      · exact Or.inr (mem_iUnion₂.mpr ⟨e₁, he₁, (heq ▸ mem_singleton z).1⟩)
    · obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.mp hzE
      induction f using Sym2.ind with | _ p q =>
      obtain ⟨-, e, he, hp, hq, -⟩ := subdivisionGraph_adj_iff.mp hf
      exact Or.inr (mem_iUnion₂.mpr ⟨e, he, (convex_edgeSegment ν e).segment_subset hp hq
        (by rwa [edgeSegment_mk] at hzf)⟩)
  · rintro z (⟨u, rfl⟩ | hzE)
    · exact Or.inl (mem_subdivisionVertices_of_vertex ν u)
    · obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hzE
      induction e using Sym2.ind with | _ u v =>
      have hadj : (cycleGraph N).Adj u v := he
      obtain ⟨k, hk1, τ, hτ0, hτlast, hrange, hdisj⟩ := hD.exists_orderEmb_edge hadj
      let φ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (ν u) (ν v)
      have hφ_inj : Injective φ := AffineMap.lineMap_injective ℝ (hD.injective_vertex.ne hadj.ne)
      rw [edgeSegment_mk, segment_eq_image_lineMap] at hze
      obtain ⟨t, htIcc, rfl⟩ := hze
      obtain ⟨i, hti⟩ := mem_Icc_consecutive_of_orderEmb hk1 τ (by rwa [hτ0, hτlast])
      have hmem_pt : ∀ j : Fin (k + 1), φ (τ j) ∈ edgeVertices N ν s(u, v) := by
        intro j
        rw [← hrange]
        exact mem_range_self j
      let p : ↥(subdivisionVertices N ν) :=
        ⟨φ (τ i.castSucc), (mem_edgeVertices_iff.mp (hmem_pt i.castSucc)).1⟩
      let q : ↥(subdivisionVertices N ν) :=
        ⟨φ (τ i.succ), (mem_edgeVertices_iff.mp (hmem_pt i.succ)).1⟩
      have hpq_ne : p ≠ q := fun h ↦
        ne_of_lt i.castSucc_lt_succ (τ.injective (hφ_inj (congrArg Subtype.val h)))
      have hadj_pq : (subdivisionGraph N ν).Adj p q :=
        subdivisionGraph_adj_iff.mpr ⟨hpq_ne, s(u, v), he,
          (mem_edgeVertices_iff.mp (hmem_pt i.castSucc)).2,
          (mem_edgeVertices_iff.mp (hmem_pt i.succ)).2, hdisj i⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨s(p, q), hadj_pq, ?_⟩)
      rw [edgeSegment_mk, ← _root_.image_segment ℝ φ,
        segment_eq_Icc (τ.monotone i.castSucc_lt_succ.le)]
      exact mem_image_of_mem φ hti

/-- The straight-line placement of `subdivisionGraph N ν` via `Subtype.val` is a genuine
topological planar drawing in `ℂ`. -/
theorem IsStraightLineCycleDrawing.isPlanarDrawing_subdivisionGraph {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    (subdivisionGraph N ν).IsPlanarDrawing Subtype.val (straightLineArc Subtype.val) := by
  rw [isPlanarDrawing_iff]
  refine ⟨Subtype.val_injective, ?_, ?_, ?_, ?_⟩
  · intro p q h
    rw [straightLineArc_eq Subtype.val h]
    exact _root_.Path.segment_injective_of_ne
      (Subtype.coe_ne_coe.mpr (subdivisionGraph_adj_iff.mp h).1)
  · intro p q h
    simp only [straightLineArc_range]
    exact segment_symm ℝ q.1 p.1
  · intro p q h w
    rw [straightLineArc_image_Ioo]
    obtain ⟨-, -, -, -, -, hdisj⟩ := subdivisionGraph_adj_iff.mp h
    exact fun hw ↦ Set.disjoint_left.mp hdisj hw w.2
  · intro p₁ q₁ p₂ q₂ h₁ h₂ hne
    rw [straightLineArc_image_Ioo, straightLineArc_image_Ioo, Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨-, e₁, he₁, hp₁, hq₁, hdisj₁⟩ := subdivisionGraph_adj_iff.mp h₁
    obtain ⟨-, e₂, he₂, hp₂, hq₂, -⟩ := subdivisionGraph_adj_iff.mp h₂
    have hz_notV : z ∉ subdivisionVertices N ν := Set.disjoint_left.mp hdisj₁ hz₁
    have hz_e₁ : z ∈ edgeSegment ν e₁ :=
      (convex_edgeSegment ν e₁).segment_subset hp₁ hq₁ (openSegment_subset_segment ℝ _ _ hz₁)
    have hz_e₂ : z ∈ edgeSegment ν e₂ :=
      (convex_edgeSegment ν e₂).segment_subset hp₂ hq₂ (openSegment_subset_segment ℝ _ _ hz₂)
    have he_eq : e₁ = e₂ := by
      by_contra hne_e
      exact hz_notV (hD.mem_subdivisionVertices_of_inter he₁ he₂ hne_e ⟨hz_e₁, hz_e₂⟩)
    subst he_eq
    induction e₁ using Sym2.ind with | _ u v =>
    have hadj : (cycleGraph N).Adj u v := he₁
    obtain ⟨k, _, τ, _, _, hrange, _⟩ := hD.exists_orderEmb_edge hadj
    let φ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (ν u) (ν v)
    have hφ_inj : Injective φ := AffineMap.lineMap_injective ℝ (hD.injective_vertex.ne hadj.ne)
    obtain ⟨i₁, hpair₁, hopen₁⟩ := exists_consecutive_of_adj_edge τ hrange h₁ hp₁ hq₁
    obtain ⟨i₂, hpair₂, hopen₂⟩ := exists_consecutive_of_adj_edge τ hrange h₂ hp₂ hq₂
    rw [hopen₁] at hz₁
    rw [hopen₂] at hz₂
    obtain ⟨t₁, ht₁, hzt₁⟩ := hz₁
    obtain ⟨t₂, ht₂, hzt₂⟩ := hz₂
    have ht_eq : t₁ = t₂ := hφ_inj (hzt₁.trans hzt₂.symm)
    subst ht_eq
    have hi_eq : i₁ = i₂ := by
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hle : i₁.succ ≤ i₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
        linarith [ht₁.2, ht₂.1, τ.monotone hle]
      · rfl
      · have hle : i₂.succ ≤ i₁.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
        linarith [ht₂.2, ht₁.1, τ.monotone hle]
    subst hi_eq
    have hval_pair := hpair₁.trans hpair₂.symm
    refine hne ?_
    rcases Sym2.eq_iff.mp hval_pair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [Subtype.ext ha, Subtype.ext hb]
    · rw [Subtype.ext ha, Subtype.ext hb, Sym2.eq_swap]

private lemma reachable_on_edgeSegment {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {u v : Fin N} (hadj : (cycleGraph N).Adj u v)
    (q : ↥(subdivisionVertices N ν)) (hq : q.1 ∈ edgeSegment ν s(u, v)) :
    (subdivisionGraph N ν).Reachable ⟨ν u, mem_subdivisionVertices_of_vertex ν u⟩ q := by
  obtain ⟨k, _, τ, hτ0, _, hrange, hdisj⟩ := hD.exists_orderEmb_edge hadj
  let φ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (ν u) (ν v)
  have hφ_inj : Injective φ := AffineMap.lineMap_injective ℝ (hD.injective_vertex.ne hadj.ne)
  have hmem_pt : ∀ j : Fin (k + 1), φ (τ j) ∈ edgeVertices N ν s(u, v) := by
    intro j
    rw [← hrange]
    exact mem_range_self j
  let pt : Fin (k + 1) → ↥(subdivisionVertices N ν) := fun j ↦
    ⟨φ (τ j), (mem_edgeVertices_iff.mp (hmem_pt j)).1⟩
  have hpt0 : pt 0 = ⟨ν u, mem_subdivisionVertices_of_vertex ν u⟩ := by
    apply Subtype.ext
    simp [pt, φ, hτ0]
  have hchain : ∀ r : ℕ, (hr : r ≤ k) →
      (subdivisionGraph N ν).Reachable (pt 0) (pt ⟨r, Nat.lt_succ_of_le hr⟩) := by
    intro r
    induction r with
    | zero => intro _; exact Reachable.refl _
    | succ r ih =>
      intro hr
      let i : Fin k := ⟨r, hr⟩
      have hadj_i : (subdivisionGraph N ν).Adj (pt i.castSucc) (pt i.succ) := by
        refine subdivisionGraph_adj_iff.mpr ⟨fun h ↦ ne_of_lt i.castSucc_lt_succ
          (τ.injective (hφ_inj (congrArg Subtype.val h))), s(u, v), hadj,
          (mem_edgeVertices_iff.mp (hmem_pt i.castSucc)).2,
          (mem_edgeVertices_iff.mp (hmem_pt i.succ)).2, hdisj i⟩
      exact (ih (Nat.le_of_succ_le hr)).trans hadj_i.reachable
  have hq_ev : q.1 ∈ edgeVertices N ν s(u, v) := mem_edgeVertices_iff.mpr ⟨q.2, hq⟩
  rw [← hrange] at hq_ev
  obtain ⟨j, hj⟩ := hq_ev
  have hptj : pt j = q := Subtype.ext hj
  rw [← hpt0, ← hptj]
  exact hchain j.val (Nat.le_of_lt_succ j.isLt)

/-- The planarization subdivision graph of any straight-line cycle drawing is connected. -/
theorem IsStraightLineCycleDrawing.connected_subdivisionGraph {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    (subdivisionGraph N ν).Connected := by
  have h0lt : 0 < N := by have := hD.three_le; omega
  have hreach_corners : ∀ a b : Fin N,
      (subdivisionGraph N ν).Reachable
        ⟨ν a, mem_subdivisionVertices_of_vertex ν a⟩
        ⟨ν b, mem_subdivisionVertices_of_vertex ν b⟩ := by
    intro a b
    obtain ⟨w⟩ := preconnected_cycleGraph a b
    induction w with
    | nil => exact Reachable.refl _
    | @cons x y z hxy _ ih =>
      exact (reachable_on_edgeSegment hD hxy ⟨ν y, mem_subdivisionVertices_of_vertex ν y⟩
        (right_mem_edgeSegment ν x y)).trans ih
  have hreach_from_some_corner : ∀ p : ↥(subdivisionVertices N ν),
      ∃ a : Fin N, (subdivisionGraph N ν).Reachable
        ⟨ν a, mem_subdivisionVertices_of_vertex ν a⟩ p := by
    intro p
    obtain ⟨e, he, _, _, _, hp1, _⟩ := hD.mem_subdivisionVertices_iff_exists_inter.mp p.2
    induction e using Sym2.ind with | _ u v =>
    exact ⟨u, reachable_on_edgeSegment hD he p hp1⟩
  refine { preconnected := fun p q ↦ ?_,
           nonempty := ⟨⟨ν ⟨0, h0lt⟩, mem_subdivisionVertices_of_vertex ν _⟩⟩ }
  obtain ⟨a, ha⟩ := hreach_from_some_corner p
  obtain ⟨b, hb⟩ := hreach_from_some_corner q
  exact ha.symm.trans ((hreach_corners a b).trans hb)

end PlanarConnected

/-! ### 2. Euler's Formula and Planarization Vertex-Multiplicity Sum -/

section EulerAndSum

/-- **Euler's Formula for Straight-Line Cycle Drawings**: in any straight-line drawing `ν` of
`cycleGraph N`, the number of enclosed regions `F`, planarization vertices `V`, and planarization
subedges `E` satisfy `F + V = E + 1`. -/
theorem IsStraightLineCycleDrawing.euler_formula {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) +
      (subdivisionVertices N ν).ncard =
        (subdivisionGraph N ν).edgeSet.ncard + 1 := by
  have hP := hD.isPlanarDrawing_subdivisionGraph
  have heuler := hP.euler_formula
  have hreg := enclosedRegionCount_add_one hP
  have hcongr := enclosedRegionCount_congr_drawingSet hD.planarDrawingSet_subdivisionGraph
  have hconn := hD.connected_subdivisionGraph
  have hc1 : Nat.card (subdivisionGraph N ν).ConnectedComponent = 1 := by
    obtain ⟨v₀⟩ := hconn.nonempty
    exact Nat.card_eq_one_iff_exists.mpr
      ⟨(subdivisionGraph N ν).connectedComponentMk v₀,
        ConnectedComponent.ind fun v ↦ ConnectedComponent.eq.mpr (hconn v v₀)⟩
  rw [_root_.Nat.card_coe_set_eq, ← hreg, hcongr, hc1] at heuler
  omega

/-- **Subtracted Euler Formula (`F = E + 1 - V`)** together with the non-underflow bound
`V ≤ E + 1` for any straight-line drawing `ν` of `cycleGraph N`. -/
theorem IsStraightLineCycleDrawing.enclosedRegionCount_eq_sub {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    (subdivisionVertices N ν).ncard ≤ (subdivisionGraph N ν).edgeSet.ncard + 1 ∧
      enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) =
        (subdivisionGraph N ν).edgeSet.ncard + 1 - (subdivisionVertices N ν).ncard := by
  have h := hD.euler_formula
  omega

/-- Double-counting incidences `(e, p)` between cycle edges and planarization vertices. -/
theorem sum_ncard_edgeVertices_eq (N : ℕ) (ν : Fin N → ℂ) :
    ∑ e ∈ (cycleGraph N).edgeFinset, (edgeVertices N ν e).ncard =
      ∑ p ∈ (finite_subdivisionVertices N ν).toFinset,
        {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard := by
  classical
  let E_fin := (cycleGraph N).edgeFinset
  let V_fin := (finite_subdivisionVertices N ν).toFinset
  have hL : ∀ e ∈ E_fin,
      (edgeVertices N ν e).ncard = (V_fin.filter fun p ↦ p ∈ edgeSegment ν e).card := by
    intro e _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [V_fin, edgeVertices_def]
  have hR : ∀ p ∈ V_fin,
      {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard =
        (E_fin.filter fun e ↦ p ∈ edgeSegment ν e).card := by
    intro p _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext e
    simp [E_fin]
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

/-- Total planarization subedges plus `N` equals the sum of planarization vertex counts across all
`N` cycle edges. -/
theorem IsStraightLineCycleDrawing.ncard_subdivisionGraph_edgeSet_add {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    (subdivisionGraph N ν).edgeSet.ncard + N =
      ∑ e ∈ (cycleGraph N).edgeFinset, (edgeVertices N ν e).ncard := by
  classical
  let E_fin := (cycleGraph N).edgeFinset
  let subFin : Sym2 (Fin N) → Finset (Sym2 ↥(subdivisionVertices N ν)) :=
    fun e ↦ (Set.toFinite (edgeSubedges N ν e)).toFinset
  have hdisj : (E_fin : Set (Sym2 (Fin N))).PairwiseDisjoint subFin := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf₁ hf₂
    exact Set.disjoint_left.mp
      (hD.disjoint_edgeSubedges (mem_edgeFinset.mp he₁) (mem_edgeFinset.mp he₂) hne)
      ((Set.Finite.mem_toFinset _).mp hf₁) ((Set.Finite.mem_toFinset _).mp hf₂)
  have hunion : ((E_fin.biUnion subFin : Finset _) : Set _) = (subdivisionGraph N ν).edgeSet := by
    ext f
    rw [Finset.mem_coe, Finset.mem_biUnion, ← biUnion_edgeSubedges N ν, mem_iUnion₂]
    simp only [mem_edgeFinset, Set.Finite.mem_toFinset, exists_prop, E_fin, subFin]
  have hE_card : (subdivisionGraph N ν).edgeSet.ncard =
      ∑ e ∈ E_fin, (edgeSubedges N ν e).ncard := by
    rw [← hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hN_card : E_fin.card = N := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_cycleGraph hD.three_le]
  calc
    (subdivisionGraph N ν).edgeSet.ncard + N
      = (∑ e ∈ E_fin, (edgeSubedges N ν e).ncard) + ∑ _e ∈ E_fin, 1 := by
          rw [hE_card, Finset.sum_const, smul_eq_mul, mul_one, hN_card]
    _ = ∑ e ∈ E_fin, ((edgeSubedges N ν e).ncard + 1) := (Finset.sum_add_distrib).symm
    _ = ∑ e ∈ E_fin, (edgeVertices N ν e).ncard :=
          Finset.sum_congr rfl fun e he ↦ hD.ncard_edgeSubedges_add_one (mem_edgeFinset.mp he)

/-- Exact enclosed-region identity in terms of planarization vertex incidence multiplicities:
`F + N = (∑ p ∈ V_sub, (μ(p) - 1)) + 1`. -/
theorem IsStraightLineCycleDrawing.enclosedRegionCount_add_eq_sum {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) + N =
      (∑ p ∈ (finite_subdivisionVertices N ν).toFinset,
        ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1)) + 1 := by
  have hV_card : (finite_subdivisionVertices N ν).toFinset.card =
      (subdivisionVertices N ν).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsum_add : (∑ p ∈ (finite_subdivisionVertices N ν).toFinset,
      ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1)) +
      (subdivisionVertices N ν).ncard =
      ∑ p ∈ (finite_subdivisionVertices N ν).toFinset,
        {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard := by
    calc
      (∑ p ∈ (finite_subdivisionVertices N ν).toFinset,
          ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1)) +
          (subdivisionVertices N ν).ncard
        = (∑ p ∈ (finite_subdivisionVertices N ν).toFinset,
            ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1)) +
            ∑ _p ∈ (finite_subdivisionVertices N ν).toFinset, 1 := by
              rw [Finset.sum_const, smul_eq_mul, mul_one, hV_card]
      _ = ∑ p ∈ (finite_subdivisionVertices N ν).toFinset,
            (({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1) + 1) :=
            (Finset.sum_add_distrib).symm
      _ = ∑ p ∈ (finite_subdivisionVertices N ν).toFinset,
            {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have h2 := hD.two_le_ncard_incident_edges ((Set.Finite.mem_toFinset _).mp hp)
            omega
  have heuler := hD.euler_formula
  have hE := hD.ncard_subdivisionGraph_edgeSet_add
  rw [sum_ncard_edgeVertices_eq] at hE
  omega

end EulerAndSum

end Papers.arxiv_2208_02324

end
