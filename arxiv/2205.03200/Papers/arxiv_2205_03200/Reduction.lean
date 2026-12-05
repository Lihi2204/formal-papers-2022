module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03200.SmoothingOrbit

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.PermutationTriple.EulerCharacteristic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Diagram Reductions: Reducible Crossing Smoothing and Iterated Reduction

This module develops reducible crossing smoothing (`smoothReducibleCrossing`), the reduced edge
adjacency graph (`PlanarLinkDiagram.reducedEdgeGraph`), edge-smoothing maps (`smoothEdgeMap`), and
iterated reduction (`reduceToReduced`) for Ahmet Batal and Neslihan Gügümcü, *K-color region
select game* (`arXiv:2205.03200v1`), under standard Lean axioms:

1. **Reduced edge graph (`PlanarLinkDiagram.reducedEdgeGraph`)**: edge adjacency on `DiagramEdge`
   after simultaneously smoothing every reducible crossing along `smoothSlot`.
2. **Smoothing a reducible crossing (`smoothReducibleCrossing`, `smoothEdgeMap`)**: resolving a
   reducible crossing `w` of `L : PlanarLinkDiagram (n + 1)` along `reducibleSmoothingChoice L w`,
   preserving `L.Region`, corner regions, `RegionAdj`, `dualGraph.dist`, edge boundary regions,
   `reducedEdgeGraph.Reachable`, irreducible vertex-edge incidence, and
   `crossingComponentCount = Nat.card MonodromyOrbit`.
3. **Simultaneous / iterated reduction (`reduceToReduced`)**: reducing every reducible crossing of
   a planar link diagram to obtain a reduced planar diagram `DiagramReduction.diagram` on the
   same region type and dual graph, with surjective edge map `DiagramReduction.edgeMap` preserving
   boundary regions, `reducedEdgeGraph.Reachable`, and crossing-edge incidence compatibility.

## Main declarations

* `PlanarLinkDiagram.reducedEdgeGraph`, `PlanarLinkDiagram.reducedEdgeGraph_adj`,
  `PlanarLinkDiagram.reducedEdgeGraph_adj_of_isReduced`.
* `smoothReducibleCrossing`, `smoothEdgeMap`, `smoothEdgeMap_surjective`,
  `smoothEdgeMap_edgeRegions`, `smoothEdgeMap_reachable_iff`,
  `smoothEdgeMap_edgeIncidentVertex_iff`, `GameVersion.smoothRestrict`,
  `isNullPattern_smoothRestrict`.
* `DiagramReduction`, `DiagramReduction.edgeMap`, `reduceToReduced`,
  `DiagramReduction.dualGraph_dist`, `GameVersion.reduceRestrict`, `isNullPattern_reduceRestrict`.

## Source correspondence

* `region_select2.tex`:
  * Section 3 (–, lines 356–366) & Section 5
    (, lines 696–717): oriented smoothing of reducible crossings, edge
    connectivity after the reducing operation, and extraction of reduced components on the same
    ambient region set and dual graph.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_03200

open Equiv Equiv.Perm Finset TauCeti

/-- Characterization of `PlanarLinkDiagram.EdgeIncidentVertex`. -/
theorem PlanarLinkDiagram.edgeIncidentVertex_iff {n : ℕ} {L : PlanarLinkDiagram n}
    {e : DiagramEdge L.code} {v : Fin n} :
    L.EdgeIncidentVertex e v ↔ ∃ s : Fin 4, e = .inl (L.code.edge (L.code.crossing v s)) :=
  Iff.rfl

/-- Characterization of `PlanarLinkDiagram.EdgeAdj`. -/
theorem PlanarLinkDiagram.edgeAdj_iff {n : ℕ} {L : PlanarLinkDiagram n}
    {e₁ e₂ : DiagramEdge L.code} :
    L.EdgeAdj e₁ e₂ ↔ ∃ v : Fin n, L.EdgeIncidentVertex e₁ v ∧ L.EdgeIncidentVertex e₂ v :=
  Iff.rfl

/-- Edge adjacency graph of `L` after applying the reducing operation simultaneously to every
reducible crossing: two distinct edges are adjacent iff they share an irreducible crossing or are
paired by `smoothSlot L v` at a reducible crossing, under standard Lean axioms. -/
noncomputable def PlanarLinkDiagram.reducedEdgeGraph {n : ℕ} (L : PlanarLinkDiagram n) :
    SimpleGraph (DiagramEdge L.code) where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ (v : Fin n) (s₁ s₂ : Fin 4),
    e₁ = .inl (L.code.edge (L.code.crossing v s₁)) ∧
    e₂ = .inl (L.code.edge (L.code.crossing v s₂)) ∧
    (L.IsIrreducibleCrossing v ∨ s₂ = smoothSlot L v s₁)
  symm := ⟨fun _ _ ⟨hne, v, s₁, s₂, h₁, h₂, hor⟩ ↦
    ⟨hne.symm, v, s₂, s₁, h₂, h₁, hor.imp id fun hs ↦ by
      rw [hs, smoothSlot_eq_decide]; exact (PDCode.slotSmoothing_apply_apply _ s₁).symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `PlanarLinkDiagram.reducedEdgeGraph`. -/
@[simp]
theorem PlanarLinkDiagram.reducedEdgeGraph_adj {n : ℕ} (L : PlanarLinkDiagram n)
    (e₁ e₂ : DiagramEdge L.code) :
    L.reducedEdgeGraph.Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ (v : Fin n) (s₁ s₂ : Fin 4),
        e₁ = .inl (L.code.edge (L.code.crossing v s₁)) ∧
        e₂ = .inl (L.code.edge (L.code.crossing v s₂)) ∧
        (L.IsIrreducibleCrossing v ∨ s₂ = smoothSlot L v s₁) :=
  Iff.rfl

/-- On a reduced planar link diagram, `reducedEdgeGraph` adjacency coincides with distinct edge
adjacency `e₁ ≠ e₂ ∧ L.EdgeAdj e₁ e₂`, under standard Lean axioms. -/
theorem PlanarLinkDiagram.reducedEdgeGraph_adj_of_isReduced {n : ℕ} {L : PlanarLinkDiagram n}
    (hRed : L.IsReduced) (e₁ e₂ : DiagramEdge L.code) :
    L.reducedEdgeGraph.Adj e₁ e₂ ↔ e₁ ≠ e₂ ∧ L.EdgeAdj e₁ e₂ := by
  rw [PlanarLinkDiagram.reducedEdgeGraph_adj, PlanarLinkDiagram.edgeAdj_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨v, s₁, s₂, h₁, h₂, _⟩ ↦ ⟨v, ⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩,
    fun ⟨v, ⟨s₁, h₁⟩, ⟨s₂, h₂⟩⟩ ↦ ⟨v, s₁, s₂, h₁, h₂, .inl (L.isReduced_iff.mp hRed v)⟩⟩

section ReducibleSmoothing

private theorem smoothSlot_apply_apply {n : ℕ} (L : PlanarLinkDiagram n) (w : Fin n) (m : Fin 4) :
    smoothSlot L w (smoothSlot L w m) = m := by
  rw [smoothSlot_eq_decide]; exact PDCode.slotSmoothing_apply_apply _ m

private theorem edgePair_crossing_eq_of_pair {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} {m k : Fin 4}
    (hself : L.code.edgePair.val (L.code.crossing w m) = L.code.crossing w (smoothSlot L w m))
    (hmk : m = k ∨ m = smoothSlot L w k) :
    L.code.edgePair.val (L.code.crossing w k) = L.code.crossing w (smoothSlot L w k) := by
  rcases hmk with rfl | rfl
  · exact hself
  · rw [smoothSlot_apply_apply] at hself
    exact L.code.edgePair.apply_eq_of_apply_eq hself

private theorem cornerRegion_succ_three_smoothSlot {n : ℕ} {L : PlanarLinkDiagram n} {w : Fin n}
    (hw : L.IsReducibleCrossing w) (m : Fin 4) :
    L.cornerRegion w (smoothSlot L w m + 3) = L.cornerRegion w m := by
  let S := smoothSlot L w; let s₀ := doubleCornerSlot L w
  obtain ⟨h0, h2, _, _, _, hS0, hS3, hS2, hS1, _⟩ := reducible_smoothing_facts hw
  have hm_cases : m = s₀ ∨ m = s₀ + 1 ∨ m = s₀ + 2 ∨ m = s₀ + 3 := by
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;> decide
  have h1 : s₀ + 1 + 3 = s₀ := by
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] <;> decide
  have h2' : s₀ + 2 + 3 = s₀ + 1 := by
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] <;> decide
  have h3 : s₀ + 3 + 3 = s₀ + 2 := by
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] <;> decide
  rcases hm_cases with rfl | rfl | rfl | rfl
  · rw [show S s₀ = s₀ + 3 from hS0, h3, h2, h0]
  · rw [show S (s₀ + 1) = s₀ + 2 from hS1, h2']
  · rw [show S (s₀ + 2) = s₀ + 1 from hS2, h1, h0, h2]
  · rw [show S (s₀ + 3) = s₀ from hS3]

/-- Local-to-global region map on `L.code.resolveCrossing w (reducibleSmoothingChoice L w)`. -/
@[expose] noncomputable def smoothReg {n : ℕ} (L : PlanarLinkDiagram (n + 1))
    (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) :
    LocalFace (L.code.resolveCrossing w (reducibleSmoothingChoice L w)) → L.Region
  | .inl f' => smoothFaceMap L w hw f'
  | .inr (j, side) =>
    Fin.addCases (motive := fun _ ↦ L.Region)
      (fun i ↦ L.regionOfLocal (.inr (i, side)))
      (fun k ↦
        if (k : ℕ) = 0 ∧ L.code.edgePair.val (L.code.crossing w 0) =
            L.code.crossing w (smoothSlot L w 0) then
          if side then L.doubleRegion w else L.cornerRegion w (doubleCornerSlot L w + 3)
        else
          if side then L.doubleRegion w else L.cornerRegion w (doubleCornerSlot L w + 1))
      (j.cast (L.code.resolveCrossing_crossinglessComponentCount w (reducibleSmoothingChoice L w)))

private theorem slot_mem_zero_or_two_pair {n : ℕ} (L : PlanarLinkDiagram n) (w : Fin n)
    (m : Fin 4) :
    (m = 0 ∨ m = smoothSlot L w 0) ∨ (m = 2 ∨ m = smoothSlot L w 2) := by
  rw [smoothSlot_eq_decide]
  cases decide (L.cornerRegion w 1 = L.cornerRegion w 3) <;>
    simp only [PDCode.slotSmoothing_false, PDCode.slotSmoothing_true] <;>
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;> decide

private theorem not_slot_zero_and_two_pair {n : ℕ} (L : PlanarLinkDiagram n) (w : Fin n)
    (m : Fin 4) :
    ¬ ((m = 0 ∨ m = smoothSlot L w 0) ∧ (m = 2 ∨ m = smoothSlot L w 2)) := by
  rw [smoothSlot_eq_decide]
  cases decide (L.cornerRegion w 1 = L.cornerRegion w 3) <;>
    simp only [PDCode.slotSmoothing_false, PDCode.slotSmoothing_true] <;>
    rcases fin4_cases m with rfl | rfl | rfl | rfl <;> decide

private noncomputable def smoothDetachedZero {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w)
    (hd0 : L.code.edgePair.val (L.code.crossing w 0) = L.code.crossing w (smoothSlot L w 0)) :
    Fin (L.code.resolveCrossing w (reducibleSmoothingChoice L w)).crossinglessComponentCount :=
  (Fin.natAdd L.code.crossinglessComponentCount ⟨0, by
    rw [detachedCircleCount_reducible_eq hw, ite_eq_left hd0]; omega⟩).cast
    (L.code.resolveCrossing_crossinglessComponentCount w (reducibleSmoothingChoice L w)).symm

private noncomputable def smoothDetachedTwo {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w)
    (hd2 : L.code.edgePair.val (L.code.crossing w 2) = L.code.crossing w (smoothSlot L w 2)) :
    Fin (L.code.resolveCrossing w (reducibleSmoothingChoice L w)).crossinglessComponentCount :=
  let idx : ℕ :=
    if L.code.edgePair.val (L.code.crossing w 0) = L.code.crossing w (smoothSlot L w 0)
    then 1 else 0
  (Fin.natAdd L.code.crossinglessComponentCount ⟨idx, by
    rw [detachedCircleCount_reducible_eq hw, ite_eq_left hd2]
    dsimp only [idx]; split_ifs <;> omega⟩).cast
    (L.code.resolveCrossing_crossinglessComponentCount w (reducibleSmoothingChoice L w)).symm

private noncomputable def smoothHalfEdgeMap {n : ℕ} (L : PlanarLinkDiagram (n + 1))
    (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) (z : Fin (4 * (n + 1))) :
    DiagramEdge (L.code.resolveCrossing w (reducibleSmoothingChoice L w)) := by
  classical
  let D := L.code; let D' := D.resolveCrossing w (reducibleSmoothingChoice L w)
  let S := smoothSlot L w
  exact
    if hz : ∃ y : Fin (4 * n), smoothPosEmb D w y = z then
      .inl (D'.edge (Classical.choose hz))
    else
      let m : Fin 4 := D.slotIndex z
      if hp : ∃ y : Fin (4 * n), D.edgePair.val (D.crossing w m) = smoothPosEmb D w y then
        .inl (D'.edge (Classical.choose hp))
      else
        have hself : D.edgePair.val (D.crossing w m) = D.crossing w (S m) :=
          (smooth_edgePair_partner_cases hw m).resolve_right hp
        if hm0 : m = 0 ∨ m = S 0 then
          .inr (smoothDetachedZero hw (edgePair_crossing_eq_of_pair hself hm0))
        else
          .inr (smoothDetachedTwo hw (edgePair_crossing_eq_of_pair hself
            ((slot_mem_zero_or_two_pair L w m).resolve_left hm0)))

private theorem smoothHalfEdgeMap_smoothPosEmb {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) (y : Fin (4 * n)) :
    smoothHalfEdgeMap L w hw (smoothPosEmb L.code w y) =
      .inl ((L.code.resolveCrossing w (reducibleSmoothingChoice L w)).edge y) := by
  have hz : ∃ y', smoothPosEmb L.code w y' = smoothPosEmb L.code w y := ⟨y, rfl⟩
  simp only [smoothHalfEdgeMap, hz, ↓reduceDIte]
  exact congrArg (fun u ↦ Sum.inl ((L.code.resolveCrossing w _).edge u))
    (smoothPosEmb_injective L.code w (Classical.choose_spec hz))

private theorem smoothHalfEdgeMap_crossing_of_partner {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) {m : Fin 4} {y : Fin (4 * n)}
    (hy : L.code.edgePair.val (L.code.crossing w m) = smoothPosEmb L.code w y) :
    smoothHalfEdgeMap L w hw (L.code.crossing w m) =
      .inl ((L.code.resolveCrossing w (reducibleSmoothingChoice L w)).edge y) := by
  have hno : ¬ ∃ y', smoothPosEmb L.code w y' = L.code.crossing w m :=
    fun ⟨y', hy'⟩ ↦ smoothPosEmb_ne_crossing L.code w y' m hy'
  have hp : ∃ y', L.code.edgePair.val (L.code.crossing w m) = smoothPosEmb L.code w y' := ⟨y, hy⟩
  simp only [smoothHalfEdgeMap, hno, ↓reduceDIte, L.code.slotIndex_crossing, hp]
  exact congrArg (fun u ↦ Sum.inl ((L.code.resolveCrossing w _).edge u))
    (smoothPosEmb_injective L.code w ((Classical.choose_spec hp).symm.trans hy))

private theorem smoothHalfEdgeMap_crossing_of_self {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) {m : Fin 4}
    (hself : L.code.edgePair.val (L.code.crossing w m) = L.code.crossing w (smoothSlot L w m)) :
    (∀ hm0 : m = 0 ∨ m = smoothSlot L w 0,
      smoothHalfEdgeMap L w hw (L.code.crossing w m) =
        .inr (smoothDetachedZero hw (edgePair_crossing_eq_of_pair hself hm0))) ∧
    (∀ hm2 : m = 2 ∨ m = smoothSlot L w 2,
      smoothHalfEdgeMap L w hw (L.code.crossing w m) =
        .inr (smoothDetachedTwo hw (edgePair_crossing_eq_of_pair hself hm2))) := by
  have hno : ¬ ∃ y', smoothPosEmb L.code w y' = L.code.crossing w m :=
    fun ⟨y', hy'⟩ ↦ smoothPosEmb_ne_crossing L.code w y' m hy'
  have hnp : ¬ ∃ y', L.code.edgePair.val (L.code.crossing w m) = smoothPosEmb L.code w y' :=
    fun ⟨y', hy'⟩ ↦ smoothPosEmb_ne_crossing L.code w y' _ (hy'.symm.trans hself)
  refine ⟨fun hm0 ↦ ?_, fun hm2 ↦ ?_⟩
  · simp only [smoothHalfEdgeMap, hno, hnp, ↓reduceDIte, L.code.slotIndex_crossing, hm0]
  · have hnm0 : ¬ (m = 0 ∨ m = smoothSlot L w 0) :=
      fun hm0 ↦ not_slot_zero_and_two_pair L w m ⟨hm0, hm2⟩
    simp only [smoothHalfEdgeMap, hno, hnp, ↓reduceDIte, L.code.slotIndex_crossing, hnm0]

private theorem smoothHalfEdgeMap_smoothSlot {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) (m : Fin 4) :
    smoothHalfEdgeMap L w hw (L.code.crossing w (smoothSlot L w m)) =
      smoothHalfEdgeMap L w hw (L.code.crossing w m) := by
  let D := L.code; let S := smoothSlot L w
  have hS_inv : S (S m) = m := smoothSlot_apply_apply L w m
  rcases smooth_edgePair_partner_cases hw m with hself | ⟨y, hy⟩
  · have hself' : D.edgePair.val (D.crossing w (S m)) = D.crossing w (S (S m)) := by
      rw [hS_inv]; exact D.edgePair.apply_eq_of_apply_eq hself
    rcases slot_mem_zero_or_two_pair L w m with hm0 | hm2
    · have hm0' : S m = 0 ∨ S m = S 0 := hm0.elim (fun h ↦ .inr (congrArg S h))
        fun h ↦ .inl (by rw [h]; exact smoothSlot_apply_apply L w 0)
      rw [(smoothHalfEdgeMap_crossing_of_self hw hself).1 hm0,
        (smoothHalfEdgeMap_crossing_of_self hw hself').1 hm0']
    · have hm2' : S m = 2 ∨ S m = S 2 := hm2.elim (fun h ↦ .inr (congrArg S h))
        fun h ↦ .inl (by rw [h]; exact smoothSlot_apply_apply L w 2)
      rw [(smoothHalfEdgeMap_crossing_of_self hw hself).2 hm2,
        (smoothHalfEdgeMap_crossing_of_self hw hself').2 hm2']
  · have hm : D.edgePair.val (smoothPosEmb D w y) = D.crossing w m :=
      D.edgePair.apply_eq_of_apply_eq hy
    rcases resolveCrossing_edgePair_cases hw y with ⟨y', hy1, _⟩ | ⟨m', y', hm1, hy2, hd'⟩
    · exact absurd (hy1.symm.trans hm) (smoothPosEmb_ne_crossing D w y' m)
    · obtain rfl : m' = m := (D.crossing_eq_crossing_iff.mp (hm1.symm.trans hm)).2
      rw [smoothHalfEdgeMap_crossing_of_partner hw hy,
        smoothHalfEdgeMap_crossing_of_partner hw hy2, ← hd', PDCode.edge_edgePair]

private theorem smoothHalfEdgeMap_edgePair {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) (z : Fin (4 * (n + 1))) :
    smoothHalfEdgeMap L w hw (L.code.edgePair.val z) = smoothHalfEdgeMap L w hw z := by
  let D := L.code
  rcases exists_smoothPosEmb_or_crossing D w z with ⟨y, rfl⟩ | ⟨m, rfl⟩
  · rw [smoothHalfEdgeMap_smoothPosEmb hw y]
    rcases resolveCrossing_edgePair_cases hw y with ⟨y', hy1, hy2⟩ | ⟨m, _, hm1, _, _⟩
    · rw [hy1, smoothHalfEdgeMap_smoothPosEmb hw y', ← hy2, PDCode.edge_edgePair]
    · rw [hm1, smoothHalfEdgeMap_crossing_of_partner hw (D.edgePair.apply_eq_of_apply_eq hm1)]
  · rcases smooth_edgePair_partner_cases hw m with hself | ⟨y, hy⟩
    · rw [hself, smoothHalfEdgeMap_smoothSlot hw m]
    · rw [hy, smoothHalfEdgeMap_smoothPosEmb hw y, smoothHalfEdgeMap_crossing_of_partner hw hy]

private noncomputable def smoothEdgeMapAux {n : ℕ} (L : PlanarLinkDiagram (n + 1))
    (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) :
    DiagramEdge L.code → DiagramEdge (L.code.resolveCrossing w (reducibleSmoothingChoice L w))
  | .inl e₀ => Quotient.lift (smoothHalfEdgeMap L w hw) (fun x y hxy ↦ by
      rcases (L.code.edge_eq_edge_iff x y).mp (Quotient.sound hxy) with rfl | hxy'
      · rfl
      · rw [hxy', smoothHalfEdgeMap_edgePair]) e₀
  | .inr l => .inr ((Fin.castAdd
      (L.code.detachedCircleCount w (reducibleSmoothingChoice L w)) l).cast
      (L.code.resolveCrossing_crossinglessComponentCount w (reducibleSmoothingChoice L w)).symm)

private theorem smoothEdgeMapAux_edgeRegions {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) (e : DiagramEdge L.code) :
    edgeRegionsAux (L.code.resolveCrossing w (reducibleSmoothingChoice L w))
      (smoothReg L w hw) (smoothEdgeMapAux L w hw e) = L.edgeRegions e := by
  let D := L.code; let t := reducibleSmoothingChoice L w
  let D' := D.resolveCrossing w t; let S := smoothSlot L w
  have hreg_cross {m : Fin 4} {y y' : Fin (4 * n)}
      (hy' : D.edgePair.val (D.crossing w (S m)) = smoothPosEmb D w y') :
      L.regionOfLocal (.inl (D.face (smoothPosEmb D w y'))) =
        L.regionOfLocal (.inl (D.face (D.crossing w m))) := by
    have hfp : D.face (D.edgePair.val (D.crossing w (S m))) = D.face (D.crossing w (S m + 3)) := by
      have hm' : S m + 3 + 1 = S m := by
        rcases fin4_cases (S m) with h | h | h | h <;> rw [h] <;> decide
      rw [← D.face_facePerm (D.crossing w (S m + 3)), PDCode.facePerm_apply,
        D.crossingRotation_apply_crossing, hm']
    rw [← hy', hfp, ← PlanarLinkDiagram.cornerRegion_def, ← PlanarLinkDiagram.cornerRegion_def,
      cornerRegion_succ_three_smoothSlot hw m]
  rcases e with e₀ | l
  · obtain ⟨z, rfl⟩ := D.edge_surjective e₀
    change edgeRegionsAux D' (smoothReg L w hw) (smoothHalfEdgeMap L w hw z) = _
    rcases exists_smoothPosEmb_or_crossing D w z with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · rw [smoothHalfEdgeMap_smoothPosEmb hw y, edgeRegionsAux_inl_edge]
      rcases resolveCrossing_edgePair_cases hw y with ⟨y', hy1, hy2⟩ | ⟨m, y', hm1, hy2, hy3⟩
      · dsimp only [smoothReg, D', D, t]
        rw [hy2, smoothFaceMap_face, smoothFaceMap_face, ← hy1,
          PlanarLinkDiagram.edgeRegions_inl_edge]
      · dsimp only [smoothReg, D', D, t]
        rw [hy3, smoothFaceMap_face, smoothFaceMap_face, hreg_cross (y := y) hy2, ← hm1,
          PlanarLinkDiagram.edgeRegions_inl_edge]
    · rcases smooth_edgePair_partner_cases hw m with hself | ⟨y, hy⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, hp0, hp2⟩ := reducible_smoothing_facts hw
        rcases slot_mem_zero_or_two_pair L w m with hm0 | hm2
        · have hd0 : L.code.edgePair.val (L.code.crossing w 0) =
              L.code.crossing w (smoothSlot L w 0) := edgePair_crossing_eq_of_pair hself hm0
          rw [(smoothHalfEdgeMap_crossing_of_self hw hself).1 hm0, edgeRegionsAux_inr]
          dsimp only [smoothReg, smoothDetachedZero, D, t]
          simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Fin.addCases_right, hd0, and_true,
            ↓reduceIte, Bool.false_eq_true]
          exact ((edgeRegions_crossing_of_pair hw).1 ((hp0 m).mp hm0)).symm ▸ Sym2.eq_swap
        · rw [(smoothHalfEdgeMap_crossing_of_self hw hself).2 hm2, edgeRegionsAux_inr]
          dsimp only [smoothReg, smoothDetachedTwo, D, t]
          simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Fin.addCases_right]
          have hno : ¬ ((if D.edgePair.val (D.crossing w 0) = D.crossing w (S 0) then 1 else 0) =
              0 ∧ D.edgePair.val (D.crossing w 0) = D.crossing w (S 0)) := by
            split_ifs with h
            · exact fun hc ↦ absurd hc.1 (by decide)
            · exact fun hc ↦ h hc.2
          rw [ite_eq_right hno, ite_eq_right hno, ite_eq_right Bool.false_ne_true, ite_true]
          exact ((edgeRegions_crossing_of_pair hw).2 ((hp2 m).mp hm2)).symm ▸ Sym2.eq_swap
      · have hm : D.edgePair.val (smoothPosEmb D w y) = D.crossing w m :=
          D.edgePair.apply_eq_of_apply_eq hy
        rcases resolveCrossing_edgePair_cases hw y with ⟨y', hy1, _⟩ | ⟨m', y', hm1, hy2, hy3⟩
        · exact absurd (hy1.symm.trans hm) (smoothPosEmb_ne_crossing D w y' m)
        · obtain rfl : m' = m := (D.crossing_eq_crossing_iff.mp (hm1.symm.trans hm)).2
          rw [smoothHalfEdgeMap_crossing_of_partner hw hy, edgeRegionsAux_inl_edge]
          dsimp only [smoothReg, D', D, t]
          rw [hy3, smoothFaceMap_face, smoothFaceMap_face, hreg_cross (y := y) hy2, ← hm,
            PlanarLinkDiagram.edgeRegions_inl_edge, ← hy, D.edgePair.apply_apply, Sym2.eq_swap]
  · dsimp only [smoothEdgeMapAux]
    rw [edgeRegionsAux_inr, PlanarLinkDiagram.edgeRegions_inr]
    dsimp only [smoothReg, D, t]
    simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Fin.addCases_left]

private theorem smoothEdgeMapAux_surjective {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) :
    Function.Surjective (smoothEdgeMapAux L w hw) := by
  let D := L.code; let t := reducibleSmoothingChoice L w
  let D' := D.resolveCrossing w t; let S := smoothSlot L w
  rintro (e₀' | j)
  · obtain ⟨y, rfl⟩ := D'.edge_surjective e₀'
    exact ⟨.inl (D.edge (smoothPosEmb D w y)), smoothHalfEdgeMap_smoothPosEmb hw y⟩
  · induction hcast : j.cast (D.resolveCrossing_crossinglessComponentCount w t)
        using Fin.addCases with
    | left i =>
      refine ⟨.inr i, congrArg Sum.inr (Fin.ext ?_)⟩
      have hval := congrArg Fin.val hcast
      simpa [smoothEdgeMapAux] using hval.symm
    | right k =>
      have hk := k.isLt.trans_eq (detachedCircleCount_reducible_eq hw)
      by_cases hk0 : (k : ℕ) = 0 ∧ D.edgePair.val (D.crossing w 0) = D.crossing w (S 0)
      · refine ⟨.inl (D.edge (D.crossing w 0)), ?_⟩
        change smoothHalfEdgeMap L w hw (D.crossing w 0) = .inr j
        rw [(smoothHalfEdgeMap_crossing_of_self hw hk0.2).1 (.inl rfl)]
        refine congrArg Sum.inr (Fin.ext ?_)
        have hval := congrArg Fin.val hcast
        simpa [smoothDetachedZero, hk0.1] using hval.symm
      · have hd2 : D.edgePair.val (D.crossing w 2) = D.crossing w (S 2) := by
          by_contra hno2; by_cases hc0 : D.edgePair.val (D.crossing w 0) = D.crossing w (S 0)
          · rw [ite_eq_left hc0, ite_eq_right hno2] at hk; exact hk0 ⟨by omega, hc0⟩
          · rw [ite_eq_right hc0, ite_eq_right hno2] at hk; omega
        refine ⟨.inl (D.edge (D.crossing w 2)), ?_⟩
        change smoothHalfEdgeMap L w hw (D.crossing w 2) = .inr j
        rw [(smoothHalfEdgeMap_crossing_of_self hw hd2).2 (.inl rfl)]
        refine congrArg Sum.inr (Fin.ext ?_)
        have hval : j.val = D.crossinglessComponentCount + k.val := by
          simpa using congrArg Fin.val hcast
        rw [ite_eq_left hd2] at hk
        dsimp only [smoothDetachedTwo, D, S] at hval ⊢
        simp only [Fin.val_cast, Fin.val_natAdd]
        by_cases hc0 : L.code.edgePair.val (L.code.crossing w 0) =
            L.code.crossing w (smoothSlot L w 0)
        · have hk_ne : (k : ℕ) ≠ 0 := fun h ↦ hk0 ⟨h, hc0⟩
          rw [ite_eq_left hc0] at hk ⊢; omega
        · rw [ite_eq_right hc0] at hk ⊢; omega

theorem smoothReg_injective {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) :
    ∀ x y : LocalFace (L.code.resolveCrossing w (reducibleSmoothingChoice L w)),
      localFaceComponent _ x = localFaceComponent _ y →
        smoothReg L w hw x = smoothReg L w hw y → x = y := by
  intro x y hcomp hreg
  let D := L.code; let t := reducibleSmoothingChoice L w; let D' := D.resolveCrossing w t
  let s₀ := doubleCornerSlot L w; let a := D.crossing w s₀; let b := D.crossing w (s₀ + 2)
  let c := D.crossing w (s₀ + 1); let d := D.crossing w (s₀ + 3)
  let ρ' : Perm (Fin (4 * (n + 1))) := D.crossingRotation * Equiv.swap a b
  let H' := Subgroup.closure ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1)))))
  let τ : Perm (Fin (4 * (n + 1))) := D.facePerm * Equiv.swap a b
  have hρ := ρ'_crossing_eq hw; have hH' := smooth_H'_facts hw
  rcases x with f₁ | ⟨j₁, s₁⟩ <;> rcases y with f₂ | ⟨j₂, s₂⟩
  · congr 1
    obtain ⟨y₁, rfl⟩ := D'.face_surjective f₁; obtain ⟨y₂, rfl⟩ := D'.face_surjective f₂
    dsimp only [D', D, t] at hcomp
    rw [localFaceComponent_inl_face, localFaceComponent_inl_face, Sum.inl.injEq, Quotient.eq,
      ← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
      PDCode.toPermutationTriple_σ1] at hcomp
    have hH'_orb : Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1))))
        (smoothPosEmb D w y₁) = Quotient.mk _ (smoothPosEmb D w y₂) :=
      (smoothPosEmb_orbit_iff hw hρ.2 hρ.1 y₁ y₂).mp (Quotient.sound hcomp)
    have hD_comp : localFaceComponent D (.inl (D.face (smoothPosEmb D w y₁))) =
        localFaceComponent D (.inl (D.face (smoothPosEmb D w y₂))) := by
      simp only [localFaceComponent_inl_face, Sum.inl.injEq]
      obtain ⟨⟨u, hu⟩, huy⟩ := Quotient.exact hH'_orb
      have hinv : ∀ u ∈ H', ∀ z : Fin (4 * (n + 1)),
          (Quotient.mk (MulAction.orbitRel D.toPermutationTriple.monodromyGroup
            (Fin (4 * (n + 1)))) (u z)) = Quotient.mk _ z := by
        intro u hu; induction hu using Subgroup.closure_induction with
        | mem v hv =>
          intro z; rcases hv with rfl | rfl
          · by_cases hza : z = a
            · subst hza; rw [hρ.1 s₀]
              exact (mk_crossing_eq_of_mem_orbit D _).trans (mk_crossing_eq_of_mem_orbit D _).symm
            by_cases hzb : z = b
            · subst hzb; rw [hρ.1 (s₀ + 2)]
              exact (mk_crossing_eq_of_mem_orbit D _).trans (mk_crossing_eq_of_mem_orbit D _).symm
            · rw [show ρ' z = D.crossingRotation z by
                simp [ρ', Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]]
              exact Quotient.sound ⟨⟨D.crossingRotation, D.crossingRotation_mem_monodromyGroup⟩,
                rfl⟩
          · exact Quotient.sound ⟨⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩, rfl⟩
        | one => exact fun _ ↦ rfl
        | mul a b _ _ iha ihb => exact fun z ↦ (iha (b z)).trans (ihb z)
        | inv a _ iha => exact fun z ↦ (iha (a⁻¹ z)).symm.trans (by simp)
      change u (smoothPosEmb D w y₂) = smoothPosEmb D w y₁ at huy
      rw [← huy]; exact hinv u hu (smoothPosEmb D w y₂)
    have hface_eq : D.face (smoothPosEmb D w y₁) = D.face (smoothPosEmb D w y₂) := by
      dsimp only [smoothReg, D', D, t] at hreg; rw [smoothFaceMap_face, smoothFaceMap_face] at hreg
      exact Sum.inl.inj (L.injective_on_component _ _ hD_comp hreg)
    have hτ_same : τ.SameCycle (smoothPosEmb D w y₁) (smoothPosEmb D w y₂) := by
      by_cases ha : D.face (smoothPosEmb D w y₁) = D.face a
      · have hsplit (z : Fin (4 * (n + 1))) (hz : D.face z = D.face a) :
            τ.SameCycle z a ∨ τ.SameCycle z b := by
          obtain ⟨k, hk⟩ := (D.face_eq_face_iff.mp hz).exists_nat_pow_eq
          let P := fun k : ℕ ↦ (D.facePerm ^ k) z = a ∨ (D.facePerm ^ k) z = b
          have hP : ∃ k, P k := ⟨k, .inl hk⟩
          classical
          let k₀ := Nat.find hP
          have hlt (j : ℕ) (hj : j < k₀) : (D.facePerm ^ j) z ≠ a ∧ (D.facePerm ^ j) z ≠ b := by
            simpa [P, not_or] using Nat.find_min hP hj
          have hpow (j : ℕ) (hj : j ≤ k₀) : (τ ^ j) z = (D.facePerm ^ j) z := by
            induction j with
            | zero => rfl
            | succ j ih =>
              rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih (Nat.le_of_succ_le hj)]
              obtain ⟨hna, hnb⟩ := hlt j hj
              simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hna hnb]
          rcases Nat.find_spec hP with ha' | hb'
          · exact .inl ⟨k₀, by rw [zpow_natCast, hpow k₀ le_rfl, ha']⟩
          · exact .inr ⟨k₀, by rw [zpow_natCast, hpow k₀ le_rfl, hb']⟩
        have hτ_mem : τ ∈ H' := by
          rw [show τ = D.edgePair.val * ρ' by rw [← mul_assoc, ← PDCode.facePerm_def]]
          exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
        have hτ_a : a ∈ MulAction.orbit H' d := by
          have h1 : τ a = D.edgePair.val d := by
            have hρ_a := (hρ.1 s₀).trans (congrArg _ (reducible_smoothing_facts hw).2.2.2.2.2.1)
            rw [show τ = D.edgePair.val * ρ' by rw [← mul_assoc, ← PDCode.facePerm_def],
              Perm.mul_apply, hρ_a]
          exact MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp ⟨⟨τ, hτ_mem⟩, rfl⟩)
            ⟨⟨D.edgePair.val, Subgroup.subset_closure (by simp)⟩, h1.symm⟩
        have hτ_b : b ∈ MulAction.orbit H' c := by
          have h1 : τ b = D.edgePair.val c := by
            have hρ_b :=
              (hρ.1 (s₀ + 2)).trans (congrArg _ (reducible_smoothing_facts hw).2.2.2.2.2.2.2.1)
            rw [show τ = D.edgePair.val * ρ' by rw [← mul_assoc, ← PDCode.facePerm_def],
              Perm.mul_apply, hρ_b]
          exact MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp ⟨⟨τ, hτ_mem⟩, rfl⟩)
            ⟨⟨D.edgePair.val, Subgroup.subset_closure (by simp)⟩, h1.symm⟩
        have hmem_of_τ {u v : Fin (4 * (n + 1))} (h : τ.SameCycle u v) :
            v ∈ MulAction.orbit H' u := let ⟨m, hm⟩ := h; ⟨⟨τ ^ m, zpow_mem hτ_mem m⟩, hm⟩
        rcases hsplit (smoothPosEmb D w y₁) ha with h1a | h1b <;>
        rcases hsplit (smoothPosEmb D w y₂) (hface_eq.symm.trans ha) with h2a | h2b
        · exact h1a.trans h2a.symm
        · exfalso
          have hc_orb := MulAction.mem_orbit_trans
            (MulAction.mem_orbit_symm.mp (hmem_of_τ h2b)) hτ_b
          have hd_orb := MulAction.mem_orbit_trans
            (MulAction.mem_orbit_symm.mp (hmem_of_τ h1a)) hτ_a
          exact hH'.1 (MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp hd_orb)
            (MulAction.mem_orbit_trans (Quotient.exact hH'_orb) hc_orb))
        · exfalso
          have hc_orb := MulAction.mem_orbit_trans
            (MulAction.mem_orbit_symm.mp (hmem_of_τ h1b)) hτ_b
          have hd_orb := MulAction.mem_orbit_trans
            (MulAction.mem_orbit_symm.mp (hmem_of_τ h2a)) hτ_a
          exact hH'.1 (MulAction.mem_orbit_trans (MulAction.mem_orbit_symm.mp hd_orb)
            (MulAction.mem_orbit_trans (Quotient.exact hH'_orb.symm) hc_orb))
        · exact h1b.trans h2b.symm
      · have hface_ab : D.face a = D.face b := (L.cornerRegion_eq_iff_face_eq).mp
          ((reducible_smoothing_facts hw).1.trans (reducible_smoothing_facts hw).2.1.symm)
        have hb : D.face (smoothPosEmb D w y₁) ≠ D.face b := hface_ab ▸ ha
        obtain ⟨m, hm⟩ := (D.face_eq_face_iff.mp hface_eq).exists_nat_pow_eq
        have hpow (m : ℕ) : (τ ^ m) (smoothPosEmb D w y₁) =
            (D.facePerm ^ m) (smoothPosEmb D w y₁) := by
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
            have hfm : D.face ((D.facePerm ^ m) (smoothPosEmb D w y₁)) =
                D.face (smoothPosEmb D w y₁) :=
              D.face_eq_face_iff.mpr (SameCycle.symm ⟨m, by simp⟩)
            have hna : (D.facePerm ^ m) (smoothPosEmb D w y₁) ≠ a :=
              fun h ↦ ha (hfm.symm.trans (congrArg _ h))
            have hnb : (D.facePerm ^ m) (smoothPosEmb D w y₁) ≠ b :=
              fun h ↦ hb (hfm.symm.trans (congrArg _ h))
            simp [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hna hnb]
        exact ⟨m, by rw [zpow_natCast, hpow m, hm]⟩
    exact D'.face_eq_face_iff.mpr ((smooth_τ_sameCycle_iff hw y₁ y₂).mpr hτ_same)
  · simp only [localFaceComponent_inr] at hcomp; exact absurd hcomp Sum.inl_ne_inr
  · simp only [localFaceComponent_inr] at hcomp; exact absurd hcomp Sum.inr_ne_inl
  · simp only [localFaceComponent_inr, Sum.inr.injEq] at hcomp; subst hcomp
    congr 2; dsimp only [smoothReg] at hreg
    generalize j₁.cast (L.code.resolveCrossing_crossinglessComponentCount w
      (reducibleSmoothingChoice L w)) = j₁' at hreg
    induction j₁' using Fin.addCases with
    | left i =>
      rw [Fin.addCases_left, Fin.addCases_left] at hreg
      exact (Prod.ext_iff.mp (Sum.inr.inj
        (L.injective_on_component (.inr (i, s₁)) (.inr (i, s₂)) rfl hreg))).2
    | right k =>
      rw [Fin.addCases_right, Fin.addCases_right] at hreg
      obtain ⟨_, _, hnd1, hnd3, _⟩ := reducible_smoothing_facts hw
      cases s₁ <;> cases s₂
      · rfl
      · simp only [Bool.false_eq_true, ↓reduceIte] at hreg
        split_ifs at hreg <;> [exact absurd hreg hnd3; exact absurd hreg hnd1]
      · simp only [Bool.false_eq_true, ↓reduceIte] at hreg
        split_ifs at hreg <;> [exact absurd hreg.symm hnd3; exact absurd hreg.symm hnd1]
      · rfl

theorem smoothReg_isTree {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) :
    (regionComponentGraphAux (L.code.resolveCrossing w (reducibleSmoothingChoice L w))
      L.Region (smoothReg L w hw)).IsTree := by
  let D := L.code; let t := reducibleSmoothingChoice L w; let D' := D.resolveCrossing w t
  let reg := smoothReg L w hw; have hρ := ρ'_crossing_eq hw; have hH' := smooth_H'_facts hw
  let G' := regionComponentGraphAux D' L.Region reg
  change G'.IsTree; rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨?_, ?_⟩
  · have hcomp_reach : ∀ u : DiagramComponent D' ⊕ L.Region, ∃ r, G'.Reachable u (.inr r)
      | .inl (.inl o') => by
        obtain ⟨y, rfl⟩ := Quotient.mk_surjective o'
        exact ⟨reg (.inl (D'.face y)),
          SimpleGraph.Adj.reachable ⟨.inl (D'.face y), localFaceComponent_inl_face D' y, rfl⟩⟩
      | .inl (.inr j) =>
        ⟨reg (.inr (j, false)), SimpleGraph.Adj.reachable ⟨.inr (j, false), rfl, rfl⟩⟩
      | .inr r => ⟨r, .refl _⟩
    have hedge_reach (e' : DiagramEdge D') (r₁ r₂ : L.Region)
        (he' : edgeRegionsAux D' reg e' = s(r₁, r₂)) : G'.Reachable (.inr r₁) (.inr r₂) := by
      rcases e' with e₀' | j
      · obtain ⟨y, rfl⟩ := D'.edge_surjective e₀'
        rw [edgeRegionsAux_inl_edge, Sym2.eq_iff] at he'
        have h1 : G'.Adj (.inl (.inl (Quotient.mk _ y))) (.inr (reg (.inl (D'.face y)))) :=
          ⟨.inl (D'.face y), localFaceComponent_inl_face D' y, rfl⟩
        have h2 : G'.Adj (.inl (.inl (Quotient.mk _ y)))
            (.inr (reg (.inl (D'.face (D'.edgePair.val y))))) :=
          ⟨.inl (D'.face (D'.edgePair.val y)), by
            rw [localFaceComponent_inl_face]
            exact congrArg Sum.inl (Quotient.sound
              ⟨⟨D'.edgePair.val, D'.edgePair_mem_monodromyGroup⟩, rfl⟩), rfl⟩
        rcases he' with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact (ha ▸ h1.symm).reachable.trans (hb ▸ h2).reachable
        · exact (hb ▸ h2.symm).reachable.trans (ha ▸ h1).reachable
      · rw [edgeRegionsAux_inr, Sym2.eq_iff] at he'
        have h1 : G'.Adj (.inl (.inr j)) (.inr (reg (.inr (j, false)))) :=
          ⟨.inr (j, false), rfl, rfl⟩
        have h2 : G'.Adj (.inl (.inr j)) (.inr (reg (.inr (j, true)))) :=
          ⟨.inr (j, true), rfl, rfl⟩
        rcases he' with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact (ha ▸ h1.symm).reachable.trans (hb ▸ h2).reachable
        · exact (hb ▸ h2.symm).reachable.trans (ha ▸ h1).reachable
    have hreg_reach (r₁ r₂ : L.Region) : G'.Reachable (.inr r₁) (.inr r₂) := by
      obtain ⟨w'⟩ := L.dualGraph_connected r₁ r₂
      induction w' with
      | nil => exact .refl _
      | @cons u v _ hadj _ ih =>
        obtain ⟨e, he⟩ := hadj
        exact (hedge_reach _ u v ((smoothEdgeMapAux_edgeRegions hw e).trans he)).trans ih
    have : Nonempty (DiagramComponent D' ⊕ L.Region) := ⟨.inr (L.cornerRegion w 0)⟩
    refine ⟨fun u v ↦ ?_⟩
    obtain ⟨ru, hu⟩ := hcomp_reach u; obtain ⟨rv, hv⟩ := hcomp_reach v
    exact hu.trans ((hreg_reach ru rv).trans hv.symm)
  · have hE := card_regionComponentGraphAux_edgeSet D' reg (smoothReg_injective hw)
    change Nat.card G'.edgeSet = D'.faceCount + 2 * D'.crossinglessComponentCount at hE
    have hfc' := (D'.isPlanar_iff_faceCount_eq).mp
      (PDCode.IsPlanar.resolveCrossing D w t L.isPlanar)
    have hQ := Nat.card_congr (smoothSubgroupQuotientEquiv hw hρ.2 hρ.1)
    rw [Nat.card_sum, Nat.card_fin, ← D'.toPermutationTriple_σ0, ← D'.toPermutationTriple_σ1,
      PermutationTriple.closure_pair_eq_monodromyGroup] at hQ
    let s₀ := doubleCornerSlot L w
    let ρ' := D.crossingRotation * Equiv.swap (D.crossing w s₀) (D.crossing w (s₀ + 2))
    have hH'_eq : Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure
        ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1)))))) (Fin (4 * (n + 1)))) =
        Nat.card D.toPermutationTriple.MonodromyOrbit + 1 := hH'.2
    change Nat.card D'.toPermutationTriple.MonodromyOrbit + D.detachedCircleCount w t =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure
        ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1)))))) (Fin (4 * (n + 1)))) at hQ
    rw [hH'_eq] at hQ
    have hR := L.card_region
    change Fintype.card L.Region = n + 1 + Nat.card D.toPermutationTriple.MonodromyOrbit +
      D.crossinglessComponentCount + 1 at hR
    have hV : Nat.card (DiagramComponent D' ⊕ L.Region) =
        Nat.card D'.toPermutationTriple.MonodromyOrbit + D'.crossinglessComponentCount +
          Fintype.card L.Region := by
      rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card (α := L.Region),
        add_assoc]
    have hcc' : D'.crossinglessComponentCount =
        D.crossinglessComponentCount + D.detachedCircleCount w t :=
      D.resolveCrossing_crossinglessComponentCount w t
    change Nat.card G'.edgeSet + 1 = Nat.card (DiagramComponent D' ⊕ L.Region); omega

/-- Smooth a reducible crossing `w` of `L : PlanarLinkDiagram (n + 1)` along its double-region
smoothing `reducibleSmoothingChoice L w`, preserving `L.Region`. -/
@[expose] noncomputable def smoothReducibleCrossing {n : ℕ} (L : PlanarLinkDiagram (n + 1))
    (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) : PlanarLinkDiagram n where
  code := L.code.resolveCrossing w (reducibleSmoothingChoice L w)
  isPlanar := PDCode.IsPlanar.resolveCrossing L.code w (reducibleSmoothingChoice L w) L.isPlanar
  Region := L.Region
  regionOfLocal := smoothReg L w hw
  injective_on_component := smoothReg_injective hw
  isTree_regionComponentGraph := smoothReg_isTree hw

@[simp]
theorem smoothReducibleCrossing_code {n : ℕ} (L : PlanarLinkDiagram (n + 1))
    (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) :
    (smoothReducibleCrossing L w hw).code =
      L.code.resolveCrossing w (reducibleSmoothingChoice L w) := rfl

@[simp]
theorem smoothReducibleCrossing_region {n : ℕ} (L : PlanarLinkDiagram (n + 1))
    (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) :
    (smoothReducibleCrossing L w hw).Region = L.Region := rfl

theorem smoothReducibleCrossing_cornerRegion {n : ℕ} (L : PlanarLinkDiagram (n + 1))
    (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) (i : Fin n) (s : Fin 4) :
    (smoothReducibleCrossing L w hw).cornerRegion i s = L.cornerRegion (w.succAbove i) s := by
  change smoothFaceMap L w hw ((L.code.resolveCrossing w (reducibleSmoothingChoice L w)).face
    ((L.code.resolveCrossing w (reducibleSmoothingChoice L w)).crossing i s)) = _
  rw [PDCode.crossing_resolveCrossing, smoothFaceMap_face, smoothPosEmb_crossingSlotEquiv,
    PlanarLinkDiagram.cornerRegion_def]

theorem smoothReducibleCrossing_isReducibleCrossing_iff {n : ℕ}
    (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w)
    (i : Fin n) :
    (smoothReducibleCrossing L w hw).IsReducibleCrossing i ↔
      L.IsReducibleCrossing (w.succAbove i) := by
  rw [PlanarLinkDiagram.isReducibleCrossing_iff_cornerRegion,
    PlanarLinkDiagram.isReducibleCrossing_iff_cornerRegion]
  simp only [smoothReducibleCrossing_cornerRegion]
  exact Iff.rfl

theorem smoothReducibleCrossing_doubleRegion {n : ℕ}
    (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w)
    (i : Fin n) :
    (smoothReducibleCrossing L w hw).doubleRegion i = L.doubleRegion (w.succAbove i) := by
  rw [PlanarLinkDiagram.doubleRegion_def, PlanarLinkDiagram.doubleRegion_def]
  have hc (s : Fin 4) := smoothReducibleCrossing_cornerRegion L w hw i s
  by_cases h : L.cornerRegion (w.succAbove i) 0 = L.cornerRegion (w.succAbove i) 2
  · rw [ite_eq_left ((hc 0).trans (h.trans (hc 2).symm)), ite_eq_left h, hc]
  · rw [ite_eq_right fun h' ↦ h ((hc 0).symm.trans (h'.trans (hc 2))), ite_eq_right h, hc]

/-- Canonical edge map from `L` to `smoothReducibleCrossing L w hw`, sending surviving crossing arcs
along `smoothPosEmb`, pairing smoothed slots at `w`, and mapping detached circles to their new
crossingless loop indices, under standard Lean axioms. -/
noncomputable def smoothEdgeMap {n : ℕ} (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1))
    (hw : L.IsReducibleCrossing w) :
    DiagramEdge L.code → DiagramEdge (smoothReducibleCrossing L w hw).code :=
  smoothEdgeMapAux L w hw

/-- `smoothEdgeMap` is surjective onto the edges of `smoothReducibleCrossing L w hw`. -/
theorem smoothEdgeMap_surjective {n : ℕ} (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1))
    (hw : L.IsReducibleCrossing w) :
    Function.Surjective (smoothEdgeMap L w hw) :=
  smoothEdgeMapAux_surjective hw

/-- `smoothEdgeMap` preserves the unordered pair of boundary regions of every edge. -/
theorem smoothEdgeMap_edgeRegions {n : ℕ} (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1))
    (hw : L.IsReducibleCrossing w) (e : DiagramEdge L.code) :
    (smoothReducibleCrossing L w hw).edgeRegions (smoothEdgeMap L w hw e) = L.edgeRegions e := by
  have h := smoothEdgeMapAux_edgeRegions hw e
  change (smoothReducibleCrossing L w hw).edgeRegions (smoothEdgeMapAux L w hw e) = _
  rcases hmap : smoothEdgeMapAux L w hw e with e₀' | j <;> rw [hmap] at h
  · obtain ⟨y, rfl⟩ := (L.code.resolveCrossing w _).edge_surjective e₀'
    exact (PlanarLinkDiagram.edgeRegions_inl_edge (smoothReducibleCrossing L w hw) y).trans
      ((edgeRegionsAux_inl_edge _ _ y).symm.trans h)
  · exact (PlanarLinkDiagram.edgeRegions_inr (smoothReducibleCrossing L w hw) j).trans h

theorem smoothEdgeMap_inl_crossing_succAbove {n : ℕ} (L : PlanarLinkDiagram (n + 1))
    (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) (i : Fin n) (s : Fin 4) :
    smoothEdgeMap L w hw (.inl (L.code.edge (L.code.crossing (w.succAbove i) s))) =
      .inl ((smoothReducibleCrossing L w hw).code.edge
        ((smoothReducibleCrossing L w hw).code.crossing i s)) := by
  change smoothHalfEdgeMap L w hw (L.code.crossing (w.succAbove i) s) = _
  rw [← smoothPosEmb_crossingSlotEquiv, smoothHalfEdgeMap_smoothPosEmb hw,
    ← PDCode.crossing_resolveCrossing]
  rfl

private theorem smoothEdgeMap_eq_iff {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {w : Fin (n + 1)} (hw : L.IsReducibleCrossing w) (e₁ e₂ : DiagramEdge L.code) :
    smoothEdgeMap L w hw e₁ = smoothEdgeMap L w hw e₂ ↔
      e₁ = e₂ ∨ ∃ m : Fin 4,
        e₁ = .inl (L.code.edge (L.code.crossing w m)) ∧
        e₂ = .inl (L.code.edge (L.code.crossing w (smoothSlot L w m))) := by
  let D := L.code; let S := smoothSlot L w; let c := D.crossinglessComponentCount
  let D' := (smoothReducibleCrossing L w hw).code
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hclass (e : DiagramEdge D) :
        (∃ y, e = .inl (D.edge (smoothPosEmb D w y)) ∧ smoothEdgeMap L w hw e = .inl (D'.edge y)) ∨
        (∃ l : Fin c, e = .inr l ∧ ∃ j, smoothEdgeMap L w hw e = .inr j ∧ j.val = l.val) ∨
        (D.edgePair.val (D.crossing w 0) = D.crossing w (S 0) ∧
          e = .inl (D.edge (D.crossing w 0)) ∧
          ∃ j, smoothEdgeMap L w hw e = .inr j ∧ j.val = c) ∨
        (D.edgePair.val (D.crossing w 2) = D.crossing w (S 2) ∧
          e = .inl (D.edge (D.crossing w 2)) ∧
          ∃ j, smoothEdgeMap L w hw e = .inr j ∧
            j.val = c + if D.edgePair.val (D.crossing w 0) = D.crossing w (S 0) then 1 else 0) := by
      rcases e with e₀ | l
      · obtain ⟨z, rfl⟩ := D.edge_surjective e₀
        rcases exists_smoothPosEmb_or_crossing D w z with ⟨y, rfl⟩ | ⟨m, rfl⟩
        · exact .inl ⟨y, rfl, smoothHalfEdgeMap_smoothPosEmb hw y⟩
        · rcases smooth_edgePair_partner_cases hw m with hself | ⟨y, hy⟩
          · rcases slot_mem_zero_or_two_pair L w m with hm0 | hm2
            · have hd0 := edgePair_crossing_eq_of_pair hself hm0
              have hedge : D.edge (D.crossing w m) = D.edge (D.crossing w 0) := by
                rcases hm0 with rfl | rfl <;> [rfl; rw [← hd0, PDCode.edge_edgePair]]
              have hf : smoothEdgeMap L w hw (.inl (D.edge (D.crossing w m))) =
                  .inr (smoothDetachedZero hw hd0) :=
                (congrArg (fun u ↦ smoothEdgeMap L w hw (.inl u)) hedge).trans
                  ((smoothHalfEdgeMap_crossing_of_self hw hd0).1 (.inl rfl))
              exact .inr (.inr (.inl ⟨hd0, congrArg Sum.inl hedge, smoothDetachedZero hw hd0,
                hf, by simp [smoothDetachedZero, c, D]⟩))
            · have hd2 := edgePair_crossing_eq_of_pair hself hm2
              have hedge : D.edge (D.crossing w m) = D.edge (D.crossing w 2) := by
                rcases hm2 with rfl | rfl <;> [rfl; rw [← hd2, PDCode.edge_edgePair]]
              have hf : smoothEdgeMap L w hw (.inl (D.edge (D.crossing w m))) =
                  .inr (smoothDetachedTwo hw hd2) :=
                (congrArg (fun u ↦ smoothEdgeMap L w hw (.inl u)) hedge).trans
                  ((smoothHalfEdgeMap_crossing_of_self hw hd2).2 (.inl rfl))
              exact .inr (.inr (.inr ⟨hd2, congrArg Sum.inl hedge, smoothDetachedTwo hw hd2,
                hf, by simp [smoothDetachedTwo, c, D, S]⟩))
          · have hedge : D.edge (D.crossing w m) = D.edge (smoothPosEmb D w y) := by
              rw [← hy, PDCode.edge_edgePair]
            exact .inl ⟨y, congrArg Sum.inl hedge, smoothHalfEdgeMap_crossing_of_partner hw hy⟩
      · let j := (Fin.castAdd (D.detachedCircleCount w (reducibleSmoothingChoice L w)) l).cast
          (D.resolveCrossing_crossinglessComponentCount w (reducibleSmoothingChoice L w)).symm
        exact .inr (.inl ⟨l, rfl, j, rfl, by simp [j]⟩)
    rcases hclass e₁ with ⟨y₁, rfl, hf₁⟩ | h₁ <;> rcases hclass e₂ with ⟨y₂, rfl, hf₂⟩ | h₂
    · rw [hf₁, hf₂, Sum.inl.injEq, D'.edge_eq_edge_iff] at heq
      rcases heq with rfl | hpair
      · exact .inl rfl
      · have hp' : D'.edgePair.val y₁ = y₂ := by
          have := congrArg D'.edgePair.val hpair; rwa [D'.edgePair.apply_apply] at this
        rcases resolveCrossing_edgePair_cases hw y₁ with ⟨y', hy1, hy2⟩ | ⟨m, y', hm1, hy2, hy3⟩
        · obtain rfl : y₂ = y' := hp'.symm.trans hy2
          exact .inl (congrArg Sum.inl (by rw [← hy1, PDCode.edge_edgePair]))
        · obtain rfl : y₂ = y' := hp'.symm.trans hy3
          exact .inr ⟨m, congrArg Sum.inl (by rw [← hm1, PDCode.edge_edgePair]),
            congrArg Sum.inl (by rw [← hy2, PDCode.edge_edgePair])⟩
    · rcases h₂ with ⟨_, _, _, hf₂, _⟩ | ⟨_, _, _, hf₂, _⟩ | ⟨_, _, _, hf₂, _⟩ <;>
        exact absurd (hf₁.symm.trans (heq.trans hf₂)) Sum.inl_ne_inr
    · rcases h₁ with ⟨_, _, _, hf₁, _⟩ | ⟨_, _, _, hf₁, _⟩ | ⟨_, _, _, hf₁, _⟩ <;>
        exact absurd (hf₁.symm.trans (heq.trans hf₂)) Sum.inr_ne_inl
    · rcases h₁ with ⟨l₁, rfl, j₁, hf₁, hj₁⟩ | ⟨hd0, rfl, j₁, hf₁, hj₁⟩ |
          ⟨hd2, rfl, j₁, hf₁, hj₁⟩ <;>
        rcases h₂ with ⟨l₂, rfl, j₂, hf₂, hj₂⟩ | ⟨hd0', rfl, j₂, hf₂, hj₂⟩ |
          ⟨hd2', rfl, j₂, hf₂, hj₂⟩
      all_goals
        have hj : j₁.val = j₂.val :=
          congrArg Fin.val (Sum.inr.inj (hf₁.symm.trans (heq.trans hf₂)))
      · exact .inl (congrArg Sum.inr (Fin.ext (hj₁.symm.trans (hj.trans hj₂))))
      · have := l₁.isLt; omega
      · have := l₁.isLt; omega
      · have := l₂.isLt; omega
      · exact .inl rfl
      · rw [ite_eq_left hd0] at hj₂; omega
      · have := l₂.isLt; omega
      · rw [ite_eq_left hd0'] at hj₁; omega
      · exact .inl rfl
  · rintro (rfl | ⟨m, rfl, rfl⟩)
    · rfl
    · exact (smoothHalfEdgeMap_smoothSlot hw m).symm

/-- `smoothEdgeMap` preserves and reflects reachability in `reducedEdgeGraph`. -/
theorem smoothEdgeMap_reachable_iff {n : ℕ} (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1))
    (hw : L.IsReducibleCrossing w) (e₁ e₂ : DiagramEdge L.code) :
    L.reducedEdgeGraph.Reachable e₁ e₂ ↔
      (smoothReducibleCrossing L w hw).reducedEdgeGraph.Reachable
        (smoothEdgeMap L w hw e₁) (smoothEdgeMap L w hw e₂) := by
  let L' := smoothReducibleCrossing L w hw
  have hslot (i : Fin n) (s : Fin 4) : smoothSlot L' i s = smoothSlot L (w.succAbove i) s := by
    dsimp only [L']
    rw [smoothSlot_eq_decide, smoothSlot_eq_decide, smoothReducibleCrossing_cornerRegion,
      smoothReducibleCrossing_cornerRegion]; rfl
  have hfib {a b : DiagramEdge L.code} (hab : smoothEdgeMap L w hw a = smoothEdgeMap L w hw b) :
      L.reducedEdgeGraph.Reachable a b := by
    rcases (smoothEdgeMap_eq_iff hw a b).mp hab with rfl | ⟨m, rfl, rfl⟩
    · exact .refl _
    · by_cases hne : (Sum.inl (L.code.edge (L.code.crossing w m)) : DiagramEdge L.code) =
          .inl (L.code.edge (L.code.crossing w (smoothSlot L w m)))
      · exact hne ▸ .refl _
      · exact SimpleGraph.Adj.reachable ⟨hne, w, m, _, rfl, rfl, .inr rfl⟩
  refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨p⟩ ↦ ?_⟩
  · have hwalk₁ : ∀ {a c : DiagramEdge L.code} (q : L.reducedEdgeGraph.Walk a c),
        L'.reducedEdgeGraph.Reachable (smoothEdgeMap L w hw a) (smoothEdgeMap L w hw c) := by
      intro a c q
      induction q with
      | nil => exact .refl _
      | @cons a b c hadj _ ih =>
        refine (?_ : L'.reducedEdgeGraph.Reachable
          (smoothEdgeMap L w hw a) (smoothEdgeMap L w hw b)).trans ih
        obtain ⟨_, v, s₁, s₂, rfl, rfl, hor⟩ := hadj
        by_cases hvw : v = w
        · cases hvw
          have hs : s₂ = smoothSlot L w s₁ := hor.resolve_left fun hirr ↦ hirr hw
          rw [hs, show smoothEdgeMap L w hw
              (.inl (L.code.edge (L.code.crossing w (smoothSlot L w s₁)))) =
            smoothEdgeMap L w hw (.inl (L.code.edge (L.code.crossing w s₁))) from
            smoothHalfEdgeMap_smoothSlot hw s₁]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hvw
          rw [smoothEdgeMap_inl_crossing_succAbove, smoothEdgeMap_inl_crossing_succAbove]
          by_cases hfeq : (Sum.inl (L'.code.edge (L'.code.crossing i s₁)) : DiagramEdge L'.code) =
              .inl (L'.code.edge (L'.code.crossing i s₂))
          · exact hfeq ▸ .refl _
          · exact SimpleGraph.Adj.reachable ⟨hfeq, i, s₁, s₂, rfl, rfl, hor.imp
              (fun hi hred ↦ hi
                ((smoothReducibleCrossing_isReducibleCrossing_iff L w hw i).mp hred))
              fun hs ↦ hs.trans (hslot i s₁).symm⟩
    exact hwalk₁ p
  · have hwalk₂ : ∀ {u v : DiagramEdge L'.code} (q : L'.reducedEdgeGraph.Walk u v)
        (a b : DiagramEdge L.code),
        smoothEdgeMap L w hw a = u → smoothEdgeMap L w hw b = v →
        L.reducedEdgeGraph.Reachable a b := by
      intro u v q
      induction q with
      | nil => intro a b ha hb; exact hfib (ha.trans hb.symm)
      | @cons u x v hadj q ih =>
        intro a b ha hb
        obtain ⟨hne', i, s₁, s₂, rfl, rfl, hor⟩ := hadj
        let a₁ : DiagramEdge L.code := .inl (L.code.edge (L.code.crossing (w.succAbove i) s₁))
        let a₂ : DiagramEdge L.code := .inl (L.code.edge (L.code.crossing (w.succAbove i) s₂))
        have hf₁ : smoothEdgeMap L w hw a₁ = .inl (L'.code.edge (L'.code.crossing i s₁)) :=
          smoothEdgeMap_inl_crossing_succAbove L w hw i s₁
        have hf₂ : smoothEdgeMap L w hw a₂ = .inl (L'.code.edge (L'.code.crossing i s₂)) :=
          smoothEdgeMap_inl_crossing_succAbove L w hw i s₂
        have hne_a : a₁ ≠ a₂ := fun heq ↦ hne' (hf₁.symm.trans ((congrArg _ heq).trans hf₂))
        have hadj_a : L.reducedEdgeGraph.Adj a₁ a₂ := ⟨hne_a, w.succAbove i, s₁, s₂, rfl, rfl,
          hor.imp (fun hi hred ↦ hi
            ((smoothReducibleCrossing_isReducibleCrossing_iff L w hw i).mpr hred))
            fun hs ↦ hs.trans (hslot i s₁)⟩
        exact (hfib (ha.trans hf₁.symm)).trans (hadj_a.reachable.trans (ih a₂ b hf₂ hb))
    exact hwalk₂ p e₁ e₂ rfl rfl

/-- Vertex-edge incidence compatibility for `smoothEdgeMap` at any surviving crossing `i : Fin n`:
`smoothEdgeMap L w hw e` is incident to `i` iff some edge in the same `smoothEdgeMap`-fiber as `e`
is incident to `w.succAbove i` in `L`. -/
theorem smoothEdgeMap_edgeIncidentVertex_iff {n : ℕ} (L : PlanarLinkDiagram (n + 1))
    (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) (i : Fin n) (e : DiagramEdge L.code) :
    (smoothReducibleCrossing L w hw).EdgeIncidentVertex (smoothEdgeMap L w hw e) i ↔
      ∃ e₀ : DiagramEdge L.code,
        smoothEdgeMap L w hw e₀ = smoothEdgeMap L w hw e ∧
        L.EdgeIncidentVertex e₀ (w.succAbove i) := by
  rw [PlanarLinkDiagram.edgeIncidentVertex_iff]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨.inl (L.code.edge (L.code.crossing (w.succAbove i) s)),
      (smoothEdgeMap_inl_crossing_succAbove L w hw i s).trans hs.symm, ⟨s, rfl⟩⟩
  · rintro ⟨e₀, heq, s, rfl⟩
    exact ⟨s, heq.symm.trans (smoothEdgeMap_inl_crossing_succAbove L w hw i s)⟩

theorem smoothReducibleCrossing_regionAdj_iff {n : ℕ}
    (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w)
    (r₁ r₂ : L.Region) :
    (smoothReducibleCrossing L w hw).RegionAdj r₁ r₂ ↔ L.RegionAdj r₁ r₂ := by
  refine ⟨fun ⟨e', he'⟩ ↦ ?_, fun ⟨e, he⟩ ↦ ⟨smoothEdgeMap L w hw e,
    (smoothEdgeMap_edgeRegions L w hw e).trans he⟩⟩
  obtain ⟨e, rfl⟩ := smoothEdgeMap_surjective L w hw e'
  exact ⟨e, (smoothEdgeMap_edgeRegions L w hw e).symm.trans he'⟩

theorem smoothReducibleCrossing_dualGraph {n : ℕ}
    (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) :
    (smoothReducibleCrossing L w hw).dualGraph = L.dualGraph := by
  ext r₁ r₂
  exact smoothReducibleCrossing_regionAdj_iff L w hw r₁ r₂

theorem smoothReducibleCrossing_dualGraph_dist {n : ℕ}
    (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w)
    (r₁ r₂ : L.Region) :
    (smoothReducibleCrossing L w hw).dualGraph.dist r₁ r₂ = L.dualGraph.dist r₁ r₂ := by
  rw [smoothReducibleCrossing_dualGraph]
  rfl

theorem smoothReducibleCrossing_crossingComponentCount_eq_of_eq {n : ℕ}
    (L : PlanarLinkDiagram (n + 1)) (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w)
    (heq : L.code.crossingComponentCount = Nat.card L.code.toPermutationTriple.MonodromyOrbit) :
    (smoothReducibleCrossing L w hw).code.crossingComponentCount =
      Nat.card (smoothReducibleCrossing L w hw).code.toPermutationTriple.MonodromyOrbit := by
  classical
  let D := L.code; let t := reducibleSmoothingChoice L w; let D' := D.resolveCrossing w t
  let S := smoothSlot L w; let s₀ := doubleCornerSlot L w
  let a := D.crossing w s₀; let b := D.crossing w (s₀ + 2)
  let c := D.crossing w (s₀ + 1); let d := D.crossing w (s₀ + 3)
  let T' : Perm (Fin (4 * (n + 1))) := D.crossingTurn * (Equiv.swap a c * Equiv.swap b d)
  have hslot_ne (p q : Fin 4) (hpq : ∀ hs : s₀ = 0 ∨ s₀ = 1, p ≠ q) :
      D.crossing w p ≠ D.crossing w q := fun h ↦ by
    have h2 := (D.crossing_eq_crossing_iff.mp h).2
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs
    · exact hpq (.inl hs) (by simpa [s₀, hs] using h2)
    · exact hpq (.inr hs) (by simpa [s₀, hs] using h2)
  have hab : a ≠ b := hslot_ne s₀ (s₀ + 2) fun h ↦ by rcases h with h | h <;> simp [s₀, h]
  have hac : a ≠ c := hslot_ne s₀ (s₀ + 1) fun h ↦ by rcases h with h | h <;> simp [s₀, h]
  have had : a ≠ d := hslot_ne s₀ (s₀ + 3) fun h ↦ by rcases h with h | h <;> simp [s₀, h]
  have hbc : b ≠ c := hslot_ne (s₀ + 2) (s₀ + 1) fun h ↦ by rcases h with h | h <;> simp [s₀, h]
  have hbd : b ≠ d := hslot_ne (s₀ + 2) (s₀ + 3) fun h ↦ by rcases h with h | h <;> simp [s₀, h]
  have hcd : c ≠ d := hslot_ne (s₀ + 1) (s₀ + 3) fun h ↦ by rcases h with h | h <;> simp [s₀, h]
  have hm_cases (m : Fin 4) : m = s₀ ∨ m = s₀ + 1 ∨ m = s₀ + 2 ∨ m = s₀ + 3 := by
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] <;>
      rcases fin4_cases m with rfl | rfl | rfl | rfl <;> decide
  have h0' : s₀ + 1 + 2 = s₀ + 3 := by
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] <;> decide
  have h1' : s₀ + 3 + 2 = s₀ + 1 := by
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] <;> decide
  have h2' : s₀ + 2 + 2 = s₀ := by
    rcases doubleCornerSlot_eq_zero_or_one L w with hs | hs <;> simp only [s₀, hs] <;> decide
  have hT'_w (m : Fin 4) : T' (D.crossing w m) = D.crossing w (S m) := by
    obtain ⟨_, _, _, _, _, hS0, hS3, hS2, hS1, _⟩ := reducible_smoothing_facts hw
    rcases hm_cases m with rfl | rfl | rfl | rfl
    · change D.crossingTurn (Equiv.swap a c (Equiv.swap b d a)) = D.crossing w (S s₀)
      rw [Equiv.swap_apply_of_ne_of_ne hab had, Equiv.swap_apply_left]
      exact (D.crossingTurn_apply_crossing w (s₀ + 1)).trans (by rw [h0', hS0])
    · change D.crossingTurn (Equiv.swap a c (Equiv.swap b d c)) = D.crossing w (S (s₀ + 1))
      rw [Equiv.swap_apply_of_ne_of_ne hbc.symm hcd, Equiv.swap_apply_right]
      exact (D.crossingTurn_apply_crossing w s₀).trans (by rw [hS1])
    · change D.crossingTurn (Equiv.swap a c (Equiv.swap b d b)) = D.crossing w (S (s₀ + 2))
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne had.symm hcd.symm]
      exact (D.crossingTurn_apply_crossing w (s₀ + 3)).trans (by rw [h1', hS2])
    · change D.crossingTurn (Equiv.swap a c (Equiv.swap b d d)) = D.crossing w (S (s₀ + 3))
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm hbc]
      exact (D.crossingTurn_apply_crossing w (s₀ + 2)).trans (by rw [h2', hS3])
  have hT'_pos (y : Fin (4 * n)) :
      T' (smoothPosEmb D w y) = smoothPosEmb D w (D'.crossingTurn y) := by
    obtain ⟨⟨i, k⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
    have hna := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) s₀
    have hnb := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) (s₀ + 2)
    have hnc := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) (s₀ + 1)
    have hnd := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) (s₀ + 3)
    change D.crossingTurn (Equiv.swap a c (Equiv.swap b d _)) = _
    rw [Equiv.swap_apply_of_ne_of_ne hnb hnd, Equiv.swap_apply_of_ne_of_ne hna hnc,
      smoothPosEmb_crossingSlotEquiv, D.crossingTurn_apply_crossing,
      ← PDCode.crossing_resolveCrossing, D'.crossingTurn_apply_crossing,
      PDCode.crossing_resolveCrossing, smoothPosEmb_crossingSlotEquiv]
  have hD_sq : D.crossingTurn * D.crossingTurn = 1 := by
    ext z; simp [Perm.mul_apply, D.crossingTurn_apply_apply]
  have hD'_sq : D'.crossingTurn * D'.crossingTurn = 1 := by
    ext z; simp [Perm.mul_apply, D'.crossingTurn_apply_apply]
  have hα_sq : D.edgePair.val * D.edgePair.val = 1 := by
    ext z; simp [Perm.mul_apply, D.edgePair.apply_apply]
  have hα'_sq : D'.edgePair.val * D'.edgePair.val = 1 := by
    ext z; simp [Perm.mul_apply, D'.edgePair.apply_apply]
  have hKD := orbitCount_mul_eq_two_mul_card_quotient hD_sq hα_sq
    D.isPerfectMatching_crossingTurn.apply_ne D.edgePair.apply_ne
  have hKD' := orbitCount_mul_eq_two_mul_card_quotient hD'_sq hα'_sq
    D'.isPerfectMatching_crossingTurn.apply_ne D'.edgePair.apply_ne
  rw [← PDCode.componentPerm_def, ← D.two_mul_crossingComponentCount] at hKD
  rw [← PDCode.componentPerm_def, ← D'.two_mul_crossingComponentCount] at hKD'
  have hK'_eq := Nat.card_congr (smoothSubgroupQuotientEquiv hw hT'_pos hT'_w)
  rw [Nat.card_sum, Nat.card_fin] at hK'_eq
  let ρ' := D.crossingRotation * Equiv.swap a b
  let H' := Subgroup.closure ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1)))))
  let K' := Subgroup.closure ({T', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1)))))
  have hT'_orb (z : Fin (4 * (n + 1))) :
      Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1)))) (T' z) = Quotient.mk _ z := by
    have hρ := ρ'_crossing_eq hw
    rcases exists_smoothPosEmb_or_crossing D w z with ⟨y, rfl⟩ | ⟨m, rfl⟩
    · rw [hT'_pos, show D'.crossingTurn y = (D'.crossingRotation ^ 2) y from by
        rw [D'.crossingRotation_sq], sq, Perm.mul_apply, ← hρ.2, ← hρ.2]
      exact Quotient.sound ⟨⟨ρ' * ρ', mul_mem (Subgroup.subset_closure (by simp))
        (Subgroup.subset_closure (by simp))⟩, rfl⟩
    · rw [hT'_w, ← hρ.1 m]
      exact Quotient.sound ⟨⟨ρ', Subgroup.subset_closure (by simp)⟩, rfl⟩
  have hK'_sub : d ∉ MulAction.orbit K' c := fun ⟨⟨u, hu⟩, huc⟩ ↦ by
    have hinv : ∀ u ∈ K', ∀ z : Fin (4 * (n + 1)),
        Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1)))) (u z) = Quotient.mk _ z := by
      intro u hu; induction hu using Subgroup.closure_induction with
      | mem v hv =>
        intro z; rcases hv with rfl | rfl
        · exact hT'_orb z
        · exact Quotient.sound ⟨⟨D.edgePair.val, Subgroup.subset_closure (by simp)⟩, rfl⟩
      | one => exact fun _ ↦ rfl
      | mul a b _ _ iha ihb => exact fun z ↦ (iha (b z)).trans (ihb z)
      | inv a _ iha => exact fun z ↦ (iha (a⁻¹ z)).symm.trans (by simp)
    have hc_eq : Quotient.mk (MulAction.orbitRel H' (Fin (4 * (n + 1)))) d = Quotient.mk _ c := by
      change u c = d at huc; rw [← huc]; exact hinv u hu c
    exact (smooth_H'_facts hw).1 (Quotient.exact hc_eq)
  have hK_le : Nat.card (MulAction.orbitRel.Quotient K' (Fin (4 * (n + 1)))) ≤
      D.crossingComponentCount + 1 := by
    have hcd_ne : Quotient.mk (MulAction.orbitRel K' (Fin (4 * (n + 1)))) c ≠ Quotient.mk _ d :=
      fun h ↦ hK'_sub (Quotient.exact h.symm)
    have hcol := card_orbitRel_quotient_collapse_le (g := D.crossingTurn) (g' := T')
      (a_perm := D.edgePair.val) c d hcd_ne fun z ↦ by
        rcases exists_smoothPosEmb_or_crossing D w z with ⟨y, rfl⟩ | ⟨m, rfl⟩
        · have hz_eq : D.crossingTurn (smoothPosEmb D w y) = T' (smoothPosEmb D w y) := by
            obtain ⟨⟨i, k⟩, rfl⟩ := (PDCode.crossingSlotEquiv n).surjective y
            have hna := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) s₀
            have hnb := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) (s₀ + 2)
            have hnc := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) (s₀ + 1)
            have hnd := smoothPosEmb_ne_crossing D w (PDCode.crossingSlotEquiv n (i, k)) (s₀ + 3)
            change D.crossingTurn _ = D.crossingTurn (Equiv.swap a c (Equiv.swap b d _))
            rw [Equiv.swap_apply_of_ne_of_ne hnb hnd, Equiv.swap_apply_of_ne_of_ne hna hnc]
          rw [hz_eq]; exact .inl (Quotient.sound ⟨⟨T', Subgroup.subset_closure (by simp)⟩, rfl⟩)
        · have ha_d : Quotient.mk (MulAction.orbitRel K' (Fin (4 * (n + 1)))) a =
              Quotient.mk _ d := by
            symm; exact Quotient.sound ⟨⟨T', Subgroup.subset_closure (by simp)⟩,
              (hT'_w s₀).trans (congrArg _ (reducible_smoothing_facts hw).2.2.2.2.2.1)⟩
          have hb_c : Quotient.mk (MulAction.orbitRel K' (Fin (4 * (n + 1)))) b =
              Quotient.mk _ c := by
            symm; exact Quotient.sound ⟨⟨T', Subgroup.subset_closure (by simp)⟩,
              (hT'_w (s₀ + 2)).trans (congrArg _ (reducible_smoothing_facts hw).2.2.2.2.2.2.2.1)⟩
          rcases hm_cases m with rfl | rfl | rfl | rfl
          · exact .inr (.inl ⟨by rw [D.crossingTurn_apply_crossing]; exact hb_c, ha_d⟩)
          · exact .inr (.inr ⟨by rw [D.crossingTurn_apply_crossing, h0'], rfl⟩)
          · exact .inr (.inr ⟨by rw [D.crossingTurn_apply_crossing, h2']; exact ha_d, hb_c⟩)
          · exact .inr (.inl ⟨by rw [D.crossingTurn_apply_crossing, h1'], rfl⟩)
    change Nat.card (MulAction.orbitRel.Quotient K' (Fin (4 * (n + 1)))) ≤ _ at hcol; omega
  have hH_card := Nat.card_congr (smoothSubgroupQuotientEquiv hw (ρ'_crossing_eq hw).2
    (ρ'_crossing_eq hw).1)
  rw [Nat.card_sum, Nat.card_fin, ← D'.toPermutationTriple_σ0, ← D'.toPermutationTriple_σ1,
    PermutationTriple.closure_pair_eq_monodromyGroup] at hH_card
  have hH'_eq : Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure
      ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1)))))) (Fin (4 * (n + 1)))) =
      Nat.card D.toPermutationTriple.MonodromyOrbit + 1 := (smooth_H'_facts hw).2
  change Nat.card D'.toPermutationTriple.MonodromyOrbit + D.detachedCircleCount w t =
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure
      ({ρ', D.edgePair.val} : Set (Perm (Fin (4 * (n + 1)))))) (Fin (4 * (n + 1)))) at hH_card
  rw [hH'_eq] at hH_card
  have hD'_le : D'.crossingComponentCount ≤ Nat.card D'.toPermutationTriple.MonodromyOrbit := by
    change Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({D'.crossingTurn, D'.edgePair.val} : Set (Perm (Fin (4 * n)))))
      (Fin (4 * n))) + D.detachedCircleCount w t =
      Nat.card (MulAction.orbitRel.Quotient K' (Fin (4 * (n + 1)))) at hK'_eq
    change 2 * D.crossingComponentCount = 2 * Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({D.crossingTurn, D.edgePair.val} : Set (Perm (Fin (4 * (n + 1))))))
      (Fin (4 * (n + 1)))) at hKD
    change 2 * D'.crossingComponentCount = 2 * Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({D'.crossingTurn, D'.edgePair.val} : Set (Perm (Fin (4 * n)))))
      (Fin (4 * n))) at hKD'
    change D.crossingComponentCount = Nat.card D.toPermutationTriple.MonodromyOrbit at heq; omega
  have hD'_ge : Nat.card D'.toPermutationTriple.MonodromyOrbit ≤ D'.crossingComponentCount := by
    let _ : Fintype D'.toPermutationTriple.MonodromyOrbit :=
      Fintype.ofFinite D'.toPermutationTriple.MonodromyOrbit
    rw [crossingComponentCount_sum_orbitSubPDCode D', Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hpos : ∀ o ∈ (Finset.univ : Finset D'.toPermutationTriple.MonodromyOrbit),
        1 ≤ (orbitSubPDCode D' o).crossingComponentCount := fun o _ ↦
      PDCode.crossingComponentCount_pos _ (orbitCrossingCount_pos D' o).ne'
    simpa [Finset.sum_const, smul_eq_mul, mul_one] using Finset.sum_le_sum hpos
  exact le_antisymm hD'_le hD'_ge

/-- Restrict a game version on `L : PlanarLinkDiagram (n + 1)` to
`smoothReducibleCrossing L w hw`. -/
@[expose] noncomputable def GameVersion.smoothRestrict {n : ℕ} {L : PlanarLinkDiagram (n + 1)}
    {k : ℕ∞} (G : GameVersion L k) (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w) :
    GameVersion (smoothReducibleCrossing L w hw) k where
  increment i r := G.increment (w.succAbove i) r
  zero_of_not_incident i r h := G.zero_of_not_incident (w.succAbove i) r fun ⟨s, hs⟩ ↦
    h ⟨s, by rw [smoothReducibleCrossing_cornerRegion]; exact hs⟩
  irreducible_spec i hirr := by
    have hirr' : L.IsIrreducibleCrossing (w.succAbove i) := fun hred ↦
      hirr ((smoothReducibleCrossing_isReducibleCrossing_iff L w hw i).mpr hred)
    obtain ⟨a, ha, ha_top, hinc⟩ := G.irreducible_spec (w.succAbove i) hirr'
    exact ⟨a, ha, ha_top, fun r ⟨s, hs⟩ ↦
      hinc r ⟨s, by rw [← smoothReducibleCrossing_cornerRegion L w hw i s]; exact hs⟩⟩
  reducible_oneSide_spec i hred r hr hne := by
    obtain ⟨s, hs⟩ := hr
    have hred' := (smoothReducibleCrossing_isReducibleCrossing_iff L w hw i).mp hred
    rw [smoothReducibleCrossing_doubleRegion] at hne
    exact G.reducible_oneSide_spec (w.succAbove i) hred' r
      ⟨s, by rw [← smoothReducibleCrossing_cornerRegion L w hw i s]; exact hs⟩ hne

theorem isNullPattern_smoothRestrict {n : ℕ} {L : PlanarLinkDiagram (n + 1)} {k : ℕ∞}
    (G : GameVersion L k) (w : Fin (n + 1)) (hw : L.IsReducibleCrossing w)
    {p : PushPattern L k} (hp : IsNullPattern (gameMatrix G) p) :
    IsNullPattern (gameMatrix (G.smoothRestrict w hw)) p := by
  let p' : PushPattern (smoothReducibleCrossing L w hw) k := p
  change IsNullPattern (gameMatrix (G.smoothRestrict w hw)) p'
  rw [isNullPattern_iff] at hp ⊢; ext i; exact congrFun hp (w.succAbove i)

end ReducibleSmoothing

/-! ### Iterated reduction (`reduceToReduced`) -/

section IteratedReduction

/-- Data packaging a reduced planar diagram obtained from `L : PlanarLinkDiagram n` by iteratively
smoothing all reducible crossings on the same ambient region type `L.Region`. -/
structure DiagramReduction {n : ℕ} (L : PlanarLinkDiagram n) where
  /-- Number of irreducible crossings remaining in the reduced diagram. -/
  crossings : ℕ
  /-- Reduced planar diagram obtained after smoothing all reducible crossings. -/
  diagram : PlanarLinkDiagram crossings
  /-- Equivalence between regions of the reduced diagram and regions of `L`. -/
  regionEquiv : diagram.Region ≃ L.Region
  /-- Injective embedding of reduced crossings into the crossings of `L`. -/
  crossingEmb : Fin crossings → Fin n
  /-- Injectivity of `crossingEmb`. -/
  crossingEmb_injective : Function.Injective crossingEmb
  /-- Every crossing in the image of `crossingEmb` is irreducible in `L`. -/
  crossingEmb_irreducible : ∀ i, L.IsIrreducibleCrossing (crossingEmb i)
  /-- Every irreducible crossing of `L` lies in the image of `crossingEmb`. -/
  surj_irreducible : ∀ v : Fin n, L.IsIrreducibleCrossing v → ∃ i, crossingEmb i = v
  /-- The resulting diagram is reduced. -/
  isReduced : diagram.IsReduced
  /-- Corner regions match under `regionEquiv` and `crossingEmb`. -/
  cornerRegion_eq : ∀ i s, regionEquiv (diagram.cornerRegion i s) = L.cornerRegion (crossingEmb i) s
  /-- Region adjacency is preserved and reflected by `regionEquiv`. -/
  regionAdj_iff : ∀ r₁ r₂, diagram.RegionAdj r₁ r₂ ↔ L.RegionAdj (regionEquiv r₁) (regionEquiv r₂)
  /-- Equality of crossing-component and monodromy-orbit counts is preserved under reduction. -/
  crossingComponentCount_eq_of_eq :
    L.code.crossingComponentCount = Nat.card L.code.toPermutationTriple.MonodromyOrbit →
      diagram.code.crossingComponentCount =
        Nat.card diagram.code.toPermutationTriple.MonodromyOrbit
  /-- Surjective map from edges of `L` to edges of `diagram` induced by smoothing. -/
  edgeMap : DiagramEdge L.code → DiagramEdge diagram.code
  /-- Surjectivity of `edgeMap`. -/
  edgeMap_surjective : Function.Surjective edgeMap
  /-- Boundary regions of every edge match under `edgeMap` and `regionEquiv`. -/
  edgeRegions_edgeMap : ∀ e, (diagram.edgeRegions (edgeMap e)).map regionEquiv = L.edgeRegions e
  /-- `edgeMap` preserves and reflects reachability in `reducedEdgeGraph`. -/
  reducedEdgeGraph_reachable_iff :
    ∀ e₁ e₂, L.reducedEdgeGraph.Reachable e₁ e₂ ↔
      diagram.reducedEdgeGraph.Reachable (edgeMap e₁) (edgeMap e₂)
  /-- Vertex-edge incidence compatibility along `edgeMap` and `crossingEmb`. -/
  edgeIncidentVertex_edgeMap_iff :
    ∀ i e, diagram.EdgeIncidentVertex (edgeMap e) i ↔
      ∃ e₀, edgeMap e₀ = edgeMap e ∧ L.EdgeIncidentVertex e₀ (crossingEmb i)

theorem DiagramReduction.dualGraph_dist {n : ℕ} {L : PlanarLinkDiagram n}
    (R : DiagramReduction L) (r₁ r₂ : R.diagram.Region) :
    L.dualGraph.dist (R.regionEquiv r₁) (R.regionEquiv r₂) = R.diagram.dualGraph.dist r₁ r₂ := by
  let f : R.diagram.dualGraph ≃g L.dualGraph := ⟨R.regionEquiv, (R.regionAdj_iff _ _).symm⟩
  have hed : L.dualGraph.edist (R.regionEquiv r₁) (R.regionEquiv r₂) =
      R.diagram.dualGraph.edist r₁ r₂ := le_antisymm (f.toHom.edist_le r₁ r₂) (by
    have h := f.symm.toHom.edist_le (R.regionEquiv r₁) (R.regionEquiv r₂)
    change R.diagram.dualGraph.edist (R.regionEquiv.symm (R.regionEquiv r₁))
      (R.regionEquiv.symm (R.regionEquiv r₂)) ≤ _ at h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h)
  rw [← (R.diagram.dualGraph_connected r₁ r₂).coe_dist_eq_edist,
    ← (L.dualGraph_connected (R.regionEquiv r₁) (R.regionEquiv r₂)).coe_dist_eq_edist] at hed
  exact Nat.cast_injective hed

/-- Iteratively smooth every reducible crossing of `L : PlanarLinkDiagram n` to produce a reduced
planar diagram on `L.Region` with the same dual graph. -/
noncomputable def reduceToReduced : ∀ {n : ℕ} (L : PlanarLinkDiagram n), DiagramReduction L
  | 0, L =>
    { crossings := 0, diagram := L, regionEquiv := Equiv.refl _, crossingEmb := id
      crossingEmb_injective := Function.injective_id
      crossingEmb_irreducible := fun v ↦ Fin.elim0 v
      surj_irreducible := fun v _ ↦ ⟨v, rfl⟩
      isReduced := L.isReduced_iff.mpr fun v ↦ Fin.elim0 v
      cornerRegion_eq := fun i ↦ Fin.elim0 i
      regionAdj_iff := fun _ _ ↦ Iff.rfl
      crossingComponentCount_eq_of_eq := id
      edgeMap := id, edgeMap_surjective := Function.surjective_id
      edgeRegions_edgeMap := fun _ ↦ by simp
      reducedEdgeGraph_reachable_iff := fun _ _ ↦ Iff.rfl
      edgeIncidentVertex_edgeMap_iff := fun i ↦ Fin.elim0 i }
  | m + 1, L => by
    classical
    by_cases hred : L.IsReduced
    · exact
        { crossings := m + 1, diagram := L, regionEquiv := Equiv.refl _, crossingEmb := id
          crossingEmb_injective := Function.injective_id
          crossingEmb_irreducible := fun i _ ↦ (L.isReduced_iff.mp hred i) ‹_›
          surj_irreducible := fun v _ ↦ ⟨v, rfl⟩, isReduced := hred
          cornerRegion_eq := fun _ _ ↦ rfl, regionAdj_iff := fun _ _ ↦ Iff.rfl
          crossingComponentCount_eq_of_eq := id
          edgeMap := id, edgeMap_surjective := Function.surjective_id
          edgeRegions_edgeMap := fun _ ↦ by simp
          reducedEdgeGraph_reachable_iff := fun _ _ ↦ Iff.rfl
          edgeIncidentVertex_edgeMap_iff := fun _ e ↦
            ⟨fun h ↦ ⟨e, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ heq ▸ h⟩ }
    · have hex : ∃ w : Fin (m + 1), L.IsReducibleCrossing w := by
        by_contra hno; exact hred (L.isReduced_iff.mpr fun w hw ↦ hno ⟨w, hw⟩)
      let w := Classical.choose hex
      have hw : L.IsReducibleCrossing w := Classical.choose_spec hex
      let L' := smoothReducibleCrossing L w hw
      let R := reduceToReduced L'
      exact
        { crossings := R.crossings, diagram := R.diagram, regionEquiv := R.regionEquiv
          crossingEmb := w.succAbove ∘ R.crossingEmb
          crossingEmb_injective := w.succAbove_right_injective.comp R.crossingEmb_injective
          crossingEmb_irreducible := fun i hred_w ↦ R.crossingEmb_irreducible i
            ((smoothReducibleCrossing_isReducibleCrossing_iff L w hw _).mpr hred_w)
          surj_irreducible := fun v hirr ↦ by
            obtain ⟨v', rfl⟩ := Fin.exists_succAbove_eq (fun h ↦ hirr (h ▸ hw) : v ≠ w)
            obtain ⟨i, hi⟩ := R.surj_irreducible v' fun h ↦ hirr
              ((smoothReducibleCrossing_isReducibleCrossing_iff L w hw v').mp h)
            exact ⟨i, congrArg w.succAbove hi⟩
          isReduced := R.isReduced
          cornerRegion_eq := fun i s ↦
            (R.cornerRegion_eq i s).trans (smoothReducibleCrossing_cornerRegion L w hw _ s)
          regionAdj_iff := fun r₁ r₂ ↦
            (R.regionAdj_iff r₁ r₂).trans (smoothReducibleCrossing_regionAdj_iff L w hw _ _)
          crossingComponentCount_eq_of_eq := fun heq ↦ R.crossingComponentCount_eq_of_eq
            (smoothReducibleCrossing_crossingComponentCount_eq_of_eq L w hw heq)
          edgeMap := R.edgeMap ∘ smoothEdgeMap L w hw
          edgeMap_surjective := R.edgeMap_surjective.comp (smoothEdgeMap_surjective L w hw)
          edgeRegions_edgeMap := fun e ↦ (R.edgeRegions_edgeMap (smoothEdgeMap L w hw e)).trans
            (smoothEdgeMap_edgeRegions L w hw e)
          reducedEdgeGraph_reachable_iff := fun e₁ e₂ ↦
            (smoothEdgeMap_reachable_iff L w hw e₁ e₂).trans (R.reducedEdgeGraph_reachable_iff _ _)
          edgeIncidentVertex_edgeMap_iff := fun i e ↦ by
            rw [Function.comp_apply, R.edgeIncidentVertex_edgeMap_iff]
            refine ⟨fun ⟨e', he', hinc'⟩ ↦ ?_, fun ⟨e₀, he₀, hinc₀⟩ ↦ ⟨smoothEdgeMap L w hw e₀,
              he₀, (smoothEdgeMap_edgeIncidentVertex_iff L w hw _ e₀).mpr ⟨e₀, rfl, hinc₀⟩⟩⟩
            obtain ⟨e₁, rfl⟩ := smoothEdgeMap_surjective L w hw e'
            obtain ⟨e₀, he₀, hinc₀⟩ :=
              (smoothEdgeMap_edgeIncidentVertex_iff L w hw _ e₁).mp hinc'
            exact ⟨e₀, (congrArg R.edgeMap he₀).trans he', hinc₀⟩ }

/-- Restrict a game version on `L` along a diagram reduction `R : DiagramReduction L`. -/
@[expose] noncomputable def GameVersion.reduceRestrict {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (R : DiagramReduction L) : GameVersion R.diagram k where
  increment i r := G.increment (R.crossingEmb i) (R.regionEquiv r)
  zero_of_not_incident i r h := G.zero_of_not_incident _ _ fun ⟨s, hs⟩ ↦
    h ⟨s, R.regionEquiv.injective ((R.cornerRegion_eq i s).trans hs)⟩
  irreducible_spec i _ := by
    obtain ⟨a, ha, ha_top, hinc⟩ :=
      G.irreducible_spec (R.crossingEmb i) (R.crossingEmb_irreducible i)
    exact ⟨a, ha, ha_top, fun r ⟨s, hs⟩ ↦
      hinc _ ⟨s, by rw [← R.cornerRegion_eq i s]; exact congrArg R.regionEquiv hs⟩⟩
  reducible_oneSide_spec i hred := absurd hred (R.diagram.isReduced_iff.mp R.isReduced i)

theorem isNullPattern_reduceRestrict {n : ℕ} {L : PlanarLinkDiagram n} {k : ℕ∞}
    (G : GameVersion L k) (R : DiagramReduction L)
    {p : PushPattern L k} (hp : IsNullPattern (gameMatrix G) p) :
    IsNullPattern (gameMatrix (G.reduceRestrict R)) (p ∘ R.regionEquiv) := by
  classical
  rw [isNullPattern_iff] at hp ⊢; ext i
  simp only [Matrix.mulVec, dotProduct, gameMatrix_apply, Pi.zero_apply, Function.comp_apply]
  have hrow : (∑ r' : L.Region, G.increment (R.crossingEmb i) r' * p r') = 0 := by
    simpa [Matrix.mulVec, dotProduct, gameMatrix_apply] using congrFun hp (R.crossingEmb i)
  dsimp only [GameVersion.reduceRestrict]
  exact (Equiv.sum_comp R.regionEquiv (fun r' ↦ G.increment (R.crossingEmb i) r' * p r')).trans
    hrow

end IteratedReduction

end Papers.arxiv_2205_03200
