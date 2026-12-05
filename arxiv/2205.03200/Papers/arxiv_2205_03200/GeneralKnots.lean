module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Batal, Neslihan Gügümcü, "K-color
   region select game", arXiv:2205.03200 (v1), https://arxiv.org/abs/2205.03200. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2205_03200.AlternatingGame

import PaperLib.KnotTheory.PDCode.Region.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.KnotTheory.PDCode.Reidemeister.One.Planar

/-!
# Connectedly Reducible Parts and General Knot Diagrams

This module formalizes connectedly reducible parts of knot and link diagrams, their bijection with
components of `(reduceToReduced L)`, the reduced component diagram $P'$ and restricted game matrix
$M'$, the bijection on null and unpushed null patterns, solvability and counting formulas for
regions meeting a connectedly reducible part, and a $4$-crossing reducible knot benchmark for Ahmet
Batal and Neslihan Gügümcü, *K-color region select game* (`arXiv:2205.03200v1`), under standard Lean
axioms.

## Main declarations

* `PlanarLinkDiagram.IsConnectedlyReduciblePart`, `diagramEdgeComponent`, `reducedComponentPart`,
  `connectedlyReduciblePartEquiv`, `PlanarLinkDiagram.PartHasRegion`, `partDiagram`,
  `partRegionEmb`, `partRegionEmb_regionDist`, `isPartAlternatingSigning_iff`,
  `GameVersion.partRestrict`, `nullPatternPartEquiv`, `unpushedNullPatternsPartEquiv`,
  `existsUnique_solvingPattern_part_*`, `card_solvableWithoutPushing_part_*`,
  `two_dvd_pow_of_part_alternating_unshaded_opp_even`, `trefoilWithKinkPlanarDiagram`.

## Source correspondence

* Section 5 (, lines 694–731): Definition & Equivalence
  (`reducedComponentPart`, `connectedlyReduciblePartEquiv`), reduced component diagram $P'$ and
  Observation (`partDiagram`, `partRegionEmb`, `nullPatternPartEquiv`,
  `unpushedNullPatternsPartEquiv`), and Theorem 5.1 (lines 726–730,
  `existsUnique_solvingPattern_part_*`, `card_solvableWithoutPushing_part_*`,
  `two_dvd_pow_of_part_alternating_unshaded_opp_even`).

## Formalization Notes

None for Section 5.
-/

public section

namespace Papers.arxiv_2205_03200

open Equiv Equiv.Perm Finset Matrix TauCeti

section ConnectedlyReducibleParts

private theorem reachable_of_induce_walk {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {u v : S}, (G.induce S).Walk u v → G.Reachable u.1 v.1
  | _, _, .nil => .refl _
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ h p =>
    (SimpleGraph.Adj.reachable (G := G) (u := u.1) (v := w.1) h).trans (reachable_of_induce_walk p)
private theorem induce_reachable_of_walk {V : Type*} {G : SimpleGraph V} {e₀ : V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : G.Reachable e₀ a),
      (G.induce {e | G.Reachable e₀ e}).Reachable ⟨a, ha⟩ ⟨b, ha.trans ⟨p⟩⟩
  | _, _, .nil, _ => .refl _
  | a, _, @SimpleGraph.Walk.cons _ _ _ c _ hadj p, ha =>
    (SimpleGraph.Adj.reachable (G := G.induce {e | G.Reachable e₀ e}) (u := ⟨a, ha⟩)
      (v := ⟨c, ha.trans hadj.reachable⟩) hadj).trans
      (induce_reachable_of_walk p (ha.trans hadj.reachable))

/-- Edge set `P` is a connectedly reducible part when it induces a maximal connected subgraph of
`L.reducedEdgeGraph`. -/
def PlanarLinkDiagram.IsConnectedlyReduciblePart {n : ℕ} (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) : Prop := (L.reducedEdgeGraph.induce P).Connected ∧
  ∀ Q : Set (DiagramEdge L.code), P ⊂ Q → ¬ (L.reducedEdgeGraph.induce Q).Connected
/-- Definitional equation for `PlanarLinkDiagram.IsConnectedlyReduciblePart`. -/
theorem PlanarLinkDiagram.isConnectedlyReduciblePart_def {n : ℕ} (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) : L.IsConnectedlyReduciblePart P =
      ((L.reducedEdgeGraph.induce P).Connected ∧
        ∀ Q : Set (DiagramEdge L.code), P ⊂ Q → ¬ (L.reducedEdgeGraph.induce Q).Connected) := by
  rfl
/-- Unfolded characterization of `PlanarLinkDiagram.IsConnectedlyReduciblePart`. -/
theorem PlanarLinkDiagram.isConnectedlyReduciblePart_iff {n : ℕ} {L : PlanarLinkDiagram n}
    {P : Set (DiagramEdge L.code)} : L.IsConnectedlyReduciblePart P ↔
      (L.reducedEdgeGraph.induce P).Connected ∧
        ∀ Q : Set (DiagramEdge L.code), P ⊂ Q → ¬ (L.reducedEdgeGraph.induce Q).Connected := by
  rfl
/-- `P` is a connectedly reducible part iff `P` is a reachability class of `L.reducedEdgeGraph`. -/
theorem PlanarLinkDiagram.isConnectedlyReduciblePart_iff_reachable {n : ℕ} (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) : L.IsConnectedlyReduciblePart P ↔
      ∃ e₀ : DiagramEdge L.code, P = {e | L.reducedEdgeGraph.Reachable e₀ e} := by
  let G := L.reducedEdgeGraph; rw [L.isConnectedlyReduciblePart_iff]
  have hcr (e₀) : (G.induce {e | G.Reachable e₀ e}).Connected := by
    have he₀ : e₀ ∈ {e | G.Reachable e₀ e} := .refl e₀
    have : Nonempty {e | G.Reachable e₀ e} := ⟨⟨e₀, he₀⟩⟩
    exact ⟨fun u v ↦ by
      have h0 : ∀ z : {e | G.Reachable e₀ e}, (G.induce _).Reachable ⟨e₀, he₀⟩ z :=
        fun ⟨_, ⟨p⟩⟩ ↦ induce_reachable_of_walk p he₀
      exact (h0 u).symm.trans (h0 v)⟩
  refine ⟨fun ⟨hConn, hMax⟩ ↦ ?_, fun ⟨e₀, hP⟩ ↦ ?_⟩
  · obtain ⟨⟨e₀, he₀⟩⟩ := hConn.nonempty
    have hsub : P ⊆ {e | G.Reachable e₀ e} := fun e he ↦
      let ⟨w⟩ := hConn ⟨e₀, he₀⟩ ⟨e, he⟩; reachable_of_induce_walk w
    refine ⟨e₀, Set.Subset.antisymm hsub ?_⟩; by_contra hnot; exact hMax _ ⟨hsub, hnot⟩ (hcr e₀)
  · subst hP; refine ⟨hcr e₀, fun Q hPQ hConnQ ↦ ?_⟩
    obtain ⟨x, hxQ, hxP⟩ := Set.exists_of_ssubset hPQ
    obtain ⟨w⟩ := hConnQ ⟨e₀, hPQ.1 (.refl e₀)⟩ ⟨x, hxQ⟩; exact hxP (reachable_of_induce_walk w)

/-- Map sending each edge of `D : PDCode n` to the connected component of `D` containing it. -/
noncomputable def diagramEdgeComponent {n : ℕ} (D : PDCode n) : DiagramEdge D → DiagramComponent D
  | .inl e' => .inl (Quotient.lift (fun h ↦ Quotient.mk _ h) (fun x y hxy ↦ by
      rcases (D.edge_eq_edge_iff x y).mp (Quotient.sound hxy) with rfl | rfl
      · rfl
      · exact Quotient.sound ⟨⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩, rfl⟩) e')
  | .inr l => .inr l
/-- On `D.edge h`, `diagramEdgeComponent` yields the monodromy orbit of `h`. -/
@[simp] theorem diagramEdgeComponent_inl_edge {n : ℕ} (D : PDCode n) (h : Fin (4 * n)) :
    diagramEdgeComponent D (.inl (D.edge h)) = .inl (Quotient.mk _ h) := by
  rw [PDCode.edge_def]; rfl
/-- On a crossingless loop `l`, `diagramEdgeComponent` yields `.inr l`. -/
@[simp] theorem diagramEdgeComponent_inr {n : ℕ} (D : PDCode n)
    (l : Fin D.crossinglessComponentCount) : diagramEdgeComponent D (.inr l) = .inr l := by rfl
/-- Every diagram component of `D` contains at least one edge of `D`. -/
theorem diagramEdgeComponent_surjective {n : ℕ} (D : PDCode n) :
    Function.Surjective (diagramEdgeComponent D) := by
  rintro (o | l)
  · obtain ⟨h, rfl⟩ := Quotient.mk_surjective o
    exact ⟨.inl (D.edge h), diagramEdgeComponent_inl_edge D h⟩
  · exact ⟨.inr l, rfl⟩

/-- On any reduced diagram `M`, two edges are `M.reducedEdgeGraph`-reachable iff they belong to the
same diagram component, under standard Lean axioms. -/
theorem reducedEdgeGraph_reachable_iff_diagramEdgeComponent {m : ℕ} {M : PlanarLinkDiagram m}
    (hRed : M.IsReduced) (e₁ e₂ : DiagramEdge M.code) : M.reducedEdgeGraph.Reachable e₁ e₂ ↔
      diagramEdgeComponent M.code e₁ = diagramEdgeComponent M.code e₂ := by
  constructor
  · rintro ⟨p⟩; induction p with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      obtain ⟨_, v, ⟨s₁, rfl⟩, ⟨s₂, rfl⟩⟩ :=
        ((M.reducedEdgeGraph_adj_of_isReduced hRed a b).mp hadj).imp id M.edgeAdj_iff.mp
      refine (?_ : diagramEdgeComponent M.code _ = diagramEdgeComponent M.code _).trans ih
      rw [diagramEdgeComponent_inl_edge, diagramEdgeComponent_inl_edge,
        mk_crossing_eq_of_mem_orbit M.code s₁, mk_crossing_eq_of_mem_orbit M.code s₂]
  · intro hcomp; rcases e₁ with e₁' | l₁ <;> rcases e₂ with e₂' | l₂
    · obtain ⟨h₁, rfl⟩ := M.code.edge_surjective e₁'; obtain ⟨h₂, rfl⟩ := M.code.edge_surjective e₂'
      rw [diagramEdgeComponent_inl_edge, diagramEdgeComponent_inl_edge, Sum.inl.injEq,
        Quotient.eq] at hcomp; obtain ⟨⟨g, hg⟩, rfl⟩ := hcomp
      rw [← PermutationTriple.closure_pair_eq_monodromyGroup, PDCode.toPermutationTriple_σ0,
        PDCode.toPermutationTriple_σ1] at hg
      have hact (g : Perm (Fin (4 * m)))
          (hg : g ∈ Subgroup.closure {M.code.crossingRotation, M.code.edgePair.val}) :
          ∀ h : Fin (4 * m), M.reducedEdgeGraph.Reachable (.inl (M.code.edge h))
            (.inl (M.code.edge (g h))) := by
        induction hg using Subgroup.closure_induction with
        | mem u hu =>
          intro h; rcases hu with rfl | rfl
          · have hh : M.code.crossing (M.code.crossingIndex h) (M.code.slotIndex h) = h :=
              M.code.crossing_crossingIndex_slotIndex h
            rw [← hh, M.code.crossingRotation_apply_crossing]
            by_cases heq :
                (.inl (M.code.edge (M.code.crossing (M.code.crossingIndex h)
                  (M.code.slotIndex h))) : DiagramEdge M.code) =
                .inl (M.code.edge (M.code.crossing (M.code.crossingIndex h)
                  (M.code.slotIndex h + 1)))
            · rw [heq]
            · exact SimpleGraph.Adj.reachable ((M.reducedEdgeGraph_adj_of_isReduced hRed _ _).mpr
                ⟨heq, M.edgeAdj_iff.mpr ⟨_, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩)
          · rw [M.code.edge_edgePair]
        | one => exact fun _ ↦ .refl _
        | mul a b _ _ iha ihb => exact fun h ↦ by rw [Perm.mul_apply]; exact (ihb h).trans (iha _)
        | inv a _ iha => exact fun h ↦ by simpa using (iha (a⁻¹ h)).symm
      exact (hact g hg h₂).symm
    · obtain ⟨h₁, rfl⟩ := M.code.edge_surjective e₁'; simp at hcomp
    · obtain ⟨h₂, rfl⟩ := M.code.edge_surjective e₂'; simp at hcomp
    · exact Sum.inr.inj hcomp ▸ .refl _

/-- Fiber of edges of `L` mapping to component `c` of `(reduceToReduced L)`. -/
noncomputable def reducedComponentPart {n : ℕ} (L : PlanarLinkDiagram n)
    (c : DiagramComponent (reduceToReduced L).diagram.code) : Set (DiagramEdge L.code) :=
  {e | diagramEdgeComponent (reduceToReduced L).diagram.code ((reduceToReduced L).edgeMap e) = c}
/-- Membership characterization for `reducedComponentPart`. -/
@[simp] theorem mem_reducedComponentPart {n : ℕ} (L : PlanarLinkDiagram n)
    (c : DiagramComponent (reduceToReduced L).diagram.code) (e : DiagramEdge L.code) :
    e ∈ reducedComponentPart L c ↔ diagramEdgeComponent (reduceToReduced L).diagram.code
      ((reduceToReduced L).edgeMap e) = c := by rfl
private theorem reducedComponentPart_eq_reachable {n : ℕ} (L : PlanarLinkDiagram n)
    (e₀ : DiagramEdge L.code) : reducedComponentPart L
      (diagramEdgeComponent (reduceToReduced L).diagram.code ((reduceToReduced L).edgeMap e₀)) =
      {e | L.reducedEdgeGraph.Reachable e₀ e} := by
  let R := reduceToReduced L; ext e
  change diagramEdgeComponent R.diagram.code (R.edgeMap e) = _ ↔ L.reducedEdgeGraph.Reachable e₀ e
  rw [R.reducedEdgeGraph_reachable_iff,
    reducedEdgeGraph_reachable_iff_diagramEdgeComponent R.isReduced, eq_comm]
/-- Every component `c` of `(reduceToReduced L)` yields a connectedly reducible part of `L`. -/
theorem isConnectedlyReduciblePart_reducedComponentPart {n : ℕ} (L : PlanarLinkDiagram n)
    (c : DiagramComponent (reduceToReduced L).diagram.code) :
    L.IsConnectedlyReduciblePart (reducedComponentPart L c) := by
  obtain ⟨e', rfl⟩ := diagramEdgeComponent_surjective (reduceToReduced L).diagram.code c
  obtain ⟨e₀, rfl⟩ := (reduceToReduced L).edgeMap_surjective e'
  exact (L.isConnectedlyReduciblePart_iff_reachable _).mpr
    ⟨e₀, reducedComponentPart_eq_reachable L e₀⟩
/-- `P` is a connectedly reducible part of `L` iff `P = reducedComponentPart L c` for some `c`. -/
theorem isConnectedlyReduciblePart_iff_exists_reducedComponent {n : ℕ} (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) : L.IsConnectedlyReduciblePart P ↔
      ∃ c : DiagramComponent (reduceToReduced L).diagram.code, P = reducedComponentPart L c := by
  refine ⟨fun hP ↦ ?_, fun ⟨c, hc⟩ ↦ hc.symm ▸ isConnectedlyReduciblePart_reducedComponentPart L c⟩
  obtain ⟨e₀, he₀⟩ := (L.isConnectedlyReduciblePart_iff_reachable P).mp hP
  exact ⟨_, he₀.trans (reducedComponentPart_eq_reachable L e₀).symm⟩
/-- Bijection between connectedly reducible parts of `L` and components of `(reduceToReduced L)`. -/
noncomputable def connectedlyReduciblePartEquiv {n : ℕ} (L : PlanarLinkDiagram n) :
    {P : Set (DiagramEdge L.code) // L.IsConnectedlyReduciblePart P} ≃
      DiagramComponent (reduceToReduced L).diagram.code :=
  (Equiv.ofBijective
    (fun c ↦ ⟨reducedComponentPart L c, isConnectedlyReduciblePart_reducedComponentPart L c⟩)
    ⟨fun c₁ c₂ h ↦ by
      obtain ⟨e', he₀⟩ := diagramEdgeComponent_surjective (reduceToReduced L).diagram.code c₁
      obtain ⟨e₀, rfl⟩ := (reduceToReduced L).edgeMap_surjective e'
      have hEq : reducedComponentPart L c₁ = reducedComponentPart L c₂ := congrArg Subtype.val h
      exact he₀.symm.trans ((mem_reducedComponentPart L c₂ e₀).mp
        (hEq ▸ (mem_reducedComponentPart L c₁ e₀).mpr he₀)), fun ⟨P, hP⟩ ↦ by
      obtain ⟨c, hc⟩ := (isConnectedlyReduciblePart_iff_exists_reducedComponent L P).mp hP
      exact ⟨c, Subtype.ext hc.symm⟩⟩).symm
/-- `reducedComponentPart` at `connectedlyReduciblePartEquiv L ⟨P, hP⟩` equals `P`. -/
@[simp] theorem reducedComponentPart_connectedlyReduciblePartEquiv {n : ℕ} {L : PlanarLinkDiagram n}
    {P : Set (DiagramEdge L.code)} (hP : L.IsConnectedlyReduciblePart P) :
    reducedComponentPart L (connectedlyReduciblePartEquiv L ⟨P, hP⟩) = P :=
  congrArg Subtype.val ((connectedlyReduciblePartEquiv L).symm_apply_apply ⟨P, hP⟩)

end ConnectedlyReducibleParts

section PartDiagramAndRegions

/-- Region `r` meets edge subset `P` when at least one boundary edge of `r` lies in `P`. -/
def PlanarLinkDiagram.PartHasRegion {n : ℕ} (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) (r : L.Region) : Prop := ∃ e ∈ P, L.EdgeIncidentRegion e r
/-- Definitional equation for `PlanarLinkDiagram.PartHasRegion`. -/
theorem PlanarLinkDiagram.partHasRegion_def {n : ℕ} (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) (r : L.Region) :
    L.PartHasRegion P r = ∃ e ∈ P, L.EdgeIncidentRegion e r := by rfl
/-- Unfolded characterization of `PlanarLinkDiagram.PartHasRegion`. -/
theorem PlanarLinkDiagram.partHasRegion_iff {n : ℕ} {L : PlanarLinkDiagram n}
    {P : Set (DiagramEdge L.code)} {r : L.Region} :
    L.PartHasRegion P r ↔ ∃ e ∈ P, L.EdgeIncidentRegion e r := by rfl

private def ofLoopsOneRegionEquiv : (PlanarLinkDiagram.ofLoops 1).Region ≃ Fin 2 := Equiv.refl _
private noncomputable abbrev compCrossings {n : ℕ} (L : PlanarLinkDiagram n) :
    DiagramComponent (reduceToReduced L).diagram.code → ℕ
  | .inl o => orbitCrossingCount (reduceToReduced L).diagram.code o | .inr _ => 0
private noncomputable abbrev compDiagram {n : ℕ} (L : PlanarLinkDiagram n) :
    (c : DiagramComponent (reduceToReduced L).diagram.code) → PlanarLinkDiagram (compCrossings L c)
  | .inl o => componentKnotDiagram (reduceToReduced L).diagram o
  | .inr _ => PlanarLinkDiagram.ofLoops 1
private theorem crossingComponentCount_eq_card_monodromyOrbit_of_isKnotDiagram {n : ℕ}
    {L : PlanarLinkDiagram n} (hKnot : L.IsKnotDiagram) :
    L.code.crossingComponentCount = Nat.card L.code.toPermutationTriple.MonodromyOrbit := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty L.code.toPermutationTriple.MonodromyOrbit := ⟨Quotient.ind fun x ↦ x.elim0⟩
    rw [L.code.crossingComponentCount_eq_zero, Nat.card_of_isEmpty]
  · have hcc := (L.code.componentCount_eq_one_iff_of_pos hn).mp hKnot
    have := (L.code.isConnected_toPermutationTriple_of_crossingComponentCount_eq_one
      hcc.1).isPretransitive
    have : Nonempty (Fin (4 * n)) := ⟨⟨0, by omega⟩⟩
    rw [hcc.1, TauCeti.MulAction.card_orbitRelQuotient_eq_one]

private noncomputable def compRegionEmb {n : ℕ} (L : PlanarLinkDiagram n) :
    (c : DiagramComponent (reduceToReduced L).diagram.code) →
      (compDiagram L c).Region ↪ L.Region
  | .inl o =>
    let R := reduceToReduced L
    ⟨fun r' ↦ R.regionEquiv (componentRegionEmb R.diagram o r'),
      R.regionEquiv.injective.comp (componentRegionEmb_injective R.diagram o)⟩
  | .inr l => let R := reduceToReduced L
    ⟨fun r' ↦ R.regionEquiv
        (R.diagram.regionOfLocal (.inr (l, decide (ofLoopsOneRegionEquiv r' = 1)))),
      fun r₁' r₂' heq ↦ by
        obtain ⟨a, rfl⟩ := ofLoopsOneRegionEquiv.symm.surjective r₁'
        obtain ⟨b, rfl⟩ := ofLoopsOneRegionEquiv.symm.surjective r₂'; dsimp only at heq
        have hloc := R.diagram.injective_on_component (.inr (l, _)) (.inr (l, _)) (by simp)
          (R.regionEquiv.injective heq)
        have hb : decide (a = 1) = decide (b = 1) := by
          simpa using (Prod.mk.inj (Sum.inr.inj hloc)).2
        apply congrArg ofLoopsOneRegionEquiv.symm
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hb (by decide)⟩
private theorem compRegionEmb_inl_apply {n : ℕ} (L : PlanarLinkDiagram n)
    (o : (reduceToReduced L).diagram.code.toPermutationTriple.MonodromyOrbit)
    (r' : (componentKnotDiagram (reduceToReduced L).diagram o).Region) :
    compRegionEmb L (.inl o) r' =
      (reduceToReduced L).regionEquiv (componentRegionEmb (reduceToReduced L).diagram o r') := rfl
private theorem compRegionEmb_inr_apply {n : ℕ} (L : PlanarLinkDiagram n)
    (l : Fin (reduceToReduced L).diagram.code.crossinglessComponentCount)
    (r' : (PlanarLinkDiagram.ofLoops 1).Region) : compRegionEmb L (.inr l) r' =
      (reduceToReduced L).regionEquiv ((reduceToReduced L).diagram.regionOfLocal
        (.inr (l, decide (ofLoopsOneRegionEquiv r' = 1)))) := rfl

private theorem partHasRegion_reducedComponentPart_iff {n : ℕ} (L : PlanarLinkDiagram n)
    (c : DiagramComponent (reduceToReduced L).diagram.code) (r : L.Region) :
    L.PartHasRegion (reducedComponentPart L c) r ↔
      ∃ e' : DiagramEdge (reduceToReduced L).diagram.code,
        diagramEdgeComponent (reduceToReduced L).diagram.code e' = c ∧
          (reduceToReduced L).regionEquiv.symm r ∈ (reduceToReduced L).diagram.edgeRegions e' := by
  let R := reduceToReduced L; rw [L.partHasRegion_iff]; constructor
  · rintro ⟨e, hec, her⟩
    rw [L.edgeIncidentRegion_def, ← R.edgeRegions_edgeMap e, Sym2.mem_map] at her
    obtain ⟨r₀, hr₀, rfl⟩ := her; rw [R.regionEquiv.symm_apply_apply]; exact ⟨R.edgeMap e, hec, hr₀⟩
  · rintro ⟨e', hec, hr₀⟩; obtain ⟨e, rfl⟩ := R.edgeMap_surjective e'; refine ⟨e, hec, ?_⟩
    rw [L.edgeIncidentRegion_def, ← R.edgeRegions_edgeMap e, Sym2.mem_map]
    exact ⟨R.regionEquiv.symm r, hr₀, R.regionEquiv.apply_symm_apply r⟩
private theorem ofLoops_one_regionAdj_iff (r₁' r₂' : (PlanarLinkDiagram.ofLoops 1).Region) :
    (PlanarLinkDiagram.ofLoops 1).RegionAdj r₁' r₂' ↔ r₁' ≠ r₂' := by
  refine ⟨fun h heq ↦ (PlanarLinkDiagram.ofLoops 1).regionAdj_irrefl r₁' (heq ▸ h), fun hne ↦ ?_⟩
  obtain ⟨a, rfl⟩ := ofLoopsOneRegionEquiv.symm.surjective r₁'
  obtain ⟨b, rfl⟩ := ofLoopsOneRegionEquiv.symm.surjective r₂'
  refine ⟨.inr ⟨0, Nat.zero_lt_one⟩, ?_⟩; rw [(PlanarLinkDiagram.ofLoops 1).edgeRegions_inr]
  have hab : a ≠ b := fun h ↦ hne (congrArg ofLoopsOneRegionEquiv.symm h)
  fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl | exact Sym2.eq_swap
private theorem compRegionEmb_regionAdj_iff {n : ℕ} (L : PlanarLinkDiagram n)
    (c : DiagramComponent (reduceToReduced L).diagram.code) {r₁' r₂' : (compDiagram L c).Region} :
    (compDiagram L c).RegionAdj r₁' r₂' ↔
      L.RegionAdj (compRegionEmb L c r₁') (compRegionEmb L c r₂') := by
  let R := reduceToReduced L; rcases c with o | l
  · exact (componentRegionEmb_regionAdj_iff R.diagram o).trans (R.regionAdj_iff _ _)
  · rw [ofLoops_one_regionAdj_iff]
    refine ⟨fun hne ↦ ?_, fun hadj heq ↦ L.regionAdj_irrefl _ (heq ▸ hadj)⟩
    obtain ⟨a, rfl⟩ := ofLoopsOneRegionEquiv.symm.surjective r₁'
    obtain ⟨b, rfl⟩ := ofLoopsOneRegionEquiv.symm.surjective r₂'
    have hab : a ≠ b := fun h ↦ hne (congrArg ofLoopsOneRegionEquiv.symm h)
    rw [compRegionEmb_inr_apply, compRegionEmb_inr_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, ← R.regionAdj_iff]
    refine ⟨.inr l, ?_⟩; rw [R.diagram.edgeRegions_inr]
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | rfl | exact Sym2.eq_swap
private theorem compRegionEmb_regionDist {n : ℕ} (L : PlanarLinkDiagram n)
    (c : DiagramComponent (reduceToReduced L).diagram.code) (r₁' r₂' : (compDiagram L c).Region) :
    (compDiagram L c).regionDist r₁' r₂' =
      L.regionDist (compRegionEmb L c r₁') (compRegionEmb L c r₂') := by
  let R := reduceToReduced L; rcases c with o | l
  · rw [PlanarLinkDiagram.regionDist_def, PlanarLinkDiagram.regionDist_def]
    exact (componentRegionEmb_dualGraph_dist R.diagram o r₁' r₂').symm.trans
      (R.dualGraph_dist _ _).symm
  · by_cases h : r₁' = r₂'
    · subst h; rw [PlanarLinkDiagram.regionDist_self, PlanarLinkDiagram.regionDist_self]
    · have hadj' := (ofLoops_one_regionAdj_iff r₁' r₂').mpr h
      rw [(compDiagram L (.inr l)).regionDist_eq_one_iff.mpr hadj',
        L.regionDist_eq_one_iff.mpr ((compRegionEmb_regionAdj_iff L (.inr l)).mp hadj')]

variable {n : ℕ} {L : PlanarLinkDiagram n} {P : Set (DiagramEdge L.code)}

/-- Number of crossings of the reduced component diagram $P'$ associated to `P`. -/
noncomputable def partCrossings (hP : L.IsConnectedlyReduciblePart P) : ℕ :=
  compCrossings L (connectedlyReduciblePartEquiv L ⟨P, hP⟩)
/-- The crossing count of $P'$ is at most the crossing count `n` of `L`. -/
theorem partCrossings_le (hP : L.IsConnectedlyReduciblePart P) : partCrossings hP ≤ n := by
  change compCrossings L _ ≤ n; rcases connectedlyReduciblePartEquiv L ⟨P, hP⟩ with o | _
  · let R := reduceToReduced L; simpa using Fintype.card_le_of_injective _
      (R.crossingEmb_injective.comp (orbitCrossingEmb_injective R.diagram.code o))
  · exact Nat.zero_le n
/-- Reduced component diagram $P'$ associated to a connectedly reducible part `P` of `L`. -/
noncomputable def partDiagram (hP : L.IsConnectedlyReduciblePart P) :
    PlanarLinkDiagram (partCrossings hP) := compDiagram L (connectedlyReduciblePartEquiv L ⟨P, hP⟩)
/-- `partDiagram hP` is always a reduced diagram, under standard Lean axioms. -/
theorem partDiagram_isReduced (hP : L.IsConnectedlyReduciblePart P) :
    (partDiagram hP).IsReduced := by
  change (compDiagram L _).IsReduced; rcases connectedlyReduciblePartEquiv L ⟨P, hP⟩ with o | _
  · exact componentKnotDiagram_isReduced (reduceToReduced L).isReduced o
  · exact (PlanarLinkDiagram.ofLoops 1).isReduced_iff.mpr fun v ↦ Fin.elim0 v
/-- On any knot diagram `L`, `partDiagram hP` is a knot diagram, under standard Lean axioms. -/
theorem partDiagram_isKnotDiagram (hKnot : L.IsKnotDiagram) (hP : L.IsConnectedlyReduciblePart P) :
    (partDiagram hP).IsKnotDiagram := by
  change (compDiagram L _).IsKnotDiagram; rcases connectedlyReduciblePartEquiv L ⟨P, hP⟩ with o | _
  · exact componentKnotDiagram_isKnotDiagram_of_eq
      ((reduceToReduced L).crossingComponentCount_eq_of_eq
        (crossingComponentCount_eq_card_monodromyOrbit_of_isKnotDiagram hKnot)) o
  · rw [PlanarLinkDiagram.isKnotDiagram_iff, PDCode.componentCount_eq,
      PDCode.crossingComponentCount_eq_zero]; rfl
/-- Embedding of the regions of `partDiagram hP` into the ambient regions `L.Region`. -/
noncomputable def partRegionEmb (hP : L.IsConnectedlyReduciblePart P) :
    (partDiagram hP).Region ↪ L.Region := compRegionEmb L (connectedlyReduciblePartEquiv L ⟨P, hP⟩)

/-- `r` lies in the range of `partRegionEmb hP` iff `L.PartHasRegion P r`. -/
theorem mem_range_partRegionEmb_iff (hP : L.IsConnectedlyReduciblePart P) (r : L.Region) :
    (∃ r', partRegionEmb hP r' = r) ↔ L.PartHasRegion P r := by
  conv_rhs => rw [← reducedComponentPart_connectedlyReduciblePartEquiv hP]
  let R := reduceToReduced L; change (∃ r', compRegionEmb L _ r' = r) ↔ _
  rw [partHasRegion_reducedComponentPart_iff]
  rcases connectedlyReduciblePartEquiv L ⟨P, hP⟩ with o | l
  · constructor
    · rintro ⟨f₀, rfl⟩; rw [compRegionEmb_inl_apply, R.regionEquiv.symm_apply_apply]
      obtain ⟨x, rfl⟩ := (orbitSubPDCode R.diagram.code o).face_surjective f₀
      refine ⟨.inl (R.diagram.code.edge (orbitHalfEdgeEmb R.diagram.code o x)),
        by rw [diagramEdgeComponent_inl_edge, mk_orbitHalfEdgeEmb], ?_⟩
      rw [PlanarLinkDiagram.edgeRegions_inl_edge]
      change R.diagram.regionOfLocal (.inl (orbitFaceEmb R.diagram.code o _)) ∈ _
      rw [orbitFaceEmb_face]; exact Sym2.mem_mk_left _ _
    · rintro ⟨e' | l', hec, hr₀⟩
      · obtain ⟨h, rfl⟩ := R.diagram.code.edge_surjective e'
        rw [diagramEdgeComponent_inl_edge, Sum.inl.injEq] at hec
        rw [PlanarLinkDiagram.edgeRegions_inl_edge, Sym2.mem_iff] at hr₀
        obtain ⟨z, hz, hrz⟩ : ∃ z, Quotient.mk _ z = o ∧
            R.regionEquiv.symm r = R.diagram.regionOfLocal (.inl (R.diagram.code.face z)) := by
          rcases hr₀ with h₁ | h₂
          · exact ⟨h, hec, h₁⟩
          · exact ⟨R.diagram.code.edgePair.val h, edgePair_mem_orbitHalfEdges _ o hec, h₂⟩
        obtain ⟨x, rfl⟩ := exists_orbitHalfEdgeEmb_eq_of_mk_eq R.diagram.code hz
        let f₀ : (componentKnotDiagram R.diagram o).Region :=
          (orbitSubPDCode R.diagram.code o).face x
        refine ⟨f₀, ?_⟩; rw [compRegionEmb_inl_apply]
        change R.regionEquiv (R.diagram.regionOfLocal
          (.inl (orbitFaceEmb _ o ((orbitSubPDCode R.diagram.code o).face x)))) = r
        rw [orbitFaceEmb_face, ← hrz, R.regionEquiv.apply_symm_apply]
      · exact absurd hec Sum.inr_ne_inl
  · constructor
    · rintro ⟨r', rfl⟩; rw [compRegionEmb_inr_apply, R.regionEquiv.symm_apply_apply]
      refine ⟨.inr l, rfl, ?_⟩; rw [PlanarLinkDiagram.edgeRegions_inr]
      cases decide (ofLoopsOneRegionEquiv r' = 1) <;> simp
    · rintro ⟨e' | l', hec, hr₀⟩
      · obtain ⟨h, rfl⟩ := R.diagram.code.edge_surjective e'
        rw [diagramEdgeComponent_inl_edge] at hec; exact absurd hec Sum.inl_ne_inr
      · obtain rfl : l' = l := Sum.inr.inj hec
        rw [PlanarLinkDiagram.edgeRegions_inr, Sym2.mem_iff] at hr₀; rcases hr₀ with hr₀ | hr₀
        · refine ⟨ofLoopsOneRegionEquiv.symm 0, ?_⟩
          rw [compRegionEmb_inr_apply, Equiv.apply_symm_apply,
            show decide ((0 : Fin 2) = 1) = false by decide, ← hr₀, R.regionEquiv.apply_symm_apply]
        · refine ⟨ofLoopsOneRegionEquiv.symm 1, ?_⟩
          rw [compRegionEmb_inr_apply, Equiv.apply_symm_apply,
            show decide ((1 : Fin 2) = 1) = true by decide, ← hr₀, R.regionEquiv.apply_symm_apply]

/-- `partRegionEmb hP` preserves and reflects region adjacency. -/
theorem partRegionEmb_regionAdj_iff (hP : L.IsConnectedlyReduciblePart P)
    {r₁' r₂' : (partDiagram hP).Region} : (partDiagram hP).RegionAdj r₁' r₂' ↔
      L.RegionAdj (partRegionEmb hP r₁') (partRegionEmb hP r₂') :=
  compRegionEmb_regionAdj_iff L (connectedlyReduciblePartEquiv L ⟨P, hP⟩)
/-- `partRegionEmb hP` preserves dual-graph region distance, under standard Lean axioms. -/
theorem partRegionEmb_regionDist (hP : L.IsConnectedlyReduciblePart P)
    (r₁' r₂' : (partDiagram hP).Region) : (partDiagram hP).regionDist r₁' r₂' =
      L.regionDist (partRegionEmb hP r₁') (partRegionEmb hP r₂') :=
  compRegionEmb_regionDist L (connectedlyReduciblePartEquiv L ⟨P, hP⟩) r₁' r₂'
/-- Pulling back a checkerboard shading of `L` gives a checkerboard shading of `partDiagram hP`. -/
theorem isCheckerboardShading_comp_partRegionEmb (hP : L.IsConnectedlyReduciblePart P)
    {shaded : L.Region → Bool} (hSh : L.IsCheckerboardShading shaded) :
    (partDiagram hP).IsCheckerboardShading (shaded ∘ partRegionEmb hP) :=
  fun _ _ hadj ↦ hSh ((partRegionEmb_regionAdj_iff hP).mp hadj)

/-- Alternating signing of `target`-shaded regions on `P` at `P`-incident irreducible crossings. -/
def PlanarLinkDiagram.IsPartAlternatingSigning (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) (shaded : L.Region → Bool) (target : Bool)
    (sign : L.Region → Bool) : Prop :=
  ∀ v : Fin n, (L.IsIrreducibleCrossing v ∧ ∃ e ∈ P, L.EdgeIncidentVertex e v) →
    ∀ s : Fin 4, shaded (L.cornerRegion v s) = target →
      sign (L.cornerRegion v s) ≠ sign (L.cornerRegion v (s + 2))
/-- Definitional equation for `PlanarLinkDiagram.IsPartAlternatingSigning`. -/
theorem PlanarLinkDiagram.isPartAlternatingSigning_def (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) (shaded : L.Region → Bool) (target : Bool)
    (sign : L.Region → Bool) : L.IsPartAlternatingSigning P shaded target sign =
      (∀ v : Fin n, (L.IsIrreducibleCrossing v ∧ ∃ e ∈ P, L.EdgeIncidentVertex e v) → ∀ s : Fin 4,
        shaded (L.cornerRegion v s) = target →
          sign (L.cornerRegion v s) ≠ sign (L.cornerRegion v (s + 2))) := by rfl
/-- Unfolded characterization of `PlanarLinkDiagram.IsPartAlternatingSigning`. -/
theorem PlanarLinkDiagram.isPartAlternatingSigning_iff {shaded : L.Region → Bool} {target : Bool}
    {sign : L.Region → Bool} : L.IsPartAlternatingSigning P shaded target sign ↔
      ∀ v : Fin n, (L.IsIrreducibleCrossing v ∧ ∃ e ∈ P, L.EdgeIncidentVertex e v) → ∀ s : Fin 4,
        shaded (L.cornerRegion v s) = target →
          sign (L.cornerRegion v s) ≠ sign (L.cornerRegion v (s + 2)) := by rfl
/-- Existence of an alternating signing of the `target`-shaded regions on edge subset `P`. -/
def PlanarLinkDiagram.IsPartAlternatingShadingSubset (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) (shaded : L.Region → Bool) (target : Bool) : Prop :=
  ∃ sign : L.Region → Bool, L.IsPartAlternatingSigning P shaded target sign
/-- Definitional equation for `PlanarLinkDiagram.IsPartAlternatingShadingSubset`. -/
theorem PlanarLinkDiagram.isPartAlternatingShadingSubset_def (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) (shaded : L.Region → Bool) (target : Bool) :
    L.IsPartAlternatingShadingSubset P shaded target =
      ∃ sign : L.Region → Bool, L.IsPartAlternatingSigning P shaded target sign := by rfl
/-- Unfolded characterization of `PlanarLinkDiagram.IsPartAlternatingShadingSubset`. -/
theorem PlanarLinkDiagram.isPartAlternatingShadingSubset_iff {shaded : L.Region → Bool}
    {target : Bool} : L.IsPartAlternatingShadingSubset P shaded target ↔
      ∃ sign : L.Region → Bool, L.IsPartAlternatingSigning P shaded target sign := by rfl
private theorem isPartAlternatingShadingSubset_flip_iff (L : PlanarLinkDiagram n)
    (P : Set (DiagramEdge L.code)) (shaded : L.Region → Bool) (target : Bool) :
    L.IsPartAlternatingShadingSubset P (fun r ↦ !shaded r) (!target) ↔
      L.IsPartAlternatingShadingSubset P shaded target := by
  simp only [PlanarLinkDiagram.isPartAlternatingShadingSubset_iff,
    PlanarLinkDiagram.isPartAlternatingSigning_iff]
  refine ⟨fun ⟨sg, h⟩ ↦ ⟨sg, fun v hv s hs ↦ h v hv s (by rw [hs])⟩,
    fun ⟨sg, h⟩ ↦ ⟨sg, fun v hv s hs ↦ h v hv s ?_⟩⟩
  cases target <;> cases h1 : shaded (L.cornerRegion v s) <;> simp_all

private theorem irreducible_incident_reducedComponentPart_iff (L : PlanarLinkDiagram n)
    (c : DiagramComponent (reduceToReduced L).diagram.code) (v : Fin n) :
    (L.IsIrreducibleCrossing v ∧ ∃ e ∈ reducedComponentPart L c, L.EdgeIncidentVertex e v) ↔
      ∃ j : Fin (reduceToReduced L).crossings, (reduceToReduced L).crossingEmb j = v ∧
        ∃ e' : DiagramEdge (reduceToReduced L).diagram.code,
          diagramEdgeComponent (reduceToReduced L).diagram.code e' = c ∧
            (reduceToReduced L).diagram.EdgeIncidentVertex e' j := by
  let R := reduceToReduced L; constructor
  · rintro ⟨hirr, e, hec, hinc⟩; obtain ⟨j, rfl⟩ := R.surj_irreducible v hirr
    exact ⟨j, rfl, R.edgeMap e, hec, (R.edgeIncidentVertex_edgeMap_iff j e).mpr ⟨e, rfl, hinc⟩⟩
  · rintro ⟨j, rfl, e', hec, hinc'⟩; obtain ⟨e, rfl⟩ := R.edgeMap_surjective e'
    obtain ⟨e₀, he₀, hinc₀⟩ := (R.edgeIncidentVertex_edgeMap_iff j e).mp hinc'
    exact ⟨R.crossingEmb_irreducible j, e₀, by rw [mem_reducedComponentPart, he₀]; exact hec, hinc₀⟩

/-- `sign` is an alternating signing on `P` iff `sign ∘ partRegionEmb hP` is on `partDiagram hP`. -/
theorem isPartAlternatingSigning_iff (hP : L.IsConnectedlyReduciblePart P)
    (shaded : L.Region → Bool) (target : Bool) (sign : L.Region → Bool) :
    L.IsPartAlternatingSigning P shaded target sign ↔ (partDiagram hP).IsAlternatingSigning
      (shaded ∘ partRegionEmb hP) target (sign ∘ partRegionEmb hP) := by
  conv_lhs => rw [← reducedComponentPart_connectedlyReduciblePartEquiv hP]
  let R := reduceToReduced L
  change L.IsPartAlternatingSigning _ _ _ _ ↔ (compDiagram L _).IsAlternatingSigning
    (shaded ∘ compRegionEmb L _) target (sign ∘ compRegionEmb L _)
  rw [L.isPartAlternatingSigning_iff, (compDiagram L _).isAlternatingSigning_iff]
  rcases connectedlyReduciblePartEquiv L ⟨P, hP⟩ with o | l
  · have hcor (i : Fin (orbitCrossingCount R.diagram.code o)) (t : Fin 4) :
        compRegionEmb L (.inl o) ((componentKnotDiagram R.diagram o).cornerRegion i t) =
          L.cornerRegion (R.crossingEmb (orbitCrossingEmb R.diagram.code o i)) t := by
      rw [compRegionEmb_inl_apply, componentRegionEmb_cornerRegion, R.cornerRegion_eq]
    constructor
    · intro h i s hs
      have hv : L.IsIrreducibleCrossing (R.crossingEmb (orbitCrossingEmb R.diagram.code o i)) ∧
          ∃ e ∈ reducedComponentPart L (.inl o),
            L.EdgeIncidentVertex e (R.crossingEmb (orbitCrossingEmb R.diagram.code o i)) := by
        rw [irreducible_incident_reducedComponentPart_iff]
        refine ⟨orbitCrossingEmb R.diagram.code o i, rfl, .inl (R.diagram.code.edge
          (R.diagram.code.crossing (orbitCrossingEmb R.diagram.code o i) 0)), ?_, ⟨0, rfl⟩⟩
        rw [diagramEdgeComponent_inl_edge, mk_crossing_orbitCrossingEmb]
      dsimp only [Function.comp_apply] at hs ⊢; rw [hcor] at hs; rw [hcor, hcor]; exact h _ hv s hs
    · intro h v hv s hs
      obtain ⟨j, rfl, e', hec, ⟨t, rfl⟩⟩ :=
        (irreducible_incident_reducedComponentPart_iff L (.inl o) v).mp hv
      rw [diagramEdgeComponent_inl_edge, Sum.inl.injEq, mk_crossing_eq_of_mem_orbit] at hec
      obtain ⟨x, hx⟩ := exists_orbitHalfEdgeEmb_eq_of_mk_eq R.diagram.code hec
      obtain ⟨⟨i, s'⟩, rfl⟩ := (PDCode.crossingSlotEquiv _).surjective x
      have hx' : R.diagram.code.crossing (orbitCrossingEmb R.diagram.code o i) s' =
          R.diagram.code.crossing j 0 :=
        (orbitHalfEdgeEmb_crossingSlotEquiv R.diagram.code o i s').symm.trans hx
      have hij : orbitCrossingEmb R.diagram.code o i = j := by
        simpa only [PDCode.crossingIndex_crossing] using congrArg R.diagram.code.crossingIndex hx'
      rw [← hij, ← hcor] at hs
      have hne := h i s hs; dsimp only [Function.comp_apply] at hne; rwa [hcor, hcor, hij] at hne
  · refine ⟨fun _ i ↦ Fin.elim0 i, fun _ v hv ↦ ?_⟩
    obtain ⟨_, _, _, hec, ⟨_, rfl⟩⟩ :=
      (irreducible_incident_reducedComponentPart_iff L (.inr l) v).mp hv
    rw [diagramEdgeComponent_inl_edge] at hec; exact absurd hec Sum.inl_ne_inr

/-- `P` has an alternating `target`-shaded subset iff `partDiagram hP` does under pullback. -/
theorem isPartAlternatingShadingSubset_iff (hP : L.IsConnectedlyReduciblePart P)
    (shaded : L.Region → Bool) (target : Bool) : L.IsPartAlternatingShadingSubset P shaded target ↔
      (partDiagram hP).IsAlternatingShadingSubset (shaded ∘ partRegionEmb hP) target := by
  classical
  rw [L.isPartAlternatingShadingSubset_iff, (partDiagram hP).isAlternatingShadingSubset_iff]
  refine ⟨fun ⟨sign, hSign⟩ ↦ ⟨sign ∘ partRegionEmb hP,
    (isPartAlternatingSigning_iff hP shaded target sign).mp hSign⟩, fun ⟨sign', hSign'⟩ ↦ ?_⟩
  let sign : L.Region → Bool := fun r ↦
    if h : ∃ r', partRegionEmb hP r' = r then sign' h.choose else false
  have hcomp : sign ∘ partRegionEmb hP = sign' := by
    ext r'; have hex : ∃ r'', partRegionEmb hP r'' = partRegionEmb hP r' := ⟨r', rfl⟩
    dsimp only [Function.comp_apply, sign]; simp only [hex, ↓reduceDIte]
    exact congrArg sign' ((partRegionEmb hP).injective hex.choose_spec)
  exact ⟨sign, (isPartAlternatingSigning_iff hP shaded target sign).mpr (hcomp ▸ hSign')⟩

end PartDiagramAndRegions

section PartGameRestriction

variable {n : ℕ} {L : PlanarLinkDiagram n} {P : Set (DiagramEdge L.code)} {k : ℕ∞}

private noncomputable def compGameRestrict (G : GameVersion L k) :
    (c : DiagramComponent (reduceToReduced L).diagram.code) → GameVersion (compDiagram L c) k
  | .inl o => (G.reduceRestrict (reduceToReduced L)).componentRestrict o
  | .inr _ =>
    { increment := fun i ↦ Fin.elim0 i
      zero_of_not_incident := fun i ↦ Fin.elim0 i
      irreducible_spec := fun i ↦ Fin.elim0 i
      reducible_oneSide_spec := fun i ↦ Fin.elim0 i }
private theorem isNullPattern_compGameRestrict (G : GameVersion L k)
    (c : DiagramComponent (reduceToReduced L).diagram.code) {p : PushPattern L k}
    (hp : IsNullPattern (gameMatrix G) p) :
    IsNullPattern (gameMatrix (compGameRestrict G c)) (p ∘ compRegionEmb L c) := by
  rcases c with o | _
  · exact isNullPattern_componentRestrict (G.reduceRestrict (reduceToReduced L)) o
      (isNullPattern_reduceRestrict G (reduceToReduced L) hp)
  · rw [isNullPattern_iff]; ext i; exact Fin.elim0 i

/-- Restriction of `G : GameVersion L k` to the reduced component diagram `partDiagram hP`. -/
noncomputable def GameVersion.partRestrict (G : GameVersion L k)
    (hP : L.IsConnectedlyReduciblePart P) : GameVersion (partDiagram hP) k :=
  compGameRestrict G (connectedlyReduciblePartEquiv L ⟨P, hP⟩)
/-- Restricting any null pattern of `gameMatrix G` gives a null pattern of `G.partRestrict hP`. -/
theorem isNullPattern_partRestrict (G : GameVersion L k) (hP : L.IsConnectedlyReduciblePart P)
    {p : PushPattern L k} (hp : IsNullPattern (gameMatrix G) p) :
    IsNullPattern (gameMatrix (G.partRestrict hP)) (p ∘ partRegionEmb hP) :=
  isNullPattern_compGameRestrict G (connectedlyReduciblePartEquiv L ⟨P, hP⟩) hp
/-- On any knot diagram `L`, null-pattern restriction to `partDiagram hP` is injective. -/
theorem nullPattern_eq_of_partRestrict_eq (hKnot : L.IsKnotDiagram)
    (hP : L.IsConnectedlyReduciblePart P) (G : GameVersion L k) {ℓ₁ ℓ₂ : PushPattern L k}
    (hℓ₁ : IsNullPattern (gameMatrix G) ℓ₁) (hℓ₂ : IsNullPattern (gameMatrix G) ℓ₂)
    (heq : ℓ₁ ∘ partRegionEmb hP = ℓ₂ ∘ partRegionEmb hP) : ℓ₁ = ℓ₂ := by
  obtain ⟨sh', hSh'⟩ := (partDiagram hP).exists_isCheckerboardShading
  obtain ⟨r₁', r₂', hadj', _, _⟩ :=
    exists_regionAdj_shaded_unshaded (partDiagram_isKnotDiagram hKnot hP) hSh'
  exact nullPattern_eq_of_eq_on_regionAdj hKnot G hℓ₁ hℓ₂
    ((partRegionEmb_regionAdj_iff hP).mp hadj') (congrFun heq r₁') (congrFun heq r₂')
/-- For `2 ≤ k ≤ ∞` on a knot diagram `L`, every null pattern on `partDiagram hP` extends to `L`. -/
theorem exists_nullPattern_partRestrict_eq (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram)
    (hP : L.IsConnectedlyReduciblePart P) (G : GameVersion L k)
    {ℓ' : PushPattern (partDiagram hP) k}
    (hℓ' : IsNullPattern (gameMatrix (G.partRestrict hP)) ℓ') :
    ∃ ℓ : PushPattern L k, IsNullPattern (gameMatrix G) ℓ ∧ ℓ ∘ partRegionEmb hP = ℓ' := by
  have hKnot' := partDiagram_isKnotDiagram hKnot hP
  obtain ⟨sh', hSh'⟩ := (partDiagram hP).exists_isCheckerboardShading
  obtain ⟨r₁', r₂', hadj', _, _⟩ := exists_regionAdj_shaded_unshaded hKnot' hSh'
  obtain ⟨ℓ, ⟨hℓ, h₁, h₂⟩, _⟩ := existsUnique_nullPattern_of_regionAdj_values hk hKnot G
    ((partRegionEmb_regionAdj_iff hP).mp hadj') (ℓ' r₁') (ℓ' r₂')
  exact ⟨ℓ, hℓ, nullPattern_eq_of_eq_on_regionAdj hKnot' (G.partRestrict hP)
    (isNullPattern_partRestrict G hP hℓ) hℓ' hadj' h₁ h₂⟩
/-- Bijection between null patterns of `gameMatrix G` and null patterns of `G.partRestrict hP`. -/
noncomputable def nullPatternPartEquiv (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram)
    (hP : L.IsConnectedlyReduciblePart P) (G : GameVersion L k) :
    {ℓ : PushPattern L k // IsNullPattern (gameMatrix G) ℓ} ≃
      {ℓ' : PushPattern (partDiagram hP) k // IsNullPattern (gameMatrix (G.partRestrict hP)) ℓ'} :=
  Equiv.ofBijective (fun ℓ ↦ ⟨ℓ.1 ∘ partRegionEmb hP, isNullPattern_partRestrict G hP ℓ.2⟩)
    ⟨fun ℓ₁ ℓ₂ h ↦ Subtype.ext (nullPattern_eq_of_partRestrict_eq hKnot hP G ℓ₁.2 ℓ₂.2
      (congrArg Subtype.val h)), fun ℓ' ↦ by
      obtain ⟨ℓ, hℓ, heq⟩ := exists_nullPattern_partRestrict_eq hk hKnot hP G ℓ'.2
      exact ⟨⟨ℓ, hℓ⟩, Subtype.ext heq⟩⟩
/-- Applying `nullPatternPartEquiv` restricts the push pattern along `partRegionEmb hP`. -/
@[simp] theorem nullPatternPartEquiv_apply_coe (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram)
    (hP : L.IsConnectedlyReduciblePart P) (G : GameVersion L k)
    (ℓ : {ℓ : PushPattern L k // IsNullPattern (gameMatrix G) ℓ}) :
    (nullPatternPartEquiv hk hKnot hP G ℓ).1 = ℓ.1 ∘ partRegionEmb hP := by rfl

/-- Preimage of `S : Finset L.Region` in `(partDiagram hP).Region` under `partRegionEmb hP`. -/
noncomputable def partRegionPreimage (hP : L.IsConnectedlyReduciblePart P) (S : Finset L.Region) :
    Finset (partDiagram hP).Region := Finset.univ.filter (fun r' ↦ partRegionEmb hP r' ∈ S)
/-- Definitional equation for `partRegionPreimage`. -/
theorem partRegionPreimage_def (hP : L.IsConnectedlyReduciblePart P) (S : Finset L.Region) :
    partRegionPreimage hP S = Finset.univ.filter (fun r' ↦ partRegionEmb hP r' ∈ S) := by rfl
/-- Membership characterization for `partRegionPreimage`. -/
@[simp] theorem mem_partRegionPreimage (hP : L.IsConnectedlyReduciblePart P) (S : Finset L.Region)
    (r' : (partDiagram hP).Region) : r' ∈ partRegionPreimage hP S ↔ partRegionEmb hP r' ∈ S := by
  rw [partRegionPreimage_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ r')
/-- When every region in `S` meets `P`, `(partRegionPreimage hP S).card = S.card`. -/
theorem card_partRegionPreimage (hP : L.IsConnectedlyReduciblePart P) {S : Finset L.Region}
    (hSP : ∀ r ∈ S, L.PartHasRegion P r) : (partRegionPreimage hP S).card = S.card := by
  have hmap : (partRegionPreimage hP S).map (partRegionEmb hP) = S := by
    ext r; rw [Finset.mem_map]
    refine ⟨fun ⟨r', hr', heq⟩ ↦ heq ▸ (mem_partRegionPreimage hP S r').mp hr', fun hrS ↦ ?_⟩
    obtain ⟨r', rfl⟩ := (mem_range_partRegionEmb_iff hP r).mpr (hSP r hrS)
    exact ⟨r', (mem_partRegionPreimage hP S r').mpr hrS, rfl⟩
  conv_rhs => rw [← hmap, Finset.card_map]
/-- When every region in `S` meets `P`, `partRegionPreimage hP S` is nonempty iff `S` is. -/
theorem nonempty_partRegionPreimage_iff (hP : L.IsConnectedlyReduciblePart P) {S : Finset L.Region}
    (hSP : ∀ r ∈ S, L.PartHasRegion P r) : (partRegionPreimage hP S).Nonempty ↔ S.Nonempty := by
  rw [← Finset.card_pos, card_partRegionPreimage hP hSP, Finset.card_pos]
/-- Bijection on unpushed null patterns between `L` and `partDiagram hP` for `2 ≤ k ≤ ∞`. -/
noncomputable def unpushedNullPatternsPartEquiv (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram)
    (hP : L.IsConnectedlyReduciblePart P) (G : GameVersion L k) {S : Finset L.Region}
    (hSP : ∀ r ∈ S, L.PartHasRegion P r) :
    UnpushedNullPatterns G S ≃
      UnpushedNullPatterns (G.partRestrict hP) (partRegionPreimage hP S) := by
  let e := nullPatternPartEquiv hk hKnot hP G
  refine
    { toFun x := ⟨(e ⟨x.1, x.2.1⟩).1, (e ⟨x.1, x.2.1⟩).2,
        fun r' hr' ↦ x.2.2 _ ((mem_partRegionPreimage hP S r').mp hr')⟩
      invFun y := ⟨(e.symm ⟨y.1, y.2.1⟩).1, (e.symm ⟨y.1, y.2.1⟩).2, fun r hrS ↦ ?_⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; dsimp only; exact congrArg Subtype.val (e.symm_apply_apply ⟨x.1, x.2.1⟩)
      right_inv := fun y ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.1⟩) }
  obtain ⟨r', rfl⟩ := (mem_range_partRegionEmb_iff hP r).mpr (hSP r hrS)
  have hy := congrFun (congrArg Subtype.val (e.apply_symm_apply ⟨y.1, y.2.1⟩)) r'
  rw [nullPatternPartEquiv_apply_coe, Function.comp_apply] at hy
  exact hy.trans (y.2.2 r' ((mem_partRegionPreimage hP S r').mpr hrS))
/-- Equality of unpushed null-pattern counts on `L` and `partDiagram hP` when `S` meets `P`. -/
theorem card_unpushedNullPatterns_part_eq (hk : 2 ≤ k) (hKnot : L.IsKnotDiagram)
    (hP : L.IsConnectedlyReduciblePart P) (G : GameVersion L k) {S : Finset L.Region}
    (hSP : ∀ r ∈ S, L.PartHasRegion P r) : Nat.card (UnpushedNullPatterns G S) =
      Nat.card (UnpushedNullPatterns (G.partRestrict hP) (partRegionPreimage hP S)) :=
  Nat.card_congr (unpushedNullPatternsPartEquiv hk hKnot hP G hSP)

end PartGameRestriction

section GeneralKnotTheorems

variable {n : ℕ} {L : PlanarLinkDiagram n} {shaded sign : L.Region → Bool}
  {P : Set (DiagramEdge L.code)}

private theorem pKnot (hK : L.IsKnotDiagram) (hP : L.IsConnectedlyReduciblePart P) :
    (partDiagram hP).IsKnotDiagram := partDiagram_isKnotDiagram hK hP
private theorem pRed (hP : L.IsConnectedlyReduciblePart P) : (partDiagram hP).IsReduced :=
  partDiagram_isReduced hP
private theorem pSh (hP : L.IsConnectedlyReduciblePart P) (hSh : L.IsCheckerboardShading shaded) :
    (partDiagram hP).IsCheckerboardShading (shaded ∘ partRegionEmb hP) :=
  isCheckerboardShading_comp_partRegionEmb hP hSh
private theorem pSign (hP : L.IsConnectedlyReduciblePart P)
    (hS : L.IsPartAlternatingSigning P shaded false sign) :
    (partDiagram hP).IsAlternatingSigning (shaded ∘ partRegionEmb hP) false
      (sign ∘ partRegionEmb hP) :=
  (isPartAlternatingSigning_iff hP shaded false sign).mp hS
private theorem neOfSh {r₁ r₂ : L.Region} (h₁ : shaded r₁ = true) (h₂ : shaded r₂ = false) :
    r₁ ≠ r₂ := fun h ↦ Bool.noConfusion (h₁.symm.trans (h ▸ h₂))
private theorem preAll {p : L.Region → Prop} (hP : L.IsConnectedlyReduciblePart P)
    {S : Finset L.Region} (h : ∀ r ∈ S, p r) :
    ∀ r' ∈ partRegionPreimage hP S, p (partRegionEmb hP r') :=
  fun r' hr' ↦ h _ ((mem_partRegionPreimage hP S r').mp hr')
private theorem preNe (hP : L.IsConnectedlyReduciblePart P) {S : Finset L.Region}
    (hSP : ∀ r ∈ S, L.PartHasRegion P r) (hS : S.Nonempty) : (partRegionPreimage hP S).Nonempty :=
  (nonempty_partRegionPreimage_iff hP hSP).mpr hS
private theorem preMem {p : L.Region → Prop} (hP : L.IsConnectedlyReduciblePart P)
    {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r) (hex : ∃ r ∈ S, p r) :
    ∃ r' ∈ partRegionPreimage hP S, p (partRegionEmb hP r') := by
  obtain ⟨r, hrS, hpr⟩ := hex
  obtain ⟨r', rfl⟩ := (mem_range_partRegionEmb_iff hP r).mpr (hSP r hrS)
  exact ⟨r', (mem_partRegionPreimage hP S r').mpr hrS, hpr⟩
private theorem preOpp (hP : L.IsConnectedlyReduciblePart P) {S : Finset L.Region}
    (hSP : ∀ r ∈ S, L.PartHasRegion P r) (hopp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) :
    ∃ r₁' ∈ partRegionPreimage hP S, ∃ r₂' ∈ partRegionPreimage hP S,
      (sign ∘ partRegionEmb hP) r₁' ≠ (sign ∘ partRegionEmb hP) r₂' := by
  obtain ⟨r₁, hr₁S, r₂, hr₂S, hne⟩ := hopp
  obtain ⟨r₁', rfl⟩ := (mem_range_partRegionEmb_iff hP r₁).mpr (hSP r₁ hr₁S)
  obtain ⟨r₂', rfl⟩ := (mem_range_partRegionEmb_iff hP r₂).mpr (hSP r₂ hr₂S)
  exact ⟨r₁', (mem_partRegionPreimage hP S r₁').mpr hr₁S,
    r₂', (mem_partRegionPreimage hP S r₂').mpr hr₂S, hne⟩
private theorem pair_triv {k : ℕ} (hk : 2 ≤ k) (hK : L.IsKnotDiagram)
    (hP : L.IsConnectedlyReduciblePart P) (G : GameVersion L (k : ℕ∞)) {r₁ r₂ : L.Region}
    (hne : r₁ ≠ r₂) (h₁ : L.PartHasRegion P r₁) (h₂ : L.PartHasRegion P r₂)
    (htriv : ∀ r₁' r₂', partRegionEmb hP r₁' = r₁ → partRegionEmb hP r₂' = r₂ →
      ∀ ℓ' : PushPattern (partDiagram hP) (k : ℕ∞),
        IsNullPattern (gameMatrix (G.partRestrict hP)) ℓ' → ℓ' r₁' = 0 → ℓ' r₂' = 0 → ℓ' = 0)
    (c : ColorConfig L (k : ℕ∞)) :
    ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  let S : Finset L.Region := {r₁, r₂}
  obtain ⟨r₁', hr₁'⟩ := (mem_range_partRegionEmb_iff hP r₁).mpr h₁
  obtain ⟨r₂', hr₂'⟩ := (mem_range_partRegionEmb_iff hP r₂).mpr h₂
  have hmem (p : PushPattern L (k : ℕ∞)) : (∀ r ∈ S, p r = 0) ↔ p r₁ = 0 ∧ p r₂ = 0 := by simp [S]
  have hcard : S.card = Fintype.card L.Region - n := by
    rw [Finset.card_pair hne, L.card_region_of_isKnotDiagram hK]; omega
  simpa only [hmem] using (isAlwaysSolvable_and_unique_of_trivial_unpushed_ker hk G S hcard
    fun p hp hpS ↦ nullPattern_eq_of_partRestrict_eq hK hP G hp (by simp)
      (htriv r₁' r₂' hr₁' hr₂' _ (isNullPattern_partRestrict G hP hp)
        (by simpa [hr₁'] using hpS r₁ (by simp [S]))
        (by simpa [hr₂'] using hpS r₂ (by simp [S])))).2 c
private theorem card_part_of_one {k : ℕ} (hk : 2 ≤ k) (hK : L.IsKnotDiagram)
    (hP : L.IsConnectedlyReduciblePart P) (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region}
    (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (h1 : Nat.card (UnpushedNullPatterns (G.partRestrict hP) (partRegionPreimage hP S)) = 1) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card) := by
  have hk' : (2 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
  rw [card_solvableWithoutPushing_eq hk G S, L.card_region_of_isKnotDiagram hK,
    card_unpushedNullPatterns_part_eq hk' hK hP G hSP, h1, Nat.div_one]
private theorem card_part_of_k {k : ℕ} (hk : 2 ≤ k) (hK : L.IsKnotDiagram)
    (hP : L.IsConnectedlyReduciblePart P) (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region}
    (hSP : ∀ r ∈ S, L.PartHasRegion P r) (hle : S.card ≤ n + 1)
    (hk_card : Nat.card (UnpushedNullPatterns (G.partRestrict hP) (partRegionPreimage hP S)) = k) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 1 - S.card) := by
  have hk' : (2 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
  rw [card_solvableWithoutPushing_eq hk G S, L.card_region_of_isKnotDiagram hK,
    card_unpushedNullPatterns_part_eq hk' hK hP G hSP, hk_card,
    show n + 2 - S.card = (n + 1 - S.card) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by omega)]

/-- Unique $\mathbb{Z}_2$ solvability avoiding shaded `r₁` and unshaded `r₂` meeting `P`. -/
theorem existsUnique_solvingPattern_part_zmod2_shaded_unshaded (hK : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) (hP : L.IsConnectedlyReduciblePart P)
    (G : GameVersion L 2) {r₁ r₂ : L.Region} (h₁ : L.PartHasRegion P r₁)
    (h₂ : L.PartHasRegion P r₂) (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (c : ColorConfig L 2) :
    ∃! p : PushPattern L 2, IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 :=
  pair_triv (k := 2) (by decide) hK hP G (neOfSh hr₁ hr₂) h₁ h₂ (fun _ _ e₁ e₂ _ hℓ' z₁ z₂ ↦
    eq_zero_of_isNullPattern_zmod2_shaded_unshaded (pKnot hK hP) (pRed hP) (pSh hP hSh)
      (G.partRestrict hP) hℓ' (by simpa [e₁] using hr₁) (by simpa [e₂] using hr₂) z₁ z₂) c
/-- Over $\mathbb{Z}_2$, mixed `S` meeting `P` gives `2 ^ (n + 2 - S.card)` configurations. -/
theorem card_solvableWithoutPushing_part_zmod2_mixed (hK : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) (hP : L.IsConnectedlyReduciblePart P)
    (G : GameVersion L 2) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hsh : ∃ r₁ ∈ S, shaded r₁ = true) (hun : ∃ r₂ ∈ S, shaded r₂ = false) :
    Nat.card (SolvableWithoutPushing G S) = 2 ^ (n + 2 - S.card) :=
  card_part_of_one (k := 2) (by decide) hK hP G hSP
    (card_unpushedNullPatterns_zmod2_mixed (pKnot hK hP) (pRed hP) (pSh hP hSh)
      (G.partRestrict hP) (preMem hP hSP hsh) (preMem hP hSP hun))
/-- Over $\mathbb{Z}_2$, nonempty shaded `S` in `P` gives `2 ^ (n + 1 - S.card)` configurations. -/
theorem card_solvableWithoutPushing_part_zmod2_shaded (hK : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) (hP : L.IsConnectedlyReduciblePart P)
    (G : GameVersion L 2) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hS : S.Nonempty) (hsh : ∀ r ∈ S, shaded r = true) :
    Nat.card (SolvableWithoutPushing G S) = 2 ^ (n + 1 - S.card) :=
  card_part_of_k (k := 2) (by decide) hK hP G hSP (card_le_add_one_of_forall_shaded hK hSh hsh)
    (card_unpushedNullPatterns_zmod2_shaded (pKnot hK hP) (pRed hP) (pSh hP hSh) (G.partRestrict hP)
      (preNe hP hSP hS) (preAll hP hsh))
/-- Over $\mathbb{Z}_2$, nonempty unshaded `S` in `P` gives `2 ^ (n + 1 - S.card)` configs. -/
theorem card_solvableWithoutPushing_part_zmod2_unshaded (hK : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) (hP : L.IsConnectedlyReduciblePart P)
    (G : GameVersion L 2) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hS : S.Nonempty) (hun : ∀ r ∈ S, shaded r = false) :
    Nat.card (SolvableWithoutPushing G S) = 2 ^ (n + 1 - S.card) :=
  card_solvableWithoutPushing_part_zmod2_shaded hK hSh.flip hP G hSP hS
    fun r hr ↦ by simp [hun r hr]
/-- Unique $\mathbb{Z}_{2^m}$ (`1 ≤ m`) solvability avoiding shaded `r₁`, unshaded `r₂` in `P`. -/
theorem existsUnique_solvingPattern_part_two_pow_shaded_unshaded (hK : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) (hP : L.IsConnectedlyReduciblePart P) {m : ℕ}
    (hm : 1 ≤ m) (G : GameVersion L ((2 ^ m : ℕ) : ℕ∞)) {r₁ r₂ : L.Region}
    (h₁ : L.PartHasRegion P r₁) (h₂ : L.PartHasRegion P r₂) (hr₁ : shaded r₁ = true)
    (hr₂ : shaded r₂ = false) (c : ColorConfig L ((2 ^ m : ℕ) : ℕ∞)) :
    ∃! p : PushPattern L ((2 ^ m : ℕ) : ℕ∞), IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 :=
  pair_triv (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm) hK hP G (neOfSh hr₁ hr₂) h₁ h₂
    (fun _ _ e₁ e₂ _ hℓ' z₁ z₂ ↦ eq_zero_of_isNullPattern_two_pow (pKnot hK hP) (pRed hP)
      (pSh hP hSh) m (G.partRestrict hP) hℓ' (by simpa [e₁] using hr₁) (by simpa [e₂] using hr₂)
      z₁ z₂) c
/-- Unique $\mathbb{Z}_k$ (`2 ≤ k`) solvability when `regionDist r₁ r₂ < smallestOddPrimeFactor k`.
-/
theorem existsUnique_solvingPattern_part_lt_smallestOddPrimeFactor (hK : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) (hP : L.IsConnectedlyReduciblePart P) {k : ℕ}
    (hk : 2 ≤ k) (G : GameVersion L (k : ℕ∞)) {r₁ r₂ : L.Region} (h₁ : L.PartHasRegion P r₁)
    (h₂ : L.PartHasRegion P r₂) (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (hd : L.regionDist r₁ r₂ < smallestOddPrimeFactor k) (c : ColorConfig L (k : ℕ∞)) :
    ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 :=
  pair_triv hk hK hP G (neOfSh hr₁ hr₂) h₁ h₂ (fun r₁' r₂' e₁ e₂ _ hℓ' z₁ z₂ ↦
    eq_zero_of_isNullPattern_lt_smallestOddPrimeFactor (pKnot hK hP) (pRed hP) (pSh hP hSh)
      (G.partRestrict hP) hℓ' (by simpa [e₁] using hr₁) (by simpa [e₂] using hr₂)
      (by rwa [partRegionEmb_regionDist hP r₁' r₂', e₁, e₂]) z₁ z₂) c
/-- Unified finite-$k$ solvability (`2 ≤ k`) for shaded `r₁` and unshaded `r₂` meeting `P`. -/
theorem existsUnique_solvingPattern_part_two_pow_or_lt_smallestOddPrimeFactor (hK : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) (hP : L.IsConnectedlyReduciblePart P) {k : ℕ}
    (hk : 2 ≤ k) (G : GameVersion L (k : ℕ∞)) {r₁ r₂ : L.Region} (h₁ : L.PartHasRegion P r₁)
    (h₂ : L.PartHasRegion P r₂) (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (h : (∃ m : ℕ, k = 2 ^ m) ∨ L.regionDist r₁ r₂ < smallestOddPrimeFactor k)
    (c : ColorConfig L (k : ℕ∞)) :
    ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  rcases h with ⟨m, rfl⟩ | hd
  · exact existsUnique_solvingPattern_part_two_pow_shaded_unshaded hK hSh hP
      (by rcases m with _ | m <;> omega) G h₁ h₂ hr₁ hr₂ c
  · exact existsUnique_solvingPattern_part_lt_smallestOddPrimeFactor hK hSh hP hk G h₁ h₂ hr₁ hr₂
      hd c
private theorem eq_zero_part_alt {k : ℕ∞} (hK : L.IsKnotDiagram)
    (hSh : L.IsCheckerboardShading shaded) (hP : L.IsConnectedlyReduciblePart P)
    (hSg : L.IsPartAlternatingSigning P shaded false sign) (G : GameVersion L k)
    {ℓ : PushPattern L k} (hℓ : IsNullPattern (gameMatrix G) ℓ) {r₁ r₂ : L.Region}
    (h₁ : L.PartHasRegion P r₁) (h₂ : L.PartHasRegion P r₂) (hr₁ : shaded r₁ = true)
    (hr₂ : shaded r₂ = false) (z₁ : ℓ r₁ = 0) (z₂ : ℓ r₂ = 0) : ℓ = 0 := by
  obtain ⟨r₁', rfl⟩ := (mem_range_partRegionEmb_iff hP r₁).mpr h₁
  obtain ⟨r₂', rfl⟩ := (mem_range_partRegionEmb_iff hP r₂).mpr h₂
  exact nullPattern_eq_of_partRestrict_eq hK hP G hℓ (by simp)
    (eq_zero_of_isNullPattern_alternating_shaded_unshaded (pKnot hK hP) (pRed hP) (pSh hP hSh)
      (pSign hP hSg) (G.partRestrict hP) (isNullPattern_partRestrict G hP hℓ) hr₁ hr₂ z₁ z₂)
/-- Unique solvability for all `2 ≤ k ≤ ∞` when `P` has alternatingly signed unshaded regions. -/
theorem existsUnique_solvingPattern_part_alternating_shaded_unshaded {k : ℕ∞} (hk : 2 ≤ k)
    (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hSg : L.IsPartAlternatingSigning P shaded false sign)
    (G : GameVersion L k) {r₁ r₂ : L.Region} (h₁ : L.PartHasRegion P r₁)
    (h₂ : L.PartHasRegion P r₂) (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (c : ColorConfig L k) :
    ∃! p : PushPattern L k, IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  classical
  let S : Finset L.Region := {r₁, r₂}; have hS : S.card = 2 := Finset.card_pair (neOfSh hr₁ hr₂)
  have hmem (p : PushPattern L k) : (∀ r ∈ S, p r = 0) ↔ p r₁ = 0 ∧ p r₂ = 0 := by simp [S]
  simpa only [hmem] using unique_solvingPattern_without_pushing_pair hk hK G hS
    (fun p hp hpS ↦ eq_zero_part_alt hK hSh hP hSg G hp h₁ h₂ hr₁ hr₂
      (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S])))
    (fun ht q _ p hp hpS ↦ eq_zero_part_alt hK hSh hP hSg ((ht ▸ G : GameVersion L ⊤).modCast q)
      hp h₁ h₂ hr₁ hr₂ (hpS r₁ (by simp [S])) (hpS r₂ (by simp [S]))) c
/-- Solvability for `L.IsPartAlternatingShadingSubset P shaded false` across all `2 ≤ k ≤ ∞`. -/
theorem existsUnique_solvingPattern_of_isPartAlternatingShadingSubset_false {k : ℕ∞} (hk : 2 ≤ k)
    (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hAlt : L.IsPartAlternatingShadingSubset P shaded false)
    (G : GameVersion L k) {r₁ r₂ : L.Region} (h₁ : L.PartHasRegion P r₁)
    (h₂ : L.PartHasRegion P r₂) (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (c : ColorConfig L k) :
    ∃! p : PushPattern L k, IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 :=
  let ⟨_, hs⟩ := L.isPartAlternatingShadingSubset_iff.mp hAlt
  existsUnique_solvingPattern_part_alternating_shaded_unshaded hk hK hSh hP hs G h₁ h₂ hr₁ hr₂ c
/-- Symmetric shaded-subset solvability for `L.IsPartAlternatingShadingSubset P shaded true`. -/
theorem existsUnique_solvingPattern_of_isPartAlternatingShadingSubset_true {k : ℕ∞} (hk : 2 ≤ k)
    (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hAlt : L.IsPartAlternatingShadingSubset P shaded true)
    (G : GameVersion L k) {r₁ r₂ : L.Region} (h₁ : L.PartHasRegion P r₁)
    (h₂ : L.PartHasRegion P r₂) (hr₁ : shaded r₁ = true) (hr₂ : shaded r₂ = false)
    (c : ColorConfig L k) :
    ∃! p : PushPattern L k, IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 := by
  obtain ⟨p, ⟨hp, z₂, z₁⟩, hu⟩ :=
    existsUnique_solvingPattern_of_isPartAlternatingShadingSubset_false hk hK hSh.flip hP
      ((isPartAlternatingShadingSubset_flip_iff L P shaded true).mpr hAlt) G h₂ h₁
      (by simp [hr₂]) (by simp [hr₁]) c
  exact ⟨p, ⟨hp, z₁, z₂⟩, fun q ⟨hq, q₁, q₂⟩ ↦ hu q ⟨hq, q₂, q₁⟩⟩
/-- Unique solvability for odd `2 ≤ k` avoiding oppositely signed unshaded `r₁, r₂` meeting `P`. -/
theorem existsUnique_solvingPattern_part_alternating_unshaded_opp_odd {k : ℕ} (hk : 2 ≤ k)
    (hOdd : Odd k) (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hSg : L.IsPartAlternatingSigning P shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {r₁ r₂ : L.Region} (h₁ : L.PartHasRegion P r₁)
    (h₂ : L.PartHasRegion P r₂) (hr₁ : shaded r₁ = false) (hr₂ : shaded r₂ = false)
    (hopp : sign r₁ ≠ sign r₂) (c : ColorConfig L (k : ℕ∞)) :
    ∃! p : PushPattern L (k : ℕ∞), IsSolvingPattern G c p ∧ p r₁ = 0 ∧ p r₂ = 0 :=
  pair_triv hk hK hP G (fun h ↦ hopp (congrArg sign h)) h₁ h₂ (fun _ _ e₁ e₂ _ hℓ' z₁ z₂ ↦
    eq_zero_of_isNullPattern_alternating_unshaded_opp_odd hOdd (pKnot hK hP) (pRed hP) (pSh hP hSh)
      (pSign hP hSg) (G.partRestrict hP) hℓ' (by simpa [e₁] using hr₁) (by simpa [e₂] using hr₂)
      (by simpa [Function.comp_apply, e₁, e₂] using hopp) z₁ z₂) c
/-- Mixed `S` in `P` gives `k ^ (n + 2 - S.card)` solvable configurations for finite `2 ≤ k`. -/
theorem card_solvableWithoutPushing_part_alternating_mixed {k : ℕ} (hk : 2 ≤ k)
    (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hSg : L.IsPartAlternatingSigning P shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hShS : ∃ r₁ ∈ S, shaded r₁ = true) (hUnS : ∃ r₂ ∈ S, shaded r₂ = false) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card) :=
  card_part_of_one hk hK hP G hSP
    (card_unpushedNullPatterns_alternating_mixed (pKnot hK hP) (pRed hP) (pSh hP hSh)
      (pSign hP hSg) (G.partRestrict hP) (preMem hP hSP hShS) (preMem hP hSP hUnS))
/-- Nonempty shaded `S` in `P` gives `k ^ (n + 1 - S.card)` solvable configurations (`2 ≤ k`). -/
theorem card_solvableWithoutPushing_part_alternating_shaded {k : ℕ} (hk : 2 ≤ k)
    (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hSg : L.IsPartAlternatingSigning P shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hS : S.Nonempty) (hsh : ∀ r ∈ S, shaded r = true) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 1 - S.card) :=
  card_part_of_k hk hK hP G hSP (card_le_add_one_of_forall_shaded hK hSh hsh)
    (card_unpushedNullPatterns_alternating_shaded hk (pKnot hK hP) (pRed hP) (pSh hP hSh)
      (pSign hP hSg) (G.partRestrict hP) (preNe hP hSP hS) (preAll hP hsh))
/-- Nonempty same-sign unshaded `S` in `P` gives `k ^ (n + 1 - S.card)` configurations (`2 ≤ k`). -/
theorem card_solvableWithoutPushing_part_alternating_unshaded_same_sign {k : ℕ} (hk : 2 ≤ k)
    (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hSg : L.IsPartAlternatingSigning P shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hS : S.Nonempty) (hun : ∀ r ∈ S, shaded r = false)
    (hsame : ∃ b₀ : Bool, ∀ r ∈ S, sign r = b₀) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 1 - S.card) :=
  let ⟨b₀, hb₀⟩ := hsame
  card_part_of_k hk hK hP G hSP (card_le_add_one_of_forall_unshaded hK hSh hun)
    (card_unpushedNullPatterns_alternating_unshaded_same_sign hk (pKnot hK hP) (pRed hP)
      (pSh hP hSh) (pSign hP hSg) (G.partRestrict hP) (preNe hP hSP hS) (preAll hP hun)
      ⟨b₀, preAll hP hb₀⟩)
/-- For odd `2 ≤ k`, oppositely signed unshaded `S` in `P` gives `k ^ (n + 2 - S.card)`. -/
theorem card_solvableWithoutPushing_part_alternating_unshaded_opp_odd {k : ℕ} (hk : 2 ≤ k)
    (hOdd : Odd k) (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hSg : L.IsPartAlternatingSigning P shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hun : ∀ r ∈ S, shaded r = false) (hopp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card) :=
  card_part_of_one hk hK hP G hSP (card_unpushedNullPatterns_alternating_unshaded_opp_odd hOdd
    (pKnot hK hP) (pRed hP) (pSh hP hSh) (pSign hP hSg) (G.partRestrict hP) (preAll hP hun)
    (preOpp hP hSP hopp))
private theorem card_unpushed_opp_even {k : ℕ} (hk : 2 ≤ k) (hEven : Even k)
    (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hSg : L.IsPartAlternatingSigning P shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hun : ∀ r ∈ S, shaded r = false) (hopp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) :
    Nat.card (UnpushedNullPatterns G S) = 2 := by
  have hk' : (2 : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hk
  rw [card_unpushedNullPatterns_part_eq hk' hK hP G hSP]
  exact card_unpushedNullPatterns_alternating_unshaded_opp_even hk hEven (pKnot hK hP) (pRed hP)
    (pSh hP hSh) (pSign hP hSg) (G.partRestrict hP) (preAll hP hun) (preOpp hP hSP hopp)
/-- Divisibility `2 ∣ k ^ (n + 2 - S.card)` for even `2 ≤ k` on oppositely signed unshaded `S`. -/
theorem two_dvd_pow_of_part_alternating_unshaded_opp_even {k : ℕ} (hk : 2 ≤ k) (hEven : Even k)
    (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hSg : L.IsPartAlternatingSigning P shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hun : ∀ r ∈ S, shaded r = false) (hopp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) :
    2 ∣ k ^ (n + 2 - S.card) := by
  have hdvd := dvd_pow_card_unpushedNullPatterns hk G S
  rwa [card_unpushed_opp_even hk hEven hK hSh hP hSg G hSP hun hopp,
    L.card_region_of_isKnotDiagram hK] at hdvd
/-- For even `2 ≤ k`, oppositely signed unshaded `S` in `P` gives `k ^ (n + 2 - S.card) / 2`. -/
theorem card_solvableWithoutPushing_part_alternating_unshaded_opp_even {k : ℕ} (hk : 2 ≤ k)
    (hEven : Even k) (hK : L.IsKnotDiagram) (hSh : L.IsCheckerboardShading shaded)
    (hP : L.IsConnectedlyReduciblePart P) (hSg : L.IsPartAlternatingSigning P shaded false sign)
    (G : GameVersion L (k : ℕ∞)) {S : Finset L.Region} (hSP : ∀ r ∈ S, L.PartHasRegion P r)
    (hun : ∀ r ∈ S, shaded r = false) (hopp : ∃ r₁ ∈ S, ∃ r₂ ∈ S, sign r₁ ≠ sign r₂) :
    Nat.card (SolvableWithoutPushing G S) = k ^ (n + 2 - S.card) / 2 := by
  rw [card_solvableWithoutPushing_eq hk G S, L.card_region_of_isKnotDiagram hK,
    card_unpushed_opp_even hk hEven hK hSh hP hSg G hSP hun hopp]

end GeneralKnotTheorems

section ReducibleKnotBenchmark

/-- Four-crossing PD-code obtained from `rightHandedTrefoilPDCode` via a Reidemeister-I kink. -/
def trefoilWithKinkCode : PDCode 4 := rightHandedTrefoilPDCode.toPDCode.reidemeisterOne 0 false
/-- Definitional equation for `trefoilWithKinkCode`. -/
theorem trefoilWithKinkCode_def :
    trefoilWithKinkCode = rightHandedTrefoilPDCode.toPDCode.reidemeisterOne 0 false := by rfl
/-- Canonical $4$-crossing planar knot diagram of the right-handed trefoil with a kink. -/
noncomputable def trefoilWithKinkPlanarDiagram : PlanarLinkDiagram 4 :=
  PlanarLinkDiagram.ofPlanarKnot trefoilWithKinkCode
    ((PDCode.isPlanar_reidemeisterOne (D := rightHandedTrefoilPDCode.toPDCode) (h := 0)
      (b := false)).mpr isPlanar_rightHandedTrefoilPDCode)
    (by rw [trefoilWithKinkCode_def, PDCode.componentCount_eq,
          PDCode.crossingComponentCount_reidemeisterOne,
          PDCode.reidemeisterOne_crossinglessComponentCount, ← PDCode.componentCount_eq]
        exact rightHandedTrefoilPDCode_componentCount)
/-- `trefoilWithKinkPlanarDiagram` is a knot diagram. -/
theorem trefoilWithKinkPlanarDiagram_isKnotDiagram :
    trefoilWithKinkPlanarDiagram.IsKnotDiagram := PlanarLinkDiagram.isKnotDiagram_ofPlanarKnot _ _ _
/-- The kink at `Fin.last 3` is a reducible crossing of `trefoilWithKinkPlanarDiagram`. -/
theorem trefoilWithKinkPlanarDiagram_isReducibleCrossing_last :
    trefoilWithKinkPlanarDiagram.IsReducibleCrossing (Fin.last 3) := by
  have hlast := PDCode.face_reidemeisterOne_last rightHandedTrefoilPDCode.toPDCode 0 false
  rw [trefoilWithKinkPlanarDiagram.isReducibleCrossing_iff_cornerRegion]; right
  exact trefoilWithKinkPlanarDiagram.cornerRegion_eq_iff_face_eq.mpr
    (hlast.2.1.trans hlast.2.2.symm)
/-- `trefoilWithKinkPlanarDiagram` is not reduced. -/
theorem not_isReduced_trefoilWithKinkPlanarDiagram : ¬ trefoilWithKinkPlanarDiagram.IsReduced :=
  fun h ↦ trefoilWithKinkPlanarDiagram.isReduced_iff.mp h (Fin.last 3)
    trefoilWithKinkPlanarDiagram_isReducibleCrossing_last

private theorem isIrreducibleCrossing_trefoilWithKink_iff (v : Fin 4) :
    trefoilWithKinkPlanarDiagram.IsIrreducibleCrossing v ↔ v ≠ Fin.last 3 := by
  refine ⟨fun hirr hlast ↦ hirr (hlast ▸ trefoilWithKinkPlanarDiagram_isReducibleCrossing_last),
    fun hne hred ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
  apply trefoilPlanarDiagram.isReduced_iff.mp trefoilPlanarDiagram_isReduced i
  have hcr (s : Fin 4) : trefoilWithKinkPlanarDiagram.cornerRegion i.castSucc s =
      trefoilWithKinkPlanarDiagram.cornerRegion i.castSucc (s + 2) ↔
      trefoilPlanarDiagram.cornerRegion i s = trefoilPlanarDiagram.cornerRegion i (s + 2) := by
    rw [trefoilWithKinkPlanarDiagram.cornerRegion_eq_iff_face_eq,
      trefoilPlanarDiagram.cornerRegion_eq_iff_face_eq]
    change trefoilWithKinkCode.face (trefoilWithKinkCode.crossing i.castSucc s) =
      trefoilWithKinkCode.face (trefoilWithKinkCode.crossing i.castSucc (s + 2)) ↔
      rightHandedTrefoilPDCode.toPDCode.face (rightHandedTrefoilPDCode.toPDCode.crossing i s) =
      rightHandedTrefoilPDCode.toPDCode.face (rightHandedTrefoilPDCode.toPDCode.crossing i (s + 2))
    simp only [PDCode.crossing_apply, PDCode.crossingSlotEquiv_succ_castSucc,
      trefoilWithKinkCode_def, PDCode.reidemeisterOne_crossing_castSucc, PDCode.face_eq_face_iff,
      PDCode.sameCycle_facePerm_reidemeisterOne_inl]
  rw [PlanarLinkDiagram.isReducibleCrossing_iff_cornerRegion] at hred ⊢
  exact hred.imp (hcr 0).mp (hcr 1).mp

private theorem alternating_of_reduced_three {m : ℕ} (hm : m = 3) {K : PlanarLinkDiagram m}
    (hKnotK : K.IsKnotDiagram) (hRedK : K.IsReduced) {shK : K.Region → Bool}
    (hShK : K.IsCheckerboardShading shK) :
    K.IsAlternatingShadingSubset shK false ∨ K.IsAlternatingShadingSubset shK true := by
  subst hm
  have halt (b : Bool) (hcard : (Finset.univ.filter (fun r : K.Region ↦ shK r = b)).card = 2) :
      K.IsAlternatingShadingSubset shK b := by
    let U := Finset.univ.filter (fun r : K.Region ↦ shK r = b)
    obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (show 0 < U.card by dsimp [U]; omega)
    refine ⟨fun r ↦ decide (r = r₀), fun i s hs ↦ ?_⟩
    have hinj := K.injective_cornerRegion_of_isIrreducibleCrossing (K.isReduced_iff.mp hRedK i)
    have hxy : K.cornerRegion i s ≠ K.cornerRegion i (s + 2) :=
      fun h ↦ absurd (hinj h) (by fin_cases s <;> decide)
    have hsub : ({K.cornerRegion i s, K.cornerRegion i (s + 2)} : Finset K.Region) ⊆ U := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [hs, hShK.cornerRegion_add_two i s]⟩
    have heqU := Finset.eq_of_subset_of_card_le hsub
      (by dsimp [U]; rw [hcard, Finset.card_pair hxy])
    rw [← heqU, Finset.mem_insert, Finset.mem_singleton] at hr₀
    rcases hr₀ with rfl | rfl <;> [simp [hxy.symm]; simp [hxy]]
  have hinj₀ := K.injective_cornerRegion_of_isIrreducibleCrossing (K.isReduced_iff.mp hRedK 0)
  have hlb (s : Fin 4) : 1 < (Finset.univ.filter
      (fun r : K.Region ↦ shK r = shK (K.cornerRegion 0 s))).card :=
    Finset.one_lt_card.mpr ⟨K.cornerRegion 0 s, by simp, K.cornerRegion 0 (s + 2),
      by simp [hShK.cornerRegion_add_two 0 s], fun h ↦ absurd (hinj₀ h) (by fin_cases s <;> decide)⟩
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset K.Region))
    (fun r ↦ shK r = true)
  have hF : (Finset.univ.filter fun r : K.Region ↦ ¬ shK r = true) =
      Finset.univ.filter (fun r ↦ shK r = false) := by ext r; simp
  rw [hF, Finset.card_univ, K.card_region_of_isKnotDiagram hKnotK] at h1
  have h2T : 1 < (Finset.univ.filter (fun r : K.Region ↦ shK r = true)).card ∧
      1 < (Finset.univ.filter (fun r : K.Region ↦ shK r = false)).card := by
    have hsucc := hShK.cornerRegion_succ 0 0; have h0 := hlb 0; have h1' := hlb (0 + 1)
    cases hb0 : shK (K.cornerRegion 0 0) <;> rw [hb0] at h0 hsucc <;>
      simp only [Bool.not_false, Bool.not_true] at hsucc <;> rw [hsucc] at h1'
    · exact ⟨h1', h0⟩
    · exact ⟨h0, h1'⟩
  rcases (by omega : (Finset.univ.filter (fun r ↦ shK r = false)).card = 2 ∨
      (Finset.univ.filter (fun r ↦ shK r = true)).card = 2) with hf2 | ht2
  · exact .inl (halt false hf2)
  · exact .inr (halt true ht2)

/-- Concrete non-vacuity benchmark on `trefoilWithKinkPlanarDiagram` in the integral Ahara–Suzuki
double-counting game (`k = ⊤`), under standard Lean axioms. -/
theorem trefoilWithKinkPlanarDiagram_exists_part_doubleCounting :
    ∃ (shaded : trefoilWithKinkPlanarDiagram.Region → Bool)
      (P : Set (DiagramEdge trefoilWithKinkPlanarDiagram.code))
      (hP : trefoilWithKinkPlanarDiagram.IsConnectedlyReduciblePart P)
      (r₁ r₂ : trefoilWithKinkPlanarDiagram.Region),
      trefoilWithKinkPlanarDiagram.IsCheckerboardShading shaded ∧ partCrossings hP = 3 ∧
      trefoilWithKinkPlanarDiagram.IsPartAlternatingShadingSubset P shaded false ∧
      trefoilWithKinkPlanarDiagram.PartHasRegion P r₁ ∧
      trefoilWithKinkPlanarDiagram.PartHasRegion P r₂ ∧ shaded r₁ = true ∧ shaded r₂ = false ∧
      ∀ c : ColorConfig trefoilWithKinkPlanarDiagram ⊤,
        ∃! p : PushPattern trefoilWithKinkPlanarDiagram ⊤,
          IsSolvingPattern (GameVersion.doubleCounting trefoilWithKinkPlanarDiagram) c p ∧
            p r₁ = 0 ∧ p r₂ = 0 := by
  classical
  let L₁ := trefoilWithKinkPlanarDiagram; let R := reduceToReduced L₁
  have hR_card : R.crossings = 3 := by
    have hmap : Finset.univ.map ⟨R.crossingEmb, R.crossingEmb_injective⟩ =
        Finset.univ.erase (Fin.last 3) := by
      ext v; simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
        Finset.mem_erase, ne_eq, ← isIrreducibleCrossing_trefoilWithKink_iff]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨hj ▸ R.crossingEmb_irreducible j, trivial⟩,
        fun ⟨hv, _⟩ ↦ R.surj_irreducible v hv⟩
    have hc := congrArg Finset.card hmap
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  let o₀ : R.diagram.code.toPermutationTriple.MonodromyOrbit := Quotient.mk _ ⟨0, by omega⟩
  let P : Set (DiagramEdge L₁.code) := reducedComponentPart L₁ (.inl o₀)
  have hP : L₁.IsConnectedlyReduciblePart P := isConnectedlyReduciblePart_reducedComponentPart L₁ _
  have hcc_eq := R.crossingComponentCount_eq_of_eq
    (crossingComponentCount_eq_card_monodromyOrbit_of_isKnotDiagram
      trefoilWithKinkPlanarDiagram_isKnotDiagram)
  have hp_cross : partCrossings hP = 3 := by
    change compCrossings L₁ (connectedlyReduciblePartEquiv L₁ ⟨P, hP⟩) = 3
    have hc_eq : connectedlyReduciblePartEquiv L₁ ⟨P, hP⟩ = .inl o₀ :=
      (connectedlyReduciblePartEquiv L₁).apply_symm_apply (.inl o₀)
    rw [hc_eq]; change orbitCrossingCount R.diagram.code o₀ = 3
    let _ := Fintype.ofFinite R.diagram.code.toPermutationTriple.MonodromyOrbit
    have hsum := (sum_orbitCrossingCount R.diagram.code).trans hR_card
    suffices huniv : (Finset.univ : Finset _) = {o₀} by rwa [huniv, Finset.sum_singleton] at hsum
    ext o; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; by_contra hne
    have hle : ∑ q ∈ ({o, o₀} : Finset _), orbitCrossingCount R.diagram.code q ≤
        ∑ q : R.diagram.code.toPermutationTriple.MonodromyOrbit,
          orbitCrossingCount R.diagram.code q :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair hne, hsum] at hle
    have h2 (q) : 2 ≤ orbitCrossingCount R.diagram.code q := by
      have hp := orbitCrossingCount_pos R.diagram.code q; by_contra h1
      let K := componentKnotDiagram R.diagram q
      have hinj := K.injective_cornerRegion_of_isIrreducibleCrossing
        (K.isReduced_iff.mp (componentKnotDiagram_isReduced R.isReduced q) ⟨0, hp⟩)
      have hc4 : 4 ≤ Fintype.card K.Region := by simpa using Fintype.card_le_of_injective _ hinj
      have hc3 := K.card_region_of_isKnotDiagram (componentKnotDiagram_isKnotDiagram_of_eq hcc_eq q)
      omega
    have := h2 o; have := h2 o₀; omega
  obtain ⟨sh₀, hSh₀⟩ := L₁.exists_isCheckerboardShading
  obtain ⟨shaded, hSh, hAlt⟩ : ∃ sh : L₁.Region → Bool, L₁.IsCheckerboardShading sh ∧
      L₁.IsPartAlternatingShadingSubset P sh false := by
    rcases alternating_of_reduced_three hp_cross
        (partDiagram_isKnotDiagram trefoilWithKinkPlanarDiagram_isKnotDiagram hP)
        (partDiagram_isReduced hP) (isCheckerboardShading_comp_partRegionEmb hP hSh₀) with hf | ht
    · exact ⟨sh₀, hSh₀, (isPartAlternatingShadingSubset_iff hP sh₀ false).mpr hf⟩
    · exact ⟨fun r ↦ !sh₀ r, hSh₀.flip, (isPartAlternatingShadingSubset_flip_iff L₁ P sh₀ true).mpr
        ((isPartAlternatingShadingSubset_iff hP sh₀ true).mpr ht)⟩
  obtain ⟨r₁', r₂', _, hr₁, hr₂⟩ := exists_regionAdj_shaded_unshaded
    (partDiagram_isKnotDiagram trefoilWithKinkPlanarDiagram_isKnotDiagram hP)
    (isCheckerboardShading_comp_partRegionEmb hP hSh)
  let r₁ := partRegionEmb hP r₁'; let r₂ := partRegionEmb hP r₂'
  have hr₁P : L₁.PartHasRegion P r₁ := (mem_range_partRegionEmb_iff hP r₁).mp ⟨r₁', rfl⟩
  have hr₂P : L₁.PartHasRegion P r₂ := (mem_range_partRegionEmb_iff hP r₂).mp ⟨r₂', rfl⟩
  exact ⟨shaded, P, hP, r₁, r₂, hSh, hp_cross, hAlt, hr₁P, hr₂P, hr₁, hr₂, fun c ↦
    existsUnique_solvingPattern_of_isPartAlternatingShadingSubset_false le_top
      trefoilWithKinkPlanarDiagram_isKnotDiagram hSh hP hAlt
      (GameVersion.doubleCounting L₁) hr₁P hr₂P hr₁ hr₂ c⟩

end ReducibleKnotBenchmark

end Papers.arxiv_2205_03200
