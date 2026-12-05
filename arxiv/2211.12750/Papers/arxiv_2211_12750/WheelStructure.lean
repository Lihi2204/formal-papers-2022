module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Bence Mátravölgyi, Tamás
   Schwarcz, "Weighted exchange distance of basis pairs", arXiv:2211.12750 (v1),
   https://arxiv.org/abs/2211.12750. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Papers.arxiv_2211_12750.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Wheel Graph Colorings and Orientations

This module formalizes graphic matroids of simple graphs, isomorphism transport, the canonical
wheel matroid `wheelMatroid m`, wheel orientations (`WheelOrientation`), spanning trees
(`wheelTree`), and the complete classification and orientation-uniqueness theory of wheel graph
colorings (`isColoring_wheelMatroid_iff`, `wheelOrientationOf`, `wheelBoundaryIndices`,
`wheelIntervalCount`) from Section 2 of Kristóf Bérczi, Bence Mátravölgyi, and Tamás Schwarcz,
*Weighted exchange distance of basis pairs* (`arXiv:2211.12750v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_12750.graphicMatroid`, `Papers.arxiv_2211_12750.graphicMatroidIso`,
  `Papers.arxiv_2211_12750.wheelMatroid`, `Papers.arxiv_2211_12750.wheelNext`,
  `Papers.arxiv_2211_12750.wheelPrev`, `Papers.arxiv_2211_12750.wheelSpoke`,
  `Papers.arxiv_2211_12750.wheelRimEdge`: graphic matroids of simple graphs, isomorphism
  transport, wheel edge decomposition, ground size `2 * m`, rank `m`, and equivalence of
  `IsColoring` and `IsBasisPair`.
- `Papers.arxiv_2211_12750.WheelOrientation`, `Papers.arxiv_2211_12750.wheelTree`,
  `Papers.arxiv_2211_12750.wheelColoring`, `Papers.arxiv_2211_12750.wheelBoundaryIndices`,
  `Papers.arxiv_2211_12750.wheelIntervalCount`, `Papers.arxiv_2211_12750.wheelRedSpokes`,
  `Papers.arxiv_2211_12750.isColoring_wheelMatroid_iff`,
  `Papers.arxiv_2211_12750.wheelOrientationOf`: complete algebraic classification of wheel
  colorings, boundary interval counts, and uniqueness of orientation.

## Source correspondence

In `weighted.tex`:
- Section 2 (`\paragraph{Wheels}`, lines 176–204): `graphicMatroid`, `wheelMatroid`,
  `WheelOrientation`, `wheelTree`, `wheelColoring`, `wheelBoundaryIndices`,
  `wheelIntervalCount`, `wheelRedSpokes`, `isColoring_wheelMatroid_iff`, `wheelOrientationOf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_12750

open Set Matroid
open scoped Graph Sym2 ENNReal

/-! ### 1. Graphic matroid of a `SimpleGraph`, isomorphism transport, and `wheelMatroid` -/

section GraphicAndWheelMatroid

variable {V W : Type*}

/-- Graphic (cycle) matroid of a simple graph `G`, on ground set `G.edgeSet : Set (Sym2 V)`. -/
noncomputable def graphicMatroid (G : SimpleGraph V) : Matroid (Sym2 V) :=
  (Graph.ofSimpleGraph G).cycleMatroid

lemma graphicMatroid_def (G : SimpleGraph V) :
    graphicMatroid G = (Graph.ofSimpleGraph G).cycleMatroid := rfl

@[simp, grind =] theorem graphicMatroid_ground (G : SimpleGraph V) :
    (graphicMatroid G).E = G.edgeSet := by
  simp [graphicMatroid]

@[simp, grind =] theorem graphicMatroid_indep_iff {G : SimpleGraph V} {I : Set (Sym2 V)} :
    (graphicMatroid G).Indep I ↔ I ⊆ G.edgeSet ∧ ((Graph.ofSimpleGraph G).restrict I).IsForest := by
  simp [graphicMatroid]

instance instFinitaryGraphicMatroid (G : SimpleGraph V) : (graphicMatroid G).Finitary := by
  rw [graphicMatroid_def]; infer_instance

private lemma finite_vertexSet_ofSimpleGraph (G : SimpleGraph V) [Finite V] :
    Finite V(Graph.ofSimpleGraph G) := by
  rw [Graph.vertexSet_ofSimpleGraph]; infer_instance

instance instRankFiniteGraphicMatroid (G : SimpleGraph V) [Finite V] :
    (graphicMatroid G).RankFinite := by
  have := finite_vertexSet_ofSimpleGraph G
  rw [graphicMatroid_def]; infer_instance

instance instFiniteGraphicMatroid (G : SimpleGraph V) [Finite V] :
    (graphicMatroid G).Finite := by
  rw [graphicMatroid_def]; infer_instance

private lemma ofSimpleGraph_connected_iff {G : SimpleGraph V} :
    (Graph.ofSimpleGraph G).Connected ↔ G.Connected := by
  rw [← (Graph.toSimpleGraphOfSimpleGraphIso G).connected_iff]
  constructor
  · intro h
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨⟨h.nonempty.some, h.nonempty.some_mem⟩⟩⟩
    exact Graph.toSimpleGraph_reachable_iff.mpr (h.reachable x.2 y.2)
  · intro h
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨(h.nonempty.some : V), trivial⟩, fun x y hx hy ↦ ?_⟩
    exact Graph.toSimpleGraph_reachable_iff.mp (h ⟨x, hx⟩ ⟨y, hy⟩)

/-- For a connected finite simple graph `G`, `(graphicMatroid G).rank = Nat.card V - 1`. -/
theorem graphicMatroid_rank_of_connected {G : SimpleGraph V} [Finite V] (hG : G.Connected) :
    (graphicMatroid G).rank = Nat.card V - 1 := by
  have hV : Finite V(Graph.ofSimpleGraph G) := finite_vertexSet_ofSimpleGraph G
  have hconn : (Graph.ofSimpleGraph G).Connected := ofSimpleGraph_connected_iff.mpr hG
  have hc : (Graph.ofSimpleGraph G).componentCount = 1 :=
    Graph.componentCount_eq_one_iff.mpr hconn
  rw [graphicMatroid_def, Graph.cycleMatroid_rank_eq, Graph.vertexSet_ofSimpleGraph,
    Set.ncard_univ, hc]

/-- On a connected finite simple graph `G`, `B` is a base of `graphicMatroid G` iff
`B ⊆ G.edgeSet`, `((Graph.ofSimpleGraph G).restrict B).Connected`, and
`Nat.card V = B.ncard + 1`. -/
theorem graphicMatroid_isBase_iff_connected_and_ncard {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) {B : Set (Sym2 V)} :
    (graphicMatroid G).IsBase B ↔
      B ⊆ G.edgeSet ∧ ((Graph.ofSimpleGraph G).restrict B).Connected ∧
        Nat.card V = B.ncard + 1 := by
  have hconn : (Graph.ofSimpleGraph G).Connected := ofSimpleGraph_connected_iff.mpr hG
  rw [graphicMatroid_def, hconn.cycleMatroid_isBase_iff, Graph.edgeSet_ofSimpleGraph]
  refine and_congr_right fun hBE ↦ ?_
  let H := (Graph.ofSimpleGraph G).restrict B
  have hHV : V(H) = Set.univ := by simp [H]
  have hHE : E(H) = B := by simp [H, inter_eq_right.mpr hBE]
  have : Finite V(H) := by rw [hHV]; infer_instance
  have : Finite E(H) := by rw [hHE]; exact (Set.toFinite B).to_subtype
  rw [Graph.isSpanningTree_def, and_iff_right (Graph.restrict_isSpanningSubgraph _ B),
    H.isTree_iff_connected_and_ncard_vertexSet_eq, hHV, hHE, Set.ncard_univ]

private lemma sym2_map_mem_edgeSet {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {q : Sym2 V} (hq : q ∈ G.edgeSet) : Sym2.map e q ∈ H.edgeSet := by
  induction q with | h x y => ?_
  exact (H.mem_edgeSet (v := e x) (w := e y)).mpr
    (e.map_rel_iff.mpr ((G.mem_edgeSet (v := x) (w := y)).mp hq))

private lemma sym2_map_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (q : Sym2 V) : Sym2.map e.symm (Sym2.map e q) = q := by
  induction q with
  | h x y =>
    exact congrArg₂ (fun a b ↦ s(a, b)) (e.symm_apply_apply x) (e.symm_apply_apply y)

private def ofSimpleGraphRestrictIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (I : Set (Sym2 V)) :
    Graph.Iso ((Graph.ofSimpleGraph G).restrict I)
      ((Graph.ofSimpleGraph H).restrict (Sym2.map e '' I)) where
  vertexEquiv := (Equiv.Set.univ V).trans (e.toEquiv.trans (Equiv.Set.univ W).symm)
  edgeEquiv :=
    { toFun := fun p ↦ ⟨Sym2.map e p.1,
        ⟨by simpa using sym2_map_mem_edgeSet e (by simpa using p.2.1),
          ⟨p.1, p.2.2, rfl⟩⟩⟩
      invFun := fun p ↦ ⟨Sym2.map e.symm p.1, by
        rcases p with ⟨q, hqE, q₀, hq₀I, rfl⟩
        dsimp only
        rw [sym2_map_symm_apply e q₀]
        have hq₀G : q₀ ∈ G.edgeSet := by
          have h1 := sym2_map_mem_edgeSet e.symm (by simpa using hqE)
          rwa [sym2_map_symm_apply e q₀] at h1
        exact ⟨by simpa using hq₀G, hq₀I⟩⟩
      left_inv := fun p ↦ by exact Subtype.ext (sym2_map_symm_apply e p.1)
      right_inv := fun p ↦ by exact Subtype.ext (sym2_map_symm_apply e.symm p.1) }
  map_isLink_iff p x y := by
    rcases p with ⟨q, hqE, hqI⟩
    rcases x with ⟨x, _⟩
    rcases y with ⟨y, _⟩
    simp only [Graph.restrict_isLink, Graph.ofSimpleGraph_isLink]
    have hqG : q ∈ G.edgeSet := by simpa using hqE
    have hmemH : Sym2.map e q ∈ H.edgeSet := sym2_map_mem_edgeSet e hqG
    have himg : Sym2.map e q ∈ Sym2.map e '' I := ⟨q, hqI, rfl⟩
    have hinj : Function.Injective (Sym2.map e) := fun a b hab ↦ by
      rw [← sym2_map_symm_apply e a, hab, sym2_map_symm_apply e b]
    exact ⟨fun ⟨_, heq, _⟩ ↦ ⟨hqI, hinj heq, hqG⟩,
      fun ⟨_, heq, _⟩ ↦ ⟨himg, by
        change Sym2.map e q = s(e x, e y)
        rw [heq]; rfl, hmemH⟩⟩

private lemma graphicMatroid_indep_map_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {I : Set (Sym2 V)} (hIE : I ⊆ G.edgeSet) :
    (graphicMatroid G).Indep I ↔ (graphicMatroid H).Indep (Sym2.map e '' I) := by
  have hJE : Sym2.map e '' I ⊆ H.edgeSet := by
    rintro _ ⟨q, hqI, rfl⟩; exact sym2_map_mem_edgeSet e (hIE hqI)
  rw [graphicMatroid_indep_iff, graphicMatroid_indep_iff, and_iff_right hIE, and_iff_right hJE]
  exact (ofSimpleGraphRestrictIso e I).isForest_iff.symm

/-- Canonical bundled matroid isomorphism between graphic matroids induced by a simple graph
isomorphism `e : G ≃g H`. -/
noncomputable def graphicMatroidIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (graphicMatroid G).Iso (graphicMatroid H) :=
  Matroid.Iso.ofForallIndep
    { toFun := fun p ↦ ⟨Sym2.map e p.1, by
        simpa using sym2_map_mem_edgeSet e (by simpa using p.2)⟩
      invFun := fun p ↦ ⟨Sym2.map e.symm p.1, by
        simpa using sym2_map_mem_edgeSet e.symm (by simpa using p.2)⟩
      left_inv := fun p ↦ by exact Subtype.ext (sym2_map_symm_apply e p.1)
      right_inv := fun p ↦ by exact Subtype.ext (sym2_map_symm_apply e.symm p.1) }
    (by
      intro I
      have hIE : ((↑) '' I : Set (Sym2 V)) ⊆ G.edgeSet := by
        rintro _ ⟨p, _, rfl⟩; simpa using p.2
      dsimp only [Equiv.coe_fn_mk]
      have himg : ((↑) '' ((fun p : (graphicMatroid G).E ↦
          (⟨Sym2.map e p.1, by simpa using sym2_map_mem_edgeSet e (by simpa using p.2)⟩ :
            (graphicMatroid H).E)) '' I) : Set (Sym2 W)) = Sym2.map e '' ((↑) '' I) := by
        ext q
        simp only [mem_image, Subtype.exists]
        constructor
        · rintro ⟨w, _, ⟨p, hpE, hpI, hw⟩, rfl⟩
          exact ⟨p, ⟨p, hpE, hpI, rfl⟩, congrArg Subtype.val hw⟩
        · rintro ⟨p, ⟨w, hwE, hwI, hp⟩, rfl⟩
          have hwG : w ∈ G.edgeSet := by simpa using hwE
          have hpG : p ∈ G.edgeSet := hp ▸ hwG
          have hpE : p ∈ (graphicMatroid G).E := by simpa using hpG
          have hpI : (⟨p, hpE⟩ : (graphicMatroid G).E) ∈ I := by
            convert hwI using 1
            exact Subtype.ext hp.symm
          exact ⟨Sym2.map e p, by simpa using sym2_map_mem_edgeSet e hpG,
            ⟨p, hpE, hpI, Subtype.ext rfl⟩, rfl⟩
      rw [himg]
      exact graphicMatroid_indep_map_iff e hIE)

@[simp] theorem graphicMatroidIso_toEquiv_coe {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (p : (graphicMatroid G).E) :
    ((graphicMatroidIso e).toEquiv p : Sym2 W) = Sym2.map e p.1 := rfl

theorem graphicMatroidIso_image_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {X : Set (Sym2 V)} (hX : X ⊆ G.edgeSet) :
    (graphicMatroidIso e).image X = Sym2.map e '' X := by
  ext q
  simp only [Matroid.Iso.image_def, mem_image, mem_preimage, Subtype.exists]
  constructor
  · rintro ⟨w, _, ⟨p, hpE, hpX, hw⟩, rfl⟩
    have hweq := congrArg Subtype.val hw
    simp only [graphicMatroidIso_toEquiv_coe] at hweq
    exact ⟨p, hpX, hweq⟩
  · rintro ⟨p, hpX, rfl⟩
    have hpE : p ∈ (graphicMatroid G).E := by simpa using hX hpX
    exact ⟨Sym2.map e p, by simpa using sym2_map_mem_edgeSet e (hX hpX),
      ⟨p, hpE, hpX, Subtype.ext rfl⟩, rfl⟩

/-- Graphic matroid of the canonical wheel graph `SimpleGraph.wheelGraph m` on `Option (Fin m)`. -/
noncomputable def wheelMatroid (m : ℕ) : Matroid (Sym2 (Option (Fin m))) :=
  graphicMatroid (SimpleGraph.wheelGraph m)

lemma wheelMatroid_def (m : ℕ) :
    wheelMatroid m = graphicMatroid (SimpleGraph.wheelGraph m) := rfl

@[simp, grind =] theorem wheelMatroid_ground (m : ℕ) :
    (wheelMatroid m).E = (SimpleGraph.wheelGraph m).edgeSet :=
  graphicMatroid_ground _

instance instRankFiniteWheelMatroid (m : ℕ) : (wheelMatroid m).RankFinite := by
  rw [wheelMatroid_def]; infer_instance

instance instFiniteWheelMatroid (m : ℕ) : (wheelMatroid m).Finite := by
  rw [wheelMatroid_def]; infer_instance

/-- Cyclic successor `(i + 1) mod m` on `Fin m` for `3 ≤ m`. -/
def wheelNext {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩

/-- Cyclic predecessor `(i + m - 1) mod m` on `Fin m` for `3 ≤ m`. -/
def wheelPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩

@[simp] theorem val_wheelNext {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelNext hm i).val = (i.val + 1) % m := rfl

@[simp] theorem val_wheelPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelPrev hm i).val = (i.val + m - 1) % m := rfl

@[simp] theorem wheelNext_wheelPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelNext hm (wheelPrev hm i) = i := by
  ext
  simp only [wheelNext, wheelPrev]
  by_cases hi : i.val = 0
  · simp [hi, Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega]
  · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < m), show i.val - 1 + 1 = i.val by omega,
      Nat.mod_eq_of_lt i.isLt]

@[simp] theorem wheelPrev_wheelNext {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelPrev hm (wheelNext hm i) = i := by
  ext
  simp only [wheelNext, wheelPrev]
  by_cases hi : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + m - 1 = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hlast : i.val + 1 = m := by omega
    rw [hlast, Nat.mod_self, show 0 + m - 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]

/-- `wheelNext hm` packaged as a permutation of `Fin m` with inverse `wheelPrev hm`. -/
def wheelNextEquiv {m : ℕ} (hm : 3 ≤ m) : Fin m ≃ Fin m where
  toFun := wheelNext hm
  invFun := wheelPrev hm
  left_inv := wheelPrev_wheelNext hm
  right_inv := wheelNext_wheelPrev hm

@[simp] theorem wheelNextEquiv_apply {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelNextEquiv hm i = wheelNext hm i := rfl

@[simp] theorem wheelNextEquiv_symm_apply {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelNextEquiv hm).symm i = wheelPrev hm i := rfl

theorem wheelNext_injective {m : ℕ} (hm : 3 ≤ m) : Function.Injective (wheelNext hm) :=
  (wheelNextEquiv hm).injective

theorem wheelPrev_injective {m : ℕ} (hm : 3 ≤ m) : Function.Injective (wheelPrev hm) :=
  (wheelNextEquiv hm).symm.injective

theorem wheelNext_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : wheelNext hm i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [wheelNext] at hv
  by_cases hi : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · have hlast : i.val + 1 = m := by omega
    rw [hlast, Nat.mod_self] at hv; omega

theorem wheelPrev_ne_self {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : wheelPrev hm i ≠ i := by
  intro h
  exact wheelNext_ne_self hm (wheelPrev hm i) (by rw [wheelNext_wheelPrev, h])

theorem wheelNext_ne_wheelPrev {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelNext hm i ≠ wheelPrev hm i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [wheelNext, wheelPrev] at hv
  by_cases hi1 : i.val = 0
  · simp [hi1, Nat.mod_eq_of_lt (by omega : 1 < m),
      Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv
    omega
  · have hprev : (i.val + m - 1) % m = i.val - 1 := by
      rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hprev] at hv
    by_cases hi2 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hi2] at hv; omega
    · have hlast : i.val + 1 = m := by omega
      rw [hlast, Nat.mod_self] at hv; omega

private lemma wheelNext_eq_add_one {m : ℕ} (hm : 3 ≤ m) [NeZero m] (i : Fin m) :
    wheelNext hm i = i + 1 := by
  ext
  simp [wheelNext, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < m)]

private lemma cycleGraph_adj_iff_wheelNext {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    (SimpleGraph.cycleGraph m).Adj i j ↔ j = wheelNext hm i ∨ i = wheelNext hm j := by
  have : NeZero m := ⟨by omega⟩
  rw [wheelNext_eq_add_one hm i, wheelNext_eq_add_one hm j]
  refine ⟨TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj, ?_⟩
  rintro (rfl | rfl)
  · exact TauCeti.cycleGraph_adj_add_one hm i
  · exact (TauCeti.cycleGraph_adj_add_one hm j).symm

/-- The `i`-th spoke edge `s(none, some i)` of `SimpleGraph.wheelGraph m`. -/
def wheelSpoke (m : ℕ) (i : Fin m) : Sym2 (Option (Fin m)) := s(none, some i)

/-- The `i`-th rim edge `s(some i, some (wheelNext hm i))` of `SimpleGraph.wheelGraph m`. -/
def wheelRimEdge {m : ℕ} (hm : 3 ≤ m) (i : Fin m) : Sym2 (Option (Fin m)) :=
  s(some i, some (wheelNext hm i))

lemma wheelSpoke_def (m : ℕ) (i : Fin m) : wheelSpoke m i = s(none, some i) := rfl
lemma wheelRimEdge_def {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelRimEdge hm i = s(some i, some (wheelNext hm i)) := rfl

theorem wheelSpoke_injective (m : ℕ) : Function.Injective (wheelSpoke m) := by
  intro i j h
  simp only [wheelSpoke, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
    reduceCtorEq, Option.some.injEq, false_and, or_false, true_and] at h
  exact h

theorem wheelRimEdge_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (wheelRimEdge hm) := by
  intro i j h
  simp only [wheelRimEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
    Option.some.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, h2⟩
  · rfl
  · exfalso
    have hprev : wheelNext hm j = wheelPrev hm j := by
      have h3 := congrArg (wheelPrev hm) h2
      rwa [wheelPrev_wheelNext] at h3
    exact wheelNext_ne_wheelPrev hm j hprev

@[simp] theorem wheelSpoke_inj {m : ℕ} {i j : Fin m} :
    wheelSpoke m i = wheelSpoke m j ↔ i = j := (wheelSpoke_injective m).eq_iff

@[simp] theorem wheelRimEdge_inj {m : ℕ} (hm : 3 ≤ m) {i j : Fin m} :
    wheelRimEdge hm i = wheelRimEdge hm j ↔ i = j := (wheelRimEdge_injective hm).eq_iff

theorem wheelSpoke_ne_wheelRimEdge {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    wheelSpoke m i ≠ wheelRimEdge hm j := by
  intro h
  have hmem : (none : Option (Fin m)) ∈ wheelSpoke m i := by simp [wheelSpoke]
  rw [h] at hmem
  simp [wheelRimEdge] at hmem

theorem disjoint_range_wheelSpoke_wheelRimEdge {m : ℕ} (hm : 3 ≤ m) :
    Disjoint (Set.range (wheelSpoke m)) (Set.range (wheelRimEdge hm)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  exact wheelSpoke_ne_wheelRimEdge hm i j hj.symm

@[simp] theorem wheelSpoke_mem_edgeSet (m : ℕ) (i : Fin m) :
    wheelSpoke m i ∈ (SimpleGraph.wheelGraph m).edgeSet := by
  simp [wheelSpoke, SimpleGraph.mem_edgeSet]

@[simp] theorem wheelRimEdge_mem_edgeSet {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    wheelRimEdge hm i ∈ (SimpleGraph.wheelGraph m).edgeSet := by
  simp [wheelRimEdge, SimpleGraph.mem_edgeSet, cycleGraph_adj_iff_wheelNext hm]

/-- Decomposition of the edge set of `SimpleGraph.wheelGraph m` (`3 ≤ m`) into spokes and rim
edges. -/
theorem edgeSet_wheelGraph {m : ℕ} (hm : 3 ≤ m) :
    (SimpleGraph.wheelGraph m).edgeSet =
      Set.range (wheelSpoke m) ∪ Set.range (wheelRimEdge hm) := by
  ext e
  induction e with | h u v => ?_
  simp only [SimpleGraph.mem_edgeSet, mem_union, mem_range]
  cases u with
  | none =>
    cases v with
    | none =>
      simp only [SimpleGraph.wheelGraph_adj, false_iff, not_or, not_exists]
      exact ⟨fun i h ↦ by simp [wheelSpoke] at h, fun i h ↦ by simp [wheelRimEdge] at h⟩
    | some j => exact iff_of_true trivial (Or.inl ⟨j, rfl⟩)
  | some i =>
    cases v with
    | none => exact iff_of_true trivial (Or.inl ⟨i, Sym2.eq_swap⟩)
    | some j =>
      simp only [SimpleGraph.wheelGraph_adj, cycleGraph_adj_iff_wheelNext hm]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr ⟨i, rfl⟩
        · exact Or.inr ⟨j, Sym2.eq_swap⟩
      · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
        · exfalso
          have hmem : (none : Option (Fin m)) ∈ wheelSpoke m k := by simp [wheelSpoke]
          rw [hk] at hmem; simp at hmem
        · simp only [wheelRimEdge, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
            Prod.swap_prod_mk, Option.some.injEq] at hk
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl

/-- For `3 ≤ m`, `(wheelMatroid m).E` has cardinality `2 * m`. -/
theorem wheelMatroid_ground_ncard {m : ℕ} (hm : 3 ≤ m) :
    (wheelMatroid m).E.ncard = 2 * m := by
  rw [wheelMatroid_ground, edgeSet_wheelGraph hm,
    ncard_union_eq (disjoint_range_wheelSpoke_wheelRimEdge hm) (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective (wheelSpoke_injective m),
    Set.ncard_range_of_injective (wheelRimEdge_injective hm), Nat.card_fin, two_mul]

/-- The rank of `wheelMatroid m` equals `m`. -/
@[simp] theorem wheelMatroid_rank (m : ℕ) : (wheelMatroid m).rank = m := by
  rw [wheelMatroid_def, graphicMatroid_rank_of_connected (SimpleGraph.connected_wheelGraph m),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin, Nat.add_sub_cancel]

/-- For `3 ≤ m`, colorings of `wheelMatroid m` coincide with disjoint basis pairs of
`wheelMatroid m`. -/
theorem isColoring_wheelMatroid_iff_isBasisPair {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))} :
    IsColoring (wheelMatroid m) P ↔ IsBasisPair (wheelMatroid m) P := by
  refine ⟨IsColoring.isBasisPair, fun hP ↦ ⟨hP, ?_⟩⟩
  refine Set.eq_of_subset_of_ncard_le hP.union_subset_ground ?_ (Set.toFinite _)
  rw [hP.ncard_union, wheelMatroid_rank, wheelMatroid_ground_ncard hm]

/-- Helper criterion: if `P` and `Q` are basis pairs of `M`, `e ∈ P.1`, `f ∈ P.2`, and
`symmExchange P e f = Q`, then `(e, f)` is a feasible exchange on `P`. -/
theorem isFeasibleExchange_of_symmExchange_eq {α : Type*} {M : Matroid α}
    {P Q : Set α × Set α} {e f : α}
    (hP : IsBasisPair M P) (hQ : IsBasisPair M Q)
    (he : e ∈ P.1) (hf : f ∈ P.2) (hEq : symmExchange P e f = Q) :
    IsFeasibleExchange M P e f := by
  have h1 : insert f (P.1 \ {e}) = Q.1 := congrArg Prod.fst hEq
  have h2 : insert e (P.2 \ {f}) = Q.2 := congrArg Prod.snd hEq
  exact ⟨⟨he, hP.disjoint.notMem_of_mem_left he⟩,
    ⟨hf, hP.disjoint.notMem_of_mem_right hf⟩,
    h1 ▸ hQ.isBase_fst, h2 ▸ hQ.isBase_snd⟩

end GraphicAndWheelMatroid

/-! ### 2. Wheel colorings, orientations, intervals, and spoke-to-rim bijections -/

section WheelColorings

/-- Orientation (`pos` = positive / counterclockwise, `neg` = negative / clockwise) of a coloring
of `wheelMatroid m`. -/
inductive WheelOrientation : Type
  | pos
  | neg
  deriving DecidableEq

/-- Reversal of a `WheelOrientation`. -/
def WheelOrientation.flip : WheelOrientation → WheelOrientation
  | .pos => .neg
  | .neg => .pos

@[simp] theorem WheelOrientation.flip_pos : WheelOrientation.flip .pos = .neg := rfl
@[simp] theorem WheelOrientation.flip_neg : WheelOrientation.flip .neg = .pos := rfl
@[simp] theorem WheelOrientation.flip_flip (o : WheelOrientation) : o.flip.flip = o := by
  cases o <;> rfl
theorem WheelOrientation.flip_ne_self (o : WheelOrientation) : o.flip ≠ o := by
  cases o <;> decide
theorem WheelOrientation.eq_flip_of_ne {o₁ o₂ : WheelOrientation} (h : o₁ ≠ o₂) :
    o₁ = o₂.flip := by
  cases o₁ <;> cases o₂ <;> simp_all

/-- Canonical spanning-tree edge set of `SimpleGraph.wheelGraph m` associated to orientation `o`
and spoke-index subset `S : Set (Fin m)`. -/
def wheelTree {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (S : Set (Fin m)) :
    Set (Sym2 (Option (Fin m))) :=
  match o with
  | .pos => wheelSpoke m '' S ∪ wheelRimEdge hm '' {i : Fin m | wheelNext hm i ∉ S}
  | .neg => wheelSpoke m '' S ∪ wheelRimEdge hm '' {i : Fin m | i ∉ S}

lemma wheelTree_pos {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    wheelTree hm .pos S =
      wheelSpoke m '' S ∪ wheelRimEdge hm '' {i : Fin m | wheelNext hm i ∉ S} := rfl

lemma wheelTree_neg {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    wheelTree hm .neg S =
      wheelSpoke m '' S ∪ wheelRimEdge hm '' {i : Fin m | i ∉ S} := rfl

@[simp] theorem wheelSpoke_mem_wheelTree_iff {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    (S : Set (Fin m)) (i : Fin m) :
    wheelSpoke m i ∈ wheelTree hm o S ↔ i ∈ S := by
  cases o <;>
  · simp only [wheelTree, mem_union, mem_image, wheelSpoke_inj, exists_eq_right]
    exact or_iff_left fun ⟨j, _, hj⟩ ↦ (wheelSpoke_ne_wheelRimEdge hm i j) hj.symm

@[simp] theorem wheelRimEdge_mem_wheelTree_pos_iff {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m))
    (i : Fin m) :
    wheelRimEdge hm i ∈ wheelTree hm .pos S ↔ wheelNext hm i ∉ S := by
  simp only [wheelTree, mem_union, mem_image, mem_ofPred_eq, wheelRimEdge_inj hm,
    exists_eq_right]
  exact or_iff_right fun ⟨j, _, hj⟩ ↦ wheelSpoke_ne_wheelRimEdge hm j i hj

@[simp] theorem wheelRimEdge_mem_wheelTree_neg_iff {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m))
    (i : Fin m) :
    wheelRimEdge hm i ∈ wheelTree hm .neg S ↔ i ∉ S := by
  simp only [wheelTree, mem_union, mem_image, mem_ofPred_eq, wheelRimEdge_inj hm,
    exists_eq_right]
  exact or_iff_right fun ⟨j, _, hj⟩ ↦ wheelSpoke_ne_wheelRimEdge hm j i hj

theorem wheelTree_subset_edgeSet {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (S : Set (Fin m)) :
    wheelTree hm o S ⊆ (SimpleGraph.wheelGraph m).edgeSet := by
  cases o <;>
  · rintro _ (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
    · exact wheelSpoke_mem_edgeSet m i
    · exact wheelRimEdge_mem_edgeSet hm i

/-- Canonical wheel coloring `(wheelTree hm o S, wheelTree hm o (Set.univ \ S))` with orientation
`o` and red spoke-index set `S`. -/
def wheelColoring {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (S : Set (Fin m)) :
    Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m))) :=
  (wheelTree hm o S, wheelTree hm o (Set.univ \ S))

lemma wheelColoring_def {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (S : Set (Fin m)) :
    wheelColoring hm o S = (wheelTree hm o S, wheelTree hm o (Set.univ \ S)) := rfl

@[simp] theorem wheelColoring_fst {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (S : Set (Fin m)) :
    (wheelColoring hm o S).1 = wheelTree hm o S := rfl

@[simp] theorem wheelColoring_snd {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (S : Set (Fin m)) :
    (wheelColoring hm o S).2 = wheelTree hm o (Set.univ \ S) := rfl

theorem wheelColoring_swap {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (S : Set (Fin m)) :
    ((wheelColoring hm o S).2, (wheelColoring hm o S).1) = wheelColoring hm o (Set.univ \ S) := by
  simp [wheelColoring]

private lemma wheelNext_iterate_val {m : ℕ} (hm : 3 ≤ m) (x : Fin m) :
    ∀ k : ℕ, ((wheelNext hm)^[k] x).val = (x.val + k) % m
  | 0 => by simp [Nat.mod_eq_of_lt x.isLt]
  | k + 1 => by
    rw [Function.iterate_succ_apply', wheelNext]
    dsimp only
    rw [wheelNext_iterate_val hm x k, Nat.mod_add_mod, Nat.add_assoc]

private lemma exists_iterate_wheelNext_eq {m : ℕ} (hm : 3 ≤ m) (x y : Fin m) :
    ∃ k : ℕ, (wheelNext hm)^[k] x = y := by
  refine ⟨y.val + m - x.val, Fin.ext ?_⟩
  rw [wheelNext_iterate_val hm x, show x.val + (y.val + m - x.val) = y.val + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

private lemma exists_iterate_wheelPrev_eq {m : ℕ} (hm : 3 ≤ m) (x y : Fin m) :
    ∃ k : ℕ, (wheelPrev hm)^[k] x = y := by
  obtain ⟨k, hk⟩ := exists_iterate_wheelNext_eq hm y x
  refine ⟨k, ?_⟩
  rw [← hk]
  exact Function.LeftInverse.iterate (wheelPrev_wheelNext hm) k y

private lemma restrict_reachable_spoke {m : ℕ} {B : Set (Sym2 (Option (Fin m)))} {i : Fin m}
    (hi : wheelSpoke m i ∈ B) :
    ((Graph.ofSimpleGraph (SimpleGraph.wheelGraph m)).restrict B).Reachable none (some i) :=
  Graph.IsLink.reachable (e := wheelSpoke m i)
    ⟨hi, rfl, wheelSpoke_mem_edgeSet m i⟩

private lemma restrict_reachable_rim {m : ℕ} (hm : 3 ≤ m) {B : Set (Sym2 (Option (Fin m)))}
    {i : Fin m} (hi : wheelRimEdge hm i ∈ B) :
    ((Graph.ofSimpleGraph (SimpleGraph.wheelGraph m)).restrict B).Reachable
      (some i) (some (wheelNext hm i)) :=
  Graph.IsLink.reachable (e := wheelRimEdge hm i)
    ⟨hi, rfl, wheelRimEdge_mem_edgeSet hm i⟩

/-- Whenever `S` is nonempty (`3 ≤ m`), `wheelTree hm o S` is a base of `wheelMatroid m`. -/
theorem isBase_wheelTree {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) {S : Set (Fin m)}
    (hS : S.Nonempty) : (wheelMatroid m).IsBase (wheelTree hm o S) := by
  rw [wheelMatroid_def,
    graphicMatroid_isBase_iff_connected_and_ncard (SimpleGraph.connected_wheelGraph m)]
  refine ⟨wheelTree_subset_edgeSet hm o S, ?_, ?_⟩
  · let H := (Graph.ofSimpleGraph (SimpleGraph.wheelGraph m)).restrict (wheelTree hm o S)
    obtain ⟨s₀, hs₀⟩ := hS
    have hnone : ∀ v : Option (Fin m), H.Reachable none v := by
      rintro (_ | i)
      · exact Graph.Reachable.refl (by simp [H])
      · cases o with
        | pos =>
          obtain ⟨k, rfl⟩ := exists_iterate_wheelNext_eq hm s₀ i
          induction k with
          | zero =>
            exact restrict_reachable_spoke ((wheelSpoke_mem_wheelTree_iff hm .pos S s₀).mpr hs₀)
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            set y := (wheelNext hm)^[k] s₀
            by_cases hy : wheelNext hm y ∈ S
            · exact restrict_reachable_spoke ((wheelSpoke_mem_wheelTree_iff hm .pos S _).mpr hy)
            · exact ih.trans (restrict_reachable_rim hm
                ((wheelRimEdge_mem_wheelTree_pos_iff hm S y).mpr hy))
        | neg =>
          obtain ⟨k, rfl⟩ := exists_iterate_wheelPrev_eq hm s₀ i
          induction k with
          | zero =>
            exact restrict_reachable_spoke ((wheelSpoke_mem_wheelTree_iff hm .neg S s₀).mpr hs₀)
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            set z := wheelPrev hm ((wheelPrev hm)^[k] s₀)
            by_cases hz : z ∈ S
            · exact restrict_reachable_spoke ((wheelSpoke_mem_wheelTree_iff hm .neg S z).mpr hz)
            · have hrim := restrict_reachable_rim hm
                ((wheelRimEdge_mem_wheelTree_neg_iff hm S z).mpr hz)
              rw [show wheelNext hm z = (wheelPrev hm)^[k] s₀ from wheelNext_wheelPrev hm _]
                at hrim
              exact ih.trans hrim.symm
    rw [Graph.connected_iff_forall_reachable]
    exact ⟨⟨none, by simp⟩, fun u v _ _ ↦ (hnone u).symm.trans (hnone v)⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
    have hdj : ∀ R : Set (Fin m), Disjoint (wheelSpoke m '' S) (wheelRimEdge hm '' R) :=
      fun R ↦ (disjoint_range_wheelSpoke_wheelRimEdge hm).mono
        (image_subset_range _ _) (image_subset_range _ _)
    have hsdiff := ncard_inter_add_ncard_sdiff_eq_ncard (Set.univ : Set (Fin m)) S (Set.toFinite _)
    rw [univ_inter, Set.ncard_univ, Nat.card_fin] at hsdiff
    cases o with
    | pos =>
      rw [wheelTree_pos, ncard_union_eq (hdj _) (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ (wheelSpoke_injective m),
        Set.ncard_image_of_injective _ (wheelRimEdge_injective hm)]
      have heq : {i : Fin m | wheelNext hm i ∉ S} = (wheelNextEquiv hm).symm '' (Set.univ \ S) := by
        ext i; simp only [mem_ofPred_eq, mem_image, mem_sdiff, mem_univ, true_and,
          wheelNextEquiv_symm_apply]
        exact ⟨fun h ↦ ⟨wheelNext hm i, h, wheelPrev_wheelNext hm i⟩,
          fun ⟨j, hj, hji⟩ ↦ by rwa [← hji, wheelNext_wheelPrev]⟩
      rw [heq, Set.ncard_image_of_injective _ (wheelNextEquiv hm).symm.injective]
      omega
    | neg =>
      rw [wheelTree_neg, ncard_union_eq (hdj _) (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ (wheelSpoke_injective m),
        Set.ncard_image_of_injective _ (wheelRimEdge_injective hm)]
      have heq : {i : Fin m | i ∉ S} = Set.univ \ S := by ext i; simp
      rw [heq]; omega

theorem disjoint_wheelTree_compl {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (S : Set (Fin m)) :
    Disjoint (wheelTree hm o S) (wheelTree hm o (Set.univ \ S)) := by
  rw [Set.disjoint_left]
  intro e he₁ he₂
  have hE : e ∈ (SimpleGraph.wheelGraph m).edgeSet := wheelTree_subset_edgeSet hm o S he₁
  rw [edgeSet_wheelGraph hm] at hE
  rcases hE with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [wheelSpoke_mem_wheelTree_iff] at he₁ he₂
    exact he₂.2 he₁
  · cases o with
    | pos =>
      rw [wheelRimEdge_mem_wheelTree_pos_iff] at he₁ he₂
      exact he₂ ⟨trivial, he₁⟩
    | neg =>
      rw [wheelRimEdge_mem_wheelTree_neg_iff] at he₁ he₂
      exact he₂ ⟨trivial, he₁⟩

theorem union_wheelTree_compl {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) (S : Set (Fin m)) :
    wheelTree hm o S ∪ wheelTree hm o (Set.univ \ S) = (SimpleGraph.wheelGraph m).edgeSet := by
  refine Subset.antisymm
    (union_subset (wheelTree_subset_edgeSet hm o S) (wheelTree_subset_edgeSet hm o _)) ?_
  rw [edgeSet_wheelGraph hm]
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · by_cases hi : i ∈ S
    · exact Or.inl ((wheelSpoke_mem_wheelTree_iff hm o S i).mpr hi)
    · exact Or.inr ((wheelSpoke_mem_wheelTree_iff hm o _ i).mpr ⟨trivial, hi⟩)
  · cases o with
    | pos =>
      by_cases hi : wheelNext hm i ∈ S
      · exact Or.inr ((wheelRimEdge_mem_wheelTree_pos_iff hm _ i).mpr (by simp [hi]))
      · exact Or.inl ((wheelRimEdge_mem_wheelTree_pos_iff hm S i).mpr hi)
    | neg =>
      by_cases hi : i ∈ S
      · exact Or.inr ((wheelRimEdge_mem_wheelTree_neg_iff hm _ i).mpr (by simp [hi]))
      · exact Or.inl ((wheelRimEdge_mem_wheelTree_neg_iff hm S i).mpr hi)

/-- Whenever `S` and `Set.univ \ S` are nonempty (`3 ≤ m`), `wheelColoring hm o S` is a coloring
of `wheelMatroid m`. -/
theorem isColoring_wheelColoring {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) :
    IsColoring (wheelMatroid m) (wheelColoring hm o S) :=
  ⟨⟨isBase_wheelTree hm o hS, isBase_wheelTree hm o hSc, disjoint_wheelTree_compl hm o S⟩,
    by simpa [wheelMatroid_ground] using union_wheelTree_compl hm o S⟩

/-- Boundary spoke-transition indices `{i : Fin m | ¬ (i ∈ S ↔ wheelNext hm i ∈ S)}`. -/
def wheelBoundaryIndices {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) : Set (Fin m) :=
  {i : Fin m | ¬ (i ∈ S ↔ wheelNext hm i ∈ S)}

lemma wheelBoundaryIndices_def {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    wheelBoundaryIndices hm S = {i : Fin m | ¬ (i ∈ S ↔ wheelNext hm i ∈ S)} := rfl

@[simp] theorem mem_wheelBoundaryIndices_iff {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)} {i : Fin m} :
    i ∈ wheelBoundaryIndices hm S ↔ ¬ (i ∈ S ↔ wheelNext hm i ∈ S) := Iff.rfl

lemma wheelBoundaryIndices_eq_symmDiff {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    wheelBoundaryIndices hm S = symmDiff S ((wheelNext hm) ⁻¹' S) := by
  ext i
  simp only [wheelBoundaryIndices, mem_ofPred_eq, symmDiff_def, mem_union, mem_sdiff, mem_preimage]
  tauto

@[simp] theorem wheelBoundaryIndices_compl {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    wheelBoundaryIndices hm (Set.univ \ S) = wheelBoundaryIndices hm S := by
  ext i; simp only [wheelBoundaryIndices, mem_ofPred_eq, mem_sdiff, mem_univ, true_and]; tauto

/-- Number of spoke intervals in `S`, equal to `(wheelBoundaryIndices hm S).ncard`. -/
noncomputable def wheelIntervalCount {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) : ℕ :=
  (wheelBoundaryIndices hm S).ncard

lemma wheelIntervalCount_def {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    wheelIntervalCount hm S = (wheelBoundaryIndices hm S).ncard := rfl

@[simp] theorem wheelIntervalCount_compl {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    wheelIntervalCount hm (Set.univ \ S) = wheelIntervalCount hm S := by
  rw [wheelIntervalCount, wheelBoundaryIndices_compl, wheelIntervalCount]

private lemma ncard_pos_boundary_eq_neg_boundary {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S}.ncard =
      {i : Fin m | i ∉ S ∧ wheelNext hm i ∈ S}.ncard := by
  have h1 : S = {i : Fin m | i ∈ S ∧ wheelNext hm i ∈ S} ∪
      {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S} := by
    ext i; simp only [mem_union, mem_ofPred_eq]; tauto
  have h2 : (wheelNext hm) ⁻¹' S = {i : Fin m | i ∈ S ∧ wheelNext hm i ∈ S} ∪
      {i : Fin m | i ∉ S ∧ wheelNext hm i ∈ S} := by
    ext i; simp only [mem_preimage, mem_union, mem_ofPred_eq]; tauto
  have hdj1 : Disjoint {i : Fin m | i ∈ S ∧ wheelNext hm i ∈ S}
      {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S} :=
    disjoint_left.mpr fun _ ha hb ↦ hb.2 ha.2
  have hdj2 : Disjoint {i : Fin m | i ∈ S ∧ wheelNext hm i ∈ S}
      {i : Fin m | i ∉ S ∧ wheelNext hm i ∈ S} :=
    disjoint_left.mpr fun _ ha hb ↦ hb.1 ha.1
  have hc1 := congrArg Set.ncard h1
  have hc2 := congrArg Set.ncard h2
  rw [ncard_union_eq hdj1 (Set.toFinite _) (Set.toFinite _)] at hc1
  rw [ncard_union_eq hdj2 (Set.toFinite _) (Set.toFinite _)] at hc2
  have hpre : ((wheelNext hm) ⁻¹' S).ncard = S.ncard := by
    have heq : (wheelNext hm) ⁻¹' S = (wheelNextEquiv hm).symm '' S := by
      ext i; simp only [mem_preimage, mem_image, wheelNextEquiv_symm_apply]
      exact ⟨fun h ↦ ⟨wheelNext hm i, h, wheelPrev_wheelNext hm i⟩,
        fun ⟨j, hj, hji⟩ ↦ by rwa [← hji, wheelNext_wheelPrev]⟩
    rw [heq, Set.ncard_image_of_injective _ (wheelNextEquiv hm).symm.injective]
  omega

theorem wheelIntervalCount_eq_two_mul {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    wheelIntervalCount hm S = 2 * {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S}.ncard := by
  have hEq : wheelBoundaryIndices hm S =
      {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S} ∪ {i : Fin m | i ∉ S ∧ wheelNext hm i ∈ S} := by
    ext i; simp only [wheelBoundaryIndices, mem_ofPred_eq, mem_union]; tauto
  have hdj : Disjoint {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S}
      {i : Fin m | i ∉ S ∧ wheelNext hm i ∈ S} :=
    disjoint_left.mpr fun _ ha hb ↦ hb.1 ha.1
  rw [wheelIntervalCount, hEq, ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _),
    ← ncard_pos_boundary_eq_neg_boundary hm S, two_mul]

theorem even_wheelIntervalCount {m : ℕ} (hm : 3 ≤ m) (S : Set (Fin m)) :
    Even (wheelIntervalCount hm S) := by
  rw [wheelIntervalCount_eq_two_mul hm S]; exact even_two_mul _

private lemma exists_pos_boundary_of_nonempty {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) :
    {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S}.Nonempty := by
  by_contra hno
  rw [Set.not_nonempty_iff_eq_empty] at hno
  have hstep : ∀ x ∈ S, wheelNext hm x ∈ S := fun x hx ↦ by
    by_contra hnx
    exact absurd (show x ∈ {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S} from ⟨hx, hnx⟩)
      (by simp [hno])
  obtain ⟨s₀, hs₀⟩ := hS
  obtain ⟨t₀, _, ht₀⟩ := hSc
  obtain ⟨k, rfl⟩ := exists_iterate_wheelNext_eq hm s₀ t₀
  have hall : ∀ n : ℕ, (wheelNext hm)^[n] s₀ ∈ S := by
    intro n; induction n with
    | zero => exact hs₀
    | succ n ih => rw [Function.iterate_succ_apply']; exact hstep _ ih
  exact ht₀ (hall k)

/-- For any nontrivial subset `S` (`S.Nonempty` and `(Set.univ \ S).Nonempty`),
`2 ≤ wheelIntervalCount hm S`. -/
theorem two_le_wheelIntervalCount {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) :
    2 ≤ wheelIntervalCount hm S := by
  have hpos : 1 ≤ {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (exists_pos_boundary_of_nonempty hm hS hSc)
  rw [wheelIntervalCount_eq_two_mul hm S]; omega

/-- For any nontrivial subset `S`, positive and negative wheel trees are distinct. -/
theorem wheelTree_pos_ne_wheelTree_neg {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) :
    wheelTree hm .pos S ≠ wheelTree hm .neg S := by
  obtain ⟨i, hiS, hni⟩ := exists_pos_boundary_of_nonempty hm hS hSc
  intro hEq
  have h1 : wheelRimEdge hm i ∈ wheelTree hm .pos S :=
    (wheelRimEdge_mem_wheelTree_pos_iff hm S i).mpr hni
  rw [hEq, wheelRimEdge_mem_wheelTree_neg_iff] at h1
  exact h1 hiS

private lemma exists_spoke_mem_of_isBase {m : ℕ} (hm : 3 ≤ m)
    {B : Set (Sym2 (Option (Fin m)))} (hB : (wheelMatroid m).IsBase B) :
    ∃ i : Fin m, wheelSpoke m i ∈ B := by
  rw [wheelMatroid_def,
    graphicMatroid_isBase_iff_connected_and_ncard (SimpleGraph.connected_wheelGraph m)] at hB
  obtain ⟨_, hconn, -⟩ := hB
  have hr := hconn.reachable (x := none) (y := some ⟨0, by omega⟩) (by simp) (by simp)
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp hr
  cases p with
  | @cons _ v _ e he _ =>
    have heB : e ∈ B := he.1
    have hlink : e = s(none, v) ∧ e ∈ (SimpleGraph.wheelGraph m).edgeSet := he.2
    cases v with
    | none =>
      have hadj : (SimpleGraph.wheelGraph m).Adj none none := by
        simpa [hlink.1, SimpleGraph.mem_edgeSet] using hlink.2
      simp at hadj
    | some i => exact ⟨i, by rw [wheelSpoke_def, ← hlink.1]; exact heB⟩

private lemma notMem_rimEdge_of_spokes_mem_isBase {m : ℕ} (hm : 3 ≤ m)
    {B : Set (Sym2 (Option (Fin m)))} (hB : (wheelMatroid m).IsBase B)
    {i : Fin m} (hi : wheelSpoke m i ∈ B) (hni : wheelSpoke m (wheelNext hm i) ∈ B) :
    wheelRimEdge hm i ∉ B := by
  intro hrim
  have hF : ((Graph.ofSimpleGraph (SimpleGraph.wheelGraph m)).restrict B).IsForest :=
    ((graphicMatroid_indep_iff.mp hB.indep)).2
  let H := (Graph.ofSimpleGraph (SimpleGraph.wheelGraph m)).restrict B
  have hl1 : H.IsLink (wheelSpoke m i) none (some i) :=
    ⟨hi, rfl, wheelSpoke_mem_edgeSet m i⟩
  have hl2 : H.IsLink (wheelRimEdge hm i) (some i) (some (wheelNext hm i)) :=
    ⟨hrim, rfl, wheelRimEdge_mem_edgeSet hm i⟩
  have hl3 : H.IsLink (wheelSpoke m (wheelNext hm i)) (some (wheelNext hm i)) none :=
    ⟨hni, Sym2.eq_swap, wheelSpoke_mem_edgeSet m _⟩
  let w0 : H.Walk none none := .nil
  let w3 : H.Walk (some (wheelNext hm i)) none := .cons _ hl3 w0
  let w2 : H.Walk (some i) none := .cons _ hl2 w3
  let w1 : H.Walk none none := .cons _ hl1 w2
  have hcyc : w1.IsCycle := by
    rw [Graph.Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Graph.Walk.isPath_def]
      simp [w2, w3, w0, (wheelNext_ne_self hm i).symm]
    · simp [w2, w3, w0, wheelSpoke_ne_wheelRimEdge hm,
        (wheelNext_ne_self hm i).symm]
  exact Graph.isForest_def.mp hF w1 hcyc

private lemma exists_bnd_iterate {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) :
    ∃ k : ℕ, (wheelNext hm)^[k] x ∈ wheelBoundaryIndices hm S := by
  obtain ⟨a, ha⟩ := exists_pos_boundary_of_nonempty hm hS hSc
  obtain ⟨k, rfl⟩ := exists_iterate_wheelNext_eq hm x a
  exact ⟨k, fun hiff ↦ ha.2 (hiff.mp ha.1)⟩

private noncomputable def firstBndDist {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) : ℕ := by
  classical exact Nat.find (exists_bnd_iterate hm hS hSc x)

private lemma firstBndDist_spec {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) :
    (wheelNext hm)^[firstBndDist hm hS hSc x] x ∈ wheelBoundaryIndices hm S := by
  classical exact Nat.find_spec (exists_bnd_iterate hm hS hSc x)

private lemma firstBndDist_min {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) {t : ℕ}
    (ht : t < firstBndDist hm hS hSc x) :
    (wheelNext hm)^[t] x ∉ wheelBoundaryIndices hm S := by
  classical exact Nat.find_min (exists_bnd_iterate hm hS hSc x) ht

private lemma firstBndDist_eq_zero_of_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {x : Fin m}
    (hx : x ∈ wheelBoundaryIndices hm S) : firstBndDist hm hS hSc x = 0 := by
  by_contra hne
  exact firstBndDist_min hm hS hSc x (Nat.pos_of_ne_zero hne) (by simpa using hx)

private lemma firstBndDist_eq_succ_of_notMem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {x : Fin m}
    (hx : x ∉ wheelBoundaryIndices hm S) :
    firstBndDist hm hS hSc x = firstBndDist hm hS hSc (wheelNext hm x) + 1 := by
  have hpos : 0 < firstBndDist hm hS hSc x :=
    Nat.pos_of_ne_zero fun h0 ↦ hx (by simpa [h0] using firstBndDist_spec hm hS hSc x)
  obtain ⟨k, hk⟩ : ∃ k, firstBndDist hm hS hSc x = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
  refine le_antisymm ?_ ?_
  · rw [hk]; refine Nat.add_le_add_right ?_ 1
    by_contra! hlt
    have hlt' : firstBndDist hm hS hSc (wheelNext hm x) + 1 < firstBndDist hm hS hSc x := by
      omega
    have hsp := firstBndDist_spec hm hS hSc (wheelNext hm x)
    rw [← Function.iterate_succ_apply] at hsp
    exact firstBndDist_min hm hS hSc x hlt' hsp
  · rw [hk]; refine Nat.add_le_add_right ?_ 1
    by_contra! hlt
    have hsp := firstBndDist_spec hm hS hSc x
    rw [hk, Function.iterate_succ_apply] at hsp
    exact firstBndDist_min hm hS hSc (wheelNext hm x) hlt hsp

private noncomputable def firstNextBnd {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) : Fin m :=
  (wheelNext hm)^[firstBndDist hm hS hSc x] x

private lemma firstNextBnd_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) :
    firstNextBnd hm hS hSc x ∈ wheelBoundaryIndices hm S :=
  firstBndDist_spec hm hS hSc x

private lemma firstNextBnd_of_mem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {x : Fin m}
    (hx : x ∈ wheelBoundaryIndices hm S) : firstNextBnd hm hS hSc x = x := by
  simp [firstNextBnd, firstBndDist_eq_zero_of_mem hm hS hSc hx]

private lemma firstNextBnd_of_notMem {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) {x : Fin m}
    (hx : x ∉ wheelBoundaryIndices hm S) :
    firstNextBnd hm hS hSc x = firstNextBnd hm hS hSc (wheelNext hm x) := by
  rw [firstNextBnd, firstBndDist_eq_succ_of_notMem hm hS hSc hx,
    Function.iterate_succ_apply, firstNextBnd]

private lemma mem_iff_of_lt_firstBndDist {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) (x : Fin m) :
    ∀ t ≤ firstBndDist hm hS hSc x, ((wheelNext hm)^[t] x ∈ S ↔ x ∈ S)
  | 0, _ => Iff.rfl
  | t + 1, ht => by
    have hnot : (wheelNext hm)^[t] x ∉ wheelBoundaryIndices hm S :=
      firstBndDist_min hm hS hSc x (Nat.lt_of_succ_le ht)
    simp only [wheelBoundaryIndices, mem_ofPred_eq, not_not] at hnot
    rw [Function.iterate_succ_apply', ← hnot]
    exact mem_iff_of_lt_firstBndDist hm hS hSc x t (Nat.le_of_succ_le ht)

private lemma rimEdge_or_firstNextBnd_mem_of_isBase {m : ℕ} (hm : 3 ≤ m)
    {B : Set (Sym2 (Option (Fin m)))} (hB : (wheelMatroid m).IsBase B)
    (hSc : (Set.univ \ {i : Fin m | wheelSpoke m i ∈ B}).Nonempty)
    {a : Fin m} (haS : wheelSpoke m a ∈ B) (hnaS : wheelSpoke m (wheelNext hm a) ∉ B) :
    let hS : {i : Fin m | wheelSpoke m i ∈ B}.Nonempty := ⟨a, haS⟩
    wheelRimEdge hm a ∈ B ∨
      wheelRimEdge hm (firstNextBnd hm hS hSc (wheelNext hm a)) ∈ B := by
  intro hS
  set S := {i : Fin m | wheelSpoke m i ∈ B}
  set d := firstBndDist hm hS hSc (wheelNext hm a)
  set b := firstNextBnd hm hS hSc (wheelNext hm a)
  let I : Set (Fin m) := {z | ∃ t ≤ d, z = (wheelNext hm)^[t] (wheelNext hm a)}
  have hI_notS : ∀ t ≤ d, (wheelNext hm)^[t] (wheelNext hm a) ∉ S := fun t ht ↦
    (mem_iff_of_lt_firstBndDist hm hS hSc (wheelNext hm a) t ht).not.mpr hnaS
  by_contra! hboth
  rw [wheelMatroid_def,
    graphicMatroid_isBase_iff_connected_and_ncard (SimpleGraph.connected_wheelGraph m)] at hB
  obtain ⟨_, hconn, -⟩ := hB
  let H := (Graph.ofSimpleGraph (SimpleGraph.wheelGraph m)).restrict B
  let VI : Set (Option (Fin m)) := Option.some '' I
  have hna_VI : some (wheelNext hm a) ∈ VI := ⟨wheelNext hm a, ⟨0, Nat.zero_le d, rfl⟩, rfl⟩
  have hnone_notVI : (none : Option (Fin m)) ∉ VI := by simp [VI]
  obtain ⟨_, ⟨p⟩⟩ := Graph.reachable_def.mp
    (hconn.reachable (x := some (wheelNext hm a)) (y := none) (by simp) (by simp))
  have hex_edge : ∀ {u v : Option (Fin m)}, H.Walk u v → u ∈ VI → v ∉ VI → False := by
    intro u v q
    induction q with
    | nil => intro hu hv; exact hv hu
    | @cons x y z e he q' ih =>
      intro hx hz
      by_cases hy : y ∈ VI
      · exact ih hy hz
      · obtain ⟨_, ⟨t, htd, rfl⟩, rfl⟩ := hx
        have heB : e ∈ B := he.1
        have hlink : e = s(some ((wheelNext hm)^[t] (wheelNext hm a)), y) ∧
            e ∈ (SimpleGraph.wheelGraph m).edgeSet := he.2
        cases y with
        | none =>
          have hsp : wheelSpoke m ((wheelNext hm)^[t] (wheelNext hm a)) ∈ B := by
            simpa [wheelSpoke, Sym2.eq_swap, hlink.1] using heB
          exact hI_notS t htd hsp
        | some u' =>
          have hadj : (SimpleGraph.cycleGraph m).Adj ((wheelNext hm)^[t] (wheelNext hm a)) u' := by
            have hmE := hlink.1 ▸ hlink.2
            simpa [SimpleGraph.mem_edgeSet] using hmE
          rcases (cycleGraph_adj_iff_wheelNext hm _ _).mp hadj with rfl | hprev
          · by_cases ht1 : t < d
            · exact hy ⟨_, ⟨t + 1, ht1, by simp [Function.iterate_succ_apply']⟩, rfl⟩
            · have htd' : t = d := by omega
              have hrim : wheelRimEdge hm b ∈ B := by
                have hb_eq : (wheelNext hm)^[t] (wheelNext hm a) = b := by
                  simp [b, firstNextBnd, d, htd']
                simpa [wheelRimEdge, hb_eq, hlink.1] using heB
              exact hboth.2 hrim
          · rcases Nat.eq_zero_or_pos t with rfl | htpos
            · have hu'a : u' = a := wheelNext_injective hm (by simpa using hprev.symm)
              subst hu'a
              have hrim : wheelRimEdge hm u' ∈ B := by
                simpa [wheelRimEdge, Sym2.eq_swap, hlink.1] using heB
              exact hboth.1 hrim
            · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
              have hu' : u' = (wheelNext hm)^[t'] (wheelNext hm a) :=
                wheelNext_injective hm (by simpa [Function.iterate_succ_apply'] using hprev.symm)
              exact hy ⟨u', ⟨t', by omega, hu'⟩, rfl⟩
  exact hex_edge p hna_VI hnone_notVI

private lemma nextBnd_injOn {m : ℕ} (hm : 3 ≤ m) {S : Set (Fin m)}
    (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty) :
    Set.InjOn (fun a ↦ firstNextBnd hm hS hSc (wheelNext hm a)) (wheelBoundaryIndices hm S) := by
  intro a ha c hc heq
  set da := firstBndDist hm hS hSc (wheelNext hm a)
  set dc := firstBndDist hm hS hSc (wheelNext hm c)
  have hback : ∀ r : ℕ, r ≤ da → r ≤ dc →
      (wheelNext hm)^[da - r] (wheelNext hm a) = (wheelNext hm)^[dc - r] (wheelNext hm c) := by
    intro r hrda hrdc
    induction r with
    | zero => simpa [firstNextBnd, da, dc] using heq
    | succ r ih =>
      have h := ih (by omega) (by omega)
      have h1 : da - r = (da - (r + 1)) + 1 := by omega
      have h2 : dc - r = (dc - (r + 1)) + 1 := by omega
      rw [h1, h2, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      exact wheelNext_injective hm h
  rcases lt_trichotomy da dc with hlt | heqd | hgt
  · exfalso
    have h := hback da le_rfl hlt.le
    simp only [Nat.sub_self, Function.iterate_zero_apply] at h
    obtain ⟨k, hk⟩ : ∃ k, dc - da = k + 1 := ⟨dc - da - 1, by omega⟩
    rw [hk, ← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h
    have haeq : a = (wheelNext hm)^[k] (wheelNext hm c) := wheelNext_injective hm h
    exact firstBndDist_min hm hS hSc (wheelNext hm c) (by omega : k < dc) (haeq ▸ ha)
  · have h := hback da le_rfl heqd.le
    rw [heqd, Nat.sub_self, Function.iterate_zero_apply, Function.iterate_zero_apply] at h
    exact wheelNext_injective hm h
  · exfalso
    have h := hback dc hgt.le le_rfl
    simp only [Nat.sub_self, Function.iterate_zero_apply] at h
    obtain ⟨k, hk⟩ : ∃ k, da - dc = k + 1 := ⟨da - dc - 1, by omega⟩
    rw [hk, ← Function.iterate_succ_apply, Function.iterate_succ_apply'] at h
    have hceq : c = (wheelNext hm)^[k] (wheelNext hm a) := wheelNext_injective hm h.symm
    exact firstBndDist_min hm hS hSc (wheelNext hm a) (by omega : k < da) (hceq ▸ hc)

private lemma boundary_rim_uniform_of_isColoring {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (hP : IsColoring (wheelMatroid m) P) :
    let S := {i : Fin m | wheelSpoke m i ∈ P.1}
    (∀ i : Fin m, wheelRimEdge hm i ∈ P.1 ↔ wheelNext hm i ∉ S) ∨
      (∀ i : Fin m, wheelRimEdge hm i ∈ P.1 ↔ i ∉ S) := by
  intro S
  have hB1 : (wheelMatroid m).IsBase P.1 := hP.isBasisPair.isBase_fst
  have hB2 : (wheelMatroid m).IsBase P.2 := hP.isBasisPair.isBase_snd
  have hS : S.Nonempty := exists_spoke_mem_of_isBase hm hB1
  have hSc : (Set.univ \ S).Nonempty := by
    obtain ⟨j, hj⟩ := exists_spoke_mem_of_isBase hm hB2
    exact ⟨j, trivial, hP.isBasisPair.disjoint.notMem_of_mem_right hj⟩
  have hint_in : ∀ i : Fin m, i ∈ S → wheelNext hm i ∈ S → wheelRimEdge hm i ∉ P.1 :=
    fun i hi hni ↦ notMem_rimEdge_of_spokes_mem_isBase hm hB1 hi hni
  have hU : P.1 ∪ P.2 = (SimpleGraph.wheelGraph m).edgeSet := by
    simpa [wheelMatroid_ground] using hP.union_eq_ground
  have hsp2 : ∀ i : Fin m, i ∉ S ↔ wheelSpoke m i ∈ P.2 := fun i ↦
    ⟨fun hi ↦ (hU ▸ wheelSpoke_mem_edgeSet m i).resolve_left hi,
      fun hi ↦ hP.isBasisPair.disjoint.notMem_of_mem_right hi⟩
  have hint_out : ∀ i : Fin m, i ∉ S → wheelNext hm i ∉ S → wheelRimEdge hm i ∈ P.1 := by
    intro i hi hni
    have hn2 := notMem_rimEdge_of_spokes_mem_isBase hm hB2 ((hsp2 i).mp hi) ((hsp2 _).mp hni)
    exact (hU ▸ wheelRimEdge_mem_edgeSet hm i).resolve_right hn2
  let R := {i : Fin m | wheelRimEdge hm i ∈ P.1}
  let Bp := {i : Fin m | i ∈ S ∧ wheelNext hm i ∉ S}
  let Bm := {i : Fin m | i ∉ S ∧ wheelNext hm i ∈ S}
  let Iout := {i : Fin m | i ∉ S ∧ wheelNext hm i ∉ S}
  let Bnd := wheelBoundaryIndices hm S
  have hP1_split : P.1 = wheelSpoke m '' S ∪ wheelRimEdge hm '' R := by
    ext e
    refine ⟨fun he ↦ ?_, ?_⟩
    · have hE := hP.isBasisPair.subset_ground_fst he
      rw [wheelMatroid_ground, edgeSet_wheelGraph hm] at hE
      rcases hE with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨i, he, rfl⟩
      · exact Or.inr ⟨i, he, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) <;> exact hi
  have hSR_card : S.ncard + R.ncard = m := by
    have hc := hP.isBasisPair.ncard_fst
    rw [wheelMatroid_rank] at hc
    rw [hP1_split, ncard_union_eq
      ((disjoint_range_wheelSpoke_wheelRimEdge hm).mono
        (image_subset_range _ _) (image_subset_range _ _))
      (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (wheelSpoke_injective m),
      Set.ncard_image_of_injective _ (wheelRimEdge_injective hm)] at hc
    exact hc
  have hR_split : R = Iout ∪ (Bnd ∩ R) := by
    ext i
    simp only [R, Bnd, wheelBoundaryIndices, Iout, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hi ↦ by
        by_cases h1 : i ∈ S <;> by_cases h2 : wheelNext hm i ∈ S
        · exact (hint_in i h1 h2 hi).elim
        · exact Or.inr ⟨by tauto, hi⟩
        · exact Or.inr ⟨by tauto, hi⟩
        · exact Or.inl ⟨h1, h2⟩,
      fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ hint_out i h1 h2) And.right⟩
  have hR_dj : Disjoint Iout (Bnd ∩ R) :=
    disjoint_left.mpr fun _ ha ⟨hb, _⟩ ↦ hb (iff_of_false ha.1 ha.2)
  have hBpBm : Bp.ncard = Bm.ncard := ncard_pos_boundary_eq_neg_boundary hm S
  have hIout_card : Iout.ncard + Bp.ncard = m - S.ncard := by
    have heq : Iout ∪ Bm = Set.univ \ S := by
      ext i; simp only [Iout, Bm, mem_union, mem_ofPred_eq, mem_sdiff, mem_univ, true_and]; tauto
    have hsdiff := ncard_inter_add_ncard_sdiff_eq_ncard (Set.univ : Set (Fin m)) S (Set.toFinite _)
    rw [univ_inter, Set.ncard_univ, Nat.card_fin] at hsdiff
    have hdj : Disjoint Iout Bm := disjoint_left.mpr fun _ ha hb ↦ ha.2 hb.2
    have hu := congrArg Set.ncard heq
    rw [ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _), ← hBpBm] at hu
    omega
  have hbnd_R_card : (Bnd ∩ R).ncard = Bp.ncard := by
    have hc := congrArg Set.ncard hR_split
    rw [ncard_union_eq hR_dj (Set.toFinite _) (Set.toFinite _)] at hc
    omega
  let nb : Fin m → Fin m := fun a ↦ firstNextBnd hm hS hSc (wheelNext hm a)
  have hnb_Bp_Bm : ∀ a ∈ Bp, nb a ∈ Bm := fun a ha ↦ by
    have hmem := firstNextBnd_mem hm hS hSc (wheelNext hm a)
    have hnotS : nb a ∉ S :=
      (mem_iff_of_lt_firstBndDist hm hS hSc (wheelNext hm a) _ le_rfl).not.mpr ha.2
    simp only [wheelBoundaryIndices, mem_ofPred_eq] at hmem
    exact ⟨hnotS, by tauto⟩
  have hnb_Bm_Bp : ∀ b ∈ Bm, nb b ∈ Bp := fun b hb ↦ by
    have hmem := firstNextBnd_mem hm hS hSc (wheelNext hm b)
    have hinS : nb b ∈ S :=
      (mem_iff_of_lt_firstBndDist hm hS hSc (wheelNext hm b) _ le_rfl).mpr hb.2
    simp only [wheelBoundaryIndices, mem_ofPred_eq] at hmem
    exact ⟨hinS, by tauto⟩
  have hBnd_eq : Bnd = Bp ∪ Bm := by
    ext i; simp only [Bnd, wheelBoundaryIndices, Bp, Bm, mem_union, mem_ofPred_eq]; tauto
  have hBp_sub : Bp ⊆ Bnd := by rw [hBnd_eq]; exact subset_union_left
  have hBm_sub : Bm ⊆ Bnd := by rw [hBnd_eq]; exact subset_union_right
  have hBp_dj_Bm : Disjoint Bp Bm := disjoint_left.mpr fun _ ha hb ↦ hb.1 ha.1
  have hnb_or1 : ∀ a ∈ Bp, a ∈ R ∨ nb a ∈ R := fun a ha ↦
    rimEdge_or_firstNextBnd_mem_of_isBase hm hB1 hSc ha.1 ha.2
  have hnb_nand2 : ∀ b ∈ Bm, ¬ (b ∈ R ∧ nb b ∈ R) := by
    intro b hb ⟨hbR, hnbR⟩
    let S2 := {i : Fin m | wheelSpoke m i ∈ P.2}
    have hS2_eq : S2 = Set.univ \ S := by ext i; simp [S2, ← hsp2]
    have hSc2 : (Set.univ \ S2).Nonempty := by
      obtain ⟨i, hi⟩ := hS; exact ⟨i, trivial, fun h ↦ (hS2_eq ▸ h).2 hi⟩
    have hbS2 : wheelSpoke m b ∈ P.2 := (hsp2 b).mp hb.1
    have hnbS2 : wheelSpoke m (wheelNext hm b) ∉ P.2 := fun h ↦ ((hsp2 _).mpr h) hb.2
    have hor := rimEdge_or_firstNextBnd_mem_of_isBase hm hB2 hSc2 hbS2 hnbS2
    dsimp only at hor
    have hBnd2 : wheelBoundaryIndices hm S2 = wheelBoundaryIndices hm S := by
      rw [hS2_eq, wheelBoundaryIndices_compl]
    have hd_eq : firstBndDist hm ⟨b, hbS2⟩ hSc2 (wheelNext hm b) =
        firstBndDist hm hS hSc (wheelNext hm b) := by
      refine le_antisymm ?_ ?_
      · by_contra! hlt
        exact firstBndDist_min hm ⟨b, hbS2⟩ hSc2 (wheelNext hm b) hlt
          (hBnd2 ▸ firstBndDist_spec hm hS hSc (wheelNext hm b))
      · by_contra! hlt
        exact firstBndDist_min hm hS hSc (wheelNext hm b) hlt
          (hBnd2.symm ▸ firstBndDist_spec hm ⟨b, hbS2⟩ hSc2 (wheelNext hm b))
    have hnb_eq : firstNextBnd hm ⟨b, hbS2⟩ hSc2 (wheelNext hm b) = nb b := by
      simp only [firstNextBnd, nb]; exact congrArg (fun k ↦ (wheelNext hm)^[k] _) hd_eq
    rw [hnb_eq] at hor
    rcases hor with hr1 | hr2
    · exact hP.isBasisPair.disjoint.notMem_of_mem_left hbR hr1
    · exact hP.isBasisPair.disjoint.notMem_of_mem_left hnbR hr2
  have hsub1 : nb '' (Bp \ R) ⊆ Bm ∩ R := by
    rintro _ ⟨a, ⟨haBp, haR⟩, rfl⟩
    exact ⟨hnb_Bp_Bm a haBp, (hnb_or1 a haBp).resolve_left haR⟩
  have hsplit_bndR : (Bp ∩ R).ncard + (Bm ∩ R).ncard = Bp.ncard := by
    have heq : Bnd ∩ R = (Bp ∩ R) ∪ (Bm ∩ R) := by rw [hBnd_eq, union_inter_distrib_right]
    have hdj : Disjoint (Bp ∩ R) (Bm ∩ R) := hBp_dj_Bm.mono inter_subset_left inter_subset_left
    rw [← hbnd_R_card, heq, ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _)]
  have hBp_sdiff : (Bp ∩ R).ncard + (Bp \ R).ncard = Bp.ncard :=
    ncard_inter_add_ncard_sdiff_eq_ncard Bp R (Set.toFinite _)
  have himg_eq1 : nb '' (Bp \ R) = Bm ∩ R := by
    refine Set.eq_of_subset_of_ncard_le hsub1 ?_ (Set.toFinite _)
    rw [((nextBnd_injOn hm hS hSc).mono (sdiff_subset.trans hBp_sub)).ncard_image]
    omega
  have hsub2 : nb '' (Bm ∩ R) ⊆ Bp \ R := by
    rintro _ ⟨b, ⟨hbBm, hbR⟩, rfl⟩
    exact ⟨hnb_Bm_Bp b hbBm, fun hnbR ↦ hnb_nand2 b hbBm ⟨hbR, hnbR⟩⟩
  have himg_eq2 : nb '' (Bm ∩ R) = Bp \ R := by
    refine Set.eq_of_subset_of_ncard_le hsub2 ?_ (Set.toFinite _)
    rw [((nextBnd_injOn hm hS hSc).mono (inter_subset_left.trans hBm_sub)).ncard_image]
    omega
  have hnb_flip_R : ∀ x ∈ Bnd, (nb x ∈ R ↔ x ∉ R) := by
    intro x hx
    have hx' : x ∈ Bp ∪ Bm := hBnd_eq ▸ hx
    rcases hx' with hxBp | hxBm
    · refine ⟨fun hnbR hxR ↦ ?_, fun hxR ↦ (hnb_or1 x hxBp).resolve_left hxR⟩
      have hmem : nb x ∈ nb '' (Bp \ R) := himg_eq1.symm ▸ ⟨hnb_Bp_Bm x hxBp, hnbR⟩
      obtain ⟨a, ⟨haBp, haR⟩, heq⟩ := hmem
      exact haR ((nextBnd_injOn hm hS hSc (hBp_sub haBp) (hBp_sub hxBp) heq) ▸ hxR)
    · refine ⟨fun hnbR hxR ↦ hnb_nand2 x hxBm ⟨hxR, hnbR⟩, fun hxR ↦ ?_⟩
      by_contra hnbR
      have hmem : nb x ∈ nb '' (Bm ∩ R) := himg_eq2.symm ▸ ⟨hnb_Bm_Bp x hxBm, hnbR⟩
      obtain ⟨b, ⟨hbBm, hbR⟩, heq⟩ := hmem
      exact hxR ((nextBnd_injOn hm hS hSc (hBm_sub hbBm) (hBm_sub hxBm) heq) ▸ hbR)
  let orientAt : Fin m → Prop := fun x ↦
    (firstNextBnd hm hS hSc x ∈ R ↔ firstNextBnd hm hS hSc x ∈ Bp)
  have horient_step : ∀ x : Fin m, orientAt x ↔ orientAt (wheelNext hm x) := by
    intro x
    by_cases hx : x ∈ Bnd
    · simp only [orientAt, firstNextBnd_of_mem hm hS hSc hx]
      change (x ∈ R ↔ x ∈ Bp) ↔ (nb x ∈ R ↔ nb x ∈ Bp)
      rw [hnb_flip_R x hx]
      have hx' : x ∈ Bp ∪ Bm := hBnd_eq ▸ hx
      rcases hx' with hxBp | hxBm
      · have h1 : nb x ∉ Bp := hBp_dj_Bm.notMem_of_mem_right (hnb_Bp_Bm x hxBp)
        tauto
      · have h1 : x ∉ Bp := hBp_dj_Bm.notMem_of_mem_right hxBm
        have h2 : nb x ∈ Bp := hnb_Bm_Bp x hxBm
        tauto
    · simp only [orientAt, firstNextBnd_of_notMem hm hS hSc hx]
  have horient_iter : ∀ (k : ℕ) (x : Fin m), orientAt ((wheelNext hm)^[k] x) ↔ orientAt x := by
    intro k x; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ← horient_step, ih]
  obtain ⟨a₀, ha₀⟩ := exists_pos_boundary_of_nonempty hm hS hSc
  have horient_all : ∀ x : Fin m, orientAt x ↔ orientAt a₀ := fun x ↦ by
    obtain ⟨k, rfl⟩ := exists_iterate_wheelNext_eq hm a₀ x
    exact horient_iter k a₀
  by_cases ha₀_pos : orientAt a₀
  · left
    intro i
    by_cases hi : i ∈ Bnd
    · have h := (horient_all i).mpr ha₀_pos
      simp only [orientAt, firstNextBnd_of_mem hm hS hSc hi] at h
      change i ∈ R ↔ wheelNext hm i ∉ S
      rw [h]
      have hi' : i ∈ Bp ∪ Bm := hBnd_eq ▸ hi
      rcases hi' with hiBp | hiBm
      · exact iff_of_true hiBp hiBp.2
      · exact iff_of_false (hBp_dj_Bm.notMem_of_mem_right hiBm) (not_not.mpr hiBm.2)
    · simp only [Bnd, wheelBoundaryIndices, mem_ofPred_eq, not_not] at hi
      by_cases h1 : i ∈ S
      · exact iff_of_false (hint_in i h1 (hi.mp h1)) (not_not.mpr (hi.mp h1))
      · exact iff_of_true (hint_out i h1 (hi.not.mp h1)) (hi.not.mp h1)
  · right
    intro i
    by_cases hi : i ∈ Bnd
    · have h := (horient_all i).not.mpr ha₀_pos
      simp only [orientAt, firstNextBnd_of_mem hm hS hSc hi] at h
      change i ∈ R ↔ i ∉ S
      have hi' : i ∈ Bp ∪ Bm := hBnd_eq ▸ hi
      rcases hi' with hiBp | hiBm
      · have hnR : i ∉ R := fun hiR ↦ h (iff_of_true hiR hiBp)
        exact iff_of_false hnR (not_not.mpr hiBp.1)
      · have hnBp : i ∉ Bp := hBp_dj_Bm.notMem_of_mem_right hiBm
        have hiR : i ∈ R := by by_contra hnR; exact h (iff_of_false hnR hnBp)
        exact iff_of_true hiR hiBm.1
    · simp only [Bnd, wheelBoundaryIndices, mem_ofPred_eq, not_not] at hi
      by_cases h1 : i ∈ S
      · exact iff_of_false (hint_in i h1 (hi.mp h1)) (not_not.mpr h1)
      · exact iff_of_true (hint_out i h1 (hi.not.mp h1)) h1

/-- Red spoke-index set `{i : Fin m | wheelSpoke m i ∈ P.1}` of a pair `P`. -/
def wheelRedSpokes (m : ℕ)
    (P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))) : Set (Fin m) :=
  {i : Fin m | wheelSpoke m i ∈ P.1}

lemma wheelRedSpokes_def (m : ℕ)
    (P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))) :
    wheelRedSpokes m P = {i : Fin m | wheelSpoke m i ∈ P.1} := rfl

@[simp] theorem mem_wheelRedSpokes_iff {m : ℕ}
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))} {i : Fin m} :
    i ∈ wheelRedSpokes m P ↔ wheelSpoke m i ∈ P.1 := Iff.rfl

@[simp] theorem wheelRedSpokes_wheelColoring {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    (S : Set (Fin m)) : wheelRedSpokes m (wheelColoring hm o S) = S := by
  ext i; simp [wheelRedSpokes]

/-- Complete classification of wheel colorings (`3 ≤ m`): `P` is a coloring of `wheelMatroid m`
if and only if `P = wheelColoring hm o S` for some orientation `o` and nonempty proper spoke-index
set `S`. -/
theorem isColoring_wheelMatroid_iff {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))} :
    IsColoring (wheelMatroid m) P ↔
      ∃ (o : WheelOrientation) (S : Set (Fin m)),
        S.Nonempty ∧ (Set.univ \ S).Nonempty ∧ P = wheelColoring hm o S := by
  refine ⟨fun hP ↦ ?_, fun ⟨o, S, hS, hSc, hEq⟩ ↦ hEq ▸ isColoring_wheelColoring hm o hS hSc⟩
  let S := wheelRedSpokes m P
  have hS : S.Nonempty := exists_spoke_mem_of_isBase hm hP.isBasisPair.isBase_fst
  have hSc : (Set.univ \ S).Nonempty := by
    obtain ⟨j, hj⟩ := exists_spoke_mem_of_isBase hm hP.isBasisPair.isBase_snd
    exact ⟨j, trivial, hP.isBasisPair.disjoint.notMem_of_mem_right hj⟩
  have hP1_eq : ∀ o : WheelOrientation,
      P.1 = wheelTree hm o S → P = wheelColoring hm o S := by
    intro o h1
    have hcol := isColoring_wheelColoring hm o hS hSc
    refine Prod.ext h1 ?_
    rw [← hP.compl_fst, h1, ← wheelColoring_fst hm o S, hcol.compl_fst, wheelColoring_snd]
  rcases boundary_rim_uniform_of_isColoring hm hP with hpos | hneg
  · refine ⟨.pos, S, hS, hSc, hP1_eq .pos ?_⟩
    ext e
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · have hE := hP.isBasisPair.subset_ground_fst he
      rw [wheelMatroid_ground, edgeSet_wheelGraph hm] at hE
      rcases hE with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (wheelSpoke_mem_wheelTree_iff hm .pos S i).mpr he
      · exact (wheelRimEdge_mem_wheelTree_pos_iff hm S i).mpr ((hpos i).mp he)
    · rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hi
      · exact (hpos i).mpr hi
  · refine ⟨.neg, S, hS, hSc, hP1_eq .neg ?_⟩
    ext e
    refine ⟨fun he ↦ ?_, fun he ↦ ?_⟩
    · have hE := hP.isBasisPair.subset_ground_fst he
      rw [wheelMatroid_ground, edgeSet_wheelGraph hm] at hE
      rcases hE with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact (wheelSpoke_mem_wheelTree_iff hm .neg S i).mpr he
      · exact (wheelRimEdge_mem_wheelTree_neg_iff hm S i).mpr ((hneg i).mp he)
    · rcases he with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · exact hi
      · exact (hneg i).mpr hi

theorem IsColoring.wheelRedSpokes_nonempty {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (hP : IsColoring (wheelMatroid m) P) : (wheelRedSpokes m P).Nonempty := by
  obtain ⟨o, S, hS, _, rfl⟩ := (isColoring_wheelMatroid_iff hm).mp hP
  simpa using hS

theorem IsColoring.compl_wheelRedSpokes_nonempty {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (hP : IsColoring (wheelMatroid m) P) : (Set.univ \ wheelRedSpokes m P).Nonempty := by
  obtain ⟨o, S, _, hSc, rfl⟩ := (isColoring_wheelMatroid_iff hm).mp hP
  simpa using hSc

theorem wheelColoring_inj {m : ℕ} (hm : 3 ≤ m) {o₁ o₂ : WheelOrientation} {S₁ S₂ : Set (Fin m)}
    (hS₁ : S₁.Nonempty) (hSc₁ : (Set.univ \ S₁).Nonempty)
    (hEq : wheelColoring hm o₁ S₁ = wheelColoring hm o₂ S₂) :
    o₁ = o₂ ∧ S₁ = S₂ := by
  have hS : S₁ = S₂ := by
    have h := congrArg (wheelRedSpokes m) hEq; simpa using h
  subst hS
  refine ⟨?_, rfl⟩
  have h1 : wheelTree hm o₁ S₁ = wheelTree hm o₂ S₁ := congrArg Prod.fst hEq
  cases o₁ <;> cases o₂
  · rfl
  · exact (wheelTree_pos_ne_wheelTree_neg hm hS₁ hSc₁ h1).elim
  · exact (wheelTree_pos_ne_wheelTree_neg hm hS₁ hSc₁ h1.symm).elim
  · rfl

/-- Unique orientation (`pos` or `neg`) of a coloring `P` of `wheelMatroid m` (`3 ≤ m`). -/
noncomputable def wheelOrientationOf {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (_hP : IsColoring (wheelMatroid m) P) : WheelOrientation := by
  classical
  exact if P.1 = wheelTree hm .pos (wheelRedSpokes m P) then .pos else .neg

@[simp] theorem wheelColoring_wheelOrientationOf {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (hP : IsColoring (wheelMatroid m) P) :
    wheelColoring hm (wheelOrientationOf hm hP) (wheelRedSpokes m P) = P := by
  classical
  obtain ⟨o, S, hS, hSc, rfl⟩ := (isColoring_wheelMatroid_iff hm).mp hP
  rw [wheelRedSpokes_wheelColoring]
  cases o with
  | pos => simp [wheelOrientationOf]
  | neg =>
    have hne : wheelTree hm .neg S ≠ wheelTree hm .pos S :=
      (wheelTree_pos_ne_wheelTree_neg hm hS hSc).symm
    simp [wheelOrientationOf, hne]

@[simp] theorem wheelOrientationOf_wheelColoring {m : ℕ} (hm : 3 ≤ m) (o : WheelOrientation)
    {S : Set (Fin m)} (hS : S.Nonempty) (hSc : (Set.univ \ S).Nonempty)
    (hP : IsColoring (wheelMatroid m) (wheelColoring hm o S) :=
      isColoring_wheelColoring hm o hS hSc) :
    wheelOrientationOf hm hP = o := by
  have h := wheelColoring_wheelOrientationOf hm hP
  rw [wheelRedSpokes_wheelColoring] at h
  exact (wheelColoring_inj hm hS hSc h).1

theorem wheelOrientationOf_swap {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (hP : IsColoring (wheelMatroid m) P) :
    wheelOrientationOf hm hP.swap = wheelOrientationOf hm hP := by
  obtain ⟨o, S, hS, hSc, rfl⟩ := (isColoring_wheelMatroid_iff hm).mp hP
  have hswap : ((wheelColoring hm o S).2, (wheelColoring hm o S).1) =
      wheelColoring hm o (Set.univ \ S) := wheelColoring_swap hm o S
  have hSc' : (Set.univ \ (Set.univ \ S)).Nonempty := by
    obtain ⟨x, hx⟩ := hS; exact ⟨x, trivial, fun h ↦ h.2 hx⟩
  rw [wheelOrientationOf_wheelColoring hm o hS hSc]
  have hsw := (wheelColoring_wheelOrientationOf hm hP.swap).trans hswap
  have hsp : wheelRedSpokes m ((wheelColoring hm o S).2, (wheelColoring hm o S).1) =
      Set.univ \ S := by rw [hswap, wheelRedSpokes_wheelColoring]
  rw [hsp] at hsw
  exact (wheelColoring_inj hm hSc hSc' hsw).1

theorem wheelRedSpokes_swap {m : ℕ} (hm : 3 ≤ m)
    {P : Set (Sym2 (Option (Fin m))) × Set (Sym2 (Option (Fin m)))}
    (hP : IsColoring (wheelMatroid m) P) :
    wheelRedSpokes m (P.2, P.1) = Set.univ \ wheelRedSpokes m P := by
  obtain ⟨o, S, _, _, rfl⟩ := (isColoring_wheelMatroid_iff hm).mp hP
  rw [wheelColoring_swap, wheelRedSpokes_wheelColoring, wheelRedSpokes_wheelColoring]

end WheelColorings

end Papers.arxiv_2211_12750

