module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Thankachy, Elias John Thomas, Ullas
   Chandran, James Tuite, Gabriele Di Stefano, Grahame Erskine, "On the Vertex Position Number
   of Graphs", arXiv:2209.00359, https://arxiv.org/abs/2209.00359. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00359.Defs
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import PaperLib.Combinatorics.SimpleGraph.QueueBfs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computational Complexity of the Vertex Position Number

Formalization of Section 5 of Thankachy, Thomas, Chandran, Tuite, Di Stefano, and Erskine,
"On the Vertex Position Number of Graphs" (`arXiv:2209.00359`):

1. **Reduced graph $\widetilde{G}_x$ and geodesic closure $G^*_x$ (Definitions 5.1–5.3)**:
   `reducedGraph` removes edges between vertices at equal extended distance from `x`, and
   `geodesicClosureGraph` adds chords between vertices lying on common geodesics from `x`,
   illustrated on the 9-vertex example of Figure 5.1 (`fig51Graph`).
2. **Comparability graph characterization (Lemma 5.4)**:
   `geodesicClosureOrder` defines `u ≤ v` when `u` lies on an `x,v`-geodesic, proving
   `(geodesicClosureGraph G x).IsComparabilityGraph`.
3. **Reduction to maximum independent set in $G^*_x - x$ (Lemmas 5.5 and 5.6)**:
   proofs that `IsVertexPositionSet G x S ↔ IsVertexPositionSet (reducedGraph G x) x S`,
   `IsVertexPositionSet G x S ↔ (geodesicClosureGraph G x).IsIndepSet S`, and
   `vertexPositionNum G x = ((geodesicClosureGraph G x).induce {v | v ≠ x}).indepNum` for
   connected graphs of order `n ≥ 2`.
4. **Algorithm A, print-typo counterexample, and complexity bounds (Theorem 5.7, Corollary 5.8)**:
   executable BFS construction `algorithmAGraphOn` / `algorithmAGraph`, proof
   `algorithmAGraph G x = geodesicClosureGraph G x`, counterexample on `pathGraph 4` (`x = 0`)
   for the literal line-12 `add uv` print typo, and asymptotic bounds
   $O(n m \log(n^2/m))$ for $p_x(G)$ and $O(n^4 \log n)$ for $\mathrm{vp}(G)$ and
   $\mathrm{vp}^-(G)$ under standard Lean axioms.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2209_00359

/-! ### 1. Reduced Graph $\widetilde{G}_x$ and Geodesic Closure Graph $G^*_x$ -/

section ReducedAndClosure

variable {V : Type*}

/-- Definition 5.2: The *reduced graph* `\widetilde{G}_x` obtained from `G` by removing all edges
connecting vertices at the same extended distance from `x`. -/
def reducedGraph (G : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ G.edist x u ≠ G.edist x v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Definitional expansion of `reducedGraph`. -/
lemma reducedGraph_def (G : SimpleGraph V) (x : V) :
    reducedGraph G x =
      { Adj := fun u v ↦ G.Adj u v ∧ G.edist x u ≠ G.edist x v
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩ } := rfl

/-- Adjacency characterization for `reducedGraph`. -/
@[simp, grind =]
theorem reducedGraph_adj {G : SimpleGraph V} {x u v : V} :
    (reducedGraph G x).Adj u v ↔ G.Adj u v ∧ G.edist x u ≠ G.edist x v := Iff.rfl

/-- `reducedGraph G x` is a spanning subgraph of `G`. -/
theorem reducedGraph_le (G : SimpleGraph V) (x : V) : reducedGraph G x ≤ G := fun _ _ h ↦ h.1

private lemma walk_reverse_cons_eq {G : SimpleGraph V} {x y u : V} {p : G.Walk x y}
    {huv : G.Adj y u} {r : G.Walk u x} (hrev : p.reverse = .cons huv r) :
    p = r.reverse.concat huv.symm := by
  rw [← p.reverse_reverse, hrev, Walk.reverse_cons]; rfl

private def liftGeodesicToReduced {G : SimpleGraph V} {x : V} :
    ∀ (n : ℕ) {y : V} (p : G.Walk x y), p.length = n → p.IsGeodesic →
      { q : (reducedGraph G x).Walk x y // q.length = p.length ∧ q.support = p.support }
  | 0, _, p, hlen, _ => by
      cases p with | nil => exact ⟨.nil, rfl, rfl⟩ | cons _ _ => simp at hlen
  | n + 1, y, p, hlen, hp => by
      cases hrev : p.reverse with
      | nil => cases p <;> simp at hrev hlen
      | @cons _ u _ huv q_rev =>
        have hp_eq := walk_reverse_cons_eq hrev; subst hp_eq
        have hq_len : q_rev.reverse.length = n := by
          simp only [Walk.length_concat, Walk.length_reverse] at hlen ⊢; omega
        have hq : q_rev.reverse.IsGeodesic :=
          hp.of_isSubwalk (Walk.isSubwalk_concat q_rev.reverse huv.symm)
        obtain ⟨q', hq'len, hq'supp⟩ := liftGeodesicToReduced n q_rev.reverse hq_len hq
        have hru : G.Reachable x u := ⟨q_rev.reverse⟩
        have hrv : G.Reachable x y := ⟨q_rev.reverse.concat huv.symm⟩
        have hne : G.edist x u ≠ G.edist x y := by
          rw [← hru.coe_dist_eq_edist, ← hrv.coe_dist_eq_edist, ← hq, ← hp, Walk.length_concat]
          exact_mod_cast Nat.ne_of_lt (Nat.lt_succ_self _)
        exact ⟨q'.concat (reducedGraph_adj.mpr ⟨huv.symm, hne⟩),
          by rw [Walk.length_concat, Walk.length_concat, hq'len],
          by rw [Walk.support_concat, Walk.support_concat, hq'supp]⟩

/-- Extended distance from `x` is unchanged in `reducedGraph G x`. -/
theorem reducedGraph_edist_eq (G : SimpleGraph V) (x u : V) :
    (reducedGraph G x).edist x u = G.edist x u := by
  apply le_antisymm
  · by_cases hr : G.Reachable x u
    · obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
      obtain ⟨q, hqlen, _⟩ :=
        liftGeodesicToReduced p.length p rfl ((Walk.isGeodesic_iff_edist p).mpr hp)
      exact (Walk.edist_le q).trans_eq ((congrArg Nat.cast hqlen).trans hp)
    · simp [edist_eq_top_of_not_reachable hr]
  · by_cases hr : (reducedGraph G x).Reachable x u
    · obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_edist
      let p : G.Walk x u := q.map (Hom.ofLE (reducedGraph_le G x))
      exact (Walk.edist_le p).trans_eq ((congrArg Nat.cast (q.length_map _)).trans hq)
    · simp [edist_eq_top_of_not_reachable hr]

/-- A walk starting at `x` in `reducedGraph G x` is a geodesic iff its projection to `G` is. -/
theorem isGeodesic_map_reducedGraph_iff {G : SimpleGraph V} {x y : V}
    (q : (reducedGraph G x).Walk x y) :
    (q.map (Hom.ofLE (reducedGraph_le G x))).IsGeodesic ↔ q.IsGeodesic := by
  rw [Walk.isGeodesic_iff_edist, Walk.isGeodesic_iff_edist, Walk.length_map]
  exact reducedGraph_edist_eq G x y ▸ Iff.rfl

private lemma lift_geodesic_isGeodesic {G : SimpleGraph V} {x w : V}
    {p : G.Walk x w} (hp : p.IsGeodesic) :
    ∃ q : (reducedGraph G x).Walk x w, q.IsGeodesic ∧ q.support = p.support := by
  obtain ⟨q, hqlen, hqsupp⟩ := liftGeodesicToReduced p.length p rfl hp
  refine ⟨q, (Walk.isGeodesic_iff_edist q).mpr ?_, hqsupp⟩
  rw [hqlen, reducedGraph_edist_eq, ← Walk.isGeodesic_iff_edist]; exact hp

/-- Definition 5.3: The *geodesic closure graph* `G^*_x` obtained from `\widetilde{G}_x` by
adding an edge between every pair of distinct vertices lying on a common geodesic from `x`. -/
def geodesicClosureGraph (G : SimpleGraph V) (x : V) : SimpleGraph V where
  Adj u v := u ≠ v ∧
    ((∃ p : G.Walk x u, p.IsGeodesic ∧ v ∈ p.support) ∨
     (∃ p : G.Walk x v, p.IsGeodesic ∧ u ∈ p.support))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `geodesicClosureGraph`. -/
lemma geodesicClosureGraph_def (G : SimpleGraph V) (x : V) :
    geodesicClosureGraph G x =
      { Adj := fun u v ↦ u ≠ v ∧
          ((∃ p : G.Walk x u, p.IsGeodesic ∧ v ∈ p.support) ∨
           (∃ p : G.Walk x v, p.IsGeodesic ∧ u ∈ p.support))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `geodesicClosureGraph`. -/
@[simp, grind =]
theorem geodesicClosureGraph_adj {G : SimpleGraph V} {x u v : V} :
    (geodesicClosureGraph G x).Adj u v ↔ u ≠ v ∧
      ((∃ p : G.Walk x u, p.IsGeodesic ∧ v ∈ p.support) ∨
       (∃ p : G.Walk x v, p.IsGeodesic ∧ u ∈ p.support)) := Iff.rfl

/-- `geodesicClosureGraph G x` equals `reducedGraph G x` together with edges joining any two
distinct vertices on any geodesic from `x` in `reducedGraph G x` (Definition 5.3). -/
theorem geodesicClosureGraph_adj_iff_reducedGraph_sup_chords {G : SimpleGraph V} {x u v : V} :
    (geodesicClosureGraph G x).Adj u v ↔
      (reducedGraph G x).Adj u v ∨
        ∃ (w : V) (p : (reducedGraph G x).Walk x w),
          p.IsGeodesic ∧ u ∈ p.support ∧ v ∈ p.support ∧ u ≠ v := by
  constructor
  · rintro ⟨hne, ⟨p, hp, hv⟩ | ⟨p, hp, hu⟩⟩
    · obtain ⟨q, hq, hqsupp⟩ := lift_geodesic_isGeodesic hp
      exact Or.inr ⟨u, q, hq, hqsupp ▸ p.end_mem_support, hqsupp ▸ hv, hne⟩
    · obtain ⟨q, hq, hqsupp⟩ := lift_geodesic_isGeodesic hp
      exact Or.inr ⟨v, q, hq, hqsupp ▸ hu, hqsupp ▸ p.end_mem_support, hne⟩
  · rintro (⟨hadj, hne_ed⟩ | ⟨w, q, hqgeo, hu, hv, hne⟩)
    · by_cases hru : G.Reachable x u
      · have hrv : G.Reachable x v := hru.trans hadj.reachable
        have hne_d : G.dist x u ≠ G.dist x v := fun heq ↦ hne_ed
          (by rw [← hru.coe_dist_eq_edist, ← hrv.coe_dist_eq_edist, heq])
        have hle1 : G.dist x v ≤ G.dist x u + 1 :=
          (hadj.reachable.dist_triangle_right x).trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj])
        have hle2 : G.dist x u ≤ G.dist x v + 1 :=
          (hadj.symm.reachable.dist_triangle_right x).trans_eq
            (by rw [dist_eq_one_iff_adj.mpr hadj.symm])
        refine ⟨hadj.ne, ?_⟩
        by_cases hlt : G.dist x u < G.dist x v
        · obtain ⟨p, hp⟩ := hru.exists_walk_length_eq_dist
          exact Or.inr ⟨p.concat hadj, by rw [Walk.isGeodesic_iff, Walk.length_concat, hp]; omega,
            by simp [Walk.support_concat]⟩
        · obtain ⟨p, hp⟩ := hrv.exists_walk_length_eq_dist
          exact Or.inl ⟨p.concat hadj.symm,
            by rw [Walk.isGeodesic_iff, Walk.length_concat, hp]; omega,
            by simp [Walk.support_concat]⟩
      · exact absurd ((edist_eq_top_of_not_reachable hru).trans
          (edist_eq_top_of_not_reachable fun h ↦ hru (h.trans hadj.symm.reachable)).symm) hne_ed
    · let p : G.Walk x w := q.map (Hom.ofLE (reducedGraph_le G x))
      have hp : p.IsGeodesic := (isGeodesic_map_reducedGraph_iff q).mpr hqgeo
      obtain ⟨p₁, p₂, hcat⟩ := p.mem_support_iff_exists_append.mp
        (by rw [Walk.support_map]; exact List.mem_map_of_mem hu)
      have hvp : v ∈ p.support := by rw [Walk.support_map]; exact List.mem_map_of_mem hv
      rw [hcat] at hp hvp; rw [Walk.support_append, List.mem_append] at hvp
      refine ⟨hne, ?_⟩
      rcases hvp with hv₁ | hv₂
      · exact Or.inl ⟨p₁, hp.of_append_left, hv₁⟩
      · obtain ⟨r₁, r₂, hcat₂⟩ := p₂.mem_support_iff_exists_append.mp (List.mem_of_mem_tail hv₂)
        subst hcat₂; rw [Walk.append_assoc] at hp
        exact Or.inr ⟨p₁.append r₁, hp.of_append_left,
          by rw [Walk.support_append]; exact List.mem_append_left _ p₁.end_mem_support⟩

/-- `reducedGraph G x` is a spanning subgraph of `geodesicClosureGraph G x`. -/
theorem reducedGraph_le_geodesicClosureGraph (G : SimpleGraph V) (x : V) :
    reducedGraph G x ≤ geodesicClosureGraph G x :=
  fun _ _ h ↦ geodesicClosureGraph_adj_iff_reducedGraph_sup_chords.mpr (Or.inl h)

/-- In `geodesicClosureGraph G x`, `x` is adjacent to every reachable vertex `v ≠ x`. -/
theorem adj_geodesicClosureGraph_of_reachable {G : SimpleGraph V} {x v : V}
    (hr : G.Reachable x v) (hne : x ≠ v) : (geodesicClosureGraph G x).Adj x v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  exact ⟨hne, Or.inr ⟨p, (Walk.isGeodesic_iff_edist p).mpr hp, p.start_mem_support⟩⟩

end ReducedAndClosure

/-! ### 2. Lemma 5.4: Comparability Graph Characterization -/

section ComparabilityGraph

variable {V : Type*}

/-- The partial order on `V` associated with `geodesicClosureGraph G x` (Lemma 5.4):
`u ≤ v` iff `u = v` or `u` lies on an `x,v`-geodesic in `G`. -/
@[instance_reducible]
def geodesicClosureOrder (G : SimpleGraph V) (x : V) : PartialOrder V where
  le u v := u = v ∨ ∃ p : G.Walk x v, p.IsGeodesic ∧ u ∈ p.support
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | ⟨p₁, hp₁, ha⟩; · exact hbc
    rcases hbc with rfl | ⟨p₂, hp₂, hb⟩; · exact Or.inr ⟨p₁, hp₁, ha⟩
    obtain ⟨q₁, q₂, hcat⟩ := p₂.mem_support_iff_exists_append.mp hb; subst hcat
    have hgeo : (p₁.append q₂).IsGeodesic := by
      rw [Walk.isGeodesic_iff, Walk.length_append, hp₁, ← hp₂.of_append_left, ← Walk.length_append]
      exact hp₂
    exact Or.inr ⟨p₁.append q₂, hgeo, by rw [Walk.support_append]; exact List.mem_append_left _ ha⟩
  le_antisymm a b hab hba := by
    rcases hab with rfl | ⟨p₁, hp₁, ha⟩; · rfl
    rcases hba with rfl | ⟨p₂, hp₂, hb⟩; · rfl
    obtain ⟨q₁, r₁, hcat₁⟩ := p₁.mem_support_iff_exists_append.mp ha; subst hcat₁
    obtain ⟨q₂, r₂, hcat₂⟩ := p₂.mem_support_iff_exists_append.mp hb; subst hcat₂
    have hd_ab : G.dist x a + r₁.length = G.dist x b := by
      rw [← hp₁.of_append_left, ← Walk.length_append]; exact hp₁
    have hd_ba : G.dist x b + r₂.length = G.dist x a := by
      rw [← hp₂.of_append_left, ← Walk.length_append]; exact hp₂
    cases r₁ with | nil => rfl | cons _ _ => simp at hd_ab; omega

/-- The comparability graph of `geodesicClosureOrder G x` equals `geodesicClosureGraph G x`. -/
theorem comparabilityGraph_geodesicClosureOrder (G : SimpleGraph V) (x : V) :
    @Order.comparabilityGraph V (geodesicClosureOrder G x) = geodesicClosureGraph G x := by
  let _ : PartialOrder V := geodesicClosureOrder G x
  ext u v
  have hlt : ∀ a b : V, a < b ↔ a ≠ b ∧ ∃ p : G.Walk x b, p.IsGeodesic ∧ a ∈ p.support :=
    fun a b ↦ by
      rw [lt_iff_le_not_ge]
      refine ⟨fun ⟨hab, hnba⟩ ↦ ?_, fun ⟨hne, hex⟩ ↦ ⟨Or.inr hex, fun hba ↦
        hne (le_antisymm (Or.inr hex) hba)⟩⟩
      rcases hab with rfl | hex
      · exact (hnba (Or.inl rfl)).elim
      · exact ⟨fun heq ↦ hnba (Or.inl heq.symm), hex⟩
  rw [Order.comparabilityGraph_adj, hlt u v, hlt v u, geodesicClosureGraph_adj]
  rcases eq_or_ne u v with rfl | hne
  · simp
  · simp [hne, hne.symm, and_or_left, or_comm]

/-- Lemma 5.4: For any graph `G` and vertex `x`, `geodesicClosureGraph G x` is a comparability
graph. -/
theorem isComparabilityGraph_geodesicClosureGraph (G : SimpleGraph V) (x : V) :
    (geodesicClosureGraph G x).IsComparabilityGraph :=
  comparabilityGraph_geodesicClosureOrder G x ▸
    @Order.isComparabilityGraph_comparabilityGraph V (geodesicClosureOrder G x)

end ComparabilityGraph

/-! ### 3. Lemmas 5.5 and 5.6: Reduction to Independent Sets in $G^*_x - x$ -/

section PositionToIndepSet

variable {V : Type*}

/-- Lemma 5.5 (set equivalence): `S` is an `x`-position set in `reducedGraph G x` if and only if
`S` is an `x`-position set in `G`. -/
theorem isVertexPositionSet_reducedGraph_iff (G : SimpleGraph V) (x : V) (S : Set V) :
    IsVertexPositionSet (reducedGraph G x) x S ↔ IsVertexPositionSet G x S := by
  constructor
  · intro hred y hy p hp z hz hzS
    obtain ⟨q, hq, hqsupp⟩ := lift_geodesic_isGeodesic hp
    exact hred hy hq (hqsupp ▸ hz) hzS
  · intro hG y hy q hq z hz hzS
    exact hG hy ((isGeodesic_map_reducedGraph_iff q).mpr hq)
      (by rw [Walk.support_map]; exact List.mem_map_of_mem hz) hzS

/-- Lemma 5.5 (number equality): `p_x(\widetilde{G}_x) = p_x(G)`. -/
theorem vertexPositionNum_reducedGraph_eq [Fintype V] (G : SimpleGraph V) (x : V) :
    vertexPositionNum (reducedGraph G x) x = vertexPositionNum G x := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq (reducedGraph G x) x
    rw [← hcard]
    exact ((isVertexPositionSet_reducedGraph_iff G x S).mp hS).card_le_vertexPositionNum
  · obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq G x
    rw [← hcard]
    exact ((isVertexPositionSet_reducedGraph_iff G x S).mpr hS).card_le_vertexPositionNum

/-- Lemma 5.6 (set equivalence): `S` is an `x`-position set in `G` if and only if `S` is an
independent set in `geodesicClosureGraph G x`. -/
theorem isVertexPositionSet_iff_isIndepSet_geodesicClosureGraph
    (G : SimpleGraph V) (x : V) (S : Set V) :
    IsVertexPositionSet G x S ↔ (geodesicClosureGraph G x).IsIndepSet S := by
  constructor
  · intro hS u hu v hv huv hadj
    rcases hadj.2 with ⟨p, hp, hvp⟩ | ⟨p, hp, hup⟩
    · exact huv (hS hu hp hvp hv).symm
    · exact huv (hS hv hp hup hu)
  · intro hind y hy p hp z hz hzS
    by_contra hzy; exact hind hzS hy hzy ⟨hzy, Or.inr ⟨p, hp, hz⟩⟩

/-- Lemma 5.6 (number equality on `G^*_x`): `p_x(G) = \alpha(G^*_x)`. -/
theorem vertexPositionNum_eq_indepNum_geodesicClosureGraph [Fintype V]
    (G : SimpleGraph V) (x : V) :
    vertexPositionNum G x = (geodesicClosureGraph G x).indepNum := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq G x
    rw [← hcard]
    exact ((isVertexPositionSet_iff_isIndepSet_geodesicClosureGraph G x S).mp hS).card_le_indepNum
  · obtain ⟨S, hS⟩ := (geodesicClosureGraph G x).exists_isNIndepSet_indepNum
    rw [← hS.card_eq]
    exact ((isVertexPositionSet_iff_isIndepSet_geodesicClosureGraph G x S).mpr
      hS.isIndepSet).card_le_vertexPositionNum

/-- Lemma 5.6 (number equality on `G^*_x - x`): for any finite connected graph `G` of order
`n ≥ 2`, `p_x(G) = \alpha(G^*_x - x)`. -/
theorem vertexPositionNum_eq_indepNum_geodesicClosureGraph_induce_ne
    [Fintype V] [Nontrivial V] {G : SimpleGraph V} (hconn : G.Connected) (x : V) :
    vertexPositionNum G x = ((geodesicClosureGraph G x).induce {v : V | v ≠ x}).indepNum := by
  classical
  rw [vertexPositionNum_eq_indepNum_geodesicClosureGraph]
  let H := geodesicClosureGraph G x; let H' := H.induce {v : V | v ≠ x}
  apply le_antisymm
  · obtain ⟨S, hS⟩ := H.exists_isNIndepSet_indepNum; rw [← hS.card_eq]
    by_cases hxS : x ∈ S
    · obtain ⟨y, hyx⟩ := exists_ne x
      have hsub : S ⊆ {x} := fun v hv ↦ Finset.mem_singleton.mpr (by
        by_contra hvx
        exact hS.isIndepSet hxS hv (Ne.symm hvx)
          (adj_geodesicClosureGraph_of_reachable (hconn x v) (Ne.symm hvx)))
      have h1 : 1 ≤ H'.indepNum := by
        simpa using (by simp : H'.IsIndepSet
          (({⟨y, hyx⟩} : Finset {v : V | v ≠ x}) : Set {v : V | v ≠ x})).card_le_indepNum
      exact ((Finset.card_le_card hsub).trans (by simp)).trans h1
    · let S' : Finset {v : V | v ≠ x} := S.subtype (fun v ↦ v ≠ x)
      have hS'_card : S'.card = S.card := by
        rw [Finset.card_subtype]
        exact congrArg Finset.card (Finset.filter_true_of_mem fun v hv heq ↦ hxS (heq ▸ hv))
      have hS'_ind : H'.IsIndepSet (S' : Set {v : V | v ≠ x}) := fun a ha b hb hab hadj ↦
        hS.isIndepSet (Finset.mem_subtype.mp (Finset.mem_coe.mp ha))
          (Finset.mem_subtype.mp (Finset.mem_coe.mp hb)) (fun h ↦ hab (Subtype.ext h)) hadj
      rw [← hS'_card]; exact hS'_ind.card_le_indepNum
  · obtain ⟨S', hS'⟩ := H'.exists_isNIndepSet_indepNum; rw [← hS'.card_eq]
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hS_ind : H.IsIndepSet (S : Set V) := fun a ha b hb hab hadj ↦ by
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
      exact hS'.isIndepSet ha' hb' (fun h ↦ hab (congrArg Subtype.val h)) hadj
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]; exact hS_ind.card_le_indepNum

end PositionToIndepSet

/-! ### 4. Executable Algorithm A and Functional Correctness -/

section AlgorithmA

/-- Computable neighbor list of `u` along a vertex enumeration `verts`. -/
def adjListOn {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (u : V) : List V :=
  verts.filter (fun w ↦ decide (G.Adj u w))

/-- Line 1 of Algorithm A (computable over `verts`): fuel-bounded FIFO queue BFS computing
distances from `x`. -/
def bfsDistLoopOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) : ℕ → List V → (V → Option ℕ) → V → Option ℕ
  | 0, _, dmap => dmap
  | _ + 1, [], dmap => dmap
  | fuel + 1, u :: rest, dmap =>
      let du := (dmap u).getD 0
      let fresh := (adjListOn G verts u).filter (fun w ↦ (dmap w).isNone)
      bfsDistLoopOn G verts fuel (rest ++ fresh)
        (fun w ↦ if w ∈ fresh then some (du + 1) else dmap w)

/-- Computable BFS distance table `D[v] = d(v, x)` over a vertex list `verts`. -/
def bfsDistOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (x : V) : V → Option ℕ :=
  bfsDistLoopOn G verts (verts.length + 1) [x] (fun v ↦ if v = x then some 0 else none)

/-- Lines 2–4 of Algorithm A (computable over `verts`): reduced graph `\widetilde{G}_x`. -/
def reducedGraphOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (x : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧
    (match bfsDistOn G verts x u, bfsDistOn G verts x v with
     | some du, some dv => decide (du ≠ dv)
     | _, _ => false) = true
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by
    cases hu : bfsDistOn G verts x _ <;> cases hv : bfsDistOn G verts x _ <;> simp_all [ne_comm]⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (x : V) : DecidableRel (reducedGraphOn G verts x).Adj :=
  fun _ _ ↦ by dsimp only [reducedGraphOn]; infer_instance

/-- Inner loop of Algorithm A (computable over `verts`): forward distance-increasing BFS from `u`.
-/
def forwardReachLoopOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (dmap : V → Option ℕ) : ℕ → List V → Finset V → Finset V
  | 0, _, visited => visited
  | _ + 1, [], visited => visited
  | fuel + 1, v :: rest, visited =>
      let fresh := (adjListOn G verts v).filter fun w ↦
        decide (w ∉ visited) &&
          match dmap v, dmap w with
          | some dv, some dw => decide (dv < dw)
          | _, _ => false
      forwardReachLoopOn G verts dmap fuel (rest ++ fresh) (visited ∪ fresh.toFinset)

/-- Computable set of vertices reachable from `u` along distance-increasing walks from `x`. -/
def forwardReachOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (x u : V) : Finset V :=
  forwardReachLoopOn G verts (bfsDistOn G verts x) (verts.length + 1) [u] {u}

/-- Computable graph constructed by Algorithm A over a vertex list `verts` (using the corrected
`add uw` edge insertion in line 12). -/
def algorithmAGraphOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (x : V) : SimpleGraph V where
  Adj u v := (reducedGraphOn G verts x).Adj u v ∨
    (u ≠ v ∧
      ((v ∈ forwardReachOn G verts x u ∧
          (match bfsDistOn G verts x u, bfsDistOn G verts x v with
           | some du, some dv => decide (du + 1 < dv)
           | _, _ => false) = true) ∨
       (u ∈ forwardReachOn G verts x v ∧
          (match bfsDistOn G verts x v, bfsDistOn G verts x u with
           | some dv, some du => decide (dv + 1 < du)
           | _, _ => false) = true)))
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
    (fun ⟨hne, h2⟩ ↦ Or.inr ⟨hne.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ (reducedGraphOn G verts x).loopless.irrefl _ h1)
    (fun ⟨hne, _⟩ ↦ hne rfl)⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (x : V) : DecidableRel (algorithmAGraphOn G verts x).Adj :=
  fun _ _ ↦ by dsimp only [algorithmAGraphOn]; infer_instance

/-- Algorithm A graph construction on any finite simple graph `G`. -/
noncomputable def algorithmAGraph {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : SimpleGraph V :=
  algorithmAGraphOn G Finset.univ.toList x

private lemma queue_nil_of_zero_fuel {V : Type*} [Fintype V]
    (S : Finset V) (queue : List V) (hsub : ∀ a ∈ queue, a ∉ S)
    (hfuel : Fintype.card V ≤ S.card + 0) : queue = [] := by
  classical
  cases queue with
  | nil => rfl
  | cons a rest =>
    have hcard := Finset.card_le_card (Finset.subset_univ (insert a S))
    rw [Finset.card_insert_of_notMem (hsub a List.mem_cons_self), Finset.card_univ] at hcard; omega

private structure DistInv {V : Type*} (G : SimpleGraph V) (x : V)
    (queue : List V) (dmap : V → Option ℕ) : Prop where
  dist_x : dmap x = some 0
  nodup : queue.Nodup
  queue_some : ∀ v ∈ queue, (dmap v).isSome
  sound : ∀ v d, dmap v = some d → G.Reachable x v ∧ G.dist x v = d
  closed : ∀ v, (dmap v).isSome → v ∉ queue → ∀ w, G.Adj v w → (dmap w).isSome
  sorted : queue.Pairwise (fun a b ↦ G.dist x a ≤ G.dist x b)
  diam : ∀ a ∈ queue, ∀ b ∈ queue, G.dist x b ≤ G.dist x a + 1

private lemma distInv_init {V : Type*} [DecidableEq V] (G : SimpleGraph V) (x : V) :
    DistInv G x [x] (fun v ↦ if v = x then some 0 else none) where
  dist_x := by simp
  nodup := List.nodup_singleton x
  queue_some v hv := by simp [List.mem_singleton.mp hv]
  sound v d hv := by
    split_ifs at hv with h
    · subst h; simp only [Option.some.injEq] at hv; subst hv; exact ⟨Reachable.refl v, G.dist_self⟩
  closed v hv hnv w _ := by
    split_ifs at hv with h
    · exact (hnv (by simp [h])).elim
    · simp at hv
  sorted := List.pairwise_singleton _ _
  diam a ha b hb := by rw [List.mem_singleton] at ha hb; simp [ha, hb]

private lemma distInv_stepOn {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hnodup_v : verts.Nodup) {x u : V} {rest : List V} {dmap : V → Option ℕ}
    (hinv : DistInv G x (u :: rest) dmap) :
    let fresh := (adjListOn G verts u).filter (fun w ↦ (dmap w).isNone)
    DistInv G x (rest ++ fresh)
      (fun w ↦ if w ∈ fresh then some ((dmap u).getD 0 + 1) else dmap w) := by
  intro fresh
  have hnodup := List.nodup_cons.mp hinv.nodup
  have hfresh_mem : ∀ w, w ∈ fresh ↔ G.Adj u w ∧ dmap w = none := fun w ↦ by
    simp only [fresh, adjListOn, List.mem_filter, hverts w, true_and, decide_eq_true_eq,
      Option.isNone_iff_eq_none]
  obtain ⟨du, hdu⟩ := Option.isSome_iff_exists.mp (hinv.queue_some u (by simp))
  have hru : G.Reachable x u := (hinv.sound u du hdu).1
  have hdu_get : (dmap u).getD 0 = G.dist x u := by
    rw [hdu, Option.getD_some, (hinv.sound u du hdu).2]
  have hfresh_dist : ∀ w ∈ fresh, G.Reachable x w ∧ G.dist x w = G.dist x u + 1 := by
    intro w hw; obtain ⟨hadj, hnone⟩ := (hfresh_mem w).mp hw
    have hrw : G.Reachable x w := hru.trans hadj.reachable
    have hle : G.dist x w ≤ G.dist x u + 1 :=
      (hadj.reachable.dist_triangle_right x).trans_eq (by rw [dist_eq_one_iff_adj.mpr hadj])
    have hnot_le : ∀ k, k ≤ G.dist x u → ∀ z, G.Reachable x z →
        G.dist x z = k → (dmap z).isSome := by
      intro k; induction k using Nat.strongRecOn with
      | ind k ih =>
        intro hk z hrz hdz; rcases eq_or_ne k 0 with rfl | hk0
        · have hzx := hrz.dist_eq_zero_iff.mp hdz; subst hzx; simp [hinv.dist_x]
        · obtain ⟨p, hp⟩ := hrz.exists_walk_length_eq_dist
          have hrev_len : p.reverse.length = k := by rw [Walk.length_reverse, hp, hdz]
          cases hrev : p.reverse with
          | nil => simp [hrev] at hrev_len; omega
          | @cons _ y _ hyz q =>
            have hq_len : q.length = k - 1 := by rw [hrev, Walk.length_cons] at hrev_len; omega
            have hdy : G.dist x y = k - 1 := by
              have h1 : G.dist x y ≤ k - 1 :=
                (dist_le q.reverse).trans_eq (by rw [Walk.length_reverse, hq_len])
              have h2 : k ≤ G.dist x y + 1 := by
                rw [← hdz]; exact (hyz.symm.reachable.dist_triangle_right x).trans_eq
                  (by rw [dist_eq_one_iff_adj.mpr hyz.symm])
              omega
            have hy_some := ih (k - 1) (by omega) (by omega) y q.reverse.reachable hdy
            by_cases hyq : y ∈ u :: rest
            · exfalso
              have hle_u : G.dist x u ≤ G.dist x y := by
                rcases List.mem_cons.mp hyq with rfl | hyr
                · exact le_rfl
                · exact (List.pairwise_cons.mp hinv.sorted).1 y hyr
              omega
            · exact hinv.closed y hy_some hyq z hyz.symm
    have hgt : ¬ G.dist x w ≤ G.dist x u := fun hle ↦ by
      have hsome := hnot_le (G.dist x w) hle w hrw rfl; simp [hnone] at hsome
    exact ⟨hrw, by omega⟩
  have hrest_ge := (List.pairwise_cons.mp hinv.sorted).1
  have hrest_le : ∀ v ∈ rest, G.dist x v ≤ G.dist x u + 1 := fun v hv ↦
    hinv.diam u (by simp) v (by simp [hv])
  refine
    { dist_x := by
        split_ifs with h
        · obtain ⟨_, hnone⟩ := (hfresh_mem x).mp h; rw [hinv.dist_x] at hnone; cases hnone
        · exact hinv.dist_x
      nodup := List.nodup_append.mpr ⟨hnodup.2, (hnodup_v.filter _).filter _,
        fun a ha b hb hab ↦ by
          subst hab; obtain ⟨_, hnone⟩ := (hfresh_mem a).mp hb
          have hsome := hinv.queue_some a (by simp [ha]); simp [hnone] at hsome⟩
      queue_some := fun v hv ↦ by
        rcases List.mem_append.mp hv with h | h
        · split_ifs
          · simp
          · exact hinv.queue_some v (by simp [h])
        · simp [h]
      sound := fun v d hv ↦ by
        split_ifs at hv with h
        · simp only [Option.some.injEq] at hv; subst hv; rw [hdu_get]; exact hfresh_dist v h
        · exact hinv.sound v d hv
      closed := fun v hv hnv w hadj ↦ by
        rw [List.mem_append, not_or] at hnv
        by_cases hvu : v = u
        · subst hvu
          split_ifs with h
          · rfl
          · exact Option.isSome_iff_ne_none.mpr fun hnone ↦ h ((hfresh_mem w).mpr ⟨hadj, hnone⟩)
        · have hv_dist : (dmap v).isSome := by
            split_ifs at hv with h
            · exact (hnv.2 h).elim
            · exact hv
          have hw_dist := hinv.closed v hv_dist (by simp [hvu, hnv.1]) w hadj
          split_ifs <;> simp [hw_dist]
      sorted := List.pairwise_append.mpr ⟨(List.pairwise_cons.mp hinv.sorted).2,
        List.pairwise_iff_getElem.mpr (fun i j hi hj _ ↦ by
          rw [(hfresh_dist _ (List.getElem_mem hi)).2, (hfresh_dist _ (List.getElem_mem hj)).2]),
        fun a ha b hb ↦ by rw [(hfresh_dist b hb).2]; exact hrest_le a ha⟩
      diam := fun a ha b hb ↦ by
        have ha_ge : G.dist x u ≤ G.dist x a := by
          rcases List.mem_append.mp ha with h | h
          · exact hrest_ge a h
          · rw [(hfresh_dist a h).2]; omega
        have hb_le : G.dist x b ≤ G.dist x u + 1 := by
          rcases List.mem_append.mp hb with h | h
          · exact hrest_le b h
          · rw [(hfresh_dist b h).2]
        omega }

private lemma bfsDistLoopOn_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hnodup_v : verts.Nodup) {x : V} :
    ∀ (fuel : ℕ) (queue : List V) (dmap : V → Option ℕ), DistInv G x queue dmap →
      Fintype.card V ≤ (Finset.univ.filter fun v ↦ (dmap v).isSome ∧ v ∉ queue).card + fuel →
      DistInv G x [] (bfsDistLoopOn G verts fuel queue dmap)
  | 0, queue, dmap, hinv, hfuel => by
      have hq := queue_nil_of_zero_fuel _ queue (fun a ha ↦ by simp [ha]) hfuel
      subst hq; exact hinv
  | _ + 1, [], _, hinv, _ => hinv
  | fuel + 1, u :: rest, dmap, hinv, hfuel => by
      simp only [bfsDistLoopOn]
      set fresh := (adjListOn G verts u).filter (fun z ↦ (dmap z).isNone)
      set dmap' := fun z ↦ if z ∈ fresh then some ((dmap u).getD 0 + 1) else dmap z
      have hsdiff :
          (Finset.univ.filter fun z ↦ (dmap' z).isSome ∧ z ∉ rest ++ fresh) =
            insert u (Finset.univ.filter fun z ↦ (dmap z).isSome ∧ z ∉ u :: rest) := by
        ext z; simp only [dmap', fresh, adjListOn, Finset.mem_filter, Finset.mem_univ, true_and,
          List.mem_filter, hverts z, List.mem_append, not_or, Finset.mem_insert, List.mem_cons]
        split_ifs with hz
        · have hnone : dmap z = none := Option.isNone_iff_eq_none.mp hz.2
          have hnsome : ¬ (dmap z).isSome = true := by simp [hnone]
          have hnr : z ∉ rest := fun hr ↦ hnsome (hinv.queue_some z (by simp [hr]))
          have hnu : z ≠ u := fun hzu ↦ hnsome (hzu ▸ hinv.queue_some u List.mem_cons_self)
          simp [hnsome, hnr, hnu, hz]
        · have hnot : ∀ (h1 : (dmap z).isSome = true),
              ¬ (decide (G.Adj u z) = true ∧ (dmap z).isNone = true) := fun h1 h2 ↦ by
            have := Option.isNone_iff_eq_none.mp h2.2; simp [this] at h1
          refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
          · by_cases hzu : z = u
            · exact Or.inl hzu
            · exact Or.inr ⟨h1, hzu, h2.1⟩
          · rintro (rfl | ⟨h1, hzu, h2⟩)
            · have hu_some := hinv.queue_some _ List.mem_cons_self
              exact ⟨hu_some, (List.nodup_cons.mp hinv.nodup).1, hnot hu_some⟩
            · exact ⟨h1, h2, hnot h1⟩
      have hfuel' : Fintype.card V ≤
          (Finset.univ.filter fun z ↦ (dmap' z).isSome ∧ z ∉ rest ++ fresh).card + fuel := by
        rw [hsdiff, Finset.card_insert_of_notMem (by simp)]; omega
      exact bfsDistLoopOn_spec G hverts hnodup_v fuel (rest ++ fresh) dmap'
        (distInv_stepOn hverts hnodup_v hinv) hfuel'

/-- Correctness of `bfsDistOn` for any complete duplicate-free vertex list `verts`. -/
theorem bfsDistOn_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hnodup_v : verts.Nodup) (hlen : Fintype.card V ≤ verts.length) (x v : V) :
    bfsDistOn G verts x v = if G.Reachable x v then some (G.dist x v) else none := by
  have hinv := bfsDistLoopOn_spec G hverts hnodup_v (verts.length + 1) [x]
    (fun w ↦ if w = x then some 0 else none) (distInv_init G x) (by simp; omega)
  split_ifs with hr
  · have hsome : (bfsDistOn G verts x v).isSome := by
      obtain ⟨p⟩ := hr
      have hwalk : ∀ (n : ℕ) {w : V} (q : G.Walk x w),
          q.length = n → (bfsDistOn G verts x w).isSome := by
        intro n; induction n with
        | zero => intro w q hq; cases q with
          | nil => rw [bfsDistOn, hinv.dist_x]; rfl
          | cons _ _ => simp at hq
        | succ n ih => intro w q hq; cases hrev : q.reverse with
          | nil => cases q <;> simp at hrev hq
          | @cons _ y _ hyw r =>
            have hlen_r : r.reverse.length = n := by
              have := congrArg Walk.length hrev
              simp only [Walk.length_reverse, Walk.length_cons, hq] at this
              rw [Walk.length_reverse]; omega
            exact hinv.closed y (ih r.reverse hlen_r) (by simp) w hyw.symm
      exact hwalk p.length p rfl
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
    rw [hd, (hinv.sound v d hd).2]
  · cases hd : bfsDistOn G verts x v with
    | none => rfl
    | some d => exact absurd (hinv.sound v d hd).1 hr

/-- Correctness of `reducedGraphOn G verts x`. -/
theorem reducedGraphOn_eq_reducedGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hnodup_v : verts.Nodup) (hlen : Fintype.card V ≤ verts.length) (x : V) :
    reducedGraphOn G verts x = reducedGraph G x := by
  ext u v; simp only [reducedGraphOn, bfsDistOn_eq G hverts hnodup_v hlen, reducedGraph_adj]
  constructor
  · rintro ⟨hadj, hmatch⟩
    split_ifs at hmatch with hru hrv; simp only [ne_eq, decide_eq_true_eq] at hmatch
    · refine ⟨hadj, fun hed ↦ ?_⟩
      rw [← hru.coe_dist_eq_edist, ← hrv.coe_dist_eq_edist] at hed
      exact hmatch (Nat.cast_injective hed)
  · rintro ⟨hadj, hed⟩
    have hru : G.Reachable x u := by
      by_contra hnr
      exact hed ((edist_eq_top_of_not_reachable hnr).trans
        (edist_eq_top_of_not_reachable fun h ↦ hnr (h.trans hadj.symm.reachable)).symm)
    have hrv : G.Reachable x v := hru.trans hadj.reachable
    split_ifs
    simp only [decide_eq_true_eq]
    exact ⟨hadj, fun heq ↦ hed (by rw [← hru.coe_dist_eq_edist, ← hrv.coe_dist_eq_edist, heq])⟩

private lemma forwardReachLoopOn_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hnodup_v : verts.Nodup) (hlen : Fintype.card V ≤ verts.length) {x u : V} :
    ∀ (fuel : ℕ) (queue : List V) (visited : Finset V),
      (∀ v ∈ visited, ∃ p : G.Walk x v, p.IsGeodesic ∧ u ∈ p.support) →
      queue.Nodup → (∀ v ∈ queue, v ∈ visited) →
      (∀ v ∈ visited, v ∉ queue → ∀ w, G.Adj v w →
        G.Reachable x v → G.Reachable x w → G.dist x v < G.dist x w → w ∈ visited) →
      Fintype.card V ≤ (visited \ queue.toFinset).card + fuel →
      let res := forwardReachLoopOn G verts (bfsDistOn G verts x) fuel queue visited
      visited ⊆ res ∧
        (∀ w ∈ res, ∃ p : G.Walk x w, p.IsGeodesic ∧ u ∈ p.support) ∧
        (∀ v ∈ res, ∀ w, G.Adj v w → G.Reachable x v → G.Reachable x w →
          G.dist x v < G.dist x w → w ∈ res)
  | 0, queue, visited, hvis, _, _, hclosed, hfuel => by
      have hq := queue_nil_of_zero_fuel _ queue (fun a ha ↦ by simp [ha]) hfuel; subst hq
      exact ⟨Finset.Subset.rfl, hvis, fun v hv ↦ hclosed v hv (by simp)⟩
  | _ + 1, [], visited, hvis, _, _, hclosed, _ =>
      ⟨Finset.Subset.rfl, hvis, fun v hv ↦ hclosed v hv (by simp)⟩
  | fuel + 1, a :: rest, visited, hvis, hnodup, hsub, hclosed, hfuel => by
      simp only [forwardReachLoopOn]
      set fresh := (adjListOn G verts a).filter fun z ↦
        decide (z ∉ visited) &&
          match bfsDistOn G verts x a, bfsDistOn G verts x z with
          | some da, some dz => decide (da < dz)
          | _, _ => false
      have hnodup_cons := List.nodup_cons.mp hnodup
      have hfresh_iff : ∀ z, z ∈ fresh ↔ G.Adj a z ∧ z ∉ visited ∧
          G.Reachable x a ∧ G.Reachable x z ∧ G.dist x a < G.dist x z := by
        intro z; rw [List.mem_filter, adjListOn, List.mem_filter, Bool.and_eq_true,
          decide_eq_true_eq, decide_eq_true_eq, bfsDistOn_eq G hverts hnodup_v hlen,
          bfsDistOn_eq G hverts hnodup_v hlen]
        constructor
        · rintro ⟨⟨_, haz⟩, hnz, hmatch⟩
          split_ifs at hmatch with hra hrz
          simp_all only [decide_eq_true_eq, not_false_eq_true, and_self]
        · rintro ⟨haz, hnz, hra, hrz, hlt'⟩; simp [hverts z, haz, hnz, hra, hrz, hlt']
      have hsdiff :
          (visited ∪ fresh.toFinset) \ (rest ++ fresh).toFinset =
            insert a (visited \ (a :: rest).toFinset) := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, List.mem_append,
          not_or, Finset.mem_insert, List.mem_cons]
        refine ⟨fun ⟨hz, hnr, hnf⟩ ↦ ?_, ?_⟩
        · by_cases hza : z = a
          · exact Or.inl hza
          · exact Or.inr ⟨hz.resolve_right (fun hf ↦ hnf hf), hza, hnr⟩
        · rintro (rfl | ⟨hz, hza, hnr⟩)
          · exact ⟨Or.inl (hsub z (by simp)), hnodup_cons.1,
              fun hf ↦ ((hfresh_iff z).mp hf).2.1 (hsub z (by simp))⟩
          · exact ⟨Or.inl hz, hnr, fun hf ↦ ((hfresh_iff z).mp hf).2.1 hz⟩
      have hfuel' : Fintype.card V ≤
          ((visited ∪ fresh.toFinset) \ (rest ++ fresh).toFinset).card + fuel := by
        rw [hsdiff, Finset.card_insert_of_notMem (by simp)]; omega
      have ih := forwardReachLoopOn_spec G hverts hnodup_v hlen fuel (rest ++ fresh)
        (visited ∪ fresh.toFinset)
        (fun z hz ↦ by
          rcases Finset.mem_union.mp hz with hz | hz
          · exact hvis z hz
          · obtain ⟨haz, _, _, _, hlt'⟩ := (hfresh_iff z).mp (List.mem_toFinset.mp hz)
            obtain ⟨p, hp, hup⟩ := hvis a (hsub a List.mem_cons_self)
            have hle : G.dist x z ≤ G.dist x a + 1 :=
              (haz.reachable.dist_triangle_right x).trans_eq (by rw [dist_eq_one_iff_adj.mpr haz])
            exact ⟨p.concat haz, by rw [Walk.isGeodesic_iff, Walk.length_concat, hp]; omega,
              by simp [Walk.support_concat, hup]⟩)
        (List.nodup_append.mpr ⟨hnodup_cons.2, (hnodup_v.filter _).filter _,
          fun y hy z hz hyz ↦ by
            subst hyz; exact ((hfresh_iff y).mp hz).2.1 (hsub y (by simp [hy]))⟩)
        (fun z hz ↦ by
          rcases List.mem_append.mp hz with hz | hz
          · exact Finset.mem_union_left _ (hsub z (by simp [hz]))
          · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
        (fun y hy hny z hyz hry hrz hlt' ↦ by
          rw [List.mem_append, not_or] at hny
          by_cases hya : y = a
          · subst hya; by_cases hz_vis : z ∈ visited
            · exact Finset.mem_union_left _ hz_vis
            · exact Finset.mem_union_right _
                (List.mem_toFinset.mpr ((hfresh_iff z).mpr ⟨hyz, hz_vis, hry, hrz, hlt'⟩))
          · have hy_vis : y ∈ visited := by
              rcases Finset.mem_union.mp hy with h | h
              · exact h
              · exact (hny.2 (List.mem_toFinset.mp h)).elim
            exact Finset.mem_union_left _
              (hclosed y hy_vis (by simp [hya, hny.1]) z hyz hry hrz hlt'))
        hfuel'
      exact ⟨Finset.subset_union_left.trans ih.1, ih.2.1, ih.2.2⟩

/-- Exact characterization of `forwardReachOn G verts x u`. -/
theorem mem_forwardReachOn_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hnodup_v : verts.Nodup) (hlen : Fintype.card V ≤ verts.length) (x u w : V) :
    w ∈ forwardReachOn G verts x u ↔
      w = u ∨ ∃ p : G.Walk x w, p.IsGeodesic ∧ u ∈ p.support := by
  constructor
  · intro hw
    by_cases hru : G.Reachable x u
    · right
      obtain ⟨p₀, hp₀⟩ := hru.exists_walk_length_eq_edist
      exact (forwardReachLoopOn_spec G hverts hnodup_v hlen (verts.length + 1) [u] {u}
        (fun v hv ↦ by
          rw [Finset.mem_singleton.mp hv]
          exact ⟨p₀, (Walk.isGeodesic_iff_edist p₀).mpr hp₀, p₀.end_mem_support⟩)
        (List.nodup_singleton u) (fun v hv ↦ by simpa using hv)
        (fun v hv hnv ↦ (hnv (by simpa using hv)).elim) (by simp; omega)).2.1 w hw
    · left
      have huniv : ∀ fuel queue visited, (∀ v ∈ queue, ¬ G.Reachable x v) →
          forwardReachLoopOn G verts (bfsDistOn G verts x) fuel queue visited = visited := by
        intro fuel; induction fuel with
        | zero => intro _ _ _; rfl
        | succ fuel ih =>
          intro queue visited hq; cases queue with | nil => rfl | cons a rest =>
            simp only [forwardReachLoopOn]
            have hqa : ¬ G.Reachable x a := hq a List.mem_cons_self
            suffices forwardReachLoopOn G verts (bfsDistOn G verts x) fuel rest visited = visited by
              simpa [bfsDistOn_eq G hverts hnodup_v hlen, hqa] using this
            exact ih rest visited (fun v hv ↦ hq v (by simp [hv]))
      rw [forwardReachOn, huniv (verts.length + 1) [u] {u}
        (fun v hv ↦ by rw [List.mem_singleton.mp hv]; exact hru), Finset.mem_singleton] at hw
      exact hw
  · rintro (rfl | ⟨p, hp, hu⟩)
    · have hsub : ∀ fuel queue visited, visited ⊆
          forwardReachLoopOn G verts (bfsDistOn G verts x) fuel queue visited := by
        intro fuel; induction fuel with
        | zero => intro _ _ v hv; exact hv
        | succ fuel ih =>
          intro queue visited; cases queue with
          | nil => intro v hv; exact hv
          | cons a rest =>
            simp only [forwardReachLoopOn]
            exact Finset.subset_union_left.trans (ih _ _)
      exact hsub (verts.length + 1) [w] {w} (Finset.mem_singleton_self w)
    · obtain ⟨q, r, hcat⟩ := p.mem_support_iff_exists_append.mp hu; subst hcat
      have hspec := forwardReachLoopOn_spec G hverts hnodup_v hlen (verts.length + 1) [u] {u}
        (fun v hv ↦ by
          rw [Finset.mem_singleton.mp hv]; exact ⟨q, hp.of_append_left, q.end_mem_support⟩)
        (List.nodup_singleton u) (fun v hv ↦ by simpa using hv)
        (fun v hv hnv ↦ (hnv (by simpa using hv)).elim) (by simp; omega)
      have hwalk : ∀ (n : ℕ) {b : V} (s : G.Walk u b),
          s.length = n → (q.append s).IsGeodesic → b ∈ forwardReachOn G verts x u := by
        intro n; induction n with
        | zero => intro b s hs _; cases s with
          | nil => exact hspec.1 (Finset.mem_singleton_self u)
          | cons _ _ => simp at hs
        | succ n ih => intro b s hs hgeo; cases hrev : s.reverse with
          | nil => cases s <;> simp at hrev hs
          | @cons _ y _ hyb s_rev =>
            have hs_eq := walk_reverse_cons_eq hrev; subst hs_eq
            have hlen_sr : s_rev.reverse.length = n := by
              simp only [Walk.length_concat, Walk.length_reverse] at hs ⊢; omega
            have hprefix : (q.append s_rev.reverse).IsGeodesic := by
              rw [Walk.append_concat] at hgeo
              exact hgeo.of_isSubwalk (Walk.isSubwalk_concat (q.append s_rev.reverse) hyb.symm)
            have hlt : G.dist x y < G.dist x b := by
              rw [← hprefix, ← hgeo, Walk.length_append, Walk.length_append, Walk.length_concat]
              omega
            exact hspec.2.2 y (ih s_rev.reverse hlen_sr hprefix) b hyb.symm
              ⟨q.append s_rev.reverse⟩ ⟨q.append (s_rev.reverse.concat hyb.symm)⟩ hlt
      exact hwalk r.length r rfl hp

private lemma geodesic_mem_implies_algorithmAGraphOn_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hnodup_v : verts.Nodup) (hlen : Fintype.card V ≤ verts.length) {x u v : V}
    (hne : u ≠ v) (p : G.Walk x v) (hp : p.IsGeodesic) (hup : u ∈ p.support) :
    (algorithmAGraphOn G verts x).Adj u v := by
  have hrv : G.Reachable x v := ⟨p⟩
  obtain ⟨q₁, q₂, hcat⟩ := p.mem_support_iff_exists_append.mp hup; subst hcat
  have hru : G.Reachable x u := ⟨q₁⟩; have hq₁ : q₁.IsGeodesic := hp.of_append_left
  have hd_le : G.dist x u ≤ G.dist x v := by rw [← hq₁, ← hp, Walk.length_append]; omega
  have hd_ne : G.dist x u ≠ G.dist x v := fun heq ↦ by
    have hlen0 : q₂.length = 0 := by rw [← hq₁, ← hp, Walk.length_append] at heq; omega
    cases q₂ with | nil => exact hne rfl | cons _ _ => simp at hlen0
  by_cases hgt : G.dist x u + 1 < G.dist x v
  · refine Or.inr ⟨hne, Or.inl ⟨?_, ?_⟩⟩
    · exact (mem_forwardReachOn_iff G hverts hnodup_v hlen x u v).mpr
        (Or.inr ⟨q₁.append q₂, hp, hup⟩)
    · simp [bfsDistOn_eq G hverts hnodup_v hlen, hru, hrv, hgt]
  · left; rw [reducedGraphOn_eq_reducedGraph G hverts hnodup_v hlen, reducedGraph_adj]
    have hlen1 : q₂.length = 1 := by
      rw [← hq₁, ← hp, Walk.length_append] at hgt hd_le hd_ne; omega
    cases q₂ with | nil => simp at hlen1 | @cons _ w _ huw q₂' =>
      cases q₂' with
      | nil =>
        refine ⟨huw, ?_⟩; rw [← hru.coe_dist_eq_edist, ← hrv.coe_dist_eq_edist]
        exact_mod_cast hd_ne
      | cons _ _ => simp at hlen1

/-- Correctness of `algorithmAGraphOn` for any complete duplicate-free vertex list `verts`. -/
theorem algorithmAGraphOn_eq_geodesicClosureGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {verts : List V} (hverts : ∀ v : V, v ∈ verts)
    (hnodup_v : verts.Nodup) (hlen : Fintype.card V ≤ verts.length) (x : V) :
    algorithmAGraphOn G verts x = geodesicClosureGraph G x := by
  ext u v; constructor
  · simp only [algorithmAGraphOn, reducedGraphOn_eq_reducedGraph G hverts hnodup_v hlen,
      mem_forwardReachOn_iff G hverts hnodup_v hlen, geodesicClosureGraph_adj]
    rintro (hred | ⟨hne, ⟨rfl | ⟨p, hp, hup⟩, _⟩ | ⟨rfl | ⟨p, hp, hvp⟩, _⟩⟩)
    · exact reducedGraph_le_geodesicClosureGraph G x hred
    · exact (hne rfl).elim
    · exact ⟨hne, Or.inr ⟨p, hp, hup⟩⟩
    · exact (hne rfl).elim
    · exact ⟨hne, Or.inl ⟨p, hp, hvp⟩⟩
  · rw [geodesicClosureGraph_adj]
    rintro ⟨hne, ⟨p, hp, hvp⟩ | ⟨p, hp, hup⟩⟩
    · exact (geodesic_mem_implies_algorithmAGraphOn_adj
        hverts hnodup_v hlen hne.symm p hp hvp).symm
    · exact geodesic_mem_implies_algorithmAGraphOn_adj hverts hnodup_v hlen hne p hp hup

/-- Correctness of the graph construction in Algorithm A: `algorithmAGraph G x = G^*_x`. -/
theorem algorithmAGraph_eq_geodesicClosureGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    algorithmAGraph G x = geodesicClosureGraph G x :=
  algorithmAGraphOn_eq_geodesicClosureGraph G
    (fun w ↦ Finset.mem_toList.mpr (Finset.mem_univ w)) (Finset.nodup_toList _) (by simp) x

/-- Output correctness of Algorithm A: for any connected graph `G` of order `n ≥ 2` and any
maximum independent set `S` of `(algorithmAGraph G x).induce {v | v ≠ x}`, its image in `V` is
a maximum `x`-position set of `G` and `S.card = p_x(G)`. -/
theorem algorithmAGraph_correct {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (x : V)
    {S : Finset {v : V | v ≠ x}}
    (hS : ((algorithmAGraph G x).induce {v : V | v ≠ x}).IsMaximumIndepSet S) :
    IsVertexPositionSet G x ((S.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V) ∧
      S.card = vertexPositionNum G x := by
  rw [algorithmAGraph_eq_geodesicClosureGraph] at hS
  have hcard : S.card = vertexPositionNum G x := by
    rw [vertexPositionNum_eq_indepNum_geodesicClosureGraph_induce_ne hconn x]
    exact maximumIndepSet_card_eq_indepNum S hS
  refine ⟨?_, hcard⟩
  rw [isVertexPositionSet_iff_isIndepSet_geodesicClosureGraph]
  intro a ha b hb hab hadj
  obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
  obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
  exact hS.isIndepSet ha' hb' (fun h ↦ hab (congrArg Subtype.val h)) hadj

end AlgorithmA

/-! ### 5. Nine-Vertex Example (Figure 5.1) and Algorithm A Line-12 Typo Counterexample -/

section ConcreteWitnesses

/-- The 9-vertex graph from Figure 5.1 with `x = 0` (`v_1`). -/
def fig51Graph : SimpleGraph (Fin 9) where
  Adj u v :=
    let e := (u.val, v.val)
    let p := if e.1 < e.2 then e else (e.2, e.1)
    p ∈ ([(0, 1), (1, 5), (0, 5), (0, 4), (4, 5), (3, 5), (3, 4),
          (4, 6), (1, 6), (1, 2), (2, 6), (6, 8), (2, 8), (3, 7)] : List (ℕ × ℕ))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel fig51Graph.Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∈ _))

/-- Canonical vertex enumeration of `Fin 9` for executable evaluation on `fig51Graph`. -/
def fin9List : List (Fin 9) := [0, 1, 2, 3, 4, 5, 6, 7, 8]

/-- Canonical vertex enumeration of `Fin 4` for executable evaluation on `pathGraph 4`. -/
def fin4List : List (Fin 4) := [0, 1, 2, 3]

private lemma card_inter_clique_le_one {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    {S C : Finset W} (hS : H.IsIndepSet (S : Set W))
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → H.Adj a b) : (S ∩ C).card ≤ 1 := by
  rw [Finset.card_le_one]; intro a ha b hb; by_contra hab
  exact hS (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab
    (hC a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab)

/-- Verification of Figure 5.1: `\widetilde{G}_x` removes the three same-level edges
`(v_2, v_6)`, `(v_5, v_6)`, and `(v_3, v_7)` from `fig51Graph`, `G^*_x` adds the nine geodesic
chords, and `p_x(G) = 3`. -/
theorem fig51Graph_verification :
    (∀ u v : Fin 9, (reducedGraph fig51Graph 0).Adj u v ↔
      fig51Graph.Adj u v ∧
        ¬ ((u = 1 ∧ v = 5) ∨ (u = 5 ∧ v = 1) ∨
           (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) ∨
           (u = 2 ∧ v = 6) ∨ (u = 6 ∧ v = 2))) ∧
    (∀ u v : Fin 9, (geodesicClosureGraph fig51Graph 0).Adj u v ↔
      (reducedGraph fig51Graph 0).Adj u v ∨
        (u = 7 ∧ v = 4) ∨ (u = 4 ∧ v = 7) ∨
        (u = 7 ∧ v = 5) ∨ (u = 5 ∧ v = 7) ∨
        (u = 8 ∧ v = 4) ∨ (u = 4 ∧ v = 8) ∨
        (u = 8 ∧ v = 1) ∨ (u = 1 ∧ v = 8) ∨
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨
        (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 0) ∨
        (u = 0 ∧ v = 7) ∨ (u = 7 ∧ v = 0) ∨
        (u = 0 ∧ v = 8) ∨ (u = 8 ∧ v = 0)) ∧
    vertexPositionNum fig51Graph 0 = 3 := by
  have hred_eq : reducedGraphOn fig51Graph fin9List 0 = reducedGraph fig51Graph 0 :=
    reducedGraphOn_eq_reducedGraph fig51Graph (by intro v; fin_cases v <;> decide) (by decide)
      (by decide) 0
  have hclo_eq : algorithmAGraphOn fig51Graph fin9List 0 = geodesicClosureGraph fig51Graph 0 :=
    algorithmAGraphOn_eq_geodesicClosureGraph fig51Graph (by intro v; fin_cases v <;> decide)
      (by decide) (by decide) 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← hred_eq]; decide
  · rw [← hred_eq, ← hclo_eq]; decide
  · have hconn : fig51Graph.Connected := by
      rw [connected_iff_exists_forall_reachable]; refine ⟨0, fun v ↦ ?_⟩
      have hsome : ∀ w : Fin 9, (bfsDistOn fig51Graph fin9List 0 w).isSome = true := by decide
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hsome v)
      exact ((bfsDistLoopOn_spec fig51Graph (by intro w; fin_cases w <;> decide) (by decide) 10 [0]
        (fun w ↦ if w = 0 then some 0 else none) (distInv_init fig51Graph 0)
        (by decide)).sound v d hd).1
    rw [vertexPositionNum_eq_indepNum_geodesicClosureGraph_induce_ne hconn 0, ← hclo_eq]
    let H' := (algorithmAGraphOn fig51Graph fin9List 0).induce {v : Fin 9 | v ≠ 0}
    apply le_antisymm
    · obtain ⟨S, hS⟩ := H'.exists_isNIndepSet_indepNum; rw [← hS.card_eq]
      let C₁ : Finset {v : Fin 9 | v ≠ 0} := {⟨1, by decide⟩, ⟨2, by decide⟩}
      let C₂ : Finset {v : Fin 9 | v ≠ 0} := {⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩}
      let C₃ : Finset {v : Fin 9 | v ≠ 0} := {⟨5, by decide⟩, ⟨3, by decide⟩, ⟨7, by decide⟩}
      have hsub : S ⊆ (S ∩ C₁) ∪ (S ∩ C₂) ∪ (S ∩ C₃) := fun ⟨i, hi⟩ ha ↦ by
        fin_cases i; · exact (hi rfl).elim
        all_goals simp_all [C₁, C₂, C₃]
      have h1 := card_inter_clique_le_one hS.isIndepSet (by decide : ∀ a ∈ C₁, ∀ b ∈ C₁, _)
      have h2 := card_inter_clique_le_one hS.isIndepSet (by decide : ∀ a ∈ C₂, ∀ b ∈ C₂, _)
      have h3 := card_inter_clique_le_one hS.isIndepSet (by decide : ∀ a ∈ C₃, ∀ b ∈ C₃, _)
      have hu1 := Finset.card_union_le ((S ∩ C₁) ∪ (S ∩ C₂)) (S ∩ C₃)
      have hu2 := Finset.card_union_le (S ∩ C₁) (S ∩ C₂)
      have hc := Finset.card_le_card hsub; omega
    · let S₀ : Finset {v : Fin 9 | v ≠ 0} := {⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩}
      have hS₀ : H'.IsIndepSet (S₀ : Set {v : Fin 9 | v ≠ 0}) := by
        intro a ha b hb hab
        have ha' : a ∈ S₀ := Finset.mem_coe.mp ha; have hb' : b ∈ S₀ := Finset.mem_coe.mp hb
        fin_cases ha' <;> fin_cases hb' <;>
          simp only [H', Subtype.mk.injEq, ne_eq, not_true_eq_false] at hab ⊢ <;> decide
      exact (by decide : 3 ≤ S₀.card).trans hS₀.card_le_indepNum

/-- Computable inner loop of Algorithm A with the literal print typo `add uv` instead of `add uw`
in line 12. -/
def rawEdgesLoopOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (dmap : V → Option ℕ) (u : V) :
    ℕ → List V → Finset V → List (V × V) → List (V × V)
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | fuel + 1, v :: rest, visited, acc =>
      let fresh := (adjListOn G verts v).filter fun w ↦
        decide (w ∉ visited) &&
          match dmap v, dmap w with
          | some dv, some dw => decide (dv < dw)
          | _, _ => false
      let hasFar := fresh.any fun w ↦
        match dmap u, dmap w with
        | some du, some dw => decide (du + 1 < dw)
        | _, _ => false
      rawEdgesLoopOn G verts dmap u fuel (rest ++ fresh) (visited ∪ fresh.toFinset)
        (if hasFar then (u, v) :: acc else acc)

/-- Computable graph produced by Algorithm A when line 12 executes the literal print typo `add uv`
instead of `add uw`. -/
def algorithmARawGraphOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (x : V) : SimpleGraph V where
  Adj u v := (reducedGraphOn G verts x).Adj u v ∨
    (u ≠ v ∧
      ((u, v) ∈ rawEdgesLoopOn G verts (bfsDistOn G verts x) u (verts.length + 1) [u] {u} [] ∨
       (v, u) ∈ rawEdgesLoopOn G verts (bfsDistOn G verts x) v (verts.length + 1) [v] {v} []))
  symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
    (fun ⟨hne, h2⟩ ↦ Or.inr ⟨hne.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.elim (fun h1 ↦ (reducedGraphOn G verts x).loopless.irrefl _ h1)
    (fun ⟨hne, _⟩ ↦ hne rfl)⟩

instance {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (verts : List V) (x : V) : DecidableRel (algorithmARawGraphOn G verts x).Adj :=
  fun _ _ ↦ by dsimp only [algorithmARawGraphOn]; infer_instance

/-- Counterexample on `pathGraph 4` (`x = 0`): the literal line-12 typo `add uv` omits the chord
`(1, 3)` of `(pathGraph 4)^*_0`, yielding `\alpha(G_{\mathrm{raw}} - 0) = 2 ≠ 1 = p_0(P_4)`. -/
theorem algorithmA_line12_typo_counterexample :
    ¬ (algorithmARawGraphOn (pathGraph 4) fin4List 0).Adj 1 3 ∧
      (geodesicClosureGraph (pathGraph 4) 0).Adj 1 3 ∧
      ((algorithmARawGraphOn (pathGraph 4) fin4List 0).induce {v : Fin 4 | v ≠ 0}).indepNum = 2 ∧
      vertexPositionNum (pathGraph 4) 0 = 1 ∧
      ((algorithmARawGraphOn (pathGraph 4) fin4List 0).induce {v : Fin 4 | v ≠ 0}).indepNum ≠
        vertexPositionNum (pathGraph 4) 0 := by
  have hclo_eq :
      algorithmAGraphOn (pathGraph 4) fin4List 0 = geodesicClosureGraph (pathGraph 4) 0 :=
    algorithmAGraphOn_eq_geodesicClosureGraph (pathGraph 4) (by intro v; fin_cases v <;> decide)
      (by decide) (by decide) 0
  have h13_raw : ¬ (algorithmARawGraphOn (pathGraph 4) fin4List 0).Adj 1 3 := by decide
  have h13_true : (geodesicClosureGraph (pathGraph 4) 0).Adj 1 3 := by rw [← hclo_eq]; decide
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one (n := 3)
  have hp0 : vertexPositionNum (pathGraph 4) 0 = 1 := by
    rw [vertexPositionNum_eq_indepNum_geodesicClosureGraph_induce_ne hconn 0, ← hclo_eq]
    let H' := (algorithmAGraphOn (pathGraph 4) fin4List 0).induce {v : Fin 4 | v ≠ 0}
    apply le_antisymm
    · obtain ⟨S, hS⟩ := H'.exists_isNIndepSet_indepNum; rw [← hS.card_eq, Finset.card_le_one]
      intro ⟨i, hi⟩ ha ⟨j, hj⟩ hb; by_contra hab
      have hadj : (algorithmAGraphOn (pathGraph 4) fin4List 0).Adj i j := by
        fin_cases i <;> fin_cases j <;>
          simp only [Subtype.mk.injEq, ne_eq, not_true_eq_false] at hi hj hab ⊢ <;>
          first | exact absurd rfl hi | exact absurd rfl hj | decide
      exact hS.isIndepSet ha hb hab hadj
    · let S₁ : Finset {v : Fin 4 | v ≠ 0} := {⟨1, by decide⟩}
      have hS₁ : H'.IsIndepSet (S₁ : Set {v : Fin 4 | v ≠ 0}) := fun a ha b hb hab ↦ by
        simp only [S₁, Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact (hab (ha.trans hb.symm)).elim
      exact (by decide : 1 ≤ S₁.card).trans hS₁.card_le_indepNum
  have hraw_indep :
      ((algorithmARawGraphOn (pathGraph 4) fin4List 0).induce
        {v : Fin 4 | v ≠ 0}).indepNum = 2 := by
    let Hraw := (algorithmARawGraphOn (pathGraph 4) fin4List 0).induce {v : Fin 4 | v ≠ 0}
    apply le_antisymm
    · obtain ⟨S, hS⟩ := Hraw.exists_isNIndepSet_indepNum; rw [← hS.card_eq]
      let C₁ : Finset {v : Fin 4 | v ≠ 0} := {⟨1, by decide⟩, ⟨2, by decide⟩}
      let C₂ : Finset {v : Fin 4 | v ≠ 0} := {⟨3, by decide⟩}
      have h1 := card_inter_clique_le_one hS.isIndepSet (by decide : ∀ a ∈ C₁, ∀ b ∈ C₁, _)
      have h2 : (S ∩ C₂).card ≤ 1 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
      have hsub : S ⊆ (S ∩ C₁) ∪ (S ∩ C₂) := fun ⟨i, hi⟩ ha ↦ by
        fin_cases i; · exact (hi rfl).elim
        all_goals simp_all [C₁, C₂]
      have hu := Finset.card_union_le (S ∩ C₁) (S ∩ C₂)
      have hc := Finset.card_le_card hsub; omega
    · let S₂ : Finset {v : Fin 4 | v ≠ 0} := {⟨1, by decide⟩, ⟨3, by decide⟩}
      have hS₂ : Hraw.IsIndepSet (S₂ : Set {v : Fin 4 | v ≠ 0}) := by
        intro a ha b hb hab
        have ha' : a ∈ S₂ := Finset.mem_coe.mp ha; have hb' : b ∈ S₂ := Finset.mem_coe.mp hb
        fin_cases ha' <;> fin_cases hb' <;>
          simp only [Hraw, Subtype.mk.injEq, ne_eq, not_true_eq_false] at hab ⊢ <;> decide
      exact (by decide : 2 ≤ S₂.card).trans hS₂.card_le_indepNum
  exact ⟨h13_raw, h13_true, hraw_indep, hp0, by rw [hraw_indep, hp0]; decide⟩

end ConcreteWitnesses

/-! ### 6. Step-Count and Asymptotic Complexity Bounds (Theorem 5.7 & Corollary 5.8) -/

section ComplexityBounds

variable {V : Type*} [Fintype V]

/-- Number of edges of a finite simple graph `G`. -/
noncomputable def edgeCount (G : SimpleGraph V) : ℕ := by classical exact G.edgeFinset.card

/-- Total vertex-visit and edge-inspection step count for Line 1 of Algorithm A (`O(n + m)`). -/
noncomputable def algorithmADistSteps [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) : ℕ :=
  Fintype.card V + G.bfsQueueEdgeChecks x (fun _ ↦ false)

/-- Step count for Lines 2–4 of Algorithm A (filtering `E(G)` to form `\widetilde{G}_x`, `O(m)`).
-/
noncomputable def algorithmAFilterSteps (G : SimpleGraph V) : ℕ := edgeCount G

/-- Total vertex-visit and edge-inspection step count for Lines 5–13 of Algorithm A on
`\widetilde{G}_x` (`O(n^2 + n m)`). -/
noncomputable def algorithmAClosureSteps (G : SimpleGraph V) (x : V) : ℕ := by
  classical
  exact ∑ u : V, (Fintype.card V + (reducedGraph G x).bfsQueueEdgeChecks u (fun _ ↦ false))

private lemma sum_degrees_eq_two_mul_edgeCount (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ u : V, H.degree u = 2 * edgeCount H := by
  rw [H.sum_degrees_eq_twice_card_edges, edgeCount]; congr 3; exact Subsingleton.elim _ _

/-- Line 1 of Algorithm A executes at most `n + 2 m` steps (`O(n + m)`). -/
theorem algorithmADistSteps_le [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    algorithmADistSteps G x ≤ Fintype.card V + 2 * edgeCount G := by
  have hchecks := G.bfsQueueEdgeChecks_le_sum_degree x (fun _ ↦ false)
  have hsum : ∑ u ∈ (G.bfsQueueSearch x (fun _ ↦ false)).2, G.degree u ≤ ∑ u : V, G.degree u :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  exact Nat.add_le_add_left
    (hchecks.trans (hsum.trans_eq (sum_degrees_eq_two_mul_edgeCount G))) (Fintype.card V)

/-- Lines 2–4 of Algorithm A inspect `m` edges (`O(m)`). -/
theorem algorithmAFilterSteps_eq (G : SimpleGraph V) : algorithmAFilterSteps G = edgeCount G := rfl

private lemma algorithmAClosureSteps_le_two_mul_edges (G : SimpleGraph V) (x : V)
    (H : SimpleGraph V) (hle : reducedGraph G x ≤ H) :
    algorithmAClosureSteps G x ≤ Fintype.card V * (Fintype.card V + 2 * edgeCount H) := by
  classical
  have hdeg : ∑ v : V, (reducedGraph G x).degree v ≤ 2 * edgeCount H := by
    rw [sum_degrees_eq_two_mul_edgeCount]
    exact Nat.mul_le_mul_left 2 (Finset.card_le_card (edgeFinset_mono hle))
  have hterm : ∀ u : V,
      Fintype.card V + (reducedGraph G x).bfsQueueEdgeChecks u (fun _ ↦ false) ≤
        Fintype.card V + 2 * edgeCount H := fun u ↦ by
    have h1 := (reducedGraph G x).bfsQueueEdgeChecks_le_sum_degree u (fun _ ↦ false)
    have h2 : ∑ v ∈ ((reducedGraph G x).bfsQueueSearch u (fun _ ↦ false)).2,
          (reducedGraph G x).degree v ≤ ∑ v : V, (reducedGraph G x).degree v :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact Nat.add_le_add_left (h1.trans (h2.trans hdeg)) (Fintype.card V)
  calc algorithmAClosureSteps G x
    _ ≤ ∑ _u : V, (Fintype.card V + 2 * edgeCount H) := Finset.sum_le_sum fun u _ ↦ hterm u
    _ = Fintype.card V * (Fintype.card V + 2 * edgeCount H) := by simp

/-- Lines 5–13 of Algorithm A execute at most `n * (n + 2 m)` steps (`O(n^2 + n m)`). -/
theorem algorithmAClosureSteps_le (G : SimpleGraph V) (x : V) :
    algorithmAClosureSteps G x ≤ Fintype.card V * (Fintype.card V + 2 * edgeCount G) :=
  algorithmAClosureSteps_le_two_mul_edges G x G (reducedGraph_le G x)

/-- Lines 5–13 of Algorithm A also execute at most `n * (n + 2 m^*)` steps, where
`m^* = |E(G^*_x)|`. -/
theorem algorithmAClosureSteps_le_closure (G : SimpleGraph V) (x : V) :
    algorithmAClosureSteps G x ≤
      Fintype.card V * (Fintype.card V + 2 * edgeCount (geodesicClosureGraph G x)) :=
  algorithmAClosureSteps_le_two_mul_edges G x (geodesicClosureGraph G x)
    (reducedGraph_le_geodesicClosureGraph G x)

private lemma card_sub_one_le_edgeCount_closure {G : SimpleGraph V} (hconn : G.Connected) (x : V) :
    Fintype.card V - 1 ≤ edgeCount (geodesicClosureGraph G x) := by
  classical
  let starEdges : Finset (Sym2 V) :=
    (Finset.univ.erase x).map ⟨fun v ↦ s(x, v), fun a b h ↦
      (Sym2.eq_iff.mp h).elim (fun h1 ↦ h1.2) (fun h2 ↦ h2.2.trans h2.1)⟩
  have hsub : starEdges ⊆ (geodesicClosureGraph G x).edgeFinset := by
    intro e he; obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp he; rw [mem_edgeFinset]
    exact adj_geodesicClosureGraph_of_reachable (hconn x v) (Finset.ne_of_mem_erase hv).symm
  have hcard : starEdges.card = Fintype.card V - 1 := by
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  exact hcard ▸ Finset.card_le_card hsub

private lemma two_mul_edgeCount_le_sq (H : SimpleGraph V) :
    2 * (edgeCount H : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  classical
  set n := Fintype.card V
  have h1 : 2 * edgeCount H ≤ n * (n - 1) := by
    have hchoose : edgeCount H ≤ n * (n - 1) / 2 :=
      H.card_edgeFinset_le_card_choose_two.trans_eq (Nat.choose_two_right n); omega
  have h2 : (2 * (edgeCount H : ℝ)) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    rcases eq_or_ne n 0 with hn0 | hn0
    · have hm0 : edgeCount H = 0 := by
        simp only [hn0, zero_mul, nonpos_iff_eq_zero, mul_eq_zero,
          OfNat.ofNat_ne_zero, false_or] at h1
        exact h1
      simp [hn0, hm0]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hcast : ((2 * edgeCount H : ℕ) : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := Nat.cast_le.mpr h1
      push_cast [hn1] at hcast; exact hcast
  nlinarith

/-- Theorem 5.7: for a connected graph `G` of order `n ≥ 2` and any vertex
`x`, combining Algorithm A's graph construction with a comparability-graph maximum independent
set subroutine running in time `T_IS ≤ C * n * m^* * log(n^2 / m^*)` (where `n = |V(G^*_x)|`
and `m^* = |E(G^*_x)|`) computes a maximum `x`-position set and `p_x(G)` in total time
`O(n * m^* * log(n^2 / m^*))`. -/
theorem algorithmA_total_complexity [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (x : V) {C T_IS : ℝ}
    (hIS : T_IS ≤ C * (Fintype.card V : ℝ) * (edgeCount (geodesicClosureGraph G x) : ℝ) *
      Real.log ((Fintype.card V : ℝ) ^ 2 / (edgeCount (geodesicClosureGraph G x) : ℝ))) :
    (algorithmADistSteps G x : ℝ) + (algorithmAFilterSteps G : ℝ) +
      (algorithmAClosureSteps G x : ℝ) + T_IS ≤
      (C + 8 / Real.log 2) * (Fintype.card V : ℝ) *
        (edgeCount (geodesicClosureGraph G x) : ℝ) *
        Real.log ((Fintype.card V : ℝ) ^ 2 / (edgeCount (geodesicClosureGraph G x) : ℝ)) := by
  set n : ℕ := Fintype.card V; set m : ℕ := edgeCount G
  set mStar : ℕ := edgeCount (geodesicClosureGraph G x)
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hmStar_ge : n - 1 ≤ mStar := card_sub_one_le_edgeCount_closure hconn x
  have hmStar_pos : (0 : ℝ) < mStar := by exact_mod_cast (by omega : 0 < mStar)
  have hmStar_half_n : (n : ℝ) ≤ 2 * (mStar : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * mStar)
  have hmStar_lt_half : 2 * (mStar : ℝ) ≤ (n : ℝ) ^ 2 :=
    two_mul_edgeCount_le_sq (geodesicClosureGraph G x)
  have hratio_ge2 : (2 : ℝ) ≤ (n : ℝ) ^ 2 / (mStar : ℝ) := by rw [le_div_iff₀ hmStar_pos]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) ^ 2 / (mStar : ℝ)) :=
    Real.log_le_log (by norm_num) hratio_ge2
  set L : ℝ := (n : ℝ) * (mStar : ℝ) * Real.log ((n : ℝ) ^ 2 / (mStar : ℝ))
  have hL_ge_n2 : (Real.log 2 / 2) * (n : ℝ) ^ 2 ≤ L := by
    have h1 : (n : ℝ) * ((n : ℝ) / 2) * Real.log 2 ≤ L := by
      dsimp only [L]; exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hn_pos.le)
        hlog_ge hlog2_pos.le (mul_nonneg hn_pos.le hmStar_pos.le)
    calc (Real.log 2 / 2) * (n : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) / 2) * Real.log 2 := by ring
      _ ≤ L := h1
  have hn2_le_L : (n : ℝ) ^ 2 ≤ (2 / Real.log 2) * L := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
  have hnmStar_le_L : (n : ℝ) * (mStar : ℝ) ≤ (1 / Real.log 2) * L := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2_pos]; dsimp only [L]
    exact mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg hn_pos.le hmStar_pos.le)
  have hm_le_half_n2 : (m : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by linarith [two_mul_edgeCount_le_sq G]
  have hn_le_n2 : (n : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    nlinarith
  have hsteps_real :
      (algorithmADistSteps G x : ℝ) + (algorithmAFilterSteps G : ℝ) +
        (algorithmAClosureSteps G x : ℝ) ≤
        ((n : ℝ) + 2 * (m : ℝ)) + (m : ℝ) + (n : ℝ) * ((n : ℝ) + 2 * (mStar : ℝ)) := by
    exact_mod_cast Nat.add_le_add (Nat.add_le_add (algorithmADistSteps_le G x)
      (algorithmAFilterSteps_eq G).le) (algorithmAClosureSteps_le_closure G x)
  have halg_le :
      (algorithmADistSteps G x : ℝ) + (algorithmAFilterSteps G : ℝ) +
        (algorithmAClosureSteps G x : ℝ) ≤ (8 / Real.log 2) * L := by
    calc (algorithmADistSteps G x : ℝ) + (algorithmAFilterSteps G : ℝ) +
          (algorithmAClosureSteps G x : ℝ)
      _ ≤ (n : ℝ) + 3 * (m : ℝ) + (n : ℝ) ^ 2 + 2 * ((n : ℝ) * (mStar : ℝ)) := by linarith
      _ ≤ (n : ℝ) ^ 2 / 2 + 3 * ((n : ℝ) ^ 2 / 2) + (n : ℝ) ^ 2 +
            2 * ((1 / Real.log 2) * L) := by linarith
      _ = 3 * (n : ℝ) ^ 2 + (2 / Real.log 2) * L := by ring
      _ ≤ 3 * ((2 / Real.log 2) * L) + (2 / Real.log 2) * L := by linarith
      _ = (8 / Real.log 2) * L := by ring
  have hIS' : T_IS ≤ C * L := by dsimp only [L]; convert hIS using 1; ring
  calc (algorithmADistSteps G x : ℝ) + (algorithmAFilterSteps G : ℝ) +
        (algorithmAClosureSteps G x : ℝ) + T_IS
    _ ≤ (8 / Real.log 2) * L + C * L := add_le_add halg_le hIS'
    _ = (C + 8 / Real.log 2) * (Fintype.card V : ℝ) *
          (edgeCount (geodesicClosureGraph G x) : ℝ) *
          Real.log ((Fintype.card V : ℝ) ^ 2 / (edgeCount (geodesicClosureGraph G x) : ℝ)) := by
        dsimp only [L]; ring

/-- Corollary 5.8: for a connected graph `G` of order `n ≥ 2`, invoking Algorithm A across all
`n` vertices `x ∈ V(G)` computes `\mathrm{vp}(G)` and `\mathrm{vp}^-(G)` in total time
`O(n^4 \log n)`. -/
theorem upper_lower_vertexPositionNum_complexity [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {C : ℝ} (hC : 0 < C) (T : V → ℝ)
    (hT : ∀ x : V, T x ≤ C * (Fintype.card V : ℝ) * (edgeCount (geodesicClosureGraph G x) : ℝ) *
      Real.log ((Fintype.card V : ℝ) ^ 2 / (edgeCount (geodesicClosureGraph G x) : ℝ))) :
    ∑ x : V, T x ≤ (2 * C) * (Fintype.card V : ℝ) ^ 4 * Real.log (Fintype.card V : ℝ) := by
  set n : ℕ := Fintype.card V; have hn2 : 2 ≤ n := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hterm : ∀ x : V, T x ≤ (2 * C) * (n : ℝ) ^ 3 * Real.log (n : ℝ) := by
    intro x; set mStar : ℕ := edgeCount (geodesicClosureGraph G x)
    have hmStar_ge : n - 1 ≤ mStar := card_sub_one_le_edgeCount_closure hconn x
    have hmStar_pos : (0 : ℝ) < mStar := by exact_mod_cast (by omega : 0 < mStar)
    have hmStar_ge_one : (1 : ℝ) ≤ (mStar : ℝ) := by exact_mod_cast (by omega : 1 ≤ mStar)
    have hmStar_le_n2 : (mStar : ℝ) ≤ (n : ℝ) ^ 2 := by
      linarith [two_mul_edgeCount_le_sq (geodesicClosureGraph G x)]
    have hratio_pos : 0 < (n : ℝ) ^ 2 / (mStar : ℝ) := div_pos (sq_pos_of_pos hn_pos) hmStar_pos
    have hratio_le_n2 : (n : ℝ) ^ 2 / (mStar : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ hmStar_pos]; nlinarith [sq_nonneg (n : ℝ)]
    have hlog_le : Real.log ((n : ℝ) ^ 2 / (mStar : ℝ)) ≤ 2 * Real.log (n : ℝ) := by
      calc Real.log ((n : ℝ) ^ 2 / (mStar : ℝ))
        _ ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hratio_pos hratio_le_n2
        _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) ^ 2 / (mStar : ℝ)) := by
      apply Real.log_nonneg; rw [one_le_div hmStar_pos]; exact hmStar_le_n2
    calc T x ≤ C * (n : ℝ) * (mStar : ℝ) * Real.log ((n : ℝ) ^ 2 / (mStar : ℝ)) := hT x
      _ ≤ C * (n : ℝ) * (n : ℝ) ^ 2 * (2 * Real.log (n : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hmStar_le_n2 (mul_nonneg hC.le hn_pos.le))
            hlog_le hlog_nonneg (mul_nonneg (mul_nonneg hC.le hn_pos.le) (sq_nonneg _))
      _ = (2 * C) * (n : ℝ) ^ 3 * Real.log (n : ℝ) := by ring
  calc ∑ x : V, T x
    _ ≤ ∑ _x : V, ((2 * C) * (n : ℝ) ^ 3 * Real.log (n : ℝ)) :=
        Finset.sum_le_sum fun x _ ↦ hterm x
    _ = (n : ℝ) * ((2 * C) * (n : ℝ) ^ 3 * Real.log (n : ℝ)) := by simp [n]
    _ = (2 * C) * (Fintype.card V : ℝ) ^ 4 * Real.log (Fintype.card V : ℝ) := by
        dsimp only [n]; ring

end ComplexityBounds

end Papers.arxiv_2209_00359
