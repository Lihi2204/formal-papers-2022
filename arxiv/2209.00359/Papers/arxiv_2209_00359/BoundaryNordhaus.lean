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

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2209_00359.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Boundary Vertices, Separating Examples, and Nordhaus–Gaddum Bounds

Formalization of Section 2 results from Thankachy, Thomas, Chandran, Tuite, Di Stefano, and
Erskine (`arXiv:2209.00359`, lines 161–275, 287–508, and 669–727 of
`main.tex`):

1. **Figure 2.1 and Table 1**: the 13-vertex graph `fig21Graph` with $p_x = 4$, $p_{c_1} = 8$,
   $p_{b_1} = 11$, $p_{a_1} = 7$, $\mathrm{vp}^-(G) = 4$, and $\mathrm{vp}(G) = 11$.
2. **Boundary vertices and Proposition 2.11**: the boundary
   `boundaryVerts G x` is an $x$-position set in any connected graph `G`, hence
   $\mathrm{Ext}(G) \setminus \{x\}$ is an $x$-position set, with sharpness achieved by the
   8-vertex graph `fig24Graph` of Figure 2.4.
3. **Theorem 2.12**: Nordhaus–Gaddum bounds
   $n - 1 \le \mathrm{vp}(G) + \mathrm{vp}(\overline{G}) \le 2n - 1$ (for $n \ge 2$ on the
   upper bound), equality characterizations, and tightness on `cycleGraph n` for $n \ge 5$.

## Main declarations

- `Papers.arxiv_2209_00359.fig21Graph` and its position-number evaluations
- `Papers.arxiv_2209_00359.boundaryVerts`,
  `Papers.arxiv_2209_00359.isVertexPositionSet_boundaryVerts`,
  `Papers.arxiv_2209_00359.isVertexPositionSet_isSimplicial_sdiff_singleton`, and `fig24Graph`
- `Papers.arxiv_2209_00359.sub_one_le_upperVertexPositionNum_add_compl`,
  `Papers.arxiv_2209_00359.upperVertexPositionNum_add_compl_le`,
  `Papers.arxiv_2209_00359.upperVertexPositionNum_add_compl_eq_two_mul_sub_one_iff`,
  `Papers.arxiv_2209_00359.upperVertexPositionNum_add_compl_eq_sub_one_iff`, and
  `Papers.arxiv_2209_00359.upperVertexPositionNum_cycleGraph_add_compl`

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2209_00359

/-! ### 1. Geodesic-Chain Upper Bound Helper -/

section GeodesicChain

variable {V : Type*} {G : SimpleGraph V}

/-- A set `B ⊆ V` forms an *`x`-geodesic chain* if for any two distinct vertices `a, b ∈ B`,
either `a` lies on an `x,b`-geodesic or `b` lies on an `x,a`-geodesic in `G`. -/
def IsGeodesicChain (G : SimpleGraph V) (x : V) (B : Set V) : Prop :=
  ∀ ⦃a b : V⦄, a ∈ B → b ∈ B → a ≠ b →
    (∃ p : G.Walk x b, p.IsGeodesic ∧ a ∈ p.support) ∨
    (∃ p : G.Walk x a, p.IsGeodesic ∧ b ∈ p.support)

/-- Any `x`-position set meets an `x`-geodesic chain in at most one vertex. -/
lemma isVertexPositionSet_inter_geodesicChain_subsingleton {x : V} {S B : Set V}
    (hS : IsVertexPositionSet G x S) (hB : IsGeodesicChain G x B) :
    (S ∩ B).Subsingleton := by
  intro a ha b hb
  by_contra hab
  rcases hB ha.2 hb.2 hab with ⟨p, hp, ha_supp⟩ | ⟨p, hp, hb_supp⟩
  · exact hab (hS hb.1 hp ha_supp ha.1)
  · exact hab (hS ha.1 hp hb_supp hb.1).symm

/-- Any pair `{a, b}` where `a` lies on an `x,b`-geodesic is an `x`-geodesic chain. -/
lemma isGeodesicChain_pair {x a b : V}
    (h : ∃ p : G.Walk x b, p.IsGeodesic ∧ a ∈ p.support) :
    IsGeodesicChain G x ({a, b} : Set V) := by
  rintro u v hu hv huv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact (huv rfl).elim

/-- Covering `V \ {x}` partially by pairwise disjoint `x`-geodesic chains `B i` yields an explicit
upper bound on `p_x(G)` in any connected finite graph `G`. -/
theorem vertexPositionNum_le_of_geodesicChains [Fintype V] (hconn : G.Connected) (x : V)
    {ι : Type*} [Fintype ι] (B : ι → Finset V)
    (hnotMem : ∀ i, x ∉ B i) (hdisj : ∀ ⦃i j : ι⦄, i ≠ j → Disjoint (B i) (B j))
    (hchain : ∀ i, IsGeodesicChain G x (B i : Set V))
    (hne : 1 ≤ Fintype.card ι + ((Fintype.card V - 1) - ∑ i : ι, (B i).card)) :
    vertexPositionNum G x ≤ Fintype.card ι + ((Fintype.card V - 1) - ∑ i : ι, (B i).card) := by
  classical
  obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq G x
  rw [← hScard]
  by_cases hxS : x ∈ S
  · have hsub : S ⊆ {x} := fun y hy ↦ Finset.mem_singleton.mpr <| by
      by_contra hyx
      exact hS.not_mem_self (hconn x y) hy hyx hxS
    exact ((Finset.card_le_card hsub).trans (by simp)).trans hne
  · let U : Finset V := Finset.univ.biUnion B
    have hU_sub : U ⊆ Finset.univ.erase x := fun v hv ↦ by
      obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_erase.mpr ⟨fun hvx ↦ hnotMem i (hvx ▸ hvi), Finset.mem_univ v⟩
    have hU_card : U.card = ∑ i : ι, (B i).card :=
      Finset.card_biUnion fun i _ j _ hij ↦ hdisj hij
    have hS_sub : S ⊆ Finset.univ.erase x := fun v hv ↦
      Finset.mem_erase.mpr ⟨fun hvx ↦ hxS (hvx ▸ hv), Finset.mem_univ v⟩
    have hSU_eq : S ∩ U = Finset.univ.biUnion (fun i : ι ↦ S ∩ B i) := by ext v; simp [U]
    have hSU_card : (S ∩ U).card ≤ Fintype.card ι := by
      rw [hSU_eq, Finset.card_biUnion (fun i _ j _ hij ↦
        (hdisj hij).mono Finset.inter_subset_right Finset.inter_subset_right)]
      calc
        ∑ i : ι, (S ∩ B i).card ≤ ∑ _i : ι, 1 := Finset.sum_le_sum fun i _ ↦
          Finset.card_le_one.mpr fun a ha b hb ↦
            isVertexPositionSet_inter_geodesicChain_subsingleton hS (hchain i)
              ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
              ⟨(Finset.mem_inter.mp hb).1, (Finset.mem_inter.mp hb).2⟩
        _ = Fintype.card ι := by simp
    have hSdiff_card : (S \ U).card ≤ (Fintype.card V - 1) - ∑ i : ι, (B i).card := by
      have hsub2 : S \ U ⊆ (Finset.univ.erase x) \ U := Finset.sdiff_subset_sdiff hS_sub (by rfl)
      have hcard2 : ((Finset.univ.erase x) \ U).card = (Finset.univ.erase x).card - U.card :=
        Finset.card_sdiff_of_subset hU_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hU_card] at hcard2
      exact (Finset.card_le_card hsub2).trans hcard2.le
    have hS_part : S.card = (S ∩ U).card + (S \ U).card :=
      (Finset.card_inter_add_card_sdiff S U).symm
    omega

end GeodesicChain

/-! ### 2. Figure 2.1 and Table 1 -/

section Figure21

/-- Layer index in the 13-vertex graph of Figure 2.1 (`0` for $x$, `1` for $c_1..c_4$, `2` for
$b_1..b_4$, `3` for $a_1..a_4$). -/
def fig21Layer (v : Fin 13) : ℕ :=
  if v.val = 0 then 0 else (v.val - 1) / 4 + 1

/-- The 13-vertex graph of Figure 2.1, with `0` representing $x$, `1..4`
representing $c_1..c_4$, `5..8` representing $b_1..b_4$, and `9..12` representing $a_1..a_4$. -/
def fig21Graph : SimpleGraph (Fin 13) where
  Adj u v := u ≠ v ∧
    (fig21Layer u = fig21Layer v ∨
      fig21Layer u + 1 = fig21Layer v ∨
      fig21Layer v + 1 = fig21Layer u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelFig21Graph : DecidableRel fig21Graph.Adj := fun u v ↦ by
  unfold fig21Graph; dsimp only; infer_instance

private lemma fig21_adj_iff (u v : Fin 13) :
    fig21Graph.Adj u v ↔ u ≠ v ∧
      (fig21Layer u = fig21Layer v ∨
        fig21Layer u + 1 = fig21Layer v ∨
        fig21Layer v + 1 = fig21Layer u) :=
  Iff.rfl

private lemma fig21Graph_connected : fig21Graph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h0 (w : Fin 13) : fig21Graph.Reachable 0 w := by
    fin_cases w <;> first
      | exact Reachable.refl _
      | exact Adj.reachable (by simp only [fig21_adj_iff]; decide)
      | exact (Adj.reachable (v := 1) (by simp only [fig21_adj_iff]; decide)).trans
          (Adj.reachable (by simp only [fig21_adj_iff]; decide))
      | exact ((Adj.reachable (v := 1) (by simp only [fig21_adj_iff]; decide)).trans
          (Adj.reachable (v := 5) (by simp only [fig21_adj_iff]; decide))).trans
            (Adj.reachable (by simp only [fig21_adj_iff]; decide))
  exact (h0 u).symm.trans (h0 v)

private lemma fig21Graph_layer_diff_le_length {a b : Fin 13} (q : fig21Graph.Walk a b) :
    fig21Layer b ≤ fig21Layer a + q.length ∧ fig21Layer a ≤ fig21Layer b + q.length := by
  induction q with
  | nil => simp
  | @cons x y z hadj q' ih =>
    rw [fig21_adj_iff] at hadj
    rcases hadj.2 with h1 | h2 | h3 <;> simp only [Walk.length_cons] <;> omega

private lemma fig21Graph_geodesic_of_layer_diff {u v : Fin 13} (p : fig21Graph.Walk u v)
    (hdiff : fig21Layer v = fig21Layer u + p.length ∨
      fig21Layer u = fig21Layer v + p.length) :
    p.IsGeodesic := by
  rw [Walk.isGeodesic_iff_edist]
  refine (le_antisymm (Walk.edist_le p) (le_iInf fun q ↦ ?_)).symm
  have hq := fig21Graph_layer_diff_le_length q
  exact Nat.cast_le.mpr (by omega)

private lemma fig21_len2_chain (x z y : Fin 13)
    (hxz : fig21Graph.Adj x z) (hzy : fig21Graph.Adj z y)
    (hxy : x ≠ y) (hnadj : ¬ fig21Graph.Adj x y) :
    IsGeodesicChain fig21Graph x (({z, y} : Finset (Fin 13)) : Set (Fin 13)) := by
  let p : fig21Graph.Walk x y := .cons hxz (.cons hzy .nil)
  have hed : fig21Graph.edist x y = 2 := by
    apply le_antisymm (Walk.edist_le p)
    by_contra! hlt
    rcases edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt) with hadj | rfl
    · exact hnadj hadj
    · exact hxy rfl
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    isGeodesicChain_pair ⟨p, (Walk.isGeodesic_iff_edist p).mpr hed.symm, by simp [p]⟩

private lemma fig21_triple_chain (x a b c : Fin 13)
    (hxa : fig21Graph.Adj x a) (hab : fig21Graph.Adj a b) (hbc : fig21Graph.Adj b c)
    (hd2 : fig21Layer b = fig21Layer x + 2 ∨ fig21Layer x = fig21Layer b + 2)
    (hd3 : fig21Layer c = fig21Layer x + 3 ∨ fig21Layer x = fig21Layer c + 3) :
    IsGeodesicChain fig21Graph x (({a, b, c} : Finset (Fin 13)) : Set (Fin 13)) := by
  let p2 : fig21Graph.Walk x b := .cons hxa (.cons hab .nil)
  let p3 : fig21Graph.Walk x c := .cons hxa (.cons hab (.cons hbc .nil))
  have hp2 : p2.IsGeodesic := fig21Graph_geodesic_of_layer_diff p2 hd2
  have hp3 : p3.IsGeodesic := fig21Graph_geodesic_of_layer_diff p3 hd3
  have ha_p2 : a ∈ p2.support := by simp [p2]
  have ha_p3 : a ∈ p3.support := by simp [p3]
  have hb_p3 : b ∈ p3.support := by simp [p3]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  rintro u v hu hv huv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  · exact (huv rfl).elim
  · exact Or.inl ⟨p2, hp2, ha_p2⟩
  · exact Or.inl ⟨p3, hp3, ha_p3⟩
  · exact Or.inr ⟨p2, hp2, ha_p2⟩
  · exact (huv rfl).elim
  · exact Or.inl ⟨p3, hp3, hb_p3⟩
  · exact Or.inr ⟨p3, hp3, ha_p3⟩
  · exact Or.inr ⟨p3, hp3, hb_p3⟩
  · exact (huv rfl).elim

private lemma fig21_neighborFinset_card_le (v : Fin 13) :
    (fig21Graph.neighborFinset v).card ≤ vertexPositionNum fig21Graph v := by
  have hpos : IsVertexPositionSet fig21Graph v
      ((fig21Graph.neighborFinset v : Finset (Fin 13)) : Set (Fin 13)) := by
    simpa [coe_neighborFinset] using isVertexPositionSet_neighborSet fig21Graph v
  exact hpos.card_le_vertexPositionNum

/-- Table 1, Row 1: $p_x(G) = 4$ at `x = 0` in `fig21Graph`. -/
theorem vertexPositionNum_fig21Graph_zero : vertexPositionNum fig21Graph 0 = 4 := by
  apply le_antisymm
  · let B : Fin 4 → Finset (Fin 13)
      | 0 => {1, 5, 9} | 1 => {2, 6, 10} | 2 => {3, 7, 11} | 3 => {4, 8, 12}
    refine (vertexPositionNum_le_of_geodesicChains fig21Graph_connected 0 B
      (by intro i; fin_cases i <;> decide)
      (by intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact by decide)
      (fun i ↦ by fin_cases i <;>
        first
        | exact fig21_triple_chain 0 1 5 9 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by simp only [fig21_adj_iff]; decide)
            (by decide) (by decide)
        | exact fig21_triple_chain 0 2 6 10 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by simp only [fig21_adj_iff]; decide)
            (by decide) (by decide)
        | exact fig21_triple_chain 0 3 7 11 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by simp only [fig21_adj_iff]; decide)
            (by decide) (by decide)
        | exact fig21_triple_chain 0 4 8 12 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by simp only [fig21_adj_iff]; decide)
            (by decide) (by decide))
      (by decide)).trans (by decide)
  · have hc : (fig21Graph.neighborFinset 0).card = 4 := by
      simp only [neighborFinset, Set.toFinset_card]; decide
    exact hc ▸ fig21_neighborFinset_card_le 0

/-- Table 1, Row 2: $p_{c_1}(G) = 8$ at `1` in `fig21Graph`. -/
theorem vertexPositionNum_fig21Graph_one : vertexPositionNum fig21Graph 1 = 8 := by
  apply le_antisymm
  · let B : Fin 4 → Finset (Fin 13)
      | 0 => {5, 9} | 1 => {6, 10} | 2 => {7, 11} | 3 => {8, 12}
    refine (vertexPositionNum_le_of_geodesicChains fig21Graph_connected 1 B
      (by intro i; fin_cases i <;> decide)
      (by intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact by decide)
      (fun i ↦ by fin_cases i <;>
        first
        | exact fig21_len2_chain 1 5 9 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by decide)
            (by simp only [fig21_adj_iff]; decide)
        | exact fig21_len2_chain 1 6 10 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by decide)
            (by simp only [fig21_adj_iff]; decide)
        | exact fig21_len2_chain 1 7 11 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by decide)
            (by simp only [fig21_adj_iff]; decide)
        | exact fig21_len2_chain 1 8 12 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by decide)
            (by simp only [fig21_adj_iff]; decide))
      (by decide)).trans (by decide)
  · have hc : (fig21Graph.neighborFinset 1).card = 8 := by
      simp only [neighborFinset, Set.toFinset_card]; decide
    exact hc ▸ fig21_neighborFinset_card_le 1

/-- Table 1, Row 3: $p_{b_1}(G) = 11$ at `5` in `fig21Graph`. -/
theorem vertexPositionNum_fig21Graph_five : vertexPositionNum fig21Graph 5 = 11 := by
  apply le_antisymm
  · let B : Fin 1 → Finset (Fin 13) := fun _ ↦ {1, 0}
    refine (vertexPositionNum_le_of_geodesicChains fig21Graph_connected 5 B
      (by intro _; decide) (by intro i j hij; exact (hij (Subsingleton.elim i j)).elim)
      (fun _ ↦ fig21_len2_chain 5 1 0 (by simp only [fig21_adj_iff]; decide)
        (by simp only [fig21_adj_iff]; decide) (by decide) (by simp only [fig21_adj_iff]; decide))
      (by decide)).trans (by decide)
  · have hc : (fig21Graph.neighborFinset 5).card = 11 := by
      simp only [neighborFinset, Set.toFinset_card]; decide
    exact hc ▸ fig21_neighborFinset_card_le 5

/-- Table 1, Row 4: $p_{a_1}(G) = 7$ at `9` in `fig21Graph`. -/
theorem vertexPositionNum_fig21Graph_nine : vertexPositionNum fig21Graph 9 = 7 := by
  apply le_antisymm
  · let B : Fin 4 → Finset (Fin 13)
      | 0 => {5, 1, 0} | 1 => {6, 2} | 2 => {7, 3} | 3 => {8, 4}
    refine (vertexPositionNum_le_of_geodesicChains fig21Graph_connected 9 B
      (by intro i; fin_cases i <;> decide)
      (by intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact by decide)
      (fun i ↦ by fin_cases i <;>
        first
        | exact fig21_triple_chain 9 5 1 0 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by simp only [fig21_adj_iff]; decide)
            (by decide) (by decide)
        | exact fig21_len2_chain 9 6 2 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by decide)
            (by simp only [fig21_adj_iff]; decide)
        | exact fig21_len2_chain 9 7 3 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by decide)
            (by simp only [fig21_adj_iff]; decide)
        | exact fig21_len2_chain 9 8 4 (by simp only [fig21_adj_iff]; decide)
            (by simp only [fig21_adj_iff]; decide) (by decide)
            (by simp only [fig21_adj_iff]; decide))
      (by decide)).trans (by decide)
  · have hc : (fig21Graph.neighborFinset 9).card = 7 := by
      simp only [neighborFinset, Set.toFinset_card]; decide
    exact hc ▸ fig21_neighborFinset_card_le 9

/-- Minimum vertex position number of `fig21Graph`: $\mathrm{vp}^-(G) = 4$. -/
theorem lowerVertexPositionNum_fig21Graph : lowerVertexPositionNum fig21Graph = 4 := by
  apply le_antisymm
  · exact vertexPositionNum_fig21Graph_zero ▸ lowerVertexPositionNum_le_vertexPositionNum _ 0
  · refine Finset.le_inf' _ _ fun v _ ↦ ?_
    have hc : 4 ≤ (fig21Graph.neighborFinset v).card := by
      fin_cases v <;> simp only [neighborFinset, Set.toFinset_card] <;> decide
    exact hc.trans (fig21_neighborFinset_card_le v)

/-- Upper vertex position number of `fig21Graph`: $\mathrm{vp}(G) = 11$. -/
theorem upperVertexPositionNum_fig21Graph : upperVertexPositionNum fig21Graph = 11 := by
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    have hex : ∃ z y : Fin 13, fig21Graph.Adj v z ∧ fig21Graph.Adj z y ∧
        v ≠ y ∧ ¬ fig21Graph.Adj v y := by
      fin_cases v <;> simp only [fig21_adj_iff] <;>
        first
        | exact ⟨1, 5, by decide, by decide, by decide, by decide⟩
        | exact ⟨5, 9, by decide, by decide, by decide, by decide⟩
        | exact ⟨1, 0, by decide, by decide, by decide, by decide⟩
        | exact ⟨5, 1, by decide, by decide, by decide, by decide⟩
    obtain ⟨z, y, hvz, hzy, hvy, hnadj⟩ := hex
    let B : Fin 1 → Finset (Fin 13) := fun _ ↦ {z, y}
    have hcardB : (∑ i : Fin 1, (B i).card) = 2 := by
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B]
      exact Finset.card_pair hzy.ne
    refine (vertexPositionNum_le_of_geodesicChains fig21Graph_connected v B
      (fun _ hm ↦ by
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hvz.ne rfl
        · exact hvy rfl)
      (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim)
      (fun _ ↦ fig21_len2_chain v z y hvz hzy hvy hnadj)
      (by simp only [Fintype.card_fin, hcardB]; omega)).trans
      (by simp only [Fintype.card_fin, hcardB]; omega)
  · exact vertexPositionNum_fig21Graph_five ▸ vertexPositionNum_le_upperVertexPositionNum _ 5

end Figure21

/-! ### 3. Boundary Vertices and Proposition 2.11 -/

section Boundary

variable {V : Type*} {G : SimpleGraph V}

/-- The *boundary* `\partial(u)` of a vertex `u` in `G`, consisting of all vertices `v` such that
`d(u, w) ≤ d(u, v)` for every neighbor `w` of `v`. -/
def boundaryVerts (G : SimpleGraph V) (u : V) : Set V :=
  {v : V | ∀ w : V, G.Adj v w → G.edist u w ≤ G.edist u v}

/-- Definitional expansion of `boundaryVerts`. -/
lemma boundaryVerts_def (G : SimpleGraph V) (u : V) :
    boundaryVerts G u = {v : V | ∀ w : V, G.Adj v w → G.edist u w ≤ G.edist u v} :=
  rfl

/-- Logical characterization of membership in `boundaryVerts`. -/
@[simp, grind =]
theorem mem_boundaryVerts_iff {u v : V} :
    v ∈ boundaryVerts G u ↔ ∀ w : V, G.Adj v w → G.edist u w ≤ G.edist u v :=
  Iff.rfl

/-- Proposition 2.11: In any connected graph `G`, the boundary
`\partial(x)` of any vertex `x` is an `x`-position set. -/
theorem isVertexPositionSet_boundaryVerts (hconn : G.Connected) (x : V) :
    IsVertexPositionSet G x (boundaryVerts G x) := by
  intro y hy p hp z hz hzB
  obtain ⟨q₁, q₂, hcat⟩ := p.mem_support_iff_exists_append.mp hz
  subst hcat
  cases q₂ with
  | nil => rfl
  | @cons _ w _ hzw q₂' =>
    exfalso
    have hq₁_geo : q₁.IsGeodesic := hp.of_append_left
    have hzw_le : G.edist x w ≤ G.edist x z := hzB w hzw
    have htri : G.edist x y ≤ G.edist x w + G.edist w y := G.edist_triangle
    have hq₂'_le : G.edist w y ≤ q₂'.length := Walk.edist_le q₂'
    have hrxw : G.Reachable x w := hconn x w
    have hrwy : G.Reachable w y := hconn w y
    have hrxz : G.Reachable x z := hconn x z
    have hrxy : G.Reachable x y := hconn x y
    rw [← hrxw.coe_dist_eq_edist, ← hrxz.coe_dist_eq_edist] at hzw_le
    rw [← hrxy.coe_dist_eq_edist, ← hrxw.coe_dist_eq_edist, ← hrwy.coe_dist_eq_edist] at htri
    rw [← hrwy.coe_dist_eq_edist] at hq₂'_le
    have hd_zw : G.dist x w ≤ G.dist x z := Nat.cast_le.mp hzw_le
    have hd_tri : G.dist x y ≤ G.dist x w + G.dist w y := by exact_mod_cast htri
    have hd_q₂' : G.dist w y ≤ q₂'.length := Nat.cast_le.mp hq₂'_le
    rw [← hq₁_geo] at hd_zw
    rw [← hp, Walk.length_append, Walk.length_cons] at hd_tri
    omega

/-- Corollary of Proposition 2.11 (line 677): in a connected graph `G`, the set of simplicial
vertices other than `x` (`\mathrm{Ext}(G) \setminus \{x\}`) is an `x`-position set. -/
theorem isVertexPositionSet_isSimplicial_sdiff_singleton (hconn : G.Connected) (x : V) :
    IsVertexPositionSet G x ({v : V | G.IsSimplicial v} \ {x}) := by
  refine (isVertexPositionSet_boundaryVerts hconn x).mono ?_
  intro v hv w hvw
  obtain ⟨hv_simp, hvx⟩ := hv
  obtain ⟨p, hp⟩ := (hconn x v).exists_walk_length_eq_edist
  cases hrev : p.reverse with
  | nil => exact (hvx rfl).elim
  | @cons _ u _ hvu q' =>
    have hlen : p.length = q'.length + 1 := by
      have := congrArg Walk.length hrev; simpa using this
    have hxu_le : G.edist x u ≤ q'.length := by
      rw [SimpleGraph.edist_comm]; exact Walk.edist_le q'
    have hwu_le : G.edist u w ≤ 1 := by
      by_cases hwu : w = u
      · subst hwu; simp
      · exact (edist_eq_one_iff_adj.mpr (hv_simp hvu hvw (Ne.symm hwu))).le
    calc
      G.edist x w ≤ G.edist x u + G.edist u w := G.edist_triangle
      _ ≤ (q'.length : ℕ∞) + 1 := add_le_add hxu_le hwu_le
      _ = p.length := by simp [hlen]
      _ = G.edist x v := hp

/-- Adjacency predicate for the 8-vertex sharpness witness of Figure 2.4,
where `0..5` form the path $u_1..u_6$, `6` is $y$ (adjacent to $u_2, u_3, u_4, x$),
and `7` is $x$. -/
def fig24Adj (u v : Fin 8) : Prop :=
  (u.val < 5 ∧ v.val = u.val + 1) ∨ (v.val < 5 ∧ u.val = v.val + 1) ∨
  (u.val = 6 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 7)) ∨
  (v.val = 6 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 7))

/-- The 8-vertex sharpness witness of Figure 2.4. -/
def fig24Graph : SimpleGraph (Fin 8) where
  Adj := fig24Adj
  symm := ⟨fun _ _ h ↦ by unfold fig24Adj at h ⊢; tauto⟩
  loopless := ⟨fun _ h ↦ by unfold fig24Adj at h; omega⟩

instance instDecidableRelFig24Graph : DecidableRel fig24Graph.Adj := fun u v ↦ by
  unfold fig24Graph fig24Adj; dsimp only; infer_instance

private lemma fig24_adj_iff (u v : Fin 8) : fig24Graph.Adj u v ↔ fig24Adj u v := Iff.rfl

private lemma fig24Graph_connected : fig24Graph.Connected := by
  refine Connected.mk fun u v ↦ ?_
  have h7 (w : Fin 8) : fig24Graph.Reachable 7 w := by
    fin_cases w <;>
      first
      | exact Reachable.refl _
      | exact Adj.reachable (by decide)
      | exact (Adj.reachable (v := 6) (by decide)).trans (Adj.reachable (by decide))
      | exact ((Adj.reachable (v := 6) (by decide)).trans
          (Adj.reachable (v := 1) (by decide))).trans (Adj.reachable (by decide))
      | exact ((Adj.reachable (v := 6) (by decide)).trans
          (Adj.reachable (v := 3) (by decide))).trans (Adj.reachable (by decide))
      | exact (((Adj.reachable (v := 6) (by decide)).trans
          (Adj.reachable (v := 3) (by decide))).trans
            (Adj.reachable (v := 4) (by decide))).trans (Adj.reachable (by decide))
  exact (h7 u).symm.trans (h7 v)

/-- In `fig24Graph` (Figure 2.4), `\partial(x) = \{u_1, u_3, u_6\}` achieves equality
`|\partial(x)| = p_x(G) = 3`. -/
theorem boundaryVerts_fig24Graph_seven :
    boundaryVerts fig24Graph 7 = ({0, 2, 5} : Set (Fin 8)) ∧
      vertexPositionNum fig24Graph 7 = 3 := by
  have hd_three (v : Fin 8) (p : fig24Graph.Walk 7 v) (hlen : p.length = 3)
      (hnot2 : ∀ w : Fin 8, ¬ (fig24Graph.Adj 7 w ∧ fig24Graph.Adj w v))
      (hne : 7 ≠ v) (hnadj : ¬ fig24Graph.Adj 7 v) : fig24Graph.edist 7 v = 3 := by
    apply le_antisymm
    · calc fig24Graph.edist 7 v ≤ p.length := Walk.edist_le p
        _ = 3 := by exact_mod_cast hlen
    by_contra! hlt
    rcases le_iff_lt_or_eq.mp
      (Order.le_of_lt_add_one (show fig24Graph.edist 7 v < (2 : ℕ) + 1 from hlt)) with hlt2 | heq2
    · rcases edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt2) with hadj | heq
      · exact hnadj hadj
      · exact hne heq
    · obtain ⟨_, _, w, hw⟩ := edist_eq_two_iff.mp heq2
      rw [mem_commonNeighbors] at hw
      exact hnot2 w ⟨hw.1, hw.2.symm⟩
  have hadj76 : fig24Graph.Adj 7 6 := by simp only [fig24_adj_iff, fig24Adj]; decide
  have hadj61 : fig24Graph.Adj 6 1 := by simp only [fig24_adj_iff, fig24Adj]; decide
  have hadj10 : fig24Graph.Adj 1 0 := by simp only [fig24_adj_iff, fig24Adj]; decide
  have hadj63 : fig24Graph.Adj 6 3 := by simp only [fig24_adj_iff, fig24Adj]; decide
  have hadj34 : fig24Graph.Adj 3 4 := by simp only [fig24_adj_iff, fig24Adj]; decide
  have hadj45 : fig24Graph.Adj 4 5 := by simp only [fig24_adj_iff, fig24Adj]; decide
  have hd0 : fig24Graph.edist 7 0 = 3 :=
    hd_three 0 (.cons hadj76 (.cons hadj61 (.cons hadj10 .nil))) rfl
      (fun w ↦ by simp only [fig24_adj_iff, fig24Adj]; fin_cases w <;> decide)
      (by decide) (by simp only [fig24_adj_iff, fig24Adj]; decide)
  have hd1 : fig24Graph.edist 7 1 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by simp only [fig24_adj_iff, fig24Adj]; decide,
      ⟨6, by simp only [mem_commonNeighbors, fig24_adj_iff, fig24Adj]; decide⟩⟩
  have hd2 : fig24Graph.edist 7 2 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by simp only [fig24_adj_iff, fig24Adj]; decide,
      ⟨6, by simp only [mem_commonNeighbors, fig24_adj_iff, fig24Adj]; decide⟩⟩
  have hd3 : fig24Graph.edist 7 3 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by simp only [fig24_adj_iff, fig24Adj]; decide,
      ⟨6, by simp only [mem_commonNeighbors, fig24_adj_iff, fig24Adj]; decide⟩⟩
  have hd4 : fig24Graph.edist 7 4 = 3 :=
    hd_three 4 (.cons hadj76 (.cons hadj63 (.cons hadj34 .nil))) rfl
      (fun w ↦ by simp only [fig24_adj_iff, fig24Adj]; fin_cases w <;> decide)
      (by decide) (by simp only [fig24_adj_iff, fig24Adj]; decide)
  have hd5 : fig24Graph.edist 7 5 = 4 := by
    let p5 : fig24Graph.Walk 7 5 := .cons hadj76 (.cons hadj63 (.cons hadj34 (.cons hadj45 .nil)))
    apply le_antisymm (Walk.edist_le p5)
    by_contra! hlt
    have hle3 : fig24Graph.edist 7 5 ≤ 3 :=
      Order.le_of_lt_add_one (show fig24Graph.edist 7 5 < (3 : ℕ) + 1 from hlt)
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (by simp) hle3)
    rw [← hp] at hle3
    have hle3' : p.length ≤ 3 := by exact_mod_cast hle3
    have hwalk {a b : Fin 8} (q : fig24Graph.Walk a b) :
        (if b.val ≤ 5 then b.val else if b.val = 6 then 2 else 1) ≤
          (if a.val ≤ 5 then a.val else if a.val = 6 then 2 else 1) + q.length := by
      induction q with
      | nil => simp
      | @cons u v _ hadj _ ih =>
        have hs : (if v.val ≤ 5 then v.val else if v.val = 6 then 2 else 1) ≤
            (if u.val ≤ 5 then u.val else if u.val = 6 then 2 else 1) + 1 := by
          simp only [fig24_adj_iff, fig24Adj] at hadj
          fin_cases u <;> fin_cases v <;> simp_all
        simp only [Walk.length_cons]; omega
    have h5 := hwalk p; simp at h5; omega
  have hd6 : fig24Graph.edist 7 6 = 1 := edist_eq_one_iff_adj.mpr hadj76
  have hbound : boundaryVerts fig24Graph 7 = ({0, 2, 5} : Set (Fin 8)) := by
    ext v
    have hd (u : Fin 8) : fig24Graph.edist 7 u =
        (([3, 2, 2, 2, 3, 4, 1, 0].getD u.val 0 : ℕ) : ℕ∞) := by
      fin_cases u <;> simp [hd0, hd1, hd2, hd3, hd4, hd5, hd6]
    fin_cases v <;>
      simp only [mem_boundaryVerts_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        hd, fig24_adj_iff, fig24Adj] <;> decide
  refine ⟨hbound, le_antisymm ?_ ?_⟩
  · let B : Fin 2 → Finset (Fin 8)
      | 0 => {6, 1, 0} | 1 => {3, 4, 5}
    refine (vertexPositionNum_le_of_geodesicChains fig24Graph_connected 7 B
      (by intro i; fin_cases i <;> decide)
      (by intro i j hij; fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact by decide)
      (fun i ↦ ?_) (by decide)).trans (by decide)
    fin_cases i
    · have hp1 : (Walk.cons hadj76 (.cons hadj61 .nil)).IsGeodesic :=
        (Walk.isGeodesic_iff_edist _).mpr (by simpa using hd1.symm)
      have hp0 : (Walk.cons hadj76 (.cons hadj61 (.cons hadj10 .nil))).IsGeodesic :=
        (Walk.isGeodesic_iff_edist _).mpr (by simpa using hd0.symm)
      simp only [IsGeodesicChain, B, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) huv
      · exact (huv rfl).elim
      · exact Or.inl ⟨_, hp1, by simp⟩
      · exact Or.inl ⟨_, hp0, by simp⟩
      · exact Or.inr ⟨_, hp1, by simp⟩
      · exact (huv rfl).elim
      · exact Or.inl ⟨_, hp0, by simp⟩
      · exact Or.inr ⟨_, hp0, by simp⟩
      · exact Or.inr ⟨_, hp0, by simp⟩
      · exact (huv rfl).elim
    · have hp4 : (Walk.cons hadj76 (.cons hadj63 (.cons hadj34 .nil))).IsGeodesic :=
        (Walk.isGeodesic_iff_edist _).mpr (by simpa using hd4.symm)
      have hp5 : (Walk.cons hadj76 (.cons hadj63 (.cons hadj34 (.cons hadj45 .nil)))).IsGeodesic :=
        (Walk.isGeodesic_iff_edist _).mpr (by simpa using hd5.symm)
      simp only [IsGeodesicChain, B, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rintro u v (rfl | rfl | rfl) (rfl | rfl | rfl) huv
      · exact (huv rfl).elim
      · exact Or.inl ⟨_, hp4, by simp⟩
      · exact Or.inl ⟨_, hp5, by simp⟩
      · exact Or.inr ⟨_, hp4, by simp⟩
      · exact (huv rfl).elim
      · exact Or.inl ⟨_, hp5, by simp⟩
      · exact Or.inr ⟨_, hp5, by simp⟩
      · exact Or.inr ⟨_, hp5, by simp⟩
      · exact (huv rfl).elim
  · have hpos : IsVertexPositionSet fig24Graph 7
        ((({0, 2, 5} : Finset (Fin 8)) : Set (Fin 8))) := by
      have heq : (({0, 2, 5} : Finset (Fin 8)) : Set (Fin 8)) = boundaryVerts fig24Graph 7 := by
        rw [hbound]; simp only [Finset.coe_insert, Finset.coe_singleton]
      rw [heq]; exact isVertexPositionSet_boundaryVerts fig24Graph_connected 7
    exact (by decide : ({0, 2, 5} : Finset (Fin 8)).card = 3) ▸ hpos.card_le_vertexPositionNum

end Boundary

/-! ### 4. Nordhaus–Gaddum Bounds -/

section NordhausGaddum

variable {V : Type*} {G : SimpleGraph V}

/-- Every vertex has `G.degree x ≤ p_x(G)` (Lemma 2.5, ). -/
private lemma degree_le_vertexPositionNum' [Fintype V] [DecidableRel G.Adj] (x : V) :
    G.degree x ≤ vertexPositionNum G x := by
  have hpos : IsVertexPositionSet G x ((G.neighborFinset x : Finset V) : Set V) := by
    simpa [coe_neighborFinset] using isVertexPositionSet_neighborSet G x
  exact hpos.card_le_vertexPositionNum

/-- Theorem 2.12, lower bound: `n - 1 ≤ \mathrm{vp}(G) + \mathrm{vp}(\overline{G})` for every
nonempty finite graph `G`. -/
theorem sub_one_le_upperVertexPositionNum_add_compl [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    Fintype.card V - 1 ≤ upperVertexPositionNum G + upperVertexPositionNum Gᶜ := by
  classical
  obtain ⟨x⟩ := ‹Nonempty V›
  have h1 : G.degree x ≤ upperVertexPositionNum G :=
    (degree_le_vertexPositionNum' x).trans (vertexPositionNum_le_upperVertexPositionNum G x)
  have h2 : Gᶜ.degree x ≤ upperVertexPositionNum Gᶜ :=
    (degree_le_vertexPositionNum' x).trans (vertexPositionNum_le_upperVertexPositionNum Gᶜ x)
  have hsum : G.degree x + Gᶜ.degree x = Fintype.card V - 1 := by
    rw [G.degree_compl x]
    have hle : G.degree x ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts x)
    omega
  omega

/-- Theorem 2.12, upper bound: `\mathrm{vp}(G) + \mathrm{vp}(\overline{G}) ≤ 2n - 1` for every
finite graph `G` of order `n ≥ 2`. -/
theorem upperVertexPositionNum_add_compl_le [Fintype V] (G : SimpleGraph V)
    (hn : 2 ≤ Fintype.card V) :
    upperVertexPositionNum G + upperVertexPositionNum Gᶜ ≤ 2 * Fintype.card V - 1 := by
  have h1 : upperVertexPositionNum G ≤ Fintype.card V := upperVertexPositionNum_le_card G
  have h2 : upperVertexPositionNum Gᶜ ≤ Fintype.card V := upperVertexPositionNum_le_card Gᶜ
  by_contra! hgt
  have heq1 : upperVertexPositionNum G = Fintype.card V := by omega
  have heq2 : upperVertexPositionNum Gᶜ = Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := (upperVertexPositionNum_eq_card_iff G).mp heq1
  obtain ⟨z, hz⟩ := (upperVertexPositionNum_eq_card_iff Gᶜ).mp heq2
  by_cases hxz : x = z
  · subst hxz
    obtain ⟨y, hyx⟩ := exists_ne x
    have hny : ¬ Gᶜ.Adj x y := hz y
    rw [compl_adj, not_and, Classical.not_not] at hny
    exact hx y (hny hyx.symm)
  · have hnx : ¬ Gᶜ.Adj z x := hz x
    rw [compl_adj, not_and, Classical.not_not] at hnx
    exact hx z (hnx (Ne.symm hxz)).symm

/-- Theorem 2.12, upper-bound equality characterization (`n ≥ 2`):
`\mathrm{vp}(G) + \mathrm{vp}(\overline{G}) = 2n - 1` if and only if `G` has an isolated vertex
or a universal vertex. -/
theorem upperVertexPositionNum_add_compl_eq_two_mul_sub_one_iff [Fintype V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V) :
    upperVertexPositionNum G + upperVertexPositionNum Gᶜ = 2 * Fintype.card V - 1 ↔
      (∃ x : V, ∀ y : V, ¬ G.Adj x y) ∨ (∃ x : V, ∀ y : V, y ≠ x → G.Adj x y) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have h1 : upperVertexPositionNum G ≤ Fintype.card V := upperVertexPositionNum_le_card G
  have h2 : upperVertexPositionNum Gᶜ ≤ Fintype.card V := upperVertexPositionNum_le_card Gᶜ
  have hub := upperVertexPositionNum_add_compl_le G hn
  refine ⟨fun heq ↦ ?_, fun hcase ↦ ?_⟩
  · by_cases hg : upperVertexPositionNum G = Fintype.card V
    · exact Or.inl ((upperVertexPositionNum_eq_card_iff G).mp hg)
    · have hgc : upperVertexPositionNum Gᶜ = Fintype.card V := by omega
      obtain ⟨x, hx⟩ := (upperVertexPositionNum_eq_card_iff Gᶜ).mp hgc
      refine Or.inr ⟨x, fun y hyx ↦ ?_⟩
      have hny := hx y
      rw [compl_adj, not_and, Classical.not_not] at hny
      exact hny hyx.symm
  · rcases hcase with ⟨x, hx⟩ | ⟨x, hx⟩
    · have hg : upperVertexPositionNum G = Fintype.card V :=
        (upperVertexPositionNum_eq_card_iff G).mpr ⟨x, hx⟩
      have hdeg_gc : Gᶜ.degree x = Fintype.card V - 1 := by
        rw [G.degree_compl x]
        have hdeg0 : G.degree x = 0 := by
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy
          exact hx y (G.mem_neighborFinset x y |>.mp hy)
        omega
      have hgc_ge : Fintype.card V - 1 ≤ upperVertexPositionNum Gᶜ :=
        hdeg_gc ▸ (degree_le_vertexPositionNum' x).trans
          (vertexPositionNum_le_upperVertexPositionNum Gᶜ x)
      omega
    · have hgc_iso : ∀ y : V, ¬ Gᶜ.Adj x y := fun y hadj ↦ by
        rw [compl_adj] at hadj
        exact hadj.2 (hx y hadj.1.symm)
      have hgc : upperVertexPositionNum Gᶜ = Fintype.card V :=
        (upperVertexPositionNum_eq_card_iff Gᶜ).mpr ⟨x, hgc_iso⟩
      have hdeg_g : G.degree x = Fintype.card V - 1 := by
        have hdeg0 : Gᶜ.degree x = 0 := by
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy
          exact hgc_iso y (Gᶜ.mem_neighborFinset x y |>.mp hy)
        rw [G.degree_compl x] at hdeg0
        have hle : G.degree x ≤ Fintype.card V - 1 :=
          Nat.le_sub_one_of_lt (G.degree_lt_card_verts x)
        omega
      have hg_ge : Fintype.card V - 1 ≤ upperVertexPositionNum G :=
        hdeg_g ▸ (degree_le_vertexPositionNum' x).trans
          (vertexPositionNum_le_upperVertexPositionNum G x)
      omega

/-- Theorem 2.12, lower-bound equality characterization:
`\mathrm{vp}(G) + \mathrm{vp}(\overline{G}) = n - 1` if and only if `G` and `\overline{G}` are
regular with vertex position numbers equal to their respective degrees. -/
theorem upperVertexPositionNum_add_compl_eq_sub_one_iff [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    upperVertexPositionNum G + upperVertexPositionNum Gᶜ = Fintype.card V - 1 ↔
      ∃ d₁ d₂ : ℕ, G.IsRegularOfDegree d₁ ∧ Gᶜ.IsRegularOfDegree d₂ ∧
        upperVertexPositionNum G = d₁ ∧ upperVertexPositionNum Gᶜ = d₂ := by
  classical
  refine ⟨fun heq ↦ ?_, fun ⟨d₁, d₂, hreg1, hreg2, hvp1, hvp2⟩ ↦ ?_⟩
  · have hdeg (x : V) : G.degree x = upperVertexPositionNum G ∧
        Gᶜ.degree x = upperVertexPositionNum Gᶜ := by
      have h1 : G.degree x ≤ upperVertexPositionNum G :=
        (degree_le_vertexPositionNum' x).trans (vertexPositionNum_le_upperVertexPositionNum G x)
      have h2 : Gᶜ.degree x ≤ upperVertexPositionNum Gᶜ :=
        (degree_le_vertexPositionNum' x).trans (vertexPositionNum_le_upperVertexPositionNum Gᶜ x)
      have hsum : G.degree x + Gᶜ.degree x = Fintype.card V - 1 := by
        rw [G.degree_compl x]
        have hle : G.degree x ≤ Fintype.card V - 1 :=
          Nat.le_sub_one_of_lt (G.degree_lt_card_verts x)
        omega
      omega
    exact ⟨upperVertexPositionNum G, upperVertexPositionNum Gᶜ,
      fun x ↦ (hdeg x).1, fun x ↦ (hdeg x).2, rfl, rfl⟩
  · obtain ⟨x⟩ := ‹Nonempty V›
    rw [hvp1, hvp2, ← hreg1 x, ← hreg2 x, G.degree_compl x]
    have hle : G.degree x ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts x)
    omega

private def cycleCyclicDist (m : ℕ) (x u : Fin (m + 3)) : ℕ :=
  min (u - x).val (x - u).val

private lemma cycleCyclicDist_step (m : ℕ) (x u v : Fin (m + 3))
    (hadj : (cycleGraph (m + 3)).Adj u v) :
    cycleCyclicDist m x v ≤ cycleCyclicDist m x u + 1 := by
  have h1 : ∀ a : Fin (m + 3), cycleCyclicDist m x (a + 1) ≤ cycleCyclicDist m x a + 1 ∧
      cycleCyclicDist m x a ≤ cycleCyclicDist m x (a + 1) + 1 := by
    intro a
    simp only [cycleCyclicDist]
    have hadd : (a + 1) - x = a - x + 1 := by abel
    have hsub : x - (a + 1) = x - a - 1 := by abel
    rw [hadd, hsub]
    have ha1 := (a - x).isLt
    have ha2 := (x - a).isLt
    have h1val : (1 : Fin (m + 3)).val = 1 := Fin.val_one (m + 3)
    have hv1 : (a - x + 1).val = if (a - x).val + 1 < m + 3 then (a - x).val + 1 else 0 := by
      rw [Fin.val_add, h1val]
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : (a - x).val + 1 = m + 3 := by omega
        rw [heq, Nat.mod_self]
    have hv2 : (x - a - 1).val = if 1 ≤ (x - a).val then (x - a).val - 1 else m + 2 := by
      split_ifs with hle
      · rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega)), h1val]
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega)), h1val]; omega
    by_cases hax : a = x
    · subst hax
      simp
    · have hsum : (a - x).val + (x - a).val = m + 3 := by
        have h0 : ((a - x) + (x - a)).val = 0 := by
          have : (a - x) + (x - a) = 0 := by abel
          rw [this, Fin.val_zero]
        rw [Fin.val_add] at h0
        have hpos : 0 < (a - x).val + (x - a).val := by
          by_contra! hz
          exact hax (sub_eq_zero.mp (Fin.ext (by rw [Fin.val_zero]; omega)))
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
        rcases k with _ | _ | k
        · omega
        · omega
        · exfalso; nlinarith
      have hv1_case : (a - x + 1).val = (a - x).val + 1 ∨
          ((a - x).val = m + 2 ∧ (a - x + 1).val = 0) := by
        rw [hv1]; split_ifs <;> omega
      have hv2_case : (1 ≤ (x - a).val ∧ (x - a - 1).val = (x - a).val - 1) ∨
          ((x - a).val = 0 ∧ (x - a - 1).val = m + 2) := by
        rw [hv2]; split_ifs <;> omega
      omega
  rcases cycleGraph_adj.mp hadj with hvu | huv
  · have heq : u = v + 1 := add_comm 1 v ▸ eq_add_of_sub_eq hvu
    subst heq; exact (h1 v).2
  · have heq : v = u + 1 := add_comm 1 u ▸ eq_add_of_sub_eq huv
    subst heq; exact (h1 u).1

private lemma cycleCyclicDist_le_walk_length (m : ℕ) {x u : Fin (m + 3)}
    (p : (cycleGraph (m + 3)).Walk x u) :
    cycleCyclicDist m x u ≤ p.length := by
  have hgen : ∀ {a b : Fin (m + 3)} (q : (cycleGraph (m + 3)).Walk a b),
      cycleCyclicDist m x b ≤ cycleCyclicDist m x a + q.length := by
    intro a b q
    induction q with
    | nil => simp
    | cons hadj _ ih =>
      have hs := cycleCyclicDist_step m x _ _ hadj
      simp only [Walk.length_cons]; omega
  simpa [cycleCyclicDist] using hgen p

private def cycleFwdWalk {m : ℕ} (x : Fin (m + 3)) :
    ∀ (k : ℕ) (hk : k < m + 3), (cycleGraph (m + 3)).Walk x (x + ⟨k, hk⟩)
  | 0, _ => Walk.nil.copy rfl (by simp)
  | k + 1, hk =>
    have hadj : (cycleGraph (m + 3)).Adj (x + ⟨k, by omega⟩) (x + ⟨k + 1, hk⟩) := by
      refine cycleGraph_adj.mpr (Or.inr ?_)
      have hsub : (x + ⟨k + 1, hk⟩) - (x + ⟨k, by omega⟩) = ⟨k + 1, hk⟩ - ⟨k, by omega⟩ := by abel
      rw [hsub]; apply Fin.ext
      rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))]
      dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    (cycleFwdWalk x k (by omega)).append (.cons hadj .nil)

private def cycleBwdWalk {m : ℕ} (x : Fin (m + 3)) :
    ∀ (k : ℕ) (hk : k < m + 3), (cycleGraph (m + 3)).Walk x (x - ⟨k, hk⟩)
  | 0, _ => Walk.nil.copy rfl (by simp)
  | k + 1, hk =>
    have hadj : (cycleGraph (m + 3)).Adj (x - ⟨k, by omega⟩) (x - ⟨k + 1, hk⟩) := by
      refine cycleGraph_adj.mpr (Or.inl ?_)
      have hsub : (x - ⟨k, by omega⟩) - (x - ⟨k + 1, hk⟩) = ⟨k + 1, hk⟩ - ⟨k, by omega⟩ := by abel
      rw [hsub]; apply Fin.ext
      rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))]
      dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
    (cycleBwdWalk x k (by omega)).append (.cons hadj .nil)

private lemma length_cycleFwdWalk {m : ℕ} (x : Fin (m + 3)) (k : ℕ) (hk : k < m + 3) :
    (cycleFwdWalk x k hk).length = k := by
  induction k with
  | zero => simp only [cycleFwdWalk, Walk.length_copy, Walk.length_nil]
  | succ k ih => simp [cycleFwdWalk, ih]

private lemma length_cycleBwdWalk {m : ℕ} (x : Fin (m + 3)) (k : ℕ) (hk : k < m + 3) :
    (cycleBwdWalk x k hk).length = k := by
  induction k with
  | zero => simp only [cycleBwdWalk, Walk.length_copy, Walk.length_nil]
  | succ k ih => simp [cycleBwdWalk, ih]

private lemma mem_support_cycleFwdWalk {m : ℕ} (x : Fin (m + 3)) {j k : ℕ}
    (hk : k < m + 3) (hjk : j ≤ k) :
    x + ⟨j, by omega⟩ ∈ (cycleFwdWalk x k hk).support := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp only [cycleFwdWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton]
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact Walk.end_mem_support _
    · simp only [cycleFwdWalk, Walk.support_append, Walk.support_cons, Walk.support_nil,
        List.mem_append]
      exact Or.inl (ih (by omega) (Nat.lt_succ_iff.mp hlt))

private lemma mem_support_cycleBwdWalk {m : ℕ} (x : Fin (m + 3)) {j k : ℕ}
    (hk : k < m + 3) (hjk : j ≤ k) :
    x - ⟨j, by omega⟩ ∈ (cycleBwdWalk x k hk).support := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp only [cycleBwdWalk, Walk.support_copy, Walk.support_nil, List.mem_singleton]
    simp
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
    · exact Walk.end_mem_support _
    · simp only [cycleBwdWalk, Walk.support_append, Walk.support_cons, Walk.support_nil,
        List.mem_append]
      exact Or.inl (ih (by omega) (Nat.lt_succ_iff.mp hlt))

/-- For `n ≥ 5`, `\mathrm{vp}(C_n) = 2`. -/
theorem upperVertexPositionNum_cycleGraph {n : ℕ} (hn : 5 ≤ n) :
    upperVertexPositionNum (cycleGraph n) = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hconn : (cycleGraph (m + 3)).Connected := connected_cycleGraph_add_one
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    let finOf (k : ℕ) : Fin (m + 3) := ⟨k % (m + 3), Nat.mod_lt _ (by omega)⟩
    have hfinOf_val {k : ℕ} (hk : k < m + 3) : (finOf k).val = k := Nat.mod_eq_of_lt hk
    have hfinOf_eq {k : ℕ} (hk : k < m + 3) : finOf k = ⟨k, hk⟩ := Fin.ext (hfinOf_val hk)
    let S₁ : Finset (Fin (m + 3)) :=
      (Finset.Icc 1 ((m + 3) / 2)).image fun k ↦ x + finOf k
    let S₂ : Finset (Fin (m + 3)) :=
      (Finset.Icc 1 (m + 2 - (m + 3) / 2)).image fun k ↦ x - finOf k
    let B : Fin 2 → Finset (Fin (m + 3))
      | 0 => S₁ | 1 => S₂
    have hnotMem : ∀ i : Fin 2, x ∉ B i := by
      intro i; fin_cases i
      · simp only [B, S₁, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
        intro k hk heq
        have h0 : finOf k = 0 := by simpa using congrArg (· - x) heq
        have hval := congrArg Fin.val h0
        rw [hfinOf_val (by omega), Fin.val_zero] at hval; omega
      · simp only [B, S₂, Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
        intro k hk heq
        have h0 : finOf k = 0 := by simpa using congrArg (x - ·) heq
        have hval := congrArg Fin.val h0
        rw [hfinOf_val (by omega), Fin.val_zero] at hval; omega
    have hdisj : ∀ ⦃i j : Fin 2⦄, i ≠ j → Disjoint (B i) (B j) := by
      intro i j hij
      suffices h12 : Disjoint S₁ S₂ by
        fin_cases i <;> fin_cases j <;>
          first | exact (hij rfl).elim | exact h12 | exact h12.symm
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨k₂, hk₂, heq⟩ := Finset.mem_image.mp hv2
      rw [Finset.mem_Icc] at hk₁ hk₂
      have hsum : finOf k₁ + finOf k₂ = 0 := by
        have := congrArg (· - x + finOf k₂) heq
        simpa [sub_eq_add_neg, add_assoc] using this.symm
      have hval := congrArg Fin.val hsum
      rw [Fin.val_add, hfinOf_val (by omega), hfinOf_val (by omega), Fin.val_zero,
        Nat.mod_eq_of_lt (by omega)] at hval
      omega
    have hS₁_card : S₁.card = (m + 3) / 2 := by
      rw [Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro a ha b hb hab
        rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
        have hval := congrArg Fin.val (add_left_cancel hab)
        rw [hfinOf_val (by omega), hfinOf_val (by omega)] at hval; exact hval
    have hS₂_card : S₂.card = m + 2 - (m + 3) / 2 := by
      rw [Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro a ha b hb hab
        rw [Finset.coe_Icc, Set.mem_Icc] at ha hb
        have heq : finOf a = finOf b := by
          have := congrArg (x - ·) hab; simpa using this
        have hval := congrArg Fin.val heq
        rw [hfinOf_val (by omega), hfinOf_val (by omega)] at hval; exact hval
    have hgeo {y : Fin (m + 3)} (p : (cycleGraph (m + 3)).Walk x y)
        (hlen : p.length = cycleCyclicDist m x y) : p.IsGeodesic := by
      rw [Walk.isGeodesic_iff_edist]
      apply le_antisymm _ (Walk.edist_le _)
      refine le_iInf fun q ↦ ?_
      rw [hlen]; exact Nat.cast_le.mpr (cycleCyclicDist_le_walk_length m q)
    have hchain : ∀ i : Fin 2, IsGeodesicChain (cycleGraph (m + 3)) x
        (B i : Set (Fin (m + 3))) := by
      intro i u v hu hv huv
      fin_cases i
      · simp only [B, Finset.mem_coe, S₁, Finset.mem_image, Finset.mem_Icc] at hu hv
        obtain ⟨k₁, hk₁, rfl⟩ := hu; obtain ⟨k₂, hk₂, rfl⟩ := hv
        have hcd {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ (m + 3) / 2) :
            (cycleFwdWalk x k (by omega)).length =
              cycleCyclicDist m x (x + ⟨k, by omega⟩) := by
          rw [length_cycleFwdWalk]; simp only [cycleCyclicDist, add_sub_cancel_left]
          have hsub : x - (x + ⟨k, by omega⟩) = -(⟨k, by omega⟩ : Fin (m + 3)) := by abel
          rw [hsub, Fin.val_neg]; dsimp
          have hk0 : k ≠ 0 := by omega
          simp [hk0]; omega
        rw [hfinOf_eq (by omega), hfinOf_eq (by omega)] at huv ⊢
        rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exact Or.inl ⟨cycleFwdWalk x k₂ (by omega), hgeo _ (hcd hk₂.1 hk₂.2),
            mem_support_cycleFwdWalk x (by omega) hlt.le⟩
        · exact (huv rfl).elim
        · exact Or.inr ⟨cycleFwdWalk x k₁ (by omega), hgeo _ (hcd hk₁.1 hk₁.2),
            mem_support_cycleFwdWalk x (by omega) hgt.le⟩
      · simp only [B, Finset.mem_coe, S₂, Finset.mem_image, Finset.mem_Icc] at hu hv
        obtain ⟨k₁, hk₁, rfl⟩ := hu; obtain ⟨k₂, hk₂, rfl⟩ := hv
        have hcd {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ m + 2 - (m + 3) / 2) :
            (cycleBwdWalk x k (by omega)).length =
              cycleCyclicDist m x (x - ⟨k, by omega⟩) := by
          rw [length_cycleBwdWalk]; simp only [cycleCyclicDist]
          have h1 : (x - ⟨k, by omega⟩) - x = -(⟨k, by omega⟩ : Fin (m + 3)) := by abel
          have h2 : x - (x - ⟨k, by omega⟩) = ⟨k, by omega⟩ := by abel
          rw [h1, h2, Fin.val_neg]; dsimp
          have hk0 : k ≠ 0 := by omega
          simp [hk0]; omega
        rw [hfinOf_eq (by omega), hfinOf_eq (by omega)] at huv ⊢
        rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
        · exact Or.inl ⟨cycleBwdWalk x k₂ (by omega), hgeo _ (hcd hk₂.1 hk₂.2),
            mem_support_cycleBwdWalk x (by omega) hlt.le⟩
        · exact (huv rfl).elim
        · exact Or.inr ⟨cycleBwdWalk x k₁ (by omega), hgeo _ (hcd hk₁.1 hk₁.2),
            mem_support_cycleBwdWalk x (by omega) hgt.le⟩
    have hsum : ∑ i : Fin 2, (B i).card = m + 2 := by
      simp [Fin.sum_univ_two, B, hS₁_card, hS₂_card]; omega
    have hle := vertexPositionNum_le_of_geodesicChains hconn x B hnotMem hdisj hchain
      (by simp [hsum])
    simp only [Fintype.card_fin, hsum] at hle; omega
  · have hdeg : (cycleGraph (m + 3)).degree 0 = 2 := cycleGraph_degree_three_le
    exact hdeg ▸ (degree_le_vertexPositionNum' 0).trans
      (vertexPositionNum_le_upperVertexPositionNum _ 0)

private lemma compl_cycleGraph_adj_of_offset {n : ℕ} (hn : 5 ≤ n) (x : Fin n)
    {a b : ℕ} (ha : a < n) (hb : b < n) (hab1 : a + 1 < b) (hab2 : b + 1 < a + n) :
    (cycleGraph n)ᶜ.Adj (x + ⟨a, ha⟩) (x + ⟨b, hb⟩) := by
  have : NeZero n := ⟨by omega⟩
  have hne : x + ⟨a, ha⟩ ≠ x + ⟨b, hb⟩ := fun h ↦ by
    have hval := congrArg Fin.val (add_left_cancel h); dsimp at hval; omega
  rw [compl_adj]
  refine ⟨hne, fun hadj ↦ ?_⟩
  rcases cycleGraph_adj'.mp hadj with hsub | hsub
  · have hsub' : ((⟨a, ha⟩ : Fin n) - ⟨b, hb⟩).val = 1 := by
      rwa [add_sub_add_left_eq_sub] at hsub
    rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))] at hsub'
    dsimp at hsub'; omega
  · have hsub' : ((⟨b, hb⟩ : Fin n) - ⟨a, ha⟩).val = 1 := by
      rwa [add_sub_add_left_eq_sub] at hsub
    rw [Fin.sub_val_of_le (Fin.le_def.mpr (by dsimp; omega))] at hsub'
    dsimp at hsub'; omega

private lemma compl_cycleGraph_connected {n : ℕ} (hn : 5 ≤ n) :
    (cycleGraph n)ᶜ.Connected := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine Connected.mk fun u v ↦ ?_
  have hadj0 {a b : ℕ} (ha : a < m + 3) (hb : b < m + 3)
      (h1 : a + 1 < b) (h2 : b + 1 < a + (m + 3)) :
      (cycleGraph (m + 3))ᶜ.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
    have h := compl_cycleGraph_adj_of_offset hn 0 ha hb h1 h2
    rwa [zero_add, zero_add] at h
  have h0 (w : Fin (m + 3)) : (cycleGraph (m + 3))ᶜ.Reachable 0 w := by
    by_cases hw0 : w.val = 0
    · exact (Fin.ext hw0 : w = 0) ▸ Reachable.refl _
    · by_cases hw1 : w.val = 1
      · have hw_eq : w = ⟨1, by omega⟩ := Fin.ext (by simp [hw1])
        exact hw_eq ▸
          (hadj0 (a := 0) (b := 3) (Nat.zero_lt_succ _) (by omega)
            (by omega) (by omega)).reachable.trans
          (hadj0 (a := 1) (b := 3) (by omega) (by omega) (by omega) (by omega)).symm.reachable
      · by_cases hwn1 : w.val = m + 2
        · have hw_eq : w = ⟨m + 2, by omega⟩ := Fin.ext (by simp [hwn1])
          exact hw_eq ▸
            (hadj0 (a := 0) (b := 2) (Nat.zero_lt_succ _) (by omega)
              (by omega) (by omega)).reachable.trans
            (hadj0 (a := 2) (b := m + 2) (by omega) (by omega)
              (by omega) (by omega)).reachable
        · have hw_eq : w = ⟨w.val, w.isLt⟩ := Fin.ext (by simp)
          exact hw_eq ▸ (hadj0 (a := 0) (b := w.val) (Nat.zero_lt_succ _) w.isLt
            (by omega) (by omega)).reachable
  exact (h0 u).symm.trans (h0 v)

/-- For `n ≥ 5`, `\mathrm{vp}(\overline{C_n}) = n - 3`. -/
theorem upperVertexPositionNum_cycleGraph_compl {n : ℕ} (hn : 5 ≤ n) :
    upperVertexPositionNum (cycleGraph n)ᶜ = n - 3 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hm2 : 2 ≤ m := by omega
  have hconn : (cycleGraph (m + 3))ᶜ.Connected := compl_cycleGraph_connected hn
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    let v₁ : Fin (m + 3) := x + ⟨1, by omega⟩
    let v₂ : Fin (m + 3) := x + ⟨2, by omega⟩
    let vm2 : Fin (m + 3) := x + ⟨m + 1, by omega⟩
    let vm1 : Fin (m + 3) := x + ⟨m + 2, by omega⟩
    let B : Fin 2 → Finset (Fin (m + 3))
      | 0 => {vm2, v₁} | 1 => {v₂, vm1}
    have hval_eq (a b : Fin (m + 3)) (h : x + a = x + b) : a.val = b.val :=
      congrArg Fin.val (add_left_cancel h)
    have hnotMem : ∀ i : Fin 2, x ∉ B i := by
      intro i; fin_cases i <;>
        simp only [B, v₁, v₂, vm2, vm1, Finset.mem_insert, Finset.mem_singleton, not_or]
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have := congrArg Fin.val (congrArg (· - x) h); simp at this
        · have := congrArg Fin.val (congrArg (· - x) h); simp at this
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have := congrArg Fin.val (congrArg (· - x) h); simp at this
        · have := congrArg Fin.val (congrArg (· - x) h); simp at this
    have hdisj : ∀ ⦃i j : Fin 2⦄, i ≠ j → Disjoint (B i) (B j) := by
      intro i j hij
      suffices h12 : Disjoint ({vm2, v₁} : Finset (Fin (m + 3))) {v₂, vm1} by
        fin_cases i <;> fin_cases j <;>
          first | exact (hij rfl).elim | exact h12 | exact h12.symm
      simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
      rintro y (rfl | rfl) (h | h)
      all_goals
        have h := hval_eq _ _ h
        simp at h
      omega
    have hlen2 {a b : Fin (m + 3)} (hxa : (cycleGraph (m + 3))ᶜ.Adj x a)
        (hab : (cycleGraph (m + 3))ᶜ.Adj a b) (hxb : x ≠ b)
        (hnadj : ¬ (cycleGraph (m + 3))ᶜ.Adj x b) :
        ∃ p : (cycleGraph (m + 3))ᶜ.Walk x b, p.IsGeodesic ∧ a ∈ p.support := by
      let p : (cycleGraph (m + 3))ᶜ.Walk x b := .cons hxa (.cons hab .nil)
      have hed : (cycleGraph (m + 3))ᶜ.edist x b = 2 := by
        apply le_antisymm (Walk.edist_le p)
        by_contra! hlt
        rcases edist_le_one_iff_adj_or_eq.mp (Order.le_of_lt_add_one hlt) with hadj | rfl
        · exact hnadj hadj
        · exact hxb rfl
      exact ⟨p, (Walk.isGeodesic_iff_edist p).mpr hed.symm, by simp [p]⟩
    have hchain : ∀ i : Fin 2, IsGeodesicChain (cycleGraph (m + 3))ᶜ x
        (B i : Set (Fin (m + 3))) := by
      intro i; fin_cases i
      · have hx_vm2 : (cycleGraph (m + 3))ᶜ.Adj x vm2 := by
          simpa [vm2] using compl_cycleGraph_adj_of_offset hn x
            (by omega : 0 < m + 3) (by omega : m + 1 < m + 3) (by omega) (by omega)
        have hvm2_v1 : (cycleGraph (m + 3))ᶜ.Adj vm2 v₁ :=
          (compl_cycleGraph_adj_of_offset hn x
            (by omega : 1 < m + 3) (by omega : m + 1 < m + 3) (by omega) (by omega)).symm
        have hxv1 : x ≠ v₁ := fun h ↦ by
          have := congrArg Fin.val (congrArg (· - x) h); simp [v₁] at this
        have hnadj_v1 : ¬ (cycleGraph (m + 3))ᶜ.Adj x v₁ := by
          rw [compl_adj, not_and, Classical.not_not]
          intro _
          refine cycleGraph_adj'.mpr (Or.inr ?_)
          have hsub : v₁ - x = ⟨1, by omega⟩ := by apply Fin.ext; simp [v₁]
          rw [hsub]
        simpa [B] using isGeodesicChain_pair (hlen2 hx_vm2 hvm2_v1 hxv1 hnadj_v1)
      · have hx_v2 : (cycleGraph (m + 3))ᶜ.Adj x v₂ := by
          simpa [v₂] using compl_cycleGraph_adj_of_offset hn x
            (by omega : 0 < m + 3) (by omega : 2 < m + 3) (by omega) (by omega)
        have hv2_vm1 : (cycleGraph (m + 3))ᶜ.Adj v₂ vm1 :=
          compl_cycleGraph_adj_of_offset hn x
            (by omega : 2 < m + 3) (by omega : m + 2 < m + 3) (by omega) (by omega)
        have hxvm1 : x ≠ vm1 := fun h ↦ by
          have := congrArg Fin.val (congrArg (· - x) h); simp [vm1] at this
        have hnadj_vm1 : ¬ (cycleGraph (m + 3))ᶜ.Adj x vm1 := by
          rw [compl_adj, not_and, Classical.not_not]
          intro _
          refine cycleGraph_adj'.mpr (Or.inl ?_)
          have hsub : x - vm1 = -⟨m + 2, by omega⟩ := by apply Fin.ext; simp [vm1]
          rw [hsub, Fin.val_neg]; simp
        simpa [B] using isGeodesicChain_pair (hlen2 hx_v2 hv2_vm1 hxvm1 hnadj_vm1)
    have hB0_card : (B 0).card = 2 := Finset.card_pair fun h ↦ by
      have := hval_eq _ _ h; simp at this; omega
    have hB1_card : (B 1).card = 2 := Finset.card_pair fun h ↦ by
      have := hval_eq _ _ h; dsimp at this; omega
    have hsum : ∑ i : Fin 2, (B i).card = 4 := by
      simp [Fin.sum_univ_two, hB0_card, hB1_card]
    have hle := vertexPositionNum_le_of_geodesicChains hconn x B hnotMem hdisj hchain
      (by simp [hsum]; omega)
    simp only [Fintype.card_fin, hsum] at hle; omega
  · have hdeg : (cycleGraph (m + 3))ᶜ.degree 0 = m := by
      rw [(cycleGraph (m + 3)).degree_compl 0, cycleGraph_degree_three_le]
      simp only [Fintype.card_fin]; omega
    have hle := (degree_le_vertexPositionNum' (G := (cycleGraph (m + 3))ᶜ) 0).trans
      (vertexPositionNum_le_upperVertexPositionNum _ 0)
    omega

/-- Theorem 2.12, lower-bound tightness on `C_n` (`n ≥ 5`):
`\mathrm{vp}(C_n) + \mathrm{vp}(\overline{C_n}) = n - 1`. -/
theorem upperVertexPositionNum_cycleGraph_add_compl {n : ℕ} (hn : 5 ≤ n) :
    upperVertexPositionNum (cycleGraph n) + upperVertexPositionNum (cycleGraph n)ᶜ = n - 1 := by
  rw [upperVertexPositionNum_cycleGraph hn, upperVertexPositionNum_cycleGraph_compl hn]
  omega

end NordhausGaddum

end Papers.arxiv_2209_00359
