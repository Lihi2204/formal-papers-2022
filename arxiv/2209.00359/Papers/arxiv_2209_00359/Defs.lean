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

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Vertex Position Sets and Vertex Position Numbers of Graphs

Core definitions and foundational properties for the vertex position problem on simple graphs
(Thankachy, Thomas, Chandran, Tuite, Di Stefano, and Erskine, `arXiv:2209.00359`, Sections 1–2):

1. **$x$-position sets (`IsVertexPositionSet`)**: subsets $S \subseteq V(G)$ such that for every
   $y \in S$, no vertex of $S \setminus \{y\}$ lies on any $x,y$-geodesic in $G$; hereditary
   monotonicity, singletons, neighborhoods, distance layers, exclusion of $x$ in connected graphs,
   and isomorphism invariance.
2. **Vertex position numbers (`vertexPositionNum`, `upperVertexPositionNum`,
   `lowerVertexPositionNum`)**: $p_x(G)$, $\mathrm{vp}(G) = \max_x p_x(G)$, and
   $\mathrm{vp}^-(G) = \min_x p_x(G)$, general bounds $1 \le p_x(G) \le n - 1$ for connected
   graphs of order $n \ge 2$, characterization $\mathrm{vp}(G) = n \iff G$ has an isolated vertex,
   and disconnected component decomposition $p_x(G) = (n - |C|) + p_x(C)$.
3. **General position comparison (`IsGeneralPositionSet`, `generalPositionNum`)**: proof that
   $\mathrm{vp}(G) \ge \mathrm{gp}(G) - 1$.

## Main declarations

- `Papers.arxiv_2209_00359.IsVertexPositionSet`, `Papers.arxiv_2209_00359.vertexPositionNum`,
  `Papers.arxiv_2209_00359.upperVertexPositionNum`,
  `Papers.arxiv_2209_00359.lowerVertexPositionNum`
- `Papers.arxiv_2209_00359.vertexPositionNum_eq_card_compl_add`,
  `Papers.arxiv_2209_00359.upperVertexPositionNum_eq_card_iff`
- `Papers.arxiv_2209_00359.IsGeneralPositionSet`, `Papers.arxiv_2209_00359.generalPositionNum`,
  `Papers.arxiv_2209_00359.generalPositionNum_sub_one_le_upperVertexPositionNum`

## Source correspondence

All labels refer to `main.tex` (`arXiv:2209.00359`):
- `Def: main definition`: `IsVertexPositionSet`, `vertexPositionNum`, `upperVertexPositionNum`,
  `lowerVertexPositionNum`.
- Section 2 text (lines 277–279): `vertexPositionNum_eq_card_compl_add`,
  `vertexPositionNum_le_card_sub_one_of_connected`, `upperVertexPositionNum_eq_card_iff`.
- `lower bound vp vs gp`: `IsGeneralPositionSet`, `generalPositionNum`,
  `generalPositionNum_sub_one_le_upperVertexPositionNum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2209_00359

/-! ### 1. $x$-Position Sets -/

section VertexPositionSet

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A subset `S ⊆ V` is an *`x`-position set* in `G` if for every `y ∈ S`, no vertex of
`S \ {y}` lies on any `x,y`-geodesic in `G`. -/
def IsVertexPositionSet (G : SimpleGraph V) (x : V) (S : Set V) : Prop :=
  ∀ ⦃y : V⦄, y ∈ S → ∀ ⦃p : G.Walk x y⦄, p.IsGeodesic →
    ∀ ⦃z : V⦄, z ∈ p.support → z ∈ S → z = y

/-- Definitional expansion of `IsVertexPositionSet`. -/
lemma isVertexPositionSet_def (G : SimpleGraph V) (x : V) (S : Set V) :
    IsVertexPositionSet G x S =
      ∀ ⦃y : V⦄, y ∈ S → ∀ ⦃p : G.Walk x y⦄, p.IsGeodesic →
        ∀ ⦃z : V⦄, z ∈ p.support → z ∈ S → z = y :=
  rfl

/-- Logical characterization of `IsVertexPositionSet`. -/
@[simp, grind =]
theorem isVertexPositionSet_iff {x : V} {S : Set V} :
    IsVertexPositionSet G x S ↔
      ∀ ⦃y : V⦄, y ∈ S → ∀ ⦃p : G.Walk x y⦄, p.IsGeodesic →
        ∀ ⦃z : V⦄, z ∈ p.support → z ∈ S → z = y :=
  Iff.rfl

/-- Subsets of an `x`-position set remain `x`-position sets. -/
theorem IsVertexPositionSet.mono {x : V} {S T : Set V}
    (hT : IsVertexPositionSet G x T) (hST : S ⊆ T) : IsVertexPositionSet G x S :=
  fun _ hy _ hp _ hz hzS ↦ hT (hST hy) hp hz (hST hzS)

/-- The empty set is an `x`-position set for every vertex `x`. -/
theorem isVertexPositionSet_empty (G : SimpleGraph V) (x : V) :
    IsVertexPositionSet G x ∅ :=
  fun _ hy ↦ hy.elim

/-- Any singleton `{v}` is an `x`-position set. -/
theorem isVertexPositionSet_singleton (G : SimpleGraph V) (x v : V) :
    IsVertexPositionSet G x {v} :=
  fun _ hy _ _ _ _ hzS ↦ by
    rw [Set.mem_singleton_iff] at hy hzS
    exact hzS.trans hy.symm

/-- For every vertex `x`, its open neighborhood `G.neighborSet x` is an `x`-position set. -/
theorem isVertexPositionSet_neighborSet (G : SimpleGraph V) (x : V) :
    IsVertexPositionSet G x (G.neighborSet x) := by
  intro y hy p hp z hz hzN
  rw [mem_neighborSet] at hy hzN
  have hlen : p.length = 1 := hp.trans (G.dist_eq_one_iff_adj.mpr hy)
  cases p with
  | nil => simp at hlen
  | @cons _ w _ hxw q =>
    cases q with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl
      · exact (G.loopless.irrefl _ hzN).elim
      · rfl
    | cons _ _ => simp at hlen

/-- Every distance layer `{v | G.edist x v = t}` around `x` is an `x`-position set. -/
theorem isVertexPositionSet_edist_eq (G : SimpleGraph V) (x : V) (t : ℕ∞) :
    IsVertexPositionSet G x {v : V | G.edist x v = t} := by
  intro y hy p hp z hz hzS
  rw [Set.mem_ofPred_eq] at hy hzS
  by_contra hzy
  obtain ⟨q₁, q₂, hcat⟩ := p.mem_support_iff_exists_append.mp hz
  subst hcat
  have hq₁_geo : q₁.IsGeodesic := hp.of_append_left
  cases q₂ with
  | nil => exact hzy rfl
  | @cons _ w _ hzw q₂' =>
    have hdist_lt : G.dist x z < G.dist x y := by
      rw [← hq₁_geo, ← hp, Walk.length_append, Walk.length_cons]
      omega
    have hr_y : G.Reachable x y := ⟨q₁.append (.cons hzw q₂')⟩
    have hr_z : G.Reachable x z := ⟨q₁⟩
    have hed_lt : G.edist x z < G.edist x y := by
      rw [← hr_z.coe_dist_eq_edist, ← hr_y.coe_dist_eq_edist]
      exact Nat.cast_lt.mpr hdist_lt
    rw [hzS, hy] at hed_lt
    exact lt_irrefl t hed_lt

/-- If `y ∈ S` is reachable from `x` and `y ≠ x`, then `x` cannot belong to an `x`-position set
`S`. -/
theorem IsVertexPositionSet.not_mem_self {x y : V} {S : Set V}
    (hS : IsVertexPositionSet G x S) (hr : G.Reachable x y) (hy : y ∈ S) (hyx : y ≠ x) :
    x ∉ S := by
  intro hxS
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_edist
  exact hyx (hS hy ((Walk.isGeodesic_iff_edist p).mpr hp) p.start_mem_support hxS).symm

/-- Graph isomorphisms preserve `x`-position sets. -/
theorem iso_isVertexPositionSet_iff (e : G ≃g H) (x : V) (S : Set V) :
    IsVertexPositionSet H (e x) (e '' S) ↔ IsVertexPositionSet G x S := by
  refine ⟨fun hH y hy p hp z hz hzS ↦ ?_, fun hG y' hy' p' hp' z' hz' hzS' ↦ ?_⟩
  · have hp' : (p.map e.toHom).IsGeodesic := hp.map_iso e
    have hz' : e z ∈ (p.map e.toHom).support := by
      rw [Walk.support_map]
      exact List.mem_map_of_mem hz
    exact e.injective (hH (Set.mem_image_of_mem e hy) hp' hz' (Set.mem_image_of_mem e hzS))
  · obtain ⟨y, hy, rfl⟩ := hy'
    obtain ⟨z, hz, rfl⟩ := hzS'
    let q : G.Walk x y :=
      (p'.map e.symm.toHom).copy (e.symm_apply_apply x) (e.symm_apply_apply y)
    have hp : q.IsGeodesic := by
      rw [Walk.isGeodesic_iff_edist] at hp' ⊢
      simpa [q, e.symm.edist_eq] using hp'
    have hz_supp : z ∈ q.support := by
      simp only [q, Walk.support_copy, Walk.support_map]
      refine List.mem_map.mpr ⟨e z, hz', e.symm_apply_apply z⟩
    have hzy : z = y := hG hy hp hz_supp hz
    exact congrArg e hzy

end VertexPositionSet

/-! ### 2. Vertex Position Numbers $p_x(G)$, $\mathrm{vp}(G)$, and $\mathrm{vp}^-(G)$ -/

section VertexPositionNumbers

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *`x`-position number* `p_x(G)` of a finite simple graph `G` at vertex `x`, defined as the
maximum cardinality of an `x`-position set in `G`. -/
noncomputable def vertexPositionNum (G : SimpleGraph V) [Fintype V] (x : V) : ℕ :=
  by
    classical
    exact (Finset.univ.powerset.filter fun S : Finset V ↦
      IsVertexPositionSet G x (S : Set V)).sup Finset.card

/-- The *upper vertex position number* (or *vertex position number*) `\mathrm{vp}(G)`, defined as
the maximum of `p_x(G)` over all `x ∈ V(G)`. -/
noncomputable def upperVertexPositionNum (G : SimpleGraph V) [Fintype V] : ℕ :=
  Finset.univ.sup (vertexPositionNum G)

/-- The *minimum vertex position number* `\mathrm{vp}^-(G)`, defined as the minimum of `p_x(G)`
over all `x ∈ V(G)` for a nonempty finite graph `G`. -/
noncomputable def lowerVertexPositionNum (G : SimpleGraph V) [Fintype V] [Nonempty V] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty (vertexPositionNum G)

/-- Every finite `x`-position set has cardinality at most `p_x(G)`. -/
theorem IsVertexPositionSet.card_le_vertexPositionNum [Fintype V] {x : V} {S : Finset V}
    (hS : IsVertexPositionSet G x (S : Set V)) : S.card ≤ vertexPositionNum G x := by
  classical
  unfold vertexPositionNum
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)

/-- Every `x`-position set `S : Set V` in a finite graph has `S.ncard ≤ p_x(G)`. -/
theorem IsVertexPositionSet.ncard_le_vertexPositionNum [Fintype V] {x : V} {S : Set V}
    (hS : IsVertexPositionSet G x S) : S.ncard ≤ vertexPositionNum G x := by
  classical
  have hfin : S.Finite := Set.toFinite S
  have hcard : hfin.toFinset.card = S.ncard := by
    rw [← Set.ncard_coe_finset hfin.toFinset, Set.Finite.coe_toFinset]
  rw [← hcard]
  have hS' : IsVertexPositionSet G x (hfin.toFinset : Set V) := by
    rw [Set.Finite.coe_toFinset]
    exact hS
  exact hS'.card_le_vertexPositionNum

/-- There exists an `x`-position finset achieving `p_x(G)`. -/
theorem exists_finset_isVertexPositionSet_card_eq (G : SimpleGraph V) [Fintype V] (x : V) :
    ∃ S : Finset V, IsVertexPositionSet G x (S : Set V) ∧ S.card = vertexPositionNum G x := by
  classical
  let F := Finset.univ.powerset.filter fun S : Finset V ↦ IsVertexPositionSet G x (S : Set V)
  have hne : F.Nonempty := by
    refine ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩⟩
    simp
  obtain ⟨S, hSF, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hSF).2, hmax.symm⟩

/-- For every vertex `x`, `1 ≤ p_x(G)`. -/
theorem one_le_vertexPositionNum (G : SimpleGraph V) [Fintype V] (x : V) :
    1 ≤ vertexPositionNum G x := by
  have h1 : IsVertexPositionSet G x (({x} : Finset V) : Set V) := by simp
  simpa using h1.card_le_vertexPositionNum

/-- For every vertex `x`, `p_x(G) ≤ |V(G)|`. -/
theorem vertexPositionNum_le_card (G : SimpleGraph V) [Fintype V] (x : V) :
    vertexPositionNum G x ≤ Fintype.card V := by
  obtain ⟨S, _, hcard⟩ := exists_finset_isVertexPositionSet_card_eq G x
  rw [← hcard]
  exact Finset.card_le_univ S

/-- In a connected graph of order `n ≥ 2`, `p_x(G) ≤ n - 1` for every vertex `x`. -/
theorem vertexPositionNum_le_card_sub_one_of_connected [Fintype V] [Nontrivial V]
    (hconn : G.Connected) (x : V) :
    vertexPositionNum G x ≤ Fintype.card V - 1 := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq G x
  by_cases hxS : x ∈ S
  · have hsub : S ⊆ {x} := by
      intro y hy
      rw [Finset.mem_singleton]
      by_contra hyx
      exact hS.not_mem_self (hconn x y) hy hyx hxS
    have hle1 : S.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
    have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    omega
  · have hsub : S ⊆ Finset.univ.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun hyx ↦ hxS (hyx ▸ hy), Finset.mem_univ y⟩
    rw [← hcard]
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-- For every `x`, `p_x(G) ≤ \mathrm{vp}(G)`. -/
theorem vertexPositionNum_le_upperVertexPositionNum (G : SimpleGraph V) [Fintype V] (x : V) :
    vertexPositionNum G x ≤ upperVertexPositionNum G :=
  Finset.le_sup (Finset.mem_univ x)

/-- In a nonempty finite graph, `\mathrm{vp}(G)` is attained at some vertex. -/
theorem exists_vertexPositionNum_eq_upperVertexPositionNum (G : SimpleGraph V) [Fintype V]
    [Nonempty V] :
    ∃ x : V, vertexPositionNum G x = upperVertexPositionNum G := by
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (vertexPositionNum G)
  exact ⟨x, hx.symm⟩

/-- `\mathrm{vp}(G) ≤ |V(G)|`. -/
theorem upperVertexPositionNum_le_card (G : SimpleGraph V) [Fintype V] :
    upperVertexPositionNum G ≤ Fintype.card V :=
  Finset.sup_le fun x _ ↦ vertexPositionNum_le_card G x

/-- In a nonempty finite graph, `\mathrm{vp}(G) = |V(G)|` if and only if `G` has an isolated
vertex. -/
theorem upperVertexPositionNum_eq_card_iff (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    upperVertexPositionNum G = Fintype.card V ↔ ∃ x : V, ∀ y : V, ¬ G.Adj x y := by
  refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_vertexPositionNum_eq_upperVertexPositionNum G
    rw [h] at hx
    obtain ⟨S, hS, hScard⟩ := exists_finset_isVertexPositionSet_card_eq G x
    rw [hx] at hScard
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S hScard
    refine ⟨x, fun y hadj ↦ ?_⟩
    have hyS : y ∈ (S : Set V) := by simp [hSuniv]
    have hxS : x ∈ (S : Set V) := by simp [hSuniv]
    exact (hS.not_mem_self hadj.reachable hyS hadj.ne') hxS
  · apply le_antisymm (upperVertexPositionNum_le_card G)
    have huniv : IsVertexPositionSet G x (Set.univ : Set V) := by
      intro y _ p _ z hz _
      cases p with
      | nil => exact List.mem_singleton.mp hz
      | @cons _ w _ hxw _ => exact (hx w hxw).elim
    have hcard : vertexPositionNum G x = Fintype.card V := by
      apply le_antisymm (vertexPositionNum_le_card G x)
      simpa using (show IsVertexPositionSet G x ((Finset.univ : Finset V) : Set V) by
        simpa using huniv).card_le_vertexPositionNum
    exact hcard ▸ vertexPositionNum_le_upperVertexPositionNum G x

/-- For every `x`, `\mathrm{vp}^-(G) ≤ p_x(G)`. -/
theorem lowerVertexPositionNum_le_vertexPositionNum (G : SimpleGraph V) [Fintype V] [Nonempty V]
    (x : V) :
    lowerVertexPositionNum G ≤ vertexPositionNum G x :=
  Finset.inf'_le _ (Finset.mem_univ x)

/-- `\mathrm{vp}^-(G)` is attained at some vertex. -/
theorem exists_vertexPositionNum_eq_lowerVertexPositionNum (G : SimpleGraph V) [Fintype V]
    [Nonempty V] :
    ∃ x : V, vertexPositionNum G x = lowerVertexPositionNum G := by
  obtain ⟨x, _, hx⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty (vertexPositionNum G)
  exact ⟨x, hx.symm⟩

/-- `1 ≤ \mathrm{vp}^-(G)`. -/
theorem one_le_lowerVertexPositionNum (G : SimpleGraph V) [Fintype V] [Nonempty V] :
    1 ≤ lowerVertexPositionNum G := by
  obtain ⟨x, hx⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G
  rw [← hx]
  exact one_le_vertexPositionNum G x

/-- `\mathrm{vp}^-(G) ≤ \mathrm{vp}(G)`. -/
theorem lowerVertexPositionNum_le_upperVertexPositionNum (G : SimpleGraph V) [Fintype V]
    [Nonempty V] :
    lowerVertexPositionNum G ≤ upperVertexPositionNum G := by
  obtain ⟨x⟩ := ‹Nonempty V›
  exact (lowerVertexPositionNum_le_vertexPositionNum G x).trans
    (vertexPositionNum_le_upperVertexPositionNum G x)

/-- Graph isomorphisms preserve `p_x(G)`. -/
theorem iso_vertexPositionNum_eq [Fintype V] [Fintype W] (e : G ≃g H) (x : V) :
    vertexPositionNum G x = vertexPositionNum H (e x) := by
  classical
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq G x
    have hS' : IsVertexPositionSet H (e x) ((S.map e.toEquiv.toEmbedding : Finset W) : Set W) := by
      rw [Finset.coe_map, Equiv.coe_toEmbedding]
      exact (iso_isVertexPositionSet_iff e x S).mpr hS
    rw [← hcard, ← Finset.card_map e.toEquiv.toEmbedding]
    exact hS'.card_le_vertexPositionNum
  · obtain ⟨T, hT, hcard⟩ := exists_finset_isVertexPositionSet_card_eq H (e x)
    have hT' : IsVertexPositionSet G x
        ((T.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
      have h1 : IsVertexPositionSet G (e.symm (e x))
          ((T.map e.symm.toEquiv.toEmbedding : Finset V) : Set V) := by
        rw [Finset.coe_map, Equiv.coe_toEmbedding]
        exact (iso_isVertexPositionSet_iff e.symm (e x) T).mpr hT
      simpa using h1
    rw [← hcard, ← Finset.card_map e.symm.toEquiv.toEmbedding]
    exact hT'.card_le_vertexPositionNum

/-- Graph isomorphisms preserve `\mathrm{vp}(G)`. -/
theorem iso_upperVertexPositionNum_eq [Fintype V] [Fintype W] (e : G ≃g H) :
    upperVertexPositionNum G = upperVertexPositionNum H := by
  apply le_antisymm
  · refine Finset.sup_le fun x _ ↦ ?_
    rw [iso_vertexPositionNum_eq e x]
    exact vertexPositionNum_le_upperVertexPositionNum H (e x)
  · refine Finset.sup_le fun y _ ↦ ?_
    have hy : y = e (e.symm y) := (e.apply_symm_apply y).symm
    rw [hy, ← iso_vertexPositionNum_eq e (e.symm y)]
    exact vertexPositionNum_le_upperVertexPositionNum G (e.symm y)

/-- Graph isomorphisms preserve `\mathrm{vp}^-(G)`. -/
theorem iso_lowerVertexPositionNum_eq [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (e : G ≃g H) :
    lowerVertexPositionNum G = lowerVertexPositionNum H := by
  obtain ⟨x, hx⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum G
  obtain ⟨y, hy⟩ := exists_vertexPositionNum_eq_lowerVertexPositionNum H
  apply le_antisymm
  · rw [← hy, show y = e (e.symm y) from (e.apply_symm_apply y).symm,
      ← iso_vertexPositionNum_eq e]
    exact lowerVertexPositionNum_le_vertexPositionNum G (e.symm y)
  · rw [← hx, iso_vertexPositionNum_eq e x]
    exact lowerVertexPositionNum_le_vertexPositionNum H (e x)

private lemma length_walk_induce {S : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ w ∈ p.support, w ∈ S) :
    (p.induce S hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ q ih => simp [ih]

private lemma support_walk_induce {S : Set V} {u v : V} (p : G.Walk u v)
    (hp : ∀ w ∈ p.support, w ∈ S) :
    (p.induce S hp).support.map Subtype.val = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ _ => simp

private lemma induce_supp_edist_eq {C : G.ConnectedComponent} (a b : C.supp) :
    (G.induce C.supp).edist a b = G.edist a.1 b.1 := by
  have ha : G.connectedComponentMk a.1 = C := a.2
  have hb : G.connectedComponentMk b.1 = C := b.2
  apply le_antisymm
  · have hreach : G.Reachable a.1 b.1 := ConnectedComponent.exact (ha.trans hb.symm)
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    have hp_all : ∀ v ∈ p.support, v ∈ C.supp := by
      intro v hv
      obtain ⟨q₁, _, hcat⟩ := p.mem_support_iff_exists_append.mp hv
      subst hcat
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound ⟨q₁⟩).symm.trans ha
    let p' : (G.induce C.supp).Walk a b := p.induce C.supp hp_all
    calc
      (G.induce C.supp).edist a b ≤ p'.length := Walk.edist_le p'
      _ = p.length := by exact_mod_cast length_walk_induce p hp_all
      _ = G.edist a.1 b.1 := hp
  · have hreach : G.Reachable a.1 b.1 := ConnectedComponent.exact (ha.trans hb.symm)
    obtain ⟨q⟩ := hreach
    have hq_all : ∀ v ∈ q.support, v ∈ C.supp := by
      intro v hv
      obtain ⟨q₁, _, hcat⟩ := q.mem_support_iff_exists_append.mp hv
      subst hcat
      rw [ConnectedComponent.mem_supp_iff]
      exact (ConnectedComponent.sound ⟨q₁⟩).symm.trans ha
    have hreach' : (G.induce C.supp).Reachable a b := ⟨q.induce C.supp hq_all⟩
    obtain ⟨p', hp'⟩ := hreach'.exists_walk_length_eq_edist
    let p : G.Walk a.1 b.1 := p'.map (Embedding.induce C.supp).toHom
    calc
      G.edist a.1 b.1 ≤ p.length := Walk.edist_le p
      _ = (p'.length : ℕ∞) := congrArg Nat.cast (p'.length_map _)
      _ = (G.induce C.supp).edist a b := hp'

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    by_cases hpa : p a <;> simp [Finset.filter_insert, ha, hpa] <;> omega

/-- Disconnected component decomposition: if `x` lies in connected component `C` of `G`, then
`p_x(G) = (n - |C|) + p_x(C)`. -/
theorem vertexPositionNum_eq_card_compl_add [Fintype V] (C : G.ConnectedComponent)
    [Fintype C.supp] {x : V} (hx : x ∈ C.supp) :
    vertexPositionNum G x =
      (Fintype.card V - Fintype.card C.supp) +
        vertexPositionNum (G.induce C.supp) ⟨x, hx⟩ := by
  classical
  have hcomp_card :
      (Finset.univ.filter (· ∉ C.supp)).card = Fintype.card V - Fintype.card C.supp := by
    have hsum := card_filter_add_card_filter_not (Finset.univ : Finset V) (· ∈ C.supp)
    have h1 : (Finset.univ.filter (· ∈ C.supp)).card = Fintype.card C.supp := by
      simp [Fintype.card_subtype]
    rw [h1, Finset.card_univ] at hsum
    omega
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := exists_finset_isVertexPositionSet_card_eq G x
    let S_in : Finset C.supp := S.subtype (· ∈ C.supp)
    let S_out : Finset V := S.filter (· ∉ C.supp)
    have hpart : S.card = S_out.card + S_in.card := by
      have h1 : S_in.card = (S.filter (· ∈ C.supp)).card := Finset.card_subtype _ S
      rw [h1, add_comm]
      exact (card_filter_add_card_filter_not S (· ∈ C.supp)).symm
    have hout_le : S_out.card ≤ Fintype.card V - Fintype.card C.supp := by
      have hsub : S_out ⊆ Finset.univ.filter (· ∉ C.supp) := fun v hv ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
      exact (Finset.card_le_card hsub).trans hcomp_card.le
    have hin_pos : IsVertexPositionSet (G.induce C.supp) ⟨x, hx⟩ (S_in : Set C.supp) := by
      intro y hy p hp z hz hzS
      have hp_emb : (p.map (Embedding.induce C.supp).toHom).IsGeodesic := by
        rw [Walk.isGeodesic_iff_edist] at hp ⊢
        rw [Walk.length_map]
        change (p.length : ℕ∞) = G.edist x y.1
        rw [← induce_supp_edist_eq ⟨x, hx⟩ y]
        exact hp
      have hyG : y.1 ∈ (S : Set V) := Finset.mem_subtype.mp (Finset.mem_coe.mp hy)
      have hzG : z.1 ∈ (S : Set V) := Finset.mem_subtype.mp (Finset.mem_coe.mp hzS)
      have hz_supp : z.1 ∈ (p.map (Embedding.induce C.supp).toHom).support := by
        rw [Walk.support_map]
        exact List.mem_map_of_mem hz
      exact Subtype.ext (hS hyG hp_emb hz_supp hzG)
    rw [← hcard, hpart]
    exact Nat.add_le_add hout_le hin_pos.card_le_vertexPositionNum
  · obtain ⟨T, hT, hTcard⟩ :=
      exists_finset_isVertexPositionSet_card_eq (G.induce C.supp) ⟨x, hx⟩
    let T_emb : Finset V := T.map ⟨Subtype.val, Subtype.val_injective⟩
    let out : Finset V := Finset.univ.filter (· ∉ C.supp)
    have hdisj : Disjoint out T_emb := by
      rw [Finset.disjoint_left]
      intro v hv_out hv_T
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv_T
      exact (Finset.mem_filter.mp hv_out).2 u.2
    have hpos : IsVertexPositionSet G x ((out ∪ T_emb : Finset V) : Set V) := by
      intro y hy p hp z hz hzS
      rw [Finset.coe_union, Set.mem_union] at hy hzS
      rcases hy with hy_out | hy_T
      · exfalso
        have hy_not : y ∉ C.supp := (Finset.mem_filter.mp (Finset.mem_coe.mp hy_out)).2
        rw [ConnectedComponent.mem_supp_iff] at hx
        have hy_in : y ∈ C.supp := by
          rw [ConnectedComponent.mem_supp_iff]
          exact (ConnectedComponent.sound ⟨p⟩).symm.trans hx
        exact hy_not hy_in
      · obtain ⟨y', hy'T, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy_T)
        rcases hzS with hz_out | hz_T
        · exfalso
          have hz_not : z ∉ C.supp := (Finset.mem_filter.mp (Finset.mem_coe.mp hz_out)).2
          obtain ⟨q₁, _, hcat⟩ := p.mem_support_iff_exists_append.mp hz
          subst hcat
          rw [ConnectedComponent.mem_supp_iff] at hx
          have hz_in : z ∈ C.supp := by
            rw [ConnectedComponent.mem_supp_iff]
            exact (ConnectedComponent.sound ⟨q₁⟩).symm.trans hx
          exact hz_not hz_in
        · obtain ⟨z', hz'T, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz_T)
          have hp_all : ∀ v ∈ p.support, v ∈ C.supp := by
            intro v hv
            obtain ⟨q₁, _, hcat⟩ := p.mem_support_iff_exists_append.mp hv
            subst hcat
            rw [ConnectedComponent.mem_supp_iff] at hx ⊢
            exact (ConnectedComponent.sound ⟨q₁⟩).symm.trans hx
          let p' : (G.induce C.supp).Walk ⟨x, hx⟩ y' := p.induce C.supp hp_all
          have hp'_geo : p'.IsGeodesic := by
            rw [Walk.isGeodesic_iff_edist] at hp ⊢
            rw [length_walk_induce p hp_all, induce_supp_edist_eq ⟨x, hx⟩ y']
            exact hp
          have hz'_supp : z' ∈ p'.support := by
            have hmap_mem : z'.1 ∈ p'.support.map Subtype.val := by
              rw [support_walk_induce p hp_all]
              exact hz
            obtain ⟨w, hw, hw_eq⟩ := List.mem_map.mp hmap_mem
            exact Subtype.ext hw_eq ▸ hw
          exact congrArg Subtype.val (hT hy'T hp'_geo hz'_supp hz'T)
    have hcard_union : (out ∪ T_emb).card =
        (Fintype.card V - Fintype.card C.supp) + vertexPositionNum (G.induce C.supp) ⟨x, hx⟩ := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hTcard, hcomp_card]
    rw [← hcard_union]
    exact hpos.card_le_vertexPositionNum

end VertexPositionNumbers

/-! ### 3. General Position Comparison ($\mathrm{vp}(G) \ge \mathrm{gp}(G) - 1$) -/

section GeneralPosition

variable {V : Type*} {G : SimpleGraph V}

/-- A subset `S ⊆ V` is in *general position* in `G` if for any `u, v ∈ S`, no vertex of
`S \ {u, v}` lies on any `u,v`-geodesic in `G`. -/
def IsGeneralPositionSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ S → v ∈ S → ∀ ⦃p : G.Walk u v⦄, p.IsGeodesic →
    ∀ ⦃z : V⦄, z ∈ p.support → z ∈ S → z = u ∨ z = v

/-- The *general position number* `\mathrm{gp}(G)` of a finite simple graph `G`. -/
noncomputable def generalPositionNum (G : SimpleGraph V) [Fintype V] : ℕ :=
  by
    classical
    exact (Finset.univ.powerset.filter fun S : Finset V ↦
      IsGeneralPositionSet G (S : Set V)).sup Finset.card

/-- Lemma 2.2: For every finite simple graph `G`,
`\mathrm{vp}(G) \ge \mathrm{gp}(G) - 1`. -/
theorem generalPositionNum_sub_one_le_upperVertexPositionNum (G : SimpleGraph V) [Fintype V] :
    generalPositionNum G - 1 ≤ upperVertexPositionNum G := by
  classical
  let F := Finset.univ.powerset.filter fun S : Finset V ↦ IsGeneralPositionSet G (S : Set V)
  by_cases hne : F.Nonempty
  · obtain ⟨S, hSF, hmax⟩ := Finset.exists_mem_eq_sup F hne Finset.card
    have hS : IsGeneralPositionSet G (S : Set V) := (Finset.mem_filter.mp hSF).2
    have hgp : generalPositionNum G = S.card := by
      change F.sup Finset.card = S.card
      exact hmax
    rw [hgp]
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · have hpos : IsVertexPositionSet G x ((S.erase x : Finset V) : Set V) := by
        intro y hy p hp z hz hzS
        rw [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff] at hy hzS
        rcases hS hx hy.1 hp hz hzS.1 with rfl | rfl
        · exact (hzS.2 rfl).elim
        · rfl
      have hcard : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
      rw [← hcard]
      exact hpos.card_le_vertexPositionNum.trans (vertexPositionNum_le_upperVertexPositionNum G x)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hgp : generalPositionNum G = 0 := by
      change F.sup Finset.card = 0
      simp [hne]
    simp [hgp]

end GeneralPosition

end Papers.arxiv_2209_00359
