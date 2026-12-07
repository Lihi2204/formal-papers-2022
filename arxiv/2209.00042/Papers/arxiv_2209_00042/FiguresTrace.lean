module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando H. C. Dias, Lucia Williams,
   Brendan Mumey, Alexandru I. Tomescu, "Minimum Flow Decomposition in Graphs with Cycles using
   Integer Linear Programming", arXiv:2209.00042 (v4), https://arxiv.org/abs/2209.00042.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00042.Figures
public import Papers.arxiv_2209_00042.TrailEliminationILP

import Papers.arxiv_2209_00042.WalkDecomposition

/-!
# Figures 2–4: Trail Infeasibility, Path–Cycle Encodings, and Reversed-Edge SCC Witness

Formalizes Figures 2–4 and shared finite-digraph helpers (`sum_finDigraph_out_int`,
`sum_finDigraph_in_int`, `sum_finDigraph_out_nat`, `sum_finDigraph_in_nat`,
`excessAt_finDigraph_val`, `scSubgraph_stronglyConnected_of_closed_walk`,
`tarjanAux_induce_sc_of_trail`, `not_satisfiesTrailElimImp_of_isViolating`) of Dias, Williams,
Mumey, and Tomescu (`arXiv:2209.00042v4`):

1. **Figure 2 (, `fig2Net`)**: 5-vertex flow network admitting a
   2-FDPC and 1-FDW, yet no `k`-FDT for any `k`.
2. **Figure 3**: path (`c = 0`) and cycle (`c_a = 1`) encodings on `fig1Net`
   satisfying `SatisfiesPathCycleElement` (with `+1`-shifted `d`) and the literal sequential
   constraint on the figure's `d` values.
3. **Figure 4 (, `fig4Net`)**: `fig1Net` with `(d, c)` reversed to `(c, d)`,
   balanced `W₁` with violating SCC `{c, d, e}`, and valid `s`–`t` trail `W₂` whose Tarjan
   auxiliary graph on `activeTerminalSet` is strongly connected.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): Figures 2–4.
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section FiniteSubgraphHelpers

/-- Collapses outgoing sum over edge values depending only on endpoints for any `D` matching
boolean adjacency `adj`. -/
theorem sum_finDigraph_out_int {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v : Fin n, D.Adj u v ↔ adj u v = true)
    (val : Fin n → Fin n → ℤ) (u : Fin n) :
    (∑ v : Fin n, ∑ _e : D.AdjHom u v, val u v) =
      ∑ v : Fin n, if adj u v = true then val u v else 0 := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : adj u v = true
  · have hD : D.Adj u v := (hadj u v).mpr h
    have hc : Fintype.card (D.AdjHom u v) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨hD⟩, fun ⟨_⟩ ↦ rfl⟩
    simp [h, hc]
  · have hemp : IsEmpty (D.AdjHom u v) := ⟨fun ⟨e⟩ ↦ h ((hadj u v).mp e)⟩
    simp [h]

/-- Collapses incoming sum over edge values depending only on endpoints for any `D` matching
boolean adjacency `adj`. -/
theorem sum_finDigraph_in_int {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v : Fin n, D.Adj u v ↔ adj u v = true)
    (val : Fin n → Fin n → ℤ) (v : Fin n) :
    (∑ u : Fin n, ∑ _e : D.AdjHom u v, val u v) =
      ∑ u : Fin n, if adj u v = true then val u v else 0 := by
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : adj u v = true
  · have hD : D.Adj u v := (hadj u v).mpr h
    have hc : Fintype.card (D.AdjHom u v) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨hD⟩, fun ⟨_⟩ ↦ rfl⟩
    simp [h, hc]
  · have hemp : IsEmpty (D.AdjHom u v) := ⟨fun ⟨e⟩ ↦ h ((hadj u v).mp e)⟩
    simp [h]

/-- Collapses outgoing `ℕ`-sum over edge values depending only on endpoints for any `D` matching
boolean adjacency `adj`. -/
theorem sum_finDigraph_out_nat {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v : Fin n, D.Adj u v ↔ adj u v = true)
    (val : Fin n → Fin n → ℕ) (u : Fin n) :
    (∑ v : Fin n, ∑ _e : D.AdjHom u v, val u v) =
      ∑ v : Fin n, if adj u v = true then val u v else 0 := by
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases h : adj u v = true
  · have hD : D.Adj u v := (hadj u v).mpr h
    have hc : Fintype.card (D.AdjHom u v) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨hD⟩, fun ⟨_⟩ ↦ rfl⟩
    simp [h, hc]
  · have hemp : IsEmpty (D.AdjHom u v) := ⟨fun ⟨e⟩ ↦ h ((hadj u v).mp e)⟩
    simp [h]

/-- Collapses incoming `ℕ`-sum over edge values depending only on endpoints for any `D` matching
boolean adjacency `adj`. -/
theorem sum_finDigraph_in_nat {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v : Fin n, D.Adj u v ↔ adj u v = true)
    (val : Fin n → Fin n → ℕ) (v : Fin n) :
    (∑ u : Fin n, ∑ _e : D.AdjHom u v, val u v) =
      ∑ u : Fin n, if adj u v = true then val u v else 0 := by
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases h : adj u v = true
  · have hD : D.Adj u v := (hadj u v).mpr h
    have hc : Fintype.card (D.AdjHom u v) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨hD⟩, fun ⟨_⟩ ↦ rfl⟩
    simp [h, hc]
  · have hemp : IsEmpty (D.AdjHom u v) := ⟨fun ⟨e⟩ ↦ h ((hadj u v).mp e)⟩
    simp [h]

/-- Expresses `excessAt` on `D` matching `adj` for endpoint-only values as a decidable sum. -/
theorem excessAt_finDigraph_val {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (adj : Fin n → Fin n → Bool) (hadj : ∀ u v : Fin n, D.Adj u v ↔ adj u v = true)
    (val : Fin n → Fin n → ℤ) (v : Fin n) :
    excessAt (fun ⦃a b : Fin n⦄ (_ : D.AdjHom a b) ↦ val a b) v =
      (∑ u : Fin n, if adj u v = true then val u v else 0) -
        (∑ w : Fin n, if adj v w = true then val v w else 0) := by
  rw [excessAt_def, sum_finDigraph_in_int D adj hadj, sum_finDigraph_out_int D adj hadj]

private lemma induce_edgeSet_reachable_along_walk {V : Type*} (D : Digraph V)
    (edges : Finset (Σ u v : V, D.AdjHom u v)) (verts : Set V)
    {u v : V} (p : ArrowWalk D.AdjHom u v) :
    (∀ a ∈ p.arrows, a ∈ edges) →
    (∀ z ∈ p.vertices, z ∈ verts) →
    ∀ x (hx : x ∈ verts), x ∈ p.vertices → ∀ (hu : u ∈ verts) (hv : v ∈ verts),
      ReflTransGen ((edgeSetDigraph D (edges : Set _)).induce verts).Adj ⟨u, hu⟩ ⟨x, hx⟩ ∧
      ReflTransGen ((edgeSetDigraph D (edges : Set _)).induce verts).Adj ⟨x, hx⟩ ⟨v, hv⟩ := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  induction p with
  | nil =>
    intro _ _ x hx hxp hu _
    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hxp
    subst hxp
    exact ⟨.refl, .refl⟩
  | @cons y z r e ih =>
    intro hE hV x hx hxp hu hv
    change ArrowWalk D.AdjHom u y at r
    change D.AdjHom y z at e
    have hrE : ∀ a ∈ r.arrows, a ∈ edges := fun a ha ↦
      hE a (by rw [ArrowWalk.arrows_cons, List.mem_append]; exact .inl ha)
    have hrV : ∀ z' ∈ r.vertices, z' ∈ verts := fun z' hz' ↦ hV z'
      (by rw [ArrowWalk.vertices_cons, List.concat_eq_append]; exact List.mem_append_left _ hz')
    have hy : y ∈ verts := hrV y (Quiver.Path.end_mem_vertices r)
    have heE : (⟨y, z, e⟩ : Σ a b : V, D.AdjHom a b) ∈ edges :=
      hE _ (by rw [ArrowWalk.arrows_cons, List.mem_append]; exact .inr (by simp))
    have hyz : ((edgeSetDigraph D (edges : Set _)).induce verts).Adj ⟨y, hy⟩ ⟨z, hv⟩ :=
      Digraph.induce_adj.mpr ((edgeSetDigraph_adj D _ y z).mpr ⟨e, Finset.mem_coe.mpr heE⟩)
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hxp
    rcases hxp with hxr | rfl
    · obtain ⟨hux, hxy⟩ := ih hrE hrV x hx hxr hu hy
      exact ⟨hux, hxy.tail hyz⟩
    · obtain ⟨huy, _⟩ := ih hrE hrV y hy (Quiver.Path.end_mem_vertices r) hu hy
      exact ⟨huy.tail hyz, .refl⟩

/-- Proves strong connectivity of an induced edge-set subdigraph from a single closed walk
covering every vertex of `verts` and using only arrows in `edges`. -/
theorem scSubgraph_stronglyConnected_of_closed_walk {V : Type*} (D : Digraph V)
    (verts : Finset V) (edges : Finset (Σ u v : V, D.AdjHom u v))
    {base : V} (hbase : base ∈ verts) (p : ArrowWalk D.AdjHom base base)
    (hp_edges : ∀ a ∈ p.arrows, a ∈ edges)
    (hp_verts_sub : ∀ z ∈ p.vertices, z ∈ verts)
    (hp_verts_cov : ∀ v ∈ verts, v ∈ p.vertices) :
    ((edgeSetDigraph D (edges : Set (Σ u v : V, D.AdjHom u v))).induce
      (verts : Set V)).IsStronglyConnected := by
  intro ⟨a, ha⟩ ⟨b, hb⟩
  have hba := (induce_edgeSet_reachable_along_walk D edges (verts : Set V) p hp_edges
    hp_verts_sub a ha (hp_verts_cov a ha) hbase hbase).2
  have hab := (induce_edgeSet_reachable_along_walk D edges (verts : Set V) p hp_edges
    hp_verts_sub b hb (hp_verts_cov b hb) hbase hbase).1
  exact hba.trans hab

/-- Strong connectivity of `tarjanAuxDigraph` on `activeTerminalSet` for any `s`–`t` trail. -/
theorem tarjanAux_induce_sc_of_trail {V : Type*} [Fintype V]
    (N : FlowNetwork V) (hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v))
    (W : Finset (Σ u v : V, N.digraph.AdjHom u v))
    (p : ArrowWalk N.digraph.AdjHom N.source N.sink) (hp : IsTrail p)
    (hmem : ∀ a, a ∈ p.arrows ↔ a ∈ W) :
    ((tarjanAuxDigraph N.digraph N.source N.sink (W : Set _)).induce
      (activeTerminalSet N.digraph N.source N.sink (W : Set _))).IsStronglyConnected := by
  classical
  have hst := N.source_ne_sink_of_nonempty_edge hedge
  obtain ⟨hbal, hout⟩ := (exists_trail_of_edgeSet_iff N.digraph hst N.isSink_sink W).mp
    ⟨p, hp, hmem⟩
  have hin_s : (edgeSetDigraph N.digraph (W : Set _)).inDegree N.source = 0 :=
    Digraph.isSource_iff_inDegree_eq_zero.mp (N.isSource_source.anti (edgeSetDigraph_le _ _))
  have hs_le : (edgeSetDigraph N.digraph (W : Set _)).outDegree N.source ≤ 1 := by
    have h := (excessAt_edgeSet_indicator N.digraph W N.source).symm.trans (hbal N.source)
    simp [hst] at h; omega
  have hcons : ∀ v : V, v ≠ N.source → v ≠ N.sink →
      (edgeSetDigraph N.digraph (W : Set _)).inDegree v =
        (edgeSetDigraph N.digraph (W : Set _)).outDegree v := by
    intro v hvs hvt
    have h := (excessAt_edgeSet_indicator N.digraph W v).symm.trans (hbal v)
    simp [hvs, hvt] at h; omega
  exact (tarjanAux_isStronglyConnected_iff N.digraph hst N.isSink_sink W hs_le hcons).mpr
    ⟨hbal, hout⟩

/-- Every violating strongly connected subgraph falsifies `SatisfiesTrailElimImp`. -/
theorem not_satisfiesTrailElimImp_of_isViolating {V : Type*} [Fintype V]
    {N : FlowNetwork V} {C : SCSubgraph N.digraph} {x : Assignment N.digraph.AdjHom ℤ}
    (hviol : IsViolatingSCSubgraph N C x) : ¬ SatisfiesTrailElimImp C x := by
  rw [isViolatingSCSubgraph_iff] at hviol
  rw [satisfiesTrailElimImp_iff]
  intro himp
  have hsum_in : ∑ a ∈ C.edges, x a.2.2 = (C.edges.card : ℤ) := by
    calc ∑ a ∈ C.edges, x a.2.2 = ∑ _ ∈ C.edges, (1 : ℤ) :=
          Finset.sum_congr rfl fun a ha ↦ hviol.2.1 a ha
      _ = (C.edges.card : ℤ) := by simp
  have hge := himp hsum_in
  rw [Finset.sum_eq_zero fun a ha ↦ hviol.2.2 a ha] at hge
  omega

/-- Arrow membership in any thin-digraph walk via its endpoint-pair projection. -/
theorem arrow_mem_iff_mem_map_pairs {V : Type*} {D : Digraph V}
    [∀ u v : V, Subsingleton (D.AdjHom u v)] {s t : V} (p : ArrowWalk D.AdjHom s t)
    (a : Σ u v : V, D.AdjHom u v) :
    a ∈ p.arrows ↔ (a.1, a.2.1) ∈ (p.arrows.map fun b ↦ (b.1, b.2.1)) := by
  rw [List.mem_map]
  refine ⟨fun ha ↦ ⟨a, ha, rfl⟩, fun ⟨b, hb, hpair⟩ ↦ ?_⟩
  rcases Prod.mk.inj hpair with ⟨hu, hv⟩
  rcases a with ⟨u₁, v₁, e₁⟩
  rcases b with ⟨u₂, v₂, e₂⟩
  dsimp only at hu hv
  subst hu hv
  rwa [Subsingleton.elim e₁ e₂]

end FiniteSubgraphHelpers

section Figure2

/-- Adjacency matrix of Figure 2: `0=s, 1=a, 2=b, 3=c, 4=t`. -/
@[expose] def fig2Adj (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 3) ||
  (u == 3 && v == 1) || (u == 1 && v == 4)

/-- Flow values of Figure 2. -/
@[expose] def fig2Flow (u v : Fin 5) : ℕ :=
  if u == 0 && v == 1 then 1 else
  if u == 1 && v == 2 then 2 else
  if u == 2 && v == 3 then 2 else
  if u == 3 && v == 1 then 2 else
  if u == 1 && v == 4 then 1 else 0

/-- Spanning-tree parent map for `fig2Net`. -/
@[expose] def fig2Parent : Fin 5 → Fin 5
  | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 1

/-- Flow network of Figure 2: no trail flow decomposition exists. -/
@[expose] def fig2Net : FlowNetwork (Fin 5) :=
  mkFinFlowNetwork fig2Adj 0 4 fig2Parent fig2Flow rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `fig2Net` admits a 2-FDPC: path `[s, a, t]` of weight `1` and cycle `[a, b, c, a]` of
weight `2`. -/
theorem fig2_hasFDPC_2 : HasFDPC fig2Net 2 := by
  let p0 := mkFinWalk fig2Adj (u := 0) (v := 4) [0, 1, 4] (by decide)
  let c1 := mkFinWalk fig2Adj (u := 1) (v := 1) [1, 2, 3, 1] (by decide)
  have hp0 : p0.IsPath := isPath_of_vertices_nodup (by rw [mkFinWalk_vertices]; decide)
  have hc1 : c1.IsCycle := isCycle_of_length_pos_tail_nodup
    (by rw [mkFinWalk_length]; decide) (by rw [mkFinWalk_vertices]; decide)
  let walks : Fin 2 → Σ a b : Fin 5, ArrowWalk (finDigraph fig2Adj).AdjHom a b :=
    ![⟨0, 4, p0⟩, ⟨1, 1, c1⟩]
  let weights : Fin 2 → ℕ := ![1, 2]
  have hsum : (∑ i : Fin 2, walkAssignment (walks i).2.2 (weights i : ℤ)) = fig2Net.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_two]
    simp only [walks, weights, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [walkAssignment_mkFinWalk, walkAssignment_mkFinWalk]
    have he : fig2Adj u v = true := e.down
    rw [show fig2Net.intFlow e = (fig2Flow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨2, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i <;> decide, hsum⟩, fun i ↦ ?_⟩
  rw [show fig2Net.source = 0 from rfl, show fig2Net.sink = 4 from rfl]
  fin_cases i
  · exact .inl ⟨rfl, rfl, hp0⟩
  · exact .inr ⟨rfl, hc1⟩

/-- `fig2Net` admits a 1-FDW: single walk `[s, a, b, c, a, b, c, a, t]` of weight `1`. -/
theorem fig2_hasFDW_1 : HasFDW fig2Net 1 := by
  let w0 := mkFinWalk fig2Adj (u := 0) (v := 4) [0, 1, 2, 3, 1, 2, 3, 1, 4] (by decide)
  let walks : Fin 1 → Σ a b : Fin 5, ArrowWalk (finDigraph fig2Adj).AdjHom a b := ![⟨0, 4, w0⟩]
  let weights : Fin 1 → ℕ := ![1]
  have hsum : (∑ i : Fin 1, walkAssignment (walks i).2.2 (weights i : ℤ)) = fig2Net.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_one]
    simp only [walks, weights, Matrix.cons_val_zero]
    rw [walkAssignment_mkFinWalk]
    have he : fig2Adj u v = true := e.down
    rw [show fig2Net.intFlow e = (fig2Flow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨1, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i; decide, hsum⟩, fun i ↦ ?_⟩
  rw [show fig2Net.source = 0 from rfl, show fig2Net.sink = 4 from rfl]
  fin_cases i; exact ⟨rfl, rfl⟩

/-- `fig2Net` admits no `k`-FDT for any `k : ℕ`. -/
theorem fig2_no_fdt : ∀ k : ℕ, ¬ HasFDT fig2Net k := by
  classical
  rintro k ⟨m, _, D, hD⟩
  have he01 : ∀ i : Fin m,
      walkAssignment (D.walks i).2.2 (1 : ℤ) (⟨rfl⟩ : fig2Net.digraph.AdjHom 0 1) = 1 := by
    intro i
    obtain ⟨hsrc, hdst, _⟩ := hD i
    rw [show fig2Net.source = 0 from rfl] at hsrc
    rw [show fig2Net.sink = 4 from rfl] at hdst
    rcases hwi : D.walks i with ⟨a, b, p⟩
    rw [hwi] at hsrc hdst; dsimp only at hsrc hdst; subst hsrc hdst
    have hsum1 := sum_out_source_walk_eq_one fig2Net (by decide : fig2Net.source ≠ fig2Net.sink) p
    change (∑ v : Fin 5, ∑ e : fig2Net.digraph.AdjHom 0 v, walkAssignment p (1 : ℤ) e) = 1 at hsum1
    have hno_other : ∀ v : Fin 5, v ≠ 1 → fig2Adj 0 v = false := by decide
    have hcollapse : (∑ v : Fin 5, ∑ e : fig2Net.digraph.AdjHom 0 v,
          walkAssignment p (1 : ℤ) e) =
        walkAssignment p (1 : ℤ) (⟨rfl⟩ : fig2Net.digraph.AdjHom 0 1) := by
      rw [Finset.sum_eq_single (1 : Fin 5)]
      · rw [Finset.sum_eq_single ⟨rfl⟩]
        · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v _ hv
        exact Finset.sum_eq_zero fun e _ ↦ by
          have he : fig2Adj 0 v = true := e.down
          have hfalse : fig2Adj 0 v = false := hno_other v hv
          simp [he] at hfalse
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse] at hsum1
    exact hsum1
  have hsum01 := congrFun (congrFun (congrFun D.sum_eq 0) 1) ⟨rfl⟩
  rw [assignment_fin_sum_apply, show fig2Net.intFlow (⟨rfl⟩ : fig2Net.digraph.AdjHom 0 1) = 1
    from rfl] at hsum01
  simp_rw [walkAssignment_natCast, he01, mul_one] at hsum01
  have hm_eq1 : m = 1 := by
    by_contra hm_ne1
    rcases Nat.lt_trichotomy m 1 with hlt | heq | hgt
    · have : m = 0 := by omega
      subst this; simp at hsum01
    · exact hm_ne1 heq
    · let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, hgt⟩
      have hne : i0 ≠ i1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
      have hge2 : (2 : ℤ) ≤ ∑ i : Fin m, (D.weights i : ℤ) := by
        have hsub := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({i0, i1} : Finset (Fin m)))
          (f := fun i : Fin m ↦ (D.weights i : ℤ))
          (fun i _ _ ↦ Int.natCast_nonneg _)
        rw [Finset.sum_pair hne] at hsub
        have hw0 : (1 : ℤ) ≤ D.weights i0 := Int.ofNat_le.mpr (D.weights_pos i0)
        have hw1 : (1 : ℤ) ≤ D.weights i1 := Int.ofNat_le.mpr (D.weights_pos i1)
        omega
      omega
  subst hm_eq1
  rw [Fin.sum_univ_one] at hsum01
  have hw0_eq1 : (D.weights 0 : ℤ) = 1 := hsum01
  have hsum12 := congrFun (congrFun (congrFun D.sum_eq 1) 2) ⟨rfl⟩
  rw [assignment_fin_sum_apply, Fin.sum_univ_one, walkAssignment_natCast, hw0_eq1, one_mul,
    show fig2Net.intFlow (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2) = 2 from rfl] at hsum12
  have hle1 : walkAssignment (D.walks 0).2.2 (1 : ℤ) (⟨rfl⟩ : fig2Net.digraph.AdjHom 1 2) ≤ 1 := by
    rw [walkAssignment_eq_count', one_mul]
    have hc := List.nodup_iff_count_le_one.mp ((isTrail_iff _).mp (hD 0).2.2) ⟨1, 2, ⟨rfl⟩⟩
    omega
  omega

end Figure2

section Figure3

/-- Edge indicator `x` of the Figure 3 left path `[s, b, a, f, t]`. -/
@[expose] def fig3LeftXVal (u v : Fin 8) : ℤ :=
  if (u == 0 && v == 2) || (u == 2 && v == 1) || (u == 1 && v == 6) || (u == 6 && v == 7) then 1
  else 0

/-- Edge assignment for the Figure 3 left path (`fig3LeftXVal`). -/
@[expose] def fig3LeftX : Assignment fig1Net.digraph.AdjHom ℤ := fun ⦃u v⦄ _ ↦ fig3LeftXVal u v

/-- Literal pseudo-distances shown in Figure 3 left (`![s, a, b, c, d, e, f, t]`). -/
@[expose] def fig3LeftD_lit : Fin 8 → ℤ := ![1, 3, 2, 0, 0, 0, 4, 5]

/-- Shifted positive pseudo-distances for Figure 3 left (`1 ≤ d v`). -/
@[expose] def fig3LeftD : Fin 8 → ℤ := ![2, 4, 3, 1, 1, 1, 5, 6]

/-- Figure 3 left (`c = 0`, shifted `d`) satisfies `SatisfiesPathCycleElement` on `fig1Net`. -/
theorem fig3_left_satisfies_pathCycleElement :
    SatisfiesPathCycleElement fig1Net fig3LeftX (fun _ ↦ 0) fig3LeftD := by
  rw [satisfiesPathCycleElement_iff]
  refine ⟨fun u v _ ↦ ?_, fun _ ↦ by simp, fun u ↦ ?_, fun v hvs hvt ↦ ?_,
    fun v ↦ by fin_cases v <;> decide, fun u v e ↦ ?_, ?_⟩
  · have : fig3LeftXVal u v = 0 ∨ fig3LeftXVal u v = 1 := by revert u v; decide
    rcases this with h | h <;> simp [fig3LeftX, h]
  · change (∑ v : Fin 8, ∑ _e : fig1Net.digraph.AdjHom u v, fig3LeftXVal u v) ≤ 1
    rw [sum_finDigraph_out_int fig1Net.digraph fig1Adj (fun _ _ ↦ Iff.rfl)]
    revert u; decide
  · change excessAt (fun ⦃a b : Fin 8⦄ (_ : fig1Net.digraph.AdjHom a b) ↦
      fig3LeftXVal a b) v = 0
    rw [excessAt_finDigraph_val fig1Net.digraph fig1Adj (fun _ _ ↦ Iff.rfl)]
    have hv : v ≠ 0 ∧ v ≠ 7 := ⟨hvs, hvt⟩
    revert v hv; decide
  · have he : fig1Adj u v = true := e.down
    change fig3LeftD v ≥ fig3LeftD u + 1 + ((8 : ℤ) - 1) * (fig3LeftXVal u v - 1 - 0)
    revert u v he; decide
  · change (∑ v : Fin 8, ∑ _e : fig1Net.digraph.AdjHom 0 v, fig3LeftXVal 0 v) +
      (∑ _v : Fin 8, (0 : ℤ)) ≤ 1
    rw [sum_finDigraph_out_int fig1Net.digraph fig1Adj (fun _ _ ↦ Iff.rfl)]
    decide

/-- Figure 3 left literal `d` values satisfy the sequential inequality `\eqref{eq:sequential+cycle}`
on every edge. -/
theorem fig3_left_literal_seq :
    ∀ ⦃u v : Fin 8⦄ (e : fig1Net.digraph.AdjHom u v),
      fig3LeftD_lit v ≥
        fig3LeftD_lit u + 1 + ((Fintype.card (Fin 8) : ℤ) - 1) * (fig3LeftX e - 1 - 0) := by
  intro u v e
  have he : fig1Adj u v = true := e.down
  change fig3LeftD_lit v ≥ fig3LeftD_lit u + 1 + ((8 : ℤ) - 1) * (fig3LeftXVal u v - 1 - 0)
  revert u v he; decide

/-- Edge indicator `x` of the Figure 3 right cycle `[a, d, c, a]`. -/
@[expose] def fig3RightXVal (u v : Fin 8) : ℤ :=
  if (u == 1 && v == 4) || (u == 4 && v == 3) || (u == 3 && v == 1) then 1 else 0

/-- Edge assignment for the Figure 3 right cycle (`fig3RightXVal`). -/
@[expose] def fig3RightX : Assignment fig1Net.digraph.AdjHom ℤ :=
  fun ⦃u v⦄ _ ↦ fig3RightXVal u v

/-- Cycle-start indicator `c` of Figure 3 right (`c_a = 1`, `0` elsewhere). -/
@[expose] def fig3RightC : Fin 8 → ℤ := ![0, 1, 0, 0, 0, 0, 0, 0]

/-- Literal pseudo-distances shown in Figure 3 right (`![s, a, b, c, d, e, f, t]`). -/
@[expose] def fig3RightD_lit : Fin 8 → ℤ := ![0, 1, 0, 3, 2, 0, 0, 0]

/-- Shifted positive pseudo-distances for Figure 3 right (`1 ≤ d v`). -/
@[expose] def fig3RightD : Fin 8 → ℤ := ![1, 2, 1, 4, 3, 1, 1, 1]

/-- Figure 3 right (`c_a = 1`, shifted `d`) satisfies `SatisfiesPathCycleElement` on `fig1Net`. -/
theorem fig3_right_satisfies_pathCycleElement :
    SatisfiesPathCycleElement fig1Net fig3RightX fig3RightC fig3RightD := by
  rw [satisfiesPathCycleElement_iff]
  refine ⟨fun u v _ ↦ ?_, fun v ↦ ?_, fun u ↦ ?_, fun v hvs hvt ↦ ?_,
    fun v ↦ by fin_cases v <;> decide, fun u v e ↦ ?_, ?_⟩
  · have : fig3RightXVal u v = 0 ∨ fig3RightXVal u v = 1 := by revert u v; decide
    rcases this with h | h <;> simp [fig3RightX, h]
  · have : fig3RightC v = 0 ∨ fig3RightC v = 1 := by fin_cases v <;> decide
    rcases this with h | h <;> simp [h]
  · change (∑ v : Fin 8, ∑ _e : fig1Net.digraph.AdjHom u v, fig3RightXVal u v) ≤ 1
    rw [sum_finDigraph_out_int fig1Net.digraph fig1Adj (fun _ _ ↦ Iff.rfl)]
    revert u; decide
  · change excessAt (fun ⦃a b : Fin 8⦄ (_ : fig1Net.digraph.AdjHom a b) ↦
      fig3RightXVal a b) v = 0
    rw [excessAt_finDigraph_val fig1Net.digraph fig1Adj (fun _ _ ↦ Iff.rfl)]
    have hv : v ≠ 0 ∧ v ≠ 7 := ⟨hvs, hvt⟩
    revert v hv; decide
  · have he : fig1Adj u v = true := e.down
    change fig3RightD v ≥
      fig3RightD u + 1 + ((8 : ℤ) - 1) * (fig3RightXVal u v - 1 - fig3RightC v)
    revert u v he; decide
  · change (∑ v : Fin 8, ∑ _e : fig1Net.digraph.AdjHom 0 v, fig3RightXVal 0 v) +
      (∑ v : Fin 8, fig3RightC v) ≤ 1
    rw [sum_finDigraph_out_int fig1Net.digraph fig1Adj (fun _ _ ↦ Iff.rfl)]
    decide

/-- Figure 3 right literal `d` values satisfy the sequential inequality
`\eqref{eq:sequential+cycle}` on every edge. -/
theorem fig3_right_literal_seq :
    ∀ ⦃u v : Fin 8⦄ (e : fig1Net.digraph.AdjHom u v),
      fig3RightD_lit v ≥
        fig3RightD_lit u + 1 +
          ((Fintype.card (Fin 8) : ℤ) - 1) * (fig3RightX e - 1 - fig3RightC v) := by
  intro u v e
  have he : fig1Adj u v = true := e.down
  change fig3RightD_lit v ≥
    fig3RightD_lit u + 1 + ((8 : ℤ) - 1) * (fig3RightXVal u v - 1 - fig3RightC v)
  revert u v he; decide

end Figure3

section Figure4

/-- Adjacency matrix of Figure 4: `fig1Net` with `(d, c)` reversed to
`(c, d)` (`3 → 4`). -/
@[expose] def fig4Adj (u v : Fin 8) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 1) || (u == 0 && v == 1) ||
  (u == 1 && v == 4) || (u == 4 && v == 5) || (u == 5 && v == 3) ||
  (u == 3 && v == 4) || (u == 3 && v == 1) || (u == 1 && v == 6) ||
  (u == 6 && v == 7) || (u == 1 && v == 7)

/-- Conserved flow values for `fig4Adj`. -/
@[expose] def fig4Flow (u v : Fin 8) : ℕ :=
  if u == 0 && v == 2 then 1 else
  if u == 2 && v == 1 then 1 else
  if u == 0 && v == 1 then 1 else
  if u == 1 && v == 4 then 1 else
  if u == 4 && v == 5 then 2 else
  if u == 5 && v == 3 then 2 else
  if u == 3 && v == 4 then 1 else
  if u == 3 && v == 1 then 1 else
  if u == 1 && v == 6 then 1 else
  if u == 6 && v == 7 then 1 else
  if u == 1 && v == 7 then 1 else 0

/-- Spanning-tree parent map for `fig4Net`. -/
@[expose] def fig4Parent : Fin 8 → Fin 8
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 5 | 4 => 1 | 5 => 4 | 6 => 1 | 7 => 1

/-- Flow network of Figure 4. -/
@[expose] def fig4Net : FlowNetwork (Fin 8) :=
  mkFinFlowNetwork fig4Adj 0 7 fig4Parent fig4Flow rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Mask for `W₁` in Figure 4a. -/
@[expose] def fig4W1Mask (u v : Fin 8) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 1) || (u == 1 && v == 6) || (u == 6 && v == 7) ||
  (u == 3 && v == 4) || (u == 4 && v == 5) || (u == 5 && v == 3)

/-- Edge set `W₁` of Figure 4a. -/
def fig4W1 : Finset (Σ u v : Fin 8, fig4Net.digraph.AdjHom u v) :=
  Finset.univ.filter fun a ↦ fig4W1Mask a.1 a.2.1

/-- Violating SCC `{c, d, e}` of `W₁` in Figure 4a. -/
def fig4ViolatingSCC : SCSubgraph fig4Net.digraph where
  verts := {3, 4, 5}
  edges := Finset.univ.filter fun a ↦
    (a.1 == 3 && a.2.1 == 4) || (a.1 == 4 && a.2.1 == 5) || (a.1 == 5 && a.2.1 == 3)
  edges_nonempty := ⟨⟨3, 4, ⟨rfl⟩⟩, by simp⟩
  edges_mem_verts := by
    rintro ⟨u, v, e⟩ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    revert u v h; decide
  stronglyConnected := by
    let p : ArrowWalk fig4Net.digraph.AdjHom 3 3 :=
      mkFinWalk fig4Adj (u := 3) (v := 3) [3, 4, 5, 3] (by decide)
    have hp_pairs : (p.arrows.map fun b ↦ (b.1, b.2.1)) =
        ([3, 4, 5, 3] : List (Fin 8)).zip ([3, 4, 5, 3] : List (Fin 8)).tail :=
      mkFinWalk_map_pairs fig4Adj [3, 4, 5, 3] _
    have hp_verts : p.vertices = [3, 4, 5, 3] := mkFinWalk_vertices fig4Adj [3, 4, 5, 3] _
    refine scSubgraph_stronglyConnected_of_closed_walk fig4Net.digraph {3, 4, 5} _ (by decide) p
      (fun a ha ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rw [arrow_mem_iff_mem_map_pairs, hp_pairs] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases a with ⟨u, v, e⟩
      revert u v ha; decide
    · rw [hp_verts] at hz; revert z hz; decide
    · rw [hp_verts]; revert z hz; decide

/-- `fig4W1` satisfies Lemma 1 condition (1) (unit `s`–`t` excess) while `fig4ViolatingSCC`
violates `ActiveSCCOutEdge` (`IsViolatingSCSubgraph`), so `fig4W1` forms no `s`–`t` trail. -/
theorem fig4_W1_balanced_and_violating :
    (∀ v : Fin 8, excessAt (fun ⦃u w : Fin 8⦄ (e : fig4Net.digraph.AdjHom u w) ↦
      if (⟨u, w, e⟩ : Σ a b : Fin 8, fig4Net.digraph.AdjHom a b) ∈ fig4W1 then (1 : ℤ) else 0)
      v = (if v = fig4Net.source then -1 else 0) + (if v = fig4Net.sink then 1 else 0)) ∧
    IsViolatingSCSubgraph fig4Net fig4ViolatingSCC
      (fun ⦃u w : Fin 8⦄ (e : fig4Net.digraph.AdjHom u w) ↦
        if (⟨u, w, e⟩ : Σ a b : Fin 8, fig4Net.digraph.AdjHom a b) ∈ fig4W1 then (1 : ℤ) else 0) ∧
    ¬ ∃ p : ArrowWalk fig4Net.digraph.AdjHom fig4Net.source fig4Net.sink,
      IsTrail p ∧ ∀ a, a ∈ p.arrows ↔ a ∈ fig4W1 := by
  let x : Assignment fig4Net.digraph.AdjHom ℤ := fun ⦃u w⦄ e ↦
    if (⟨u, w, e⟩ : Σ a b : Fin 8, fig4Net.digraph.AdjHom a b) ∈ fig4W1 then 1 else 0
  have hx_val : ∀ ⦃u w : Fin 8⦄ (e : fig4Net.digraph.AdjHom u w),
      x e = if fig4W1Mask u w = true then (1 : ℤ) else 0 := fun {u w} e ↦ by
    simp [x, fig4W1]
  have hbal : ∀ v : Fin 8, excessAt x v =
      (if v = fig4Net.source then -1 else 0) + (if v = fig4Net.sink then 1 else 0) := by
    intro v
    rw [show fig4Net.source = 0 from rfl, show fig4Net.sink = 7 from rfl]
    have hfun : x = fun ⦃a b : Fin 8⦄ (_ : fig4Net.digraph.AdjHom a b) ↦
        if fig4W1Mask a b = true then (1 : ℤ) else 0 :=
      funext fun _ ↦ funext fun _ ↦ funext fun e ↦ hx_val e
    rw [hfun, excessAt_finDigraph_val fig4Net.digraph fig4Adj (fun _ _ ↦ Iff.rfl)]
    revert v; decide
  have hviol : IsViolatingSCSubgraph fig4Net fig4ViolatingSCC x := by
    rw [isViolatingSCSubgraph_iff]
    refine ⟨by decide, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · rcases a with ⟨u, v, e⟩
      rw [hx_val]
      have ha' : (u == 3 && v == 4 || u == 4 && v == 5 || u == 5 && v == 3) = true := by
        simpa [fig4ViolatingSCC] using ha
      revert u v ha'; decide
    · rw [SCSubgraph.mem_outEdges] at ha
      rcases a with ⟨u, v, e⟩
      rw [hx_val]
      have hadj : fig4Adj u v = true := e.down
      have hu : u ∈ ({3, 4, 5} : Finset (Fin 8)) := ha.1
      have hnot : ¬ (u == 3 && v == 4 || u == 4 && v == 5 || u == 5 && v == 3) = true := by
        intro h
        exact ha.2 (by simpa [fig4ViolatingSCC] using h)
      revert u v hadj hu hnot; decide
  refine ⟨hbal, hviol, fun htr ↦ ?_⟩
  have hmem_p := htr.choose_spec.2
  have himp := satisfiesTrailElimImp_of_trail fig4Net
    (p := htr.choose) (x := x)
    (fun u v e ↦ by
      rw [hx_val]
      by_cases h : fig4W1Mask u v = true <;> simp [h])
    (fun a ↦ by
      rw [hmem_p]
      dsimp only [x]
      split_ifs with h <;> simp [h])
    fig4ViolatingSCC
  exact not_satisfiesTrailElimImp_of_isViolating hviol himp

/-- Trail `W₂ = [s, b, a, d, e, c, a, f, t]` of Figure 4b. -/
def fig4W2Trail : ArrowWalk fig4Net.digraph.AdjHom 0 7 :=
  mkFinWalk fig4Adj (u := 0) (v := 7) [0, 2, 1, 4, 5, 3, 1, 6, 7] (by decide)

/-- Edge set `W₂` of Figure 4b. -/
def fig4W2 : Finset (Σ u v : Fin 8, fig4Net.digraph.AdjHom u v) :=
  Finset.univ.filter fun a ↦ (a.1, a.2.1) ∈ ([0, 2, 1, 4, 5, 3, 1, 6, 7] : List (Fin 8)).zip
    ([0, 2, 1, 4, 5, 3, 1, 6, 7] : List (Fin 8)).tail

/-- `fig4W2Trail` is a valid `s`–`t` trail covering `fig4W2`, and `tarjanAuxDigraph` on
`activeTerminalSet` is strongly connected. -/
theorem fig4_W2_trail_and_tarjan_sc :
    IsTrail fig4W2Trail ∧
    (∀ a, a ∈ fig4W2Trail.arrows ↔ a ∈ fig4W2) ∧
    ((tarjanAuxDigraph fig4Net.digraph 0 7 (fig4W2 : Set _)).induce
      (activeTerminalSet fig4Net.digraph 0 7 (fig4W2 : Set _))).IsStronglyConnected := by
  have hp_pairs : (fig4W2Trail.arrows.map fun a ↦ (a.1, a.2.1)) =
      ([0, 2, 1, 4, 5, 3, 1, 6, 7] : List (Fin 8)).zip
        ([0, 2, 1, 4, 5, 3, 1, 6, 7] : List (Fin 8)).tail :=
    mkFinWalk_map_pairs fig4Adj [0, 2, 1, 4, 5, 3, 1, 6, 7] _
  have htr : IsTrail fig4W2Trail :=
    isTrail_of_nodup_map_pairs fig4W2Trail (by rw [hp_pairs]; decide)
  have hmem : ∀ a, a ∈ fig4W2Trail.arrows ↔ a ∈ fig4W2 := fun a ↦ by
    rw [arrow_mem_iff_mem_map_pairs, hp_pairs]
    simp [fig4W2]
  have hsc := tarjanAux_induce_sc_of_trail fig4Net ⟨⟨0, 2, ⟨rfl⟩⟩⟩ fig4W2 fig4W2Trail htr hmem
  exact ⟨htr, hmem, hsc⟩

end Figure4

end Papers.arxiv_2209_00042
