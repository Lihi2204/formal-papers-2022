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

public import Papers.arxiv_2209_00042.FinDigraph
public import Papers.arxiv_2209_00042.PathCycleILP

import Papers.arxiv_2209_00042.WalkDecomposition

/-!
# Finite Walk Helpers and Figure 1 Running Example

Formalizes computable finite-digraph walk helpers (`mkFinWalk_vertices`, `mkFinWalk_map_pairs`,
`walkAssignment_mkFinWalk`, `walkAssignment_natCast`, `not_hasFDW_one_of_two_out_source`) and the
primary 8-vertex running example from Figure 1 of Dias, Williams, Mumey, and Tomescu
(`arXiv:2209.00042v4`), proving the strict minimum-decomposition separation
`minFDW fig1Net = 2 < minFDT fig1Net = 3 < minFDPC fig1Net = 4`.

## Source correspondence

- `main.tex` (`arXiv:2209.00042v4`): Figure 1.
-/

public section

open Finset Relation TauCeti

namespace Papers.arxiv_2209_00042

section FiniteWalkHelpers

/-- Decides `IsPath` for a concrete `ArrowWalk` from its vertex list nodup. -/
theorem isPath_of_vertices_nodup {V : Type*} {Q : V → V → Type*} {s t : V}
    {p : ArrowWalk Q s t} (h : p.vertices.Nodup) : p.IsPath :=
  (ArrowWalk.isPath_def p).mpr h

/-- Decides `IsCycle` for a concrete closed `ArrowWalk` from positive length and tail nodup. -/
theorem isCycle_of_length_pos_tail_nodup {V : Type*} {Q : V → V → Type*} {a : V}
    {c : ArrowWalk Q a a} (hlen : 0 < c.length) (htail : c.vertices.tail.Nodup) :
    c.IsCycle :=
  (ArrowWalk.isCycle_def c).mpr ⟨hlen, htail⟩

/-- Vertex list of `mkFinWalk adj L h` equals `L`. -/
theorem mkFinWalk_vertices {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ {u v : Fin n} (L : List (Fin n)) (h : isFinWalkVertices adj u v L = true),
      (mkFinWalk adj L h).vertices = L
  | _, _, [], h => Bool.noConfusion h
  | _, _, [x], h => by
    simp only [isFinWalkVertices, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [show mkFinWalk adj [x] h = ArrowWalk.nil x from rfl]
    simp
  | _, _, x :: y :: rest, h => by
    simp only [isFinWalkVertices, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, hxy⟩, hrest⟩
    have ih := mkFinWalk_vertices adj (y :: rest) hrest
    rw [show mkFinWalk adj (x :: y :: rest) h =
      ((ArrowWalk.nil x).cons ⟨hxy⟩).comp (mkFinWalk adj (y :: rest) hrest) from rfl]
    simp only [ArrowWalk.vertices_comp, ih]
    simp

/-- Endpoint-pair list of `(mkFinWalk adj L h).arrows` equals `L.zip L.tail`. -/
theorem mkFinWalk_map_pairs {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ {u v : Fin n} (L : List (Fin n)) (h : isFinWalkVertices adj u v L = true),
      ((mkFinWalk adj L h).arrows.map fun a ↦ (a.1, a.2.1)) = L.zip L.tail
  | _, _, [], h => Bool.noConfusion h
  | _, _, [x], h => by
    simp only [isFinWalkVertices, decide_eq_true_eq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [show mkFinWalk adj [x] h = ArrowWalk.nil x from rfl]
    simp [ArrowWalk.arrows_nil]
  | _, _, x :: y :: rest, h => by
    simp only [isFinWalkVertices, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨rfl, hxy⟩, hrest⟩
    have ih := mkFinWalk_map_pairs adj (y :: rest) hrest
    rw [show mkFinWalk adj (x :: y :: rest) h =
      ((ArrowWalk.nil x).cons ⟨hxy⟩).comp (mkFinWalk adj (y :: rest) hrest) from rfl]
    simp only [ArrowWalk.arrows_comp, ih, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil,
      List.nil_append, List.map_cons, List.singleton_append, List.tail_cons, List.zip_cons_cons]

private lemma arrowWalk_vertices_length {V : Type*} {Q : V → V → Type*} {u : V} :
    ∀ {v : V} (p : ArrowWalk Q u v), p.vertices.length = p.length + 1
  | _, .nil _ => by simp
  | _, .cons q _ => by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.length_append, List.length_singleton,
      arrowWalk_vertices_length q]
    rfl

/-- Length of `mkFinWalk adj L h` equals `L.length - 1`. -/
theorem mkFinWalk_length {n : ℕ} (adj : Fin n → Fin n → Bool) {u v : Fin n}
    (L : List (Fin n)) (h : isFinWalkVertices adj u v L = true) :
    (mkFinWalk adj L h).length = L.length - 1 := by
  have hv := congrArg List.length (mkFinWalk_vertices adj L h)
  have hl := arrowWalk_vertices_length (mkFinWalk adj L h)
  omega

/-- Every `ArrowWalk.arrows` count on a thin digraph equals the `(u, v)` endpoint-pair count. -/
theorem count_arrows_eq_count_map_pairs {V : Type*} [DecidableEq V] {D : Digraph V}
    [∀ u v : V, Subsingleton (D.AdjHom u v)] [DecidableEq (Σ u v : V, D.AdjHom u v)]
    {s t : V} (p : ArrowWalk D.AdjHom s t) {u v : V} (e : D.AdjHom u v) :
    p.arrows.count ⟨u, v, e⟩ = (p.arrows.map fun a ↦ (a.1, a.2.1)).count (u, v) := by
  refine (List.count_map_of_injective p.arrows (fun a ↦ (a.1, a.2.1)) ?_ ⟨u, v, e⟩).symm
  rintro ⟨u₁, v₁, e₁⟩ ⟨u₂, v₂, e₂⟩ h
  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
  simp [Subsingleton.elim e₁ e₂]

/-- `IsTrail` holds whenever the `(u, v)` endpoint-pair projection of `p.arrows` has no
duplicates. -/
theorem isTrail_of_nodup_map_pairs {V : Type*} {D : Digraph V} {s t : V}
    (p : ArrowWalk D.AdjHom s t) (h : (p.arrows.map fun a ↦ (a.1, a.2.1)).Nodup) :
    IsTrail p :=
  (isTrail_iff p).mpr (List.Nodup.of_map (fun a ↦ (a.1, a.2.1)) h)

/-- Expresses `walkAssignment` on a `finDigraph` walk via the pair-list count. -/
theorem walkAssignment_finDigraph_eq {n : ℕ} (adj : Fin n → Fin n → Bool) {s t : Fin n}
    (p : ArrowWalk (finDigraph adj).AdjHom s t) (w : ℤ) {u v : Fin n}
    (e : (finDigraph adj).AdjHom u v) :
    walkAssignment p w e = w * ((p.arrows.map fun a ↦ (a.1, a.2.1)).count (u, v) : ℤ) := by
  classical
  have hsub : ∀ a b : Fin n, Subsingleton ((finDigraph adj).AdjHom a b) :=
    fun _ _ ↦ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  rw [walkAssignment_eq_count', count_arrows_eq_count_map_pairs p e]

/-- Expresses `walkAssignment` of `mkFinWalk adj L h` purely in terms of `L.zip L.tail`. -/
theorem walkAssignment_mkFinWalk {n : ℕ} (adj : Fin n → Fin n → Bool) {s t : Fin n}
    (L : List (Fin n)) (h : isFinWalkVertices adj s t L = true) (w : ℤ) {u v : Fin n}
    (e : (finDigraph adj).AdjHom u v) :
    walkAssignment (mkFinWalk adj L h) w e = w * ((L.zip L.tail).count (u, v) : ℤ) := by
  rw [walkAssignment_finDigraph_eq, mkFinWalk_map_pairs]

/-- Factors a natural-number weight `(w : ℤ)` out of `walkAssignment p (w : ℤ) e`. -/
theorem walkAssignment_natCast {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : ArrowWalk Q s t) (w : ℕ) {u v : V} (e : Q u v) :
    walkAssignment p (w : ℤ) e = (w : ℤ) * walkAssignment p (1 : ℤ) e := by
  rw [walkAssignment_apply, walkAssignment_apply, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_comm]

/-- Every `s`–`t` walk in a flow network with `s ≠ t` traverses total weight `1` out of `s`. -/
theorem sum_out_source_walk_eq_one {V : Type*} [Fintype V] (N : FlowNetwork V)
    (hst : N.source ≠ N.sink) (w : ArrowWalk N.digraph.AdjHom N.source N.sink) :
    (∑ v : V, ∑ e : N.digraph.AdjHom N.source v, walkAssignment w (1 : ℤ) e) = 1 := by
  classical
  have hexc := excessAt_walkAssignment w (1 : ℤ) N.source
  have hin : (∑ u : V, ∑ e : N.digraph.AdjHom u N.source, walkAssignment w (1 : ℤ) e) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun e _ ↦
      absurd e.down (N.isSource_source u)
  rw [excessAt_def, hin, zero_sub] at hexc
  simp only [hst, ↓reduceIte] at hexc
  omega

/-- For distinct `v₁ ≠ v₂`, an `s`–`t` walk (`s ≠ t`) uses at most `1` total across edges `(s, v₁)`
and `(s, v₂)`. -/
theorem walkAssignment_one_source_add_le {V : Type*} [Fintype V]
    (N : FlowNetwork V) (hst : N.source ≠ N.sink)
    (w : ArrowWalk N.digraph.AdjHom N.source N.sink) {v₁ v₂ : V} (hne : v₁ ≠ v₂)
    (e₁ : N.digraph.AdjHom N.source v₁) (e₂ : N.digraph.AdjHom N.source v₂) :
    walkAssignment w (1 : ℤ) e₁ + walkAssignment w (1 : ℤ) e₂ ≤ 1 := by
  classical
  have hs1 := sum_out_source_walk_eq_one N hst w
  have hp : ∑ v ∈ ({v₁, v₂} : Finset V), ∑ e : N.digraph.AdjHom N.source v,
      walkAssignment w (1 : ℤ) e ≤
      ∑ v : V, ∑ e : N.digraph.AdjHom N.source v, walkAssignment w (1 : ℤ) e :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦
      Finset.sum_nonneg fun e _ ↦ (walkAssignment_nonneg w (by omega : (0 : ℤ) ≤ 1)) _ _ e
  rw [Finset.sum_pair hne] at hp
  have hs₁ : walkAssignment w (1 : ℤ) e₁ ≤
      ∑ e : N.digraph.AdjHom N.source v₁, walkAssignment w (1 : ℤ) e :=
    Finset.single_le_sum
      (fun e _ ↦ (walkAssignment_nonneg w (by omega : (0 : ℤ) ≤ 1)) _ _ e) (Finset.mem_univ e₁)
  have hs₂ : walkAssignment w (1 : ℤ) e₂ ≤
      ∑ e : N.digraph.AdjHom N.source v₂, walkAssignment w (1 : ℤ) e :=
    Finset.single_le_sum
      (fun e _ ↦ (walkAssignment_nonneg w (by omega : (0 : ℤ) ≤ 1)) _ _ e) (Finset.mem_univ e₂)
  omega

/-- A flow network whose source has at least two distinct outgoing targets admits no `1`-FDW. -/
theorem not_hasFDW_one_of_two_out_source {V : Type*} [Fintype V] (N : FlowNetwork V)
    {v₁ v₂ : V} (hne : v₁ ≠ v₂) (e₁ : N.digraph.AdjHom N.source v₁)
    (e₂ : N.digraph.AdjHom N.source v₂) : ¬ HasFDW N 1 := by
  classical
  rintro ⟨m, hm1, D, hD⟩
  have hedge : Nonempty (Σ u v : V, N.digraph.AdjHom u v) := ⟨⟨N.source, v₁, e₁⟩⟩
  have hst := N.source_ne_sink_of_nonempty_edge hedge
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl
  · have hsum := congrFun (congrFun (congrFun D.sum_eq N.source) v₁) e₁
    rw [assignment_fin_sum_apply, Fin.sum_univ_zero, N.intFlow_apply] at hsum
    have hpos := N.flow_pos e₁
    omega
  · obtain ⟨hsrc, hdst⟩ := hD 0
    rcases hw0 : D.walks 0 with ⟨a₀, b₀, p₀⟩
    rw [hw0] at hsrc hdst
    dsimp only at hsrc hdst
    subst hsrc hdst
    have hadd := walkAssignment_one_source_add_le N hst p₀ hne e₁ e₂
    have he1 := congrFun (congrFun (congrFun D.sum_eq N.source) v₁) e₁
    have he2 := congrFun (congrFun (congrFun D.sum_eq N.source) v₂) e₂
    rw [assignment_fin_sum_apply, Finset.univ_unique, Finset.sum_singleton,
      Fin.default_eq_zero, hw0] at he1 he2
    dsimp only at he1 he2
    rw [walkAssignment_natCast, N.intFlow_apply] at he1 he2
    have hnn1 : (0 : ℤ) ≤ walkAssignment p₀ (1 : ℤ) e₁ :=
      (walkAssignment_nonneg p₀ (by omega : (0 : ℤ) ≤ 1)) _ _ e₁
    have hnn2 : (0 : ℤ) ≤ walkAssignment p₀ (1 : ℤ) e₂ :=
      (walkAssignment_nonneg p₀ (by omega : (0 : ℤ) ≤ 1)) _ _ e₂
    have hf1 : (0 : ℤ) < (N.flow e₁ : ℤ) := Int.natCast_pos.mpr (N.flow_pos e₁)
    have hf2 : (0 : ℤ) < (N.flow e₂ : ℤ) := Int.natCast_pos.mpr (N.flow_pos e₂)
    have hzero : walkAssignment p₀ (1 : ℤ) e₁ = 0 ∨ walkAssignment p₀ (1 : ℤ) e₂ = 0 := by omega
    rcases hzero with h | h
    · rw [h, mul_zero] at he1; omega
    · rw [h, mul_zero] at he2; omega

/-- Any edge of a `FlowNetwork` must appear in `arrows` of at least one decomposition walk. -/
theorem exists_walk_covering_edge {V : Type*} [Fintype V] (N : FlowNetwork V)
    {m : ℕ} (D : FlowDecomposition N m) {u v : V} (e : N.digraph.AdjHom u v) :
    ∃ i : Fin m, (⟨u, v, e⟩ : Σ a b : V, N.digraph.AdjHom a b) ∈ (D.walks i).2.2.arrows := by
  classical
  have hsum := congrFun (congrFun (congrFun D.sum_eq u) v) e
  rw [assignment_fin_sum_apply, N.intFlow_apply] at hsum
  have hf : 0 < (N.flow e : ℤ) := N.intFlow_pos e
  have hex : ∃ i : Fin m, walkAssignment (D.walks i).2.2 (D.weights i : ℤ) e ≠ 0 := by
    by_contra hno
    push Not at hno
    rw [Finset.sum_eq_zero fun i _ ↦ hno i] at hsum
    omega
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  rw [walkAssignment_eq_count'] at hi
  rw [← List.count_pos_iff]
  by_contra h0
  have hc0 : (D.walks i).2.2.arrows.count ⟨u, v, e⟩ = 0 := by omega
  simp [hc0] at hi

/-- In a `k`-FDPC, any decomposition element covering an edge out of `N.source` must be an
`s`–`t` path (cycles cannot contain `N.source`). -/
theorem walk_isPath_of_mem_source_edge_fdpc {V : Type*} [Fintype V] (N : FlowNetwork V)
    {m : ℕ} (D : FlowDecomposition N m)
    (hD : ∀ i : Fin m, match D.walks i with
      | ⟨a, b, w⟩ =>
        (a = N.source ∧ b = N.sink ∧ w.IsPath) ∨ (∃ h : a = b, (h ▸ w).IsCycle))
    {i : Fin m} {v : V} {e : N.digraph.AdjHom N.source v}
    (hmem : (⟨N.source, v, e⟩ : Σ a b : V, N.digraph.AdjHom a b) ∈ (D.walks i).2.2.arrows) :
    (D.walks i).1 = N.source ∧ (D.walks i).2.1 = N.sink := by
  rcases hDi : D.walks i with ⟨a, b, w⟩
  have hkind := hD i
  rw [hDi] at hkind hmem
  rcases hkind with ⟨rfl, rfl, _⟩ | ⟨rfl, _⟩
  · exact ⟨rfl, rfl⟩
  · exfalso
    have hsrc_mem : N.source ∈ w.vertices := ArrowWalk.source_mem_vertices_of_mem_arrows w hmem
    have htail : N.source ∈ w.vertices.tail := by
      cases w with
      | nil => simp at hmem
      | @cons u _ q e' =>
        change ArrowWalk N.digraph.AdjHom a u at q
        have hhead : q.vertices.head? = some a :=
          @Quiver.Path.vertices_head? V ⟨N.digraph.AdjHom⟩ a u q
        have hq_eq : q.vertices = a :: q.vertices.tail := List.eq_cons_of_mem_head? hhead
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, hq_eq, List.cons_append,
          List.tail_cons]
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, hq_eq, List.cons_append,
          List.mem_cons] at hsrc_mem
        rcases hsrc_mem with rfl | h'
        · exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact h'
    rw [← ArrowWalk.map_target_arrows, List.mem_map] at htail
    obtain ⟨⟨x, y, exy⟩, _, hy⟩ := htail
    dsimp only at hy
    subst hy
    exact N.isSource_source x exy.down

end FiniteWalkHelpers

section Figure1

/-- Adjacency matrix of the Figure 1 flow network. -/
@[expose] def fig1Adj (u v : Fin 8) : Bool :=
  (u == 0 && v == 2) || (u == 2 && v == 1) || (u == 0 && v == 1) ||
  (u == 1 && v == 4) || (u == 4 && v == 5) || (u == 5 && v == 3) ||
  (u == 4 && v == 3) || (u == 3 && v == 1) || (u == 1 && v == 6) ||
  (u == 6 && v == 7) || (u == 1 && v == 7)

/-- Flow values of the Figure 1 flow network. -/
@[expose] def fig1Flow (u v : Fin 8) : ℕ :=
  if u == 0 && v == 2 then 2 else
  if u == 2 && v == 1 then 2 else
  if u == 0 && v == 1 then 1 else
  if u == 1 && v == 4 then 2 else
  if u == 4 && v == 5 then 1 else
  if u == 5 && v == 3 then 1 else
  if u == 4 && v == 3 then 1 else
  if u == 3 && v == 1 then 2 else
  if u == 1 && v == 6 then 2 else
  if u == 6 && v == 7 then 2 else
  if u == 1 && v == 7 then 1 else 0

/-- Spanning-tree parent map for `fig1Net`. -/
@[expose] def fig1Parent : Fin 8 → Fin 8
  | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 4 | 4 => 1 | 5 => 4 | 6 => 1 | 7 => 1

/-- Flow network of Figure 1: vertices `{s=0, a=1, b=2, c=3, d=4, e=5, f=6,
t=7}` and 11 directed edges with positive integer flows. -/
@[expose] def fig1Net : FlowNetwork (Fin 8) :=
  mkFinFlowNetwork fig1Adj 0 7 fig1Parent fig1Flow rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Witness of a 4-FDPC on `fig1Net` (, weights `(2, 1, 1, 1)`). -/
theorem fig1_hasFDPC_4 : HasFDPC fig1Net 4 := by
  let p0 := mkFinWalk fig1Adj (u := 0) (v := 7) [0, 2, 1, 6, 7] (by decide)
  let p1 := mkFinWalk fig1Adj (u := 0) (v := 7) [0, 1, 7] (by decide)
  let c2 := mkFinWalk fig1Adj (u := 1) (v := 1) [1, 4, 5, 3, 1] (by decide)
  let c3 := mkFinWalk fig1Adj (u := 1) (v := 1) [1, 4, 3, 1] (by decide)
  have hp0 : p0.IsPath := isPath_of_vertices_nodup (by rw [mkFinWalk_vertices]; decide)
  have hp1 : p1.IsPath := isPath_of_vertices_nodup (by rw [mkFinWalk_vertices]; decide)
  have hc2 : c2.IsCycle := isCycle_of_length_pos_tail_nodup
    (by rw [mkFinWalk_length]; decide) (by rw [mkFinWalk_vertices]; decide)
  have hc3 : c3.IsCycle := isCycle_of_length_pos_tail_nodup
    (by rw [mkFinWalk_length]; decide) (by rw [mkFinWalk_vertices]; decide)
  let walks : Fin 4 → Σ a b : Fin 8, ArrowWalk (finDigraph fig1Adj).AdjHom a b :=
    ![⟨0, 7, p0⟩, ⟨0, 7, p1⟩, ⟨1, 1, c2⟩, ⟨1, 1, c3⟩]
  let weights : Fin 4 → ℕ := ![2, 1, 1, 1]
  have hsum : (∑ i : Fin 4, walkAssignment (walks i).2.2 (weights i : ℤ)) = fig1Net.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_four]
    simp only [walks, weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [walkAssignment_mkFinWalk, walkAssignment_mkFinWalk,
      walkAssignment_mkFinWalk, walkAssignment_mkFinWalk]
    have he : fig1Adj u v = true := e.down
    rw [show fig1Net.intFlow e = (fig1Flow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨4, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i <;> decide, hsum⟩, fun i ↦ ?_⟩
  rw [show fig1Net.source = 0 from rfl, show fig1Net.sink = 7 from rfl]
  fin_cases i
  · exact .inl ⟨rfl, rfl, hp0⟩
  · exact .inl ⟨rfl, rfl, hp1⟩
  · exact .inr ⟨rfl, hc2⟩
  · exact .inr ⟨rfl, hc3⟩

/-- Witness of a 3-FDT on `fig1Net` (, weights `(1, 1, 1)`). -/
theorem fig1_hasFDT_3 : HasFDT fig1Net 3 := by
  let t0 := mkFinWalk fig1Adj (u := 0) (v := 7) [0, 2, 1, 4, 3, 1, 6, 7] (by decide)
  let t1 := mkFinWalk fig1Adj (u := 0) (v := 7) [0, 1, 4, 5, 3, 1, 7] (by decide)
  let t2 := mkFinWalk fig1Adj (u := 0) (v := 7) [0, 2, 1, 6, 7] (by decide)
  have ht0 : IsTrail t0 := isTrail_of_nodup_map_pairs t0 (by rw [mkFinWalk_map_pairs]; decide)
  have ht1 : IsTrail t1 := isTrail_of_nodup_map_pairs t1 (by rw [mkFinWalk_map_pairs]; decide)
  have ht2 : IsTrail t2 := isTrail_of_nodup_map_pairs t2 (by rw [mkFinWalk_map_pairs]; decide)
  let walks : Fin 3 → Σ a b : Fin 8, ArrowWalk (finDigraph fig1Adj).AdjHom a b :=
    ![⟨0, 7, t0⟩, ⟨0, 7, t1⟩, ⟨0, 7, t2⟩]
  let weights : Fin 3 → ℕ := ![1, 1, 1]
  have hsum : (∑ i : Fin 3, walkAssignment (walks i).2.2 (weights i : ℤ)) = fig1Net.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_three]
    simp only [walks, weights, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [walkAssignment_mkFinWalk, walkAssignment_mkFinWalk, walkAssignment_mkFinWalk]
    have he : fig1Adj u v = true := e.down
    rw [show fig1Net.intFlow e = (fig1Flow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨3, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i <;> decide, hsum⟩, fun i ↦ ?_⟩
  rw [show fig1Net.source = 0 from rfl, show fig1Net.sink = 7 from rfl]
  fin_cases i
  · exact ⟨rfl, rfl, ht0⟩
  · exact ⟨rfl, rfl, ht1⟩
  · exact ⟨rfl, rfl, ht2⟩

/-- Witness of a 2-FDW on `fig1Net` (, weights `(2, 1)`). -/
theorem fig1_hasFDW_2 : HasFDW fig1Net 2 := by
  let w0 := mkFinWalk fig1Adj (u := 0) (v := 7) [0, 2, 1, 6, 7] (by decide)
  let w1 := mkFinWalk fig1Adj (u := 0) (v := 7) [0, 1, 4, 5, 3, 1, 4, 3, 1, 7] (by decide)
  let walks : Fin 2 → Σ a b : Fin 8, ArrowWalk (finDigraph fig1Adj).AdjHom a b :=
    ![⟨0, 7, w0⟩, ⟨0, 7, w1⟩]
  let weights : Fin 2 → ℕ := ![2, 1]
  have hsum : (∑ i : Fin 2, walkAssignment (walks i).2.2 (weights i : ℤ)) = fig1Net.intFlow := by
    ext u v e
    rw [assignment_fin_sum_apply, Fin.sum_univ_two]
    simp only [walks, weights, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [walkAssignment_mkFinWalk, walkAssignment_mkFinWalk]
    have he : fig1Adj u v = true := e.down
    rw [show fig1Net.intFlow e = (fig1Flow u v : ℤ) from rfl]
    revert u v he; decide
  refine ⟨2, le_rfl, ⟨walks, weights, fun i ↦ by fin_cases i <;> decide, hsum⟩, fun i ↦ ?_⟩
  rw [show fig1Net.source = 0 from rfl, show fig1Net.sink = 7 from rfl]
  fin_cases i <;> exact ⟨rfl, rfl⟩

/-- `fig1Net` admits no 1-FDW, establishing `minFDW fig1Net = 2`. -/
theorem fig1_not_hasFDW_1 : ¬ HasFDW fig1Net 1 :=
  not_hasFDW_one_of_two_out_source fig1Net (by decide : (1 : Fin 8) ≠ 2) ⟨rfl⟩ ⟨rfl⟩

/-- Minimum `k`-FDW size on `fig1Net` equals `2`. -/
theorem fig1_minFDW_eq_2 : minFDW fig1Net = 2 := by
  refine le_antisymm (minFDW_le fig1_hasFDW_2) ?_
  by_contra hlt
  have hmem : HasFDW fig1Net (minFDW fig1Net) := hasFDW_minFDW ⟨2, fig1_hasFDW_2⟩
  exact fig1_not_hasFDW_1 (hmem.mono (by omega))

private lemma fig1_pred_upper : ∀ x y : Fin 8, fig1Adj x y = true →
    y ∈ ({3, 4, 5} : Finset (Fin 8)) → x = 1 ∨ x ∈ ({3, 4, 5} : Finset (Fin 8)) := by decide

private lemma fig1_succ_upper : ∀ x y : Fin 8, fig1Adj x y = true →
    x ∈ ({3, 4, 5} : Finset (Fin 8)) → y = 1 ∨ y ∈ ({3, 4, 5} : Finset (Fin 8)) := by decide

private lemma fig1_one_mem_of_entry_upper :
    ∀ {u v : Fin 8} (q : ArrowWalk fig1Net.digraph.AdjHom u v),
      u ∉ ({3, 4, 5} : Finset (Fin 8)) → v ∈ ({3, 4, 5} : Finset (Fin 8)) →
      (1 : Fin 8) ∈ q.vertices
  | _, _, .nil _, hu, hv => absurd hu (not_not.mpr hv)
  | _, _, .cons r e, hu, hv => by
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    rcases fig1_pred_upper _ _ e.down hv with rfl | hx
    · exact .inl (@Quiver.Path.end_mem_vertices _ ⟨fig1Net.digraph.AdjHom⟩ _ 1 r)
    · exact .inl (fig1_one_mem_of_entry_upper r hu hx)

private lemma fig1_one_mem_of_exit_upper {u v : Fin 8}
    (q : ArrowWalk fig1Net.digraph.AdjHom u v)
    (hu : u ∈ ({3, 4, 5} : Finset (Fin 8))) (hv : v ∉ ({3, 4, 5} : Finset (Fin 8))) :
    (1 : Fin 8) ∈ q.vertices := by
  induction q with
  | nil => exact absurd hu hv
  | @cons x y r e ih =>
    change ArrowWalk fig1Net.digraph.AdjHom u x at r
    change fig1Net.digraph.AdjHom x y at e
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    by_cases hx : x ∈ ({3, 4, 5} : Finset (Fin 8))
    · rcases fig1_succ_upper x y e.down hx with rfl | hy
      · exact .inr (by simp)
      · exact absurd hy hv
    · exact .inl (ih hx)

private lemma fig1_isPath_not_mem_upper_cyc {p : ArrowWalk fig1Net.digraph.AdjHom 0 7}
    (hp : p.IsPath) :
    (⟨4, 5, ⟨rfl⟩⟩ : Σ u v : Fin 8, fig1Net.digraph.AdjHom u v) ∉ p.arrows ∧
    (⟨4, 3, ⟨rfl⟩⟩ : Σ u v : Fin 8, fig1Net.digraph.AdjHom u v) ∉ p.arrows := by
  have hno : ∀ (v : Fin 8) (e4v : fig1Net.digraph.AdjHom 4 v),
      (⟨4, v, e4v⟩ : Σ a b : Fin 8, fig1Net.digraph.AdjHom a b) ∉ p.arrows := by
    intro v e4v hmem
    obtain ⟨p₁, p₂, hp_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
    have h1_p₁ := fig1_one_mem_of_entry_upper p₁ (by decide) (by decide)
    have h1_p₂ := fig1_one_mem_of_exit_upper (((ArrowWalk.nil 4).cons e4v).comp p₂)
      (by decide) (by decide)
    rw [hp_eq, ArrowWalk.isPath_def, ArrowWalk.vertices_comp, List.nodup_append] at hp
    have hd : p₁.vertices.dropLast ++ [4] = p₁.vertices :=
      @Quiver.Path.dropLast_append_end_eq _ ⟨fig1Net.digraph.AdjHom⟩ 0 4 p₁
    rw [← hd, List.mem_append, List.mem_singleton] at h1_p₁
    exact hp.2.2 1 (h1_p₁.resolve_right (by decide)) 1 h1_p₂ rfl
  exact ⟨hno 5 ⟨rfl⟩, hno 3 ⟨rfl⟩⟩

private lemma fig1_isCycle_not_both_45_43 {a : Fin 8}
    {c : ArrowWalk fig1Net.digraph.AdjHom a a} (hc : c.IsCycle) :
    ¬ ((⟨4, 5, ⟨rfl⟩⟩ : Σ u v : Fin 8, fig1Net.digraph.AdjHom u v) ∈ c.arrows ∧
      (⟨4, 3, ⟨rfl⟩⟩ : Σ u v : Fin 8, fig1Net.digraph.AdjHom u v) ∈ c.arrows) := by
  rintro ⟨h45, h43⟩
  have hc_perm : c.vertices.tail.Perm c.vertices.dropLast := by
    cases c with
    | nil => exact absurd ((ArrowWalk.isCycle_def _).mp hc).1 (by simp)
    | @cons u _ q e =>
      change ArrowWalk fig1Net.digraph.AdjHom a u at q
      have hhead : q.vertices.head? = some a :=
        @Quiver.Path.vertices_head? _ ⟨fig1Net.digraph.AdjHom⟩ a u q
      have hq_eq : q.vertices = a :: q.vertices.tail := List.eq_cons_of_mem_head? hhead
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.dropLast_concat]
      conv_lhs => rw [hq_eq, List.cons_append, List.tail_cons]
      exact (List.perm_append_singleton a q.vertices.tail).trans (by rw [← hq_eq])
  have hcnt : c.vertices.dropLast.count (4 : Fin 8) ≤ 1 :=
    List.nodup_iff_count_le_one.mp (hc_perm.nodup_iff.mp ((ArrowWalk.isCycle_def _).mp hc).2) 4
  have hne : (⟨4, 5, ⟨rfl⟩⟩ : Σ u v : Fin 8, fig1Net.digraph.AdjHom u v) ≠ ⟨4, 3, ⟨rfl⟩⟩ := by
    intro h
    exact absurd (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h).2)).1 (by decide)
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem h45
  have h43_mem : (⟨4, 3, ⟨rfl⟩⟩ : Σ u v : Fin 8, fig1Net.digraph.AdjHom u v) ∈ l₁ ++ l₂ := by
    have := h43; rw [hl, List.mem_append, List.mem_cons] at this
    rcases this with h | h | h
    · exact List.mem_append_left _ h
    · exact absurd h.symm hne
    · exact List.mem_append_right _ h
  have h2 : 2 ≤ (c.arrows.map (fun a ↦ a.1)).count (4 : Fin 8) := by
    rw [hl, List.map_append, List.map_cons, List.count_append, List.count_cons_self]
    have hmem_map : (4 : Fin 8) ∈ (l₁ ++ l₂).map (fun a ↦ a.1) :=
      List.mem_map.mpr ⟨⟨4, 3, ⟨rfl⟩⟩, h43_mem, rfl⟩
    rw [List.map_append] at hmem_map
    have hc_pos : 0 < (l₁.map (fun a ↦ a.1)).count 4 + (l₂.map (fun a ↦ a.1)).count 4 := by
      rw [← List.count_append]
      exact List.count_pos_iff.mpr hmem_map
    omega
  rw [map_fst_arrows_eq_dropLast] at h2
  omega

/-- `fig1Net` admits no 3-FDPC ( is minimum). -/
theorem fig1_not_hasFDPC_3 : ¬ HasFDPC fig1Net 3 := by
  classical
  rintro ⟨m, hm3, D, hD⟩
  obtain ⟨i₁, hi₁_m⟩ := exists_walk_covering_edge fig1Net D (u := 0) (v := 1) ⟨rfl⟩
  obtain ⟨i₂, hi₂_m⟩ := exists_walk_covering_edge fig1Net D (u := 0) (v := 2) ⟨rfl⟩
  obtain ⟨j₁, hj₁_m⟩ := exists_walk_covering_edge fig1Net D (u := 4) (v := 5) ⟨rfl⟩
  obtain ⟨j₂, hj₂_m⟩ := exists_walk_covering_edge fig1Net D (u := 4) (v := 3) ⟨rfl⟩
  have hi₁_st := walk_isPath_of_mem_source_edge_fdpc fig1Net D hD hi₁_m
  have hi₂_st := walk_isPath_of_mem_source_edge_fdpc fig1Net D hD hi₂_m
  have hne12 : i₁ ≠ i₂ := by
    rintro rfl
    rcases hDi : D.walks i₁ with ⟨a, b, w⟩
    have hkind := hD i₁; rw [hDi] at hkind hi₁_m hi₂_m
    rcases hkind with ⟨rfl, rfl, hp⟩ | ⟨rfl, _⟩
    · have h01 : walkAssignment w (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 1) = 1 :=
        walkAssignment_eq_of_mem hp.nodup_arrows 1 hi₁_m
      have h02 : walkAssignment w (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 2) = 1 :=
        walkAssignment_eq_of_mem hp.nodup_arrows 1 hi₂_m
      have hle := walkAssignment_one_source_add_le fig1Net (by decide : (0 : Fin 8) ≠ 7) w
        (by decide : (1 : Fin 8) ≠ 2) ⟨rfl⟩ ⟨rfl⟩
      change walkAssignment w (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 1) +
        walkAssignment w (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 2) ≤ 1 at hle
      omega
    · rw [hDi] at hi₁_st; exact absurd (hi₁_st.1.symm.trans hi₁_st.2) (by decide)
  have hj1_cyc : (D.walks j₁).1 = (D.walks j₁).2.1 := by
    rcases hDj : D.walks j₁ with ⟨a, b, w⟩
    have hkind := hD j₁; rw [hDj] at hkind hj₁_m
    rcases hkind with ⟨rfl, rfl, hp⟩ | ⟨rfl, _⟩
    · exact absurd hj₁_m (fig1_isPath_not_mem_upper_cyc hp).1
    · rfl
  have hj2_cyc : (D.walks j₂).1 = (D.walks j₂).2.1 := by
    rcases hDj : D.walks j₂ with ⟨a, b, w⟩
    have hkind := hD j₂; rw [hDj] at hkind hj₂_m
    rcases hkind with ⟨rfl, rfl, hp⟩ | ⟨rfl, _⟩
    · exact absurd hj₂_m (fig1_isPath_not_mem_upper_cyc hp).2
    · rfl
  have hsrc_ne : (0 : Fin 8) ≠ 7 := by decide
  have hj1_ne_i1 : j₁ ≠ i₁ := by
    rintro rfl; exact hsrc_ne (hi₁_st.1.symm.trans (hj1_cyc.trans hi₁_st.2))
  have hj1_ne_i2 : j₁ ≠ i₂ := by
    rintro rfl; exact hsrc_ne (hi₂_st.1.symm.trans (hj1_cyc.trans hi₂_st.2))
  have hj2_ne_i1 : j₂ ≠ i₁ := by
    rintro rfl; exact hsrc_ne (hi₁_st.1.symm.trans (hj2_cyc.trans hi₁_st.2))
  have hj2_ne_i2 : j₂ ≠ i₂ := by
    rintro rfl; exact hsrc_ne (hi₂_st.1.symm.trans (hj2_cyc.trans hi₂_st.2))
  have hj1_ne_j2 : j₁ ≠ j₂ := by
    rintro rfl
    rcases hDj : D.walks j₁ with ⟨a, b, w⟩
    have hkind := hD j₁; rw [hDj] at hkind hj₁_m hj₂_m
    rcases hkind with ⟨rfl, rfl, hp⟩ | ⟨rfl, hc⟩
    · exact (fig1_isPath_not_mem_upper_cyc hp).1 hj₁_m
    · exact fig1_isCycle_not_both_45_43 hc ⟨hj₁_m, hj₂_m⟩
  have hcard : ({i₁, i₂, j₁, j₂} : Finset (Fin m)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hj1_ne_j2]
    · simp [hj1_ne_i2.symm, hj2_ne_i2.symm]
    · simp [hne12, hj1_ne_i1.symm, hj2_ne_i1.symm]
  have hle := Finset.card_le_univ ({i₁, i₂, j₁, j₂} : Finset (Fin m))
  rw [hcard, Fintype.card_fin] at hle
  omega

/-- Minimum `k`-FDPC size on `fig1Net` equals `4`. -/
theorem fig1_minFDPC_eq_4 : minFDPC fig1Net = 4 := by
  refine le_antisymm (minFDPC_le fig1_hasFDPC_4) ?_
  by_contra hlt
  have hmem : HasFDPC fig1Net (minFDPC fig1Net) := hasFDPC_minFDPC ⟨4, fig1_hasFDPC_4⟩
  exact fig1_not_hasFDPC_3 (hmem.mono (by omega))

/-- `fig1Net` admits no 2-FDT ( is minimum). -/
theorem fig1_not_hasFDT_2 : ¬ HasFDT fig1Net 2 := by
  classical
  rintro ⟨m, hm2, D, hD⟩
  have hm_ne0 : m ≠ 0 := by
    rintro rfl
    have hsum := congrFun (congrFun (congrFun D.sum_eq 0) 1) ⟨rfl⟩
    rw [assignment_fin_sum_apply, Fin.sum_univ_zero, fig1Net.intFlow_apply] at hsum
    have : (fig1Net.flow (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 1) : ℤ) = 1 := rfl
    omega
  have hm_ne1 : m ≠ 1 := by
    rintro rfl
    exact fig1_not_hasFDW_1 (hasFDW_of_hasFDT ⟨1, le_rfl, D, hD⟩)
  have hm_eq2 : m = 2 := by omega
  subst hm_eq2
  have hs_out : ∀ i : Fin 2,
      walkAssignment (D.walks i).2.2 (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 1) +
      walkAssignment (D.walks i).2.2 (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 2) ≤ 1 := by
    intro i
    obtain ⟨hsrc, hdst, _⟩ := hD i
    rcases hwi : D.walks i with ⟨a, b, w⟩
    rw [hwi] at hsrc hdst; dsimp only at hsrc hdst; subst hsrc hdst
    have hle := walkAssignment_one_source_add_le fig1Net (by decide : (0 : Fin 8) ≠ 7) w
      (by decide : (1 : Fin 8) ≠ 2) ⟨rfl⟩ ⟨rfl⟩
    change walkAssignment w (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 1) +
      walkAssignment w (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 2) ≤ 1 at hle
    exact hle
  have hsum_in : ∀ (i : Fin 2) (v : Fin 8), v ≠ 0 → v ≠ 7 →
      (∑ u : Fin 8, ∑ e : fig1Net.digraph.AdjHom u v, walkAssignment (D.walks i).2.2 (1 : ℤ) e) =
      (∑ u : Fin 8, ∑ e : fig1Net.digraph.AdjHom v u,
        walkAssignment (D.walks i).2.2 (1 : ℤ) e) := by
    intro i v hvs hvt
    obtain ⟨hsrc, hdst, _⟩ := hD i
    rcases hwi : D.walks i with ⟨a, b, w⟩
    rw [hwi] at hsrc hdst; dsimp only at hsrc hdst; subst hsrc hdst
    have hvs' : v ≠ fig1Net.source := hvs
    have hvt' : v ≠ fig1Net.sink := hvt
    have hexc := excessAt_walkAssignment w (1 : ℤ) v
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hvt'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hvs'), excessAt_def] at hexc
    dsimp only
    omega
  have hw01 : ∀ u v : Fin 8, ∀ e : fig1Net.digraph.AdjHom u v, ∀ i : Fin 2,
      walkAssignment (D.walks i).2.2 (1 : ℤ) e = 0 ∨
      walkAssignment (D.walks i).2.2 (1 : ℤ) e = 1 := by
    intro u v e i
    rw [walkAssignment_eq_count', one_mul]
    have hle := List.nodup_iff_count_le_one.mp ((isTrail_iff _).mp (hD i).2.2) ⟨u, v, e⟩
    omega
  have h01 := congrFun (congrFun (congrFun D.sum_eq 0) 1) ⟨rfl⟩
  have h02 := congrFun (congrFun (congrFun D.sum_eq 0) 2) ⟨rfl⟩
  have h45 := congrFun (congrFun (congrFun D.sum_eq 4) 5) ⟨rfl⟩
  have h43 := congrFun (congrFun (congrFun D.sum_eq 4) 3) ⟨rfl⟩
  rw [assignment_fin_sum_apply, Fin.sum_univ_two, fig1Net.intFlow_apply]
    at h01 h02 h45 h43
  simp_rw [walkAssignment_natCast] at h01 h02 h45 h43
  have hw_pos0 : (1 : ℤ) ≤ D.weights 0 := Int.ofNat_le.mpr (D.weights_pos 0)
  have hw_pos1 : (1 : ℤ) ≤ D.weights 1 := Int.ofNat_le.mpr (D.weights_pos 1)
  have hf01 : (fig1Net.flow (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 1) : ℤ) = 1 := rfl
  have hf02 : (fig1Net.flow (⟨rfl⟩ : fig1Net.digraph.AdjHom 0 2) : ℤ) = 2 := rfl
  have hf45 : (fig1Net.flow (⟨rfl⟩ : fig1Net.digraph.AdjHom 4 5) : ℤ) = 1 := rfl
  have hf43 : (fig1Net.flow (⟨rfl⟩ : fig1Net.digraph.AdjHom 4 3) : ℤ) = 1 := rfl
  rw [hf01] at h01; rw [hf02] at h02; rw [hf45] at h45; rw [hf43] at h43
  have hs0 := hs_out 0; have hs1 := hs_out 1
  have hcontra : ∀ j : Fin 2, (D.weights j : ℤ) = 1 →
      (∀ u v, ∀ e : fig1Net.digraph.AdjHom u v,
        walkAssignment (D.walks j).2.2 (1 : ℤ) e = 0 ∨
        walkAssignment (D.walks j).2.2 (1 : ℤ) e = 1) →
      walkAssignment (D.walks j).2.2 (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 4 5) = 1 →
      walkAssignment (D.walks j).2.2 (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 4 3) = 1 →
      False := by
    intro j _ h01j hj45 hj43
    have hd_bal := hsum_in j 4 (by decide) (by decide)
    have hno_in4 : ∀ u : Fin 8, u ≠ 1 → fig1Adj u 4 = false := by decide
    have huniq : (∑ u : Fin 8, ∑ e : fig1Net.digraph.AdjHom u 4,
        walkAssignment (D.walks j).2.2 (1 : ℤ) e) =
        walkAssignment (D.walks j).2.2 (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 1 4) := by
      rw [Finset.sum_eq_single (1 : Fin 8)]
      · rw [Finset.sum_eq_single ⟨rfl⟩]
        · intro b _ hb; exact absurd (Subsingleton.elim b ⟨rfl⟩) hb
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu
        exact Finset.sum_eq_zero fun e _ ↦ by
          have he : fig1Adj u 4 = true := e.down
          have hfalse : fig1Adj u 4 = false := hno_in4 u hu
          simp [he] at hfalse
      · intro h; exact absurd (Finset.mem_univ _) h
    have hin_d : (∑ u : Fin 8, ∑ e : fig1Net.digraph.AdjHom u 4,
        walkAssignment (D.walks j).2.2 (1 : ℤ) e) ≤ 1 := by
      rw [huniq]; rcases h01j 1 4 ⟨rfl⟩ with h | h <;> omega
    have hout_d : (2 : ℤ) ≤ ∑ u : Fin 8, ∑ e : fig1Net.digraph.AdjHom 4 u,
        walkAssignment (D.walks j).2.2 (1 : ℤ) e := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({3, 5} : Finset (Fin 8)))
        (f := fun v ↦ ∑ e : fig1Net.digraph.AdjHom 4 v, walkAssignment (D.walks j).2.2 (1 : ℤ) e)
        fun v _ _ ↦ Finset.sum_nonneg fun e _ ↦
          (walkAssignment_nonneg _ (by omega : (0 : ℤ) ≤ 1)) _ _ e
      rw [Finset.sum_pair (by decide : (3 : Fin 8) ≠ 5)] at hsub
      have s3 := Finset.single_le_sum (f := fun e : fig1Net.digraph.AdjHom 4 3 ↦
        walkAssignment (D.walks j).2.2 (1 : ℤ) e)
        (fun e _ ↦ (walkAssignment_nonneg _ (by omega : (0 : ℤ) ≤ 1)) _ _ e) (Finset.mem_univ ⟨rfl⟩)
      have s5 := Finset.single_le_sum (f := fun e : fig1Net.digraph.AdjHom 4 5 ↦
        walkAssignment (D.walks j).2.2 (1 : ℤ) e)
        (fun e _ ↦ (walkAssignment_nonneg _ (by omega : (0 : ℤ) ≤ 1)) _ _ e) (Finset.mem_univ ⟨rfl⟩)
      omega
    omega
  rcases hw01 0 1 ⟨rfl⟩ 0 with h0_01 | h0_01 <;> rcases hw01 0 1 ⟨rfl⟩ 1 with h1_01 | h1_01 <;>
    rcases hw01 0 2 ⟨rfl⟩ 0 with h0_02 | h0_02 <;> rcases hw01 0 2 ⟨rfl⟩ 1 with h1_02 | h1_02 <;>
    simp only [h0_01, h1_01, h0_02, h1_02, mul_zero, mul_one, add_zero, zero_add] at h01 h02 hs0 hs1
  all_goals try omega
  · have hw1 : (D.weights 1 : ℤ) = 1 := by omega
    have hw0 : (D.weights 0 : ℤ) = 2 := by omega
    have hx1_45 :
        walkAssignment (D.walks 1).2.2 (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 4 5) = 1 := by
      rcases hw01 4 5 ⟨rfl⟩ 0 with h0 | h0 <;> rcases hw01 4 5 ⟨rfl⟩ 1 with h1 | h1 <;>
        simp only [h0, h1, hw0, hw1, mul_zero, mul_one] at h45 <;> omega
    have hx1_43 :
        walkAssignment (D.walks 1).2.2 (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 4 3) = 1 := by
      rcases hw01 4 3 ⟨rfl⟩ 0 with h0 | h0 <;> rcases hw01 4 3 ⟨rfl⟩ 1 with h1 | h1 <;>
        simp only [h0, h1, hw0, hw1, mul_zero, mul_one] at h43 <;> omega
    exact hcontra 1 hw1 (fun u v e ↦ hw01 u v e 1) hx1_45 hx1_43
  · have hw0 : (D.weights 0 : ℤ) = 1 := by omega
    have hw1 : (D.weights 1 : ℤ) = 2 := by omega
    have hx0_45 :
        walkAssignment (D.walks 0).2.2 (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 4 5) = 1 := by
      rcases hw01 4 5 ⟨rfl⟩ 0 with h0 | h0 <;> rcases hw01 4 5 ⟨rfl⟩ 1 with h1 | h1 <;>
        simp only [h0, h1, hw0, hw1, mul_zero, mul_one] at h45 <;> omega
    have hx0_43 :
        walkAssignment (D.walks 0).2.2 (1 : ℤ) (⟨rfl⟩ : fig1Net.digraph.AdjHom 4 3) = 1 := by
      rcases hw01 4 3 ⟨rfl⟩ 0 with h0 | h0 <;> rcases hw01 4 3 ⟨rfl⟩ 1 with h1 | h1 <;>
        simp only [h0, h1, hw0, hw1, mul_zero, mul_one] at h43 <;> omega
    exact hcontra 0 hw0 (fun u v e ↦ hw01 u v e 0) hx0_45 hx0_43

/-- Minimum `k`-FDT size on `fig1Net` equals `3`. -/
theorem fig1_minFDT_eq_3 : minFDT fig1Net = 3 := by
  refine le_antisymm (minFDT_le fig1_hasFDT_3) ?_
  by_contra hlt
  have hmem : HasFDT fig1Net (minFDT fig1Net) := hasFDT_minFDT ⟨3, fig1_hasFDT_3⟩
  exact fig1_not_hasFDT_2 (hmem.mono (by omega))

end Figure1

end Papers.arxiv_2209_00042
