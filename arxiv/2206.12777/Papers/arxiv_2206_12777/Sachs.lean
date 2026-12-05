module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Jun Yuan, Shaowei Sun, Dijian Wang,
   "Hermitian adjacency matrices of mixed multigraphs", arXiv:2206.12777 (v1),
   https://arxiv.org/abs/2206.12777. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12777.CycleValue
public import TauCeti.Combinatorics.Graph.Connectivity.Component

/-!
# Sachs Subgraphs, Cycle Graph Values, and Parity Laws

Isolated-edge ($K_2$) and cycle ($C_k$, $k \ge 2$) components, cycle-walk realization and
orientation-independent cycle graph values $\nu(C)$, Sachs subgraphs and their finite enumeration,
signed Sachs weights $(-1)^{r(S)} \prod_{C \subset S} \nu(C)$, and odd-cycle parity laws,
adapted from Sections 2.1–2.2 of Bo-Jun Yuan, Shaowei Sun, and Dijian Wang, *Hermitian adjacency
matrices of mixed multigraphs* (`arXiv:2206.12777v1`).

## Main declarations

* `Papers.arxiv_2206_12777.IsIsolatedEdgeGraph`, `Papers.arxiv_2206_12777.IsCycleGraph`,
  `Papers.arxiv_2206_12777.IsCycleGraph.exists_walk_isCycle`: component predicates and walks.
* `Papers.arxiv_2206_12777.MixedMultigraph.cycleGraphValue`: real cycle value $\nu(C)$.
* `Papers.arxiv_2206_12777.IsSachsSubgraph`, `Papers.arxiv_2206_12777.sachsSubgraphs`,
  `Papers.arxiv_2206_12777.MixedMultigraph.sachsWeight`: Sachs subgraphs and weights.
* `Papers.arxiv_2206_12777.even_card_oddCycles_of_even_order`,
  `Papers.arxiv_2206_12777.odd_card_oddCycles_of_odd_order`: odd-cycle parity laws.

## Source correspondence

* Section 2.1 (lines 204–242): `IsIsolatedEdgeGraph`, `IsCycleGraph`,
  `IsCycleGraph.exists_walk_isCycle`, `MixedMultigraph.cycleGraphValue`, `IsSachsSubgraph`,
  `sachsSubgraphs`, `MixedMultigraph.sachsWeight`.
* Section 2.2 (lines 250–291): `MixedMultigraph.cycleGraphValue_mem_set`,
  `MixedMultigraph.cycleGraphValue_ne_zero`, `even_card_oddCycles_of_even_order`,
  `odd_card_oddCycles_of_odd_order`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12777

open Set
open scoped Graph

universe u v

/-! ### Isolated-Edge and Cycle Components -/

section Components

variable {α : Type u} {β : Type v}

/-- A multigraph is an *isolated edge* ($K_2$) if it equals `Graph.banana u v {e}` for `u ≠ v`. -/
def IsIsolatedEdgeGraph (C : Graph α β) : Prop :=
  ∃ u v : α, ∃ e : β, u ≠ v ∧ C = Graph.banana u v {e}

theorem isIsolatedEdgeGraph_def (C : Graph α β) : IsIsolatedEdgeGraph C ↔
    ∃ u v : α, ∃ e : β, u ≠ v ∧ C = Graph.banana u v {e} := Iff.rfl
theorem isIsolatedEdgeGraph_banana {u v : α} (huv : u ≠ v) (e : β) :
    IsIsolatedEdgeGraph (Graph.banana u v {e}) := ⟨u, v, e, huv, rfl⟩

namespace IsIsolatedEdgeGraph
theorem loopless {C : Graph α β} (h : IsIsolatedEdgeGraph C) : C.Loopless := by
  rcases h with ⟨_, _, _, huv, rfl⟩
  exact ⟨fun _ _ hx ↦ huv (by simp only [Graph.banana_isLoopAt] at hx; exact hx.2.2)⟩
theorem connected {C : Graph α β} (h : IsIsolatedEdgeGraph C) : C.Connected := by
  rcases h with ⟨_, _, e, _, rfl⟩
  exact Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana (Set.singleton_nonempty e))
theorem finite_vertexSet {C : Graph α β} (h : IsIsolatedEdgeGraph C) : V(C).Finite := by
  rcases h with ⟨_, _, _, _, rfl⟩; simp
theorem finite_edgeSet {C : Graph α β} (h : IsIsolatedEdgeGraph C) : E(C).Finite := by
  rcases h with ⟨_, _, _, _, rfl⟩; simp
theorem ncard_vertexSet {C : Graph α β} (h : IsIsolatedEdgeGraph C) : V(C).ncard = 2 := by
  rcases h with ⟨u, v, _, huv, rfl⟩; simpa [Graph.vertexSet_banana] using Set.ncard_pair huv
theorem even_ncard_vertexSet {C : Graph α β} (h : IsIsolatedEdgeGraph C) : Even V(C).ncard :=
  h.ncard_vertexSet ▸ ⟨1, rfl⟩
theorem ncard_edgeSet {C : Graph α β} (h : IsIsolatedEdgeGraph C) : E(C).ncard = 1 := by
  rcases h with ⟨_, _, _, _, rfl⟩; simp
theorem degree_eq_one {C : Graph α β} (h : IsIsolatedEdgeGraph C) {x : α} (hx : x ∈ V(C)) :
    C.degree x = 1 := by
  rcases h with ⟨u, v, e, huv, rfl⟩
  rcases hx with rfl | rfl <;> simp [Graph.degree_banana_left, Graph.degree_banana_right, huv]
theorem eq_banana_of_isLink {C : Graph α β} (h : IsIsolatedEdgeGraph C) {e : β} {u v : α}
    (huv : C.IsLink e u v) : u ≠ v ∧ C = Graph.banana u v {e} := by
  rcases h with ⟨a, b, f, hab, rfl⟩; simp only [Graph.banana_isLink, Set.mem_singleton_iff] at huv
  rcases huv with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
    [exact ⟨hab, rfl⟩; exact ⟨hab.symm, by rw [Graph.banana_comm]⟩]
end IsIsolatedEdgeGraph

theorem isIsolatedEdgeGraph_iff_ncard (C : Graph α β) :
    IsIsolatedEdgeGraph C ↔ C.Loopless ∧ V(C).ncard = 2 ∧ E(C).ncard = 1 := by
  refine ⟨fun h ↦ ⟨h.loopless, h.ncard_vertexSet, h.ncard_edgeSet⟩, fun ⟨hL, hV, hE⟩ ↦ ?_⟩
  obtain ⟨e, heE⟩ := Set.ncard_eq_one.mp hE
  obtain ⟨u, v, huv⟩ := C.exists_isLink_of_mem_edgeSet (heE ▸ Set.mem_singleton e)
  have hne : u ≠ v := fun heq ↦ hL.not_isLoopAt e u (heq ▸ huv)
  have hVeq : V(C) = {u, v} := (Set.eq_of_subset_of_ncard_le (by
    rintro x (rfl | rfl) <;> [exact huv.left_mem; exact huv.right_mem])
    (by rw [Set.ncard_pair hne, hV]) (Set.finite_of_ncard_pos (by omega))).symm
  refine ⟨u, v, e, hne, Graph.ext hVeq fun f x y ↦ ?_⟩
  simp only [Graph.banana_isLink, Set.mem_singleton_iff]
  refine ⟨fun hf ↦ ?_, fun ⟨hf, hxy⟩ ↦ hf ▸ by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact huv; exact huv.symm]⟩
  have hfe : f = e := Set.mem_singleton_iff.mp (heE ▸ hf.edge_mem)
  exact ⟨hfe, (hfe ▸ hf).eq_and_eq_or_eq_and_eq huv⟩

/-- A multigraph `C` is a *cycle graph* ($C_k$, $k \ge 2$) when it is loopless, connected, has
finite vertex and edge sets, and every vertex in `V(C)` has degree `2` (including `2`-cycles
`Graph.banana u v {e₁, e₂}` with `e₁ ≠ e₂`). -/
def IsCycleGraph (C : Graph α β) : Prop :=
  C.Loopless ∧ C.Connected ∧ V(C).Finite ∧ E(C).Finite ∧ ∀ x ∈ V(C), C.degree x = 2
theorem isCycleGraph_def (C : Graph α β) : IsCycleGraph C ↔
    C.Loopless ∧ C.Connected ∧ V(C).Finite ∧ E(C).Finite ∧ ∀ x ∈ V(C), C.degree x = 2 := Iff.rfl
theorem isCycleGraph_banana_pair {u v : α} (huv : u ≠ v) {e₁ e₂ : β} (he : e₁ ≠ e₂) :
    IsCycleGraph (Graph.banana u v {e₁, e₂}) := by
  have hfinE : ({e₁, e₂} : Set β).Finite := (Set.finite_singleton e₂).insert e₁
  refine ⟨⟨fun _ _ hx ↦ huv (by simp only [Graph.banana_isLoopAt] at hx; exact hx.2.2)⟩,
    Graph.componentCount_eq_one_iff.mp (Graph.componentCount_banana (Set.insert_nonempty e₁ _)),
    (Set.finite_singleton v).insert u, hfinE, fun x hx ↦ ?_⟩
  rcases hx with rfl | rfl <;>
    [rw [Graph.degree_banana_left huv hfinE, Set.ncard_pair he];
      rw [Graph.degree_banana_right huv hfinE, Set.ncard_pair he]]

namespace IsCycleGraph
theorem loopless {C : Graph α β} (h : IsCycleGraph C) : C.Loopless := h.1
theorem connected {C : Graph α β} (h : IsCycleGraph C) : C.Connected := h.2.1
theorem finite_vertexSet {C : Graph α β} (h : IsCycleGraph C) : V(C).Finite := h.2.2.1
theorem finite_edgeSet {C : Graph α β} (h : IsCycleGraph C) : E(C).Finite := h.2.2.2.1
theorem degree_eq_two {C : Graph α β} (h : IsCycleGraph C) {x : α} (hx : x ∈ V(C)) :
    C.degree x = 2 := h.2.2.2.2 x hx
theorem not_isIsolatedEdgeGraph {C : Graph α β} (hc : IsCycleGraph C) :
    ¬ IsIsolatedEdgeGraph C := fun hi ↦ by
  obtain ⟨x, hx⟩ := hc.connected.nonempty
  have := hi.degree_eq_one hx; have := hc.degree_eq_two hx; omega
theorem ncard_edgeSet_eq_ncard_vertexSet {C : Graph α β} (h : IsCycleGraph C) :
    E(C).ncard = V(C).ncard := by
  have := h.finite_vertexSet.to_subtype; have := h.finite_edgeSet.to_subtype
  have hhs := Graph.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet (G := C)
  have hsum : ∑ x ∈ h.finite_vertexSet.toFinset, C.degree x = 2 * V(C).ncard := by
    rw [Finset.sum_congr rfl fun x hx ↦ h.degree_eq_two (h.finite_vertexSet.mem_toFinset.mp hx),
      Finset.sum_const, smul_eq_mul, mul_comm, ← Set.ncard_coe_finset,
      h.finite_vertexSet.coe_toFinset]
  omega
theorem two_le_ncard_vertexSet {C : Graph α β} (h : IsCycleGraph C) : 2 ≤ V(C).ncard := by
  have hl := h.loopless; have := h.finite_edgeSet.to_subtype
  obtain ⟨x, hx⟩ := h.connected.nonempty
  have hinc : (C.incidenceSet x).ncard = 2 := by
    have hd := h.degree_eq_two hx; rwa [C.degree_eq_incidenceCount, C.incidenceCount_def] at hd
  obtain ⟨e, he⟩ := (Set.ncard_pos (C.finite_incidenceSet x)).mp (by omega)
  obtain ⟨y, hxy⟩ := (C.mem_incidenceSet x e).mp he
  have hle := Set.ncard_le_ncard (by
    rintro z (rfl | rfl) <;> [exact hxy.left_mem; exact hxy.right_mem] : ({x, y} : Set α) ⊆ V(C))
    h.finite_vertexSet
  rwa [Set.ncard_pair hxy.ne] at hle
end IsCycleGraph

/-! ### Cycle Walks Realizing `IsCycleGraph` -/

section CycleWalkAPI

private theorem deg2_inc_ncard {C : Graph α β} [C.Loopless] (hE : E(C).Finite) {x : α}
    (hx : C.degree x = 2) : (C.incidenceSet x).ncard = 2 := by
  have := hE.to_subtype; rwa [C.degree_eq_incidenceCount, C.incidenceCount_def] at hx
private theorem exists_of_ncard_eq_two {γ : Type*} {S : Set γ} (hcard : S.ncard = 2) {a : γ} :
    ∃ b ∈ S, b ≠ a := by
  by_contra! h
  have := Set.ncard_le_ncard (Set.subset_singleton_iff.mpr h) (Set.finite_singleton a)
  rw [hcard, Set.ncard_singleton] at this; omega
private theorem eq_of_mem_of_ncard_eq_two {γ : Type*} {S : Set γ} (hfin : S.Finite)
    (hcard : S.ncard = 2) {a b c : γ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : b ≠ a) (hac : c ≠ a) : b = c := by
  have heq := Set.eq_of_subset_of_ncard_le (fun x hx ↦ by
    rcases hx with rfl | rfl <;> assumption : ({a, b} : Set γ) ⊆ S)
    (by rw [Set.ncard_pair hab.symm, hcard]) hfin
  rcases Set.mem_insert_iff.mp (heq ▸ hc) with rfl | hc'
  · exact absurd rfl hac
  · exact (Set.mem_singleton_iff.mp hc').symm
private theorem exists_two_edges_inc_of_split {G : Graph α β} {x y z : α}
    {p₁ : G.Walk x z} {p₂ : G.Walk z y} (hp : (p₁.append p₂).IsTrail) (hzx : z ≠ x)
    (hzy : z ≠ y) : ∃ e₁ e₂ : β, e₁ ≠ e₂ ∧ e₁ ∈ (p₁.append p₂).edges ∧
      e₂ ∈ (p₁.append p₂).edges ∧ G.Inc e₁ z ∧ G.Inc e₂ z := by
  have hnd : (p₁.edges ++ p₂.edges).Nodup := by
    rw [← Graph.Walk.edges_append]; exact (Graph.Walk.isTrail_def _).mp hp
  cases hpr : p₁.reverse with
  | nil => exact absurd (Graph.Walk.Nil.eq (hpr ▸ Graph.Walk.nil_nil)) hzx.symm
  | cons e₁ h₁ _ => cases hp₂ : p₂ with
    | nil => exact absurd (Graph.Walk.Nil.eq (hp₂ ▸ Graph.Walk.nil_nil)) hzy.symm
    | cons e₂ h₂ _ =>
      have he₁ : e₁ ∈ p₁.edges := by
        rw [← List.mem_reverse, ← Graph.Walk.edges_reverse, hpr]; simp
      exact ⟨e₁, e₂, (List.nodup_append.mp hnd).2.2 e₁ he₁ e₂ (by simp [hp₂]),
        by simp [Graph.Walk.edges_append, he₁], by simp [Graph.Walk.edges_append],
        h₁.inc_left, h₂.inc_left⟩
private theorem exists_two_edges_inc_of_isCycle {G : Graph α β} [G.Loopless] {v z : α}
    {p : G.Walk v v} (hp : p.IsCycle) (hz : z ∈ p.support) :
    ∃ e₁ e₂ : β, e₁ ≠ e₂ ∧ e₁ ∈ p.edges ∧ e₂ ∈ p.edges ∧ G.Inc e₁ z ∧ G.Inc e₂ z := by
  by_cases hzv : z = v
  · subst hzv; cases hp_eq : p with
    | nil => exact absurd hp_eq hp.ne_nil
    | cons e₁ h₁ q => cases hqr : q.reverse with
      | nil => exact absurd (Graph.Walk.Nil.eq (hqr ▸ Graph.Walk.nil_nil)) h₁.ne.symm
      | cons e₂ h₂ _ =>
        have hnd : (e₁ :: q.edges).Nodup := by
          have h := (Graph.Walk.isTrail_def _).mp hp.isTrail
          rwa [hp_eq, Graph.Walk.edges_cons] at h
        have he₂ : e₂ ∈ q.edges := by rw [← List.mem_reverse, ← Graph.Walk.edges_reverse, hqr]; simp
        exact ⟨e₁, e₂, fun heq ↦ (List.nodup_cons.mp hnd).1 (heq ▸ he₂), by simp, by simp [he₂],
          h₁.inc_left, h₂.inc_left⟩
  · classical
    exact (p.takeUntil_append_dropUntil hz) ▸ exists_two_edges_inc_of_split
      ((p.takeUntil_append_dropUntil hz).symm ▸ hp.isTrail) hzv hzv

private theorem extend_isPath_to_isCycle {C : Graph α β} (hC : IsCycleGraph C) {v₀ : α}
    (hv₀ : v₀ ∈ V(C)) : ∀ k : ℕ, ∀ {y : α} (q : C.Walk v₀ y),
      q.IsPath → 0 < q.length → V(C).ncard - q.length = k → ∃ p : C.Walk v₀ v₀, p.IsCycle := by
  have hl := hC.loopless; have := hC.finite_vertexSet.to_subtype
  have := hC.finite_edgeSet.to_subtype
  intro k; induction k using Nat.strong_induction_on with | ind k ih =>
  intro y q hq hqlen hk
  have hsubV : ∀ a ∈ q.support, a ∈ V(C) := q.support_subset_vertexSet hv₀
  have hq_lt_n : q.length < V(C).ncard := by
    classical
    have := Finset.card_le_card (s := q.support.toFinset) (t := hC.finite_vertexSet.toFinset)
      fun a ha ↦ hC.finite_vertexSet.mem_toFinset.mpr (hsubV a (List.mem_toFinset.mp ha))
    rw [List.toFinset_card_of_nodup hq.support_nodup, q.length_support, ← Set.ncard_coe_finset,
      hC.finite_vertexSet.coe_toFinset] at this; omega
  cases hqr : q.reverse with
  | nil => have := Graph.Walk.length_reverse q; rw [hqr] at this; simp at this; omega
  | @cons _ u _ e₁ h₁ r =>
    obtain ⟨e', he'_inc, he'_ne⟩ := exists_of_ncard_eq_two
      (deg2_inc_ncard hC.finite_edgeSet (hC.degree_eq_two h₁.left_mem)) (a := e₁)
    obtain ⟨z, hz⟩ := (C.mem_incidenceSet y e').mp he'_inc
    have he'_not : e' ∉ q.edges := fun he'q ↦ by
      rw [← List.mem_reverse, ← Graph.Walk.edges_reverse, hqr, Graph.Walk.edges_cons,
        List.mem_cons] at he'q
      rcases he'q with rfl | he'r
      · exact he'_ne rfl
      · exact ((Graph.Walk.isPath_cons e₁ h₁ r).mp (hqr ▸ (Graph.Walk.isPath_reverse q).mpr hq)).2
          (r.mem_support_of_isLink_of_mem_edges hz he'r)
    by_cases hzm : z ∈ q.support
    · by_cases hzv : z = v₀
      · subst hzv; exact ⟨Graph.Walk.cons e' hz.symm q.reverse,
          (Graph.Walk.cons_isCycle_iff e' hz.symm q.reverse).mpr
            ⟨(Graph.Walk.isPath_reverse q).mpr hq, by simpa⟩⟩
      · classical
        have hsp := q.takeUntil_append_dropUntil hzm
        obtain ⟨ea, eb, hab, hea, heb, hia, hib⟩ := exists_two_edges_inc_of_split
          (hsp.symm ▸ hq.isTrail) hzv hz.ne.symm
        rw [hsp] at hea heb
        have heq := eq_of_mem_of_ncard_eq_two (C.finite_incidenceSet z)
          (deg2_inc_ncard hC.finite_edgeSet (hC.degree_eq_two (hsubV z hzm))) hia hib
          hz.inc_right hab.symm (fun h ↦ he'_not (h ▸ hea))
        exact absurd heq.symm (fun h ↦ he'_not (h ▸ heb))
    · let q' : C.Walk v₀ z := (Graph.Walk.cons e' hz.symm q.reverse).reverse
      refine ih (V(C).ncard - q'.length) (by simp [q']; omega) q' ?_ (by simp [q']) rfl
      rw [Graph.Walk.isPath_reverse, Graph.Walk.isPath_cons]
      exact ⟨(Graph.Walk.isPath_reverse q).mpr hq, by simp [hzm]⟩

theorem IsCycleGraph.walkGraph_eq {C : Graph α β} (hC : IsCycleGraph C) {v : α}
    {p : C.Walk v v} (hp : p.IsCycle) : C.walkGraph p = C := by
  have hl := hC.loopless; have := hC.finite_edgeSet.to_subtype
  have hle : C.walkGraph p ≤ C := Graph.Walk.walkGraph_le_of_pos p (by
    cases p with | nil => exact absurd rfl hp.ne_nil | cons _ _ _ => simp)
  refine hC.connected.ext_of_isClosedSubgraph
    (Graph.IsClosedSubgraph.mk' hle fun e x hex hx ↦ ?_) ⟨v, by simp⟩
  obtain ⟨e₁, e₂, hne, he₁p, he₂p, hi₁, hi₂⟩ := exists_two_edges_inc_of_isCycle hp (by
    simpa [Graph.Walk.vertexSet_walkGraph] using hx)
  have heq := Set.eq_of_subset_of_ncard_le
    (fun f hf ↦ by rcases hf with rfl | rfl <;> assumption : ({e₁, e₂} : Set β) ⊆ C.incidenceSet x)
    (by rw [Set.ncard_pair hne, deg2_inc_ncard hC.finite_edgeSet
      (hC.degree_eq_two (hle.vertexSet_mono hx))]) (C.finite_incidenceSet x)
  rcases Set.mem_insert_iff.mp (heq ▸ (C.mem_incidenceSet x e).mpr hex) with rfl | he'
  · simpa using he₁p
  · simpa [Set.mem_singleton_iff.mp he'] using he₂p

theorem IsCycleGraph.mem_support_iff_of_isCycle {C : Graph α β} (hC : IsCycleGraph C) {v : α}
    {p : C.Walk v v} (hp : p.IsCycle) (x : α) : x ∈ p.support ↔ x ∈ V(C) := by
  calc x ∈ p.support ↔ x ∈ V(C.walkGraph p) := by simp [Graph.Walk.vertexSet_walkGraph]
    _ ↔ x ∈ V(C) := by rw [hC.walkGraph_eq hp]
theorem IsCycleGraph.mem_support_tail_iff_of_isCycle {C : Graph α β} (hC : IsCycleGraph C)
    {v : α} {p : C.Walk v v} (hp : p.IsCycle) (x : α) : x ∈ p.support.tail ↔ x ∈ V(C) := by
  rw [← hC.mem_support_iff_of_isCycle hp]
  refine ⟨List.mem_of_mem_tail, fun hx ↦ ?_⟩
  rcases (Graph.Walk.mem_support_iff p).mp hx with rfl | hx'
  · cases p with
    | nil => exact absurd rfl hp.ne_nil
    | cons _ _ q => rw [Graph.Walk.support_cons, List.tail_cons]; exact q.end_mem_support
  · exact hx'
theorem IsCycleGraph.mem_edges_iff_of_isCycle {C : Graph α β} (hC : IsCycleGraph C) {v : α}
    {p : C.Walk v v} (hp : p.IsCycle) (e : β) : e ∈ p.edges ↔ e ∈ E(C) := by
  calc e ∈ p.edges ↔ e ∈ E(C.walkGraph p) := by simp
    _ ↔ e ∈ E(C) := by rw [hC.walkGraph_eq hp]
theorem IsCycleGraph.length_eq_ncard_edgeSet_of_isCycle {C : Graph α β} (hC : IsCycleGraph C)
    {v : α} {p : C.Walk v v} (hp : p.IsCycle) : p.length = E(C).ncard := by
  classical
  have hE : E(C) = (p.edges.toFinset : Set β) := by ext e; simp [hC.mem_edges_iff_of_isCycle hp]
  rw [hE, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup ((Graph.Walk.isTrail_def _).mp hp.isTrail), p.length_edges]
theorem IsCycleGraph.length_eq_ncard_vertexSet_of_isCycle {C : Graph α β} (hC : IsCycleGraph C)
    {v : α} {p : C.Walk v v} (hp : p.IsCycle) : p.length = V(C).ncard := by
  rw [hC.length_eq_ncard_edgeSet_of_isCycle hp, hC.ncard_edgeSet_eq_ncard_vertexSet]
theorem IsCycleGraph.two_le_length_of_isCycle {C : Graph α β} (hC : IsCycleGraph C) {v : α}
    {p : C.Walk v v} (hp : p.IsCycle) : 2 ≤ p.length := by
  rw [hC.length_eq_ncard_vertexSet_of_isCycle hp]; exact hC.two_le_ncard_vertexSet
theorem IsCycleGraph.toFinset_support_tail_of_isCycle [DecidableEq α] {C : Graph α β}
    (hC : IsCycleGraph C) {v : α} {p : C.Walk v v} (hp : p.IsCycle) :
    (p.support.tail.toFinset : Set α) = V(C) := by
  ext x; simp [hC.mem_support_tail_iff_of_isCycle hp]
theorem IsCycleGraph.toFinset_edges_of_isCycle [DecidableEq β] {C : Graph α β}
    (hC : IsCycleGraph C) {v : α} {p : C.Walk v v} (hp : p.IsCycle) :
    (p.edges.toFinset : Set β) = E(C) := by ext e; simp [hC.mem_edges_iff_of_isCycle hp]

/-- Every `IsCycleGraph C` is realized by a closed cycle walk `p : C.Walk v v` with `p.IsCycle`
whose walk graph equals `C`. -/
theorem IsCycleGraph.exists_walk_isCycle {C : Graph α β} (hC : IsCycleGraph C) :
    ∃ v ∈ V(C), ∃ p : C.Walk v v, p.IsCycle ∧ C.walkGraph p = C ∧
      (∀ x, x ∈ p.support ↔ x ∈ V(C)) ∧ (∀ e, e ∈ p.edges ↔ e ∈ E(C)) ∧
      p.length = V(C).ncard ∧ p.length = E(C).ncard ∧ 2 ≤ p.length := by
  have hl := hC.loopless; have := hC.finite_edgeSet.to_subtype
  obtain ⟨v₀, hv₀⟩ := hC.connected.nonempty
  have := deg2_inc_ncard hC.finite_edgeSet (hC.degree_eq_two hv₀)
  obtain ⟨e₀, he₀⟩ := (Set.ncard_pos (C.finite_incidenceSet v₀)).mp (by omega)
  obtain ⟨v₁, hv₀₁⟩ := (C.mem_incidenceSet v₀ e₀).mp he₀
  obtain ⟨p, hp⟩ := extend_isPath_to_isCycle hC hv₀ (V(C).ncard - hv₀₁.toWalk.length)
    hv₀₁.toWalk (hv₀₁.isPath_toWalk_iff.mpr hv₀₁.ne) (by simp) rfl
  exact ⟨v₀, hv₀, p, hp, hC.walkGraph_eq hp, hC.mem_support_iff_of_isCycle hp,
    hC.mem_edges_iff_of_isCycle hp, hC.length_eq_ncard_vertexSet_of_isCycle hp,
    hC.length_eq_ncard_edgeSet_of_isCycle hp, hC.two_le_length_of_isCycle hp⟩

private theorem isCycle_append_comm {G : Graph α β} {u v : α} {p : G.Walk u v} {q : G.Walk v u}
    (hpq : (p.append q).IsCycle) : (q.append p).IsCycle := by
  rw [Graph.Walk.isCycle_def] at hpq ⊢
  have he : (q.append p).edges.Perm (p.append q).edges := by
    rw [Graph.Walk.edges_append, Graph.Walk.edges_append]; exact List.perm_append_comm
  have hs : (q.append p).support.tail.Perm (p.append q).support.tail := by
    rw [Graph.Walk.support_append, Graph.Walk.support_append, ← q.cons_tail_support,
      ← p.cons_tail_support]
    simpa only [List.cons_append, List.tail_cons] using List.perm_append_comm
  refine ⟨fun hnil ↦ hpq.1 (Graph.Walk.eq_nil_iff_nil.mpr (Graph.Walk.length_eq_zero_iff.mp ?_)),
    he.nodup_iff.mpr hpq.2.1, hs.nodup_iff.mpr hpq.2.2⟩
  have hlen : (q.append p).length = 0 := by rw [hnil, Graph.Walk.length_nil]
  rwa [Graph.Walk.length_append, add_comm, ← Graph.Walk.length_append] at hlen

private theorem eq_of_isPath_of_inc_not_mem {C : Graph α β} (hC : IsCycleGraph C) (w : α) :
    ∀ {x : α} (p q : C.Walk x w) (prev : β),
      p.IsPath → q.IsPath → C.Inc prev x → prev ∉ p.edges → prev ∉ q.edges → p = q := by
  have hl := hC.loopless; have := hC.finite_edgeSet.to_subtype
  intro x p; induction p with
  | nil => intro q _ _ hq _ _ _
           exact (Graph.Walk.eq_nil_iff_nil.mpr (Graph.Walk.isPath_iff_nil.mp hq)).symm
  | @cons x y _ e h p' ih =>
    intro q prev hp hq hprev hp_e hq_e; cases q with
    | nil => exact absurd (Graph.Walk.isPath_iff_nil.mp hp) Graph.Walk.not_nil_cons
    | @cons _ z _ f k q' =>
      have hef := eq_of_mem_of_ncard_eq_two (C.finite_incidenceSet x)
        (deg2_inc_ncard hC.finite_edgeSet (hC.degree_eq_two h.left_mem)) hprev h.inc_left
        k.inc_left (fun h' ↦ hp_e (by simp [h'])) (fun h' ↦ hq_e (by simp [h']))
      subst hef; obtain rfl := h.right_unique k; obtain rfl : h = k := Subsingleton.elim _ _
      exact congrArg (Graph.Walk.cons e h) (ih q' e ((Graph.Walk.isPath_cons e h p').mp hp).1
        ((Graph.Walk.isPath_cons e h q').mp hq).1 h.inc_right
        ((Graph.Walk.isTrail_cons e h p').mp hp.isTrail).2
        ((Graph.Walk.isTrail_cons e h q').mp hq.isTrail).2)

theorem IsCycleGraph.eq_or_eq_reverse_of_isCycle {C : Graph α β} (hC : IsCycleGraph C) {w : α}
    {p q : C.Walk w w} (hp : p.IsCycle) (hq : q.IsCycle) : p = q ∨ p = q.reverse := by
  have hl := hC.loopless; have := hC.finite_edgeSet.to_subtype
  cases hp_eq : p with
  | nil => exact absurd hp_eq hp.ne_nil
  | @cons _ y₁ _ e₁ h₁ p₁ => cases hq_eq : q with
    | nil => exact absurd hq_eq hq.ne_nil
    | @cons _ y₂ _ f₁ k₁ q₁ => cases hqr : q₁.reverse with
      | nil => exact absurd (Graph.Walk.Nil.eq (hqr ▸ Graph.Walk.nil_nil)) k₁.ne.symm
      | @cons _ y₃ _ f₂ k₂ q₂ =>
        have hq_nd : (f₁ :: q₁.edges).Nodup := by
          have h := (Graph.Walk.isTrail_def _).mp hq.isTrail
          rwa [hq_eq, Graph.Walk.edges_cons] at h
        have hf₂_mem : f₂ ∈ q₁.edges := by
          rw [← List.mem_reverse, ← Graph.Walk.edges_reverse, hqr]; simp
        have hcases : e₁ = f₁ ∨ e₁ = f₂ := by
          by_cases h1 : e₁ = f₁
          · exact Or.inl h1
          · exact Or.inr (eq_of_mem_of_ncard_eq_two (C.finite_incidenceSet w)
              (deg2_inc_ncard hC.finite_edgeSet (hC.degree_eq_two h₁.left_mem))
              k₁.inc_left k₂.inc_left h₁.inc_left
              (fun heq ↦ (List.nodup_cons.mp hq_nd).1 (heq.symm ▸ hf₂_mem)) h1).symm
        have htail : ∀ {y} (k : C.IsLink e₁ w y) (q' : C.Walk y w),
            (Graph.Walk.cons e₁ k q').IsCycle →
            Graph.Walk.cons e₁ h₁ p₁ = Graph.Walk.cons e₁ k q' := by
          intro y k q' hq'
          obtain rfl := h₁.right_unique k; obtain rfl : h₁ = k := Subsingleton.elim _ _
          have hp_c := (Graph.Walk.cons_isCycle_iff e₁ h₁ p₁).mp (hp_eq ▸ hp)
          have hq_c := (Graph.Walk.cons_isCycle_iff e₁ h₁ q').mp hq'
          rw [eq_of_isPath_of_inc_not_mem hC w p₁ q' e₁ hp_c.1 hq_c.1 h₁.inc_right hp_c.2 hq_c.2]
        rcases hcases with rfl | rfl
        · exact Or.inl (htail k₁ q₁ (hq_eq ▸ hq))
        · have hqrev : (Graph.Walk.cons f₁ k₁ q₁).reverse =
              Graph.Walk.cons e₁ k₂ (q₂.append k₁.symm.toWalk) := by
            rw [Graph.Walk.reverse_cons, hqr, Graph.Walk.cons_append]
          refine Or.inr ?_
          rw [hqrev]
          exact htail k₂ _ (by rw [← hqrev, ← hq_eq]; exact (Graph.Walk.isCycle_reverse q).mpr hq)

/-- Any two realizing cycle walks of `IsCycleGraph C` yield the same `cycleValue` in `M`. -/
theorem IsCycleGraph.cycleValue_mapLe_eq_of_isCycle {M : MixedMultigraph α β} {C : Graph α β}
    (hCM : C ≤ M.underlyingGraph) (hC : IsCycleGraph C) {v w : α} {p : C.Walk v v}
    {q : C.Walk w w} (hp : p.IsCycle) (hq : q.IsCycle) :
    M.cycleValue (p.mapLe hCM) = M.cycleValue (q.mapLe hCM) := by
  classical
  have hw_supp : w ∈ p.support := (hC.mem_support_iff_of_isCycle hp w).mpr
    (Graph.Walk.support_subset_vertexSet_of_pos q (by
      cases q with | nil => exact absurd rfl hq.ne_nil | cons _ _ _ => simp) w q.start_mem_support)
  set p₁ := p.takeUntil w hw_supp; set p₂ := p.dropUntil w hw_supp
  have hp_eq : p₁.append p₂ = p := p.takeUntil_append_dropUntil hw_supp
  have hrot : M.cycleValue ((p₂.append p₁).mapLe hCM) = M.cycleValue (p.mapLe hCM) := by
    rw [Graph.Walk.mapLe_append, M.cycleValue_rotate, ← Graph.Walk.mapLe_append, hp_eq]
  rw [← hrot]
  rcases hC.eq_or_eq_reverse_of_isCycle (isCycle_append_comm (hp_eq.symm ▸ hp)) hq with h | h <;>
    [rw [h]; rw [h, ← Graph.Walk.reverse_mapLe, M.cycleValue_reverse]]

/-- Transport of `walkWeight` along `Walk.mapLe` under equal oriented edge weights on `H`. -/
theorem MixedMultigraph.walkWeight_mapLe_congr {M₁ M₂ : MixedMultigraph α β} {H : Graph α β}
    (h₁ : H ≤ M₁.underlyingGraph) (h₂ : H ≤ M₂.underlyingGraph)
    (hwt : ∀ ⦃e x y⦄, H.IsLink e x y → M₁.edgeWeight e x y = M₂.edgeWeight e x y)
    {x y : α} (p : H.Walk x y) : M₁.walkWeight (p.mapLe h₁) = M₂.walkWeight (p.mapLe h₂) := by
  induction p with
  | nil => simp
  | cons _ h _ ih => rw [Graph.Walk.mapLe_cons, Graph.Walk.mapLe_cons,
      MixedMultigraph.walkWeight_cons, MixedMultigraph.walkWeight_cons, hwt h, ih]
/-- Transport of `cycleValue` along `Walk.mapLe` under equal oriented edge weights on `H`. -/
theorem MixedMultigraph.cycleValue_mapLe_congr {M₁ M₂ : MixedMultigraph α β} {H : Graph α β}
    (h₁ : H ≤ M₁.underlyingGraph) (h₂ : H ≤ M₂.underlyingGraph)
    (hwt : ∀ ⦃e x y⦄, H.IsLink e x y → M₁.edgeWeight e x y = M₂.edgeWeight e x y)
    {v : α} (p : H.Walk v v) : M₁.cycleValue (p.mapLe h₁) = M₂.cycleValue (p.mapLe h₂) := by
  rw [MixedMultigraph.cycleValue_def, MixedMultigraph.cycleValue_def,
    MixedMultigraph.walkWeight_mapLe_congr h₁ h₂ hwt p]

end CycleWalkAPI

end Components

/-! ### Cycle Graph Value $\nu(C)$ -/

section CycleGraphValue

variable {α : Type u} {β : Type v}

namespace MixedMultigraph

/-- The real value $\nu(C)$ of a mixed cycle subgraph `C` in `M`, well-defined independently of
base vertex and orientation (and `0` outside `C ≤ M.underlyingGraph ∧ IsCycleGraph C`). -/
noncomputable def cycleGraphValue (M : MixedMultigraph α β) (C : Graph α β) : ℝ :=
  @dite ℝ (C ≤ M.underlyingGraph ∧ IsCycleGraph C) (Classical.propDecidable _)
    (fun h ↦ M.cycleValue (h.2.exists_walk_isCycle.choose_spec.2.choose.mapLe h.1)) (fun _ ↦ 0)
theorem cycleGraphValue_def (M : MixedMultigraph α β) (C : Graph α β) : M.cycleGraphValue C =
    @dite ℝ (C ≤ M.underlyingGraph ∧ IsCycleGraph C) (Classical.propDecidable _)
      (fun h ↦ M.cycleValue (h.2.exists_walk_isCycle.choose_spec.2.choose.mapLe h.1))
      (fun _ ↦ 0) := (rfl)
theorem cycleGraphValue_of_not (M : MixedMultigraph α β) {C : Graph α β}
    (h : ¬ (C ≤ M.underlyingGraph ∧ IsCycleGraph C)) : M.cycleGraphValue C = 0 := by
  rw [cycleGraphValue_def, dite_eq_right h]
theorem cycleGraphValue_eq_cycleValue (M : MixedMultigraph α β) {C : Graph α β}
    (hCM : C ≤ M.underlyingGraph) (hC : IsCycleGraph C) {v : α} {p : C.Walk v v}
    (hp : p.IsCycle) : M.cycleGraphValue C = M.cycleValue (p.mapLe hCM) := by
  have h : C ≤ M.underlyingGraph ∧ IsCycleGraph C := ⟨hCM, hC⟩
  rw [cycleGraphValue_def, dite_eq_left h]
  exact hC.cycleValue_mapLe_eq_of_isCycle h.1 h.2.exists_walk_isCycle.choose_spec.2.choose_spec.1 hp
theorem cycleGraphValue_mem_set (M : MixedMultigraph α β) {C : Graph α β}
    (hCM : C ≤ M.underlyingGraph) (hC : IsCycleGraph C) :
    M.cycleGraphValue C ∈ ({2, -2, 1, -1} : Set ℝ) := by
  rw [M.cycleGraphValue_eq_cycleValue hCM hC hC.exists_walk_isCycle.choose_spec.2.choose_spec.1]
  exact M.cycleValue_mem_set _
theorem cycleGraphValue_ne_zero (M : MixedMultigraph α β) {C : Graph α β}
    (hCM : C ≤ M.underlyingGraph) (hC : IsCycleGraph C) : M.cycleGraphValue C ≠ 0 := by
  rw [M.cycleGraphValue_eq_cycleValue hCM hC hC.exists_walk_isCycle.choose_spec.2.choose_spec.1]
  exact M.cycleValue_ne_zero _
theorem cycleGraphValue_bounds (M : MixedMultigraph α β) {C : Graph α β}
    (hCM : C ≤ M.underlyingGraph) (hC : IsCycleGraph C) :
    -2 ≤ M.cycleGraphValue C ∧ M.cycleGraphValue C ≤ 2 := by
  rw [M.cycleGraphValue_eq_cycleValue hCM hC hC.exists_walk_isCycle.choose_spec.2.choose_spec.1]
  exact M.cycleValue_bounds _
theorem ofGraph_cycleGraphValue (G : Graph α β) [G.Loopless] {C : Graph α β} (hCG : C ≤ G)
    (hC : IsCycleGraph C) : (ofGraph G).cycleGraphValue C = 2 := by
  have hCG' : C ≤ (ofGraph G).underlyingGraph := (ofGraph_underlyingGraph G).symm ▸ hCG
  rw [(ofGraph G).cycleGraphValue_eq_cycleValue hCG' hC
    hC.exists_walk_isCycle.choose_spec.2.choose_spec.1]
  exact ofGraph_cycleValue G _
theorem cycleGraphValue_eq_of_isLink_weights {M₁ M₂ : MixedMultigraph α β} {C : Graph α β}
    (h₁ : C ≤ M₁.underlyingGraph) (h₂ : C ≤ M₂.underlyingGraph) (hC : IsCycleGraph C)
    (hwt : ∀ ⦃e x y⦄, C.IsLink e x y → M₁.edgeWeight e x y = M₂.edgeWeight e x y) :
    M₁.cycleGraphValue C = M₂.cycleGraphValue C := by
  obtain ⟨_, _, p, hp, _⟩ := hC.exists_walk_isCycle
  rw [M₁.cycleGraphValue_eq_cycleValue h₁ hC hp, M₂.cycleGraphValue_eq_cycleValue h₂ hC hp]
  exact MixedMultigraph.cycleValue_mapLe_congr h₁ h₂ hwt p

end MixedMultigraph

end CycleGraphValue

/-! ### Sachs Subgraphs and Finite Enumeration -/

section SachsSubgraphs

variable {α : Type u} {β : Type v}

private theorem isClosedSubgraph_degree_eq {H G : Graph α β} (hHG : H ≤c G) {x : α}
    (hx : x ∈ V(H)) : H.degree x = G.degree x := by
  have hi : H.incidenceSet x = G.incidenceSet x := by
    ext e; simp only [Graph.mem_incidenceSet]; exact hHG.inc_congr hx
  have hl : H.loopSet x = G.loopSet x := by
    ext e; simp only [Graph.mem_loopSet, ← Graph.isLink_self_iff]; exact hHG.isLink_congr hx
  rw [Graph.degree_def, Graph.degree_def, Graph.eDegree_def, Graph.eDegree_def, hi, hl]

theorem eq_induce_restrict_of_le {G S : Graph α β} (hSG : S ≤ G) :
    S = (G.induce V(S)).restrict E(S) := by
  refine Graph.ext (by simp) fun e x y ↦ ?_
  simp only [Graph.restrict_isLink, Graph.induce_isLink]
  exact ⟨fun h ↦ ⟨h.edge_mem, h.mono hSG, h.left_mem, h.right_mem⟩,
    fun ⟨he, h, _⟩ ↦ (hSG.isLink_iff he).mpr h⟩
theorem eq_of_le_of_vertexSet_eq_of_edgeSet_eq {G S₁ S₂ : Graph α β} (h₁ : S₁ ≤ G)
    (h₂ : S₂ ≤ G) (hV : V(S₁) = V(S₂)) (hE : E(S₁) = E(S₂)) : S₁ = S₂ :=
  (Graph.Compatible.of_le_le h₁ h₂).ext hV hE

/-- A subgraph `S` of `G` is a *Sachs subgraph* if it has finite vertex and edge sets and every
connected component of `S` is either an isolated edge ($K_2$) or a cycle graph ($C_k$, $k \ge 2$).
-/
def IsSachsSubgraph (G S : Graph α β) : Prop :=
  S ≤ G ∧ V(S).Finite ∧ E(S).Finite ∧
    ∀ K : S.ConnectedComponent, IsIsolatedEdgeGraph K.1 ∨ IsCycleGraph K.1
theorem isSachsSubgraph_def (G S : Graph α β) : IsSachsSubgraph G S ↔ S ≤ G ∧ V(S).Finite ∧
    E(S).Finite ∧ ∀ K : S.ConnectedComponent, IsIsolatedEdgeGraph K.1 ∨ IsCycleGraph K.1 := Iff.rfl
theorem isSachsSubgraph_bot (G : Graph α β) : IsSachsSubgraph G ⊥ := by
  refine ⟨bot_le, by simp, by simp, fun K ↦ ?_⟩
  obtain ⟨x, hx⟩ := K.property.nonempty
  have hxbot : x ∈ V((⊥ : Graph α β)) := K.property.le.vertexSet_mono hx; simp at hxbot

namespace IsSachsSubgraph
theorem le {G S : Graph α β} (h : IsSachsSubgraph G S) : S ≤ G := h.1
theorem finite_vertexSet {G S : Graph α β} (h : IsSachsSubgraph G S) : V(S).Finite := h.2.1
theorem finite_edgeSet {G S : Graph α β} (h : IsSachsSubgraph G S) : E(S).Finite := h.2.2.1
theorem component_mem {G S : Graph α β} (h : IsSachsSubgraph G S) (K : S.ConnectedComponent) :
    IsIsolatedEdgeGraph K.1 ∨ IsCycleGraph K.1 := h.2.2.2 K
theorem loopless {G S : Graph α β} (h : IsSachsSubgraph G S) : S.Loopless := by
  refine ⟨fun e x hx ↦ ?_⟩
  have hvx : x ∈ V(S) := Graph.IsLoopAt.vertex_mem hx
  let K := S.connectedComponentOf x hvx
  have hKx : K.1.IsLoopAt e x := by
    rw [← Graph.isLink_self_iff] at hx ⊢
    exact (K.property.isClosedSubgraph.isLink_congr
      (S.mem_vertexSet_connectedComponentOf_self hvx)).mpr hx
  rcases h.component_mem K with hi | hc <;>
    [exact hi.loopless.not_isLoopAt e x hKx; exact hc.loopless.not_isLoopAt e x hKx]
theorem degree_eq_one_or_two {G S : Graph α β} (h : IsSachsSubgraph G S) {x : α} (hx : x ∈ V(S)) :
    S.degree x = 1 ∨ S.degree x = 2 := by
  let K := S.connectedComponentOf x hx; have hxK := S.mem_vertexSet_connectedComponentOf_self hx
  have hdeg := isClosedSubgraph_degree_eq K.property.isClosedSubgraph hxK
  rcases h.component_mem K with hi | hc <;>
    [exact Or.inl (by rw [← hdeg, hi.degree_eq_one hxK]);
      exact Or.inr (by rw [← hdeg, hc.degree_eq_two hxK])]
theorem one_le_degree {G S : Graph α β} (h : IsSachsSubgraph G S) {x : α} (hx : x ∈ V(S)) :
    1 ≤ S.degree x := by rcases h.degree_eq_one_or_two hx with h1 | h2 <;> omega
theorem degree_le_two {G S : Graph α β} (h : IsSachsSubgraph G S) {x : α} (hx : x ∈ V(S)) :
    S.degree x ≤ 2 := by rcases h.degree_eq_one_or_two hx with h1 | h2 <;> omega
theorem vertexSet_eq_setOf_exists_inc {G S : Graph α β} (h : IsSachsSubgraph G S) :
    V(S) = {x | ∃ e ∈ E(S), S.Inc e x} := by
  ext x; refine ⟨fun hx ↦ ?_, fun ⟨e, _, hex⟩ ↦ hex.vertex_mem⟩
  have := h.finite_edgeSet.to_subtype; by_contra hno
  have := (S.degree_eq_zero_iff (S.finite_incidenceSet x)).mpr
    (Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ hno ⟨e, he.edge_mem, he⟩)
  have := h.one_le_degree hx; omega
/-- A Sachs subgraph of `G` is uniquely determined by its edge set `E(S)`. -/
theorem ext_edgeSet {G S₁ S₂ : Graph α β} (h₁ : IsSachsSubgraph G S₁)
    (h₂ : IsSachsSubgraph G S₂) (hE : E(S₁) = E(S₂)) : S₁ = S₂ := by
  refine eq_of_le_of_vertexSet_eq_of_edgeSet_eq h₁.le h₂.le ?_ hE
  ext x; simp only [h₁.vertexSet_eq_setOf_exists_inc, h₂.vertexSet_eq_setOf_exists_inc,
    Set.mem_ofPred_eq]
  constructor <;> rintro ⟨e, he, ⟨y, hxy⟩⟩
  · exact ⟨e, hE ▸ he, y, (h₂.le.isLink_iff (hE ▸ he)).mpr (hxy.mono h₁.le)⟩
  · exact ⟨e, hE.symm ▸ he, y, (h₁.le.isLink_iff (hE.symm ▸ he)).mpr (hxy.mono h₂.le)⟩
theorem eq_bot_of_vertexSet_empty {S : Graph α β} (hV : V(S) = ∅) : S = ⊥ :=
  Graph.ext (by simp [hV]) fun _ _ _ ↦
    ⟨fun h ↦ by have hx := h.left_mem; rw [hV] at hx; simp at hx, fun h ↦ by simp at h⟩
theorem eq_bot_iff_ncard_vertexSet_eq_zero {G S : Graph α β} (h : IsSachsSubgraph G S) :
    S = ⊥ ↔ V(S).ncard = 0 := ⟨fun hb ↦ by simp [hb],
  fun h0 ↦ eq_bot_of_vertexSet_empty ((Set.ncard_eq_zero h.finite_vertexSet).mp h0)⟩
theorem of_isCycleGraph {G C : Graph α β} (hCG : C ≤ G) (hC : IsCycleGraph C) :
    IsSachsSubgraph G C := ⟨hCG, hC.finite_vertexSet, hC.finite_edgeSet, fun K ↦ Or.inr (by
  rwa [hC.connected.ext_of_isClosedSubgraph K.property.isClosedSubgraph K.property.nonempty])⟩
theorem of_isIsolatedEdgeGraph {G C : Graph α β} (hCG : C ≤ G) (hC : IsIsolatedEdgeGraph C) :
    IsSachsSubgraph G C := ⟨hCG, hC.finite_vertexSet, hC.finite_edgeSet, fun K ↦ Or.inl (by
  rwa [hC.connected.ext_of_isClosedSubgraph K.property.isClosedSubgraph K.property.nonempty])⟩
theorem two_le_ncard_vertexSet_component {G S : Graph α β} (h : IsSachsSubgraph G S)
    (K : S.ConnectedComponent) : 2 ≤ V(K.1).ncard := by
  rcases h.component_mem K with hi | hc
  · rw [hi.ncard_vertexSet]
  · exact hc.two_le_ncard_vertexSet
theorem ncard_vertexSet_component_le {G S : Graph α β} (h : IsSachsSubgraph G S)
    (K : S.ConnectedComponent) : V(K.1).ncard ≤ V(S).ncard :=
  Set.ncard_le_ncard K.property.le.vertexSet_mono h.finite_vertexSet
theorem eq_of_ncard_vertexSet_component_eq {G S : Graph α β} (h : IsSachsSubgraph G S)
    {K : S.ConnectedComponent} (heq : V(K.1).ncard = V(S).ncard) : K.1 = S :=
  K.property.isInducedSubgraph.ext_of_vertexSet
    (Set.eq_of_subset_of_ncard_le K.property.le.vertexSet_mono heq.ge h.finite_vertexSet)
/-- Structural trichotomy for Sachs subgraphs: either all components are isolated edges, or `S`
is a single cycle graph, or every cycle component has order strictly less than `V(S).ncard`. -/
theorem trichotomy {G S : Graph α β} (hS : IsSachsSubgraph G S) :
    (∀ K : S.ConnectedComponent, IsIsolatedEdgeGraph K.1) ∨ IsCycleGraph S ∨
      ((∃ K : S.ConnectedComponent, IsCycleGraph K.1) ∧
        ∀ K : S.ConnectedComponent, IsCycleGraph K.1 → V(K.1).ncard < V(S).ncard) := by
  by_cases hall : ∀ K : S.ConnectedComponent, IsIsolatedEdgeGraph K.1
  · exact Or.inl hall
  · push Not at hall; obtain ⟨K₀, hK₀⟩ := hall
    have hK₀_cyc : IsCycleGraph K₀.1 := (hS.component_mem K₀).resolve_left hK₀
    by_cases heq : V(K₀.1).ncard = V(S).ncard
    · exact Or.inr (Or.inl ((hS.eq_of_ncard_vertexSet_component_eq heq) ▸ hK₀_cyc))
    · refine Or.inr (Or.inr ⟨⟨K₀, hK₀_cyc⟩, fun K _ ↦
        lt_of_le_of_ne (hS.ncard_vertexSet_component_le K) fun hKe ↦ ?_⟩)
      obtain ⟨x, hx⟩ := K₀.property.nonempty
      exact heq ((Graph.ConnectedComponent.eq_of_mem_of_mem
        ((hS.eq_of_ncard_vertexSet_component_eq hKe).symm ▸ K₀.property.le.vertexSet_mono hx)
        hx) ▸ hKe)
end IsSachsSubgraph

theorem component_disjoint_vertexSet {S : Graph α β} {K₁ K₂ : S.ConnectedComponent}
    (hne : K₁ ≠ K₂) : Disjoint V(K₁.1) V(K₂.1) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (Graph.ConnectedComponent.eq_of_mem_of_mem hx₁ hx₂)
theorem component_disjoint_edgeSet {S : Graph α β} {K₁ K₂ : S.ConnectedComponent}
    (hne : K₁ ≠ K₂) : Disjoint E(K₁.1) E(K₂.1) :=
  Set.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨x, _, hx⟩ := K₁.1.exists_isLink_of_mem_edgeSet he₁
    exact hne (Graph.ConnectedComponent.eq_of_mem_of_mem hx.left_mem
      (((K₂.property.le.isLink_iff he₂).mpr (hx.mono K₁.property.le)).left_mem))
theorem ncard_vertexSet_eq_sum_components (S : Graph α β) [Finite V(S)]
    [Fintype S.ConnectedComponent] : V(S).ncard = ∑ K : S.ConnectedComponent, V(K.1).ncard := by
  classical
  have : Fintype V(S) := Fintype.ofFinite V(S)
  have : ∀ K : S.ConnectedComponent, Fintype V(K.1) := fun K ↦
    ((Set.toFinite V(S)).subset K.property.le.vertexSet_mono).fintype
  let f : (Σ K : S.ConnectedComponent, V(K.1)) → V(S) :=
    fun p ↦ ⟨p.2.1, p.1.property.le.vertexSet_mono p.2.2⟩
  have hf_bij : Function.Bijective f := ⟨fun ⟨K₁, x₁, hx₁⟩ ⟨K₂, x₂, hx₂⟩ hp ↦ by
    have hval : x₁ = x₂ := congrArg Subtype.val hp
    obtain rfl : K₁ = K₂ := Graph.ConnectedComponent.eq_of_mem_of_mem hx₁ (hval ▸ hx₂)
    subst hval; rfl,
    fun x ↦ ⟨⟨S.connectedComponentOf x.1 x.2, ⟨x.1, S.mem_vertexSet_connectedComponentOf_self x.2⟩⟩,
      rfl⟩⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf_bij),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun K _ ↦ by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- The finite set of Sachs subgraphs of `G` of order `i`. -/
noncomputable def sachsSubgraphs (G : Graph α β) [Finite V(G)] [Finite E(G)] (i : ℕ) :
    Finset (Graph α β) :=
  @Finset.filter (Graph α β) (fun S ↦ IsSachsSubgraph G S ∧ V(S).ncard = i) (Classical.decPred _)
    (@Finset.image (Finset α × Finset β) (Graph α β) (Classical.decEq _)
      (fun p ↦ (G.induce (p.1 : Set α)).restrict (p.2 : Set β))
      ((Set.toFinite V(G)).toFinset.powerset ×ˢ (Set.toFinite E(G)).toFinset.powerset))
theorem sachsSubgraphs_def (G : Graph α β) [Finite V(G)] [Finite E(G)] (i : ℕ) :
    sachsSubgraphs G i = @Finset.filter (Graph α β) (fun S ↦ IsSachsSubgraph G S ∧ V(S).ncard = i)
      (Classical.decPred _) (@Finset.image (Finset α × Finset β) (Graph α β) (Classical.decEq _)
        (fun p ↦ (G.induce (p.1 : Set α)).restrict (p.2 : Set β))
        ((Set.toFinite V(G)).toFinset.powerset ×ˢ (Set.toFinite E(G)).toFinset.powerset)) := (rfl)
@[simp]
theorem mem_sachsSubgraphs {G : Graph α β} [Finite V(G)] [Finite E(G)] {i : ℕ} {S : Graph α β} :
    S ∈ sachsSubgraphs G i ↔ IsSachsSubgraph G S ∧ V(S).ncard = i := by
  let _ := Classical.decEq (Graph α β)
  let _ := Classical.decPred (fun S : Graph α β ↦ IsSachsSubgraph G S ∧ V(S).ncard = i)
  rw [sachsSubgraphs_def, Finset.mem_filter, Finset.mem_image, and_iff_right_iff_imp]
  rintro ⟨hS, _⟩
  refine ⟨(hS.finite_vertexSet.toFinset, hS.finite_edgeSet.toFinset),
    Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr fun x hx ↦ ?_,
      Finset.mem_powerset.mpr fun e he ↦ ?_⟩, by simp [← eq_induce_restrict_of_le hS.le]⟩
  · exact (Set.toFinite V(G)).mem_toFinset.mpr
      (hS.le.vertexSet_mono (hS.finite_vertexSet.mem_toFinset.mp hx))
  · exact (Set.toFinite E(G)).mem_toFinset.mpr
      (hS.le.edgeSet_mono (hS.finite_edgeSet.mem_toFinset.mp he))
@[simp]
theorem sachsSubgraphs_zero (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    sachsSubgraphs G 0 = {⊥} := by
  ext S; rw [mem_sachsSubgraphs, Finset.mem_singleton]
  exact ⟨fun ⟨hS, h0⟩ ↦ hS.eq_bot_iff_ncard_vertexSet_eq_zero.mpr h0,
    fun hb ↦ hb ▸ ⟨isSachsSubgraph_bot G, by simp⟩⟩
@[simp]
theorem sachsSubgraphs_one (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    sachsSubgraphs G 1 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro S hS; rw [mem_sachsSubgraphs] at hS
  obtain ⟨x, hx⟩ := (Set.ncard_pos hS.1.finite_vertexSet).mp (by omega)
  have := hS.1.two_le_ncard_vertexSet_component (S.connectedComponentOf x hx)
  have := hS.1.ncard_vertexSet_component_le (S.connectedComponentOf x hx); omega
theorem sachsSubgraphs_of_ncard_lt (G : Graph α β) [Finite V(G)] [Finite E(G)] {i : ℕ}
    (hi : V(G).ncard < i) : sachsSubgraphs G i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro S hS; rw [mem_sachsSubgraphs] at hS
  have := Set.ncard_le_ncard hS.1.le.vertexSet_mono (Set.toFinite V(G)); omega

end SachsSubgraphs

/-! ### Sachs Weight and Odd-Cycle Parity Laws -/

section SachsWeightAndParity

variable {α : Type u} {β : Type v}

namespace MixedMultigraph

/-- The signed Sachs weight $(-1)^{r(S)} \prod_{C \subset S} \nu(C)$ of a Sachs subgraph `S` in
`M` (isolated-edge components contribute factor `1`, returns `0` if infinitely many components). -/
noncomputable def sachsWeight (M : MixedMultigraph α β) (S : Graph α β) : ℂ :=
  @dite ℂ (Finite S.ConnectedComponent) (Classical.propDecidable _)
    (fun h ↦ let _instF : Fintype S.ConnectedComponent := @Fintype.ofFinite _ h
      (-1 : ℂ) ^ S.componentCount * ∏ C ∈ @Finset.filter S.ConnectedComponent
        (fun C ↦ IsCycleGraph C.1) (Classical.decPred _) (@Finset.univ _ _instF),
        (M.cycleGraphValue C.1 : ℂ)) (fun _ ↦ 0)
theorem sachsWeight_def (M : MixedMultigraph α β) (S : Graph α β) :
    M.sachsWeight S = @dite ℂ (Finite S.ConnectedComponent) (Classical.propDecidable _)
      (fun h ↦ let _instF : Fintype S.ConnectedComponent := @Fintype.ofFinite _ h
        (-1 : ℂ) ^ S.componentCount * ∏ C ∈ @Finset.filter S.ConnectedComponent
          (fun C ↦ IsCycleGraph C.1) (Classical.decPred _) (@Finset.univ _ _instF),
          (M.cycleGraphValue C.1 : ℂ)) (fun _ ↦ 0) := (rfl)
theorem sachsWeight_eq_prod (M : MixedMultigraph α β) (S : Graph α β)
    [Fintype S.ConnectedComponent]
    [DecidablePred (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1)] :
    M.sachsWeight S = (-1 : ℂ) ^ S.componentCount *
      ∏ C ∈ Finset.univ.filter (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1),
        (M.cycleGraphValue C.1 : ℂ) := by
  rw [sachsWeight_def, dite_eq_left (Finite.of_fintype S.ConnectedComponent),
    Subsingleton.elim (@Fintype.ofFinite S.ConnectedComponent (Finite.of_fintype _))
      ‹Fintype S.ConnectedComponent›,
    Subsingleton.elim (Classical.decPred (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1))
      ‹DecidablePred _›]
theorem sachsWeight_eq_prod_ite (M : MixedMultigraph α β) (S : Graph α β)
    [Fintype S.ConnectedComponent]
    [DecidablePred (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1)] :
    M.sachsWeight S = (-1 : ℂ) ^ S.componentCount * ∏ C : S.ConnectedComponent,
      if IsCycleGraph C.1 then (M.cycleGraphValue C.1 : ℂ) else 1 := by
  rw [M.sachsWeight_eq_prod, Finset.prod_filter]
@[simp]
theorem sachsWeight_bot (M : MixedMultigraph α β) : M.sachsWeight ⊥ = 1 := by
  have : Finite V((⊥ : Graph α β)) := (Graph.vertexSet_bot ▸ Set.finite_empty).to_subtype
  let _ := Fintype.ofFinite (⊥ : Graph α β).ConnectedComponent
  classical
  rw [M.sachsWeight_eq_prod, Graph.componentCount_bot, pow_zero, one_mul,
    Finset.filter_eq_empty_iff.mpr fun K _ _ ↦ by
      obtain ⟨x, hx⟩ := K.property.nonempty
      have hxbot : x ∈ V((⊥ : Graph α β)) := K.property.le.vertexSet_mono hx; simp at hxbot,
    Finset.prod_empty]
theorem sachsWeight_ne_zero (M : MixedMultigraph α β) {S : Graph α β}
    (hS : IsSachsSubgraph M.underlyingGraph S) : M.sachsWeight S ≠ 0 := by
  have := hS.finite_vertexSet.to_subtype; let _ := Fintype.ofFinite S.ConnectedComponent
  classical
  rw [M.sachsWeight_eq_prod]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun C hC ↦ ?_)
  exact Complex.ofReal_ne_zero.mpr
    (M.cycleGraphValue_ne_zero (C.property.le.trans hS.le) (Finset.mem_filter.mp hC).2)
theorem sachsWeight_of_isCycleGraph (M : MixedMultigraph α β) {C : Graph α β}
    (hC : IsCycleGraph C) : M.sachsWeight C = -(M.cycleGraphValue C : ℂ) := by
  have := hC.finite_vertexSet.to_subtype; let _ := Fintype.ofFinite C.ConnectedComponent
  classical
  rw [M.sachsWeight_eq_prod, Graph.componentCount_eq_one_iff.mpr hC.connected, pow_one]
  let K₀ : C.ConnectedComponent :=
    ⟨C, Graph.connected_iff_isConnectedComponentOf_self.mp hC.connected⟩
  have huniq : Finset.univ.filter (fun K : C.ConnectedComponent ↦ IsCycleGraph K.1) = {K₀} := by
    ext K; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ ↦ Subtype.ext (hC.connected.ext_of_isClosedSubgraph
      K.property.isClosedSubgraph K.property.nonempty), fun hK ↦ hK ▸ hC⟩
  rw [huniq, Finset.prod_singleton]; ring
theorem sachsWeight_of_isIsolatedEdgeGraph (M : MixedMultigraph α β) {C : Graph α β}
    (hC : IsIsolatedEdgeGraph C) : M.sachsWeight C = -1 := by
  have := hC.finite_vertexSet.to_subtype; let _ := Fintype.ofFinite C.ConnectedComponent
  classical
  rw [M.sachsWeight_eq_prod, Graph.componentCount_eq_one_iff.mpr hC.connected, pow_one,
    Finset.filter_eq_empty_iff.mpr fun K _ hK ↦
      ((hC.connected.ext_of_isClosedSubgraph K.property.isClosedSubgraph
        K.property.nonempty) ▸ hK).not_isIsolatedEdgeGraph hC, Finset.prod_empty, mul_one]
theorem sachsWeight_of_all_isolatedEdges (M : MixedMultigraph α β) {S : Graph α β}
    (hV : V(S).Finite) (hall : ∀ K : S.ConnectedComponent, IsIsolatedEdgeGraph K.1) :
    M.sachsWeight S = (-1 : ℂ) ^ S.componentCount ∧
      M.sachsWeight S = (-1 : ℂ) ^ (V(S).ncard / 2) := by
  have := hV.to_subtype; let _ := Fintype.ofFinite S.ConnectedComponent
  classical
  have hw : M.sachsWeight S = (-1 : ℂ) ^ S.componentCount := by
    rw [M.sachsWeight_eq_prod, Finset.filter_eq_empty_iff.mpr
      fun K _ hK ↦ hK.not_isIsolatedEdgeGraph (hall K), Finset.prod_empty, mul_one]
  have hord : V(S).ncard = 2 * S.componentCount := by
    rw [ncard_vertexSet_eq_sum_components S,
      Finset.sum_congr rfl fun K _ ↦ (hall K).ncard_vertexSet, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, mul_comm, Graph.componentCount_def, Nat.card_eq_fintype_card]
  exact ⟨hw, by rw [hw, hord, Nat.mul_div_right _ (by decide)]⟩
theorem sachsWeight_ofGraph (G : Graph α β) [G.Loopless] {S : Graph α β}
    (hS : IsSachsSubgraph G S) [Fintype S.ConnectedComponent]
    [DecidablePred (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1)] :
    (ofGraph G).sachsWeight S = (-1 : ℂ) ^ S.componentCount *
      (2 : ℂ) ^ (Finset.univ.filter
        (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1)).card := by
  rw [(ofGraph G).sachsWeight_eq_prod, ← Finset.prod_const]
  refine congrArg (fun z ↦ (-1 : ℂ) ^ S.componentCount * z) (Finset.prod_congr rfl fun C hC ↦ ?_)
  rw [ofGraph_cycleGraphValue G (C.property.le.trans hS.le) (Finset.mem_filter.mp hC).2]; norm_num
theorem sachsWeight_eq_of_isLink_weights {M₁ M₂ : MixedMultigraph α β} {S : Graph α β}
    (h₁ : S ≤ M₁.underlyingGraph) (h₂ : S ≤ M₂.underlyingGraph) (hV : V(S).Finite)
    (hwt : ∀ ⦃e x y⦄, S.IsLink e x y → M₁.edgeWeight e x y = M₂.edgeWeight e x y) :
    M₁.sachsWeight S = M₂.sachsWeight S := by
  have := hV.to_subtype; let _ := Fintype.ofFinite S.ConnectedComponent
  classical
  rw [M₁.sachsWeight_eq_prod, M₂.sachsWeight_eq_prod]
  refine congrArg (fun z ↦ (-1 : ℂ) ^ S.componentCount * z) (Finset.prod_congr rfl fun C hC ↦ ?_)
  rw [cycleGraphValue_eq_of_isLink_weights (C.property.le.trans h₁)
    (C.property.le.trans h₂) (Finset.mem_filter.mp hC).2 fun _ _ _ hl ↦ hwt (hl.mono C.property.le)]

end MixedMultigraph

private theorem sum_mod_two_eq_card_filter_odd {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∑ x ∈ s, f x) % 2 = (s.filter (fun x ↦ Odd (f x))).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]
    split_ifs with hodd
    · rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.add_mod, ih, Nat.odd_iff.mp hodd]; omega
    · rw [Nat.add_mod, ih, Nat.even_iff.mp (Nat.not_odd_iff_even.mp hodd), zero_add, Nat.mod_mod]

theorem IsSachsSubgraph.ncard_vertexSet_mod_two_eq_card_oddCycles {G S : Graph α β}
    (hS : IsSachsSubgraph G S) [Fintype S.ConnectedComponent]
    [DecidablePred (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1 ∧ Odd V(C.1).ncard)] :
    V(S).ncard % 2 = (Finset.univ.filter fun C : S.ConnectedComponent ↦
      IsCycleGraph C.1 ∧ Odd V(C.1).ncard).card % 2 := by
  have := hS.finite_vertexSet.to_subtype
  rw [ncard_vertexSet_eq_sum_components S, sum_mod_two_eq_card_filter_odd]
  refine congrArg (· % 2) (congrArg Finset.card ?_)
  ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hodd ↦ ⟨?_, hodd⟩, fun h ↦ h.2⟩
  rcases hS.component_mem C with hi | hc
  · rw [hi.ncard_vertexSet] at hodd; exact absurd hodd (by decide)
  · exact hc
/-- If a Sachs subgraph `S` has even order, then the number of odd-order cycle components of `S`
is even. -/
theorem even_card_oddCycles_of_even_order {G S : Graph α β} (hS : IsSachsSubgraph G S)
    [Fintype S.ConnectedComponent]
    [DecidablePred (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1 ∧ Odd V(C.1).ncard)]
    (heven : Even V(S).ncard) : Even (Finset.univ.filter fun C : S.ConnectedComponent ↦
      IsCycleGraph C.1 ∧ Odd V(C.1).ncard).card := by
  rw [Nat.even_iff, ← hS.ncard_vertexSet_mod_two_eq_card_oddCycles]; exact Nat.even_iff.mp heven
/-- If a Sachs subgraph `S` has odd order, then the number of odd-order cycle components of `S` is
odd. -/
theorem odd_card_oddCycles_of_odd_order {G S : Graph α β} (hS : IsSachsSubgraph G S)
    [Fintype S.ConnectedComponent]
    [DecidablePred (fun C : S.ConnectedComponent ↦ IsCycleGraph C.1 ∧ Odd V(C.1).ncard)]
    (hodd : Odd V(S).ncard) : Odd (Finset.univ.filter fun C : S.ConnectedComponent ↦
      IsCycleGraph C.1 ∧ Odd V(C.1).ncard).card := by
  rw [Nat.odd_iff, ← hS.ncard_vertexSet_mod_two_eq_card_oddCycles]; exact Nat.odd_iff.mp hodd
private theorem ncard_oddCycles_eq_card {S : Graph α β} [Fintype S.ConnectedComponent]
    [DecidablePred fun C : S.ConnectedComponent ↦ IsCycleGraph C.1 ∧ Odd V(C.1).ncard] :
    {C : S.ConnectedComponent | IsCycleGraph C.1 ∧ Odd V(C.1).ncard}.ncard =
      (Finset.univ.filter fun C : S.ConnectedComponent ↦
        IsCycleGraph C.1 ∧ Odd V(C.1).ncard).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext C; simp
/-- `Set.ncard` form of `even_card_oddCycles_of_even_order` without typeclass parameters. -/
theorem even_ncard_oddCycles_of_even_order {G S : Graph α β} (hS : IsSachsSubgraph G S)
    (heven : Even V(S).ncard) :
    Even {C : S.ConnectedComponent | IsCycleGraph C.1 ∧ Odd V(C.1).ncard}.ncard := by
  have := hS.finite_vertexSet.to_subtype; let _ := Fintype.ofFinite S.ConnectedComponent
  classical
  rw [ncard_oddCycles_eq_card]; exact even_card_oddCycles_of_even_order hS heven
/-- `Set.ncard` form of `odd_card_oddCycles_of_odd_order` without typeclass parameters. -/
theorem odd_ncard_oddCycles_of_odd_order {G S : Graph α β} (hS : IsSachsSubgraph G S)
    (hodd : Odd V(S).ncard) :
    Odd {C : S.ConnectedComponent | IsCycleGraph C.1 ∧ Odd V(C.1).ncard}.ncard := by
  have := hS.finite_vertexSet.to_subtype; let _ := Fintype.ofFinite S.ConnectedComponent
  classical
  rw [ncard_oddCycles_eq_card]; exact odd_card_oddCycles_of_odd_order hS hodd

end SachsWeightAndParity

end Papers.arxiv_2206_12777
