module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Combinatorics.SpectralGraph.EdgeExpander
public import Papers.arxiv_2201_01436.QueryModel
public import Papers.arxiv_2201_01436.TameSimulation

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 & Appendix A: Adversarial $\Omega(\log n)$ Lower Bound Against $O(n)$-Query Algorithms

Formalization under standard Lean axioms of Appendix A (expander exit distances, Lemma 23) and
Section 3 (Figure 1 adversary `Adv`, Lemmas 8–12, Corollary 13, Lemma 14, Corollary 15,
Lemmas 16–17, and the $\Omega(\log n)$ inapproximability theorem against deterministic
$O(n)$-query metric $1$-median algorithms) from Ching-Lueh Chang, *Deterministic metric $1$-median
selection with very few queries* (`arXiv:2201.01436`).

## Main definitions

* `Papers.arxiv_2201_01436.graphMetricSpace`: shortest-walk `MetricSpace` induced by a connected
  simple graph $G$.
* `Papers.arxiv_2201_01436.AdvState`, `Papers.arxiv_2201_01436.advInit`,
  `Papers.arxiv_2201_01436.pruneGraph`, `Papers.arxiv_2201_01436.advStep`,
  `Papers.arxiv_2201_01436.badVertices`: Figure 1 adversary `Adv` (,
  lines 809–837) and heavy-degree vertex set `Bad` (lines 1030–1038).
* `Papers.arxiv_2201_01436.OracleAlg.truncate`,
  `Papers.arxiv_2201_01436.padWithStarQueries`: query-budget truncation and post-output
  star-query padding (lines 951–953).

## Main results

* `Papers.arxiv_2201_01436.expander_sum_dist_compl_le`: Appendix A Lemma 23
  (, lines 1766–1772).
* `Papers.arxiv_2201_01436.adv_expander_le_curr`: Lemma 8.
* `Papers.arxiv_2201_01436.adv_answers_eq_final_dist`: Lemma 9.
* `Papers.arxiv_2201_01436.walkGraph_degree_le_two`,
  `Papers.arxiv_2201_01436.advStep_perm_degree_le_add_two`: Lemma 10.
* `Papers.arxiv_2201_01436.adv_output_sum_dist_ge`: Lemma 11.
* `Papers.arxiv_2201_01436.adv_dist_eq_one_of_notMem_badVertices`: Lemma 12.
* `Papers.arxiv_2201_01436.adv_sum_dist_good_le`: Corollary 13.
* `Papers.arxiv_2201_01436.adv_shortest_walk_at_most_one_nonperm`: Lemma 14.
* `Papers.arxiv_2201_01436.advStep_card_perm_edgeFinset_le_succ`: Corollary 15.
* `Papers.arxiv_2201_01436.adv_two_mul_card_badVertices_le`: Lemma 16.
* `Papers.arxiv_2201_01436.adv_good_point_sum_dist_le`: Lemma 17.
* `Papers.arxiv_2201_01436.not_approx_log_of_isBigO_linear_queries`,
  `Papers.arxiv_2201_01436.not_approx_log_of_isBigO_linear_queries_freeM`: Theorem 18
  (lines 1324–1336), both for `OracleAlg` / `MetricQueryAlg` and directly for `Cslib.FreeM`.
-/

public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2201_01436

/-! ### 1. Appendix A: Expander Existence, Exit Distances, and Graph Metric -/

/-- Appendix A (`median_lower_bound_few_queries.tex:1742-1761`): unconditional existence of a
constant even degree `d ≥ 1`, expansion constant `α ∈ (0, 1)`, and threshold `N₀` such that every
finite ground set `M` with `N₀ ≤ Fintype.card M` carries a `(d, α)`-edge expander `Gexp`. -/
theorem exists_constant_degree_edge_expander :
    ∃ (d : ℕ) (α : ℝ) (N₀ : ℕ),
      1 ≤ d ∧ Even d ∧ 0 < α ∧ α < 1 ∧
      ∀ (M : Type*) [Fintype M], N₀ ≤ Fintype.card M →
        ∃ Gexp : SimpleGraph M, PaperLib.SimpleGraph.IsEdgeExpander Gexp d α :=
  PaperLib.SimpleGraph.exists_isEdgeExpander_all_orders

/-- **Lemma 23 (Appendix A)** (,
`median_lower_bound_few_queries.tex:1766-1772`): in any `(d, α)`-edge expander `Gexp` on `M`, for
every nonempty `U ⊆ M` of size `2 * #U ≤ Fintype.card M`,
`∑ x ∈ U, d_{Gexp}(x, M \ U) ≤ (1 / α) * |U| = O(|U|)`. -/
theorem expander_sum_dist_compl_le {M : Type*} [Fintype M] [DecidableEq M]
    {Gexp : SimpleGraph M} {d : ℕ} {α : ℝ}
    (hG : PaperLib.SimpleGraph.IsEdgeExpander Gexp d α) {U : Finset M}
    (_hUne : U.Nonempty) (hU : 2 * #U ≤ Fintype.card M) :
    (∑ x ∈ U, (PaperLib.SimpleGraph.vertexSetDist Gexp x (Finset.univ \ U) : ℝ)) ≤
      (1 / α) * (#U : ℝ) :=
  hG.sum_vertexSetDist_compl_le hU

/-- Shortest-walk `MetricSpace` on `M` induced by a connected undirected simple graph `G`
(`median_lower_bound_few_queries.tex:204`). -/
@[instance_reducible]
noncomputable def graphMetricSpace {M : Type*} {G : SimpleGraph M} (hG : G.Connected) :
    MetricSpace M where
  dist x y := (G.dist x y : ℝ)
  dist_self x := by simp
  dist_comm x y := by rw [G.dist_comm]
  dist_triangle x y z := by exact_mod_cast hG.dist_triangle (u := x) (v := y) (w := z)
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    have hpos : 0 < G.dist x y := hG.pos_dist_of_ne hne
    have hzero : G.dist x y = 0 := by exact_mod_cast h
    omega

@[simp]
theorem dist_graphMetricSpace {M : Type*} {G : SimpleGraph M} (hG : G.Connected) (x y : M) :
    @dist M (graphMetricSpace hG).toDist x y = (G.dist x y : ℝ) := by
  rfl

@[simp]
theorem medianCost_graphMetricSpace {M : Type*} [Fintype M] {G : SimpleGraph M}
    (hG : G.Connected) (x : M) :
    @medianCost M (graphMetricSpace hG) _ x = ∑ y : M, (G.dist x y : ℝ) := by
  rw [@medianCost_eq_sum M (graphMetricSpace hG)]
  rfl

/-! ### 2. Spanning Graph of a Shortest Walk and Lemma 10 -/

/-- Spanning simple graph on `M` consisting of the edges traversed by a walk `p : G.Walk a b`. -/
def walkGraph {M : Type*} {G : SimpleGraph M} {a b : M} (p : G.Walk a b) : SimpleGraph M where
  Adj x y := s(x, y) ∈ p.edges
  symm := ⟨fun x y h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun x h ↦ G.not_isDiag_of_mem_edgeSet (p.edges_subset_edgeSet h) rfl⟩

@[simp]
theorem walkGraph_adj {M : Type*} {G : SimpleGraph M} {a b : M} (p : G.Walk a b) (x y : M) :
    (walkGraph p).Adj x y ↔ s(x, y) ∈ p.edges :=
  Iff.rfl

/-- Every edge of `walkGraph p` belongs to the ambient graph `G`. -/
theorem walkGraph_le {M : Type*} {G : SimpleGraph M} {a b : M} (p : G.Walk a b) :
    walkGraph p ≤ G :=
  fun _ _ h ↦ G.mem_edgeSet.mp (p.edges_subset_edgeSet h)

/-- If all edges of `p : G.Walk a b` lie in `H`, then `H.dist a b ≤ p.length`. -/
theorem dist_le_length_of_walkGraph_le {M : Type*} {G H : SimpleGraph M} {a b : M}
    (p : G.Walk a b) (h : walkGraph p ≤ H) : H.dist a b ≤ p.length := by
  suffices ∃ q : H.Walk a b, q.length = p.length by
    obtain ⟨q, hq⟩ := this
    exact hq ▸ H.dist_le q
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons u v w _ tail ih =>
    have huv : H.Adj u v := h List.mem_cons_self
    obtain ⟨q', hq'⟩ := ih fun _ _ hm ↦ h (List.mem_cons_of_mem _ hm)
    exact ⟨.cons huv q', by simp [hq']⟩

/-- Every shortest walk `p : G.Walk a b` (`p.length = G.dist a b`) is a simple path (no repeated
vertices in `p.support`). -/
theorem support_nodup_of_length_eq_dist {M : Type*} {G : SimpleGraph M} {a b : M}
    (p : G.Walk a b) (hp : p.length = G.dist a b) : p.support.Nodup := by
  induction p with
  | nil => simp
  | @cons u v w hadj tail ih =>
    simp only [SimpleGraph.Walk.length_cons] at hp
    have hreach : G.Reachable v w := tail.reachable
    obtain ⟨q₀, hq₀⟩ := hreach.exists_walk_length_eq_dist
    have hle1 : tail.length ≤ G.dist v w := by
      have := G.dist_le (SimpleGraph.Walk.cons hadj q₀)
      simp only [SimpleGraph.Walk.length_cons, hq₀] at this
      omega
    have htail_eq : tail.length = G.dist v w := le_antisymm hle1 (G.dist_le tail)
    have hu_not : u ∉ tail.support := by
      classical
      intro hu
      have hdrop := G.dist_le (tail.dropUntil u hu)
      have hlen : (tail.takeUntil u hu).length + (tail.dropUntil u hu).length = tail.length := by
        rw [← SimpleGraph.Walk.length_append, tail.take_spec hu]
      omega
    rw [SimpleGraph.Walk.support_cons]
    exact List.nodup_cons.mpr ⟨hu_not, ih htail_eq⟩

private lemma degree_congr {M : Type*} (H : SimpleGraph M) (v : M)
    (f₁ f₂ : Fintype (H.neighborSet v)) :
    @SimpleGraph.degree M H v f₁ = @SimpleGraph.degree M H v f₂ := by
  simp only [SimpleGraph.degree]
  congr!

private lemma degree_congr_eq {M : Type*} {H₁ H₂ : SimpleGraph M} (h : H₁ = H₂) (v : M)
    (f₁ : Fintype (H₁.neighborSet v)) (f₂ : Fintype (H₂.neighborSet v)) :
    @SimpleGraph.degree M H₁ v f₁ = @SimpleGraph.degree M H₂ v f₂ := by
  subst h
  exact degree_congr H₁ v f₁ f₂

private lemma edgeFinset_card_congr {M : Type*} {H₁ H₂ : SimpleGraph M} (h : H₁ = H₂)
    {f₁ : Fintype H₁.edgeSet} {f₂ : Fintype H₂.edgeSet} :
    #(@SimpleGraph.edgeFinset M H₁ f₁) = #(@SimpleGraph.edgeFinset M H₂ f₂) := by
  subst h
  simp only [SimpleGraph.edgeFinset]
  congr!

private lemma walkGraph_degree_aux {M : Type*} [Finite M]
    {G : SimpleGraph M} {a b : M} (p : G.Walk a b) (hnd : p.support.Nodup) :
    (∀ [(walkGraph p).LocallyFinite], (walkGraph p).degree a ≤ 1) ∧
    (∀ [(walkGraph p).LocallyFinite] (x : M), (walkGraph p).degree x ≤ 2) := by
  classical
  cases nonempty_fintype M
  induction p with
  | @nil u =>
    refine ⟨fun {lf} ↦ ?_, fun {lf} x ↦ ?_⟩
    · have hempty : (walkGraph (SimpleGraph.Walk.nil : G.Walk u u)).neighborFinset u = ∅ := by
        ext y; simp
      have h0 : #((walkGraph (SimpleGraph.Walk.nil : G.Walk u u)).neighborFinset u) ≤ 1 := by
        simp [hempty]
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h0
      exact (degree_congr _ u (lf u) _).trans_le h0
    · have hempty : (walkGraph (SimpleGraph.Walk.nil : G.Walk u u)).neighborFinset x = ∅ := by
        ext y; simp
      have h0 : #((walkGraph (SimpleGraph.Walk.nil : G.Walk u u)).neighborFinset x) ≤ 2 := by
        simp [hempty]
      rw [SimpleGraph.card_neighborFinset_eq_degree] at h0
      exact (degree_congr _ x (lf x) _).trans_le h0
  | @cons u v w hadj tail ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    rcases hnd with ⟨hu_not, htail_nd⟩
    obtain ⟨ih_start, ih_all⟩ := ih htail_nd
    have hsub_u : (walkGraph (SimpleGraph.Walk.cons hadj tail)).neighborFinset u ⊆ {v} := by
      intro y hy
      rw [SimpleGraph.mem_neighborFinset, walkGraph_adj, SimpleGraph.Walk.edges_cons,
        List.mem_cons] at hy
      rcases hy with heq | htail
      · have hpair := Sym2.eq_iff.mp heq
        rcases hpair with ⟨-, rfl⟩ | ⟨rfl, -⟩
        · exact mem_singleton_self y
        · exact absurd rfl (G.ne_of_adj hadj)
      · exact absurd (tail.fst_mem_support_of_mem_edges htail) hu_not
    have hc_u : #((walkGraph (SimpleGraph.Walk.cons hadj tail)).neighborFinset u) ≤ 1 :=
      (card_le_card hsub_u).trans (card_singleton v).le
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc_u
    have hdeg_u : ∀ [lf : (walkGraph (SimpleGraph.Walk.cons hadj tail)).LocallyFinite],
        (walkGraph (SimpleGraph.Walk.cons hadj tail)).degree u ≤ 1 := fun {lf} ↦
      (degree_congr _ u (lf u) _).trans_le hc_u
    refine ⟨hdeg_u, fun {lf} x ↦ ?_⟩
    by_cases hxu : x = u
    · subst hxu
      exact hdeg_u.trans (by decide)
    · have hcx : #(@SimpleGraph.neighborFinset M (walkGraph (SimpleGraph.Walk.cons hadj tail)) x
          (Subtype.fintype _)) ≤ 2 := by
        by_cases hxv : x = v
        · subst hxv
          have hsub_v : @SimpleGraph.neighborFinset M
              (walkGraph (SimpleGraph.Walk.cons hadj tail)) x (Subtype.fintype _) ⊆
              insert u ((walkGraph tail).neighborFinset x) := by
            intro y hy
            rw [SimpleGraph.mem_neighborFinset, walkGraph_adj, SimpleGraph.Walk.edges_cons,
              List.mem_cons] at hy
            rcases hy with heq' | htail
            · rcases Sym2.eq_iff.mp heq' with ⟨h1, -⟩ | ⟨-, rfl⟩
              · exact absurd h1 hxu
              · exact mem_insert_self y _
            · exact mem_insert_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr htail)
          have h1 : #((walkGraph tail).neighborFinset x) ≤ 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact ih_start
          exact (card_le_card hsub_v).trans ((card_insert_le _ _).trans (by omega))
        · have hsub_x : @SimpleGraph.neighborFinset M
              (walkGraph (SimpleGraph.Walk.cons hadj tail)) x (Subtype.fintype _) ⊆
              (walkGraph tail).neighborFinset x := by
            intro y hy
            rw [SimpleGraph.mem_neighborFinset, walkGraph_adj, SimpleGraph.Walk.edges_cons,
              List.mem_cons] at hy
            rcases hy with heq' | htail
            · rcases Sym2.eq_iff.mp heq' with ⟨h1, -⟩ | ⟨h1, -⟩
              · exact absurd h1 hxu
              · exact absurd h1 hxv
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr htail
          have h2 : #((walkGraph tail).neighborFinset x) ≤ 2 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact ih_all x
          exact (card_le_card hsub_x).trans h2
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hcx
      exact (degree_congr _ x (lf x) _).trans_le hcx

/-- **Lemma 10 (walk form)** (,
`median_lower_bound_few_queries.tex:935-944`): every simple path `p` contains at most two edges
incident to any vertex `v ∈ M`. -/
theorem walkGraph_degree_le_two {M : Type*} [Finite M] {G : SimpleGraph M} {a b : M}
    (p : G.Walk a b) (hnd : p.support.Nodup) [(walkGraph p).LocallyFinite] (v : M) :
    (walkGraph p).degree v ≤ 2 :=
  (walkGraph_degree_aux p hnd).2 v

/-! ### 3. Figure 1 Adversary `Adv` and Structural Invariants (Lemmas 8–10, 12–17) -/

/-- State `(G^{(i)}, G^{perm,(i)})` maintained by the Figure 1 adversary `Adv`
(, `median_lower_bound_few_queries.tex:809-837`). -/
@[ext]
structure AdvState (M : Type*) where
  /-- Current graph `G^{(i)}` on `M`. -/
  curr : SimpleGraph M
  /-- Accumulated graph `G^{perm,(i)}` of all edges marked permanent up to iteration `i`. -/
  perm : SimpleGraph M

/-- Initial state `(K_M, G^{exp})` of `Adv` (lines 1–3 of Figure 1). -/
def advInit {M : Type*} (Gexp : SimpleGraph M) : AdvState M where
  curr := ⊤
  perm := Gexp

/-- Lines 9–13 of Figure 1: remove from `curr` every non-permanent edge incident to any vertex `v`
whose permanent degree strictly exceeds `C`. -/
def pruneGraph {M : Type*} [Fintype M] (C : ℝ) (curr perm : SimpleGraph M) : SimpleGraph M where
  Adj u v := by
    classical
    exact curr.Adj u v ∧ (perm.Adj u v ∨ ((perm.degree u : ℝ) ≤ C ∧ (perm.degree v : ℝ) ≤ C))
  symm := ⟨fun u v h ↦ by
    classical
    exact ⟨h.1.symm, h.2.elim (fun hp ↦ Or.inl hp.symm) fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩⟩⟩
  loopless := ⟨fun u h ↦ by
    classical
    exact curr.loopless.irrefl u h.1⟩

private lemma pruneGraph_adj {M : Type*} [Fintype M] (C : ℝ) (curr perm : SimpleGraph M)
    [lf : perm.LocallyFinite] (u v : M) :
    (pruneGraph C curr perm).Adj u v ↔
      curr.Adj u v ∧ (perm.Adj u v ∨ ((perm.degree u : ℝ) ≤ C ∧ (perm.degree v : ℝ) ≤ C)) := by
  simp only [pruneGraph]
  rw [degree_congr perm u _ (lf u), degree_congr perm v _ (lf v)]

/-- Chosen shortest walk `P_i` from `a` to `b` in `s.curr` (line 6 of Figure 1). -/
noncomputable def advShortestWalk {M : Type*} (s : AdvState M) {a b : M}
    (h : s.curr.Reachable a b) : s.curr.Walk a b :=
  h.exists_walk_length_eq_dist.choose

/-- The length of `advShortestWalk s h` equals `s.curr.dist a b`. -/
@[simp]
theorem length_advShortestWalk {M : Type*} (s : AdvState M) {a b : M}
    (h : s.curr.Reachable a b) : (advShortestWalk s h).length = s.curr.dist a b :=
  h.exists_walk_length_eq_dist.choose_spec

/-- One iteration of Figure 1 adversary `Adv` (lines 5–13): pick a shortest `a`–`b` path `P` in
`s.curr`, answer with `P.length`, mark all edges of `P` as permanent, and delete non-permanent edges
incident to any vertex with permanent degree `> C`. -/
noncomputable def advStep {M : Type*} [Fintype M] (C : ℝ) (s : AdvState M) (q : M × M) :
    ℝ × AdvState M := by
  classical
  exact if h : s.curr.Reachable q.1 q.2 then
    let P := advShortestWalk s h
    let perm' := s.perm ⊔ walkGraph P
    ((P.length : ℝ), { curr := pruneGraph C s.curr perm', perm := perm' })
  else
    (0, s)

/-- Inductive invariant satisfied by every state `s` of `Adv` when initialized from `Gexp` with
degree `≤ C`. -/
structure AdvInvariant {M : Type*} [Fintype M] (Gexp : SimpleGraph M) (C : ℝ)
    (s : AdvState M) : Prop where
  /-- All edges of `Gexp` are permanent. -/
  expander_le_perm : Gexp ≤ s.perm
  /-- Every permanent edge survives in `s.curr`. -/
  perm_le_curr : s.perm ≤ s.curr
  /-- Every deleted edge `{u, v}` (`u ≠ v`) had all non-permanent edges stripped at `u` or `v`. -/
  missing_edge_saturated : ∀ u v : M, u ≠ v → ¬s.curr.Adj u v →
    (∀ w, s.curr.Adj u w → s.perm.Adj u w) ∨ (∀ w, s.curr.Adj v w → s.perm.Adj v w)
  /-- Any vertex exceeding degree `C` in `s.perm` has no remaining non-permanent edges. -/
  high_deg_saturated : ∀ v : M,
    (by classical exact C < (s.perm.degree v : ℝ)) → ∀ w, s.curr.Adj v w → s.perm.Adj v w
  /-- Every vertex has permanent degree at most `C + 2`. -/
  perm_deg_le : ∀ v : M, (by classical exact (s.perm.degree v : ℝ) ≤ C + 2)

/-- The initial state `advInit Gexp` satisfies `AdvInvariant Gexp C` whenever every vertex of `Gexp`
has degree at most `C`. -/
theorem advInvariant_init {M : Type*} [Fintype M] (Gexp : SimpleGraph M) {C : ℝ}
    (hdeg : ∀ v : M, (by classical exact (Gexp.degree v : ℝ) ≤ C)) :
    AdvInvariant Gexp C (advInit Gexp) where
  expander_le_perm := le_rfl
  perm_le_curr _ _ h := Gexp.ne_of_adj h
  missing_edge_saturated _ _ hne hnot := absurd hne hnot
  high_deg_saturated v hgt := by
    classical
    have hle := hdeg v
    exact absurd hgt (not_lt.mpr hle)
  perm_deg_le v := by
    have hle := hdeg v
    have heq : (by classical exact ((advInit Gexp).perm.degree v : ℝ)) =
        (by classical exact (Gexp.degree v : ℝ)) :=
      congrArg Nat.cast (degree_congr_eq rfl v _ _)
    linarith

/-- **Lemma 10 (adversary step form)** (,
`median_lower_bound_few_queries.tex:935-940`): each iteration of `Adv` increases the permanent
degree of any vertex `v ∈ M` by at most `2`. -/
theorem advStep_perm_degree_le_add_two {M : Type*} [Fintype M] (C : ℝ) (s : AdvState M)
    (q : M × M) [lf₁ : s.perm.LocallyFinite] [lf₂ : (advStep C s q).2.perm.LocallyFinite] (v : M) :
    (advStep C s q).2.perm.degree v ≤ s.perm.degree v + 2 := by
  classical
  by_cases hr : s.curr.Reachable q.1 q.2
  · let P := advShortestWalk s hr
    have hpeq : (advStep C s q).2.perm = s.perm ⊔ walkGraph P := by simp [advStep, hr, P]
    have hnd : P.support.Nodup := support_nodup_of_length_eq_dist P (length_advShortestWalk s hr)
    have hneigh : (s.perm ⊔ walkGraph P).neighborFinset v =
        s.perm.neighborFinset v ∪ (walkGraph P).neighborFinset v := by
      ext w
      simp [SimpleGraph.mem_neighborFinset]
    have hc : #((s.perm ⊔ walkGraph P).neighborFinset v) ≤ #(s.perm.neighborFinset v) + 2 := by
      rw [hneigh]
      have hp2 : #((walkGraph P).neighborFinset v) ≤ 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact walkGraph_degree_le_two P hnd v
      exact (card_union_le _ _).trans (by omega)
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at hc
    rw [degree_congr_eq hpeq v (lf₂ v) _, degree_congr s.perm v (lf₁ v) _]
    exact hc
  · have hpeq : (advStep C s q).2.perm = s.perm := by simp [advStep, hr]
    rw [degree_congr_eq hpeq v (lf₂ v) (lf₁ v)]
    omega

private lemma exists_decomp_of_mem_edges {M : Type*} {G : SimpleGraph M} {a b : M}
    (p : G.Walk a b) {e : Sym2 M} (he : e ∈ p.edges) :
    ∃ (x y : M) (_ : G.Adj x y) (p₁ : G.Walk a x) (p₂ : G.Walk y b),
      e = s(x, y) ∧ p.length = p₁.length + 1 + p₂.length := by
  induction p with
  | nil => simp at he
  | @cons u v w huv tail ih =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | htail
    · exact ⟨u, v, huv, .nil, tail, rfl, by simp [Nat.add_comm]⟩
    · obtain ⟨x, y, hxy, p₁, p₂, rfl, hlen⟩ := ih htail
      exact ⟨x, y, hxy, .cons huv p₁, p₂, rfl, by simp [hlen]; omega⟩

/-- **Lemma 14** (,
`median_lower_bound_few_queries.tex:1102-1105`): under `AdvInvariant`, every shortest walk `P` in
`s.curr` contains at most one edge not already in `s.perm`. -/
theorem adv_shortest_walk_at_most_one_nonperm {M : Type*} [Fintype M] {Gexp : SimpleGraph M}
    {C : ℝ} {s : AdvState M} (hinv : AdvInvariant Gexp C s) {a b : M} (P : s.curr.Walk a b)
    (hP : P.length = s.curr.dist a b) :
    ∀ e₁ ∈ P.edges, ∀ e₂ ∈ P.edges, e₁ ∉ s.perm.edgeSet → e₂ ∉ s.perm.edgeSet → e₁ = e₂ := by
  induction P with
  | nil => intro _ h; simp at h
  | @cons u v w huv tail ih =>
    simp only [SimpleGraph.Walk.length_cons] at hP
    obtain ⟨q₀, hq₀⟩ := tail.reachable.exists_walk_length_eq_dist
    have htail_eq : tail.length = s.curr.dist v w := le_antisymm
      (by
        have := s.curr.dist_le (SimpleGraph.Walk.cons huv q₀)
        simp only [SimpleGraph.Walk.length_cons, hq₀] at this
        omega)
      (s.curr.dist_le tail)
    have hno_both : s(u, v) ∉ s.perm.edgeSet → ∀ e ∈ tail.edges, e ∈ s.perm.edgeSet := by
      intro huv_np e he
      by_contra he_np
      obtain ⟨x, y, hxy, p₁, p₂, rfl, hlen⟩ := exists_decomp_of_mem_edges tail he
      have huy_ne : u ≠ y := by
        rintro rfl
        have := s.curr.dist_le p₂
        omega
      have huy_nadj : ¬s.curr.Adj u y := by
        intro hadj
        have := s.curr.dist_le (SimpleGraph.Walk.cons hadj p₂)
        simp only [SimpleGraph.Walk.length_cons] at this
        omega
      rcases hinv.missing_edge_saturated u y huy_ne huy_nadj with hsat_u | hsat_y
      · exact huv_np (hsat_u v huv)
      · exact he_np ((hsat_y x hxy.symm).symm)
    intro e₁ he₁ e₂ he₂ hn₁ hn₂
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he₁ he₂
    rcases he₁ with rfl | ht₁ <;> rcases he₂ with rfl | ht₂
    · rfl
    · exact absurd (hno_both hn₁ e₂ ht₂) hn₂
    · exact absurd (hno_both hn₂ e₁ ht₁) hn₁
    · exact ih htail_eq e₁ ht₁ e₂ ht₂ hn₁ hn₂

/-- **Corollary 15** (,
`median_lower_bound_few_queries.tex:1226-1236`): each iteration of `Adv` increases the number of
permanent edges by at most one. -/
theorem advStep_card_perm_edgeFinset_le_succ {M : Type*} [Fintype M] {Gexp : SimpleGraph M}
    {C : ℝ} {s : AdvState M} (hinv : AdvInvariant Gexp C s) (q : M × M)
    [Fintype s.perm.edgeSet] [Fintype (advStep C s q).2.perm.edgeSet] :
    #((advStep C s q).2.perm.edgeFinset) ≤ #(s.perm.edgeFinset) + 1 := by
  classical
  have hcongr : ∀ (H : SimpleGraph M) (f₁ f₂ : Fintype H.edgeSet),
      #(@SimpleGraph.edgeFinset M H f₁) = #(@SimpleGraph.edgeFinset M H f₂) :=
    fun _ _ _ ↦ by simp only [SimpleGraph.edgeFinset]; congr!
  by_cases hr : s.curr.Reachable q.1 q.2
  · let P := advShortestWalk s hr
    let s' := s.perm ⊔ walkGraph P
    have hstep_eq : (advStep C s q).2.perm = s' := by simp [advStep, hr, P, s']
    have hsub : s.perm.edgeFinset ⊆ s'.edgeFinset := fun e he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono le_sup_left he
    have hdiff_le : #(s'.edgeFinset \ s.perm.edgeFinset) ≤ 1 := by
      refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
      rcases mem_sdiff.mp he₁ with ⟨h1s', h1n⟩
      rcases mem_sdiff.mp he₂ with ⟨h2s', h2n⟩
      rw [SimpleGraph.mem_edgeFinset] at h1s' h1n h2s' h2n
      have hm1 : e₁ ∈ P.edges := by
        induction e₁ using Sym2.ind with
        | _ x y => exact ((SimpleGraph.sup_adj _ _ _ _).mp h1s').resolve_left h1n
      have hm2 : e₂ ∈ P.edges := by
        induction e₂ using Sym2.ind with
        | _ x y => exact ((SimpleGraph.sup_adj _ _ _ _).mp h2s').resolve_left h2n
      exact adv_shortest_walk_at_most_one_nonperm hinv P (length_advShortestWalk s hr)
        e₁ hm1 e₂ hm2 h1n h2n
    have hs'_le : #(s'.edgeFinset) ≤ #(s.perm.edgeFinset) + 1 := by
      have hcard_le := card_le_card hsub
      have hsd := card_sdiff_of_subset hsub
      omega
    have hlhs : #((advStep C s q).2.perm.edgeFinset) = #(s'.edgeFinset) :=
      edgeFinset_card_congr hstep_eq
    have hrhs : #(s.perm.edgeFinset) = #(@SimpleGraph.edgeFinset M s.perm (Subtype.fintype _)) :=
      edgeFinset_card_congr rfl
    omega
  · have hstep_eq : (advStep C s q).2.perm = s.perm := by simp [advStep, hr]
    have hlhs : #((advStep C s q).2.perm.edgeFinset) = #(s.perm.edgeFinset) :=
      edgeFinset_card_congr hstep_eq
    omega

/-- Single-step preservation and monotonicity of `Adv`: `advStep C s q` preserves `AdvInvariant`,
shrinks `curr`, enlarges `perm`, and records an answer agreeing with `curr.dist q.1 q.2` and bounded
below by `perm'.dist q.1 q.2`. -/
theorem advStep_spec {M : Type*} [Fintype M] {Gexp : SimpleGraph M} (hconn : Gexp.Connected)
    {C : ℝ} {s : AdvState M} (hinv : AdvInvariant Gexp C s) (q : M × M) :
    let res := advStep C s q
    AdvInvariant Gexp C res.2 ∧
      s.perm ≤ res.2.perm ∧
      res.2.curr ≤ s.curr ∧
      res.1 = (s.curr.dist q.1 q.2 : ℝ) ∧
      res.2.perm.dist q.1 q.2 ≤ s.curr.dist q.1 q.2 := by
  classical
  have hcurr_conn : s.curr.Connected :=
    hconn.mono (hinv.expander_le_perm.trans hinv.perm_le_curr)
  have hr : s.curr.Reachable q.1 q.2 := hcurr_conn q.1 q.2
  let P := advShortestWalk s hr
  let perm' := s.perm ⊔ walkGraph P
  let curr' := pruneGraph C s.curr perm'
  have hres : advStep C s q = ((P.length : ℝ), { curr := curr', perm := perm' }) := by
    simp [advStep, hr, P, perm', curr']
  rw [hres]
  have hperm_mono : s.perm ≤ perm' := le_sup_left
  have hcurr_mono : curr' ≤ s.curr := fun _ _ h ↦ h.1
  have hperm'_le_s : perm' ≤ s.curr := sup_le hinv.perm_le_curr (walkGraph_le P)
  have hperm'_le_curr' : perm' ≤ curr' := fun u v hp ↦ ⟨hperm'_le_s hp, Or.inl hp⟩
  have hdist_le : perm'.dist q.1 q.2 ≤ s.curr.dist q.1 q.2 :=
    (dist_le_length_of_walkGraph_le P le_sup_right).trans_eq (length_advShortestWalk s hr)
  refine ⟨?_, hperm_mono, hcurr_mono, by rw [length_advShortestWalk], hdist_le⟩
  refine
    { expander_le_perm := hinv.expander_le_perm.trans hperm_mono
      perm_le_curr := hperm'_le_curr'
      missing_edge_saturated := fun u v hne hnadj ↦ ?_
      high_deg_saturated := fun v hgt w hadj ↦ ?_
      perm_deg_le := fun v ↦ ?_ }
  · by_cases hsadj : s.curr.Adj u v
    · have hnot : ¬(perm'.Adj u v ∨ ((perm'.degree u : ℝ) ≤ C ∧ (perm'.degree v : ℝ) ≤ C)) :=
        fun hc ↦ hnadj ((pruneGraph_adj C s.curr perm' u v).mpr ⟨hsadj, hc⟩)
      have hgt : C < (perm'.degree u : ℝ) ∨ C < (perm'.degree v : ℝ) := by
        by_cases hu : (perm'.degree u : ℝ) ≤ C
        · right
          by_contra hv
          exact hnot (Or.inr ⟨hu, not_lt.mp hv⟩)
        · exact Or.inl (not_le.mp hu)
      rcases hgt with hgu | hgv
      · left
        intro w hw
        exact ((pruneGraph_adj C s.curr perm' u w).mp hw).2.resolve_right
          fun h ↦ not_le.mpr hgu h.1
      · right
        intro w hw
        exact ((pruneGraph_adj C s.curr perm' v w).mp hw).2.resolve_right
          fun h ↦ not_le.mpr hgv h.1
    · rcases hinv.missing_edge_saturated u v hne hsadj with hu | hv
      · exact Or.inl fun w hw ↦ hperm_mono (hu w hw.1)
      · exact Or.inr fun w hw ↦ hperm_mono (hv w hw.1)
  · rw [degree_congr perm' v _ (Subtype.fintype _)] at hgt
    exact ((pruneGraph_adj C s.curr perm' v w).mp hadj).2.resolve_right
      fun h ↦ not_le.mpr hgt h.1
  · dsimp only
    rw [degree_congr perm' v _ (Subtype.fintype _)]
    by_cases hleC : (s.perm.degree v : ℝ) ≤ C
    · have hstep := advStep_perm_degree_le_add_two C s q v
      have hpeq : (advStep C s q).2.perm = perm' := congrArg (·.perm) (congrArg Prod.snd hres)
      rw [degree_congr_eq hpeq v _ _, degree_congr s.perm v _ _] at hstep
      have hstep_r : (perm'.degree v : ℝ) ≤ (s.perm.degree v : ℝ) + 2 := by exact_mod_cast hstep
      linarith
    · have hgtC : C < (s.perm.degree v : ℝ) := not_le.mp hleC
      have hgtC' := hinv.high_deg_saturated v (by rwa [degree_congr s.perm v _ (Subtype.fintype _)])
      have heq_deg : perm'.degree v = s.perm.degree v := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1
        ext w
        simp only [SimpleGraph.mem_neighborFinset]
        exact ⟨fun h ↦ hgtC' w (hperm'_le_s h), fun h ↦ hperm_mono h⟩
      rw [heq_deg]
      have hpd := hinv.perm_deg_le v
      rwa [degree_congr s.perm v _ (Subtype.fintype _)] at hpd

/-- Multi-step adversary run invariants along any decision tree `A`. -/
theorem runWithAdversary_advStep_spec {M R : Type*} [Fintype M] {Gexp : SimpleGraph M}
    (hconn : Gexp.Connected) {C : ℝ} (A : OracleAlg (M × M) ℝ R) {s : AdvState M}
    (hinv : AdvInvariant Gexp C s) :
    let res := A.runWithAdversary (advStep C) s
    let tr := res.2.1
    let sFin := res.2.2
    AdvInvariant Gexp C sFin ∧
      s.perm ≤ sFin.perm ∧
      sFin.curr ≤ s.curr ∧
      (by classical exact #(sFin.perm.edgeFinset) ≤ #(s.perm.edgeFinset) + tr.length) ∧
      (∀ p ∈ tr, p.2 = (sFin.curr.dist p.1.1 p.1.2 : ℝ) ∧
        sFin.perm.dist p.1.1 p.1.2 ≤ sFin.curr.dist p.1.1 p.1.2) := by
  classical
  induction A generalizing s with
  | pure r =>
    simp only [OracleAlg.runWithAdversary_pure, List.length_nil, add_zero, List.not_mem_nil,
      false_implies, implies_true, and_true]
    exact ⟨hinv, le_rfl, le_rfl, le_rfl⟩
  | step _ _ ih => exact ih hinv
  | query q k ih =>
    simp only [OracleAlg.runWithAdversary_query]
    set step1 := advStep C s q
    obtain ⟨hinv1, hp1, hc1, hans1, hpd1⟩ := advStep_spec hconn hinv q
    have hedge1 : #(step1.2.perm.edgeFinset) ≤ #(s.perm.edgeFinset) + 1 :=
      advStep_card_perm_edgeFinset_le_succ hinv q
    obtain ⟨hinvF, hpF, hcF, hedgeF, htrF⟩ := ih step1.1 hinv1
    set sFin := ((k step1.1).runWithAdversary (advStep C) step1.2).2.2
    have hfin_conn : sFin.curr.Connected :=
      hconn.mono (hinvF.expander_le_perm.trans hinvF.perm_le_curr)
    have hperm1_conn : step1.2.perm.Connected := hconn.mono hinv1.expander_le_perm
    have hge : s.curr.dist q.1 q.2 ≤ sFin.curr.dist q.1 q.2 :=
      (hfin_conn q.1 q.2).dist_anti (hcF.trans hc1)
    have hle : sFin.curr.dist q.1 q.2 ≤ s.curr.dist q.1 q.2 :=
      ((hperm1_conn q.1 q.2).dist_anti (hpF.trans hinvF.perm_le_curr)).trans hpd1
    have heq_dist : sFin.curr.dist q.1 q.2 = s.curr.dist q.1 q.2 := le_antisymm hle hge
    have hpermF_le : sFin.perm.dist q.1 q.2 ≤ sFin.curr.dist q.1 q.2 :=
      ((hperm1_conn q.1 q.2).dist_anti hpF).trans (hpd1.trans_eq heq_dist.symm)
    have hedge_goal : (by classical exact
        #(sFin.perm.edgeFinset) ≤
          #(s.perm.edgeFinset) +
            ((q, step1.1) :: ((k step1.1).runWithAdversary (advStep C) step1.2).2.1).length) := by
      have hcard : ∀ (H : SimpleGraph M) (f : Fintype H.edgeSet),
          #(@SimpleGraph.edgeFinset M H f) = Nat.card H.edgeSet := fun H f ↦ by
        rw [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]
      rw [hcard] at hedge1 hedgeF ⊢
      rw [hcard] at hedge1 hedgeF ⊢
      simp only [List.length_cons]
      change Nat.card step1.2.perm.edgeSet ≤ _ at hedge1
      change _ ≤ Nat.card step1.2.perm.edgeSet +
        ((k step1.1).runWithAdversary (advStep C) step1.2).2.1.length at hedgeF
      omega
    refine ⟨hinvF, hp1.trans hpF, hcF.trans hc1, hedge_goal, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact ⟨hans1.trans (by rw [heq_dist]), hpermF_le⟩
    · exact htrF p hrest

/-- **Lemma 8** (, `median_lower_bound_few_queries.tex:868-876`):
at every stage of `Adv`, `Gexp` is a subgraph of `curr` (and hence `curr` is connected). -/
theorem adv_expander_le_curr {M : Type*} [Fintype M] {Gexp : SimpleGraph M} {C : ℝ}
    {s : AdvState M} (hinv : AdvInvariant Gexp C s) : Gexp ≤ s.curr :=
  hinv.expander_le_perm.trans hinv.perm_le_curr

/-- **Lemma 9** (,
`median_lower_bound_few_queries.tex:905-908`): every answer returned by `Adv` during its interaction
with `A` equals the shortest-path distance in the final graph `G^{(q)}`. -/
theorem adv_answers_eq_final_dist {M R : Type*} [Fintype M] {Gexp : SimpleGraph M}
    (hconn : Gexp.Connected) {C : ℝ} (hdeg : ∀ v : M, (by classical exact (Gexp.degree v : ℝ) ≤ C))
    (A : OracleAlg (M × M) ℝ R) :
    let res := A.runWithAdversary (advStep C) (advInit Gexp)
    ∀ p ∈ res.2.1, p.2 = (res.2.2.curr.dist p.1.1 p.1.2 : ℝ) :=
  fun p hp ↦ ((runWithAdversary_advStep_spec hconn A (advInvariant_init Gexp hdeg)).2.2.2.2 p hp).1

/-- Heavy-degree vertex set `Bad = {v ∈ M : deg_{G^{perm}}(v) ≥ C}`
(`median_lower_bound_few_queries.tex:1030-1038`). -/
noncomputable def badVertices {M : Type*} [Fintype M] (C : ℝ) (s : AdvState M) : Finset M := by
  classical
  exact Finset.univ.filter fun v : M ↦ C ≤ (s.perm.degree v : ℝ)

theorem mem_badVertices_iff {M : Type*} [Fintype M] (C : ℝ) (s : AdvState M)
    [lf : s.perm.LocallyFinite] (v : M) :
    v ∈ badVertices C s ↔ C ≤ (s.perm.degree v : ℝ) := by
  classical
  simp only [badVertices, mem_filter, mem_univ, true_and]
  rw [degree_congr s.perm v (lf v) _]

/-- Good edges survive every step of `Adv`: if `u ≠ v` both have permanent degree `≤ C` in a state
reached from `advInit Gexp`, then `s.curr.Adj u v`. -/
theorem adv_good_adj_preserved {M R : Type*} [Fintype M] {Gexp : SimpleGraph M}
    (hconn : Gexp.Connected) {C : ℝ} (A : OracleAlg (M × M) ℝ R) :
    let sFin := (A.runWithAdversary (advStep C) (advInit Gexp)).2.2
    ∀ u v : M, u ≠ v → u ∉ badVertices C sFin → v ∉ badVertices C sFin → sFin.curr.Adj u v := by
  classical
  suffices ∀ s : AdvState M, Gexp ≤ s.perm → s.perm ≤ s.curr →
      (∀ x y : M, x ≠ y → (s.perm.degree x : ℝ) ≤ C → (s.perm.degree y : ℝ) ≤ C →
        s.curr.Adj x y) →
      let sFin := (A.runWithAdversary (advStep C) s).2.2
      s.perm ≤ sFin.perm ∧
      ∀ x y : M, x ≠ y → (sFin.perm.degree x : ℝ) ≤ C → (sFin.perm.degree y : ℝ) ≤ C →
        sFin.curr.Adj x y by
    obtain ⟨-, hgood⟩ := this (advInit Gexp) le_rfl (fun _ _ h ↦ Gexp.ne_of_adj h)
      (fun x y hxy _ _ ↦ hxy)
    intro sFin u v huv hu hv
    exact hgood u v huv
      (le_of_lt (not_le.mp fun h ↦ hu ((mem_badVertices_iff C sFin u).mpr h)))
      (le_of_lt (not_le.mp fun h ↦ hv ((mem_badVertices_iff C sFin v).mpr h)))
  induction A with
  | pure _ =>
    intro s _ _ hgood
    exact ⟨le_rfl, hgood⟩
  | step _ _ ih => exact ih
  | query q k ih =>
    intro s hgp hpc hgood
    have hr : s.curr.Reachable q.1 q.2 := (hconn.mono (hgp.trans hpc)) q.1 q.2
    set step1 := advStep C s q
    let perm1 := s.perm ⊔ walkGraph (advShortestWalk s hr)
    have hstep1 : step1.2 = { curr := pruneGraph C s.curr perm1, perm := perm1 } := by
      simp [step1, advStep, hr, perm1]
    have hp1 : s.perm ≤ step1.2.perm := by rw [hstep1]; exact le_sup_left
    have hpc1 : step1.2.perm ≤ step1.2.curr := by
      rw [hstep1]
      intro x y h
      exact (pruneGraph_adj C s.curr perm1 x y).mpr ⟨sup_le hpc (walkGraph_le _) h, Or.inl h⟩
    have hgood1 : ∀ x y : M, x ≠ y → (step1.2.perm.degree x : ℝ) ≤ C →
        (step1.2.perm.degree y : ℝ) ≤ C → step1.2.curr.Adj x y := by
      intro x y hxy hx hy
      have hdx : (s.perm.degree x : ℝ) ≤ C :=
        (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le hp1)).trans hx
      have hdy : (s.perm.degree y : ℝ) ≤ C :=
        (Nat.cast_le.mpr (SimpleGraph.degree_le_of_le hp1)).trans hy
      have hsxy : s.curr.Adj x y := hgood x y hxy hdx hdy
      have hpeq1 : step1.2.perm = perm1 := congrArg (·.perm) hstep1
      have hx' : (perm1.degree x : ℝ) ≤ C := by
        rwa [degree_congr_eq hpeq1 x _ _] at hx
      have hy' : (perm1.degree y : ℝ) ≤ C := by
        rwa [degree_congr_eq hpeq1 y _ _] at hy
      rw [hstep1]
      exact (pruneGraph_adj C s.curr perm1 x y).mpr ⟨hsxy, Or.inr ⟨hx', hy'⟩⟩
    obtain ⟨hpF, hgoodF⟩ := ih step1.1 step1.2 (hgp.trans hp1) hpc1 hgood1
    exact ⟨hp1.trans hpF, hgoodF⟩

/-- **Lemma 12** (,
`median_lower_bound_few_queries.tex:1040-1043`): for all distinct `y, z ∈ M \ Bad`, the final
graph `G^{(q)}` has `d_{G^{(q)}}(y, z) = 1`. -/
theorem adv_final_dist_eq_one_of_notMem_badVertices {M R : Type*} [Fintype M]
    {Gexp : SimpleGraph M} (hconn : Gexp.Connected) {C : ℝ} (A : OracleAlg (M × M) ℝ R)
    {y z : M}
    (hy : y ∉ badVertices C (A.runWithAdversary (advStep C) (advInit Gexp)).2.2)
    (hz : z ∉ badVertices C (A.runWithAdversary (advStep C) (advInit Gexp)).2.2)
    (hyz : y ≠ z) :
    (A.runWithAdversary (advStep C) (advInit Gexp)).2.2.curr.dist y z = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr (adv_good_adj_preserved hconn A y z hyz hy hz)

/-- **Corollary 13** (,
`median_lower_bound_few_queries.tex:1078-1082`): for all `y ∈ M \ Bad`,
`∑ x ∈ M, d_{G^{(q)}}(x, y) ≤ ∑ x ∈ M, (d_{G^{(q)}}(x, M \ Bad) + 1)`. -/
theorem adv_sum_dist_good_le {M R : Type*} [Fintype M] [DecidableEq M] {Gexp : SimpleGraph M}
    (hconn : Gexp.Connected) {C : ℝ} (hdeg : ∀ v : M, (by classical exact (Gexp.degree v : ℝ) ≤ C))
    (A : OracleAlg (M × M) ℝ R) {y : M}
    (hy : y ∈ Finset.univ \ badVertices C (A.runWithAdversary (advStep C) (advInit Gexp)).2.2) :
    let sFin := (A.runWithAdversary (advStep C) (advInit Gexp)).2.2
    let good := Finset.univ \ badVertices C sFin
    (∑ x : M, (sFin.curr.dist x y : ℝ)) ≤
      ∑ x : M, ((PaperLib.SimpleGraph.vertexSetDist sFin.curr x good : ℝ) + 1) := by
  intro sFin good
  have hinvF := (runWithAdversary_advStep_spec hconn A (advInvariant_init Gexp hdeg)).1
  have hfin_conn : sFin.curr.Connected := hconn.mono (adv_expander_le_curr hinvF)
  refine Finset.sum_le_sum fun x _ ↦ ?_
  obtain ⟨zx, hzx, hdist_zx⟩ :=
    PaperLib.SimpleGraph.exists_mem_dist_eq_vertexSetDist sFin.curr x ⟨y, hy⟩
  have hzx_y : sFin.curr.dist zx y ≤ 1 := by
    by_cases heq : zx = y
    · subst heq
      simp
    · rw [adv_final_dist_eq_one_of_notMem_badVertices hconn A
        (mem_sdiff.mp hzx).2 (mem_sdiff.mp hy).2 heq]
  have htri : sFin.curr.dist x y ≤ PaperLib.SimpleGraph.vertexSetDist sFin.curr x good + 1 := by
    have ht := hfin_conn.dist_triangle (u := x) (v := zx) (w := y)
    exact ht.trans (hdist_zx ▸ Nat.add_le_add_left hzx_y _)
  exact_mod_cast htri

/-- **Lemma 16** (, `median_lower_bound_few_queries.tex:1241-1243`): when
`Gexp` is a `(d, α)`-edge expander on nonempty `M`, the adversary processes at most `q` queries,
and `C > 2 * d + 4 * q / |M|`, we have `2 * |Bad| < |M|` (so `|Bad| ≤ |M| / 2` and `M \ Bad` is
nonempty). -/
theorem adv_two_mul_card_badVertices_lt {M R : Type*} [Fintype M] [Nonempty M]
    {Gexp : SimpleGraph M} {d : ℕ} {α C : ℝ} {q : ℕ}
    (hG : PaperLib.SimpleGraph.IsEdgeExpander Gexp d α)
    (hC : 2 * (d : ℝ) + 4 * (q : ℝ) / (Fintype.card M : ℝ) < C)
    (A : OracleAlg (M × M) ℝ R)
    (hq : (A.runWithAdversary (advStep C) (advInit Gexp)).2.1.length ≤ q) :
    2 * #(badVertices C (A.runWithAdversary (advStep C) (advInit Gexp)).2.2) < Fintype.card M := by
  classical
  have hn_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hG.one_le_degree
  have hq_nn : (0 : ℝ) ≤ 4 * (q : ℝ) / (Fintype.card M : ℝ) := by positivity
  have hC_pos : 0 < C := by linarith
  have hdeg0 : ∀ v : M, (Gexp.degree v : ℝ) ≤ C := fun v ↦ by
    rw [hG.isRegularOfDegree.degree_eq v]
    linarith
  obtain ⟨-, -, -, hedge, -⟩ :=
    runWithAdversary_advStep_spec hG.connected A (advInvariant_init Gexp hdeg0)
  set res := A.runWithAdversary (advStep C) (advInit Gexp)
  set sFin := res.2.2
  have hGexp_edges : 2 * #(Gexp.edgeFinset) = d * Fintype.card M := by
    rw [← Gexp.sum_degrees_eq_twice_card_edges]
    simp [hG.isRegularOfDegree.degree_eq, mul_comm]
  have hsum_deg : ∑ v : M, sFin.perm.degree v ≤ d * Fintype.card M + 2 * q := by
    rw [sFin.perm.sum_degrees_eq_twice_card_edges]
    change #(sFin.perm.edgeFinset) ≤ #(Gexp.edgeFinset) + res.2.1.length at hedge
    omega
  have hmarkov : C * (#(badVertices C sFin) : ℝ) ≤ (d : ℝ) * (Fintype.card M : ℝ) + 2 * (q : ℝ) :=
    calc C * (#(badVertices C sFin) : ℝ)
        = ∑ _v ∈ badVertices C sFin, C := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ badVertices C sFin, (sFin.perm.degree v : ℝ) :=
          sum_le_sum fun v hv ↦ (mem_badVertices_iff C sFin v).mp hv
      _ ≤ ∑ v : M, (sFin.perm.degree v : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
      _ ≤ (d : ℝ) * (Fintype.card M : ℝ) + 2 * (q : ℝ) := by exact_mod_cast hsum_deg
  have hrhs_lt : (d : ℝ) * (Fintype.card M : ℝ) + 2 * (q : ℝ) < C * ((Fintype.card M : ℝ) / 2) := by
    have hmul := mul_lt_mul_of_pos_right hC (half_pos hn_pos)
    have hid : (2 * (d : ℝ) + 4 * (q : ℝ) / (Fintype.card M : ℝ)) * ((Fintype.card M : ℝ) / 2) =
        (d : ℝ) * (Fintype.card M : ℝ) + 2 * (q : ℝ) := by
      field_simp [hn_pos.ne']
      ring
    linarith
  have hlt_r : (2 : ℝ) * (#(badVertices C sFin) : ℝ) < (Fintype.card M : ℝ) := by
    have : (#(badVertices C sFin) : ℝ) < (Fintype.card M : ℝ) / 2 :=
      lt_of_mul_lt_mul_left (hmarkov.trans_lt hrhs_lt) hC_pos.le
    linarith
  exact_mod_cast hlt_r

/-- **Lemma 16** (, literal `|Bad| ≤ n / 2` inequality). -/
theorem adv_two_mul_card_badVertices_le {M R : Type*} [Fintype M] [Nonempty M]
    {Gexp : SimpleGraph M} {d : ℕ} {α C : ℝ} {q : ℕ}
    (hG : PaperLib.SimpleGraph.IsEdgeExpander Gexp d α)
    (hC : 2 * (d : ℝ) + 4 * (q : ℝ) / (Fintype.card M : ℝ) < C)
    (A : OracleAlg (M × M) ℝ R)
    (hq : (A.runWithAdversary (advStep C) (advInit Gexp)).2.1.length ≤ q) :
    2 * #(badVertices C (A.runWithAdversary (advStep C) (advInit Gexp)).2.2) ≤ Fintype.card M :=
  (adv_two_mul_card_badVertices_lt hG hC A hq).le

/-- **Lemma 17** (,
`median_lower_bound_few_queries.tex:1278-1281`): for every `y ∈ M \ Bad`,
`∑ x ∈ M, d_{G^{(q)}}(x, y) ≤ (1 + 1 / (2 * α)) * |M| = O(n)`. -/
theorem adv_good_point_sum_dist_le {M R : Type*} [Fintype M] [Nonempty M] [DecidableEq M]
    {Gexp : SimpleGraph M} {d : ℕ} {α C : ℝ} {q : ℕ}
    (hG : PaperLib.SimpleGraph.IsEdgeExpander Gexp d α)
    (hC : 2 * (d : ℝ) + 4 * (q : ℝ) / (Fintype.card M : ℝ) < C)
    (A : OracleAlg (M × M) ℝ R)
    (hq : (A.runWithAdversary (advStep C) (advInit Gexp)).2.1.length ≤ q)
    {y : M}
    (hy : y ∈ Finset.univ \ badVertices C (A.runWithAdversary (advStep C) (advInit Gexp)).2.2) :
    (∑ x : M, ((A.runWithAdversary (advStep C) (advInit Gexp)).2.2.curr.dist x y : ℝ)) ≤
      (1 + 1 / (2 * α)) * (Fintype.card M : ℝ) := by
  classical
  have hα_pos : 0 < α := hG.alpha_pos
  have hq_nn : (0 : ℝ) ≤ 4 * (q : ℝ) / (Fintype.card M : ℝ) := by positivity
  have hdeg0 : ∀ v : M, (Gexp.degree v : ℝ) ≤ C := fun v ↦ by
    have : (Gexp.degree v : ℝ) = (d : ℝ) := by
      have hr := hG.isRegularOfDegree.degree_eq v
      exact_mod_cast (by convert hr : Gexp.degree v = d)
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  set sFin := (A.runWithAdversary (advStep C) (advInit Gexp)).2.2
  set bad := badVertices C sFin
  set good := Finset.univ \ bad
  have hinvF := (runWithAdversary_advStep_spec hG.connected A (advInvariant_init Gexp hdeg0)).1
  have hcor13 := adv_sum_dist_good_le hG.connected hdeg0 A hy
  have hbad_le : 2 * #bad ≤ Fintype.card M := adv_two_mul_card_badVertices_le hG hC A hq
  have hbad_r : (#bad : ℝ) ≤ (Fintype.card M : ℝ) / 2 := by
    have : (2 : ℝ) * (#bad : ℝ) ≤ (Fintype.card M : ℝ) := by exact_mod_cast hbad_le
    linarith
  have hsplit : (∑ x : M, (PaperLib.SimpleGraph.vertexSetDist sFin.curr x good : ℝ)) =
      ∑ x ∈ bad, (PaperLib.SimpleGraph.vertexSetDist sFin.curr x good : ℝ) := by
    have hunion : bad ∪ good = univ := by ext x; simp [good]
    have hgood_zero : ∑ x ∈ good, (PaperLib.SimpleGraph.vertexSetDist sFin.curr x good : ℝ) = 0 :=
      sum_eq_zero fun x hx ↦ by simp [PaperLib.SimpleGraph.vertexSetDist_eq_zero_of_mem _ hx]
    rw [← hunion, sum_union disjoint_sdiff_self_right, hgood_zero, add_zero]
  have hanti : (∑ x ∈ bad, (PaperLib.SimpleGraph.vertexSetDist sFin.curr x good : ℝ)) ≤
      ∑ x ∈ bad, (PaperLib.SimpleGraph.vertexSetDist Gexp x good : ℝ) :=
    sum_le_sum fun x _ ↦ Nat.cast_le.mpr
      (PaperLib.SimpleGraph.vertexSetDist_anti_of_le (adv_expander_le_curr hinvF)
        hG.connected x good)
  have hexp_exit := hG.sum_vertexSetDist_compl_le hbad_le
  have h1alpha : (1 / α) * (#bad : ℝ) ≤ (1 / (2 * α)) * (Fintype.card M : ℝ) := calc
    (1 / α) * (#bad : ℝ) ≤ (1 / α) * ((Fintype.card M : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hbad_r (by positivity)
    _ = (1 / (2 * α)) * (Fintype.card M : ℝ) := by field_simp [hα_pos.ne']
  have hsum1 :
      (∑ x : M, ((PaperLib.SimpleGraph.vertexSetDist sFin.curr x good : ℝ) + 1)) =
        (∑ x : M, (PaperLib.SimpleGraph.vertexSetDist sFin.curr x good : ℝ)) +
          (Fintype.card M : ℝ) := by
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  linarith

/-! ### 4. Bounded-Degree Ball Growth and Lemma 11 -/

private lemma card_ball_le_pow {M : Type*} [Fintype M] {H : SimpleGraph M}
    [DecidableRel H.Adj] (hconn : H.Connected) {Δ : ℕ} (hdeg : ∀ v : M, H.degree v ≤ Δ) (z : M) :
    ∀ k : ℕ, (by classical exact #(univ.filter fun x : M ↦ H.dist z x ≤ k) ≤ (Δ + 1) ^ k)
  | 0 => by
    classical
    have hsub : (univ.filter fun x : M ↦ H.dist z x ≤ 0) ⊆ {z} := fun x hx ↦ by
      have h0 : H.dist z x = 0 := Nat.eq_zero_of_le_zero (mem_filter.mp hx).2
      refine mem_singleton.mpr ?_
      by_contra hne
      exact (hconn.pos_dist_of_ne (Ne.symm hne)).ne' h0
    exact (card_le_card hsub).trans (by simp)
  | k + 1 => by
    classical
    let Bk := univ.filter fun x : M ↦ H.dist z x ≤ k
    have hcov : (univ.filter fun x : M ↦ H.dist z x ≤ k + 1) ⊆
        Bk ∪ Bk.biUnion (fun w ↦ H.neighborFinset w) := by
      intro x hx
      have hle : H.dist z x ≤ k + 1 := (mem_filter.mp hx).2
      by_cases hlek : H.dist z x ≤ k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hlek⟩)
      · have heq : H.dist z x = k + 1 := by omega
        have hne : z ≠ x := fun h ↦ by subst h; simp at heq
        obtain ⟨p, hp⟩ := (hconn z x).exists_walk_length_eq_dist
        let w : M := p.penultimate
        have hwx : H.Adj w x := p.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hne)
        have hw_mem : w ∈ p.support := p.getVert_mem_support (p.length - 1)
        have hzw : H.dist z w ≤ k := by
          let q := p.takeUntil w hw_mem
          refine (H.dist_le q).trans ?_
          have htot : q.length + (p.dropUntil w hw_mem).length = p.length := by
            rw [← SimpleGraph.Walk.length_append, p.take_spec hw_mem]
          have hdrop_pos : 0 < (p.dropUntil w hw_mem).length := by
            by_contra h0
            have h0' : (p.dropUntil w hw_mem).length = 0 := Nat.eq_zero_of_not_pos h0
            exact H.ne_of_adj hwx (SimpleGraph.Walk.eq_of_length_eq_zero h0')
          omega
        exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hzw⟩,
          (H.mem_neighborFinset w x).mpr hwx⟩)
    calc #(univ.filter fun x : M ↦ H.dist z x ≤ k + 1)
        ≤ #Bk + #(Bk.biUnion fun w ↦ H.neighborFinset w) :=
          (card_le_card hcov).trans (card_union_le _ _)
      _ ≤ #Bk + ∑ w ∈ Bk, #(H.neighborFinset w) := Nat.add_le_add_left card_biUnion_le _
      _ ≤ #Bk + ∑ _w ∈ Bk, Δ := Nat.add_le_add_left
          (sum_le_sum fun w _ ↦ by rw [H.card_neighborFinset_eq_degree]; exact hdeg w) _
      _ = #Bk * (Δ + 1) := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ (Δ + 1) ^ k * (Δ + 1) := Nat.mul_le_mul_right _ (card_ball_le_pow hconn hdeg z k)
      _ = (Δ + 1) ^ (k + 1) := (pow_succ _ _).symm

/-- Bounded-degree logarithmic distance-sum lower bound: in any connected graph `H` on `n ≥ 4`
vertices of maximum degree at most `Δ ≥ 2`, every vertex `z` satisfies
`∑ x, d_H(z, x) ≥ (n - √n) * (log n / (4 * log (Δ + 1))) ≥ (1 / (8 * log (Δ + 1))) * n * log n`
(`median_lower_bound_few_queries.tex:1006-1021`). -/
theorem sum_dist_ge_of_degree_le {M : Type*} [Fintype M] {H : SimpleGraph M}
    [H.LocallyFinite] (hconn : H.Connected) {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hdeg : ∀ v : M, H.degree v ≤ Δ) (hn : 4 ≤ Fintype.card M) (z : M) :
    let ε : ℝ := 1 / (4 * Real.log ((Δ : ℝ) + 1))
    ((Fintype.card M : ℝ) - Real.sqrt (Fintype.card M : ℝ)) * (ε * Real.log (Fintype.card M : ℝ)) ≤
      (∑ x : M, (H.dist z x : ℝ)) ∧
    (ε / 2) * (Fintype.card M : ℝ) * Real.log (Fintype.card M : ℝ) ≤
      ∑ x : M, (H.dist z x : ℝ) := by
  classical
  intro ε
  let n : ℕ := Fintype.card M
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogD : 0 < Real.log ((Δ : ℝ) + 1) :=
    Real.log_pos (by linarith [show (2 : ℝ) ≤ (Δ : ℝ) by exact_mod_cast hΔ])
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  let k : ℕ := ⌊ε * Real.log (n : ℝ)⌋₊
  have hk_le : (k : ℝ) ≤ ε * Real.log (n : ℝ) := Nat.floor_le (by positivity)
  have hk_gt : ε * Real.log (n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  let Bk : Finset M := univ.filter fun x : M ↦ H.dist z x ≤ k
  have hdeg' : ∀ v : M, @SimpleGraph.degree M H v (Subtype.fintype _) ≤ Δ := fun v ↦
    (degree_congr H v _ _).trans_le (hdeg v)
  have hball_nat : #Bk ≤ (Δ + 1) ^ k := card_ball_le_pow hconn hdeg' z k
  have hpow_le_sqrt : (((Δ + 1) ^ k : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hD_pos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
    rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one, ← Real.exp_log (pow_pos hD_pos k),
      Real.log_pow, ← Real.exp_log (Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (n : ℝ))),
      Real.log_sqrt (by linarith)]
    refine Real.exp_le_exp.mpr ?_
    have hmul : (k : ℝ) * Real.log ((Δ : ℝ) + 1) ≤
      (ε * Real.log (n : ℝ)) * Real.log ((Δ : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hk_le hlogD.le
    have hsimp : (ε * Real.log (n : ℝ)) * Real.log ((Δ : ℝ) + 1) = Real.log (n : ℝ) / 4 := by
      dsimp only [ε]
      field_simp [hlogD.ne']
    linarith
  have hBk_le : (#Bk : ℝ) ≤ Real.sqrt (n : ℝ) :=
    (Nat.cast_le.mpr hball_nat).trans hpow_le_sqrt
  have hcompl_ge : (n : ℝ) - Real.sqrt (n : ℝ) ≤ (#(univ \ Bk) : ℝ) := by
    have htot : (#Bk : ℝ) + (#(univ \ Bk) : ℝ) = (n : ℝ) := by
      exact_mod_cast card_add_card_compl Bk
    linarith
  have hmain : ((n : ℝ) - Real.sqrt (n : ℝ)) * (ε * Real.log (n : ℝ)) ≤
      ∑ x : M, (H.dist z x : ℝ) := by
    calc ((n : ℝ) - Real.sqrt (n : ℝ)) * (ε * Real.log (n : ℝ))
        ≤ (#(univ \ Bk) : ℝ) * (ε * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hcompl_ge (by positivity)
      _ = ∑ _x ∈ univ \ Bk, ε * Real.log (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ univ \ Bk, (H.dist z x : ℝ) := sum_le_sum fun x hx ↦ by
          have hnot : ¬H.dist z x ≤ k :=
            fun h ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hge1 : (k : ℝ) + 1 ≤ (H.dist z x : ℝ) := by
            exact_mod_cast (by omega : k + 1 ≤ H.dist z x)
          linarith
      _ ≤ ∑ x : M, (H.dist z x : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _
  have hsqrt_half : Real.sqrt (n : ℝ) ≤ (n : ℝ) / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hhalf : (ε / 2) * (n : ℝ) * Real.log (n : ℝ) ≤
      ((n : ℝ) - Real.sqrt (n : ℝ)) * (ε * Real.log (n : ℝ)) := by
    have hdiff : (n : ℝ) / 2 ≤ (n : ℝ) - Real.sqrt (n : ℝ) := by linarith
    calc (ε / 2) * (n : ℝ) * Real.log (n : ℝ)
        = ((n : ℝ) / 2) * (ε * Real.log (n : ℝ)) := by ring
      _ ≤ ((n : ℝ) - Real.sqrt (n : ℝ)) * (ε * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hdiff (by positivity)
  exact ⟨hmain, hhalf.trans hmain⟩

/-- **Lemma 11** (,
`median_lower_bound_few_queries.tex:958-960`): whenever `A` queries `d(z*, x)` for every `x ∈ M`
(where `z*` is `A`'s output against `Adv`),
`∑ x ∈ M, d_{G^{(q)}}(z*, x) ≥ (1 / (8 * log (⌊C⌋₊ + 3))) * |M| * log |M| = Ω(n log n)`. -/
theorem adv_output_sum_dist_ge {M : Type*} [Fintype M] {Gexp : SimpleGraph M}
    (hconn : Gexp.Connected) {C : ℝ} (hC : 0 ≤ C)
    (hdeg : ∀ v : M, (by classical exact (Gexp.degree v : ℝ) ≤ C))
    (hn : 4 ≤ Fintype.card M) (A : OracleAlg (M × M) ℝ M)
    (hstar : let res := A.runWithAdversary (advStep C) (advInit Gexp)
      ∀ x : M, ∃ a : ℝ, ((res.1, x), a) ∈ res.2.1) :
    let res := A.runWithAdversary (advStep C) (advInit Gexp)
    (1 / (8 * Real.log ((⌊C⌋₊ : ℝ) + 3))) * (Fintype.card M : ℝ) *
        Real.log (Fintype.card M : ℝ) ≤
      ∑ x : M, (res.2.2.curr.dist res.1 x : ℝ) := by
  classical
  obtain ⟨hinvF, -, -, -, htr⟩ :=
    runWithAdversary_advStep_spec hconn A (advInvariant_init Gexp hdeg)
  set res := A.runWithAdversary (advStep C) (advInit Gexp)
  set sFin := res.2.2
  have hperm_conn : sFin.perm.Connected := hconn.mono hinvF.expander_le_perm
  have heq3 : (∑ x : M, (sFin.perm.dist res.1 x : ℝ)) ≤ ∑ x : M, (sFin.curr.dist res.1 x : ℝ) :=
    sum_le_sum fun x _ ↦ by
      obtain ⟨a, ha⟩ := hstar x
      exact Nat.cast_le.mpr (htr ((res.1, x), a) ha).2
  let Δ : ℕ := ⌊C⌋₊ + 2
  have hdeg_perm : ∀ v : M, sFin.perm.degree v ≤ Δ := fun v ↦ by
    have h1 : (sFin.perm.degree v : ℝ) ≤ C + 2 := hinvF.perm_deg_le v
    have h2 : sFin.perm.degree v ≤ ⌊C + 2⌋₊ := Nat.le_floor h1
    have h3 : ⌊C + 2⌋₊ = ⌊C⌋₊ + 2 := Nat.floor_add_ofNat hC 2
    omega
  have hball := (sum_dist_ge_of_degree_le hperm_conn (Δ := Δ) (by omega) hdeg_perm hn res.1).2
  have hcast : ((Δ : ℝ) + 1) = (⌊C⌋₊ : ℝ) + 3 := by dsimp only [Δ]; push_cast; ring
  have hcoeff : 1 / (4 * Real.log ((Δ : ℝ) + 1)) / 2 = 1 / (8 * Real.log ((⌊C⌋₊ : ℝ) + 3)) := by
    rw [hcast]
    ring
  rw [hcoeff] at hball
  exact hball.trans heq3

/-! ### 5. Truncation, Post-Output Star Padding, and Theorem 18 -/

/-- Truncate a decision tree after at most `q` queries, returning `fallback` if a `(q + 1)`-st
query would be issued. -/
def OracleAlg.truncate {Q α R : Type*} : ℕ → R → OracleAlg Q α R → OracleAlg Q α R
  | _, _, .pure r => .pure r
  | q, fb, .step c k => .step c (k.truncate q fb)
  | 0, fb, .query _ _ => .pure fb
  | q + 1, fb, .query x k => .query x fun a ↦ (k a).truncate q fb

@[simp]
theorem OracleAlg.truncate_pure {Q α R : Type*} (q : ℕ) (fb r : R) :
    (OracleAlg.pure r : OracleAlg Q α R).truncate q fb = .pure r := by rfl

@[simp]
theorem OracleAlg.truncate_step {Q α R : Type*} (q c : ℕ) (fb : R) (k : OracleAlg Q α R) :
    (OracleAlg.step c k).truncate q fb = .step c (k.truncate q fb) := by rfl

@[simp]
theorem OracleAlg.truncate_zero_query {Q α R : Type*} (fb : R) (x : Q)
    (k : α → OracleAlg Q α R) :
    (OracleAlg.query x k).truncate 0 fb = .pure fb := by rfl

@[simp]
theorem OracleAlg.truncate_succ_query {Q α R : Type*} (q : ℕ) (fb : R) (x : Q)
    (k : α → OracleAlg Q α R) :
    (OracleAlg.query x k).truncate (q + 1) fb = .query x (fun a ↦ (k a).truncate q fb) := by rfl

/-- The adversary transcript of `A.truncate q fb` has length at most `q`. -/
theorem length_runWithAdversary_truncate_le {Q α R S : Type*} (q : ℕ) (fb : R)
    (A : OracleAlg Q α R) (adv : S → Q → α × S) (s : S) :
    ((A.truncate q fb).runWithAdversary adv s).2.1.length ≤ q := by
  induction A generalizing q s with
  | pure _ => simp [OracleAlg.truncate]
  | step _ _ ih => exact ih q s
  | query x k ih =>
    cases q with
    | zero => simp [OracleAlg.truncate]
    | succ q =>
      simp only [OracleAlg.truncate, OracleAlg.runWithAdversary_query, List.length_cons]
      have := ih (adv s x).1 q (adv s x).2
      omega

/-- Whenever `A.queries f ≤ q`, truncating `A` at `q` leaves `A.run f` unchanged. -/
theorem run_truncate_eq_of_queries_le {Q α R : Type*} {q : ℕ} (fb : R) {A : OracleAlg Q α R}
    {f : Q → α} (hq : A.queries f ≤ q) : (A.truncate q fb).run f = A.run f := by
  induction A generalizing q with
  | pure _ => rfl
  | step _ _ ih => exact ih hq
  | query x k ih =>
    simp only [OracleAlg.queries_query] at hq
    cases q with
    | zero => omega
    | succ q => exact ih (f x) (by omega)

/-- Pad a decision tree `A` on `Fin n` by querying `d(z*, x)` for every `x ∈ Fin n` after `A`
produces `z*` (`median_lower_bound_few_queries.tex:951-953`). -/
def padWithStarQueries {n : ℕ} (A : OracleAlg (Fin n × Fin n) ℝ (Fin n)) :
    OracleAlg (Fin n × Fin n) ℝ (Fin n) :=
  A.bind fun z ↦ OracleAlg.ofNonadaptiveTimed ((List.finRange n).map fun x ↦ (z, x)) fun _ ↦ ⟨z, 0⟩

private lemma runWithAdversary_ofNonadaptiveConst_spec {Q α R S : Type*} (out : R) (qs : List Q)
    (combine : List α → Cslib.Algorithms.Lean.TimeM ℕ R) (hout : ∀ as, (combine as).ret = out)
    (adv : S → Q → α × S) (s : S) :
    let res := (OracleAlg.ofNonadaptiveTimed qs combine).runWithAdversary adv s
    res.1 = out ∧ res.2.1.length = qs.length ∧ ∀ x ∈ qs, ∃ a : α, (x, a) ∈ res.2.1 := by
  induction qs generalizing combine s with
  | nil => simp [hout []]
  | cons q₀ rest ih =>
    simp only [OracleAlg.ofNonadaptiveTimed_cons, OracleAlg.runWithAdversary_query,
      List.length_cons, List.mem_cons]
    obtain ⟨h1, h2, h3⟩ := ih (fun as ↦ combine ((adv s q₀).1 :: as)) (fun _ ↦ hout _) (adv s q₀).2
    refine ⟨h1, by omega, fun x hx ↦ ?_⟩
    rcases hx with rfl | hrest
    · exact ⟨(adv s x).1, Or.inl rfl⟩
    · obtain ⟨a, ha⟩ := h3 x hrest
      exact ⟨a, Or.inr ha⟩

/-- Core quantitative adversary theorem on `Fin m` (shared by Section 3 Theorem 18 and
Subsection 3.1 Theorem 22): for any `(d, α)`-edge expander `Gexp` on `Fin m` (`m ≥ 4`), budget `q`,
linear ratio `(q : ℝ) ≤ K * m` (`0 ≤ K`), and decision tree `T` on `Fin m`, running `Adv` against
the star-padded depth-`q` truncation of `T` produces a connected simple graph `Gfin` on `Fin m`
such that (1) `T` truncated to `q` returns `z*` on `graphMetricSpace`, (2) `z*` has total distance
at least `c₁ * m * log m`, and (3) some `y ∈ Fin m` has total distance at most `c₂ * m`, with `c₁`
and `c₂` depending solely on `d`, `α`, and `K`. -/
theorem exists_adversary_final_graph {m q : ℕ} {Gexp : SimpleGraph (Fin m)} {d : ℕ} {α K : ℝ}
    (hG : PaperLib.SimpleGraph.IsEdgeExpander Gexp d α) (hm : 4 ≤ m) (hK : 0 ≤ K)
    (hqK : (q : ℝ) ≤ K * (m : ℝ)) (T : OracleAlg (Fin m × Fin m) ℝ (Fin m)) :
    let C : ℝ := 2 * (d : ℝ) + 4 * K + 5
    let c₁ : ℝ := 1 / (8 * Real.log ((⌊C⌋₊ : ℝ) + 3))
    let c₂ : ℝ := 1 + 1 / (2 * α)
    ∃ (Gfin : SimpleGraph (Fin m)) (hconn : Gfin.Connected) (zStar y : Fin m),
      0 < c₁ ∧ 0 < c₂ ∧
      (T.truncate q ⟨0, by omega⟩).evalMetric (graphMetricSpace hconn) = zStar ∧
      c₁ * (m : ℝ) * Real.log (m : ℝ) ≤ ∑ x : Fin m, (Gfin.dist zStar x : ℝ) ∧
      (∑ x : Fin m, (Gfin.dist y x : ℝ)) ≤ c₂ * (m : ℝ) := by
  classical
  intro C c₁ c₂
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := hG.alpha_pos
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hG.one_le_degree
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  have hc₁_pos : 0 < c₁ := by
    dsimp only [c₁]
    have hfl : (0 : ℝ) ≤ (⌊C⌋₊ : ℝ) := Nat.cast_nonneg ⌊C⌋₊
    have hlog : 0 < Real.log ((⌊C⌋₊ : ℝ) + 3) := Real.log_pos (by linarith)
    positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  let Ttrunc := T.truncate q ⟨0, by omega⟩
  let Tpad := padWithStarQueries Ttrunc
  let res1 := Ttrunc.runWithAdversary (advStep C) (advInit Gexp)
  let qsStar := (List.finRange m).map fun x ↦ (res1.1, x)
  let res2 := (OracleAlg.ofNonadaptiveTimed qsStar
    fun _ : List ℝ ↦ (⟨res1.1, 0⟩ : Cslib.Algorithms.Lean.TimeM ℕ (Fin m))
    ).runWithAdversary (advStep C) res1.2.2
  have hbind : Tpad.runWithAdversary (advStep C) (advInit Gexp) =
      (res2.1, res1.2.1 ++ res2.2.1, res2.2.2) :=
    OracleAlg.runWithAdversary_bind Ttrunc _ (advStep C) (advInit Gexp)
  obtain ⟨hout2, hlen2, hmem2⟩ := runWithAdversary_ofNonadaptiveConst_spec res1.1 qsStar
    (fun _ ↦ ⟨res1.1, 0⟩) (fun _ ↦ rfl) (advStep C) res1.2.2
  have hlen1 : res1.2.1.length ≤ q :=
    length_runWithAdversary_truncate_le q ⟨0, by omega⟩ T (advStep C) (advInit Gexp)
  have hlen_pad : (Tpad.runWithAdversary (advStep C) (advInit Gexp)).2.1.length ≤ q + m := by
    rw [hbind, List.length_append, hlen2]
    simp only [qsStar, List.length_map, List.length_finRange]
    omega
  have hC_gt : 2 * (d : ℝ) + 4 * ((q + m : ℕ) : ℝ) / (Fintype.card (Fin m) : ℝ) < C := by
    rw [Fintype.card_fin, Nat.cast_add]
    have hdiv : 4 * ((q : ℝ) + (m : ℝ)) / (m : ℝ) ≤ 4 * K + 4 := by
      rw [div_le_iff₀ hm_pos]
      linarith
    dsimp only [C]
    linarith
  have hdeg0 : ∀ v : Fin m, (Gexp.degree v : ℝ) ≤ C := fun v ↦ by
    have : (Gexp.degree v : ℝ) = (d : ℝ) := by
      have hr := hG.isRegularOfDegree.degree_eq v
      exact_mod_cast (by convert hr : Gexp.degree v = d)
    dsimp only [C]
    linarith
  let resP := Tpad.runWithAdversary (advStep C) (advInit Gexp)
  let Gfin := resP.2.2.curr
  have hinvF := (runWithAdversary_advStep_spec hG.connected Tpad (advInvariant_init Gexp hdeg0)).1
  have hconnF : Gfin.Connected := hG.connected.mono (adv_expander_le_curr hinvF)
  -- Consistency on `Ttrunc`'s prefix of the transcript.
  have hans := adv_answers_eq_final_dist hG.connected hdeg0 Tpad
  have hcons1 : ∀ p ∈ res1.2.1, distOracle (Fin m) (graphMetricSpace hconnF) p.1 = p.2 := by
    intro p hp
    have hmem : p ∈ resP.2.1 := by
      change p ∈ (Tpad.runWithAdversary (advStep C) (advInit Gexp)).2.1
      rw [hbind]
      exact List.mem_append_left _ hp
    exact (hans p hmem).symm
  have heval : Ttrunc.evalMetric (graphMetricSpace hconnF) = resP.1 := by
    have h1 := (OracleAlg.runWithAdversary_consistent (res := res1) rfl hcons1).1
    have h2 : resP.1 = res1.1 := by
      change (Tpad.runWithAdversary (advStep C) (advInit Gexp)).1 = res1.1
      rw [hbind]
      exact hout2
    exact h1.trans h2.symm
  -- Star-query condition for Lemma 11.
  have hstar : ∀ x : Fin m, ∃ a : ℝ, ((resP.1, x), a) ∈ resP.2.1 := fun x ↦ by
    have hx_in : (res1.1, x) ∈ qsStar := List.mem_map_of_mem (List.mem_finRange x)
    obtain ⟨a, ha⟩ := hmem2 _ hx_in
    refine ⟨a, ?_⟩
    change ((resP.1, x), a) ∈ (Tpad.runWithAdversary (advStep C) (advInit Gexp)).2.1
    have hp1 : resP.1 = res1.1 := by
      change (Tpad.runWithAdversary (advStep C) (advInit Gexp)).1 = res1.1
      rw [hbind]
      exact hout2
    rw [hp1, hbind]
    exact List.mem_append_right _ ha
  have hlem11 := adv_output_sum_dist_ge hG.connected hC_pos.le hdeg0
    (by simpa only [Fintype.card_fin] using hm) Tpad hstar
  rw [Fintype.card_fin] at hlem11
  -- Good point existence by Lemma 16 and upper bound by Lemma 17.
  have hbad_lt : 2 * #(badVertices C resP.2.2) < m := by
    simpa only [Fintype.card_fin] using adv_two_mul_card_badVertices_lt hG hC_gt Tpad hlen_pad
  have hgood_ne : (univ \ badVertices C resP.2.2).Nonempty := by
    have htot : #(badVertices C resP.2.2) + #(univ \ badVertices C resP.2.2) = m := by
      rw [← compl_eq_univ_sdiff, card_add_card_compl, Fintype.card_fin]
    exact card_pos.mp (by omega)
  obtain ⟨y, hy⟩ := hgood_ne
  have hlem17 : (∑ x : Fin m, (Gfin.dist y x : ℝ)) ≤ c₂ * (m : ℝ) := by
    have h0 := adv_good_point_sum_dist_le hG hC_gt Tpad hlen_pad hy
    rw [Fintype.card_fin] at h0
    have hcomm : (∑ x : Fin m, (resP.2.2.curr.dist x y : ℝ)) =
        ∑ x : Fin m, (Gfin.dist y x : ℝ) :=
      sum_congr rfl fun x _ ↦ congrArg Nat.cast SimpleGraph.dist_comm
    exact hcomm ▸ h0
  exact ⟨Gfin, hconnF, resP.1, y, hc₁_pos, hc₂_pos, heval, hlem11, hlem17⟩

/-- **Theorem 18** (`median_lower_bound_few_queries.tex:1324-1336`): for every deterministic
$O(n)$-query algorithm `alg` for metric $1$-median, there exists a constant `δ > 0` such that `alg`
is not `(δ * log n)`-approximate (indeed, fails `(δ * log n)`-approximation on every sufficiently
large point-set size `n`). -/
theorem not_approx_log_of_isBigO_linear_queries
    (alg : ∀ n : ℕ+, OracleAlg (Fin n × Fin n) ℝ (Fin n))
    (hqO : IsBigOQuery alg (fun n : ℕ+ ↦ (n : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ᶠ n : ℕ+ in Filter.atTop, ∃ m : MetricSpace (Fin n),
        ¬@IsApproxOneMedian (Fin n) m _ (δ * Real.log (n : ℝ)) ((alg n).evalMetric m)) ∧
      ¬IsApproxAlgFamily alg (fun n : ℕ+ ↦ δ * Real.log (n : ℝ)) := by
  obtain ⟨d, α, N₀, hd1, -, hα0, -, hexp⟩ := exists_constant_degree_edge_expander
  obtain ⟨q, hq_bound, hbigO⟩ := hqO
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨K₀, hK₀⟩ := hbigO
  rw [Filter.eventually_atTop] at hK₀
  obtain ⟨n₁, hn₁⟩ := hK₀
  let K : ℝ := max 0 K₀
  let C : ℝ := 2 * (d : ℝ) + 4 * K + 5
  let c₁ : ℝ := 1 / (8 * Real.log ((⌊C⌋₊ : ℝ) + 3))
  let c₂ : ℝ := 1 + 1 / (2 * α)
  let δ : ℝ := c₁ / (2 * c₂)
  have hc₁_pos : 0 < c₁ := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have : 0 ≤ C := by dsimp only [C]; linarith [le_max_left (0 : ℝ) K₀]
    have hfl : (0 : ℝ) ≤ (⌊C⌋₊ : ℝ) := Nat.cast_nonneg ⌊C⌋₊
    have hlog : 0 < Real.log ((⌊C⌋₊ : ℝ) + 3) := Real.log_pos (by linarith)
    dsimp only [c₁]
    positivity
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hev : ∀ᶠ n : ℕ+ in Filter.atTop, ∃ m : MetricSpace (Fin n),
      ¬@IsApproxOneMedian (Fin n) m _ (δ * Real.log (n : ℝ)) ((alg n).evalMetric m) := by
    rw [Filter.eventually_atTop]
    let Nstart : ℕ+ := ⟨max (max 4 N₀) (n₁ : ℕ), by omega⟩
    refine ⟨Nstart, fun n hn ↦ ?_⟩
    have hn_val : max (max 4 N₀) (n₁ : ℕ) ≤ (n : ℕ) := hn
    have hn4 : 4 ≤ (n : ℕ) := le_trans (le_trans (le_max_left 4 N₀) (le_max_left _ _)) hn_val
    have hnN₀ : N₀ ≤ (n : ℕ) := le_trans (le_trans (le_max_right 4 N₀) (le_max_left _ _)) hn_val
    have hnn₁ : n₁ ≤ n := show (n₁ : ℕ) ≤ (n : ℕ) from le_trans (le_max_right _ _) hn_val
    obtain ⟨Gexp, hGexp⟩ := hexp (Fin n) (by simpa only [Fintype.card_fin] using hnN₀)
    have hqK : (q n : ℝ) ≤ K * (n : ℝ) := by
      have h0 := hn₁ n hnn₁
      simp only [Real.norm_natCast] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_right 0 K₀) (Nat.cast_nonneg _))
    obtain ⟨Gfin, hconnF, zStar, y, -, -, heval_tr, hz_ge, hy_le⟩ :=
      exists_adversary_final_graph hGexp hn4 (le_max_left 0 K₀) hqK (alg n)
    let m := graphMetricSpace hconnF
    have heval : (alg n).evalMetric m = zStar :=
      (run_truncate_eq_of_queries_le _ (hq_bound n m)).symm.trans heval_tr
    refine ⟨m, fun happrox ↦ ?_⟩
    have hcost_le := (@IsApproxOneMedian.medianCost_le (Fin n) m _ _ _ happrox) y
    rw [heval, medianCost_graphMetricSpace, medianCost_graphMetricSpace] at hcost_le
    have hlog_pos : 0 < Real.log (n : ℝ) :=
      Real.log_pos (by linarith [show (4 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn4])
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    have hrhs : δ * Real.log (n : ℝ) * (∑ x : Fin n, (Gfin.dist y x : ℝ)) ≤
        (c₁ / 2) * (n : ℝ) * Real.log (n : ℝ) := by
      calc δ * Real.log (n : ℝ) * (∑ x : Fin n, (Gfin.dist y x : ℝ))
          ≤ δ * Real.log (n : ℝ) * (c₂ * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hy_le (by positivity)
        _ = (c₁ / 2) * (n : ℝ) * Real.log (n : ℝ) := by
            dsimp only [δ]
            field_simp [hc₂_pos.ne']
    have hpos_prod : 0 < c₁ * (n : ℝ) * Real.log (n : ℝ) := by positivity
    linarith
  refine ⟨δ, hδ_pos, hev, fun hall ↦ ?_⟩
  obtain ⟨n, m, hnot⟩ := hev.exists
  exact hnot (hall n m)

/-- Direct `Cslib.FreeM` corollary of **Theorem 18**: no family of deterministic `Cslib.FreeM`
distance-query programs making $O(n)$ queries (`Cslib.FreeM.countQueries`) achieves
`(δ * log n)`-approximation for arbitrarily small constants `δ > 0`. -/
theorem not_approx_log_of_isBigO_linear_queries_freeM
    (prog : ∀ n : ℕ+, Cslib.FreeM (DistQuery (Fin n)) (Fin n))
    (hq : ∃ q : ℕ+ → ℕ,
      (∀ (n : ℕ+) (m : MetricSpace (Fin n)),
        (prog n).countQueries (DistQuery.metricOracle (Fin n) m) ≤ q n) ∧
      Asymptotics.IsBigO Filter.atTop (fun n : ℕ+ ↦ (q n : ℝ)) (fun n : ℕ+ ↦ (n : ℝ))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ+ in Filter.atTop, ∃ m : MetricSpace (Fin n),
      ¬@IsApproxOneMedian (Fin n) m _ (δ * Real.log (n : ℝ))
        ((prog n).eval (DistQuery.metricOracle (Fin n) m)) := by
  rcases hq with ⟨q, hqb, hqO⟩
  have hO : IsBigOQuery (fun n ↦ OracleAlg.ofFreeM (prog n)) (fun n : ℕ+ ↦ (n : ℝ)) :=
    ⟨q, fun n m ↦ by simpa only [OracleAlg.metricQueries_ofFreeM] using hqb n m, hqO⟩
  obtain ⟨δ, hδ, hev, -⟩ := not_approx_log_of_isBigO_linear_queries _ hO
  refine ⟨δ, hδ, hev.mono fun n ⟨m, hm⟩ ↦ ⟨m, ?_⟩⟩
  simpa only [OracleAlg.evalMetric_ofFreeM] using hm

/-- Concrete unconditional joint non-vacuity witness for **Theorem 18** instantiated on the
1-query deterministic algorithm `firstPairMetricQueryAlg`. -/
theorem theorem18_nonvacuous_witness :
    IsBigOQuery firstPairMetricQueryAlg.tree (fun n : ℕ+ ↦ (n : ℝ)) ∧
      ∃ (δ : ℝ) (n : ℕ+) (m : MetricSpace (Fin n)),
        0 < δ ∧ 4 ≤ (n : ℕ) ∧
        ¬@IsApproxOneMedian (Fin n) m _ (δ * Real.log (n : ℝ))
          ((firstPairMetricQueryAlg.tree n).evalMetric m) := by
  have hO : IsBigOQuery firstPairMetricQueryAlg.tree (fun n : ℕ+ ↦ (n : ℝ)) := by
    refine ⟨fun _ ↦ 1, firstPairMetricQueryAlg_metricQueries_le_one, ?_⟩
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
    simp only [Nat.cast_one, norm_one, Real.norm_natCast, one_mul]
    exact_mod_cast n.pos
  obtain ⟨δ, hδ, hev, -⟩ := not_approx_log_of_isBigO_linear_queries _ hO
  have hge4 : ∀ᶠ n : ℕ+ in Filter.atTop, 4 ≤ (n : ℕ) :=
    Filter.eventually_atTop.mpr ⟨⟨4, by decide⟩, fun _ h ↦ h⟩
  obtain ⟨n, ⟨m, hm⟩, hn4⟩ := (hev.and hge4).exists
  exact ⟨hO, δ, n, m, hδ, hn4, hm⟩

end Papers.arxiv_2201_01436
