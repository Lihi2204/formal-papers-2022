module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Hessert and Sudipta Mallik,
   "The Inverse of the Incidence Matrix of a Unicyclic Graph", arXiv:2201.02580 (v1),
   https://arxiv.org/abs/2201.02580. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02580.EvenPinvMain

/-!
# Concrete Figure 1 Example and Intended-Domain Non-Vacuity Checks

This module formalizes the nine-vertex even unicyclic graph example in Figure 1 of Ryan Hessert
and Sudipta Mallik, *"The Inverse of the Incidence
Matrix of a Unicyclic Graph"* (`arXiv:2201.02580v1`, `main.tex`
lines 127–184), and verifies joint intended-domain non-vacuity of the main theorems and
corollaries.

## Main declarations

* **Certified finite distance helper**:
  `Papers.arxiv_2201_02580.connected_and_dist_eq_of_table`.
* **Figure 1 graph and structural invariants**:
  `Papers.arxiv_2201_02580.figOneEdge`, `Papers.arxiv_2201_02580.figOneEdge_def`,
  `Papers.arxiv_2201_02580.figOneGraph`, `Papers.arxiv_2201_02580.figOneGraph_adj`,
  `Papers.arxiv_2201_02580.instDecidableRelFigOneGraphAdj`,
  `Papers.arxiv_2201_02580.figOneEdge_mem_edgeFinset`,
  `Papers.arxiv_2201_02580.figOneEdgeEquiv`, `Papers.arxiv_2201_02580.figOneEdgeEquiv_def`,
  `Papers.arxiv_2201_02580.coe_figOneEdgeEquiv`,
  `Papers.arxiv_2201_02580.figOneDist`, `Papers.arxiv_2201_02580.figOneDist_def`,
  `Papers.arxiv_2201_02580.figOneGraph_connected`,
  `Papers.arxiv_2201_02580.figOneGraph_dist_eq`,
  `Papers.arxiv_2201_02580.figOneGraph_isUnicyclic`,
  `Papers.arxiv_2201_02580.figOneColoring`, `Papers.arxiv_2201_02580.figOneColoring_def`,
  `Papers.arxiv_2201_02580.figOneGraph_isBipartite`,
  `Papers.arxiv_2201_02580.figOneGraph_unicyclicCycle_edges`,
  `Papers.arxiv_2201_02580.figOneGraph_unicyclicCycle_length`,
  `Papers.arxiv_2201_02580.figOneGraph_unicyclicCycleVerts`,
  `Papers.arxiv_2201_02580.figOneGraph_closestCycleVertex`,
  `Papers.arxiv_2201_02580.figOneGraph_branchSize`,
  `Papers.arxiv_2201_02580.figOneGraph_sum_branchSize`.
* **Explicit `9 × 9` incidence matrix `M` and Moore–Penrose inverse `H`**:
  `Papers.arxiv_2201_02580.figOnePaperM`, `Papers.arxiv_2201_02580.figOnePaperM_def`,
  `Papers.arxiv_2201_02580.figOnePaperH`, `Papers.arxiv_2201_02580.figOnePaperH_def`,
  `Papers.arxiv_2201_02580.figOneGraph_incMatrix_eq`,
  `Papers.arxiv_2201_02580.isMoorePenroseInverse_figOnePaperM_figOnePaperH`,
  `Papers.arxiv_2201_02580.figOneGraph_pinv_eq`,
  `Papers.arxiv_2201_02580.figOneGraph_unicyclicPinvCandidate_eq`,
  `Papers.arxiv_2201_02580.figOneGraph_corollary_pendant_e1`,
  `Papers.arxiv_2201_02580.figOneGraph_corollary_cycle_diag_e6`,
  `Papers.arxiv_2201_02580.figOneGraph_intended_domain_witness`.

## Source correspondence

* `main.tex`:
  - Branch-size identity check (line 127) and Figure 1 example (,
    lines 129–184): `figOneGraph`, `figOneGraph_branchSize`, `figOneGraph_sum_branchSize`,
    `figOneGraph_incMatrix_eq`, `figOneGraph_pinv_eq`, `figOneGraph_unicyclicPinvCandidate_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_02580

open SimpleGraph
open scoped Matrix

/-! ### 1. Certified Finite Graph Distance Helper -/

section DistHelper

private lemma dist_table_le_walk_length {n : ℕ} {H : SimpleGraph (Fin n)} {d : Fin n → Fin n → ℕ}
    (hd_step : ∀ z x y : Fin n, H.Adj x y → d z y ≤ d z x + 1) (z : Fin n)
    {x y : Fin n} (p : H.Walk x y) :
    d z y ≤ d z x + p.length := by
  induction p with
  | nil => omega
  | @cons a b c hadj q ih =>
    have hstep := hd_step z a b hadj
    simp only [Walk.length_cons]
    omega

private lemma exists_walk_of_dist_table {n : ℕ} {H : SimpleGraph (Fin n)} {d : Fin n → Fin n → ℕ}
    (hd_zero : ∀ u v : Fin n, d u v = 0 ↔ u = v)
    (hd_pred : ∀ u v : Fin n, 0 < d u v → ∃ w : Fin n, H.Adj u w ∧ d w v + 1 = d u v) :
    ∀ (k : ℕ) {u v : Fin n}, d u v = k → ∃ p : H.Walk u v, p.length = k
  | 0, u, v, h0 => by
    obtain rfl := (hd_zero u v).mp h0
    exact ⟨Walk.nil, rfl⟩
  | k + 1, u, v, hk => by
    obtain ⟨w, hadj, hw⟩ := hd_pred u v (by omega)
    obtain ⟨q, hq⟩ := exists_walk_of_dist_table hd_zero hd_pred k (u := w) (v := v) (by omega)
    exact ⟨Walk.cons hadj q, by simp [hq]⟩

/-- Certifies connectedness and exact graph distances on `SimpleGraph (Fin n)` from a finite
distance table satisfying zero-diagonal, triangle-step, and predecessor properties. -/
theorem connected_and_dist_eq_of_table {n : ℕ} [NeZero n] {H : SimpleGraph (Fin n)}
    {d : Fin n → Fin n → ℕ}
    (hd_zero : ∀ u v : Fin n, d u v = 0 ↔ u = v)
    (hd_step : ∀ z x y : Fin n, H.Adj x y → d z y ≤ d z x + 1)
    (hd_pred : ∀ u v : Fin n, 0 < d u v → ∃ w : Fin n, H.Adj u w ∧ d w v + 1 = d u v) :
    H.Connected ∧ ∀ u v : Fin n, H.dist u v = d u v := by
  have hex : ∀ u v : Fin n, ∃ p : H.Walk u v, p.length = d u v :=
    fun u v ↦ exists_walk_of_dist_table hd_zero hd_pred (d u v) rfl
  have hConn : H.Connected := ⟨fun u v ↦ let ⟨p, _⟩ := hex u v; ⟨p⟩⟩
  refine ⟨hConn, fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := hex u v
  have hle : H.dist u v ≤ d u v := hp ▸ H.dist_le p
  obtain ⟨q, hq⟩ := hConn.exists_walk_length_eq_dist u v
  have hge : d u v ≤ H.dist u v := by
    have h0 := dist_table_le_walk_length hd_step u q
    rwa [(hd_zero u u).mpr rfl, zero_add, hq] at h0
  exact le_antisymm hle hge

end DistHelper

/-! ### 2. The Nine-Vertex Even Unicyclic Graph of Figure 1 -/

section FigureOneGraph

/-- Ordered tuple of the nine edges `e₁, …, e₉` of the graph in Figure 1 of `arXiv:2201.02580v1`,
where `k : Fin 9` represents vertex `k.val + 1` (and edge index `k` represents `e_{k.val + 1}`). -/
def figOneEdge : Fin 9 → Sym2 (Fin 9) :=
  ![s(3, 7), s(3, 5), s(0, 1), s(1, 4), s(1, 2), s(4, 6), s(3, 8), s(4, 8), s(3, 6)]

/-- Definitional unfolding of `figOneEdge`. -/
theorem figOneEdge_def :
    figOneEdge =
      ![s(3, 7), s(3, 5), s(0, 1), s(1, 4), s(1, 2), s(4, 6), s(3, 8), s(4, 8), s(3, 6)] := by
  unfold figOneEdge
  rfl

/-- The nine-vertex even unicyclic graph depicted in Figure 1 of `arXiv:2201.02580v1`, on vertex
set `Fin 9` (`0, …, 8` corresponding to paper vertices `1, …, 9`). -/
def figOneGraph : SimpleGraph (Fin 9) where
  Adj u v := s(u, v) ∈ Finset.univ.image figOneEdge
  symm := ⟨fun u v h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u h ↦ by
    change s(u, u) ∈ Finset.univ.image figOneEdge at h
    unfold figOneEdge at h
    revert u h
    decide⟩

/-- Adjacency characterization for `figOneGraph`. -/
@[simp, grind =]
theorem figOneGraph_adj (u v : Fin 9) :
    figOneGraph.Adj u v ↔ s(u, v) ∈ Finset.univ.image figOneEdge := by
  unfold figOneGraph
  rfl

/-- Decidable adjacency instance for `figOneGraph`. -/
instance instDecidableRelFigOneGraphAdj : DecidableRel figOneGraph.Adj :=
  fun u v ↦ decidable_of_iff (s(u, v) ∈ Finset.univ.image figOneEdge) (figOneGraph_adj u v).symm

/-- Every edge `figOneEdge k` belongs to `figOneGraph.edgeFinset`. -/
theorem figOneEdge_mem_edgeFinset (k : Fin 9) : figOneEdge k ∈ figOneGraph.edgeFinset := by
  unfold figOneEdge
  fin_cases k <;> dsimp <;>
    rw [mem_edgeFinset, mem_edgeSet, figOneGraph_adj, figOneEdge_def] <;> decide

/-- Explicit edge bijection `Fin 9 ≃ figOneGraph.edgeFinset` matching the paper's edge numbering
`e₁, …, e₉`. -/
def figOneEdgeEquiv : Fin 9 ≃ figOneGraph.edgeFinset where
  toFun k := ⟨figOneEdge k, figOneEdge_mem_edgeFinset k⟩
  invFun e :=
    if e.1 = s(3, 7) then 0 else if e.1 = s(3, 5) then 1 else if e.1 = s(0, 1) then 2
    else if e.1 = s(1, 4) then 3 else if e.1 = s(1, 2) then 4 else if e.1 = s(4, 6) then 5
    else if e.1 = s(3, 8) then 6 else if e.1 = s(4, 8) then 7 else 8
  left_inv k := by
    dsimp only
    unfold figOneEdge
    fin_cases k <;> decide
  right_inv := fun ⟨e, he⟩ ↦ Subtype.ext <| by
    dsimp only
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeFinset, mem_edgeSet, figOneGraph_adj] at he
      unfold figOneEdge at he ⊢
      revert u v he
      decide

/-- Definitional unfolding of `figOneEdgeEquiv` on forward application. -/
theorem figOneEdgeEquiv_def (k : Fin 9) :
    figOneEdgeEquiv k = ⟨figOneEdge k, figOneEdge_mem_edgeFinset k⟩ := by
  unfold figOneEdgeEquiv
  rfl

@[simp, grind =]
theorem coe_figOneEdgeEquiv (k : Fin 9) :
    (figOneEdgeEquiv k : Sym2 (Fin 9)) = figOneEdge k := by
  rw [figOneEdgeEquiv_def]

/-- Exact `9 × 9` shortest-path distance table for `figOneGraph`. -/
def figOneDist : Fin 9 → Fin 9 → ℕ :=
  ![![0, 1, 2, 4, 2, 5, 3, 5, 3], ![1, 0, 1, 3, 1, 4, 2, 4, 2], ![2, 1, 0, 4, 2, 5, 3, 5, 3],
    ![4, 3, 4, 0, 2, 1, 1, 1, 1], ![2, 1, 2, 2, 0, 3, 1, 3, 1], ![5, 4, 5, 1, 3, 0, 2, 2, 2],
    ![3, 2, 3, 1, 1, 2, 0, 2, 2], ![5, 4, 5, 1, 3, 2, 2, 0, 2], ![3, 2, 3, 1, 1, 2, 2, 2, 0]]

/-- Definitional unfolding of `figOneDist`. -/
theorem figOneDist_def :
    figOneDist =
      ![![0, 1, 2, 4, 2, 5, 3, 5, 3], ![1, 0, 1, 3, 1, 4, 2, 4, 2], ![2, 1, 0, 4, 2, 5, 3, 5, 3],
        ![4, 3, 4, 0, 2, 1, 1, 1, 1], ![2, 1, 2, 2, 0, 3, 1, 3, 1], ![5, 4, 5, 1, 3, 0, 2, 2, 2],
        ![3, 2, 3, 1, 1, 2, 0, 2, 2], ![5, 4, 5, 1, 3, 2, 2, 0, 2],
        ![3, 2, 3, 1, 1, 2, 2, 2, 0]] := by
  unfold figOneDist
  rfl

private lemma figOneGraph_connected_and_dist :
    figOneGraph.Connected ∧ ∀ u v : Fin 9, figOneGraph.dist u v = figOneDist u v := by
  refine connected_and_dist_eq_of_table (by decide) (fun z ↦ ?_) (fun u ↦ ?_)
  · fin_cases z <;> decide
  · fin_cases u <;> decide

/-- `figOneGraph` is connected. -/
theorem figOneGraph_connected : figOneGraph.Connected :=
  figOneGraph_connected_and_dist.1

/-- Exact distance formula `figOneGraph.dist u v = figOneDist u v`. -/
theorem figOneGraph_dist_eq (u v : Fin 9) : figOneGraph.dist u v = figOneDist u v :=
  figOneGraph_connected_and_dist.2 u v

/-- `figOneGraph` is a unicyclic graph (`9` vertices, `9` edges, and connected). -/
theorem figOneGraph_isUnicyclic : figOneGraph.IsUnicyclic := by
  rw [isUnicyclic_iff]
  refine ⟨figOneGraph_connected, ?_⟩
  rw [← Fintype.card_coe, ← Fintype.card_congr figOneEdgeEquiv]

/-- Explicit proper `2`-coloring of `figOneGraph`, assigning color `0` to `{0, 2, 3, 4}` (paper
vertices `{1, 3, 4, 5}`) and color `1` to `{1, 5, 6, 7, 8}` (paper vertices `{2, 6, 7, 8, 9}`). -/
def figOneColoring : figOneGraph.Coloring (Fin 2) :=
  Coloring.mk (![0, 1, 0, 0, 0, 1, 1, 1, 1] : Fin 9 → Fin 2)
    (fun {u v} h ↦ by
      rw [figOneGraph_adj, figOneEdge_def] at h
      revert u v h
      decide)

/-- Definitional unfolding of `figOneColoring`. -/
theorem figOneColoring_def (v : Fin 9) :
    figOneColoring v = (![0, 1, 0, 0, 0, 1, 1, 1, 1] : Fin 9 → Fin 2) v := by
  unfold figOneColoring
  rfl

/-- `figOneGraph` is bipartite (an even unicyclic graph). -/
theorem figOneGraph_isBipartite : figOneGraph.IsBipartite :=
  ⟨figOneColoring⟩

private lemma figOneAdj (u v : Fin 9)
    (h : s(u, v) ∈ Finset.univ.image
      ![s(3, 7), s(3, 5), s(0, 1), s(1, 4), s(1, 2), s(4, 6), s(3, 8), s(4, 8), s(3, 6)]) :
    figOneGraph.Adj u v := by
  rwa [figOneGraph_adj, figOneEdge_def]

private def figOneCycleWalk : figOneGraph.Walk 4 4 :=
  Walk.cons (figOneAdj 4 6 (by decide))
    (Walk.cons (figOneAdj 6 3 (by decide))
      (Walk.cons (figOneAdj 3 8 (by decide))
        (Walk.cons (figOneAdj 8 4 (by decide)) Walk.nil)))

private lemma figOneCycleWalk_isCycle : figOneCycleWalk.IsCycle := by
  unfold figOneCycleWalk
  refine (Walk.cons_isCycle_iff _ _).mpr ⟨?_, ?_⟩
  · rw [Walk.isPath_def]
    decide
  · decide

/-- The unique cycle of `figOneGraph` has edge set `{e₆, e₉, e₇, e₈} =
{s(4, 6), s(6, 3), s(3, 8), s(8, 4)}`. -/
theorem figOneGraph_unicyclicCycle_edges :
    (unicyclicCycle figOneGraph_isUnicyclic).edges =
      {s(4, 6), s(6, 3), s(3, 8), s(8, 4)} := by
  rw [← simpleCycle_eq_unicyclicCycle figOneGraph_isUnicyclic
    (SimpleCycle.ofWalk figOneCycleWalk figOneCycleWalk_isCycle),
    SimpleCycle.edges_ofWalk_eq_toFinset]
  unfold figOneCycleWalk
  decide

/-- The unique cycle of `figOneGraph` has length `4`. -/
theorem figOneGraph_unicyclicCycle_length :
    (unicyclicCycle figOneGraph_isUnicyclic).length = 4 := by
  rw [← simpleCycle_eq_unicyclicCycle figOneGraph_isUnicyclic
    (SimpleCycle.ofWalk figOneCycleWalk figOneCycleWalk_isCycle),
    SimpleCycle.length_ofWalk]
  unfold figOneCycleWalk
  rfl

/-- The cycle vertex set of `figOneGraph` is `{3, 4, 6, 8}` (paper vertices `{4, 5, 7, 9}`). -/
theorem figOneGraph_unicyclicCycleVerts :
    unicyclicCycleVerts figOneGraph_isUnicyclic = {3, 4, 6, 8} := by
  ext v
  rw [mem_unicyclicCycleVerts_iff, figOneGraph_unicyclicCycle_edges]
  revert v
  decide

/-- Evaluation of `closestCycleVertex` on every vertex of `figOneGraph`. -/
theorem figOneGraph_closestCycleVertex (v : Fin 9) :
    closestCycleVertex figOneGraph_isUnicyclic v =
      (![4, 4, 4, 3, 4, 3, 6, 3, 8] : Fin 9 → Fin 9) v := by
  have hmem : ∀ u : Fin 9, u ∈ ({3, 4, 6, 8} : Finset (Fin 9)) →
      u ∈ unicyclicCycleVerts figOneGraph_isUnicyclic := by
    rw [figOneGraph_unicyclicCycleVerts]
    exact fun _ h ↦ h
  have h3 : closestCycleVertex figOneGraph_isUnicyclic 3 = 3 :=
    closestCycleVertex_eq_self figOneGraph_isUnicyclic (hmem 3 (by decide))
  have h4 : closestCycleVertex figOneGraph_isUnicyclic 4 = 4 :=
    closestCycleVertex_eq_self figOneGraph_isUnicyclic (hmem 4 (by decide))
  have h6 : closestCycleVertex figOneGraph_isUnicyclic 6 = 6 :=
    closestCycleVertex_eq_self figOneGraph_isUnicyclic (hmem 6 (by decide))
  have h8 : closestCycleVertex figOneGraph_isUnicyclic 8 = 8 :=
    closestCycleVertex_eq_self figOneGraph_isUnicyclic (hmem 8 (by decide))
  have h1 : closestCycleVertex figOneGraph_isUnicyclic 1 = 4 := by
    rw [closestCycleVertex_eq_of_adj_of_notMem figOneGraph_isUnicyclic
      (figOneAdj 1 4 (by decide))
      (by rw [figOneGraph_unicyclicCycle_edges]; decide), h4]
  fin_cases v <;> dsimp
  · rw [closestCycleVertex_eq_of_adj_of_notMem figOneGraph_isUnicyclic
      (figOneAdj 0 1 (by decide)) (by rw [figOneGraph_unicyclicCycle_edges]; decide), h1]
  · exact h1
  · rw [closestCycleVertex_eq_of_adj_of_notMem figOneGraph_isUnicyclic
      (figOneAdj 2 1 (by decide)) (by rw [figOneGraph_unicyclicCycle_edges]; decide), h1]
  · exact h3
  · exact h4
  · rw [closestCycleVertex_eq_of_adj_of_notMem figOneGraph_isUnicyclic
      (figOneAdj 5 3 (by decide)) (by rw [figOneGraph_unicyclicCycle_edges]; decide), h3]
  · exact h6
  · rw [closestCycleVertex_eq_of_adj_of_notMem figOneGraph_isUnicyclic
      (figOneAdj 7 3 (by decide)) (by rw [figOneGraph_unicyclicCycle_edges]; decide), h3]
  · exact h8

/-- Exact branch sizes `n₄ = 3`, `n₅ = 4`, `n₇ = 1`, `n₉ = 1` for the four cycle vertices of
`figOneGraph`. -/
theorem figOneGraph_branchSize :
    branchSize figOneGraph_isUnicyclic 3 = 3 ∧
      branchSize figOneGraph_isUnicyclic 4 = 4 ∧
      branchSize figOneGraph_isUnicyclic 6 = 1 ∧
      branchSize figOneGraph_isUnicyclic 8 = 1 := by
  have hbr : ∀ t : Fin 9, branchSize figOneGraph_isUnicyclic t =
      (Finset.univ.filter fun j : Fin 9 ↦
        (![4, 4, 4, 3, 4, 3, 6, 3, 8] : Fin 9 → Fin 9) j = t).card := by
    intro t
    rw [branchSize_def, branchVerts_eq_filter]
    simp_rw [figOneGraph_closestCycleVertex]
  rw [hbr 3, hbr 4, hbr 6, hbr 8]
  decide

/-- The four cycle branch sizes of `figOneGraph` sum to `3 + 4 + 1 + 1 = 9`. -/
theorem figOneGraph_sum_branchSize :
    ∑ t ∈ unicyclicCycleVerts figOneGraph_isUnicyclic,
      branchSize figOneGraph_isUnicyclic t = 9 := by
  simpa using sum_branchSize_eq_card figOneGraph_isUnicyclic

end FigureOneGraph

/-! ### 3. Explicit `9 × 9` Incidence Matrix `M` and Pseudoinverse `H` -/

section FigureOneMatrices

private def figOnePaperMInt : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 1, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0]]

private def figOnePaperH36Int : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of ![![4, -4, 4, 4, 4, -4, -4, 32, -4], ![4, -4, 4, 4, 4, 32, -4, -4, -4],
    ![32, 4, -4, -4, -4, 4, 4, 4, 4], ![-24, 24, -24, 12, 12, -12, -12, -12, -12],
    ![-4, 4, 32, -4, -4, 4, 4, 4, 4], ![10, -10, 10, -8, 10, 8, 17, 8, -1],
    ![-6, 6, -6, 12, -6, -12, -3, -12, 15], ![10, -10, 10, -8, 10, 8, -1, 8, 17],
    ![-6, 6, -6, 12, -6, -12, 15, -12, -3]]

/-- The `9 × 9` real incidence matrix `M` displayed for Figure 1 of `arXiv:2201.02580v1`. -/
noncomputable def figOnePaperM : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 1, 0, 1, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0]]

/-- Definitional unfolding of `figOnePaperM`. -/
theorem figOnePaperM_def :
    figOnePaperM = Matrix.of ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 1, 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 0, 1, 0, 1, 0],
      ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, 1, 0]] := by
  unfold figOnePaperM
  rfl

/-- The `9 × 9` real Moore–Penrose inverse matrix `H = (1 / 36) • […]` displayed for Figure 1 of
`arXiv:2201.02580v1`. -/
noncomputable def figOnePaperH : Matrix (Fin 9) (Fin 9) ℝ :=
  (1 / 36 : ℝ) • Matrix.of ![![4, -4, 4, 4, 4, -4, -4, 32, -4], ![4, -4, 4, 4, 4, 32, -4, -4, -4],
    ![32, 4, -4, -4, -4, 4, 4, 4, 4], ![-24, 24, -24, 12, 12, -12, -12, -12, -12],
    ![-4, 4, 32, -4, -4, 4, 4, 4, 4], ![10, -10, 10, -8, 10, 8, 17, 8, -1],
    ![-6, 6, -6, 12, -6, -12, -3, -12, 15], ![10, -10, 10, -8, 10, 8, -1, 8, 17],
    ![-6, 6, -6, 12, -6, -12, 15, -12, -3]]

/-- Definitional unfolding of `figOnePaperH`. -/
theorem figOnePaperH_def :
    figOnePaperH = (1 / 36 : ℝ) • Matrix.of ![![4, -4, 4, 4, 4, -4, -4, 32, -4],
      ![4, -4, 4, 4, 4, 32, -4, -4, -4], ![32, 4, -4, -4, -4, 4, 4, 4, 4],
      ![-24, 24, -24, 12, 12, -12, -12, -12, -12], ![-4, 4, 32, -4, -4, 4, 4, 4, 4],
      ![10, -10, 10, -8, 10, 8, 17, 8, -1], ![-6, 6, -6, 12, -6, -12, -3, -12, 15],
      ![10, -10, 10, -8, 10, 8, -1, 8, 17], ![-6, 6, -6, 12, -6, -12, 15, -12, -3]] := by
  unfold figOnePaperH
  rfl

private lemma figOnePaperM_eq_map :
    figOnePaperM = figOnePaperMInt.map (Int.castRingHom ℝ) := by
  rw [figOnePaperM_def]
  unfold figOnePaperMInt
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma figOnePaperH_eq_smul_map :
    figOnePaperH = (1 / 36 : ℝ) • figOnePaperH36Int.map (Int.castRingHom ℝ) := by
  rw [figOnePaperH_def]
  unfold figOnePaperH36Int
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma figOneIncInt_eq :
    (Matrix.of fun i j : Fin 9 ↦ if i ∈ figOneEdge j then (1 : ℤ) else 0) = figOnePaperMInt := by
  unfold figOneEdge figOnePaperMInt
  decide

/-- Under the edge numbering `figOneEdgeEquiv`, the vertex-edge incidence matrix of `figOneGraph`
equals `figOnePaperM`. -/
theorem figOneGraph_incMatrix_eq :
    (figOneGraph.edgeIncMatrix ℝ).reindex (Equiv.refl (Fin 9)) figOneEdgeEquiv.symm =
      figOnePaperM := by
  rw [figOnePaperM_eq_map, ← figOneIncInt_eq]
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_symm, edgeIncMatrix_apply, coe_figOneEdgeEquiv, Matrix.map_apply,
    Matrix.of_apply, eq_intCast]
  by_cases h : i ∈ figOneEdge j <;> simp [h]

private lemma figOneInt_mhm :
    figOnePaperMInt * figOnePaperH36Int * figOnePaperMInt = (36 : ℤ) • figOnePaperMInt := by
  unfold figOnePaperMInt figOnePaperH36Int
  decide

private lemma figOneInt_hmh :
    figOnePaperH36Int * figOnePaperMInt * figOnePaperH36Int = (36 : ℤ) • figOnePaperH36Int := by
  unfold figOnePaperMInt figOnePaperH36Int
  decide

private lemma figOneInt_mh_transpose :
    (figOnePaperMInt * figOnePaperH36Int).transpose = figOnePaperMInt * figOnePaperH36Int := by
  unfold figOnePaperMInt figOnePaperH36Int
  decide

private lemma figOneInt_hm_transpose :
    (figOnePaperH36Int * figOnePaperMInt).transpose = figOnePaperH36Int * figOnePaperMInt := by
  unfold figOnePaperMInt figOnePaperH36Int
  decide

/-- Direct verification that `figOnePaperH` satisfies all four Moore–Penrose equations for
`figOnePaperM`. -/
theorem isMoorePenroseInverse_figOnePaperM_figOnePaperH :
    Matrix.IsMoorePenroseInverse figOnePaperM figOnePaperH := by
  rw [Matrix.isMoorePenroseInverse_iff, figOnePaperM_eq_map, figOnePaperH_eq_smul_map]
  let f := Int.castRingHom ℝ
  have hMHM : (figOnePaperMInt.map f) * (figOnePaperH36Int.map f) * (figOnePaperMInt.map f) =
      (36 : ℝ) • (figOnePaperMInt.map f) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, figOneInt_mhm]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, smul_eq_mul]
    simp [f]
  have hHMH : (figOnePaperH36Int.map f) * (figOnePaperMInt.map f) * (figOnePaperH36Int.map f) =
      (36 : ℝ) • (figOnePaperH36Int.map f) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, figOneInt_hmh]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, smul_eq_mul]
    simp [f]
  have hMH_sym : ((figOnePaperMInt.map f) * (figOnePaperH36Int.map f)).IsHermitian := by
    rw [← Matrix.map_mul]
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simpa [f] using congrArg f (congrFun (congrFun figOneInt_mh_transpose i) j)
  have hHM_sym : ((figOnePaperH36Int.map f) * (figOnePaperMInt.map f)).IsHermitian := by
    rw [← Matrix.map_mul]
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simpa [f] using congrArg f (congrFun (congrFun figOneInt_hm_transpose i) j)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, hMHM, smul_smul,
      (by norm_num : (1 / 36 : ℝ) * 36 = 1), one_smul]
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hHMH, smul_smul,
      (by norm_num : (1 / 36 : ℝ) * (1 / 36) * 36 = 1 / 36)]
  · rw [Matrix.mul_smul]
    exact hMH_sym.smul (by simp)
  · rw [Matrix.smul_mul]
    exact hHM_sym.smul (by simp)

private lemma isMoorePenroseInverse_of_reindex {m n m' n' : Type*}
    [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    {A : Matrix m n ℝ} {B : Matrix n m ℝ} (e₁ : m ≃ m') (e₂ : n ≃ n')
    (h : Matrix.IsMoorePenroseInverse (A.reindex e₁ e₂) (B.reindex e₂ e₁)) :
    Matrix.IsMoorePenroseInverse A B := by
  rw [Matrix.isMoorePenroseInverse_iff] at h ⊢
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (Matrix.reindex e₁ e₂).injective
    simpa only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using h1
  · apply (Matrix.reindex e₂ e₁).injective
    simpa only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv] using h2
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    have hij := h3.apply (e₁ i) (e₁ j)
    simpa only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] using hij
  · refine Matrix.IsHermitian.ext fun i j ↦ ?_
    have hij := h4.apply (e₂ i) (e₂ j)
    simpa only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] using hij

/-- Under `figOneEdgeEquiv`, the Moore–Penrose inverse `(figOneGraph.edgeIncMatrix ℝ).pinv`
equals the `9 × 9` matrix `figOnePaperH`. -/
theorem figOneGraph_pinv_eq :
    (figOneGraph.edgeIncMatrix ℝ).pinv.reindex figOneEdgeEquiv.symm (Equiv.refl (Fin 9)) =
      figOnePaperH := by
  have hMP_re : Matrix.IsMoorePenroseInverse
      ((figOneGraph.edgeIncMatrix ℝ).reindex (Equiv.refl (Fin 9)) figOneEdgeEquiv.symm)
      ((figOnePaperH.reindex figOneEdgeEquiv (Equiv.refl (Fin 9))).reindex
        figOneEdgeEquiv.symm (Equiv.refl (Fin 9))) := by
    rw [figOneGraph_incMatrix_eq]
    have hre : (figOnePaperH.reindex figOneEdgeEquiv (Equiv.refl (Fin 9))).reindex
        figOneEdgeEquiv.symm (Equiv.refl (Fin 9)) = figOnePaperH := by
      ext i j
      simp
    rw [hre]
    exact isMoorePenroseInverse_figOnePaperM_figOnePaperH
  have hMP := isMoorePenroseInverse_of_reindex (Equiv.refl (Fin 9)) figOneEdgeEquiv.symm hMP_re
  rw [← hMP.eq_pinv]
  ext i j
  simp

/-- Cross-check: evaluating the combinatorial formula `unicyclicPinvCandidate` on `figOneGraph`
under `figOneEdgeEquiv` reproduces `figOnePaperH`. -/
theorem figOneGraph_unicyclicPinvCandidate_eq :
    (unicyclicPinvCandidate figOneGraph_isUnicyclic).reindex
        figOneEdgeEquiv.symm (Equiv.refl (Fin 9)) =
      figOnePaperH := by
  rw [← pinv_edgeIncMatrix_eq_unicyclicPinvCandidate
    figOneGraph_isUnicyclic figOneGraph_isBipartite]
  exact figOneGraph_pinv_eq

end FigureOneMatrices

/-! ### 4. Joint Intended-Domain Non-Vacuity & Corollary Benchmarks -/

section Benchmarks

/-- Positive and negative pendant-entry check on `figOneGraph` for `e₁ = s(3, 7)` (paper edge
`{4, 8}`): at pendant endpoint `7` (paper vertex `8`), `M⁺_{1, 8} = 8 / 9`, whereas at non-pendant
endpoint `3` (paper vertex `4`), `M⁺_{1, 4} = 1 / 9 ≠ 8 / 9`. -/
theorem figOneGraph_corollary_pendant_e1 :
    figOneGraph.IsPendant 7 ∧
      (7 : Fin 9) ∈ (figOneEdgeEquiv 0).1 ∧
      (figOneGraph.edgeIncMatrix ℝ).pinv (figOneEdgeEquiv 0) 7 = 8 / 9 ∧
      ¬figOneGraph.IsPendant 3 ∧
      (figOneGraph.edgeIncMatrix ℝ).pinv (figOneEdgeEquiv 0) 3 = 1 / 9 := by
  have h7 : figOneGraph.IsPendant 7 := by
    rw [isPendant_iff, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp only [figOneGraph_adj, figOneEdge_def]
    decide
  have h3 : ¬figOneGraph.IsPendant 3 := by
    rw [isPendant_iff, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    simp only [figOneGraph_adj, figOneEdge_def]
    decide
  have hp7 : (figOneGraph.edgeIncMatrix ℝ).pinv (figOneEdgeEquiv 0) 7 = 8 / 9 := by
    have hmem : (7 : Fin 9) ∈ (figOneEdgeEquiv 0).1 := by
      rw [coe_figOneEdgeEquiv, figOneEdge_def]
      decide
    have h := (pinv_edgeIncMatrix_eq_sub_one_div_iff
      figOneGraph_isUnicyclic figOneGraph_isBipartite (figOneEdgeEquiv 0) 7).mpr ⟨h7, hmem⟩
    rw [Fintype.card_fin] at h
    norm_num at h
    exact h
  have hp3 : (figOneGraph.edgeIncMatrix ℝ).pinv (figOneEdgeEquiv 0) 3 = 1 / 9 := by
    have h := congrFun (congrFun figOneGraph_pinv_eq 0) 3
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm,
      Equiv.refl_apply, figOnePaperH_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul] at h
    norm_num at h ⊢
    exact h
  have hmem7 : (7 : Fin 9) ∈ (figOneEdgeEquiv 0).1 := by
    rw [coe_figOneEdgeEquiv, figOneEdge_def]
    decide
  exact ⟨h7, hmem7, hp7, h3, hp3⟩

/-- Positive and negative diagonal-entry check on `figOneGraph`: for cycle edge `e₆` (`k = 5`),
`(M⁺ * M)_{e₆, e₆} = 3 / 4`, whereas for bridge edge `e₁` (`k = 0`), `(M⁺ * M)_{e₁, e₁} = 1`. -/
theorem figOneGraph_corollary_cycle_diag_e6 :
    ((figOneGraph.edgeIncMatrix ℝ).pinv * figOneGraph.edgeIncMatrix ℝ)
        (figOneEdgeEquiv 5) (figOneEdgeEquiv 5) = 3 / 4 ∧
      ((figOneGraph.edgeIncMatrix ℝ).pinv * figOneGraph.edgeIncMatrix ℝ)
        (figOneEdgeEquiv 0) (figOneEdgeEquiv 0) = 1 := by
  have he6 : (figOneEdgeEquiv 5).1 ∈ (unicyclicCycle figOneGraph_isUnicyclic).edges := by
    rw [figOneGraph_unicyclicCycle_edges, coe_figOneEdgeEquiv, figOneEdge_def]
    decide
  have hdiag6 := (pinv_mul_edgeIncMatrix_diag_eq_iff
    figOneGraph_isUnicyclic figOneGraph_isBipartite (figOneEdgeEquiv 5)).mpr he6
  rw [figOneGraph_unicyclicCycle_length] at hdiag6
  norm_num at hdiag6
  have he1 : figOneEdge 0 ∉ (unicyclicCycle figOneGraph_isUnicyclic).edges := by
    rw [figOneGraph_unicyclicCycle_edges, figOneEdge_def]
    decide
  have hdiag1 : ((figOneGraph.edgeIncMatrix ℝ).pinv * figOneGraph.edgeIncMatrix ℝ)
      (figOneEdgeEquiv 0) (figOneEdgeEquiv 0) = 1 := by
    rw [pinv_edgeIncMatrix_eq_unicyclicPinvCandidate
        figOneGraph_isUnicyclic figOneGraph_isBipartite,
      unicyclicPinvCandidate_mul_edgeIncMatrix
        figOneGraph_isUnicyclic figOneGraph_isBipartite]
    simp [he1]
  exact ⟨hdiag6, hdiag1⟩

/-- Joint intended-domain non-vacuity witness: `figOneGraph` simultaneously inhabits unicyclicity,
bipartiteness, a cycle of length `4`, multi-level tree branches (`branchSize = 4` at `4`), pendant
vertices, singular square incidence matrix (`¬IsUnit figOnePaperM`), and exact agreement between
`Matrix.pinv`, `unicyclicPinvCandidate`, and `figOnePaperH`. -/
theorem figOneGraph_intended_domain_witness :
    figOneGraph.IsUnicyclic ∧
      figOneGraph.IsBipartite ∧
      (unicyclicCycle figOneGraph_isUnicyclic).length = 4 ∧
      branchSize figOneGraph_isUnicyclic 4 = 4 ∧
      figOneGraph.IsPendant 7 ∧
      ¬IsUnit figOnePaperM ∧
      (figOneGraph.edgeIncMatrix ℝ).pinv =
        unicyclicPinvCandidate figOneGraph_isUnicyclic := by
  refine ⟨figOneGraph_isUnicyclic, figOneGraph_isBipartite, figOneGraph_unicyclicCycle_length,
    figOneGraph_branchSize.2.1, figOneGraph_corollary_pendant_e1.1, ?_,
    pinv_edgeIncMatrix_eq_unicyclicPinvCandidate
      figOneGraph_isUnicyclic figOneGraph_isBipartite⟩
  rw [← figOneGraph_incMatrix_eq,
    isUnit_edgeIncMatrix_reindex_iff_not_isBipartite figOneGraph_isUnicyclic]
  exact not_not.mpr figOneGraph_isBipartite

end Benchmarks

end Papers.arxiv_2201_02580
