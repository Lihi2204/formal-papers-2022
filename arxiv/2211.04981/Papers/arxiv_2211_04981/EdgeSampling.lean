module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.PMF.UniformSubset
public import Papers.arxiv_2211_04981.AnalyticFactory
public import Papers.arxiv_2211_04981.GraphLightHeavy
import CslibFrontier.Probability.Option
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Exact and Optimal Sublinear-Time Edge Sampling (Algorithms 1–2, Lemma 3, Theorem 4)

This module formalizes the edge-sampling algorithms and main results of Section 3 of
Eden–Narayanan–Tětek (`arXiv:2211.04981`, `main.tex:697-783`):

* **Algorithm 1** (`trySampleEdge`): $\Theta(1)$-approximate
  single-attempt edge sampler using at most `5` graph queries (`≥ 2` queries per call).
* **Lemma 3** (`trySampleEdge_light_prob`, `trySampleEdge_heavy_prob`,
  `trySampleEdge_nonedge_prob`): exact output probabilities
  `1 / (3 n θ)` for light directed edges, `(2/3) * (d_ℓ(v) / d(v)) / (n θ)` for heavy directed
  edges, and `0` for non-edges.
* **Algorithm 2** (`sampleEdgeOnce`, `sampleEdge`, `sampleUndirectedEdge`): exact uniform edge
  sampler using Corollary 2
  (`AnalyticFactory.invTwoMulFactory`) for rejection sampling on heavy edges.
* **Theorem 4** (`sampleEdge_generates_directed`, `sampleUndirectedEdge_generates`,
  `sampleEdge_expectedQueries_le`, `sampleEdge_expectedQueries_ge`, `main_edge_sampling`):
  exact uniformity on both directed and undirected edges (holding for any upper bound `mHat ≥ m`
  per `main.tex:697`) and exact expected query complexity `Θ(n / √m)` (and `Θ(n √mHat / m)`).
* **Source-statement clarification & non-vacuity** (`twoHubGraph`,
  `sampleEdge_literal_y0_nonuniform`, `edge_sampling_nonvacuous`): concrete 28-vertex witness
  proving that the literal `If Y = 0: Return vw` test in `main.tex:743` breaks exact directed-edge
  uniformity, and witnessing joint satisfiability of all standing hypotheses.

## Main definitions

* `Papers.arxiv_2211_04981.dirEdgeFinset`: finite set of directed edges of `G`.
* `Papers.arxiv_2211_04981.trySampleEdge`: Algorithm 1.
* `Papers.arxiv_2211_04981.sampleEdgeOnce`, `sampleEdge`, `sampleUndirectedEdge`: Algorithm 2.
* `Papers.arxiv_2211_04981.sampleEdgeLiteralY0`: literal `Y = 0` variant of Algorithm 2.

## Main results

* `trySampleEdge_light_prob`, `trySampleEdge_heavy_prob`, `trySampleEdge_nonedge_prob`: Lemma 3.
* `sampleEdge_generates_directed`, `sampleUndirectedEdge_generates`,
  `sampleEdge_expectedQueries_le`, `sampleEdge_expectedQueries_ge`, `main_edge_sampling`:
  Theorem 4.
* `sampleEdge_literal_y0_nonuniform`: disproof of the literal `Y = 0` condition (`main.tex:743`).
* `edge_sampling_nonvacuous`: concrete non-degenerate joint witness on `Fin 28`.
-/

public section

open scoped ENNReal unitInterval BigOperators
open Finset

namespace Papers.arxiv_2211_04981

/-! ### Directed Edges and Termination Helpers -/

/-- The finite set of directed edges `(u, v)` of a finite simple graph `G`. -/
@[expose] def dirEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (V × V) :=
  Finset.univ.filter fun e ↦ G.Adj e.1 e.2

theorem card_dirEdgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(dirEdgeFinset G) = 2 * #G.edgeFinset := by
  classical
  have h1 : #(dirEdgeFinset G) = ∑ v : V, #(G.neighborFinset v) := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun e _ ↦ ⟨e.1, e.2⟩) ?_ ?_ ?_
    · intro e he
      rw [dirEdgeFinset, Finset.mem_filter] at he
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset e.1 e.2).mpr he.2⟩
    · intro e₁ _ e₂ _ h
      cases e₁; cases e₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Prod.ext h.1 h.2
    · intro p hp
      rw [Finset.mem_sigma] at hp
      exact ⟨(p.1, p.2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (G.mem_neighborFinset p.1 p.2).mp hp.2⟩, rfl⟩
  rw [h1]
  simp_rw [G.card_neighborFinset_eq_degree]
  exact G.sum_degrees_eq_twice_card_edges

private theorem tsum_outputProb_ofPMF {V : Type} {n : ℕ} {α : Type} (p : PMF α)
    (o : (q : GraphQuery V n) → q.Response) :
    ∑' a : α, (GraphQueryAlg.ofPMF p : GraphQueryAlg V n α).outputProb o a = 1 := by
  simp_rw [GraphQueryAlg.outputProb_ofPMF]
  exact p.tsum_coe

private theorem tsum_outputProb_ask {V : Type} {n : ℕ} (q : GraphQuery V n)
    (o : (q' : GraphQuery V n) → q'.Response) :
    ∑' r : q.Response, (GraphQueryAlg.ask q).outputProb o r = 1 := by
  simp_rw [GraphQueryAlg.outputProb_ask]
  exact (PMF.pure (o q)).tsum_coe

private theorem tsum_outputProb_bind {V : Type} {n : ℕ} {α β : Type}
    (A : GraphQueryAlg V n α) (f : α → GraphQueryAlg V n β)
    (o : (q : GraphQuery V n) → q.Response)
    (hA : ∑' a : α, A.outputProb o a = 1)
    (hf : ∀ a : α, ∑' b : β, (f a).outputProb o b = 1) :
    ∑' b : β, (A.bind f).outputProb o b = 1 := by
  simp_rw [GraphQueryAlg.outputProb_bind]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, hf, mul_one]
  exact hA

private theorem outputProb_bind_ask {V : Type} {n : ℕ} {β : Type} (q : GraphQuery V n)
    (f : q.Response → GraphQueryAlg V n β) (o : (q' : GraphQuery V n) → q'.Response) (b : β) :
    ((GraphQueryAlg.ask q).bind f).outputProb o b = (f (o q)).outputProb o b := by
  rw [GraphQueryAlg.outputProb_bind]
  simp_rw [GraphQueryAlg.outputProb_ask, PMF.pure_apply]
  rw [tsum_eq_single (o q)]
  · simp
  · intro r hr; simp [hr]

private theorem expectedQueries_bind_ask {V : Type} {n : ℕ} {β : Type} (q : GraphQuery V n)
    (f : q.Response → GraphQueryAlg V n β) (o : (q' : GraphQuery V n) → q'.Response) :
    ((GraphQueryAlg.ask q).bind f).expectedQueries o = 1 + (f (o q)).expectedQueries o := by
  rw [GraphQueryAlg.expectedQueries_bind, GraphQueryAlg.expectedQueries_ask]
  simp_rw [GraphQueryAlg.outputProb_ask, PMF.pure_apply]
  rw [tsum_eq_single (o q)]
  · simp
  · intro r hr; simp [hr]

private theorem outputProb_bind_ofPMF {V : Type} {n : ℕ} {α β : Type} (p : PMF α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response) (b : β) :
    ((GraphQueryAlg.ofPMF p : GraphQueryAlg V n α).bind f).outputProb o b =
      ∑' a : α, p a * (f a).outputProb o b := by
  rw [GraphQueryAlg.outputProb_bind]
  simp_rw [GraphQueryAlg.outputProb_ofPMF]

private theorem expectedQueries_bind_ofPMF {V : Type} {n : ℕ} {α β : Type} (p : PMF α)
    (f : α → GraphQueryAlg V n β) (o : (q : GraphQuery V n) → q.Response) :
    ((GraphQueryAlg.ofPMF p : GraphQueryAlg V n α).bind f).expectedQueries o =
      ∑' a : α, p a * (f a).expectedQueries o := by
  rw [GraphQueryAlg.expectedQueries_bind, GraphQueryAlg.expectedQueries_ofPMF, zero_add]
  simp_rw [GraphQueryAlg.outputProb_ofPMF]

private noncomputable def askDegree {V : Type} {n : ℕ} (v : V) : GraphQueryAlg V n ℕ :=
  GraphQueryAlg.ask (.degree v)

private noncomputable def askNeighbor {V : Type} {n : ℕ} (v : V) (j : ℕ) :
    GraphQueryAlg V n (Option V) :=
  GraphQueryAlg.ask (.neighbor v j)

private theorem tsum_outputProb_askDegree {V : Type} {n : ℕ} (v : V)
    (o : (q : GraphQuery V n) → q.Response) :
    ∑' d : ℕ, (askDegree v).outputProb o d = 1 :=
  tsum_outputProb_ask (.degree v) o

private theorem tsum_outputProb_askNeighbor {V : Type} {n : ℕ} (v : V) (j : ℕ)
    (o : (q : GraphQuery V n) → q.Response) :
    ∑' ov : Option V, (askNeighbor v j).outputProb o ov = 1 :=
  tsum_outputProb_ask (.neighbor v j) o

private theorem outputProb_bind_askDegree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {β : Type} (ig : IndexedGraph G n) (v : V)
    (f : ℕ → GraphQueryAlg V n β) (b : β) :
    ((askDegree v).bind f).outputProb ig.answer b = (f (G.degree v)).outputProb ig.answer b :=
  outputProb_bind_ask (.degree v) f ig.answer b

private theorem expectedQueries_bind_askDegree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {β : Type} (ig : IndexedGraph G n) (v : V)
    (f : ℕ → GraphQueryAlg V n β) :
    ((askDegree v).bind f).expectedQueries ig.answer =
      1 + (f (G.degree v)).expectedQueries ig.answer :=
  expectedQueries_bind_ask (.degree v) f ig.answer

private theorem outputProb_bind_askNeighbor {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {β : Type} (ig : IndexedGraph G n) (v : V)
    (j : ℕ) (f : Option V → GraphQueryAlg V n β) (b : β) :
    ((askNeighbor v j).bind f).outputProb ig.answer b =
      (f (if h : j < G.degree v then some (ig.neighborEquiv v ⟨j, h⟩).1 else none)).outputProb
        ig.answer b :=
  outputProb_bind_ask (.neighbor v j) f ig.answer b

private theorem expectedQueries_bind_askNeighbor {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} {β : Type} (ig : IndexedGraph G n) (v : V)
    (j : ℕ) (f : Option V → GraphQueryAlg V n β) :
    ((askNeighbor v j).bind f).expectedQueries ig.answer =
      1 + (f (if h : j < G.degree v then some (ig.neighborEquiv v ⟨j, h⟩).1
        else none)).expectedQueries ig.answer :=
  expectedQueries_bind_ask (.neighbor v j) f ig.answer

/-! ### Algorithm 1: `Θ(1)`-Approximate Edge Sampler -/

private noncomputable def thirdProb : I := ⟨1 / 3, by norm_num, by norm_num⟩

/-- Step 1 of Algorithm 1: sample uniform `i : Fin n`, `j : Fin θ` and query `vertex i`. -/
private noncomputable def sampleUniformVertexIndex (V : Type) (n θ : ℕ)
    (hn : 0 < n) (hθ : 0 < θ) : LoopBody V n (V × Fin θ) where
  State := Fin n × Fin θ
  init :=
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let _ : Nonempty (Fin θ) := ⟨⟨0, hθ⟩⟩
    Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin θ)
  query p := .vertex p.1
  step p u := PMF.pure (.inl (u, p.2))

private theorem sampleUniformVertexIndex_run_zero {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n θ : ℕ} (hn : 0 < n) (hθ : 0 < θ)
    (ig : IndexedGraph G n) :
    (sampleUniformVertexIndex V n θ hn hθ).toAlg.run ig.answer 0 = PMF.pure none := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin θ) := ⟨⟨0, hθ⟩⟩
  rw [GraphQueryAlg.run_eq_bind]
  refine (PMF.bind_map (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin θ)) Sum.inr
    ((sampleUniformVertexIndex V n θ hn hθ).toAlg.runFrom ig.answer 0)).trans ?_
  have h0 : ∀ p : (sampleUniformVertexIndex V n θ hn hθ).toAlg.State,
      (sampleUniformVertexIndex V n θ hn hθ).toAlg.runFrom ig.answer 0 (.inr p) =
        PMF.pure none :=
    fun p ↦ GraphQueryAlg.runFrom_zero_inr (sampleUniformVertexIndex V n θ hn hθ).toAlg ig.answer p
  change (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin θ)).bind
    (fun p : (sampleUniformVertexIndex V n θ hn hθ).toAlg.State ↦
      (sampleUniformVertexIndex V n θ hn hθ).toAlg.runFrom ig.answer 0 (.inr p)) = _
  simp_rw [h0]
  exact PMF.bind_const _ _

private theorem sampleUniformVertexIndex_run_succ {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n θ : ℕ} (hn : 0 < n) (hθ : 0 < θ)
    (ig : IndexedGraph G n) (k : ℕ) :
    (sampleUniformVertexIndex V n θ hn hθ).toAlg.run ig.answer (k + 1) =
      let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let _ : Nonempty (Fin θ) := ⟨⟨0, hθ⟩⟩
      (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin θ)).map
        fun p ↦ some (ig.vertexEquiv p.1, p.2) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin θ) := ⟨⟨0, hθ⟩⟩
  rw [GraphQueryAlg.run_eq_bind]
  refine (PMF.bind_map (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin θ)) Sum.inr
    ((sampleUniformVertexIndex V n θ hn hθ).toAlg.runFrom ig.answer (k + 1))).trans ?_
  have h1 : ∀ p : (sampleUniformVertexIndex V n θ hn hθ).toAlg.State,
      (sampleUniformVertexIndex V n θ hn hθ).toAlg.runFrom ig.answer (k + 1) (.inr p) =
        PMF.pure (some (ig.vertexEquiv p.1, p.2)) := by
    intro p
    rw [GraphQueryAlg.runFrom_succ_inr]
    exact (PMF.pure_bind _ _).trans (GraphQueryAlg.runFrom_inl _ _ _ _)
  change (Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin θ)).bind
    (fun p : (sampleUniformVertexIndex V n θ hn hθ).toAlg.State ↦
      (sampleUniformVertexIndex V n θ hn hθ).toAlg.runFrom ig.answer (k + 1) (.inr p)) = _
  simp_rw [h1]
  rfl

private theorem sampleUniformVertexIndex_outputProb {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n θ : ℕ} (hn : 0 < n) (hθ : 0 < θ)
    (ig : IndexedGraph G n) (u : V) (j : Fin θ) :
    (sampleUniformVertexIndex V n θ hn hθ).toAlg.outputProb ig.answer (u, j) =
      ((n : ℝ≥0∞) * (θ : ℝ≥0∞))⁻¹ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin θ) := ⟨⟨0, hθ⟩⟩
  have hrun0 := sampleUniformVertexIndex_run_zero hn hθ ig
  have hrun_succ := sampleUniformVertexIndex_run_succ hn hθ ig
  have heval : ((Cslib.Probability.PMF.uniformOfFintype (Fin n × Fin θ)).map
      fun p ↦ some (ig.vertexEquiv p.1, p.2)) (some (u, j)) = ((n : ℝ≥0∞) * (θ : ℝ≥0∞))⁻¹ := by
    rw [PMF.map_apply, tsum_eq_single (ig.vertexEquiv.symm u, j)]
    · simp [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_prod]
    · intro p hp
      have hne : some (u, j) ≠ some (ig.vertexEquiv p.1, p.2) := by
        intro h
        have h' := Option.some.inj h
        have h1 : p.1 = ig.vertexEquiv.symm u := by
          rw [(Prod.mk.inj h').1, Equiv.symm_apply_apply]
        exact hp (Prod.ext h1 (Prod.mk.inj h').2.symm)
      simp [hne]
  rw [GraphQueryAlg.outputProb_eq_iSup]
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    cases k with
    | zero => simp [hrun0]
    | succ k => rw [hrun_succ, heval]
  · refine le_trans ?_ (le_iSup (fun k ↦
      (sampleUniformVertexIndex V n θ hn hθ).toAlg.run ig.answer k (some (u, j))) 1)
    rw [hrun_succ, heval]

private theorem sampleUniformVertexIndex_expectedQueries {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n θ : ℕ} (hn : 0 < n) (hθ : 0 < θ)
    (ig : IndexedGraph G n) :
    (sampleUniformVertexIndex V n θ hn hθ).toAlg.expectedQueries ig.answer = 1 := by
  have hrun0 := sampleUniformVertexIndex_run_zero hn hθ ig
  have hrun_succ := sampleUniformVertexIndex_run_succ hn hθ ig
  rw [GraphQueryAlg.expectedQueries_eq_tsum, tsum_eq_single 0]
  · simp [hrun0]
  · intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [hrun_succ]
    simp [PMF.map_apply]

private theorem sampleUniformVertexIndex_tsum_outputProb {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n θ : ℕ} (hn : 0 < n) (hθ : 0 < θ)
    (ig : IndexedGraph G n) :
    ∑' p : V × Fin θ, (sampleUniformVertexIndex V n θ hn hθ).toAlg.outputProb ig.answer p = 1 := by
  rw [tsum_fintype]
  simp_rw [sampleUniformVertexIndex_outputProb hn hθ ig]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ig.card_eq,
    nsmul_eq_mul, Nat.cast_mul]
  have hne0 : (n : ℝ≥0∞) * (θ : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hθ.ne')
  have hnetop : (n : ℝ≥0∞) * (θ : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (ENNReal.natCast_ne_top θ)
  exact ENNReal.mul_inv_cancel hne0 hnetop

/-- Continuation of Algorithm 1 after querying the uniformly random vertex `u` and index `j`. -/
private noncomputable def trySampleEdgeCont {V : Type} {n : ℕ} (θ : ℕ) :
    V × Fin θ → GraphQueryAlg V n (Option (V × V)) :=
  fun ⟨u, j⟩ ↦
    (askDegree u).bind fun du ↦
      if du ≤ θ ∧ j.1 < du then
        (askNeighbor u j.1).bind fun
          | none => GraphQueryAlg.ofPMF (PMF.pure none)
          | some v =>
            (GraphQueryAlg.ofPMF (Cslib.Probability.PMF.coin thirdProb)).bind fun b ↦
              if b then GraphQueryAlg.ofPMF (PMF.pure (some (u, v)))
              else
                (askDegree v).bind fun dv ↦
                  if hdv : θ < dv then
                    let _ : Nonempty (Fin dv) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le θ) hdv⟩⟩
                    (GraphQueryAlg.ofPMF (Cslib.Probability.PMF.uniformOfFintype (Fin dv))).bind
                      fun k ↦ (askNeighbor v k.1).bind fun
                        | none => GraphQueryAlg.ofPMF (PMF.pure none)
                        | some w => GraphQueryAlg.ofPMF (PMF.pure (some (v, w)))
                  else GraphQueryAlg.ofPMF (PMF.pure none)
      else GraphQueryAlg.ofPMF (PMF.pure none)

/-- **Algorithm 1** (`\label{alg:try_to_sample_an_edge}`, `main.tex:699-713`): single-attempt
`Θ(1)`-approximate edge sampler taking only the vertex count `n` and edge-count upper bound `mHat`
(independent of the graph `G` and its indexing). -/
noncomputable def trySampleEdge (V : Type) (n mHat : ℕ) (hn : 0 < n) (hmHat : 0 < mHat) :
    LoopBody V n (Option (V × V)) :=
  (sampleUniformVertexIndex V n (threshold mHat) hn (threshold_pos hmHat)).bind
    (trySampleEdgeCont (threshold mHat))

section Algorithm1Analysis

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n mHat : ℕ}

private theorem trySampleEdgeCont_tsum_one (θ : ℕ) (ig : IndexedGraph G n) (p : V × Fin θ) :
    ∑' x : Option (V × V), (trySampleEdgeCont θ p).outputProb ig.answer x = 1 := by
  rcases p with ⟨u, j⟩
  refine tsum_outputProb_bind _ _ _ (tsum_outputProb_askDegree _ _) fun du ↦ ?_
  split_ifs
  · refine tsum_outputProb_bind _ _ _ (tsum_outputProb_askNeighbor _ _ _) fun ov ↦ ?_
    cases ov with
    | none => exact tsum_outputProb_ofPMF _ _
    | some v =>
      refine tsum_outputProb_bind _ _ _ (tsum_outputProb_ofPMF _ _) fun b ↦ ?_
      cases b with
      | true => exact tsum_outputProb_ofPMF _ _
      | false =>
        refine tsum_outputProb_bind _ _ _ (tsum_outputProb_askDegree _ _) fun dv ↦ ?_
        split_ifs with hdv
        · refine tsum_outputProb_bind _ _ _ (tsum_outputProb_ofPMF _ _) fun k ↦ ?_
          refine tsum_outputProb_bind _ _ _ (tsum_outputProb_askNeighbor _ _ _) fun ow ↦ ?_
          cases ow <;> exact tsum_outputProb_ofPMF _ _
        · exact tsum_outputProb_ofPMF _ _
  · exact tsum_outputProb_ofPMF _ _

private theorem trySampleEdge_tsum_one (hn : 0 < n) (hmHat : 0 < mHat) (ig : IndexedGraph G n) :
    ∑' x : Option (V × V),
      (trySampleEdge V n mHat hn hmHat).toAlg.outputProb ig.answer x = 1 := by
  unfold trySampleEdge
  simp_rw [LoopBody.toAlg_bind_outputProb]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, trySampleEdgeCont_tsum_one, mul_one]
  exact sampleUniformVertexIndex_tsum_outputProb hn (threshold_pos hmHat) ig

private theorem trySampleEdgeCont_expectedQueries_bounds (θ : ℕ) (ig : IndexedGraph G n)
    (p : V × Fin θ) :
    1 ≤ (trySampleEdgeCont θ p).expectedQueries ig.answer ∧
      (trySampleEdgeCont θ p).expectedQueries ig.answer ≤ 4 := by
  rcases p with ⟨u, j⟩
  dsimp [trySampleEdgeCont]
  rw [expectedQueries_bind_askDegree]
  constructor
  · exact le_self_add
  · split_ifs
    · rw [expectedQueries_bind_askNeighbor]
      split_ifs with hj
      · rw [expectedQueries_bind_ofPMF, tsum_bool]
        have htrue : (GraphQueryAlg.ofPMF (PMF.pure (some (u, (ig.neighborEquiv u ⟨j.1, hj⟩).1))) :
            GraphQueryAlg V n (Option (V × V))).expectedQueries ig.answer = 0 :=
          GraphQueryAlg.expectedQueries_ofPMF _ _
        have hfalse_le : ((askDegree (ig.neighborEquiv u ⟨j.1, hj⟩).1).bind
            fun dv ↦ if hdv : θ < dv then
              let _ : Nonempty (Fin dv) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le θ) hdv⟩⟩
              (GraphQueryAlg.ofPMF (Cslib.Probability.PMF.uniformOfFintype (Fin dv))).bind
                fun k ↦ (askNeighbor (ig.neighborEquiv u ⟨j.1, hj⟩).1 k.1).bind
                  fun | none => GraphQueryAlg.ofPMF (PMF.pure none)
                      | some w => GraphQueryAlg.ofPMF (PMF.pure (some
                          ((ig.neighborEquiv u ⟨j.1, hj⟩).1, w)))
            else GraphQueryAlg.ofPMF (PMF.pure none)).expectedQueries ig.answer ≤ 2 := by
          rw [expectedQueries_bind_askDegree]
          split_ifs with hdv
          · rw [expectedQueries_bind_ofPMF]
            have hk : ∀ k : Fin (G.degree (ig.neighborEquiv u ⟨j.1, hj⟩).1),
                ((askNeighbor (ig.neighborEquiv u ⟨j.1, hj⟩).1 k.1).bind
                  fun | none => GraphQueryAlg.ofPMF (PMF.pure none)
                      | some w => GraphQueryAlg.ofPMF (PMF.pure (some
                          ((ig.neighborEquiv u ⟨j.1, hj⟩).1, w)))).expectedQueries
                  ig.answer = 1 := by
              intro k
              rw [expectedQueries_bind_askNeighbor, dite_eq_left k.2]
              simp [GraphQueryAlg.expectedQueries_ofPMF]
            simp_rw [hk, mul_one]
            rw [PMF.tsum_coe]; norm_num
          · simp [GraphQueryAlg.expectedQueries_ofPMF]
        simp only [Bool.false_eq_true, ↓reduceIte, htrue, mul_zero, add_zero]
        have hc_le : Cslib.Probability.PMF.coin thirdProb false ≤ 1 := PMF.coe_le_one _ _
        have hmul : Cslib.Probability.PMF.coin thirdProb false * _ ≤ 1 * 2 :=
          mul_le_mul hc_le hfalse_le bot_le bot_le
        calc
          (1 : ℝ≥0∞) + (1 + Cslib.Probability.PMF.coin thirdProb false * _)
              ≤ 1 + (1 + 1 * 2) := by gcongr
          _ = 4 := by norm_num
      · simp [GraphQueryAlg.expectedQueries_ofPMF]; norm_num
    · simp [GraphQueryAlg.expectedQueries_ofPMF]

/-- Every call to Algorithm 1 performs at least `2` and at most `5` queries in expectation. -/
theorem trySampleEdge_expectedQueries_bounds (hn : 0 < n) (hmHat : 0 < mHat)
    (ig : IndexedGraph G n) :
    2 ≤ (trySampleEdge V n mHat hn hmHat).toAlg.expectedQueries ig.answer ∧
      (trySampleEdge V n mHat hn hmHat).toAlg.expectedQueries ig.answer ≤ 5 := by
  unfold trySampleEdge
  rw [LoopBody.toAlg_bind_expectedQueries,
    sampleUniformVertexIndex_expectedQueries hn (threshold_pos hmHat) ig]
  have hsum := sampleUniformVertexIndex_tsum_outputProb hn (threshold_pos hmHat) ig
  set S0 := sampleUniformVertexIndex V n (threshold mHat) hn (threshold_pos hmHat)
  constructor
  · have hge : 1 ≤ ∑' p : V × Fin (threshold mHat),
        S0.toAlg.outputProb ig.answer p *
          (trySampleEdgeCont (threshold mHat) p).expectedQueries ig.answer := by
      calc
        1 = ∑' p : V × Fin (threshold mHat), S0.toAlg.outputProb ig.answer p * 1 := by
              simp_rw [mul_one]; exact hsum.symm
        _ ≤ _ := tsum_le_tsum fun p ↦ by
              gcongr; exact (trySampleEdgeCont_expectedQueries_bounds _ ig p).1
    calc
      (2 : ℝ≥0∞) = 1 + 1 := by norm_num
      _ ≤ _ := by gcongr
  · have hle : ∑' p : V × Fin (threshold mHat),
        S0.toAlg.outputProb ig.answer p *
          (trySampleEdgeCont (threshold mHat) p).expectedQueries ig.answer ≤ 4 := by
      calc
        _ ≤ ∑' p : V × Fin (threshold mHat), S0.toAlg.outputProb ig.answer p * 4 :=
              tsum_le_tsum fun p ↦ by
                gcongr; exact (trySampleEdgeCont_expectedQueries_bounds _ ig p).2
        _ = 4 := by rw [ENNReal.tsum_mul_right, hsum, one_mul]
    calc
      (1 : ℝ≥0∞) + _ ≤ 1 + 4 := by gcongr
      _ = 5 := by norm_num

private theorem trySampleEdgeCont_outputProb_some (θ : ℕ) (ig : IndexedGraph G n)
    (u : V) (j : Fin θ) (x y : V) :
    (trySampleEdgeCont θ (u, j)).outputProb ig.answer (some (x, y)) =
      if h : G.degree u ≤ θ ∧ j.1 < G.degree u then
        let v := (ig.neighborEquiv u ⟨j.1, h.2⟩).1
        (if (x, y) = (u, v) then ENNReal.ofReal (1 / 3 : ℝ) else 0) +
          (if θ < G.degree v ∧ x = v ∧ G.Adj v y then
            ENNReal.ofReal (2 / 3 : ℝ) * (G.degree v : ℝ≥0∞)⁻¹ else 0)
      else 0 := by
  dsimp [trySampleEdgeCont]
  rw [outputProb_bind_askDegree]
  by_cases h : G.degree u ≤ θ ∧ j.1 < G.degree u
  · rw [ite_eq_left h, dite_eq_left h, outputProb_bind_askNeighbor, dite_eq_left h.2]
    set v := (ig.neighborEquiv u ⟨j.1, h.2⟩).1
    rw [outputProb_bind_ofPMF, tsum_bool]
    have hcoin_t : Cslib.Probability.PMF.coin thirdProb true = ENNReal.ofReal (1 / 3 : ℝ) := by
      simp [Cslib.Probability.PMF.coin_apply, thirdProb]
    have hcoin_f : Cslib.Probability.PMF.coin thirdProb false = ENNReal.ofReal (2 / 3 : ℝ) := by
      simp [Cslib.Probability.PMF.coin_apply, thirdProb]; norm_num
    have htrue : (GraphQueryAlg.ofPMF (PMF.pure (some (u, v))) :
        GraphQueryAlg V n (Option (V × V))).outputProb ig.answer (some (x, y)) =
        if (x, y) = (u, v) then 1 else 0 := by
      rw [GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply]
      by_cases heq : (x, y) = (u, v) <;> simp [heq]
    have hfalse : ((askDegree v).bind fun dv ↦
        if hdv : θ < dv then
          let _ : Nonempty (Fin dv) := ⟨⟨0, lt_of_le_of_lt (Nat.zero_le θ) hdv⟩⟩
          (GraphQueryAlg.ofPMF (Cslib.Probability.PMF.uniformOfFintype (Fin dv))).bind fun k ↦
            (askNeighbor v k.1).bind fun
              | none => GraphQueryAlg.ofPMF (PMF.pure none)
              | some w => GraphQueryAlg.ofPMF (PMF.pure (some (v, w)))
        else GraphQueryAlg.ofPMF (PMF.pure none)).outputProb ig.answer (some (x, y)) =
        if θ < G.degree v ∧ x = v ∧ G.Adj v y then (G.degree v : ℝ≥0∞)⁻¹ else 0 := by
      rw [outputProb_bind_askDegree]
      by_cases hdv : θ < G.degree v
      · rw [dite_eq_left hdv]
        by_cases hcond : θ < G.degree v ∧ x = v ∧ G.Adj v y
        · rw [ite_eq_left hcond, outputProb_bind_ofPMF, tsum_fintype]
          have hterm : ∀ k : Fin (G.degree v),
              ((askNeighbor v k.1).bind fun
                | none => GraphQueryAlg.ofPMF (PMF.pure none)
                | some w => GraphQueryAlg.ofPMF (PMF.pure (some (v, w)))).outputProb ig.answer
                  (some (x, y)) =
                if y = (ig.neighborEquiv v k).1 then 1 else 0 := by
            intro k
            rw [outputProb_bind_askNeighbor, dite_eq_left k.2]
            simp only [GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply, hcond.2.1]
            by_cases hy : y = (ig.neighborEquiv v k).1 <;> simp [hy]
          simp_rw [hterm, Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin]
          let k₀ : Fin (G.degree v) :=
            (ig.neighborEquiv v).symm ⟨y, (G.mem_neighborFinset v y).mpr hcond.2.2⟩
          rw [Finset.sum_eq_single k₀]
          · have hk0 : (ig.neighborEquiv v k₀).1 = y := by simp [k₀]
            simp [hk0]
          · intro k _ hne
            have hyne : y ≠ (ig.neighborEquiv v k).1 := by
              intro hy
              apply hne
              apply (ig.neighborEquiv v).injective
              apply Subtype.ext
              simp [k₀, hy]
            simp [hyne]
          · intro hmem; exact (hmem (Finset.mem_univ k₀)).elim
        · rw [ite_eq_right hcond, outputProb_bind_ofPMF, tsum_fintype]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [outputProb_bind_askNeighbor, dite_eq_left k.2]
          simp only [GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply]
          have hne : some (x, y) ≠ some (v, (ig.neighborEquiv v k).1) := by
            intro heq
            have hp := Prod.mk.inj (Option.some.inj heq)
            exact hcond ⟨hdv, hp.1,
              (G.mem_neighborFinset v y).mp (hp.2 ▸ (ig.neighborEquiv v k).2)⟩
          simp [hne]
      · have hnotc : ¬ (θ < G.degree v ∧ x = v ∧ G.Adj v y) := fun hc ↦ hdv hc.1
        rw [dite_eq_right hdv, ite_eq_right hnotc, GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply]
        simp
    simp only [Bool.false_eq_true, ↓reduceIte, hcoin_t, hcoin_f, htrue, hfalse, add_comm]
    congr 1
    · by_cases heq : (x, y) = (u, v) <;> simp [heq]
    · by_cases hc : θ < G.degree v ∧ x = v ∧ G.Adj v y <;> simp [hc]
  · rw [ite_eq_right h, dite_eq_right h, GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply]; simp

/-- **Lemma 3 (non-edge case)** (`\label{lemma:alg2}`, `main.tex:715-730`): Algorithm 1 outputs
any non-edge `(x, y)` with probability `0`. -/
theorem trySampleEdge_nonedge_prob (hn : 0 < n) (hmHat : 0 < mHat) (ig : IndexedGraph G n)
    {x y : V} (hxy : ¬ G.Adj x y) :
    (trySampleEdge V n mHat hn hmHat).toAlg.outputProb ig.answer (some (x, y)) = 0 := by
  unfold trySampleEdge
  rw [LoopBody.toAlg_bind_outputProb, tsum_fintype]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rcases p with ⟨u, j⟩
  rw [trySampleEdgeCont_outputProb_some]
  split_ifs with h
  · have h1 : (x, y) ≠ (u, (ig.neighborEquiv u ⟨j.1, h.2⟩).1) := by
      intro heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact hxy ((G.mem_neighborFinset x _).mp (ig.neighborEquiv x ⟨j.1, h.2⟩).2)
    have h2 : ¬ (threshold mHat < G.degree (ig.neighborEquiv u ⟨j.1, h.2⟩).1 ∧
        x = (ig.neighborEquiv u ⟨j.1, h.2⟩).1 ∧ G.Adj (ig.neighborEquiv u ⟨j.1, h.2⟩).1 y) := by
      rintro ⟨_, rfl, hadj⟩
      exact hxy hadj
    simp [h1, h2]
  · simp

/-- **Lemma 3 (light edge case)** (`\label{lemma:alg2}`, `main.tex:715-723`): for any light
directed edge `(x, y)` (`G.Adj x y` and `d(x) ≤ θ`), Algorithm 1 outputs `(x, y)` with exact
probability `1 / (3 n θ)`. -/
theorem trySampleEdge_light_prob (hn : 0 < n) (hmHat : 0 < mHat) (ig : IndexedGraph G n)
    {x y : V} (hxy : G.Adj x y) (hx : IsLight G (threshold mHat) x) :
    (trySampleEdge V n mHat hn hmHat).toAlg.outputProb ig.answer (some (x, y)) =
      (3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹ := by
  unfold trySampleEdge
  rw [LoopBody.toAlg_bind_outputProb, tsum_fintype]
  let j₀_deg : Fin (G.degree x) := (ig.neighborEquiv x).symm ⟨y, (G.mem_neighborFinset x y).mpr hxy⟩
  let j₀ : Fin (threshold mHat) := ⟨j₀_deg.1, lt_of_lt_of_le j₀_deg.2 hx⟩
  rw [Finset.sum_eq_single (x, j₀)]
  · rw [sampleUniformVertexIndex_outputProb hn (threshold_pos hmHat) ig,
      trySampleEdgeCont_outputProb_some]
    have hcond : G.degree x ≤ threshold mHat ∧ j₀.1 < G.degree x := ⟨hx, j₀_deg.2⟩
    have hv_eq : (ig.neighborEquiv x ⟨j₀.1, hcond.2⟩).1 = y := by
      change (ig.neighborEquiv x j₀_deg).1 = y; simp [j₀_deg]
    have hnot_heavy : ¬ (threshold mHat < G.degree (ig.neighborEquiv x ⟨j₀.1, hcond.2⟩).1 ∧
        x = (ig.neighborEquiv x ⟨j₀.1, hcond.2⟩).1 ∧
        G.Adj (ig.neighborEquiv x ⟨j₀.1, hcond.2⟩).1 y) := by
      rintro ⟨_, hxv, _⟩
      rw [hv_eq] at hxv
      exact G.ne_of_adj hxy hxv
    rw [dite_eq_left hcond]
    dsimp only
    rw [ite_eq_right hnot_heavy, add_zero, hv_eq, ite_eq_left rfl]
    have h3 : ENNReal.ofReal (1 / 3 : ℝ) = (3 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
    have h3n0 : 3 * (n : ℝ≥0∞) ≠ 0 := mul_ne_zero (by norm_num) hn0
    have h3ntop : 3 * (n : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hntop
    rw [h3, ENNReal.mul_inv (Or.inl hn0) (Or.inl hntop),
      ENNReal.mul_inv (Or.inl h3n0) (Or.inl h3ntop),
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    ring
  · intro p _ hne
    rcases p with ⟨u, j⟩
    rw [trySampleEdgeCont_outputProb_some]
    split_ifs with h
    · have hnot1 : (x, y) ≠ (u, (ig.neighborEquiv u ⟨j.1, h.2⟩).1) := by
        intro heq
        obtain ⟨rfl, hy⟩ := Prod.mk.inj heq
        apply hne
        have hinj : (⟨j.1, h.2⟩ : Fin (G.degree x)) = j₀_deg :=
          (ig.neighborEquiv x).injective (Subtype.ext (by simp [j₀_deg, hy]))
        have hj_val : j.1 = j₀.1 := congrArg (fun a : Fin (G.degree x) ↦ a.1) hinj
        exact Prod.ext rfl (Fin.ext hj_val)
      have hnot2 : ¬ (threshold mHat < G.degree (ig.neighborEquiv u ⟨j.1, h.2⟩).1 ∧
          x = (ig.neighborEquiv u ⟨j.1, h.2⟩).1 ∧
          G.Adj (ig.neighborEquiv u ⟨j.1, h.2⟩).1 y) := by
        rintro ⟨hdv, hxv, _⟩
        rw [← hxv] at hdv
        exact absurd hdv (not_lt_of_ge hx)
      simp [hnot1, hnot2]
    · simp
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- **Lemma 3 (heavy edge case)** (`\label{lemma:alg2}`, `main.tex:715-730`): for any heavy
directed edge `(x, y)` (`G.Adj x y` and `d(x) > θ`), Algorithm 1 outputs `(x, y)` with exact
probability `(2 / 3) * (d_ℓ(x) / d(x)) / (n θ)`. -/
theorem trySampleEdge_heavy_prob (hn : 0 < n) (hmHat : 0 < mHat) (ig : IndexedGraph G n)
    {x y : V} (hxy : G.Adj x y) (hx : IsHeavy G (threshold mHat) x) :
    (trySampleEdge V n mHat hn hmHat).toAlg.outputProb ig.answer (some (x, y)) =
      ENNReal.ofReal (2 / 3 : ℝ) * (lightDegree G (threshold mHat) x : ℝ≥0∞) *
        (G.degree x : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹ := by
  unfold trySampleEdge
  rw [LoopBody.toAlg_bind_outputProb, tsum_fintype]
  let S : Finset (V × Fin (threshold mHat)) :=
    Finset.univ.filter fun p ↦
      ∃ h : G.degree p.1 ≤ threshold mHat ∧ p.2.1 < G.degree p.1,
        (ig.neighborEquiv p.1 ⟨p.2.1, h.2⟩).1 = x
  have hzero : ∀ p ∈ (Finset.univ : Finset (V × Fin (threshold mHat))), p ∉ S →
      (sampleUniformVertexIndex V n (threshold mHat) hn (threshold_pos hmHat)).toAlg.outputProb
        ig.answer p * (trySampleEdgeCont (threshold mHat) p).outputProb ig.answer (some (x, y)) =
        0 := by
    intro p _ hp
    rcases p with ⟨u, j⟩
    rw [trySampleEdgeCont_outputProb_some]
    split_ifs with h
    · have hnot1 : (x, y) ≠ (u, (ig.neighborEquiv u ⟨j.1, h.2⟩).1) := by
        intro heq
        obtain ⟨rfl, _⟩ := Prod.mk.inj heq
        exact absurd h.1 (not_le_of_gt hx)
      have hnot2 : ¬ (threshold mHat < G.degree (ig.neighborEquiv u ⟨j.1, h.2⟩).1 ∧
          x = (ig.neighborEquiv u ⟨j.1, h.2⟩).1 ∧
          G.Adj (ig.neighborEquiv u ⟨j.1, h.2⟩).1 y) := by
        rintro ⟨_, hxv, _⟩
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hxv.symm⟩)
      simp [hnot1, hnot2]
    · simp
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  have honS : ∀ p ∈ S,
      (sampleUniformVertexIndex V n (threshold mHat) hn (threshold_pos hmHat)).toAlg.outputProb
        ig.answer p * (trySampleEdgeCont (threshold mHat) p).outputProb ig.answer (some (x, y)) =
      ((n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹ *
        (ENNReal.ofReal (2 / 3 : ℝ) * (G.degree x : ℝ≥0∞)⁻¹) := by
    intro p hp
    rcases p with ⟨u, j⟩
    obtain ⟨_, h, hvx⟩ := Finset.mem_filter.mp hp
    rw [sampleUniformVertexIndex_outputProb hn (threshold_pos hmHat) ig,
      trySampleEdgeCont_outputProb_some]
    have hnot1 : (x, y) ≠ (u, (ig.neighborEquiv u ⟨j.1, h.2⟩).1) := by
      intro heq
      obtain ⟨rfl, _⟩ := Prod.mk.inj heq
      exact absurd h.1 (not_le_of_gt hx)
    have hc2 : threshold mHat < G.degree (ig.neighborEquiv u ⟨j.1, h.2⟩).1 ∧
        x = (ig.neighborEquiv u ⟨j.1, h.2⟩).1 ∧
        G.Adj (ig.neighborEquiv u ⟨j.1, h.2⟩).1 y := by
      rw [hvx]; exact ⟨hx, rfl, hxy⟩
    rw [dite_eq_left h]
    dsimp only
    rw [ite_eq_right hnot1, ite_eq_left hc2, zero_add, hvx]
  rw [Finset.sum_congr rfl honS, Finset.sum_const, nsmul_eq_mul]
  have hcardS : #S = lightDegree G (threshold mHat) x := by
    rw [lightDegree_eq_card_filter]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨_, h, hvx⟩ := Finset.mem_filter.mp hp
      have hadj : G.Adj p.1 x := by
        rw [← hvx]; exact (G.mem_neighborFinset p.1 _).mp (ig.neighborEquiv p.1 ⟨p.2.1, h.2⟩).2
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x p.1).mpr hadj.symm, h.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨_, h₁, hvx₁⟩ := Finset.mem_filter.mp hp₁
      obtain ⟨_, h₂, hvx₂⟩ := Finset.mem_filter.mp hp₂
      rcases p₁ with ⟨u₁, j₁⟩; rcases p₂ with ⟨u₂, j₂⟩
      dsimp only at heq
      subst heq
      have hinj : (⟨j₁.1, h₁.2⟩ : Fin (G.degree u₁)) = ⟨j₂.1, h₂.2⟩ :=
        (ig.neighborEquiv u₁).injective (Subtype.ext (hvx₁.trans hvx₂.symm))
      have hj_val : j₁.1 = j₂.1 := congrArg (fun a : Fin (G.degree u₁) ↦ a.1) hinj
      exact Prod.ext rfl (Fin.ext hj_val)
    · intro u hu
      obtain ⟨huN, huL⟩ := Finset.mem_filter.mp hu
      have hadj : G.Adj u x := ((G.mem_neighborFinset x u).mp huN).symm
      let j_deg : Fin (G.degree u) :=
        (ig.neighborEquiv u).symm ⟨x, (G.mem_neighborFinset u x).mpr hadj⟩
      let j : Fin (threshold mHat) := ⟨j_deg.1, lt_of_lt_of_le j_deg.2 huL⟩
      refine ⟨(u, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨huL, j_deg.2⟩, ?_⟩, rfl⟩
      change (ig.neighborEquiv u j_deg).1 = x
      simp [j_deg]
  rw [hcardS]
  ring

end Algorithm1Analysis

/-! ### Algorithm 2: Exact Uniform Edge Sampler -/

/-- Acceptance filter of Algorithm 2 parameterized by `acceptOn : Bool` (`true` for the
mathematically correct `Y = 1` test of `main.tex:771`; `false` for the literal `Y = 0` typo
in `main.tex:743`). -/
private noncomputable def sampleEdgeAccept {V : Type} {n : ℕ} (θ : ℕ) (acceptOn : Bool) :
    Option (V × V) → GraphQueryAlg V n (Option (V × V))
  | none => GraphQueryAlg.ofPMF (PMF.pure none)
  | some (v, w) =>
    (askDegree v).bind fun dv ↦
      if hdv : dv ≤ θ then
        GraphQueryAlg.ofPMF (PMF.pure (some (v, w)))
      else
        have hdv_pos : 0 < dv := by omega
        (runCoinOnNeighborLight AnalyticFactory.invTwoMulFactory v dv θ hdv_pos).bind fun y ↦
          if y = acceptOn then GraphQueryAlg.ofPMF (PMF.pure (some (v, w)))
          else GraphQueryAlg.ofPMF (PMF.pure none)

/-- Single repeat-loop iteration of Algorithm 2 parameterized by `acceptOn : Bool`. -/
noncomputable def sampleEdgeOnceWith (V : Type) (n mHat : ℕ) (hn : 0 < n) (hmHat : 0 < mHat)
    (acceptOn : Bool) : LoopBody V n (Option (V × V)) :=
  (trySampleEdge V n mHat hn hmHat).bind (sampleEdgeAccept (threshold mHat) acceptOn)

/-- Single repeat-loop iteration of **Algorithm 2** (`\label{alg:sample_an_edge}`,
`main.tex:734-749`, with the corrected acceptance test `Y = 1` per `main.tex:771`). -/
noncomputable def sampleEdgeOnce (V : Type) (n mHat : ℕ) (hn : 0 < n) (hmHat : 0 < mHat) :
    LoopBody V n (Option (V × V)) :=
  sampleEdgeOnceWith V n mHat hn hmHat true

/-- **Algorithm 2** (`\label{alg:sample_an_edge}`, `main.tex:734-749`): exact uniform directed-edge
sampler taking only `n` and an edge-count upper bound `mHat`. -/
noncomputable def sampleEdge (V : Type) (n mHat : ℕ) (hn : 0 < n) (hmHat : 0 < mHat) :
    GraphQueryAlg V n (V × V) :=
  (sampleEdgeOnce V n mHat hn hmHat).repeatLoop

/-- Undirected version of **Algorithm 2**: forgets the orientation via `Sym2.mk`. -/
noncomputable def sampleUndirectedEdge (V : Type) (n mHat : ℕ) (hn : 0 < n) (hmHat : 0 < mHat) :
    GraphQueryAlg V n (Sym2 V) :=
  (sampleEdge V n mHat hn hmHat).map fun p ↦ s(p.1, p.2)

/-- Literal `Y = 0` version of Algorithm 2 (`main.tex:743`), defined to formally disprove its
uniformity in `sampleEdge_literal_y0_nonuniform`. -/
noncomputable def sampleEdgeLiteralY0 (V : Type) (n mHat : ℕ) (hn : 0 < n) (hmHat : 0 < mHat) :
    GraphQueryAlg V n (V × V) :=
  (sampleEdgeOnceWith V n mHat hn hmHat false).repeatLoop

section Algorithm2Analysis

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {n mHat : ℕ}

private theorem sampleEdgeAccept_outputProb_some (θ : ℕ) (acceptOn : Bool)
    (ig : IndexedGraph G n) (e₁ e₂ : V × V) :
    (sampleEdgeAccept θ acceptOn (some e₁)).outputProb ig.answer (some e₂) =
      if e₂ = e₁ then
        if hdv : G.degree e₁.1 ≤ θ then 1
        else
          have hpos : 0 < G.degree e₁.1 := by omega
          AnalyticFactory.invTwoMulFactory.outputProb
            (Cslib.Probability.PMF.coin ⟨(lightDegree G θ e₁.1 : ℝ) / (G.degree e₁.1 : ℝ),
              by positivity, by
                have hsum := lightDegree_add_heavyDegree G θ e₁.1
                have hd_pos : (0 : ℝ) < (G.degree e₁.1 : ℝ) := Nat.cast_pos.mpr hpos
                rw [div_le_one hd_pos]
                exact_mod_cast (show lightDegree G θ e₁.1 ≤ G.degree e₁.1 by omega)⟩)
            acceptOn
      else 0 := by
  rcases e₁ with ⟨v, w⟩
  dsimp [sampleEdgeAccept]
  rw [outputProb_bind_askDegree]
  by_cases hdv : G.degree v ≤ θ <;> by_cases heq : e₂ = (v, w)
  · simp only [hdv, heq, ↓reduceDIte, ↓reduceIte, GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply]
  · simp only [hdv, heq, ↓reduceDIte, ↓reduceIte, GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply]
    have hne : some e₂ ≠ some (v, w) := fun h ↦ heq (Option.some.inj h)
    simp [hne]
  · simp only [hdv, heq, ↓reduceDIte, ↓reduceIte]
    rw [GraphQueryAlg.outputProb_bind, tsum_bool]
    have hpos : 0 < G.degree v := by omega
    cases acceptOn with
    | true =>
      simp only [Bool.false_eq_true, ↓reduceIte, GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply,
        reduceCtorEq, mul_zero, zero_add, mul_one]
      exact runCoinOnNeighborLight_outputProb ig AnalyticFactory.invTwoMulFactory v θ hpos true
    | false =>
      simp only [Bool.true_eq_false, ↓reduceIte, GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply,
        reduceCtorEq, mul_zero, add_zero, mul_one]
      exact runCoinOnNeighborLight_outputProb ig AnalyticFactory.invTwoMulFactory v θ hpos false
  · simp only [hdv, heq, ↓reduceDIte, ↓reduceIte]
    rw [GraphQueryAlg.outputProb_bind, tsum_bool]
    have hne : some e₂ ≠ some (v, w) := fun h ↦ heq (Option.some.inj h)
    cases acceptOn <;> simp [GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply, hne]

private theorem sampleEdgeAccept_tsum_one (hmHat : 0 < mHat) (hle : #G.edgeFinset ≤ mHat)
    (acceptOn : Bool) (ig : IndexedGraph G n) (opt : Option (V × V)) :
    ∑' x : Option (V × V),
      (sampleEdgeAccept (threshold mHat) acceptOn opt).outputProb ig.answer x = 1 := by
  cases opt with
  | none => exact tsum_outputProb_ofPMF _ _
  | some e =>
    rcases e with ⟨v, w⟩
    simp_rw [sampleEdgeAccept, outputProb_bind_askDegree]
    split_ifs with hdv
    · exact tsum_outputProb_ofPMF _ _
    · have hv_heavy : IsHeavy G (threshold mHat) v := Nat.lt_of_not_ge hdv
      have hpos : 0 < G.degree v := lt_trans (threshold_pos hmHat) hv_heavy
      have hmem := two_thirds_le_lightDegree_div_degree G hmHat hle hv_heavy
      refine tsum_outputProb_bind _ _ _ ?_ fun b ↦ ?_
      · rw [tsum_bool]
        rw [runCoinOnNeighborLight_outputProb ig AnalyticFactory.invTwoMulFactory v _ hpos false,
          runCoinOnNeighborLight_outputProb ig AnalyticFactory.invTwoMulFactory v _ hpos true]
        have hgen := AnalyticFactory.invTwoMulFactory_generates
          ⟨(lightDegree G (threshold mHat) v : ℝ) / (G.degree v : ℝ),
            by positivity, hmem.2⟩ hmem.1
        rw [hgen false, hgen true, ← tsum_bool]
        exact PMF.tsum_coe _
      · split_ifs <;> exact tsum_outputProb_ofPMF _ _

private theorem sampleEdgeOnceWith_tsum_one (hn : 0 < n) (hmHat : 0 < mHat)
    (hle : #G.edgeFinset ≤ mHat) (acceptOn : Bool) (ig : IndexedGraph G n) :
    ∑' x : Option (V × V),
      (sampleEdgeOnceWith V n mHat hn hmHat acceptOn).toAlg.outputProb ig.answer x = 1 := by
  unfold sampleEdgeOnceWith
  simp_rw [LoopBody.toAlg_bind_outputProb]
  rw [tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, sampleEdgeAccept_tsum_one hmHat hle acceptOn ig, mul_one]
  exact trySampleEdge_tsum_one hn hmHat ig

private theorem sampleEdgeOnceWith_outputProb_some (hn : 0 < n) (hmHat : 0 < mHat)
    (hle : #G.edgeFinset ≤ mHat) (acceptOn : Bool) (ig : IndexedGraph G n) (x y : V) :
    (sampleEdgeOnceWith V n mHat hn hmHat acceptOn).toAlg.outputProb ig.answer (some (x, y)) =
      if ¬ G.Adj x y then 0
      else if G.degree x ≤ threshold mHat then (3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹
      else if acceptOn then (3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹
      else ENNReal.ofReal ((2 * ((lightDegree G (threshold mHat) x : ℝ) / (G.degree x : ℝ)) - 1) /
        (3 * (n : ℝ) * (threshold mHat : ℝ))) := by
  unfold sampleEdgeOnceWith
  rw [LoopBody.toAlg_bind_outputProb, Cslib.Probability.tsum_option_eq]
  have hnone0 : (sampleEdgeAccept (threshold mHat) acceptOn none).outputProb ig.answer
      (some (x, y)) = 0 := by
    simp [sampleEdgeAccept, GraphQueryAlg.outputProb_ofPMF, PMF.pure_apply]
  rw [hnone0, mul_zero, zero_add]
  simp_rw [sampleEdgeAccept_outputProb_some]
  rw [tsum_eq_single (x, y)]
  · simp only [↓reduceIte]
    by_cases hxy : G.Adj x y
    · simp only [hxy, not_true_eq_false, ↓reduceIte]
      by_cases hx : G.degree x ≤ threshold mHat
      · simp only [hx, ↓reduceDIte, ↓reduceIte, mul_one]
        exact trySampleEdge_light_prob hn hmHat ig hxy hx
      · have hheavy : IsHeavy G (threshold mHat) x := Nat.lt_of_not_ge hx
        simp only [hx, ↓reduceDIte, ↓reduceIte]
        rw [trySampleEdge_heavy_prob hn hmHat ig hxy hheavy]
        have hmem := two_thirds_le_lightDegree_div_degree G hmHat hle hheavy
        set p : I := ⟨(lightDegree G (threshold mHat) x : ℝ) / (G.degree x : ℝ),
          by positivity, hmem.2⟩
        have hgen := AnalyticFactory.invTwoMulFactory_generates p hmem.1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith [hmem.1]
        have hd_pos_nat : 0 < G.degree x := lt_trans (threshold_pos hmHat) hheavy
        have hd_pos : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr hd_pos_nat
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hθ_pos : (0 : ℝ) < (threshold mHat : ℝ) := Nat.cast_pos.mpr (threshold_pos hmHat)
        have hpref : ENNReal.ofReal (2 / 3 : ℝ) * (lightDegree G (threshold mHat) x : ℝ≥0∞) *
            (G.degree x : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹ =
            ENNReal.ofReal ((2 / 3 : ℝ) * (p : ℝ) / ((n : ℝ) * (threshold mHat : ℝ))) := by
          rw [ENNReal.ofReal_div_of_pos (mul_pos hn_pos hθ_pos),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul hn_pos.le,
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          dsimp [p]
          rw [ENNReal.ofReal_div_of_pos hd_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
          ring
        rw [hpref]
        cases acceptOn with
        | true =>
          simp only [↓reduceIte]
          rw [hgen true, Cslib.Probability.PMF.coin_apply, ite_eq_left rfl,
            ← ENNReal.ofReal_mul (by positivity)]
          have hsimp : (2 / 3 : ℝ) * (p : ℝ) / ((n : ℝ) * (threshold mHat : ℝ)) *
              (1 / (2 * (p : ℝ))) = (3 * (n : ℝ) * (threshold mHat : ℝ))⁻¹ := by
            field_simp [hp_pos.ne', hn_pos.ne', hθ_pos.ne']
          rw [hsimp, ENNReal.ofReal_inv_of_pos (by positivity),
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          norm_num
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hgen false, Cslib.Probability.PMF.coin_apply, ite_eq_right Bool.false_ne_true,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have hl_pos : (0 : ℝ) < (lightDegree G (threshold mHat) x : ℝ) := by
            have h1 : (0 : ℝ) < (lightDegree G (threshold mHat) x : ℝ) / (G.degree x : ℝ) :=
              hp_pos
            exact (div_pos_iff_of_pos_right hd_pos).mp h1
          dsimp [p]
          field_simp [hl_pos.ne', hd_pos.ne', hn_pos.ne', hθ_pos.ne']
    · simp only [hxy, not_false_eq_true, ↓reduceIte]
      rw [trySampleEdge_nonedge_prob hn hmHat ig hxy, zero_mul]
  · intro e he; simp [Ne.symm he]

/-- Every single iteration of Algorithm 2 outputs every directed edge `(x, y)` with exact
probability `1 / (3 n θ)` and every non-edge with probability `0` (`main.tex:771-773`). -/
theorem sampleEdgeOnce_outputProb_some (hn : 0 < n) (hmHat : 0 < mHat)
    (hle : #G.edgeFinset ≤ mHat) (ig : IndexedGraph G n) (x y : V) :
    (sampleEdgeOnce V n mHat hn hmHat).toAlg.outputProb ig.answer (some (x, y)) =
      if G.Adj x y then (3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹ else 0 := by
  unfold sampleEdgeOnce
  rw [sampleEdgeOnceWith_outputProb_some hn hmHat hle true ig x y]
  by_cases hxy : G.Adj x y
  · by_cases hx : G.degree x ≤ threshold mHat <;> simp [hxy, hx]
  · simp [hxy]

/-- Exact single-iteration success probability `1 - p_fail = 2 m / (3 n θ)` (`main.tex:776`). -/
theorem sampleEdgeOnce_succProb (hn : 0 < n) (hmHat : 0 < mHat)
    (hle : #G.edgeFinset ≤ mHat) (ig : IndexedGraph G n) :
    1 - (sampleEdgeOnce V n mHat hn hmHat).toAlg.outputProb ig.answer none =
      (2 * (#G.edgeFinset : ℝ≥0∞)) * (3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹ := by
  have hts : (sampleEdgeOnce V n mHat hn hmHat).toAlg.outputProb ig.answer none +
      ∑' e : V × V, (sampleEdgeOnce V n mHat hn hmHat).toAlg.outputProb ig.answer (some e) = 1 := by
    have h1 := sampleEdgeOnceWith_tsum_one hn hmHat hle true ig
    rw [Cslib.Probability.tsum_option_eq] at h1
    exact h1
  have hnone_ne_top : (sampleEdgeOnce V n mHat hn hmHat).toAlg.outputProb ig.answer none ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hts.le)
  have hsub : 1 - (sampleEdgeOnce V n mHat hn hmHat).toAlg.outputProb ig.answer none =
      ∑' e : V × V, (sampleEdgeOnce V n mHat hn hmHat).toAlg.outputProb ig.answer (some e) := by
    rw [← hts, ENNReal.add_sub_cancel_left hnone_ne_top]
  rw [hsub, tsum_fintype]
  have heq : ∑ e : V × V, (sampleEdgeOnce V n mHat hn hmHat).toAlg.outputProb ig.answer (some e) =
      ∑ e ∈ dirEdgeFinset G, (3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹ := by
    rw [dirEdgeFinset, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ sampleEdgeOnce_outputProb_some hn hmHat hle ig e.1 e.2
  rw [heq, Finset.sum_const, card_dirEdgeFinset, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]

/-- **Theorem 4 (exact directed-edge uniformity)** (`main.tex:755-774`, generalized to any upper
bound `mHat ≥ m` per `main.tex:697`): Algorithm 2 returns a perfectly uniform directed edge of `G`
under every arbitrary adjacency-list indexing `ig : IndexedGraph G n`. -/
theorem sampleEdge_generates_directed (hn : 0 < n) (hmHat : 0 < mHat)
    (hm_pos : 0 < #G.edgeFinset) (hle : #G.edgeFinset ≤ mHat) (ig : IndexedGraph G n) :
    have hne : (dirEdgeFinset G).Nonempty := by
      rw [← Finset.card_pos, card_dirEdgeFinset]; omega
    (sampleEdge V n mHat hn hmHat).Generates ig.answer
      (Cslib.Probability.PMF.uniformOfFinset (dirEdgeFinset G) hne) := by
  intro hne e
  unfold sampleEdge
  rw [LoopBody.outputProb_repeatLoop, sampleEdgeOnce_outputProb_some hn hmHat hle ig e.1 e.2,
    sampleEdgeOnce_succProb hn hmHat hle ig, Cslib.Probability.PMF.uniformOfFinset_apply,
    card_dirEdgeFinset, Nat.cast_mul, Nat.cast_ofNat]
  by_cases hxy : G.Adj e.1 e.2
  · have hmem : e ∈ dirEdgeFinset G := Finset.mem_filter.mpr ⟨Finset.mem_univ e, hxy⟩
    rw [ite_eq_left hxy, ite_eq_left hmem]
    have h3_ne0 : 3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn.ne'))
        (Nat.cast_ne_zero.mpr (threshold_pos hmHat).ne')
    have h3_netop : 3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n))
        (ENNReal.natCast_ne_top _)
    have h2m_ne0 : 2 * (#G.edgeFinset : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm_pos.ne')
    have h2m_netop : 2 * (#G.edgeFinset : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
    rw [ENNReal.mul_inv (Or.inl h2m_ne0) (Or.inl h2m_netop), inv_inv, ← mul_assoc,
      mul_comm ((3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹), mul_assoc,
      ENNReal.inv_mul_cancel h3_ne0 h3_netop, mul_one]
  · have hnotmem : e ∉ dirEdgeFinset G := fun hm ↦ hxy (Finset.mem_filter.mp hm).2
    rw [ite_eq_right hxy, ite_eq_right hnotmem, zero_mul]

/-- **Theorem 4 (exact undirected-edge uniformity)** (`main.tex:755-774`, generalized to any upper
bound `mHat ≥ m` per `main.tex:697`): `sampleUndirectedEdge` returns a perfectly uniform undirected
edge from `G.edgeFinset`. -/
theorem sampleUndirectedEdge_generates (hn : 0 < n) (hmHat : 0 < mHat)
    (hm_pos : 0 < #G.edgeFinset) (hle : #G.edgeFinset ≤ mHat) (ig : IndexedGraph G n) :
    have hne : G.edgeFinset.Nonempty := Finset.card_pos.mp hm_pos
    (sampleUndirectedEdge V n mHat hn hmHat).Generates ig.answer
      (Cslib.Probability.PMF.uniformOfFinset G.edgeFinset hne) := by
  intro hne
  have hdir_ne : (dirEdgeFinset G).Nonempty := by
    rw [← Finset.card_pos, card_dirEdgeFinset]; omega
  have hmap : (sampleUndirectedEdge V n mHat hn hmHat).Generates ig.answer
      ((Cslib.Probability.PMF.uniformOfFinset (dirEdgeFinset G) hdir_ne).map
        fun p : V × V ↦ s(p.1, p.2)) :=
    GraphQueryAlg.generates_map _ (fun p : V × V ↦ s(p.1, p.2)) _ _
      (sampleEdge_generates_directed hn hmHat hm_pos hle ig)
  have hdist : ((Cslib.Probability.PMF.uniformOfFinset (dirEdgeFinset G) hdir_ne).map
      fun p ↦ s(p.1, p.2)) =
      Cslib.Probability.PMF.uniformOfFinset G.edgeFinset hne := by
    refine Cslib.Probability.PMF.pmf_eq_uniformOfFinset_of_ite_const hne
      (c := (#G.edgeFinset : ℝ≥0∞)⁻¹) fun e ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [PMF.map_apply, tsum_fintype]
      simp_rw [Cslib.Probability.PMF.uniformOfFinset_apply, card_dirEdgeFinset]
      by_cases hmem : s(u, v) ∈ G.edgeFinset
      · have hxy : G.Adj u v := G.mem_edgeFinset.mp hmem
        have hne_uv : u ≠ v := G.ne_of_adj hxy
        have hpair : (u, v) ≠ (v, u) := fun h ↦ hne_uv (Prod.mk.inj h).1
        have hsum : ∑ p : V × V, (if s(u, v) = s(p.1, p.2) then
            if p ∈ dirEdgeFinset G then ((2 * #G.edgeFinset : ℕ) : ℝ≥0∞)⁻¹ else 0 else 0) =
            ∑ p ∈ ({(u, v), (v, u)} : Finset (V × V)),
              ((2 * #G.edgeFinset : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [← Finset.sum_subset (Finset.subset_univ {(u, v), (v, u)})]
          · refine Finset.sum_congr rfl fun p hp ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · simp [dirEdgeFinset, hxy]
            · simp [dirEdgeFinset, hxy.symm, Sym2.eq_swap]
          · intro p _ hp
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
            have hneq : s(u, v) ≠ s(p.1, p.2) := by
              rcases p with ⟨a, b⟩
              intro h
              rw [Sym2.eq_iff] at h
              rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hp.1 rfl
              · exact hp.2 rfl
            simp [hneq]
        rw [hsum, Finset.sum_pair hpair, ← two_mul, ite_eq_left hmem, Nat.cast_mul,
          Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
      · simp only [hmem, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rcases p with ⟨a, b⟩
        split_ifs with heq hdir
        · rw [dirEdgeFinset, Finset.mem_filter] at hdir
          have hadj : s(u, v) ∈ G.edgeFinset := by
            rw [heq]; exact G.mem_edgeFinset.mpr hdir.2
          exact (hmem hadj).elim
        · rfl
        · rfl
  rwa [hdist] at hmap

/-- Single-iteration expected query complexity of Algorithm 2 lies in `[2, 6 + 2 K]` for a
universal constant `K > 0` coming from Corollary 2 (`main.tex:777-782`). -/
private theorem sampleEdgeOnce_expectedQueries_bounds :
    ∃ K : ℝ, 0 < K ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {n mHat : ℕ} (hn : 0 < n) (hmHat : 0 < mHat), #G.edgeFinset ≤ mHat →
        ∀ ig : IndexedGraph G n,
        2 ≤ (sampleEdgeOnce V n mHat hn hmHat).toAlg.expectedQueries ig.answer ∧
          (sampleEdgeOnce V n mHat hn hmHat).toAlg.expectedQueries ig.answer ≤
            ENNReal.ofReal (6 + 2 * K) := by
  obtain ⟨C, hC, ρ, hρ0, hρ1, htail⟩ := AnalyticFactory.invTwoMulFactory_hasExpTail
  refine ⟨C / (1 - ρ), div_pos (by linarith) (sub_pos.mpr hρ1), ?_⟩
  intro V _ _ G _ n mHat hn hmHat hle ig
  unfold sampleEdgeOnce sampleEdgeOnceWith
  rw [LoopBody.toAlg_bind_expectedQueries]
  have h1 := trySampleEdge_expectedQueries_bounds hn hmHat ig
  constructor
  · exact le_trans h1.1 le_self_add
  · have hacc_le : ∀ opt : Option (V × V),
        (sampleEdgeAccept (threshold mHat) true opt).expectedQueries ig.answer ≤
          ENNReal.ofReal (1 + 2 * (C / (1 - ρ))) := by
      intro opt
      cases opt with
      | none =>
        rw [sampleEdgeAccept, GraphQueryAlg.expectedQueries_ofPMF]; exact bot_le
      | some e =>
        rcases e with ⟨v, w⟩
        dsimp [sampleEdgeAccept]
        rw [expectedQueries_bind_askDegree]
        split_ifs with hdv
        · rw [GraphQueryAlg.expectedQueries_ofPMF, add_zero]
          have : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
          rw [this]
          exact ENNReal.ofReal_le_ofReal (by
            have : 0 < C / (1 - ρ) := div_pos (by linarith) (sub_pos.mpr hρ1)
            linarith)
        · have hv_heavy : IsHeavy G (threshold mHat) v := Nat.lt_of_not_ge hdv
          have hpos : 0 < G.degree v := lt_trans (threshold_pos hmHat) hv_heavy
          have hmem := two_thirds_le_lightDegree_div_degree G hmHat hle hv_heavy
          rw [GraphQueryAlg.expectedQueries_bind]
          have hzero : ∑' y : Bool, (runCoinOnNeighborLight AnalyticFactory.invTwoMulFactory v
              (G.degree v) (threshold mHat) hpos).outputProb ig.answer y *
              (if y = true then GraphQueryAlg.ofPMF (PMF.pure (some (v, w)))
                else GraphQueryAlg.ofPMF (PMF.pure none)).expectedQueries ig.answer = 0 := by
            rw [tsum_bool]
            simp [GraphQueryAlg.expectedQueries_ofPMF]
          rw [hzero, add_zero]
          have hlift := runCoinOnNeighborLight_expectedQueries_le_of_hasExpTail ig
            AnalyticFactory.invTwoMulFactory v (threshold mHat) hpos (by linarith) hρ0.le hρ1
            (htail ⟨(lightDegree G (threshold mHat) v : ℝ) / (G.degree v : ℝ),
              by positivity, hmem.2⟩ hmem.1)
          calc
            1 + (runCoinOnNeighborLight AnalyticFactory.invTwoMulFactory v (G.degree v)
                (threshold mHat) hpos).expectedQueries ig.answer
                ≤ ENNReal.ofReal 1 + ENNReal.ofReal (2 * (C / (1 - ρ))) := by
                  rw [ENNReal.ofReal_one]; gcongr
            _ = ENNReal.ofReal (1 + 2 * (C / (1 - ρ))) :=
                  (ENNReal.ofReal_add (by norm_num) (by
                    have : 0 < C / (1 - ρ) := div_pos (by linarith) (sub_pos.mpr hρ1)
                    linarith)).symm
    have hsum_try := trySampleEdge_tsum_one hn hmHat ig
    have htail_sum : ∑' opt : Option (V × V),
        (trySampleEdge V n mHat hn hmHat).toAlg.outputProb ig.answer opt *
          (sampleEdgeAccept (threshold mHat) true opt).expectedQueries ig.answer ≤
        ENNReal.ofReal (1 + 2 * (C / (1 - ρ))) := by
      calc
        _ ≤ ∑' opt : Option (V × V),
              (trySampleEdge V n mHat hn hmHat).toAlg.outputProb ig.answer opt *
                ENNReal.ofReal (1 + 2 * (C / (1 - ρ))) :=
              tsum_le_tsum fun opt ↦ by gcongr; exact hacc_le opt
        _ = ENNReal.ofReal (1 + 2 * (C / (1 - ρ))) := by
              rw [ENNReal.tsum_mul_right, hsum_try, one_mul]
    calc
      (trySampleEdge V n mHat hn hmHat).toAlg.expectedQueries ig.answer + _
          ≤ ENNReal.ofReal 5 + ENNReal.ofReal (1 + 2 * (C / (1 - ρ))) := by
            have h5 : (5 : ℝ≥0∞) = ENNReal.ofReal 5 := by norm_num
            rw [← h5]; gcongr; exact h1.2
      _ = ENNReal.ofReal (6 + 2 * (C / (1 - ρ))) := by
            rw [← ENNReal.ofReal_add (by norm_num) (by
              have : 0 < C / (1 - ρ) := div_pos (by linarith) (sub_pos.mpr hρ1)
              linarith)]
            congr 1; ring

/-- **Theorem 4 (expected query upper bound)** (`main.tex:755-782`, generalized to any upper bound
`mHat ≥ m` per `main.tex:697`): there is a universal constant `C_upper > 0` such that Algorithm 2
uses at most `C_upper * n * √mHat / m` expected graph queries (`C_upper * n / √m` when
`mHat = m`). -/
theorem sampleEdge_expectedQueries_le :
    ∃ C_upper : ℝ, 0 < C_upper ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {n mHat : ℕ} (hn : 0 < n) (hmHat : 0 < mHat), 0 < #G.edgeFinset →
        #G.edgeFinset ≤ mHat → ∀ ig : IndexedGraph G n,
        (sampleEdge V n mHat hn hmHat).expectedQueries ig.answer ≤
          ENNReal.ofReal (C_upper * (n : ℝ) * Real.sqrt (mHat : ℝ) / (#G.edgeFinset : ℝ)) := by
  obtain ⟨K, hK, hbounds⟩ := sampleEdgeOnce_expectedQueries_bounds
  refine ⟨5 * (6 + 2 * K), by positivity, ?_⟩
  intro V _ _ G _ n mHat hn hmHat hm_pos hle ig
  unfold sampleEdge
  rw [LoopBody.expectedQueries_repeatLoop, sampleEdgeOnce_succProb hn hmHat hle ig]
  have h1 := (hbounds hn hmHat hle ig).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_rpos : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr hm_pos
  have hθ_pos : (0 : ℝ) < (threshold mHat : ℝ) := Nat.cast_pos.mpr (threshold_pos hmHat)
  have h3_ne0 : 3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hn.ne'))
      (Nat.cast_ne_zero.mpr (threshold_pos hmHat).ne')
  have h3_netop : 3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top n))
      (ENNReal.natCast_ne_top _)
  have h2m_ne0 : 2 * (#G.edgeFinset : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm_pos.ne')
  have h2m_netop : 2 * (#G.edgeFinset : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
  have hinv : ((2 * (#G.edgeFinset : ℝ≥0∞)) *
      (3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹)⁻¹ =
      ENNReal.ofReal (3 * (n : ℝ) * (threshold mHat : ℝ) / (2 * (#G.edgeFinset : ℝ))) := by
    rw [ENNReal.mul_inv (Or.inl h2m_ne0) (Or.inl h2m_netop), inv_inv,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv,
      mul_comm]
    norm_num
  rw [hinv]
  calc
    (sampleEdgeOnce V n mHat hn hmHat).toAlg.expectedQueries ig.answer *
        ENNReal.ofReal (3 * (n : ℝ) * (threshold mHat : ℝ) / (2 * (#G.edgeFinset : ℝ)))
        ≤ ENNReal.ofReal (6 + 2 * K) *
            ENNReal.ofReal (3 * (n : ℝ) * (threshold mHat : ℝ) / (2 * (#G.edgeFinset : ℝ))) := by
          gcongr
    _ = ENNReal.ofReal ((6 + 2 * K) *
          (3 * (n : ℝ) * (threshold mHat : ℝ) / (2 * (#G.edgeFinset : ℝ)))) :=
          (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (5 * (6 + 2 * K) * (n : ℝ) * Real.sqrt (mHat : ℝ) /
          (#G.edgeFinset : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hθ_le := three_mul_threshold_le_ten_sqrt hmHat
          have hnum : (6 + 2 * K) * (3 * (n : ℝ) * (threshold mHat : ℝ)) ≤
              (6 + 2 * K) * (10 * (n : ℝ) * Real.sqrt (mHat : ℝ)) := by
            have : 3 * (n : ℝ) * (threshold mHat : ℝ) ≤ 10 * (n : ℝ) * Real.sqrt (mHat : ℝ) := by
              nlinarith
            nlinarith
          have hdiv : (6 + 2 * K) * (3 * (n : ℝ) * (threshold mHat : ℝ)) /
              (2 * (#G.edgeFinset : ℝ)) ≤
              (6 + 2 * K) * (10 * (n : ℝ) * Real.sqrt (mHat : ℝ)) /
              (2 * (#G.edgeFinset : ℝ)) :=
            div_le_div_of_nonneg_right hnum (by positivity)
          have hlhs : (6 + 2 * K) *
              (3 * (n : ℝ) * (threshold mHat : ℝ) / (2 * (#G.edgeFinset : ℝ))) =
              (6 + 2 * K) * (3 * (n : ℝ) * (threshold mHat : ℝ)) /
                (2 * (#G.edgeFinset : ℝ)) := by ring
          have hrhs : (6 + 2 * K) * (10 * (n : ℝ) * Real.sqrt (mHat : ℝ)) /
              (2 * (#G.edgeFinset : ℝ)) =
              5 * (6 + 2 * K) * (n : ℝ) * Real.sqrt (mHat : ℝ) / (#G.edgeFinset : ℝ) := by
            field_simp [hm_rpos.ne']; ring
          linarith

/-- **Theorem 4 (expected query lower bound)** (`main.tex:782`): Algorithm 2 requires at least
`3 √6 * n * √mHat / m` expected graph queries (`3 √6 * n / √m` when `mHat = m`), matching the
`Θ(n / √m)` claim in `main.tex:782`. -/
theorem sampleEdge_expectedQueries_ge (hn : 0 < n) (hmHat : 0 < mHat)
    (hm_pos : 0 < #G.edgeFinset) (hle : #G.edgeFinset ≤ mHat) (ig : IndexedGraph G n) :
    ENNReal.ofReal (3 * Real.sqrt 6 * (n : ℝ) * Real.sqrt (mHat : ℝ) / (#G.edgeFinset : ℝ)) ≤
      (sampleEdge V n mHat hn hmHat).expectedQueries ig.answer := by
  obtain ⟨_, _, hbounds⟩ := sampleEdgeOnce_expectedQueries_bounds
  unfold sampleEdge
  rw [LoopBody.expectedQueries_repeatLoop, sampleEdgeOnce_succProb hn hmHat hle ig]
  have hge2 := (hbounds hn hmHat hle ig).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_rpos : (0 : ℝ) < (#G.edgeFinset : ℝ) := Nat.cast_pos.mpr hm_pos
  have hθ_pos : (0 : ℝ) < (threshold mHat : ℝ) := Nat.cast_pos.mpr (threshold_pos hmHat)
  have h2m_ne0 : 2 * (#G.edgeFinset : ℝ≥0∞) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hm_pos.ne')
  have h2m_netop : 2 * (#G.edgeFinset : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top _)
  have hinv : ((2 * (#G.edgeFinset : ℝ≥0∞)) *
      (3 * (n : ℝ≥0∞) * (threshold mHat : ℝ≥0∞))⁻¹)⁻¹ =
      ENNReal.ofReal (3 * (n : ℝ) * (threshold mHat : ℝ) / (2 * (#G.edgeFinset : ℝ))) := by
    rw [ENNReal.mul_inv (Or.inl h2m_ne0) (Or.inl h2m_netop), inv_inv,
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv,
      mul_comm]
    norm_num
  rw [hinv]
  calc
    ENNReal.ofReal (3 * Real.sqrt 6 * (n : ℝ) * Real.sqrt (mHat : ℝ) / (#G.edgeFinset : ℝ))
        ≤ ENNReal.ofReal (2 * (3 * (n : ℝ) * (threshold mHat : ℝ) /
            (2 * (#G.edgeFinset : ℝ)))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hθ_ge : Real.sqrt 6 * Real.sqrt (mHat : ℝ) ≤ (threshold mHat : ℝ) := by
            rw [← Real.sqrt_mul (by norm_num)]
            exact sqrt_six_mul_le_threshold mHat
          have hsimp : 2 * (3 * (n : ℝ) * (threshold mHat : ℝ) / (2 * (#G.edgeFinset : ℝ))) =
              3 * (n : ℝ) * (threshold mHat : ℝ) / (#G.edgeFinset : ℝ) := by
            field_simp [hm_rpos.ne']
          rw [hsimp]
          refine div_le_div_of_nonneg_right ?_ hm_rpos.le
          nlinarith
    _ = 2 * ENNReal.ofReal (3 * (n : ℝ) * (threshold mHat : ℝ) / (2 * (#G.edgeFinset : ℝ))) := by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := by gcongr

/-- **Theorem 4 (Main Theorem)** (`main.tex:755-783`): combining exact directed and undirected edge
uniformity with matching `Θ(n / √m)` upper and lower expected query bounds when `mHat = m`
(and `Θ(n √mHat / m)` for any upper bound `mHat ≥ m`, `main.tex:697`). -/
theorem main_edge_sampling :
    ∃ C_lower C_upper : ℝ, 0 < C_lower ∧ 0 < C_upper ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
        {n : ℕ} (hn : 0 < n) (hm_pos : 0 < #G.edgeFinset) (ig : IndexedGraph G n),
        let hne : G.edgeFinset.Nonempty := Finset.card_pos.mp hm_pos
        let hdir : (dirEdgeFinset G).Nonempty := by
          rw [← Finset.card_pos, card_dirEdgeFinset]; omega
        (sampleEdge V n #G.edgeFinset hn hm_pos).Generates ig.answer
          (Cslib.Probability.PMF.uniformOfFinset (dirEdgeFinset G) hdir) ∧
        (sampleUndirectedEdge V n #G.edgeFinset hn hm_pos).Generates ig.answer
          (Cslib.Probability.PMF.uniformOfFinset G.edgeFinset hne) ∧
        ENNReal.ofReal (C_lower * (n : ℝ) / Real.sqrt (#G.edgeFinset : ℝ)) ≤
          (sampleUndirectedEdge V n #G.edgeFinset hn hm_pos).expectedQueries ig.answer ∧
        (sampleUndirectedEdge V n #G.edgeFinset hn hm_pos).expectedQueries ig.answer ≤
          ENNReal.ofReal (C_upper * (n : ℝ) / Real.sqrt (#G.edgeFinset : ℝ)) := by
  obtain ⟨C_upper, hCu, hle_all⟩ := sampleEdge_expectedQueries_le
  refine ⟨3 * Real.sqrt 6, C_upper, by positivity, hCu, ?_⟩
  intro V _ _ G _ n hn hm_pos ig
  have hsqrt_ne : Real.sqrt (#G.edgeFinset : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm_pos)).ne'
  have hdiv_sqrt : ∀ c : ℝ, c * (n : ℝ) * Real.sqrt (#G.edgeFinset : ℝ) / (#G.edgeFinset : ℝ) =
      c * (n : ℝ) / Real.sqrt (#G.edgeFinset : ℝ) := by
    intro c
    have hsq : Real.sqrt (#G.edgeFinset : ℝ) * Real.sqrt (#G.edgeFinset : ℝ) =
        (#G.edgeFinset : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc
      c * (n : ℝ) * Real.sqrt (#G.edgeFinset : ℝ) / (#G.edgeFinset : ℝ)
          = c * (n : ℝ) * Real.sqrt (#G.edgeFinset : ℝ) /
              (Real.sqrt (#G.edgeFinset : ℝ) * Real.sqrt (#G.edgeFinset : ℝ)) := by rw [hsq]
      _ = c * (n : ℝ) / Real.sqrt (#G.edgeFinset : ℝ) := by
            field_simp [hsqrt_ne]
  refine ⟨sampleEdge_generates_directed hn hm_pos hm_pos le_rfl ig,
    sampleUndirectedEdge_generates hn hm_pos hm_pos le_rfl ig, ?_, ?_⟩
  · unfold sampleUndirectedEdge
    rw [GraphQueryAlg.expectedQueries_map, ← hdiv_sqrt (3 * Real.sqrt 6)]
    exact sampleEdge_expectedQueries_ge hn hm_pos hm_pos le_rfl ig
  · unfold sampleUndirectedEdge
    rw [GraphQueryAlg.expectedQueries_map, ← hdiv_sqrt C_upper]
    exact hle_all hn hm_pos hm_pos le_rfl ig

end Algorithm2Analysis

/-! ### Concrete 28-Vertex Graph: Disproof of Literal `Y = 0` (`main.tex:743`) & Joint Witness -/

/-- Concrete 28-vertex graph: two adjacent hubs `0, 1` each connected to `13` distinct leaves
(`2..14` for hub `0`, `15..27` for hub `1`), having `m = 27` edges, threshold `θ = ⌈√162⌉ = 13`,
heavy hubs of degree `14 > 13` with `13` light neighbors (`p = 13/14 ∈ [2/3, 1)`), and light
leaves of degree `1 ≤ 13`. -/
@[expose] def twoHubAdj (u v : Fin 28) : Prop :=
  (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
  (u.1 = 0 ∧ 2 ≤ v.1 ∧ v.1 ≤ 14) ∨ (v.1 = 0 ∧ 2 ≤ u.1 ∧ u.1 ≤ 14) ∨
  (u.1 = 1 ∧ 15 ≤ v.1 ∧ v.1 ≤ 27) ∨ (v.1 = 1 ∧ 15 ≤ u.1 ∧ u.1 ≤ 27)

instance : DecidableRel twoHubAdj := fun u v ↦ by
  unfold twoHubAdj; infer_instance

/-- The 28-vertex two-hub double-star graph `SimpleGraph (Fin 28)`. -/
@[expose] def twoHubGraph : SimpleGraph (Fin 28) where
  Adj := twoHubAdj
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega⟩

instance : DecidableRel twoHubGraph.Adj := fun u v ↦ by
  change Decidable (twoHubAdj u v); infer_instance

private theorem twoHubGraph_card_edges : #twoHubGraph.edgeFinset = 27 := by
  decide

private theorem twoHubGraph_threshold : threshold 27 = 13 := by
  rw [threshold_eq_ceil_sqrt]
  push_cast
  have hle : Nat.ceil (Real.sqrt (6 * (27 : ℝ))) ≤ 13 := Nat.ceil_le.mpr (by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num)
  have hgt : 12 < Nat.ceil (Real.sqrt (6 * (27 : ℝ))) := Nat.lt_ceil.mpr (by
    rw [Real.lt_sqrt (by norm_num)]; norm_num)
  omega

private theorem twoHubGraph_deg0 : twoHubGraph.degree 0 = 14 := by decide
private theorem twoHubGraph_deg2 : twoHubGraph.degree 2 = 1 := by decide
private theorem twoHubGraph_lightDeg0 : lightDegree twoHubGraph 13 0 = 13 := by decide

/-- Counterexample showing that the literal `If Y = 0: Return vw` test in Algorithm 2
(`main.tex:743`) fails to sample a uniform directed edge: on `twoHubGraph` (`n = 28`, `m = 27`,
`θ = 13`), the heavy edge `(0, 1)` is returned strictly less often than the light edge `(2, 0)`
(ratio `6 / 7 ≠ 1`). -/
theorem sampleEdge_literal_y0_nonuniform :
    ∃ (ig : IndexedGraph twoHubGraph 28) (e₁ e₂ : Fin 28 × Fin 28),
      twoHubGraph.Adj e₁.1 e₁.2 ∧ twoHubGraph.Adj e₂.1 e₂.2 ∧
      (sampleEdgeLiteralY0 (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
        (by rw [twoHubGraph_card_edges]; norm_num)).outputProb ig.answer e₁ ≠
      (sampleEdgeLiteralY0 (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
        (by rw [twoHubGraph_card_edges]; norm_num)).outputProb ig.answer e₂ := by
  obtain ⟨ig⟩ := IndexedGraph.nonempty_of_card_eq twoHubGraph (Fintype.card_fin 28)
  refine ⟨ig, (0, 1), (2, 0), Or.inl ⟨rfl, rfl⟩,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩))), ?_⟩
  unfold sampleEdgeLiteralY0
  rw [LoopBody.outputProb_repeatLoop, LoopBody.outputProb_repeatLoop]
  have hm27 : #twoHubGraph.edgeFinset = 27 := twoHubGraph_card_edges
  have hθ13 : threshold #twoHubGraph.edgeFinset = 13 := by rw [hm27]; exact twoHubGraph_threshold
  have h01 := sampleEdgeOnceWith_outputProb_some (V := Fin 28) (G := twoHubGraph) (n := 28)
    (mHat := #twoHubGraph.edgeFinset) (by norm_num) (by rw [hm27]; norm_num) le_rfl false ig 0 1
  have h20 := sampleEdgeOnceWith_outputProb_some (V := Fin 28) (G := twoHubGraph) (n := 28)
    (mHat := #twoHubGraph.edgeFinset) (by norm_num) (by rw [hm27]; norm_num) le_rfl false ig 2 0
  have hadj01 : twoHubGraph.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have hadj20 : twoHubGraph.Adj 2 0 :=
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)))
  have hnotL0 : ¬ twoHubGraph.degree 0 ≤ threshold #twoHubGraph.edgeFinset := by
    rw [hθ13, twoHubGraph_deg0]; norm_num
  have hL2 : twoHubGraph.degree 2 ≤ threshold #twoHubGraph.edgeFinset := by
    rw [hθ13, twoHubGraph_deg2]; norm_num
  rw [ite_eq_right (not_not.mpr hadj01), ite_eq_right hnotL0, ite_eq_right Bool.false_ne_true, hθ13,
    twoHubGraph_deg0, twoHubGraph_lightDeg0] at h01
  rw [ite_eq_right (not_not.mpr hadj20), ite_eq_left hL2, hθ13] at h20
  have hne_val : (sampleEdgeOnceWith (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
      (by rw [hm27]; norm_num) false).toAlg.outputProb ig.answer (some (0, 1)) ≠
      (sampleEdgeOnceWith (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
        (by rw [hm27]; norm_num) false).toAlg.outputProb ig.answer (some (2, 0)) := by
    rw [h01, h20]
    have h20_eq : (3 * (28 : ℝ≥0∞) * (13 : ℝ≥0∞))⁻¹ = ENNReal.ofReal (1 / (3 * 28 * 13 : ℝ)) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
    push_cast
    rw [h20_eq]
    intro heq
    have hreal : (2 * ((13 : ℝ) / 14) - 1) / (3 * 28 * 13) = 1 / (3 * 28 * 13) := by
      have h1 := congrArg ENNReal.toReal heq
      rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at h1
      simpa using h1
    norm_num at hreal
  have hinv_ne0 : (1 - (sampleEdgeOnceWith (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
      (by rw [hm27]; norm_num) false).toAlg.outputProb ig.answer none)⁻¹ ≠ 0 := by
    rw [ENNReal.inv_ne_zero]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hinv_netop : (1 - (sampleEdgeOnceWith (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
      (by rw [hm27]; norm_num) false).toAlg.outputProb ig.answer none)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top, ← pos_iff_ne_zero, tsub_pos_iff_lt]
    have hts := sampleEdgeOnceWith_tsum_one (V := Fin 28) (G := twoHubGraph) (n := 28)
      (mHat := #twoHubGraph.edgeFinset) (by norm_num) (by rw [hm27]; norm_num) le_rfl false ig
    rw [Cslib.Probability.tsum_option_eq] at hts
    have hpos20 : 0 < (sampleEdgeOnceWith (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
        (by rw [hm27]; norm_num) false).toAlg.outputProb ig.answer (some (2, 0)) := by
      rw [h20]
      exact ENNReal.inv_pos.mpr (by norm_num)
    have hpos_sum : 0 < ∑' e : Fin 28 × Fin 28,
        (sampleEdgeOnceWith (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
          (by rw [hm27]; norm_num) false).toAlg.outputProb ig.answer (some e) :=
      lt_of_lt_of_le hpos20 (le_tsum (f := fun e : Fin 28 × Fin 28 ↦
        (sampleEdgeOnceWith (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
          (by rw [hm27]; norm_num) false).toAlg.outputProb ig.answer (some e)) ((2 : Fin 28), 0))
    have hnone_ne_top : (sampleEdgeOnceWith (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
        (by rw [hm27]; norm_num) false).toAlg.outputProb ig.answer none ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hts.le)
    calc
      (sampleEdgeOnceWith (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num)
          (by rw [hm27]; norm_num) false).toAlg.outputProb ig.answer none
          = _ + 0 := (add_zero _).symm
      _ < _ + ∑' e : Fin 28 × Fin 28, _ := ENNReal.add_lt_add_left hnone_ne_top hpos_sum
      _ = 1 := hts
  intro heq
  exact hne_val ((ENNReal.mul_left_inj hinv_ne0 hinv_netop).mp heq)

/-- Concrete non-degenerate joint non-vacuity witness for Lemma 3 and Theorem 4: `twoHubGraph` on
`Fin 28` has `m = 27 > 0` edges, both heavy (`0, 1`) and light (`2..27`) vertices, a heavy-heavy
edge `(0, 1)`, a light-heavy edge `(2, 0)`, and an explicit adjacency-list indexing `ig` on which
Algorithm 2 generates the exact uniform distributions on directed and undirected edges. -/
theorem edge_sampling_nonvacuous :
    ∃ (ig : IndexedGraph twoHubGraph 28) (hm : 0 < #twoHubGraph.edgeFinset),
      IsHeavy twoHubGraph (threshold #twoHubGraph.edgeFinset) 0 ∧
      IsLight twoHubGraph (threshold #twoHubGraph.edgeFinset) 2 ∧
      twoHubGraph.Adj 0 1 ∧ twoHubGraph.Adj 2 0 ∧
      (sampleEdge (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num) hm).Generates ig.answer
        (Cslib.Probability.PMF.uniformOfFinset (dirEdgeFinset twoHubGraph)
          (by rw [← Finset.card_pos, card_dirEdgeFinset, twoHubGraph_card_edges]; norm_num)) ∧
      (sampleUndirectedEdge (Fin 28) 28 #twoHubGraph.edgeFinset (by norm_num) hm).Generates
        ig.answer
        (Cslib.Probability.PMF.uniformOfFinset twoHubGraph.edgeFinset
          (Finset.card_pos.mp hm)) := by
  obtain ⟨ig⟩ := IndexedGraph.nonempty_of_card_eq twoHubGraph (Fintype.card_fin 28)
  have hm : 0 < #twoHubGraph.edgeFinset := by rw [twoHubGraph_card_edges]; norm_num
  have hθ13 : threshold #twoHubGraph.edgeFinset = 13 := by
    rw [twoHubGraph_card_edges]; exact twoHubGraph_threshold
  refine ⟨ig, hm, ?_, ?_, Or.inl ⟨rfl, rfl⟩,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩))),
    sampleEdge_generates_directed (by norm_num) hm hm le_rfl ig,
    sampleUndirectedEdge_generates (by norm_num) hm hm le_rfl ig⟩
  · rw [isHeavy_iff, hθ13, twoHubGraph_deg0]; norm_num
  · rw [isLight_iff, hθ13, twoHubGraph_deg2]; norm_num

end Papers.arxiv_2211_04981
