module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Sun-Woo Kim, Won-Yong Shin,
   "PAGE: Prototype-Based Model-Level Explanations for Graph Neural Networks", arXiv:2210.17159
   (v1), https://arxiv.org/abs/2210.17159. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WeisfeilerLehman
public import PaperLib.NumericalAnalysis.NeuralNetwork.MessagePassing
public import Papers.arxiv_2210_17159.Algorithm
public import Papers.arxiv_2210_17159.Evaluation

/-!
# Message-Passing GNNs, 1-WL Equivalence, and End-to-End PAGE Pipeline (`arXiv:2210.17159v1`)

This module formalizes Sections 3.1–3.4 and Section 4.1.2 of Shin, Kim, and Shin,
*"PAGE: Prototype-Based Model-Level Explanations for Graph Neural Networks"*
(`arXiv:2210.17159v1`), and connects them to the Phase 1 GMM/Mahalanobis clustering, Phase 2
prototype discovery, and evaluation modules (`Algorithm` and `Evaluation`) into a fully coupled
end-to-end pipeline specification. All theorems are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `AttributedGraph`: attributed undirected unweighted finite simple graph `G = (V, E, X)` with
  `d`-dimensional node feature vectors (Section 3.1).
- `gnnLayerDim`, `GNNGraphModel`: `P`-layer MPNN with node-level embeddings `nodeEmbedAt`,
  `finalNodeEmbed`, summation/average readouts `sumGraphEmbed`, `avgGraphEmbed`, graph embedding
  `graphEmbed`, classifier logits `classLogits`, softmax class probability `classProb`,
  argmax prediction `predict`, and candidate subgraph probability `subgraphProb` (Sections 3.1–3.2).
- `GNNDataset`, `classPredictedIndices`, `phase1GMMParams`, `gmmClusterMemberIndices`,
  `pageClusterPhase1`, `mem_pageClusterPhase1_spec`, `pageClusterPhase2`,
  `pageClusterPhase2_connected`, `phase1SelectedIndex`, `mem_phase1SelectedIndex_spec`,
  `pageExplainClass`, `pageExplainClass_connected`: the end-to-end two-phase PAGE explanation
  pipeline running EM (`Algorithm.runGMMEM`), assigning clusters (`Algorithm.gmmAssignCluster`),
  selecting `k`NN representatives (`Algorithm.selectKNNClosest`), building the masked normalized
  matching tensor, running iterative neighbor-tuple search, and retrieving highest-`p_GNN`
  connected prototypes (`Algorithm.selectBestPrototype`) (Sections 3.3–3.4, 4.1–4.2).
- `morris_gnn_wl_equivalence`, `morris_relu_gnn_wl_equivalence`: Theorem 1 (Morris et al.,
  2019), proved directly via `NeuralNetwork.exists_mpnn_equiv_wlColor`.
- `graph_embedding_eq_of_wl_feature_eq`, `sum_avg_graphEmbed_eq_of_wl_feature_eq`,
  `gnn_wl_sum_avg_readout_eq`: Corollary 1 for both
  summation and average readouts, together with joint-satisfiability and non-vacuity witnesses
  (`attributedGraph_wl_joint_witness`, `page_pipeline_nonvacuity_witness`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_17159

open NeuralNetwork

/-! ### 1. Attributed Graphs and GNN Graph Classification Model (Sections 3.1–3.2) -/

section GNNModel

/-- An undirected unweighted finite attributed simple graph `G_i = (V_i, E_i, X_i)` with
`d`-dimensional real node feature vectors (Section 3.1). -/
structure AttributedGraph (d : ℕ) where
  /-- Vertex type `V_i`. -/
  V : Type
  /-- Finiteness of the vertex set. -/
  fintypeV : Fintype V
  /-- Decidable equality on vertices. -/
  decidableEqV : DecidableEq V
  /-- Nonemptiness of the vertex set. -/
  nonemptyV : Nonempty V
  /-- Undirected unweighted simple graph `(V_i, E_i)`. -/
  graph : SimpleGraph V
  /-- Decidable adjacency relation. -/
  decidableAdj : DecidableRel graph.Adj
  /-- Node feature vectors `x_i^j ∈ ℝ^d`. -/
  features : V → (Fin d → ℝ)

instance instFintypeAttributedGraphV {d : ℕ} (G : AttributedGraph d) : Fintype G.V :=
  G.fintypeV

instance instDecidableEqAttributedGraphV {d : ℕ} (G : AttributedGraph d) : DecidableEq G.V :=
  G.decidableEqV

instance instNonemptyAttributedGraphV {d : ℕ} (G : AttributedGraph d) : Nonempty G.V :=
  G.nonemptyV

instance instDecidableRelAttributedGraphAdj {d : ℕ} (G : AttributedGraph d) :
    DecidableRel G.graph.Adj :=
  G.decidableAdj

/-- Layer width at layer `p` for a `(d, b)` GNN model (`d` at input layer `0`, `b` thereafter). -/
@[reducible, expose] def gnnLayerDim (d b : ℕ) : ℕ → ℕ
  | 0 => d
  | _ + 1 => b

/-- Layer width `gnnLayerDim` unfolds to `d` at layer `0`. -/
theorem gnnLayerDim_zero (d b : ℕ) : gnnLayerDim d b 0 = d := rfl

/-- Layer width `gnnLayerDim` unfolds to `b` at successor layers `p + 1`. -/
theorem gnnLayerDim_succ (d b p : ℕ) : gnnLayerDim d b (p + 1) = b := rfl

/-- `P`-layer MPNN graph classifier over `m` classes (`m ≥ 1`) with hidden embedding dimension
`b` and node feature dimension `d` (Sections 3.1–3.2). Its class probabilities `p_GNN` and
argmax class predictions `f_GNN` share a single classifier head `classLogits` applied to the
readout graph embedding `graphEmbed`. -/
structure GNNGraphModel (d b P m : ℕ) where
  /-- Nonemptiness of the label set (`m ≥ 1`). -/
  posClasses : 0 < m
  /-- Message-passing neural network computing `P`-layer node embeddings. -/
  mpnn : MPNN (gnnLayerDim d b) (fun _ ↦ b)
  /-- Dimension of graph-level embedding vectors `h_{G_i} ∈ ℝ^r`. -/
  graphDim : ℕ
  /-- Graph-level readout map applied to final layer-`P` node-level embedding vectors. -/
  readout : ∀ {V : Type} [Fintype V], (V → (Fin (gnnLayerDim d b P) → ℝ)) →
    EuclideanSpace ℝ (Fin graphDim)
  /-- Classifier logit head mapping graph-level embeddings to class logits over `Fin m`. -/
  classLogits : EuclideanSpace ℝ (Fin graphDim) → Fin m → ℝ

/-- Node-level embedding vector `u_v^p` at layer `p` of a `GNNGraphModel` on `G`. -/
def GNNGraphModel.nodeEmbedAt {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) (p : ℕ) (v : G.V) : Fin (gnnLayerDim d b p) → ℝ :=
  model.mpnn.nodeEmbed G.graph G.features p v

/-- Definitional expansion of `GNNGraphModel.nodeEmbedAt`. -/
theorem GNNGraphModel.nodeEmbedAt_def {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) (p : ℕ) :
    model.nodeEmbedAt G p = model.mpnn.nodeEmbed G.graph G.features p := by
  rfl

/-- Pointwise evaluation formula for `GNNGraphModel.nodeEmbedAt`. -/
@[simp, grind =]
theorem GNNGraphModel.nodeEmbedAt_apply {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) (p : ℕ) (v : G.V) :
    model.nodeEmbedAt G p v = model.mpnn.nodeEmbed G.graph G.features p v := by
  rfl

/-- Final layer-`P` node-level embedding vector `h_i^j = u_{v_i^j}^P`. -/
def GNNGraphModel.finalNodeEmbed {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) (v : G.V) : Fin (gnnLayerDim d b P) → ℝ :=
  model.nodeEmbedAt G P v

/-- Definitional expansion of `GNNGraphModel.finalNodeEmbed`. -/
theorem GNNGraphModel.finalNodeEmbed_def {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) :
    model.finalNodeEmbed G = model.nodeEmbedAt G P := by
  rfl

/-- Pointwise evaluation formula for `GNNGraphModel.finalNodeEmbed`. -/
@[simp, grind =]
theorem GNNGraphModel.finalNodeEmbed_apply {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) (v : G.V) :
    model.finalNodeEmbed G v = model.mpnn.nodeEmbed G.graph G.features P v := by
  rfl

/-- Summation readout over final layer-`P` node embeddings (Section 3.2). -/
def sumGraphEmbed {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) : Fin (gnnLayerDim d b P) → ℝ :=
  sumReadout (model.finalNodeEmbed G)

/-- Definitional expansion of `sumGraphEmbed`. -/
theorem sumGraphEmbed_def {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) :
    sumGraphEmbed model G = sumReadout (model.finalNodeEmbed G) := by
  rfl

/-- Average readout over final layer-`P` node embeddings (Section 3.2). -/
noncomputable def avgGraphEmbed {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) : Fin (gnnLayerDim d b P) → ℝ :=
  avgReadout (model.finalNodeEmbed G)

/-- Definitional expansion of `avgGraphEmbed`. -/
theorem avgGraphEmbed_def {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) :
    avgGraphEmbed model G = avgReadout (model.finalNodeEmbed G) := by
  rfl

/-- Graph-level embedding vector `h_{G_i} = R(ℋ_{G_i})` produced by `model`. -/
def GNNGraphModel.graphEmbed {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) : EuclideanSpace ℝ (Fin model.graphDim) :=
  model.readout (model.finalNodeEmbed G)

/-- Definitional expansion of `GNNGraphModel.graphEmbed`. -/
theorem GNNGraphModel.graphEmbed_def {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) :
    model.graphEmbed G = model.readout (model.finalNodeEmbed G) := by
  rfl

/-- Class probability distribution `p_GNN(c | G)` computed from `model.classLogits` at graph
embedding `model.graphEmbed G` via `Finset.softmax`. -/
noncomputable def GNNGraphModel.classProb {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) (c : Fin m) : ℝ :=
  Finset.softmax Finset.univ (model.classLogits (model.graphEmbed G)) c

/-- Definitional expansion of `GNNGraphModel.classProb`. -/
theorem GNNGraphModel.classProb_def {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) (c : Fin m) :
    model.classProb G c =
      Finset.softmax Finset.univ (model.classLogits (model.graphEmbed G)) c := by
  rfl

/-- Every output probability `model.classProb G c` is strictly positive and at most `1`, and
probabilities sum to `1` across classes `c : Fin m`. -/
theorem GNNGraphModel.classProb_pos_and_sum_one {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) :
    (∀ c : Fin m, 0 < model.classProb G c ∧ model.classProb G c ≤ 1) ∧
      ∑ c : Fin m, model.classProb G c = 1 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp model.posClasses
  refine ⟨fun c ↦ ?_, ?_⟩
  · exact ⟨Finset.softmax_pos Finset.univ_nonempty _ c,
      Finset.softmax_le_one _ (Finset.mem_univ c)⟩
  · exact Finset.sum_softmax Finset.univ_nonempty _

/-- Predicted class `f_GNN(G)` maximizing `model.classProb G` over `Fin m`. -/
noncomputable def GNNGraphModel.predict {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) : Fin m := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp model.posClasses
  exact Classical.choose (Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (model.classProb G) Finset.univ_nonempty)

/-- Definitional expansion of `GNNGraphModel.predict`: `model.predict G` maximizes
`model.classProb G` over all classes `c : Fin m`. -/
theorem GNNGraphModel.predict_max {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (G : AttributedGraph d) (c : Fin m) :
    model.classProb G c ≤ model.classProb G (model.predict G) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp model.posClasses
  exact (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset (Fin m))
    (model.classProb G) Finset.univ_nonempty)).2 c (Finset.mem_univ c)

/-- Subgraph probability score `p_GNN(c | g)` evaluating the *same* `GNNGraphModel` on an
attributed subgraph `g`. -/
noncomputable def GNNGraphModel.subgraphProb {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (c : Fin m) (g : AttributedGraph d) : ℝ :=
  model.classProb g c

/-- Definitional expansion of `GNNGraphModel.subgraphProb`. -/
theorem GNNGraphModel.subgraphProb_def {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (c : Fin m) (g : AttributedGraph d) :
    model.subgraphProb c g = model.classProb g c := by
  rfl

end GNNModel

/-! ### 2. End-to-End Two-Phase PAGE Pipeline (Sections 3.3–3.4, 4.1–4.2) -/

section EndToEndPAGE

/-- Training graph dataset `𝒢 = {G_i}_{i=1}^n` with class labels `y_i ∈ Fin m`. -/
structure GNNDataset (d m : ℕ) where
  /-- Number of graphs `n` in the dataset. -/
  size : ℕ
  /-- Input graphs `G_i`. -/
  graphs : Fin size → AttributedGraph d
  /-- Ground-truth class labels `y_i`. -/
  labels : Fin size → Fin m

/-- Graph indices predicted as target class `c` by `model` (producing `ℋ_𝒢^(c)`). -/
noncomputable def classPredictedIndices {d b P m : ℕ} (model : GNNGraphModel d b P m)
    (data : GNNDataset d m) (c : Fin m) : List (Fin data.size) := by
  classical
  exact (List.finRange data.size).filter fun i ↦ model.predict (data.graphs i) == c

/-- Fitted GMM parameters after `emSteps` EM iterations over the graph-level embeddings of
`data` predicted as target class `c` (`Algorithm.runGMMEM`). -/
noncomputable def phase1GMMParams {d b P m L : ℕ} (model : GNNGraphModel d b P m)
    (data : GNNDataset d m) (c : Fin m) (emSteps : ℕ)
    (init : GMMParams (Fin model.graphDim) L) : GMMParams (Fin model.graphDim) L := by
  classical
  let cands := classPredictedIndices model data c
  let emb : {i : Fin data.size // i ∈ cands} → EuclideanSpace ℝ (Fin model.graphDim) :=
    fun x ↦ model.graphEmbed (data.graphs x.1)
  exact runGMMEM emb emSteps init

/-- Definitional expansion of `phase1GMMParams`. -/
theorem phase1GMMParams_def {d b P m L : ℕ} (model : GNNGraphModel d b P m)
    (data : GNNDataset d m) (c : Fin m) (emSteps : ℕ)
    (init : GMMParams (Fin model.graphDim) L) :
    phase1GMMParams model data c emSteps init =
      runGMMEM
        (fun x : {i : Fin data.size // i ∈ classPredictedIndices model data c} ↦
          model.graphEmbed (data.graphs x.1))
        emSteps init := by
  rfl

/-- Graph indices predicted as class `c` and assigned to cluster `l : Fin L` by maximizing GMM
posterior responsibility (`Algorithm.gmmAssignCluster`). -/
noncomputable def gmmClusterMemberIndices {d b P m L : ℕ} (hL : 0 < L)
    (model : GNNGraphModel d b P m) (data : GNNDataset d m) (c : Fin m)
    (params : GMMParams (Fin model.graphDim) L) (l : Fin L) : List (Fin data.size) := by
  classical
  exact (classPredictedIndices model data c).filter fun i ↦
    gmmAssignCluster hL params (model.graphEmbed (data.graphs i)) == l

/-- Every graph index in `gmmClusterMemberIndices` is predicted as target class `c` and
maximizes the fitted GMM posterior responsibility at cluster `l`. -/
theorem mem_gmmClusterMemberIndices_spec {d b P m L : ℕ} (hL : 0 < L)
    (model : GNNGraphModel d b P m) (data : GNNDataset d m) (c : Fin m)
    (params : GMMParams (Fin model.graphDim) L) (l : Fin L) {idx : Fin data.size}
    (hidx : idx ∈ gmmClusterMemberIndices hL model data c params l) :
    model.predict (data.graphs idx) = c ∧
      IsAssignedCluster (gmmResponsibility params.weights params.means params.covs
        (model.graphEmbed (data.graphs idx))) l := by
  classical
  simp only [gmmClusterMemberIndices, classPredictedIndices, List.mem_filter,
    beq_iff_eq] at hidx
  refine ⟨hidx.1.2, ?_⟩
  rw [← hidx.2]
  exact gmmAssignCluster_spec hL params (model.graphEmbed (data.graphs idx))

/-- Phase 1: run `emSteps` EM iterations over class-`c` graph embeddings (`phase1GMMParams`),
partition into `L` clusters by maximizing GMM responsibility (`gmmClusterMemberIndices`), and
select the `k` nearest graphs to centroid `params.means l` under Mahalanobis distance with
covariance `params.covs l` (`Algorithm.selectKNNClosest`). -/
noncomputable def pageClusterPhase1 {d b P m L : ℕ} (hL : 0 < L)
    (model : GNNGraphModel d b P m) (data : GNNDataset d m) (c : Fin m) (emSteps : ℕ)
    (init : GMMParams (Fin model.graphDim) L) (l : Fin L) (k : ℕ) : List (Fin data.size) :=
  let params := phase1GMMParams model data c emSteps init
  let cluster := gmmClusterMemberIndices hL model data c params l
  selectKNNClosest (params.covs l) (params.means l) (fun i ↦ model.graphEmbed (data.graphs i))
    k cluster

/-- Every graph index selected in Phase 1 is predicted as target class `c` and assigned to
cluster `l` by maximizing GMM posterior responsibility under `phase1GMMParams`. -/
theorem mem_pageClusterPhase1_spec {d b P m L : ℕ} (hL : 0 < L)
    (model : GNNGraphModel d b P m) (data : GNNDataset d m) (c : Fin m) (emSteps : ℕ)
    (init : GMMParams (Fin model.graphDim) L) (l : Fin L) (k : ℕ) {idx : Fin data.size}
    (hidx : idx ∈ pageClusterPhase1 hL model data c emSteps init l k) :
    let params := phase1GMMParams model data c emSteps init
    model.predict (data.graphs idx) = c ∧
      IsAssignedCluster (gmmResponsibility params.weights params.means params.covs
        (model.graphEmbed (data.graphs idx))) l :=
  mem_gmmClusterMemberIndices_spec hL model data c _ l (selectKNNClosest_mem hidx)

/-- Length of `pageClusterPhase1` equals `min k` and the cluster cardinality. -/
theorem pageClusterPhase1_length {d b P m L : ℕ} (hL : 0 < L)
    (model : GNNGraphModel d b P m) (data : GNNDataset d m) (c : Fin m) (emSteps : ℕ)
    (init : GMMParams (Fin model.graphDim) L) (l : Fin L) (k : ℕ) :
    (pageClusterPhase1 hL model data c emSteps init l k).length =
      min k (gmmClusterMemberIndices hL model data c
        (phase1GMMParams model data c emSteps init) l).length :=
  selectKNNClosest_length _ _ _ _ _

private noncomputable def subgraphToAttributedGraph {d : ℕ} (G : AttributedGraph d)
    (H : G.graph.Subgraph) (hH : H.verts.Nonempty) : AttributedGraph d := by
  classical
  exact
    { V := H.verts
      fintypeV := inferInstance
      decidableEqV := inferInstance
      nonemptyV := hH.to_subtype
      graph := H.coe
      decidableAdj := inferInstance
      features := fun v ↦ G.features v.1 }

/-- Convert a cluster of `k` selected attributed graphs into the indexed graph family needed for
Phase 2 prototype discovery. -/
private noncomputable def clusterTensorWeights {d b P m k : ℕ}
    (model : GNNGraphModel d b P m)
    (selected : Fin k → AttributedGraph d)
    (idx : TupleIndex (fun i ↦ Fintype.card (selected i).V)) : ℝ :=
  let eqv : ∀ i : Fin k, Fin (Fintype.card (selected i).V) ≃ (selected i).V :=
    fun i ↦ (Fintype.equivFin (selected i).V).symm
  let nodeEmb : ∀ i : Fin k,
      Fin (Fintype.card (selected i).V) → Fin (gnnLayerDim d b P) → ℝ :=
    fun i j ↦ model.finalNodeEmbed (selected i) (eqv i j)
  let raw := rawMatchingTensor nodeEmb
  let Y := normMatchingTensor raw
  maskedMatchingTensor (fun i j ↦ (selected i).features (eqv i j)) Y idx

/-- Phase 2 (`q_proto`): given `k ≥ 1` selected graphs for cluster `l`, build the masked
normalized matching tensor `Y_l` from `prototypeScore`, run `budget ≥ 1` iterative neighbor-tuple
search sessions (`runSearchSession`), and retrieve the highest-probability prototype subgraph
(`selectBestPrototype`) using the *same* GNN model's `subgraphProb`. -/
noncomputable def pageClusterPhase2 {d b P m k budget : ℕ} (hk : 0 < k) (hbud : 0 < budget)
    (model : GNNGraphModel d b P m) (c : Fin m)
    (selected : Fin k → AttributedGraph d)
    (decayFactor : ℝ) (maxIter maxSubgraphSize : ℕ) :
    Σ i : Fin k, (selected i).graph.Subgraph := by
  classical
  let Gfam : ∀ i : Fin k, SimpleGraph (selected i).V := fun i ↦ (selected i).graph
  let weights : (∀ i : Fin k, (selected i).V) → ℝ := fun u ↦
    clusterTensorWeights model selected (fun i ↦ Fintype.equivFin (selected i).V (u i))
  let sessions : Fin budget → SearchSessionState Gfam := fun s ↦
    runSearchSession Gfam decayFactor maxIter maxSubgraphSize
      (initSearchSession Gfam decayFactor weights s.val)
  let pGNN : ∀ i : Fin k, (Gfam i).Subgraph → ℝ := fun i H ↦
    if h : H.verts.Nonempty then
      model.subgraphProb c (subgraphToAttributedGraph (selected i) H h)
    else 0
  exact selectBestPrototype hbud hk pGNN sessions

/-- Every prototype graph `g_l^(c)` returned by `pageClusterPhase2` is connected and nonempty. -/
theorem pageClusterPhase2_connected {d b P m k budget : ℕ} (hk : 0 < k) (hbud : 0 < budget)
    (model : GNNGraphModel d b P m) (c : Fin m)
    (selected : Fin k → AttributedGraph d)
    (decayFactor : ℝ) (maxIter maxSubgraphSize : ℕ) :
    (pageClusterPhase2 hk hbud model c selected decayFactor maxIter
      maxSubgraphSize).2.Connected := by
  classical
  unfold pageClusterPhase2
  exact selectBestPrototype_connected hbud hk _ _

/-- Selected dataset index `(j : Fin k)` in cluster `l` returned directly by `pageClusterPhase1`
whenever cluster `l` contains at least `k` graphs. -/
noncomputable def phase1SelectedIndex {d b P m L k : ℕ} (hL : 0 < L)
    (model : GNNGraphModel d b P m) (data : GNNDataset d m) (c : Fin m) (emSteps : ℕ)
    (init : GMMParams (Fin model.graphDim) L)
    (hk_cluster : ∀ l : Fin L, k ≤ (gmmClusterMemberIndices hL model data c
      (phase1GMMParams model data c emSteps init) l).length)
    (l : Fin L) (i : Fin k) : Fin data.size :=
  (pageClusterPhase1 hL model data c emSteps init l k)[i.1]'(by
    rw [pageClusterPhase1_length, min_eq_left (hk_cluster l)]
    exact i.2)

/-- Every index returned by `phase1SelectedIndex` belongs to `pageClusterPhase1` and satisfies the
Phase 1 class-prediction and GMM responsibility-maximization specification. -/
theorem mem_phase1SelectedIndex_spec {d b P m L k : ℕ} (hL : 0 < L)
    (model : GNNGraphModel d b P m) (data : GNNDataset d m) (c : Fin m) (emSteps : ℕ)
    (init : GMMParams (Fin model.graphDim) L)
    (hk_cluster : ∀ l : Fin L, k ≤ (gmmClusterMemberIndices hL model data c
      (phase1GMMParams model data c emSteps init) l).length)
    (l : Fin L) (i : Fin k) :
    let idx := phase1SelectedIndex hL model data c emSteps init hk_cluster l i
    let params := phase1GMMParams model data c emSteps init
    idx ∈ pageClusterPhase1 hL model data c emSteps init l k ∧
      model.predict (data.graphs idx) = c ∧
      IsAssignedCluster (gmmResponsibility params.weights params.means params.covs
        (model.graphEmbed (data.graphs idx))) l := by
  have hmem : phase1SelectedIndex hL model data c emSteps init hk_cluster l i ∈
      pageClusterPhase1 hL model data c emSteps init l k := by
    unfold phase1SelectedIndex
    exact List.getElem_mem _
  exact ⟨hmem, mem_pageClusterPhase1_spec hL model data c emSteps init l k hmem⟩

/-- End-to-end model-level explanation `f_model^X(c; f_GNN)` for target class `c`: executes
Phase 1 (`pageClusterPhase1` with EM updates and `k`NN Mahalanobis selection) on each cluster `l`
containing at least `k` members, and feeds the resulting `k` selected graphs directly into Phase 2
(`pageClusterPhase2`) to retrieve the prototype subgraph `g_l^(c)`. -/
noncomputable def pageExplainClass {d b P m L k budget : ℕ} (hL : 0 < L)
    (hk : 0 < k) (hbud : 0 < budget)
    (model : GNNGraphModel d b P m) (data : GNNDataset d m) (c : Fin m) (emSteps : ℕ)
    (init : GMMParams (Fin model.graphDim) L)
    (hk_cluster : ∀ l : Fin L, k ≤ (gmmClusterMemberIndices hL model data c
      (phase1GMMParams model data c emSteps init) l).length)
    (decayFactor : ℝ) (maxIter maxSubgraphSize : ℕ) :
    (l : Fin L) → Σ i : Fin k,
      (data.graphs
        (phase1SelectedIndex hL model data c emSteps init hk_cluster l i)).graph.Subgraph :=
  fun l ↦ pageClusterPhase2 hk hbud model c
    (fun i ↦ data.graphs (phase1SelectedIndex hL model data c emSteps init hk_cluster l i))
    decayFactor maxIter maxSubgraphSize

/-- Every prototype graph `g_l^(c)` returned by the end-to-end `pageExplainClass` pipeline is
connected and nonempty, and every graph in the cluster subset feeding it belongs to
`pageClusterPhase1`. -/
theorem pageExplainClass_connected {d b P m L k budget : ℕ} (hL : 0 < L)
    (hk : 0 < k) (hbud : 0 < budget)
    (model : GNNGraphModel d b P m) (data : GNNDataset d m) (c : Fin m) (emSteps : ℕ)
    (init : GMMParams (Fin model.graphDim) L)
    (hk_cluster : ∀ l : Fin L, k ≤ (gmmClusterMemberIndices hL model data c
      (phase1GMMParams model data c emSteps init) l).length)
    (decayFactor : ℝ) (maxIter maxSubgraphSize : ℕ) (l : Fin L) :
    (pageExplainClass hL hk hbud model data c emSteps init hk_cluster decayFactor maxIter
      maxSubgraphSize l).2.Connected ∧
      (∀ i : Fin k, phase1SelectedIndex hL model data c emSteps init hk_cluster l i ∈
        pageClusterPhase1 hL model data c emSteps init l k) :=
  ⟨pageClusterPhase2_connected hk hbud model c _ decayFactor maxIter maxSubgraphSize,
   fun i ↦ (mem_phase1SelectedIndex_spec hL model data c emSteps init hk_cluster l i).1⟩

end EndToEndPAGE

/-! ### 3. Morris et al. (2019) Theorem and Graph-Embedding Corollary (Section 4.1.2) -/

section TheoreticalValidation

universe u

private lemma multiset_map_eq_of_bij_rel {A : Type*} {B : Type*} {X : Type*} {Y : Type*}
    {t₁ : Multiset A} {t₂ : Multiset B} {f₁ : A → X} {f₂ : B → X}
    {g₁ : A → Y} {g₂ : B → Y}
    (himp : ∀ a b, f₁ a = f₂ b → g₁ a = g₂ b) (hmap : t₁.map f₁ = t₂.map f₂) :
    t₁.map g₁ = t₂.map g₂ := by
  classical
  induction t₁ using Multiset.induction_on generalizing t₂ with
  | empty =>
      rw [Multiset.map_zero] at hmap
      have hzero : t₂.map f₂ = 0 := hmap.symm
      rw [Multiset.map_eq_zero] at hzero
      subst hzero
      simp
  | cons a t₁ ih =>
      rw [Multiset.map_cons] at hmap
      have hmem : f₁ a ∈ t₂.map f₂ := by rw [← hmap]; simp
      obtain ⟨b, hb, hfb⟩ := Multiset.mem_map.mp hmem
      obtain ⟨t₂', rfl⟩ := Multiset.exists_cons_of_mem hb
      rw [Multiset.map_cons, hfb, Multiset.cons_inj_right] at hmap
      rw [Multiset.map_cons, Multiset.map_cons, himp a b hfb.symm, ih hmap]

/-- **Theorem (Morris et al., 2019)**:
For any finite family of attributed graphs `(G i, x i)` with `d`-dimensional node features and
any hidden embedding dimension `b ≥ 1`, there exists a `d`-to-`b` MPNN (whose message and update
layers can moreover be chosen as depth-2 ReLU ANNs) whose node embeddings at every layer `p ≥ 0`
are equivalent to `p`-round 1-WL vertex colorings: `f_GNN^(p)(u) = f_GNN^(p)(v)` if and only if
`c^(p)(u) = c^(p)(v)` across all nodes `u, v`. -/
theorem morris_gnn_wl_equivalence {ι : Type u} [Finite ι] {V : ι → Type u}
    [∀ i, Fintype (V i)] (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {d b : ℕ} (hb : 1 ≤ b) (x : ∀ i : ι, V i → (Fin d → ℝ)) :
    ∃ net : MPNN (gnnLayerDim d b) (fun _ ↦ b),
      ∀ (p : ℕ) (i j : ι) (u : V i) (v : V j),
        net.nodeEmbed (G i) (x i) p u = net.nodeEmbed (G j) (x j) p v ↔
          SimpleGraph.wlColor (G i) (x i) p u = SimpleGraph.wlColor (G j) (x j) p v := by
  obtain ⟨net, hwl⟩ := exists_mpnn_equiv_wlColor G hb x
  exact ⟨net, (MPNN.isWLEquivalent_iff net G x).mp hwl⟩

/-- ReLU-realized refinement of `morris_gnn_wl_equivalence`, additionally providing depth-2 ReLU
`ANN` realizations (`ANN.realizeAt relu`) at every layer `p ≥ 0`. -/
theorem morris_relu_gnn_wl_equivalence {ι : Type u} [Finite ι] {V : ι → Type u}
    [∀ i, Fintype (V i)] (G : ∀ i : ι, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {d b : ℕ} (hb : 1 ≤ b) (x : ∀ i : ι, V i → (Fin d → ℝ)) :
    ∃ net : MPNN (gnnLayerDim d b) (fun _ ↦ b),
      (∀ p : ℕ, ∃ (Φmsg Φupd : ANN)
        (hin_msg : Φmsg.inDim = gnnLayerDim d b p + gnnLayerDim d b p)
        (hout_msg : Φmsg.outDim = b)
        (hin_upd : Φupd.inDim = gnnLayerDim d b p + b)
        (hout_upd : Φupd.outDim = b),
        Φmsg.length = 2 ∧ Φupd.length = 2 ∧
        (∀ u w, net.msgFn p u w = Φmsg.realizeAt relu hin_msg hout_msg (Fin.append u w)) ∧
        (∀ u agg, net.updateFn p u agg =
          Φupd.realizeAt relu hin_upd hout_upd (Fin.append u agg))) ∧
      net.IsWLEquivalent G x :=
  exists_relu_mpnn_equiv_wlColor G hb x

/-- **Corollary**:
Suppose two graph feature vectors `l_{G_a}` and `l_{G_b}` (color-count histograms over a finite
dictionary `dict` covering all `P`-round 1-WL colors of `G_a` and `G_b`) are equal. Then for
any `P`-layer MPNN `net`, both the summation readout (`sumReadout`) and the average readout
(`avgReadout`) of the node-level embedding sets `ℋ_{G_a}` and `ℋ_{G_b}` coincide:
`R(ℋ_{G_a}) = R(ℋ_{G_b})`. (By 1-WL upper-bound refinement, this holds unconditionally for all
MPNNs and hence in particular for 1-WL-equivalent MPNNs.) -/
theorem graph_embedding_eq_of_wl_feature_eq {d b P s : ℕ}
    (net : MPNN (gnnLayerDim d b) (fun _ ↦ b))
    (Gₐ G_b : AttributedGraph d)
    [inst : DecidableEq (SimpleGraph.WLColorAt (Fin d → ℝ) P)]
    (dict : Fin s → SimpleGraph.WLColorAt (Fin d → ℝ) P)
    (hcovₐ : ∀ u : Gₐ.V, SimpleGraph.wlColor Gₐ.graph Gₐ.features P u ∈ Set.range dict)
    (hcov_b : ∀ v : G_b.V, SimpleGraph.wlColor G_b.graph G_b.features P v ∈ Set.range dict)
    (heq :
      SimpleGraph.colorFeatureVec (SimpleGraph.wlColor Gₐ.graph Gₐ.features P) dict =
        SimpleGraph.colorFeatureVec (SimpleGraph.wlColor G_b.graph G_b.features P) dict) :
    sumReadout (net.nodeEmbed Gₐ.graph Gₐ.features P) =
        sumReadout (net.nodeEmbed G_b.graph G_b.features P) ∧
      avgReadout (net.nodeEmbed Gₐ.graph Gₐ.features P) =
        avgReadout (net.nodeEmbed G_b.graph G_b.features P) :=
  @MPNN.readout_eq_of_colorFeatureVec_eq (gnnLayerDim d b) (fun _ ↦ b) net Gₐ.V G_b.V
    Gₐ.graph inferInstance inferInstance Gₐ.features
    G_b.graph inferInstance inferInstance G_b.features P s inst
    dict hcovₐ hcov_b heq (Fin (gnnLayerDim d b P) → ℝ) _ _ id

/-- Corollary 1 specialized to the `GNNGraphModel` readouts `sumGraphEmbed` and `avgGraphEmbed`:
equal covering `P`-round 1-WL color-count feature vectors force `sumGraphEmbed model Gₐ =
sumGraphEmbed model G_b` and `avgGraphEmbed model Gₐ = avgGraphEmbed model G_b`. -/
theorem sum_avg_graphEmbed_eq_of_wl_feature_eq {d b P m s : ℕ}
    (model : GNNGraphModel d b P m) (Gₐ G_b : AttributedGraph d)
    [DecidableEq (SimpleGraph.WLColorAt (Fin d → ℝ) P)]
    (dict : Fin s → SimpleGraph.WLColorAt (Fin d → ℝ) P)
    (hcovₐ : ∀ u : Gₐ.V, SimpleGraph.wlColor Gₐ.graph Gₐ.features P u ∈ Set.range dict)
    (hcov_b : ∀ v : G_b.V, SimpleGraph.wlColor G_b.graph G_b.features P v ∈ Set.range dict)
    (heq :
      SimpleGraph.colorFeatureVec (SimpleGraph.wlColor Gₐ.graph Gₐ.features P) dict =
        SimpleGraph.colorFeatureVec (SimpleGraph.wlColor G_b.graph G_b.features P) dict) :
    sumGraphEmbed model Gₐ = sumGraphEmbed model G_b ∧
      avgGraphEmbed model Gₐ = avgGraphEmbed model G_b := by
  simp only [sumGraphEmbed_def, avgGraphEmbed_def, GNNGraphModel.finalNodeEmbed_def,
    GNNGraphModel.nodeEmbedAt_def]
  exact graph_embedding_eq_of_wl_feature_eq model.mpnn Gₐ G_b dict hcovₐ hcov_b heq

/-- Faithful proof of Corollary 1 following the paper's
color-to-embedding bijection `ν` argument for any node-embedding functions `fₐ, f_b` satisfying
`fₐ u = f_b v ↔ c^(P)(u) = c^(P)(v)` and equal covering 1-WL color-count feature vectors
`l_{G_a} = l_{G_b}`: the induced node-embedding multisets `ℋ_{G_a}` and `ℋ_{G_b}` are equal, and
hence both `sumReadout` and `avgReadout` coincide. -/
theorem gnn_wl_sum_avg_readout_eq {d P s : ℕ}
    (Gₐ G_b : AttributedGraph d)
    {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fₐ : Gₐ.V → E) (f_b : G_b.V → E)
    (hequiv :
      ∀ (u : Gₐ.V) (v : G_b.V),
        fₐ u = f_b v ↔
          SimpleGraph.wlColor Gₐ.graph Gₐ.features P u =
            SimpleGraph.wlColor G_b.graph G_b.features P v)
    [DecidableEq (SimpleGraph.WLColorAt (Fin d → ℝ) P)]
    (dict : Fin s → SimpleGraph.WLColorAt (Fin d → ℝ) P)
    (hcovₐ : ∀ u : Gₐ.V, SimpleGraph.wlColor Gₐ.graph Gₐ.features P u ∈ Set.range dict)
    (hcov_b : ∀ v : G_b.V, SimpleGraph.wlColor G_b.graph G_b.features P v ∈ Set.range dict)
    (heq :
      SimpleGraph.colorFeatureVec (SimpleGraph.wlColor Gₐ.graph Gₐ.features P) dict =
        SimpleGraph.colorFeatureVec (SimpleGraph.wlColor G_b.graph G_b.features P) dict) :
    Finset.univ.val.map fₐ = Finset.univ.val.map f_b ∧
      sumReadout fₐ = sumReadout f_b ∧
      avgReadout fₐ = avgReadout f_b := by
  have hms :
      Finset.univ.val.map fₐ = Finset.univ.val.map f_b :=
    multiset_map_eq_of_bij_rel (fun u v huv ↦ (hequiv u v).mpr huv)
      (SimpleGraph.multiset_map_eq_of_colorFeatureVec_eq hcovₐ hcov_b heq)
  refine ⟨hms, ?_, ?_⟩
  · rw [← multisetSumReadout_map_eq, ← multisetSumReadout_map_eq, hms]
  · rw [← multisetAvgReadout_map_eq, ← multisetAvgReadout_map_eq, hms]

end TheoreticalValidation

/-! ### 4. Joint-Satisfiability and Non-Vacuity Witnesses -/

section NonVacuityWitness

private def witnessCycle6 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b ↦ (a.val + 1) % 6 = b.val

private instance instDecidableRelWitnessCycle6 : DecidableRel witnessCycle6.Adj := by
  intro a b
  unfold witnessCycle6 SimpleGraph.fromRel
  infer_instance

private def witnessTwoTri : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun a b ↦ (a.val < 3 ∧ b.val < 3) ∨ (3 ≤ a.val ∧ 3 ≤ b.val)

private instance instDecidableRelWitnessTwoTri : DecidableRel witnessTwoTri.Adj := by
  intro a b
  unfold witnessTwoTri SimpleGraph.fromRel
  infer_instance

private lemma witnessCycle6_reachable_zero (v : Fin 6) : witnessCycle6.Reachable 0 v := by
  have h01 : witnessCycle6.Adj 0 1 := by decide
  have h12 : witnessCycle6.Adj 1 2 := by decide
  have h23 : witnessCycle6.Adj 2 3 := by decide
  have h34 : witnessCycle6.Adj 3 4 := by decide
  have h45 : witnessCycle6.Adj 4 5 := by decide
  match v with
  | ⟨0, _⟩ => exact SimpleGraph.Reachable.refl 0
  | ⟨1, _⟩ => exact h01.reachable
  | ⟨2, _⟩ => exact h01.reachable.trans h12.reachable
  | ⟨3, _⟩ => exact (h01.reachable.trans h12.reachable).trans h23.reachable
  | ⟨4, _⟩ => exact ((h01.reachable.trans h12.reachable).trans h23.reachable).trans h34.reachable
  | ⟨5, _⟩ =>
      exact (((h01.reachable.trans h12.reachable).trans h23.reachable).trans
        h34.reachable).trans h45.reachable

private lemma witnessCycle6_deg (v : Fin 6) :
    (witnessCycle6.neighborFinset v).card = 2 := by
  revert v; decide

private lemma witnessTwoTri_deg (v : Fin 6) :
    (witnessTwoTri.neighborFinset v).card = 2 := by
  revert v; decide

private lemma witness_wl1_eq (u v : Fin 6) :
    SimpleGraph.wlColor witnessCycle6 (fun _ : Fin 6 ↦ (fun _ : Fin 1 ↦ (0 : ℝ))) 1 u =
      SimpleGraph.wlColor witnessTwoTri (fun _ : Fin 6 ↦ (fun _ : Fin 1 ↦ (0 : ℝ))) 1 v := by
  rw [SimpleGraph.wlColor_succ, SimpleGraph.wlColor_succ]
  refine Prod.ext (by rw [SimpleGraph.wlColor_zero, SimpleGraph.wlColor_zero]) ?_
  have h1 :
      (witnessCycle6.neighborFinset u).val.map
          (SimpleGraph.wlColor witnessCycle6 (fun _ ↦ (fun _ : Fin 1 ↦ (0 : ℝ))) 0) =
        Multiset.replicate 2 (fun _ : Fin 1 ↦ (0 : ℝ)) := by
    refine Multiset.eq_replicate.mpr ⟨by simp [witnessCycle6_deg u], fun y hy ↦ ?_⟩
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hy
    rw [SimpleGraph.wlColor_zero]
  have h2 :
      (witnessTwoTri.neighborFinset v).val.map
          (SimpleGraph.wlColor witnessTwoTri (fun _ ↦ (fun _ : Fin 1 ↦ (0 : ℝ))) 0) =
        Multiset.replicate 2 (fun _ : Fin 1 ↦ (0 : ℝ)) := by
    refine Multiset.eq_replicate.mpr ⟨by simp [witnessTwoTri_deg v], fun y hy ↦ ?_⟩
    obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hy
    rw [SimpleGraph.wlColor_zero]
  rw [h1, h2]

private lemma witness_wl1_cycle6_eq (u : Fin 6) :
    SimpleGraph.wlColor witnessCycle6 (fun _ : Fin 6 ↦ (fun _ : Fin 1 ↦ (0 : ℝ))) 1 u =
      SimpleGraph.wlColor witnessCycle6 (fun _ : Fin 6 ↦ (fun _ : Fin 1 ↦ (0 : ℝ))) 1 0 :=
  (witness_wl1_eq u 0).trans (witness_wl1_eq 0 0).symm

private def pairV {d : ℕ} (Gₐ G_b : AttributedGraph d) : Bool → Type
  | true => Gₐ.V
  | false => G_b.V

private instance instFintypePairV {d : ℕ} (Gₐ G_b : AttributedGraph d) (b : Bool) :
    Fintype (pairV Gₐ G_b b) :=
  match b with
  | true => Gₐ.fintypeV
  | false => G_b.fintypeV

private def pairGraph {d : ℕ} (Gₐ G_b : AttributedGraph d) :
    ∀ b : Bool, SimpleGraph (pairV Gₐ G_b b)
  | true => Gₐ.graph
  | false => G_b.graph

private instance instDecidableRelPairGraph {d : ℕ} (Gₐ G_b : AttributedGraph d) (b : Bool) :
    DecidableRel (pairGraph Gₐ G_b b).Adj :=
  match b with
  | true => Gₐ.decidableAdj
  | false => G_b.decidableAdj

private def pairFeatures {d : ℕ} (Gₐ G_b : AttributedGraph d) :
    ∀ b : Bool, pairV Gₐ G_b b → (Fin d → ℝ)
  | true => Gₐ.features
  | false => G_b.features

/-- Non-vacuity and joint-satisfiability witness: for the non-isomorphic 2-regular 6-vertex
graphs `C₆` and `K₃ ⊔ K₃`, there exist a 1-WL-equivalent 2D MPNN (`b = 2 ≥ 1`) and a singleton
dictionary covering all 1-round 1-WL colors such that `l_{G_a} = l_{G_b}`, so both `sumReadout`
and `avgReadout` produce identical graph-level embeddings on non-isomorphic graphs. -/
theorem attributedGraph_wl_joint_witness :
    ∃ (Gₐ G_b : AttributedGraph 1)
      (net : MPNN (gnnLayerDim 1 2) (fun _ ↦ 2))
      (dict : Fin 1 → SimpleGraph.WLColorAt (Fin 1 → ℝ) 1),
      IsEmpty (Gₐ.graph ≃g G_b.graph) ∧
        (∀ p : ℕ,
          (∀ u v : Gₐ.V, net.nodeEmbed Gₐ.graph Gₐ.features p u =
            net.nodeEmbed Gₐ.graph Gₐ.features p v ↔
              SimpleGraph.wlColor Gₐ.graph Gₐ.features p u =
                SimpleGraph.wlColor Gₐ.graph Gₐ.features p v) ∧
          (∀ u v : G_b.V, net.nodeEmbed G_b.graph G_b.features p u =
            net.nodeEmbed G_b.graph G_b.features p v ↔
              SimpleGraph.wlColor G_b.graph G_b.features p u =
                SimpleGraph.wlColor G_b.graph G_b.features p v) ∧
          (∀ (u : Gₐ.V) (v : G_b.V), net.nodeEmbed Gₐ.graph Gₐ.features p u =
            net.nodeEmbed G_b.graph G_b.features p v ↔
              SimpleGraph.wlColor Gₐ.graph Gₐ.features p u =
                SimpleGraph.wlColor G_b.graph G_b.features p v)) ∧
        (∀ u : Gₐ.V, SimpleGraph.wlColor Gₐ.graph Gₐ.features 1 u ∈ Set.range dict) ∧
        (∀ v : G_b.V, SimpleGraph.wlColor G_b.graph G_b.features 1 v ∈ Set.range dict) ∧
        SimpleGraph.colorFeatureVec (SimpleGraph.wlColor Gₐ.graph Gₐ.features 1) dict =
          SimpleGraph.colorFeatureVec (SimpleGraph.wlColor G_b.graph G_b.features 1) dict ∧
        sumReadout (net.nodeEmbed Gₐ.graph Gₐ.features 1) =
          sumReadout (net.nodeEmbed G_b.graph G_b.features 1) ∧
        avgReadout (net.nodeEmbed Gₐ.graph Gₐ.features 1) =
          avgReadout (net.nodeEmbed G_b.graph G_b.features 1) := by
  classical
  let feat : Fin 6 → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let Gₐ : AttributedGraph 1 := ⟨Fin 6, inferInstance, inferInstance, inferInstance,
    witnessCycle6, instDecidableRelWitnessCycle6, feat⟩
  let G_b : AttributedGraph 1 := ⟨Fin 6, inferInstance, inferInstance, inferInstance,
    witnessTwoTri, instDecidableRelWitnessTwoTri, feat⟩
  obtain ⟨net, hwl⟩ := exists_mpnn_equiv_wlColor (pairGraph Gₐ G_b) (by decide : 1 ≤ 2)
    (pairFeatures Gₐ G_b)
  have hwl' := (MPNN.isWLEquivalent_iff net (pairGraph Gₐ G_b) (pairFeatures Gₐ G_b)).mp hwl
  have hwl_stmt : ∀ p : ℕ,
      (∀ u v : Gₐ.V, net.nodeEmbed Gₐ.graph Gₐ.features p u =
        net.nodeEmbed Gₐ.graph Gₐ.features p v ↔
          SimpleGraph.wlColor Gₐ.graph Gₐ.features p u =
            SimpleGraph.wlColor Gₐ.graph Gₐ.features p v) ∧
      (∀ u v : G_b.V, net.nodeEmbed G_b.graph G_b.features p u =
        net.nodeEmbed G_b.graph G_b.features p v ↔
          SimpleGraph.wlColor G_b.graph G_b.features p u =
            SimpleGraph.wlColor G_b.graph G_b.features p v) ∧
      (∀ (u : Gₐ.V) (v : G_b.V), net.nodeEmbed Gₐ.graph Gₐ.features p u =
        net.nodeEmbed G_b.graph G_b.features p v ↔
          SimpleGraph.wlColor Gₐ.graph Gₐ.features p u =
            SimpleGraph.wlColor G_b.graph G_b.features p v) := fun p ↦
    ⟨hwl' p true true, hwl' p false false, hwl' p true false⟩
  let c0 : SimpleGraph.WLColorAt (Fin 1 → ℝ) 1 :=
    SimpleGraph.wlColor Gₐ.graph Gₐ.features 1 0
  let dict : Fin 1 → SimpleGraph.WLColorAt (Fin 1 → ℝ) 1 := fun _ ↦ c0
  have hcovₐ : ∀ u : Gₐ.V, SimpleGraph.wlColor Gₐ.graph Gₐ.features 1 u ∈ Set.range dict :=
    fun u ↦ ⟨0, (witness_wl1_cycle6_eq u).symm⟩
  have hcov_b : ∀ v : G_b.V, SimpleGraph.wlColor G_b.graph G_b.features 1 v ∈ Set.range dict := by
    intro v
    refine ⟨0, ?_⟩
    change c0 = SimpleGraph.wlColor G_b.graph G_b.features 1 v
    have h1 : c0 = SimpleGraph.wlColor witnessCycle6 (fun _ _ ↦ 0) 1 0 := by congr 1
    have h2 : SimpleGraph.wlColor G_b.graph G_b.features 1 v =
        SimpleGraph.wlColor witnessTwoTri (fun _ _ ↦ 0) 1 v := by congr 1
    rw [h1, h2]
    exact witness_wl1_eq 0 v
  have hfeat_eq :
      SimpleGraph.colorFeatureVec (SimpleGraph.wlColor Gₐ.graph Gₐ.features 1) dict =
        SimpleGraph.colorFeatureVec (SimpleGraph.wlColor G_b.graph G_b.features 1) dict := by
    ext l
    simp only [SimpleGraph.colorFeatureVec_apply, SimpleGraph.colorCount_def]
    have hfa :
        (Finset.univ.filter fun v : Gₐ.V ↦
            SimpleGraph.wlColor Gₐ.graph Gₐ.features 1 v = dict l) = Finset.univ := by
      refine Finset.filter_eq_self.mpr fun v _ ↦ ?_
      fin_cases l
      exact witness_wl1_cycle6_eq v
    have hfb :
        (Finset.univ.filter fun v : G_b.V ↦
            SimpleGraph.wlColor G_b.graph G_b.features 1 v = dict l) = Finset.univ := by
      refine Finset.filter_eq_self.mpr fun v _ ↦ ?_
      fin_cases l
      dsimp only [Gₐ, G_b, dict, c0, feat]
      exact (witness_wl1_eq 0 v).symm
    rw [hfa, hfb]
  have hnotiso : IsEmpty (Gₐ.graph ≃g G_b.graph) := by
    refine ⟨fun iso ↦ ?_⟩
    have hconn : witnessCycle6.Connected :=
      ⟨fun u v ↦ (witnessCycle6_reachable_zero u).symm.trans (witnessCycle6_reachable_zero v)⟩
    have hconn' : witnessTwoTri.Connected :=
      ⟨fun x y ↦ by
        simpa [RelIso.apply_symm_apply] using
          (hconn.preconnected (iso.symm x) (iso.symm y)).map iso.toHom⟩
    have hadj : ∀ {a b : Fin 6}, witnessTwoTri.Adj a b → (a.val < 3 ↔ b.val < 3) := by
      intro a b hab
      revert a b hab
      decide
    have hpres : ∀ {x y : Fin 6}, witnessTwoTri.Reachable x y → (x.val < 3 ↔ y.val < 3) := by
      intro x y ⟨w⟩
      induction w with
      | nil => exact Iff.rfl
      | cons h _ ih => exact (hadj h).trans ih
    have hbad : (0 : Fin 6).val < 3 ↔ (3 : Fin 6).val < 3 := hpres (hconn'.preconnected 0 3)
    exact absurd (hbad.mp (by decide)) (by decide)
  obtain ⟨hsum, havg⟩ :=
    graph_embedding_eq_of_wl_feature_eq net Gₐ G_b dict hcovₐ hcov_b hfeat_eq
  exact ⟨Gₐ, G_b, net, dict, hnotiso, hwl_stmt, hcovₐ, hcov_b, hfeat_eq, hsum, havg⟩

/-- End-to-end non-vacuity witness instantiating `GNNGraphModel` (with coupled softmax
`classLogits`/`classProb`/`predict`/`subgraphProb`) and `GNNDataset` on a 2-class, 3-graph
attributed dataset (`k = 2`, `L = 1`, `budget = 1`, `emSteps = 1`), executing GMM EM + cluster
assignment + Phase 1 `k`NN selection + Phase 2 prototype discovery, and verifying distinct
selected indices `[0, 1]`, class-prediction/GMM invariants, and prototype connectedness. -/
theorem page_pipeline_nonvacuity_witness :
    ∃ (model : GNNGraphModel 1 2 1 2) (data : GNNDataset 1 2)
      (init : GMMParams (Fin model.graphDim) 1)
      (hk_cluster : ∀ l : Fin 1, 2 ≤ (gmmClusterMemberIndices (by decide : 0 < 1) model data 0
        (phase1GMMParams model data 0 1 init) l).length),
      data.size = 3 ∧
        phase1SelectedIndex (by decide : 0 < 1) model data 0 1 init hk_cluster 0 0 ≠
          phase1SelectedIndex (by decide : 0 < 1) model data 0 1 init hk_cluster 0 1 ∧
        (∀ i : Fin 2,
          phase1SelectedIndex (by decide : 0 < 1) model data 0 1 init hk_cluster 0 i ∈
            pageClusterPhase1 (by decide : 0 < 1) model data 0 1 init 0 2) ∧
        (pageExplainClass (by decide : 0 < 1) (by decide : 0 < 2) (by decide : 0 < 1)
          model data 0 1 init hk_cluster (1 / 2) 2 4 0).2.Connected := by
  classical
  let feat0 : Fin 6 → (Fin 1 → ℝ) := fun _ _ ↦ 0
  let feat1 : Fin 6 → (Fin 1 → ℝ) := fun _ _ ↦ 1
  let G0 : AttributedGraph 1 := ⟨Fin 6, inferInstance, inferInstance, inferInstance,
    witnessCycle6, instDecidableRelWitnessCycle6, feat0⟩
  let G1 : AttributedGraph 1 := ⟨Fin 6, inferInstance, inferInstance, inferInstance,
    witnessTwoTri, instDecidableRelWitnessTwoTri, feat0⟩
  let G2 : AttributedGraph 1 := ⟨Fin 6, inferInstance, inferInstance, inferInstance,
    witnessCycle6, instDecidableRelWitnessCycle6, feat1⟩
  let data : GNNDataset 1 2 :=
    { size := 3
      graphs := ![G0, G1, G2]
      labels := ![0, 0, 1] }
  let mpnn : MPNN (gnnLayerDim 1 2) (fun _ ↦ 2) :=
    { msgFn := fun p u w _ ↦ match p with
        | 0 => u 0 + w 0
        | _ + 1 => u 0 + w 0
      updateFn := fun _ _ agg _ ↦ agg 0 }
  let model : GNNGraphModel 1 2 1 2 :=
    { posClasses := by decide
      mpnn := mpnn
      graphDim := 1
      readout := fun emb ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ∑ v, emb v 0)
      classLogits := fun h c ↦ if c = 0 then (if h.ofLp 0 = 0 then 1 else 0) else
        (if h.ofLp 0 = 0 then 0 else 1) }
  let init : GMMParams (Fin 1) 1 :=
    { weights := fun _ ↦ 1
      means := fun _ ↦ 0
      covs := fun _ ↦ 1 }
  have hemb0_node : ∀ v : Fin 6,
      mpnn.nodeEmbed witnessCycle6 feat0 1 v 0 = 0 := fun v ↦ by
    rw [MPNN.nodeEmbed_succ]
    simp [mpnn, feat0]
  have hemb1_node : ∀ v : Fin 6,
      mpnn.nodeEmbed witnessTwoTri feat0 1 v 0 = 0 := fun v ↦ by
    rw [MPNN.nodeEmbed_succ]
    simp [mpnn, feat0]
  have hemb2_node : ∀ v : Fin 6,
      mpnn.nodeEmbed witnessCycle6 feat1 1 v 0 = 4 := fun v ↦ by
    rw [MPNN.nodeEmbed_succ]
    simp [mpnn, feat1, witnessCycle6_deg v]
    norm_num
  have hge0 : model.graphEmbed (data.graphs 0) = 0 := by
    ext j
    fin_cases j
    change ∑ v : Fin 6, mpnn.nodeEmbed witnessCycle6 feat0 1 v 0 = 0
    simp [hemb0_node]
  have hge1 : model.graphEmbed (data.graphs 1) = 0 := by
    ext j
    fin_cases j
    change ∑ v : Fin 6, mpnn.nodeEmbed witnessTwoTri feat0 1 v 0 = 0
    simp [hemb1_node]
  have hge2 : (model.graphEmbed (data.graphs 2)).ofLp 0 = 24 := by
    change ∑ v : Fin 6, mpnn.nodeEmbed witnessCycle6 feat1 1 v 0 = 24
    simp [hemb2_node]
    norm_num
  have hpred0 : model.predict (data.graphs 0) = 0 := by
    have hlt : model.classProb (data.graphs 0) 1 < model.classProb (data.graphs 0) 0 := by
      rw [GNNGraphModel.classProb_def, GNNGraphModel.classProb_def,
        Finset.softmax_apply, Finset.softmax_apply]
      refine div_lt_div_of_pos_right ?_ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, by simp⟩)
      exact Real.exp_lt_exp.mpr (by simp [model, hge0])
    have hle := model.predict_max (data.graphs 0) 0
    have h01 : model.predict (data.graphs 0) = 0 ∨ model.predict (data.graphs 0) = 1 := by
      omega
    rcases h01 with h | h
    · exact h
    · exfalso; exact absurd hle (not_le_of_gt (h ▸ hlt))
  have hpred1 : model.predict (data.graphs 1) = 0 := by
    have hlt : model.classProb (data.graphs 1) 1 < model.classProb (data.graphs 1) 0 := by
      rw [GNNGraphModel.classProb_def, GNNGraphModel.classProb_def,
        Finset.softmax_apply, Finset.softmax_apply]
      refine div_lt_div_of_pos_right ?_ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, by simp⟩)
      exact Real.exp_lt_exp.mpr (by simp [model, hge1])
    have hle := model.predict_max (data.graphs 1) 0
    have h01 : model.predict (data.graphs 1) = 0 ∨ model.predict (data.graphs 1) = 1 := by
      omega
    rcases h01 with h | h
    · exact h
    · exfalso; exact absurd hle (not_le_of_gt (h ▸ hlt))
  have hpred2 : model.predict (data.graphs 2) = 1 := by
    have hlt : model.classProb (data.graphs 2) 0 < model.classProb (data.graphs 2) 1 := by
      rw [GNNGraphModel.classProb_def, GNNGraphModel.classProb_def,
        Finset.softmax_apply, Finset.softmax_apply]
      refine div_lt_div_of_pos_right ?_ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨0, by simp⟩)
      have hne2 : (model.graphEmbed (data.graphs 2)).ofLp 0 ≠ 0 := by rw [hge2]; norm_num
      exact Real.exp_lt_exp.mpr (by simp [model, hne2])
    have hle := model.predict_max (data.graphs 2) 1
    have h01 : model.predict (data.graphs 2) = 0 ∨ model.predict (data.graphs 2) = 1 := by
      omega
    rcases h01 with h | h
    · exfalso; exact absurd hle (not_le_of_gt (h ▸ hlt))
    · exact h
  have hcands : classPredictedIndices model data 0 = [0, 1] := by
    rw [classPredictedIndices]
    have hfr : List.finRange data.size = [0, 1, 2] := by decide
    rw [hfr]
    simp [hpred0, hpred1, hpred2]
  have hclus (l : Fin 1) :
      gmmClusterMemberIndices (by decide : 0 < 1) model data 0
        (phase1GMMParams model data 0 1 init) l = [0, 1] := by
    rw [gmmClusterMemberIndices, hcands]
    simp [Fin.eq_zero]
  have hk_cluster : ∀ l : Fin 1, 2 ≤ (gmmClusterMemberIndices (by decide : 0 < 1) model data 0
      (phase1GMMParams model data 0 1 init) l).length := fun l ↦ by
    rw [hclus l]; simp
  have hperm :
      (pageClusterPhase1 (by decide : 0 < 1) model data 0 1 init 0 2).Perm [0, 1] := by
    unfold pageClusterPhase1
    dsimp only
    rw [hclus 0]
    exact selectKNNClosest_perm _ _ _ (by simp)
  have hnodup : (pageClusterPhase1 (by decide : 0 < 1) model data 0 1 init 0 2).Nodup :=
    hperm.nodup_iff.mpr (by decide)
  have hne :
      phase1SelectedIndex (by decide : 0 < 1) model data 0 1 init hk_cluster 0 0 ≠
        phase1SelectedIndex (by decide : 0 < 1) model data 0 1 init hk_cluster 0 1 := by
    unfold phase1SelectedIndex
    intro heq
    have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
    simp at hidx
  refine ⟨model, data, init, hk_cluster, rfl, hne, ?_, ?_⟩
  · intro i
    exact (mem_phase1SelectedIndex_spec (by decide : 0 < 1) model data 0 1 init hk_cluster 0 i).1
  · exact (pageExplainClass_connected (by decide : 0 < 1) (by decide : 0 < 2)
      (by decide : 0 < 1) model data 0 1 init hk_cluster (1 / 2) 2 4 0).1

end NonVacuityWitness

end Papers.arxiv_2210_17159
