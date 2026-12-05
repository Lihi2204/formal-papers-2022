module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Shakiba, "Online Correlation Clustering
   for Dynamic Complete Signed Graphs", arXiv:2211.07000, https://arxiv.org/abs/2211.07000.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07000.Defs
public import Papers.arxiv_2211_07000.EdgeFlipAnalysis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sparsified Graph Locality, Cluster Maintenance, and Case-2 Refutations

This module formalizes Section 3.2 of Ali Shakiba, "Online Correlation Clustering for
Dynamic Complete Signed Graphs" (`arXiv:2211.07000`, `main.tex:439-495`):

- **Sound Theorem**: Lemma `lem:flip:sign:change:sparsified:graph` (`main.tex:463-472`),
  proving that for every vertex $w \notin S = N_{G^+_{t-1}}(u) \cup N_{G^+_{t-1}}(v) \cup \{u, v\}$,
  the presence of an edge $\{x, w\}$ in $\widetilde{G^+}$ can change under `FlipSign(e)` only
  when $w$ is $\varepsilon$-light in $G^+_{t-1}$, $x \in S$, and $w, x$ are in
  $\varepsilon$-agreement; together with a corrected 2-hop pruning lemma
  `lem_flip_sign_prune_two_hop`.
- **Case-2 Refutation #1 (`lem:flip:sign:prune:state:space`, `main.tex:474-477`)**:
  A concrete 12-vertex graph (`counterexampleGraph : SimpleGraph (Fin 12)`) at
  $\varepsilon = 9/20$ proving that a cluster $C = \{2\} \in \mathcal{C}_{t-1}$ satisfying
  $C \subseteq V \setminus S$ need NOT remain in $\mathcal{C}_t$ after `FlipSign({0, 1})`,
  because vertex $3 \in S$ transitions from $\varepsilon$-light to $\varepsilon$-heavy and
  activates the sparsified edge $\{2, 3\}$.
- **Case-2 Refutation #2 (`MaintainClusteringAfterFlipSign` and
  `thm:cluster:maintain:flip:sign`, `main.tex:479-494`)**:
  A faithful formalization of `MaintainClusteringAfterFlipSign` (cluster marks
  `Unprocessed < CopyCandidate < MergeCandidate < SplitCandidate`, Step 2 copying of
  $C \subseteq V \setminus S$, and Step 3 / split-residual graph removing only edges with
  both endpoints in $S$), together with public `0-sorry` disproofs in BOTH edge-flip
  directions (`-` to `+` and `+` to `-`) showing its output differs from `Baseline`.
- **Definition 3 (`def:eps:critical`) witnesses**: concrete 4-vertex witnesses showing an
  $\varepsilon$-critical edge that is not a cut edge of $G^+$ and an $\varepsilon$-critical
  vertex that is not a cut vertex of $G^+$.

## Main definitions

- `ClusterMark`, `clusterMarkAfterFlipSign`, `splitResidualGraph`, `maintainClusterGraph`,
  `maintainClusteringAfterFlipSign`: faithful formalization of Section 3.2's
  `MaintainClusteringAfterFlipSign` procedure (`main.tex:479-489`).
- `counterexampleGraph`: 12-vertex finite graph on `Fin 12` refuting
  `lem:flip:sign:prune:state:space` and `thm:cluster:maintain:flip:sign` at $\varepsilon = 9/20$.

## Main results

- `lem_flip_sign_change_sparsified_graph`, `lem_flip_sign_change_sparsified_graph_unchanged`:
  Lemma `lem:flip:sign:change:sparsified:graph` (`main.tex:463-472`).
- `lem_flip_sign_prune_two_hop`: sound 2-hop cluster-invariance condition.
- `counterexample_standing_hypotheses`: public standing-hypothesis non-vacuity witness.
- `disproof_lem_flip_sign_prune_state_space`, `not_lem_flip_sign_prune_state_space`:
  Case-2 disproof of Lemma `lem:flip:sign:prune:state:space` (`main.tex:474-477`).
- `disproof_thm_cluster_maintain_flip_sign_neg_to_pos`,
  `disproof_thm_cluster_maintain_flip_sign_pos_to_neg`,
  `disproof_thm_cluster_maintain_flip_sign`:
  Case-2 disproofs of Theorem `thm:cluster:maintain:flip:sign` (`main.tex:491-494`).
- `lem_flip_sign_change_sparsified_graph_sharp`: sharpness of the exception clause in
  `lem:flip:sign:change:sparsified:graph`.
- `exists_epsCriticalEdge_not_cutEdge`, `exists_epsCriticalVertex_not_cutVertex`:
  witnesses for Definition 3 (`def:eps:critical`).

## References

- Ali Shakiba, "Online Correlation Clustering for Dynamic Complete Signed Graphs",
  `arXiv:2211.07000` (2022), Section 3.2.
-/

public section

namespace Papers.arxiv_2211_07000

section WalkHelpers

variable {V : Type*}

private theorem walk_transfer_on_comp {G₁ G₂ : SimpleGraph V} {v₀ : V}
    (hedge : ∀ w, G₁.Reachable v₀ w → ∀ x, G₁.Adj w x → G₂.Adj w x)
    {a b : V} (ha : G₁.Reachable v₀ a) (p : G₁.Walk a b) : G₂.Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy pyz ih =>
    have hxy2 : G₂.Adj x y := hedge x ha y hxy
    have hy : G₁.Reachable v₀ y := ha.trans (SimpleGraph.Adj.reachable hxy)
    exact (SimpleGraph.Adj.reachable hxy2).trans (ih hy)

private theorem walk_transfer_back_on_comp {G₁ G₂ : SimpleGraph V} {v₀ : V}
    (hedge : ∀ w, G₁.Reachable v₀ w → ∀ x, G₂.Adj w x → G₁.Adj w x)
    {a b : V} (ha : G₁.Reachable v₀ a) (p : G₂.Walk a b) : G₁.Reachable a b := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy pyz ih =>
    have hxy1 : G₁.Adj x y := hedge x ha y hxy
    have hy : G₁.Reachable v₀ y := ha.trans (SimpleGraph.Adj.reachable hxy1)
    exact (SimpleGraph.Adj.reachable hxy1).trans (ih hy)

end WalkHelpers

section SparsifiedLocality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lemma `lem:flip:sign:change:sparsified:graph` (`main.tex:463-472`): for any vertex
$w \notin S = N_{G^+}(u) \cup N_{G^+}(v) \cup \{u, v\}$ and any vertex $x \in V$, if the
presence of $\{x, w\}$ in the sparsified graph $\widetilde{G^+}$ changes under `flipEdge G u v`,
then $w$ is $\varepsilon$-light in $G^+$, $x \in S$, and $w, x$ are in $\varepsilon$-agreement
in $G^+$. -/
public theorem lem_flip_sign_change_sparsified_graph (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v w x : V} (hw : w ∉ affectedSet G u v)
    (hchg : ¬ ((sparsifiedGraph G ε).Adj x w ↔
      (sparsifiedGraph (flipEdge G u v) ε).Adj x w)) :
    IsEpsLight G ε w ∧ x ∈ affectedSet G u v ∧ IsEpsAgreement G ε w x := by
  have hw_mem := hw
  rw [mem_affectedSet] at hw_mem
  push Not at hw_mem
  obtain ⟨hnu, hnv, hwu, hwv⟩ := hw_mem
  have hlight_w : IsEpsLight G ε w ↔ IsEpsLight (flipEdge G u v) ε w :=
    thm_lightness_edge_flip_iff G hw
  have hxu : x ≠ u := by
    rintro rfl
    have h1 : ¬ (sparsifiedGraph G ε).Adj x w := fun h => hnu (sparsifiedGraph_le G ε h)
    have hne : s(x, w) ≠ s(x, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, hwv'⟩ | ⟨_, hwx⟩
      · exact hwv hwv'
      · exact hwu hwx
    have h2 : ¬ (sparsifiedGraph (flipEdge G x v) ε).Adj x w := by
      intro h
      exact hnu ((flipEdge_adj_of_ne G hne).mp (sparsifiedGraph_le (flipEdge G x v) ε h))
    exact hchg ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hxv : x ≠ v := by
    rintro rfl
    have h1 : ¬ (sparsifiedGraph G ε).Adj x w := fun h => hnv (sparsifiedGraph_le G ε h)
    have hne : s(x, w) ≠ s(u, x) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨hxu', _⟩ | ⟨_, hwu'⟩
      · exact hxu hxu'
      · exact hwu hwu'
    have h2 : ¬ (sparsifiedGraph (flipEdge G u x) ε).Adj x w := by
      intro h
      exact hnv ((flipEdge_adj_of_ne G hne).mp (sparsifiedGraph_le (flipEdge G u x) ε h))
    exact hchg ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hagree : IsEpsAgreement (flipEdge G u v) ε x w ↔ IsEpsAgreement G ε x w :=
    isEpsAgreement_flipEdge_of_disjoint G hxu hxv hwu hwv
  have hagree_xw : IsEpsAgreement G ε x w := by
    by_contra hna
    apply hchg
    simp only [sparsifiedGraph_adj, hagree, hna, false_and]
  have hlight_w_true : IsEpsLight G ε w := by
    by_contra hnlw
    apply hchg
    simp only [sparsifiedGraph_adj, hagree, ← hlight_w, hnlw, and_false, not_false_eq_true]
  have hx_mem : x ∈ affectedSet G u v := by
    by_contra hxnot
    have hlight_x : IsEpsLight G ε x ↔ IsEpsLight (flipEdge G u v) ε x :=
      thm_lightness_edge_flip_iff G hxnot
    apply hchg
    simp only [sparsifiedGraph_adj, hagree, hlight_x, hlight_w]
  exact ⟨hlight_w_true, hx_mem, isEpsAgreement_symm hagree_xw⟩

/-- Contrapositive form of Lemma `lem:flip:sign:change:sparsified:graph`: outside the exception
case, the presence of $\{x, w\}$ in $\widetilde{G^+}$ does not change. -/
public theorem lem_flip_sign_change_sparsified_graph_unchanged (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} {u v w x : V} (hw : w ∉ affectedSet G u v)
    (hno : ¬ (IsEpsLight G ε w ∧ x ∈ affectedSet G u v ∧ IsEpsAgreement G ε w x)) :
    (sparsifiedGraph G ε).Adj x w ↔ (sparsifiedGraph (flipEdge G u v) ε).Adj x w := by
  by_contra hchg
  exact hno (lem_flip_sign_change_sparsified_graph G hw hchg)

/-- Sound 2-hop cluster-invariance theorem explaining what additional hypothesis repairs
`lem:flip:sign:prune:state:space`: if a cluster $C \in \mathcal{C}_{t-1}$ satisfies
$C \subseteq V \setminus S$ and no vertex $w \in C$ is an $\varepsilon$-light vertex in
$\varepsilon$-agreement with any $x \in S$, then $C \in \mathcal{C}_t$. -/
public theorem lem_flip_sign_prune_two_hop (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} {u v : V} {C : Set V}
    (hC : C ∈ offlineClustering G ε)
    (hdisj : ∀ w ∈ C, w ∉ affectedSet G u v)
    (hno_boundary : ∀ w ∈ C, ∀ x ∈ affectedSet G u v,
      ¬ (IsEpsLight G ε w ∧ IsEpsAgreement G ε w x)) :
    C ∈ offlineClustering (flipEdge G u v) ε := by
  rw [mem_offlineClustering_iff] at hC ⊢
  obtain ⟨v₀, rfl⟩ := hC
  have hedge_eq : ∀ w, (sparsifiedGraph G ε).Reachable v₀ w → ∀ x,
      (sparsifiedGraph G ε).Adj w x ↔ (sparsifiedGraph (flipEdge G u v) ε).Adj w x := by
    intro w hw x
    have hw_notS : w ∉ affectedSet G u v := hdisj w hw
    have hno : ¬ (IsEpsLight G ε w ∧ x ∈ affectedSet G u v ∧ IsEpsAgreement G ε w x) := by
      rintro ⟨hl, hxS, ha⟩
      exact hno_boundary w hw x hxS ⟨hl, ha⟩
    have h := lem_flip_sign_change_sparsified_graph_unchanged G hw_notS hno
    exact ⟨fun h1 => (h.mp h1.symm).symm, fun h2 => (h.mpr h2.symm).symm⟩
  refine ⟨v₀, ?_⟩
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p⟩
    exact walk_transfer_on_comp (fun w hw x h1 => (hedge_eq w hw x).mp h1)
      (SimpleGraph.Reachable.refl v₀) p
  · rintro ⟨p⟩
    exact walk_transfer_back_on_comp (fun w hw x h2 => (hedge_eq w hw x).mpr h2)
      (SimpleGraph.Reachable.refl v₀) p

end SparsifiedLocality

section MaintainClusteringDefinition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cluster status marks in `MaintainClusteringAfterFlipSign` (`main.tex:480`), ordered
`unprocessed < copyCandidate < mergeCandidate < splitCandidate`. -/
public inductive ClusterMark where
  | unprocessed
  | copyCandidate
  | mergeCandidate
  | splitCandidate
  deriving DecidableEq, Repr

/-- Rank of a `ClusterMark` in the priority ordering (`1..4` in `main.tex:480`). -/
@[expose]
public def ClusterMark.rank : ClusterMark → ℕ
  | .unprocessed => 0
  | .copyCandidate => 1
  | .mergeCandidate => 2
  | .splitCandidate => 3

/-- Priority-monotone mark update: applies `m₂` only when its rank exceeds `m₁`. -/
@[expose]
public def ClusterMark.join (m₁ m₂ : ClusterMark) : ClusterMark :=
  if m₁.rank < m₂.rank then m₂ else m₁

/-- Reachability within the post-flip induced sparsified subgraph $\widetilde{G^+_t}[S]$
(`D^w = D^{w'}` in `main.tex:480-485`). -/
public def samePostFlipSComponent (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) (w w' : V) : Prop :=
  ∃ (hw : w ∈ affectedSet G u v) (hw' : w' ∈ affectedSet G u v),
    ((sparsifiedGraph (flipEdge G u v) ε).induce
      {x : V | x ∈ affectedSet G u v}).Reachable ⟨w, hw⟩ ⟨w', hw'⟩

/-- Final cluster mark assigned to a cluster $C \in \mathcal{C}_{t-1}$ by Steps 1–3 of
`MaintainClusteringAfterFlipSign` (`main.tex:482-485`). -/
public noncomputable def clusterMarkAfterFlipSign (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) (C : Set V) : ClusterMark := by
  classical
  exact
    if ∀ w ∈ C, w ∉ affectedSet G u v then
      .copyCandidate
    else if ∃ w ∈ C, ∃ w' ∈ C, w ∈ affectedSet G u v ∧ w' ∈ affectedSet G u v ∧
        ¬ samePostFlipSComponent G ε u v w w' then
      .splitCandidate
    else if ∃ w ∈ C, ∃ w' ∉ C, samePostFlipSComponent G ε u v w w' then
      .mergeCandidate
    else
      .copyCandidate

public theorem clusterMarkAfterFlipSign_of_disjoint (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) {C : Set V} (hdisj : ∀ w ∈ C, w ∉ affectedSet G u v) :
    clusterMarkAfterFlipSign G ε u v C = .copyCandidate := by
  classical
  unfold clusterMarkAfterFlipSign
  exact ite_eq_left_of_eq_true _ _ (eq_true hdisj)

public theorem clusterMarkAfterFlipSign_ne_unprocessed (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) (C : Set V) :
    clusterMarkAfterFlipSign G ε u v C ≠ .unprocessed := by
  classical
  unfold clusterMarkAfterFlipSign
  split_ifs <;> decide

/-- The modified subgraph of $\widetilde{G^+_{t-1}}$ used when processing a `SplitCandidate`
cluster (`main.tex:487`), obtained by removing ONLY edges with BOTH endpoints in $S$. -/
public def splitResidualGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) : SimpleGraph V where
  Adj a b := (sparsifiedGraph G ε).Adj a b ∧ ¬ (a ∈ affectedSet G u v ∧ b ∈ affectedSet G u v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨hb, ha⟩ => h.2 ⟨ha, hb⟩⟩⟩
  loopless := ⟨fun a h => (sparsifiedGraph G ε).loopless.irrefl a h.1⟩

public theorem splitResidualGraph_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v a b : V) :
    (splitResidualGraph G ε u v).Adj a b ↔
      (sparsifiedGraph G ε).Adj a b ∧ ¬ (a ∈ affectedSet G u v ∧ b ∈ affectedSet G u v) :=
  Iff.rfl

/-- The effective connectivity graph whose connected components are the clusters emitted by
`MaintainClusteringAfterFlipSign` (`main.tex:480-489`):
- within any non-`SplitCandidate` cluster $C \in \mathcal{C}_{t-1}$, all edges of
  $\widetilde{G^+_{t-1}}[C]$ are preserved;
- within any `SplitCandidate` cluster $C \in \mathcal{C}_{t-1}$, all edges of
  `splitResidualGraph` (i.e., edges of $\widetilde{G^+_{t-1}}[C]$ NOT having both endpoints
  in $S$) are preserved;
- every pair $(w, w') \in S \times S$ from distinct clusters in $\mathcal{C}_{t-1}$ with
  $D^w = D^{w'}$ in $\widetilde{G^+_t}[S]$ merges their cluster groups. -/
public def maintainClusterGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) : SimpleGraph V where
  Adj a b :=
    a ≠ b ∧
    ((splitResidualGraph G ε u v).Adj a b ∨
     ((sparsifiedGraph G ε).Adj a b ∧
       clusterMarkAfterFlipSign G ε u v {x | (sparsifiedGraph G ε).Reachable a x} ≠
         .splitCandidate) ∨
     (samePostFlipSComponent G ε u v a b ∧ ¬ (sparsifiedGraph G ε).Reachable a b))
  symm := ⟨fun a b ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with hres | ⟨hadj, hmark⟩ | ⟨hsame, hnr⟩
    · exact Or.inl hres.symm
    · refine Or.inr (Or.inl ⟨hadj.symm, ?_⟩)
      have hset : {x | (sparsifiedGraph G ε).Reachable b x} =
          {x | (sparsifiedGraph G ε).Reachable a x} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => (SimpleGraph.Adj.reachable hadj).trans h,
          fun h => (SimpleGraph.Adj.reachable hadj.symm).trans h⟩
      rw [hset]
      exact hmark
    · obtain ⟨haS, hbS, hreach⟩ := hsame
      exact Or.inr (Or.inr ⟨⟨hbS, haS, hreach.symm⟩, fun h => hnr h.symm⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The output clustering $\mathcal{C}'_t$ produced by `MaintainClusteringAfterFlipSign`
(`main.tex:479-489`). -/
public def maintainClusteringAfterFlipSign (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) : Set (Set V) :=
  Set.range (fun c : (maintainClusterGraph G ε u v).ConnectedComponent => c.supp)

public theorem mem_maintainClusteringAfterFlipSign_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (ε : ℝ) (u v : V) (C : Set V) :
    C ∈ maintainClusteringAfterFlipSign G ε u v ↔
      ∃ x : V, C = {y : V | (maintainClusterGraph G ε u v).Reachable x y} := by
  unfold maintainClusteringAfterFlipSign
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx⟩ := c.exists_rep
    refine ⟨x, ?_⟩
    rw [← hx]
    ext y
    change y ∈ ((maintainClusterGraph G ε u v).connectedComponentMk x).supp ↔
      (maintainClusterGraph G ε u v).Reachable x y
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨(maintainClusterGraph G ε u v).connectedComponentMk x, ?_⟩
    ext y
    change y ∈ ((maintainClusterGraph G ε u v).connectedComponentMk x).supp ↔
      (maintainClusterGraph G ε u v).Reachable x y
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Step 2 faithfulness of `MaintainClusteringAfterFlipSign`: every cluster
$C \in \mathcal{C}_{t-1}$ disjoint from $S$ is marked `CopyCandidate` and emitted verbatim
in the output clustering $\mathcal{C}'_t$. -/
public theorem mem_maintainClusteringAfterFlipSign_of_disjoint (G : SimpleGraph V)
    [DecidableRel G.Adj] (ε : ℝ) (u v : V) {C : Set V}
    (hC : C ∈ offlineClustering G ε) (hdisj : ∀ w ∈ C, w ∉ affectedSet G u v) :
    C ∈ maintainClusteringAfterFlipSign G ε u v := by
  rw [mem_offlineClustering_iff] at hC
  rw [mem_maintainClusteringAfterFlipSign_iff]
  obtain ⟨v₀, rfl⟩ := hC
  refine ⟨v₀, ?_⟩
  have hfwd : ∀ w, (sparsifiedGraph G ε).Reachable v₀ w → ∀ x,
      (sparsifiedGraph G ε).Adj w x → (maintainClusterGraph G ε u v).Adj w x := by
    intro w hw x hadj
    refine ⟨hadj.ne, Or.inl ⟨hadj, fun ⟨hwS, _⟩ => hdisj w hw hwS⟩⟩
  have hbwd : ∀ w, (sparsifiedGraph G ε).Reachable v₀ w → ∀ x,
      (maintainClusterGraph G ε u v).Adj w x → (sparsifiedGraph G ε).Adj w x := by
    intro w hw x ⟨_, h⟩
    rcases h with hres | ⟨hadj, _⟩ | ⟨⟨hwS, _, _⟩, _⟩
    · exact hres.1
    · exact hadj
    · exact absurd hwS (hdisj w hw)
  ext z
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p⟩
    exact walk_transfer_on_comp hfwd (SimpleGraph.Reachable.refl v₀) p
  · rintro ⟨p⟩
    exact walk_transfer_back_on_comp hbwd (SimpleGraph.Reachable.refl v₀) p

/-- Split-step faithfulness of `MaintainClusteringAfterFlipSign`: any edge $\{x, w\}$ of
$\widetilde{G^+_{t-1}}$ with $w \notin S$ is never deleted by the split-residual step, so
$x$ and $w$ remain in the same output cluster of `MaintainClusteringAfterFlipSign`. -/
public theorem same_cluster_maintainClusteringAfterFlipSign_of_boundary_edge
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (u v : V) {x w : V}
    (hadj : (sparsifiedGraph G ε).Adj x w) (hw : w ∉ affectedSet G u v) :
    (maintainClusterGraph G ε u v).Reachable x w := by
  apply SimpleGraph.Adj.reachable
  exact ⟨hadj.ne, Or.inl ⟨hadj, fun ⟨_, hwS⟩ => hw hwS⟩⟩

end MaintainClusteringDefinition

section RationalBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem isEpsAgreement_rat_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : ℕ} (hq : 0 < q) (u v : V) :
    IsEpsAgreement G ((p : ℝ) / (q : ℝ)) u v ↔
      G.Adj u v ∧
        q * (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card <
          p * max (G.degree u) (G.degree v) := by
  rw [isEpsAgreement_iff]
  constructor
  · rintro ⟨hadj, hlt⟩
    refine ⟨hadj, ?_⟩
    rw [nonAgreement_eq] at hlt
    have hd_pos : (0 : ℝ) < ((max (G.degree u) (G.degree v) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (max_degree_pos_of_adj G hadj)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    rw [div_lt_div_iff₀ hd_pos hq_pos] at hlt
    have hlt' : ((q * (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card : ℕ) : ℝ) <
        ((p * max (G.degree u) (G.degree v) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      linarith
    exact Nat.cast_lt.mp hlt'
  · rintro ⟨hadj, hlt⟩
    refine ⟨hadj, ?_⟩
    rw [nonAgreement_eq]
    have hd_pos : (0 : ℝ) < ((max (G.degree u) (G.degree v) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (max_degree_pos_of_adj G hadj)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    rw [div_lt_div_iff₀ hd_pos hq_pos]
    have hlt' : ((q * (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card : ℕ) : ℝ) <
        ((p * max (G.degree u) (G.degree v) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    rw [Nat.cast_mul, Nat.cast_mul] at hlt'
    linarith

private def agreeCountRat (G : SimpleGraph V) [DecidableRel G.Adj] (p q : ℕ) (u : V) : ℕ :=
  ((G.neighborFinset u).filter (fun w =>
    q * (symmDiff (G.neighborFinset u) (G.neighborFinset w)).card <
      p * max (G.degree u) (G.degree w))).card

private theorem agreeCount_rat_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : ℕ} (hq : 0 < q) (u : V) :
    agreeCount G ((p : ℝ) / (q : ℝ)) u = agreeCountRat G p q u := by
  rw [agreeCount_eq_card, agreeCountRat]
  congr 1
  ext w
  rw [mem_agreeFinset, isEpsAgreement_rat_iff G hq, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset]

private theorem isEpsLight_rat_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : ℕ} (hq : 0 < q) (u : V) :
    IsEpsLight G ((p : ℝ) / (q : ℝ)) u ↔
      q * agreeCountRat G p q u < p * G.degree u := by
  rw [isEpsLight_iff, agreeCount_rat_eq G hq]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  constructor
  · intro hlt
    have h1 : (agreeCountRat G p q u : ℝ) * (q : ℝ) < (p : ℝ) * (G.degree u : ℝ) := by
      have := mul_lt_mul_of_pos_right hlt hq_pos
      rwa [mul_comm ((p : ℝ) / (q : ℝ)), mul_assoc, div_mul_cancel₀ _ (ne_of_gt hq_pos),
        mul_comm (G.degree u : ℝ)] at this
    have h2 : ((q * agreeCountRat G p q u : ℕ) : ℝ) < ((p * G.degree u : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; linarith
    exact Nat.cast_lt.mp h2
  · intro hlt
    have h2 : ((q * agreeCountRat G p q u : ℕ) : ℝ) < ((p * G.degree u : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hlt
    rw [Nat.cast_mul, Nat.cast_mul] at h2
    have h1 : (agreeCountRat G p q u : ℝ) * (q : ℝ) <
        ((p : ℝ) / (q : ℝ) * (G.degree u : ℝ)) * (q : ℝ) := by
      rw [mul_comm ((p : ℝ) / (q : ℝ)), mul_assoc, div_mul_cancel₀ _ (ne_of_gt hq_pos)]
      linarith
    exact lt_of_mul_lt_mul_right h1 (le_of_lt hq_pos)

private theorem sparsifiedGraph_adj_rat_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : ℕ} (hq : 0 < q) (u v : V) :
    (sparsifiedGraph G ((p : ℝ) / (q : ℝ))).Adj u v ↔
      (G.Adj u v ∧
        q * (symmDiff (G.neighborFinset u) (G.neighborFinset v)).card <
          p * max (G.degree u) (G.degree v)) ∧
      ¬ (q * agreeCountRat G p q u < p * G.degree u ∧
         q * agreeCountRat G p q v < p * G.degree v) := by
  rw [sparsifiedGraph_adj, isEpsAgreement_rat_iff G hq, isEpsLight_rat_iff G hq,
    isEpsLight_rat_iff G hq]

end RationalBridge

section Case2Counterexample

/-- Computable adjacency indicator for the 12-vertex counterexample graph on `Fin 12`:
- `0, 1`: endpoints $u, v$ of the flipped edge (initially negative);
- `2`: vertex $w \notin S$;
- `3, 4, 5, 6`: 4-clique vertices $X \subseteq N(0) \cap N(1) \cap N(2)$;
- `7`: vertex $z_1$ adjacent to `{2, 3, 4, 5, 6}`;
- `8, 9, 10, 11`: vertices $z_2, \dots, z_5$ adjacent to `{0, 1, 2, 3, 4, 5, 6}`. -/
@[expose]
public def counterexampleAdjBool (a b : Fin 12) : Bool :=
  if a == b then false
  else
    let i := a.val
    let j := b.val
    (2 ≤ i && i ≤ 6 && 2 ≤ j && j ≤ 6) ||
    ((i ≤ 1 && 3 ≤ j && j ≤ 6) || (j ≤ 1 && 3 ≤ i && i ≤ 6)) ||
    ((i == 7 && 2 ≤ j && j ≤ 6) || (j == 7 && 2 ≤ i && i ≤ 6)) ||
    ((8 ≤ i && j ≤ 6) || (8 ≤ j && i ≤ 6))

private theorem counterexampleAdjBool_symm :
    ∀ a b : Fin 12, counterexampleAdjBool a b = counterexampleAdjBool b a := by
  decide

private theorem counterexampleAdjBool_irrefl :
    ∀ a : Fin 12, counterexampleAdjBool a a = false := by
  decide

/-- The 12-vertex counterexample positive subgraph $G^+$ refuting
Lemma `lem:flip:sign:prune:state:space` and Theorem `thm:cluster:maintain:flip:sign`
at $\varepsilon = 9/20$. -/
@[expose]
public def counterexampleGraph : SimpleGraph (Fin 12) where
  Adj a b := counterexampleAdjBool a b = true
  symm := ⟨fun a b h => by rw [counterexampleAdjBool_symm]; exact h⟩
  loopless := ⟨fun a h => by rw [counterexampleAdjBool_irrefl] at h; exact Bool.false_ne_true h⟩

public instance instDecidableRelCounterexampleGraph :
    DecidableRel counterexampleGraph.Adj := by
  intro a b
  change Decidable (counterexampleAdjBool a b = true)
  infer_instance

private theorem counterexample_all_pos_deg : ∀ v : Fin 12, 0 < counterexampleGraph.degree v := by
  decide

private theorem counterexample_all_light_pre :
    ∀ v : Fin 12, 20 * agreeCountRat counterexampleGraph 9 20 v <
      9 * counterexampleGraph.degree v := by
  decide

private theorem counterexample_post_adj_2_3 :
    let H := flipEdge counterexampleGraph 0 1
    (H.Adj 2 3 ∧
      20 * (symmDiff (H.neighborFinset 2) (H.neighborFinset 3)).card <
        9 * max (H.degree 2) (H.degree 3)) ∧
    ¬ (20 * agreeCountRat H 9 20 2 < 9 * H.degree 2 ∧
       20 * agreeCountRat H 9 20 3 < 9 * H.degree 3) := by
  decide

private theorem counterexample_2_not_in_S :
    (2 : Fin 12) ∉ affectedSet counterexampleGraph 0 1 := by
  rw [mem_affectedSet]
  decide

private theorem counterexample_3_in_S :
    (3 : Fin 12) ∈ affectedSet counterexampleGraph 0 1 := by
  rw [mem_affectedSet]
  exact Or.inl (by decide)

private theorem rat_9_20 : ((9 : ℝ) / 20) = ((9 : ℕ) : ℝ) / ((20 : ℕ) : ℝ) := by norm_num

private theorem counterexample_pre_sparsified_empty (a b : Fin 12) :
    ¬ (sparsifiedGraph counterexampleGraph ((9 : ℝ) / 20)).Adj a b := by
  rw [rat_9_20, sparsifiedGraph_adj_rat_iff counterexampleGraph (by norm_num : 0 < 20)]
  intro ⟨_, hnl⟩
  exact hnl ⟨counterexample_all_light_pre a, counterexample_all_light_pre b⟩

private theorem counterexample_post_sparsified_adj_2_3 :
    (sparsifiedGraph (flipEdge counterexampleGraph 0 1) ((9 : ℝ) / 20)).Adj 2 3 := by
  rw [rat_9_20,
    sparsifiedGraph_adj_rat_iff (flipEdge counterexampleGraph 0 1) (by norm_num : 0 < 20)]
  exact counterexample_post_adj_2_3

/-- Public standing-hypothesis non-vacuity witness for the 12-vertex counterexample:
every vertex has positive degree, $\varepsilon = 9/20 > 0$, `0 ≠ 1`, `{0, 1}` is negative
in $G$, $C = \{2\} \in \mathcal{C}_{t-1}$, and $C \subseteq V \setminus S$. -/
public theorem counterexample_standing_hypotheses :
    (0 : ℝ) < (9 : ℝ) / 20 ∧
    (0 : Fin 12) ≠ 1 ∧
    ¬ counterexampleGraph.Adj 0 1 ∧
    (∀ v : Fin 12, 0 < counterexampleGraph.degree v) ∧
    ({(2 : Fin 12)} : Set (Fin 12)) ∈
      offlineClustering counterexampleGraph ((9 : ℝ) / 20) ∧
    (∀ w ∈ ({(2 : Fin 12)} : Set (Fin 12)), w ∉ affectedSet counterexampleGraph 0 1) := by
  refine ⟨by norm_num, by decide, by decide, counterexample_all_pos_deg, ?_, ?_⟩
  · exact singleton_mem_offlineClustering_of_isolated counterexampleGraph ((9 : ℝ) / 20)
      (fun w => counterexample_pre_sparsified_empty 2 w)
  · intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact counterexample_2_not_in_S

/-- Case-2 disproof of Lemma `lem:flip:sign:prune:state:space` (`main.tex:474-477`):
on `counterexampleGraph` (`Fin 12`) at $\varepsilon = 9/20$, flipping `{0, 1}` from `-` to `+`
invalidates the singleton cluster $C = \{2\} \in \mathcal{C}_{t-1}$ even though
$C \subseteq V \setminus (N_{G^+_{t-1}}(0) \cup N_{G^+_{t-1}}(1) \cup \{0, 1\})$. -/
public theorem disproof_lem_flip_sign_prune_state_space :
    ∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj) (ε : ℝ) (u v : Fin 12)
      (C : Set (Fin 12)),
      0 < ε ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      (∀ w : Fin 12, 0 < G.degree w) ∧
      C ∈ offlineClustering G ε ∧
      (∀ w ∈ C, w ∉ affectedSet G u v) ∧
      C ∉ offlineClustering (flipEdge G u v) ε := by
  obtain ⟨hε, huv, hnot, hdeg, hC, hdisj⟩ := counterexample_standing_hypotheses
  refine ⟨counterexampleGraph, instDecidableRelCounterexampleGraph, (9 : ℝ) / 20, 0, 1,
    {(2 : Fin 12)}, hε, huv, hnot, hdeg, hC, hdisj, ?_⟩
  intro hmem
  rw [mem_offlineClustering_iff] at hmem
  obtain ⟨v₀, hv₀⟩ := hmem
  have h2_mem : (2 : Fin 12) ∈ {w : Fin 12 |
      (sparsifiedGraph (flipEdge counterexampleGraph 0 1) ((9 : ℝ) / 20)).Reachable v₀ w} := by
    rw [← hv₀]; exact Set.mem_singleton 2
  have h3_mem : (3 : Fin 12) ∈ ({(2 : Fin 12)} : Set (Fin 12)) := by
    rw [hv₀]
    exact h2_mem.trans (SimpleGraph.Adj.reachable counterexample_post_sparsified_adj_2_3)
  exact absurd (Set.mem_singleton_iff.mp h3_mem) (by decide)

/-- Universal-negation form of the Case-2 disproof of Lemma `lem:flip:sign:prune:state:space`. -/
public theorem not_lem_flip_sign_prune_state_space :
    ¬ (∀ (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (ε : ℝ) (u v : Fin 12)
      (C : Set (Fin 12)),
      0 < ε → u ≠ v → C ∈ offlineClustering G ε →
      (∀ w ∈ C, w ∉ affectedSet G u v) →
      C ∈ offlineClustering (flipEdge G u v) ε) := by
  intro hall
  obtain ⟨G, hdec, ε, u, v, C, hε, huv, _, _, hC, hdisj, hnotC⟩ :=
    disproof_lem_flip_sign_prune_state_space
  exact hnotC (@hall G hdec ε u v C hε huv hC hdisj)

/-- Sharpness witness for Lemma `lem:flip:sign:change:sparsified:graph` (`main.tex:463-472`):
the exception clause is genuinely realized by edge `{2, 3}` on `counterexampleGraph` at
$\varepsilon = 9/20$. -/
public theorem lem_flip_sign_change_sparsified_graph_sharp :
    (2 : Fin 12) ∉ affectedSet counterexampleGraph 0 1 ∧
    (3 : Fin 12) ∈ affectedSet counterexampleGraph 0 1 ∧
    IsEpsLight counterexampleGraph ((9 : ℝ) / 20) 2 ∧
    IsEpsAgreement counterexampleGraph ((9 : ℝ) / 20) 2 3 ∧
    ¬ (sparsifiedGraph counterexampleGraph ((9 : ℝ) / 20)).Adj 3 2 ∧
    (sparsifiedGraph (flipEdge counterexampleGraph 0 1) ((9 : ℝ) / 20)).Adj 3 2 := by
  refine ⟨counterexample_2_not_in_S, counterexample_3_in_S, ?_, ?_,
    counterexample_pre_sparsified_empty 3 2, counterexample_post_sparsified_adj_2_3.symm⟩
  · rw [rat_9_20, isEpsLight_rat_iff counterexampleGraph (by norm_num : 0 < 20)]
    exact counterexample_all_light_pre 2
  · rw [rat_9_20, isEpsAgreement_rat_iff counterexampleGraph (by norm_num : 0 < 20)]
    decide

/-- Case-2 disproof of Theorem `thm:cluster:maintain:flip:sign` (`main.tex:491-494`) for a
negative-to-positive edge flip: `MaintainClusteringAfterFlipSign` copies `{2}` verbatim
(Step 2), whereas `Baseline` merges `2` and `3`. -/
public theorem disproof_thm_cluster_maintain_flip_sign_neg_to_pos :
    ∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj) (ε : ℝ) (u v : Fin 12),
      0 < ε ∧ u ≠ v ∧ ¬ G.Adj u v ∧
      (∀ w : Fin 12, 0 < G.degree w) ∧
      maintainClusteringAfterFlipSign G ε u v ≠ offlineClustering (flipEdge G u v) ε := by
  obtain ⟨G, hdec, ε, u, v, C, hε, huv, hnot, hdeg, hC, hdisj, hnotC⟩ :=
    disproof_lem_flip_sign_prune_state_space
  refine ⟨G, hdec, ε, u, v, hε, huv, hnot, hdeg, ?_⟩
  intro heq
  have hmem : C ∈ maintainClusteringAfterFlipSign G ε u v :=
    mem_maintainClusteringAfterFlipSign_of_disjoint G ε u v hC hdisj
  rw [heq] at hmem
  exact hnotC hmem

/-- Case-2 disproof of Theorem `thm:cluster:maintain:flip:sign` (`main.tex:491-494`) for a
positive-to-negative edge flip: starting from
$H = \mathrm{flipEdge}\ \mathrm{counterexampleGraph}\ 0\ 1$ and flipping `{0, 1}` from `+`
to `-`, the split-residual step of `MaintainClusteringAfterFlipSign` retains edge `{2, 3}`
(since $2 \notin S$), keeping `2` and `3` in the same output cluster, whereas `Baseline`
outputs `{2}` as a singleton. -/
public theorem disproof_thm_cluster_maintain_flip_sign_pos_to_neg :
    ∃ (G : SimpleGraph (Fin 12)) (_ : DecidableRel G.Adj) (ε : ℝ) (u v : Fin 12),
      0 < ε ∧ G.Adj u v ∧
      (∀ w : Fin 12, 0 < G.degree w) ∧
      maintainClusteringAfterFlipSign G ε u v ≠ offlineClustering (flipEdge G u v) ε := by
  let H := flipEdge counterexampleGraph 0 1
  have hdegH : ∀ w : Fin 12, 0 < H.degree w := by decide
  have hadjH : H.Adj 0 1 := by decide
  refine ⟨H, instDecidableRelFlipEdgeAdj counterexampleGraph 0 1, (9 : ℝ) / 20, 0, 1,
    by norm_num, hadjH, hdegH, ?_⟩
  intro heq
  have h2_notS : (2 : Fin 12) ∉ affectedSet H 0 1 := by
    rw [affectedSet_flipEdge]
    exact counterexample_2_not_in_S
  have hreach23 : (maintainClusterGraph H ((9 : ℝ) / 20) 0 1).Reachable 3 2 :=
    same_cluster_maintainClusteringAfterFlipSign_of_boundary_edge H ((9 : ℝ) / 20) 0 1
      counterexample_post_sparsified_adj_2_3.symm h2_notS
  have hC_in_maint : {y : Fin 12 | (maintainClusterGraph H ((9 : ℝ) / 20) 0 1).Reachable 2 y} ∈
      maintainClusteringAfterFlipSign H ((9 : ℝ) / 20) 0 1 :=
    (mem_maintainClusteringAfterFlipSign_iff H ((9 : ℝ) / 20) 0 1 _).mpr ⟨2, rfl⟩
  rw [heq, mem_offlineClustering_iff] at hC_in_maint
  obtain ⟨v₀, hv₀⟩ := hC_in_maint
  have hinv : flipEdge H 0 1 = counterexampleGraph := flipEdge_involutive counterexampleGraph 0 1
  have h2_in : (2 : Fin 12) ∈ {w : Fin 12 |
      (sparsifiedGraph (flipEdge H 0 1) ((9 : ℝ) / 20)).Reachable v₀ w} := by
    rw [← hv₀]; exact SimpleGraph.Reachable.refl 2
  have h3_in : (3 : Fin 12) ∈ {w : Fin 12 |
      (sparsifiedGraph (flipEdge H 0 1) ((9 : ℝ) / 20)).Reachable v₀ w} := by
    rw [← hv₀]; exact hreach23.symm
  have h23_base : (sparsifiedGraph (flipEdge H 0 1) ((9 : ℝ) / 20)).Reachable 2 3 :=
    h2_in.symm.trans h3_in
  have hAdjEq : ∀ a b : Fin 12,
      (sparsifiedGraph (flipEdge H 0 1) ((9 : ℝ) / 20)).Adj a b ↔
        (sparsifiedGraph counterexampleGraph ((9 : ℝ) / 20)).Adj a b := by
    have hEq : ∀ (G₁ G₂ : SimpleGraph (Fin 12)) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj],
        G₁ = G₂ → ∀ a b, (sparsifiedGraph G₁ ((9 : ℝ) / 20)).Adj a b ↔
          (sparsifiedGraph G₂ ((9 : ℝ) / 20)).Adj a b := by
      intro G₁ G₂ _ _ h; subst h; intro a b; convert Iff.rfl
    exact hEq (flipEdge H 0 1) counterexampleGraph hinv
  rcases h23_base with ⟨p⟩
  cases p with
  | cons hadj _ =>
    exact counterexample_pre_sparsified_empty 2 _ ((hAdjEq 2 _).mp hadj)

/-- Universal-negation Case-2 disproof of Theorem `thm:cluster:maintain:flip:sign`
(`main.tex:491-494`). -/
public theorem disproof_thm_cluster_maintain_flip_sign :
    ¬ (∀ (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj] (ε : ℝ) (u v : Fin 12),
      0 < ε → u ≠ v →
      maintainClusteringAfterFlipSign G ε u v = offlineClustering (flipEdge G u v) ε) := by
  intro hall
  obtain ⟨G, hdec, ε, u, v, hε, huv, _, _, hne⟩ :=
    disproof_thm_cluster_maintain_flip_sign_neg_to_pos
  exact hne (@hall G hdec ε u v hε huv)

end Case2Counterexample

section CriticalWitnesses

/-- The complete graph $K_4$ on `Fin 4`. -/
private def k4Graph : SimpleGraph (Fin 4) := ⊤

private instance instDecidableRelK4Graph : DecidableRel k4Graph.Adj := by
  intro a b
  change Decidable (a ≠ b)
  infer_instance

private theorem rat_3_4 : ((3 : ℝ) / 4) = ((3 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) := by norm_num

private theorem k4_all_sparsified_adj (a b : Fin 4) (hab : a ≠ b) :
    (sparsifiedGraph k4Graph ((3 : ℝ) / 4)).Adj a b := by
  rw [rat_3_4, sparsifiedGraph_adj_rat_iff k4Graph (by norm_num : 0 < 4)]
  revert a b hab
  decide

private theorem k4_del_empty_sparsified (a b : Fin 4) :
    ¬ (sparsifiedGraph (k4Graph.deleteEdges {s((0 : Fin 4), 1)}) ((3 : ℝ) / 4)).Adj a b := by
  rw [rat_3_4,
    sparsifiedGraph_adj_rat_iff (k4Graph.deleteEdges {s((0 : Fin 4), 1)}) (by norm_num : 0 < 4)]
  revert a b
  decide

/-- Definition 3 (`def:eps:critical`, Fig. 3(a)) witness: edge `{0, 1}` in $K_4$ at
$\varepsilon = 3/4$ is $\varepsilon$-critical even though it is NOT a cut edge of $K_4$
($K_4 \setminus \{\{0, 1\}\}$ remains connected). -/
public theorem exists_epsCriticalEdge_not_cutEdge :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (ε : ℝ) (e : Sym2 (Fin 4)),
      0 < ε ∧
      IsEpsCriticalEdge G ε e ∧
      (G.deleteEdges {e}).Connected := by
  refine ⟨k4Graph, instDecidableRelK4Graph, (3 : ℝ) / 4, s(0, 1), by norm_num, ?_, ?_⟩
  · rw [isEpsCriticalEdge_iff]
    refine ⟨by simp [k4Graph], ?_⟩
    intro heq
    have h0_sing : ({(0 : Fin 4)} : Set (Fin 4)) ∈
        offlineClustering (k4Graph.deleteEdges {s((0 : Fin 4), 1)}) ((3 : ℝ) / 4) :=
      singleton_mem_offlineClustering_of_isolated _ _ (fun w => k4_del_empty_sparsified 0 w)
    rw [heq, mem_offlineClustering_iff] at h0_sing
    obtain ⟨v₀, hv₀⟩ := h0_sing
    have h0_mem : (0 : Fin 4) ∈ {w : Fin 4 |
        (sparsifiedGraph k4Graph ((3 : ℝ) / 4)).Reachable v₀ w} := by
      rw [← hv₀]; exact Set.mem_singleton 0
    have h1_mem : (1 : Fin 4) ∈ ({(0 : Fin 4)} : Set (Fin 4)) := by
      rw [hv₀]
      exact h0_mem.trans (SimpleGraph.Adj.reachable (k4_all_sparsified_adj 0 1 (by decide)))
    exact absurd (Set.mem_singleton_iff.mp h1_mem) (by decide)
  · refine ⟨fun a b => ?_⟩
    have h2 : ∀ x : Fin 4, (k4Graph.deleteEdges {s((0 : Fin 4), 1)}).Reachable x 2 := by
      intro x
      fin_cases x
      · exact SimpleGraph.Adj.reachable (by simp [k4Graph])
      · exact SimpleGraph.Adj.reachable (by simp [k4Graph])
      · exact SimpleGraph.Reachable.refl 2
      · exact SimpleGraph.Adj.reachable (by simp [k4Graph])
    exact (h2 a).trans (h2 b).symm

/-- Definition 3 (`def:eps:critical`, Fig. 3(b)) witness: vertex `3` in $K_4$ at
$\varepsilon = 3/4$ is $\varepsilon$-critical even though it is NOT a cut vertex of $K_4$
($K_4 - 3 = K_3$ remains connected). -/
public theorem exists_epsCriticalVertex_not_cutVertex :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (ε : ℝ) (v : Fin 4),
      0 < ε ∧
      IsEpsCriticalVertex G ε v ∧
      (G.induce {w : Fin 4 | w ≠ v}).Connected := by
  refine ⟨k4Graph, instDecidableRelK4Graph, (3 : ℝ) / 4, 3, by norm_num, ?_, ?_⟩
  · rw [isEpsCriticalVertex_iff]
    refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
    intro hiff
    have hreach_k4 : (sparsifiedGraph k4Graph ((3 : ℝ) / 4)).Reachable 0 1 :=
      SimpleGraph.Adj.reachable (k4_all_sparsified_adj 0 1 (by decide))
    have hreach_ind := hiff.mpr hreach_k4
    have hno_adj : ∀ a b : {w : Fin 4 // w ≠ 3},
        ¬ (sparsifiedGraph (k4Graph.induce {w : Fin 4 | w ≠ 3}) ((3 : ℝ) / 4)).Adj a b := by
      intro a b
      rw [rat_3_4,
        sparsifiedGraph_adj_rat_iff (k4Graph.induce {w : Fin 4 | w ≠ 3}) (by norm_num : 0 < 4)]
      revert a b
      decide
    rcases hreach_ind with ⟨p⟩
    cases p with
    | cons hadj _ => exact hno_adj _ _ hadj
  · have : Nonempty {w : Fin 4 // w ≠ 3} := ⟨⟨0, by decide⟩⟩
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab; exact SimpleGraph.Reachable.refl a
    · exact SimpleGraph.Adj.reachable (show a.1 ≠ b.1 from fun h => hab (Subtype.ext h))

end CriticalWitnesses

end Papers.arxiv_2211_07000
