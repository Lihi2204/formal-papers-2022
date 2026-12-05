module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Mömke, Hang Zhou, "Capacitated
   Vehicle Routing in Graphic Metrics", arXiv:2210.09806, https://arxiv.org/abs/2210.09806.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09806.ITP
import CslibFrontier.Algorithms.Lean.TSP.Christofides
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/-!
# Christofides' Algorithm in Graphic Metrics and Corollary 4, Part 1

This module bridges the upstream `CslibFrontier` formalization of Christofides' algorithm
(`Cslib.Algorithms.Lean.TSP.christofides`) to graphic TSP tours on a connected unweighted graph
$G$, proving Lemma 11 (`main.tex:470-480`) and Part 1 of Corollary 4 (`main.tex:186-187, 482`)
of Mömke and Zhou, *Capacitated Vehicle Routing in Graphic Metrics* (`arXiv:2210.09806`):

* On a connected graph $G$ with $n + 1$ vertices, the Kruskal minimum spanning tree in the
  shortest-path metric has weight at most $n$ (attained by any spanning tree of $G$), while
  the minimum-weight perfect matching on its odd-degree vertices costs at most
  $\frac{1}{2}\mathrm{opt}_{\mathrm{TSP}}$.
* Expanding the shortcut Christofides cyclic ordering along shortest paths in $G$ and rotating
  to start at the depot $O$ yields a graphic TSP tour `christofidesGraphicTour` of cost at most
  $n + \frac{1}{2}\mathrm{opt}_{\mathrm{TSP}}$.
* Applying `itp_approx_of_tsp_bound` with $\beta = 1$ and $\gamma = \frac{1}{2}$ yields a
  $2$-approximate graphic CVRP solution.

## Main definitions

* `Papers.arxiv_2210_09806.christofidesGraphicTour`: graphic TSP tour obtained by applying
  `Cslib.Algorithms.Lean.TSP.christofides` to the graphic shortest-path metric and expanding
  along shortest paths in $G$.

## Main results

* `Papers.arxiv_2210_09806.isTSPTour_christofidesGraphicTour`:
  `christofidesGraphicTour` visits every vertex of $G$.
* `Papers.arxiv_2210_09806.christofides_cost_le`: Lemma 11
  ($\mathrm{cost}(S_1) \le n + \frac{1}{2}\mathrm{opt}_{\mathrm{TSP}}$).
* `Papers.arxiv_2210_09806.corollary_christofides_two_approx`: Corollary 4, Part 1
  ($\mathrm{ITP}(S_1) \le 2\cdot\mathrm{opt}$).
-/

public section

namespace Papers.arxiv_2210_09806

open SimpleGraph Cslib.Algorithms.Lean.TSP Cslib.Algorithms.Lean.Kruskal
  Cslib.DataStructure.DisjointSet

variable {W : Type*}

/-! ### Relating graphic walks and `Cslib.Algorithms.Lean.TSP` cycle costs -/

/-- Expand a finite list of vertices into a walk in `G` by concatenating shortest paths. -/
private noncomputable def expandMetricWalk {m : ℕ} {G : SimpleGraph W} (hconn : G.Connected)
    (e : Fin m ≃ W) : (a : Fin m) → (L : List (Fin m)) → (b : Fin m) → G.Walk (e a) (e b)
  | a, [], b => Classical.choose (hconn.exists_walk_length_eq_dist (e a) (e b))
  | a, x :: rest, b =>
    (Classical.choose (hconn.exists_walk_length_eq_dist (e a) (e x))).append
      (expandMetricWalk hconn e x rest b)

private theorem length_expandMetricWalk {m : ℕ} {G : SimpleGraph W} (hconn : G.Connected)
    (e : Fin m ≃ W) (a : Fin m) (L : List (Fin m)) (b : Fin m) :
    (expandMetricWalk hconn e a L b).length =
      walkCost (fun i j => G.dist (e i) (e j)) a L b := by
  induction L generalizing a with
  | nil =>
    simp only [expandMetricWalk, walkCost]
    exact Classical.choose_spec (hconn.exists_walk_length_eq_dist (e a) (e b))
  | cons x rest ih =>
    simp only [expandMetricWalk, walkCost, Walk.length_append, ih]
    rw [Classical.choose_spec (hconn.exists_walk_length_eq_dist (e a) (e x))]

private theorem mem_support_expandMetricWalk {m : ℕ} {G : SimpleGraph W} (hconn : G.Connected)
    (e : Fin m ≃ W) (a : Fin m) (L : List (Fin m)) (b : Fin m) {z : Fin m}
    (hz : z ∈ a :: L) : e z ∈ (expandMetricWalk hconn e a L b).support := by
  induction L generalizing a with
  | nil =>
    simp only [List.mem_singleton] at hz
    subst hz
    exact Walk.start_mem_support _
  | cons x rest ih =>
    simp only [expandMetricWalk, Walk.mem_support_append_iff]
    rcases List.mem_cons.mp hz with rfl | hrest
    · exact Or.inl (Walk.start_mem_support _)
    · exact Or.inr (ih x hrest)

/-- The metric `walkCost` along the vertex support of any walk `p` is at most `p.length`. -/
private theorem walkCost_support_tail_le_length {m : ℕ} {G : SimpleGraph W} (e : Fin m ≃ W)
    {u v : W} (p : G.Walk u v) :
    walkCost (fun i j => G.dist (e i) (e j)) (e.symm u) (p.support.tail.map e.symm) (e.symm v) ≤
      p.length := by
  induction p with
  | nil =>
    simp [walkCost]
  | @cons u x v hadj rest ih =>
    have htail : (Walk.cons hadj rest).support.tail = x :: rest.support.tail := by
      cases rest <;> simp
    rw [htail, List.map_cons, walkCost, Walk.length_cons]
    have hstep : G.dist (e (e.symm u)) (e (e.symm x)) ≤ 1 := by
      simp only [Equiv.apply_symm_apply]
      exact G.dist_le (Walk.cons hadj Walk.nil)
    omega

/-- Any graphic TSP tour `S` induces a Hamiltonian permutation `q` of `Fin m` with
`cycleCost δ q ≤ S.length`. -/
private theorem exists_nodup_cycleCost_le_length [Fintype W] {G : SimpleGraph W}
    (hconn : G.Connected) (e : Fin (Fintype.card W) ≃ W) {O : W} {S : G.Walk O O}
    (hS : IsTSPTour G O S) :
    ∃ q : List (Fin (Fintype.card W)), q.Nodup ∧ (∀ x, x ∈ q) ∧
      cycleCost (fun i j => G.dist (e i) (e j)) q ≤ S.length := by
  classical
  set δ : Fin (Fintype.card W) → Fin (Fintype.card W) → ℕ := fun i j => G.dist (e i) (e j)
  have htri : ∀ x y z, δ x z ≤ δ x y + δ y z := fun x y z => hconn.dist_triangle
  let raw : List (Fin (Fintype.card W)) := S.support.map e.symm
  refine ⟨raw.dedup, List.nodup_dedup _, ?_, ?_⟩
  · intro x
    rw [List.mem_dedup]
    exact List.mem_map.mpr ⟨e x, isTSPTour_iff.mp hS (e x), e.symm_apply_apply x⟩
  · have hsub : raw.dedup.Sublist raw := List.dedup_sublist raw
    have hraw_eq : raw = e.symm O :: S.support.tail.map e.symm := by
      cases S <;> simp [raw]
    calc
      cycleCost δ raw.dedup ≤ cycleCost δ raw := cycleCost_le_of_sublist δ htri hsub
      _ = walkCost δ (e.symm O) (S.support.tail.map e.symm) (e.symm O) := by
            rw [hraw_eq, cycleCost_cons]
      _ ≤ S.length := walkCost_support_tail_le_length e S

/-- In a connected graph on `m` vertices (`m ≥ 1`), Kruskal's minimum spanning tree in the
shortest-path metric `δ` has total weight at most `m - 1`. -/
private theorem totalWeight_kruskalEdges_graphic_le {m : ℕ} {G : SimpleGraph W}
    (hconn : G.Connected) (e : Fin m ≃ W) (hm : 0 < m) :
    totalWeight (kruskalEdges (completeEdges (fun i j => G.dist (e i) (e j)))) ≤ m - 1 := by
  classical
  set δ : Fin m → Fin m → ℕ := fun i j => G.dist (e i) (e j)
  let G_edges : List (WeightedEdge m ℕ) :=
    (completeEdges δ).filter fun ed => decide (G.Adj (e ed.u) (e ed.v))
  have hG_weight_one : ∀ ed ∈ G_edges, ed.weight = 1 := by
    intro ed hed
    rw [List.mem_filter] at hed
    have hw : ed.weight = δ ed.u ed.v := mem_completeEdges.mp hed.1
    have hadj : G.Adj (e ed.u) (e ed.v) := of_decide_eq_true hed.2
    rw [hw]
    exact le_antisymm (G.dist_le (Walk.cons hadj Walk.nil))
      (hconn.pos_dist_of_ne hadj.ne)
  have hG_eqv : ∀ a b : Fin m,
      Relation.EqvGen (fun x y => ∃ ed ∈ G_edges, x = ed.u ∧ y = ed.v) a b := by
    intro a b
    obtain ⟨w⟩ := hconn (e a) (e b)
    have hwalk : ∀ {u v : W} (p : G.Walk u v),
        Relation.EqvGen (fun x y => ∃ ed ∈ G_edges, x = ed.u ∧ y = ed.v) (e.symm u) (e.symm v) := by
      intro u v p
      induction p with
      | nil => exact Relation.EqvGen.refl _
      | @cons u x v hadj rest ih =>
        refine Relation.EqvGen.trans _ (e.symm x) _ ?_ ih
        refine Relation.EqvGen.rel _ _ ⟨⟨e.symm u, e.symm x, δ (e.symm u) (e.symm x)⟩, ?_, rfl, rfl⟩
        rw [List.mem_filter]
        refine ⟨mem_completeEdges.mpr rfl, decide_eq_true ?_⟩
        simpa [Equiv.apply_symm_apply] using hadj
    simpa [Equiv.symm_apply_apply] using hwalk w
  have hG_comp : (edgePartition G_edges).numComponents = 1 := by
    set p := edgePartition G_edges
    have hcomp : p.components = {p.classOf ⟨0, hm⟩} := by
      ext c
      simp only [Partition.mem_components, Finset.mem_singleton]
      exact ⟨fun ⟨x, hx⟩ => hx ▸ Partition.classOf_eq_iff.mpr
        ((rel_edgePartition_iff_eqvGen G_edges x _).2 (hG_eqv x _)),
        fun h => ⟨_, h.symm⟩⟩
    rw [Partition.numComponents, hcomp, Finset.card_singleton]
  have hTG : IsSpanningTree G_edges (kruskalEdges G_edges) :=
    (kruskalEdges_isMinSpanningTree hG_comp).1
  have hTG_sub : (kruskalEdges G_edges).Subperm (completeEdges δ) :=
    hTG.1.trans (List.filter_sublist.subperm)
  have hTG_complete : IsSpanningTree (completeEdges δ) (kruskalEdges G_edges) :=
    ⟨hTG_sub, hTG.2.1, hTG.2.2⟩
  have hmin :
      totalWeight (kruskalEdges (completeEdges δ)) ≤ totalWeight (kruskalEdges G_edges) :=
    (kruskalEdges_isMinSpanningTree
      (numComponents_edgePartition_completeEdges δ hm)).2 _ hTG_complete
  have hTG_weight : totalWeight (kruskalEdges G_edges) = (kruskalEdges G_edges).length := by
    have hones : ∀ ed ∈ kruskalEdges G_edges, ed.weight = 1 := fun ed hed =>
      hG_weight_one ed (hTG.1.subset hed)
    have hmap : (kruskalEdges G_edges).map WeightedEdge.weight =
        List.replicate (kruskalEdges G_edges).length 1 := by
      refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
      intro w hw
      obtain ⟨ed, hed, rfl⟩ := List.mem_map.mp hw
      exact hones ed hed
    rw [totalWeight, hmap, List.sum_replicate, smul_eq_mul, mul_one]
  have hlen := hTG.length_add_one
  omega

/-- Expand a covering cyclic ordering `tour : List (Fin m)` into a depot-based graphic TSP walk
in `G` of length `cycleCost δ tour`. -/
private noncomputable def expandCyclicTour {m : ℕ} {G : SimpleGraph W} (hconn : G.Connected)
    (e : Fin m ≃ W) (O : W) : (tour : List (Fin m)) → (∀ x : Fin m, x ∈ tour) → G.Walk O O
  | [], hcov => absurd (hcov (e.symm O)) (by simp)
  | a :: rest, hcov => by
    classical
    let w0 : G.Walk (e a) (e a) := expandMetricWalk hconn e a rest a
    have hO_mem : O ∈ w0.support := by
      simpa [w0, Equiv.apply_symm_apply] using
        mem_support_expandMetricWalk hconn e a rest a (hcov (e.symm O))
    exact (w0.dropUntil O hO_mem).append (w0.takeUntil O hO_mem)

private theorem isTSPTour_expandCyclicTour {m : ℕ} {G : SimpleGraph W} (hconn : G.Connected)
    (e : Fin m ≃ W) (O : W) (tour : List (Fin m)) (hcov : ∀ x : Fin m, x ∈ tour) :
    IsTSPTour G O (expandCyclicTour hconn e O tour hcov) := by
  classical
  rw [isTSPTour_iff]
  intro v
  cases tour with
  | nil => exact absurd (hcov (e.symm O)) (by simp)
  | cons a rest =>
    dsimp [expandCyclicTour]
    set w0 : G.Walk (e a) (e a) := expandMetricWalk hconn e a rest a
    have hO_mem : O ∈ w0.support := by
      simpa [w0, Equiv.apply_symm_apply] using
        mem_support_expandMetricWalk hconn e a rest a (hcov (e.symm O))
    have hv_mem : v ∈ w0.support := by
      simpa [w0, Equiv.apply_symm_apply] using
        mem_support_expandMetricWalk hconn e a rest a (hcov (e.symm v))
    have hspec : (w0.takeUntil O hO_mem).append (w0.dropUntil O hO_mem) = w0 :=
      Walk.take_spec w0 hO_mem
    rw [← hspec, Walk.mem_support_append_iff] at hv_mem
    rw [Walk.mem_support_append_iff]
    exact hv_mem.symm

private theorem length_expandCyclicTour {m : ℕ} {G : SimpleGraph W} (hconn : G.Connected)
    (e : Fin m ≃ W) (O : W) (tour : List (Fin m)) (hcov : ∀ x : Fin m, x ∈ tour) :
    (expandCyclicTour hconn e O tour hcov).length =
      cycleCost (fun i j => G.dist (e i) (e j)) tour := by
  classical
  cases tour with
  | nil => exact absurd (hcov (e.symm O)) (by simp)
  | cons a rest =>
    dsimp [expandCyclicTour]
    set w0 : G.Walk (e a) (e a) := expandMetricWalk hconn e a rest a
    have hO_mem : O ∈ w0.support := by
      simpa [w0, Equiv.apply_symm_apply] using
        mem_support_expandMetricWalk hconn e a rest a (hcov (e.symm O))
    have hspec := Walk.take_spec w0 hO_mem
    have hsplit : (w0.takeUntil O hO_mem).length + (w0.dropUntil O hO_mem).length = w0.length := by
      have := congrArg Walk.length hspec
      rwa [Walk.length_append] at this
    rw [Walk.length_append, Nat.add_comm, hsplit, length_expandMetricWalk, cycleCost_cons]

/-! ### Christofides graphic TSP tour, Lemma 11, and Corollary 4, Part 1 -/

/-- The graphic TSP tour computed by Christofides' algorithm on a connected graph `G`
(`main.tex:470-480`), obtained by running `Cslib.Algorithms.Lean.TSP.christofides` on the
graphic shortest-path metric, expanding consecutive metric steps along shortest paths in `G`,
and rotating the resulting closed walk to start and end at the depot `O`. -/
noncomputable def christofidesGraphicTour [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) : G.Walk O O :=
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let δ : Fin (Fintype.card W) → Fin (Fintype.card W) → ℕ := fun i j => G.dist (e i) (e j)
  expandCyclicTour hconn e O (christofides δ) fun x =>
    (christofides_perm δ).symm.subset (List.mem_finRange x)

/-- `christofidesGraphicTour` is a valid traveling salesman tour visiting every vertex of `G`. -/
theorem isTSPTour_christofidesGraphicTour [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) : IsTSPTour G O (christofidesGraphicTour hconn O) :=
  isTSPTour_expandCyclicTour hconn (Fintype.equivFin W).symm O _ _

/-- **Lemma 11 (adaptation from Christofides 1976; `main.tex:470-480`)**:
given a connected graph $G$ with $n + 1$ vertices, the Christofides algorithm computes a
traveling salesman tour of cost at most $n + \frac{1}{2}\cdot\mathrm{opt}_{\mathrm{TSP}}$. -/
theorem christofides_cost_le [Fintype W] {G : SimpleGraph W} (hconn : G.Connected) (O : W) :
    ((christofidesGraphicTour hconn O).length : ℝ) ≤
      ((terminals O).card : ℝ) + (1 / 2) * (optTSP G O : ℝ) := by
  classical
  let m := Fintype.card W
  let e : Fin m ≃ W := (Fintype.equivFin W).symm
  let δ : Fin m → Fin m → ℕ := fun i j => G.dist (e i) (e j)
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨O⟩
  have hsymm : ∀ x y, δ x y = δ y x := fun x y => SimpleGraph.dist_comm
  have htri : ∀ x y z, δ x z ≤ δ x y + δ y z := fun x y z => hconn.dist_triangle
  have hperm : (christofides δ).Perm (List.finRange m) := christofides_perm δ
  have hlen_eq : (christofidesGraphicTour hconn O).length = cycleCost δ (christofides δ) :=
    length_expandCyclicTour hconn e O (christofides δ) _
  -- Bound 2 * cycleCost δ (christofides δ) ≤ 2 * (m - 1) + optTSP G O.
  have hnat : 2 * cycleCost δ (christofides δ) ≤ 2 * (terminals O).card + optTSP G O := by
    have hcard : (terminals O).card = m - 1 := card_terminals O
    rw [hcard]
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have hm1 : m = 1 := by omega
      have hlen1 : (christofides δ).length = 1 := by
        rw [hperm.length_eq, List.length_finRange, hm1]
      rcases hchr : christofides δ with _ | ⟨x, _ | ⟨y, tl⟩⟩
      · simp [hchr] at hlen1
      · simp [cycleCost, δ]
      · simp [hchr] at hlen1
    · obtain ⟨S, hS, hSlen⟩ := exists_optTSP_tour hconn O
      obtain ⟨q, hq_nd, hq_cov, hq_cost⟩ := exists_nodup_cycleCost_le_length hconn e hS
      change cycleCost δ q ≤ S.length at hq_cost
      let T := kruskalEdges (completeEdges δ)
      let M := minPerfectMatching δ m (oddVertices T)
      have hk : (oddVertices T).length ≤ 2 * m :=
        (length_oddVertices_le T).trans (by omega)
      have hM_perm : (Cslib.Algorithms.Lean.VertexCover.endpoints M).Perm (oddVertices T) :=
        endpoints_minPerfectMatching_perm δ hk (even_length_oddVertices T)
      have hM_min :
          ∀ M' : List (Fin m × Fin m),
            (Cslib.Algorithms.Lean.VertexCover.endpoints M').Perm (oddVertices T) →
              (M.map fun ed => δ ed.1 ed.2).sum ≤ (M'.map fun ed => δ ed.1 ed.2).sum :=
        fun M' hM' => sum_minPerfectMatching_le hsymm hk hM'
      have hT_sub : ∀ ed ∈ T, ed.weight = δ ed.u ed.v := fun ed hed =>
        mem_completeEdges.mp ((kruskalEdges_subperm _).subset hed)
      have h1 : cycleCost δ (christofides δ) ≤
          totalWeight T + (M.map fun ed => δ ed.1 ed.2).sum :=
        cycleCost_shortcutTour_le hsymm htri hm2 hT_sub
          (eqvGen_kruskalEdges_completeEdges δ) hM_perm
      have h2 : totalWeight T ≤ m - 1 := totalWeight_kruskalEdges_graphic_le hconn e hm
      have h3 : 2 * (M.map fun ed => δ ed.1 ed.2).sum ≤ cycleCost δ q :=
        two_mul_sum_le_cycleCost htri (nodup_oddVertices T) hM_perm hM_min hq_nd
          fun x _ => hq_cov x
      omega
  rw [hlen_eq]
  have hreal : (2 * (cycleCost δ (christofides δ) : ℝ)) ≤
      2 * ((terminals O).card : ℝ) + (optTSP G O : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- **Corollary 4, Part 1 (`main.tex:186-187, 482`)**:
applying the iterated tour partitioning algorithm on the Christofides traveling salesman tour
yields a $2$-approximate solution to the graphic CVRP. -/
theorem corollary_christofides_two_approx [Fintype W] {G : SimpleGraph W} (hconn : G.Connected)
    (O : W) {k : ℕ} (hk : 1 ≤ k) :
    (itpCost hconn O hk (isTSPTour_christofidesGraphicTour hconn O) : ℝ) ≤
      2 * (opt G O k : ℝ) := by
  have h := itp_approx_of_tsp_bound hconn O hk (isTSPTour_christofidesGraphicTour hconn O)
    (β := 1) (γ := 1 / 2) (by norm_num) (by norm_num)
    (by simpa using christofides_cost_le hconn O)
  linarith

end Papers.arxiv_2210_09806
