module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Boštjan Brešar, Sandi Klavžar,
   "Geodesic packing in graphs", arXiv:2210.15325v3, https://arxiv.org/abs/2210.15325. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Computability.Complexity.InducedPathPacking.Defs
public import Papers.arxiv_2210_15325.Defs
public import Papers.arxiv_2210_15325.DiagonalGrids
public import Papers.arxiv_2210_15325.Trees
public import Papers.arxiv_2210_15325.TreeAlgorithm

/-!
# Geodesic Packing in Graphs: Edge-Case Counterexamples and Sharp Repairs

This module formalizes counterexamples and sharp repairs for four edge-case / missing-hypothesis
points in *Geodesic packing in graphs* (Manuel, Brešar, Klavžar, `arXiv:2210.15325v3`):

1. **Derived graph `G'` on graphs with adjacent true twins (Lemma 2.1, `L:NPcomp`)**:
   - On `K₂ = (⊤ : SimpleGraph (Fin 2))`, the single-edge walk `.inl 0 — .inl 1` in
     `derivedGraph K₂` is a maximal geodesic of length `1 ≠ 2`
     (`counterexample_derivedGraph_completeTwo_maximal_geodesic_length_ne_two`), refuting the proof
     claim that all maximal geodesics in `G'` have length `2`.
   - Consequently `(derivedGraph K₂).geodesicPackingNum = 2 ≠ 1 = 1 + K₂.inducedP3PackingNum`
     (`counterexample_derivedGraph_completeTwo_geodesicPackingNum_ne`), and the unrestricted lift
     of `{Walk.cons adj01 .nil}` together with `derivedGraphXzyWalk K₂` is a geodesic packing of
     `(K₂)'` without being an induced $P_3$-packing of `K₂`
     (`counterexample_derivedGraph_completeTwo_pack_lift_fails`, refuting the unrestricted
     biconditional reading of Lemma 2.1 / `L:NPcomp`).
   - **Sharp repair**: all maximal geodesics in `derivedGraph G` have length `2` if and only if
     `G.HasNoAdjacentTrueTwins` (`forall_isMaximalGeodesic_derivedGraph_length_eq_two_iff`), under
     which Lemma 2.1 (`isInducedP3Packing_iff_isGeodesicPacking_derivedGraph`) and
     `(derivedGraph G).geodesicPackingNum = 1 + G.inducedP3PackingNum` hold for finite graphs
     (`hasNoAdjacentTrueTwins_derivedGraph_repair`). We also verify `HasNoAdjacentTrueTwins` for
     triangle-free (in particular bipartite) graphs without $K_2$ components.
2. **Boundary geodesics in diagonal grids (Lemma 4.2, `lem:explicit-path`)**:
   - Even with the `d_G(x, y) = d_i - 1` hypothesis present in `arXiv:2210.15325v3`'s Lemma 4.2,
     on $P_2 \boxtimes P_5$ (`d = ![2, 5]`, `i = 0`), the opposite boundary vertices `(0, 0)` and
     `(1, 1)` satisfy `(x 0).1 = 0`, `(y 0).1 = d 0 - 1 = 1`, and `dist (0, 0) (1, 1) = 1 =
     d 0 - 1`, yet no maximal geodesic connects them at all because extending `(1, 1)` to `(1, 2)`
     increases distance to `2` (`counterexample_diagonalGrid_explicit_path_not_maximal`).
   - Without the distance constraint (as in `arXiv:2210.15325v1`), `(0, 0)` and `(1, 4)` already
     fail on distance since `(diagonalGrid ![2, 5]).dist (0, 0) (1, 4) = 4 ≠ 1`
     (`counterexample_diagonalGrid_explicit_path_dist`,
     `counterexample_diagonalGrid_explicit_path_verbatim_fails`).
   - **Sharp repairs**: re-exported and instantiated from `DiagonalGrids.lean`
     (`diagonalGrid_explicit_path_iff_repair`, `diagonalGrid_explicit_path_coord_eq_repair`,
     `diagonalGrid_explicit_path_max_coord_repair`).
3. **End-support leaf count on `K₂` (Lemma 3.3, `lem:treepacking`)**:
   - On `K₂ = pathGraph 2`, `T` is a tree with no degree-`2` vertices and end-support vertex `0`,
     yet `(K₂.leafNeighbors 0).ncard = 1 < 2`, refuting the proof claim `s ≥ 2` and the second
     conclusion `u₁ u u₂ ∈ Ψ` (`counterexample_treepacking_completeTwo`).
   - **Sharp repairs**: the cardinality equality `gpack(T) = gpack(T[R]) + 1` holds unconditionally
     for all finite degree-`2`-free trees (`treepacking_eraseEndSupport_card_repair`), while the
     `u₁ u u₂ ∈ ℱ` clause holds under `3 ≤ Nat.card V`
     (`treepacking_eraseEndSupport_three_le_repair`).
4. **Singleton-tree branch of Algorithm 3.1 (`al:tree` / `alg:gt-set-tree`, Theorem 3.5 /
   `thm:tree`)**:
   - On the `1`-vertex tree `K₁ = pathGraph 1`, `treeGpackAlgorithm (pathGraphAdjList 1)` returns
     `([], 4)` (`0 ≠ 1 = (pathGraph 1).geodesicPackingNum`), refuting Algorithm 3.1 on singleton
     trees (`counterexample_treeAlgorithm_singleton`).
   - **Sharp repairs**: `treeGpackAlgorithm_spec` certifies Algorithm 3.1 / Theorem 3.5 for `2 ≤ n`
     and `treeGpackPairsFull` / `treeGpackPairsFull_spec` handles all `n ≥ 1`
     (`treeAlgorithm_repaired_spec`).
-/

public section

namespace Papers.arxiv_2210_15325

open SimpleGraph

/-! ### 1. Derived Graph Maximal Geodesics and `K₂` Counterexamples -/

section DerivedGraphClarification

/-- Lift a walk in `G` (packaged with its endpoints) into `derivedGraph G` via
`derivedGraphInlEmbedding G`, normalized to `.inl` endpoints. -/
def derivedGraphWalkLift {V : Type*} (G : SimpleGraph V) :
    (Σ u v : V, G.Walk u v) → Σ a b : V ⊕ Fin 3, (derivedGraph G).Walk a b :=
  fun p ↦
    ⟨.inl p.1, .inl p.2.1,
      (p.2.2.map (derivedGraphInlEmbedding G).toHom).copy
        (derivedGraphInlEmbedding_toHom_apply G p.1)
        (derivedGraphInlEmbedding_toHom_apply G p.2.1)⟩

/-- Definitional expansion of `derivedGraphWalkLift`. -/
theorem derivedGraphWalkLift_def {V : Type*} (G : SimpleGraph V) (p : Σ u v : V, G.Walk u v) :
    derivedGraphWalkLift G p =
      ⟨.inl p.1, .inl p.2.1,
        (p.2.2.map (derivedGraphInlEmbedding G).toHom).copy
          (derivedGraphInlEmbedding_toHom_apply G p.1)
          (derivedGraphInlEmbedding_toHom_apply G p.2.1)⟩ := by
  rfl

/-- Evaluation of `derivedGraphWalkLift`. -/
@[simp]
theorem derivedGraphWalkLift_apply {V : Type*} (G : SimpleGraph V) (p : Σ u v : V, G.Walk u v) :
    derivedGraphWalkLift G p =
      ⟨.inl p.1, .inl p.2.1,
        (p.2.2.map (derivedGraphInlEmbedding G).toHom).copy
          (derivedGraphInlEmbedding_toHom_apply G p.1)
          (derivedGraphInlEmbedding_toHom_apply G p.2.1)⟩ := by
  rfl

private lemma support_derivedGraphWalkLift {V : Type*} (G : SimpleGraph V)
    (p : Σ u v : V, G.Walk u v) :
    (derivedGraphWalkLift G p).2.2.support = p.2.2.support.map Sum.inl := by
  rw [derivedGraphWalkLift_apply, Walk.support_copy, Walk.support_map]
  exact List.map_congr_left fun x _ ↦ derivedGraphInlEmbedding_toHom_apply G x

private lemma length_derivedGraphWalkLift {V : Type*} (G : SimpleGraph V)
    (p : Σ u v : V, G.Walk u v) :
    (derivedGraphWalkLift G p).2.2.length = p.2.2.length := by
  rw [derivedGraphWalkLift_apply, Walk.length_copy, Walk.length_map]

private lemma isMaximalGeodesic_copy_iff {V : Type*} {G : SimpleGraph V}
    {u v u' v' : V} (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).IsMaximalGeodesic ↔ p.IsMaximalGeodesic := by
  subst hu; subst hv; rfl

private lemma isMaximalGeodesic_derivedGraphWalkLift {V : Type*} {G : SimpleGraph V}
    {p : Σ u v : V, G.Walk u v} (hind : p.2.2.IsInducedPath) (hlen : p.2.2.length = 2) :
    (derivedGraphWalkLift G p).2.2.IsMaximalGeodesic := by
  rw [derivedGraphWalkLift_apply, isMaximalGeodesic_copy_iff]
  exact inducedPath_map_derivedGraph_isMaximalGeodesic hind hlen

/-- `derivedGraphWalkLift G` is injective. -/
theorem derivedGraphWalkLift_injective {V : Type*} (G : SimpleGraph V) :
    Function.Injective (derivedGraphWalkLift G) := by
  rintro ⟨u₁, v₁, p₁⟩ ⟨u₂, v₂, p₂⟩ h
  have hfst := congrArg Sigma.fst h
  rw [derivedGraphWalkLift_apply, derivedGraphWalkLift_apply] at hfst
  obtain rfl : u₁ = u₂ := Sum.inl_injective hfst
  have hsnd := congrArg (fun q : Σ a b : V ⊕ Fin 3, (derivedGraph G).Walk a b ↦ q.2.1) h
  rw [derivedGraphWalkLift_apply, derivedGraphWalkLift_apply] at hsnd
  obtain rfl : v₁ = v₂ := Sum.inl_injective hsnd
  have hsupp := congrArg (fun q : Σ a b : V ⊕ Fin 3, (derivedGraph G).Walk a b ↦ q.2.2.support) h
  rw [support_derivedGraphWalkLift, support_derivedGraphWalkLift] at hsupp
  obtain rfl : p₁ = p₂ := Walk.ext_support ((List.map_injective_iff.mpr Sum.inl_injective) hsupp)
  rfl

private lemma dist_derivedGraph_inl_inr_zero {V : Type*} (G : SimpleGraph V) (u : V) :
    (derivedGraph G).dist (.inl u) (.inr 0) = 2 := by
  have h1 : 1 < (derivedGraph G).dist (.inl u) (.inr 0) :=
    (connected_derivedGraph G).one_lt_dist_of_ne_of_not_adj (by simp) (by simp)
  have h2 : (derivedGraph G).dist (.inl u) (.inr 0) ≤ 2 := dist_derivedGraph_le_two G _ _
  omega

private lemma dist_derivedGraph_inr_zero_two {V : Type*} (G : SimpleGraph V) :
    (derivedGraph G).dist (.inr 0) (.inr 2) = 2 := by
  have h1 : 1 < (derivedGraph G).dist (.inr 0) (.inr 2) :=
    (connected_derivedGraph G).one_lt_dist_of_ne_of_not_adj
      (by simp [Fin.ext_iff]) (by simp [pathGraph_adj])
  have h2 : (derivedGraph G).dist (.inr 0) (.inr 2) ≤ 2 := dist_derivedGraph_le_two G _ _
  omega

/-- Every maximal geodesic in `derivedGraph G` has length at least `1`. -/
theorem length_pos_of_isMaximalGeodesic_derivedGraph {V : Type*} {G : SimpleGraph V}
    {a b : V ⊕ Fin 3} {p : (derivedGraph G).Walk a b} (hp : p.IsMaximalGeodesic) :
    1 ≤ p.length := by
  cases p with
  | nil =>
    exfalso
    have hfa :=
      (Walk.isMaximalGeodesic_iff_forall_adj (Walk.nil : (derivedGraph G).Walk a a)).mp hp
    by_cases ha : a = .inr 1
    · subst ha
      have hadj : (derivedGraph G).Adj (.inr 1) (.inr 0) := by simp [pathGraph_adj]
      have hle := hfa.2.2 (.inr 0) hadj
      rw [dist_eq_one_iff_adj.mpr hadj, dist_self] at hle
      omega
    · have hadj : (derivedGraph G).Adj a (.inr 1) := by
        rcases a with u | i
        · simp
        · fin_cases i
          · simp [pathGraph_adj]
          · exact absurd rfl ha
          · simp [pathGraph_adj]
      have hle := hfa.2.2 (.inr 1) hadj
      rw [dist_eq_one_iff_adj.mpr hadj, dist_self] at hle
      omega
  | cons _ _ =>
    simp

/-- A single-edge walk `.inl u — .inl v` in `derivedGraph G` (with `G.Adj u v`) is a maximal
geodesic if and only if `u` and `v` are adjacent true twins in `G`
(`G.closedNeighborSet u = G.closedNeighborSet v`). -/
theorem isMaximalGeodesic_cons_nil_inl_iff {V : Type*} {G : SimpleGraph V} {u v : V}
    (huv : G.Adj u v) :
    (Walk.cons ((derivedGraph_adj_inl_inl G u v).mpr huv) .nil).IsMaximalGeodesic ↔
      G.closedNeighborSet u = G.closedNeighborSet v := by
  let hadj : (derivedGraph G).Adj (.inl u) (.inl v) := (derivedGraph_adj_inl_inl G u v).mpr huv
  change (Walk.cons hadj .nil).IsMaximalGeodesic ↔ _
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  have hdist : (derivedGraph G).dist (.inl u) (.inl v) = 1 := dist_eq_one_iff_adj.mpr hadj
  constructor
  · rintro ⟨_, hleft, hright⟩
    ext w
    simp only [mem_closedNeighborSet]
    constructor
    · rintro (rfl | huw)
      · exact Or.inr huv.symm
      · have hle := hleft (.inl w) ((derivedGraph_adj_inl_inl G w u).mpr huw.symm)
        rw [hdist] at hle
        by_cases hwv : w = v
        · exact Or.inl hwv
        · by_contra hnwv
          have hnadj : ¬ (derivedGraph G).Adj (.inl w) (.inl v) := by
            simp only [derivedGraph_adj_inl_inl]
            exact fun h ↦ hnwv (Or.inr h.symm)
          have hlt :=
            (connected_derivedGraph G).one_lt_dist_of_ne_of_not_adj (by simp [hwv]) hnadj
          omega
    · rintro (rfl | hvw)
      · exact Or.inr huv
      · have hle := hright (.inl w) ((derivedGraph_adj_inl_inl G v w).mpr hvw)
        rw [hdist] at hle
        by_cases hwu : w = u
        · exact Or.inl hwu
        · by_contra hnwu
          have hnadj : ¬ (derivedGraph G).Adj (.inl u) (.inl w) := by
            simp only [derivedGraph_adj_inl_inl]
            exact fun h ↦ hnwu (Or.inr h)
          have hlt :=
            (connected_derivedGraph G).one_lt_dist_of_ne_of_not_adj
              (by simp [Ne.symm hwu]) hnadj
          omega
  · intro heq
    refine ⟨Walk.isGeodesic_cons_nil hadj, fun a' ha' ↦ ?_, fun b' hb' ↦ ?_⟩
    · rw [hdist]
      rcases a' with u' | i
      · have hu' : u' ∈ G.closedNeighborSet u := by
          rw [mem_closedNeighborSet]
          exact Or.inr ((derivedGraph_adj_inl_inl G u' u).mp ha').symm
        rw [heq, mem_closedNeighborSet] at hu'
        rcases hu' with rfl | hvu'
        · simp
        · exact (dist_eq_one_iff_adj.mpr ((derivedGraph_adj_inl_inl G u' v).mpr hvu'.symm)).le
      · have hi : i = 1 := (derivedGraph_adj_inr_inl G i u).mp ha'
        subst hi
        exact (dist_eq_one_iff_adj.mpr (by simp : (derivedGraph G).Adj (.inr 1) (.inl v))).le
    · rw [hdist]
      rcases b' with v' | j
      · have hv' : v' ∈ G.closedNeighborSet v := by
          rw [mem_closedNeighborSet]
          exact Or.inr ((derivedGraph_adj_inl_inl G v v').mp hb')
        rw [← heq, mem_closedNeighborSet] at hv'
        rcases hv' with rfl | huv'
        · simp
        · exact (dist_eq_one_iff_adj.mpr ((derivedGraph_adj_inl_inl G u v').mpr huv')).le
      · have hj : j = 1 := (derivedGraph_adj_inl_inr G v j).mp hb'
        subst hj
        exact (dist_eq_one_iff_adj.mpr (by simp : (derivedGraph G).Adj (.inl u) (.inr 1))).le

/-- Every length-`1` maximal geodesic in `derivedGraph G` has endpoints `.inl u` and `.inl v`
forming an adjacent true-twin pair in `G`. -/
theorem inl_endpoints_of_isMaximalGeodesic_derivedGraph_length_one {V : Type*}
    {G : SimpleGraph V} {a b : V ⊕ Fin 3} {p : (derivedGraph G).Walk a b}
    (hp : p.IsMaximalGeodesic) (hlen : p.length = 1) :
    ∃ u v : V, a = .inl u ∧ b = .inl v ∧ G.Adj u v ∧
      G.closedNeighborSet u = G.closedNeighborSet v := by
  cases p with
  | nil => simp at hlen
  | cons hadj q =>
    rename_i m
    simp only [Walk.length_cons] at hlen
    cases q with
    | cons _ _ => simp at hlen
    | nil =>
      have hfa := (Walk.isMaximalGeodesic_iff_forall_adj (Walk.cons hadj .nil)).mp hp
      have hdist : (derivedGraph G).dist a b = 1 := dist_eq_one_iff_adj.mpr hadj
      rcases a with u | i <;> rcases b with v | j
      · have huv : G.Adj u v := (derivedGraph_adj_inl_inl G u v).mp hadj
        exact ⟨u, v, rfl, rfl, huv, (isMaximalGeodesic_cons_nil_inl_iff huv).mp hp⟩
      · exfalso
        have hj : j = 1 := (derivedGraph_adj_inl_inr G u j).mp hadj
        subst hj
        have hle := hfa.2.2 (.inr 0) (by simp [pathGraph_adj])
        rw [hdist, dist_derivedGraph_inl_inr_zero] at hle
        omega
      · exfalso
        have hi : i = 1 := (derivedGraph_adj_inr_inl G i v).mp hadj
        subst hi
        have hle := hfa.2.1 (.inr 0) (by simp [pathGraph_adj])
        rw [hdist, SimpleGraph.dist_comm, dist_derivedGraph_inl_inr_zero] at hle
        omega
      · exfalso
        fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] at hadj
        · have hle := hfa.2.2 (.inr 2) (by simp [pathGraph_adj])
          rw [hdist] at hle
          change (derivedGraph G).dist (.inr 0) (.inr 2) ≤ 1 at hle
          rw [dist_derivedGraph_inr_zero_two] at hle
          omega
        · have hle := hfa.2.1 (.inr 2) (by simp [pathGraph_adj])
          rw [hdist, SimpleGraph.dist_comm] at hle
          change (derivedGraph G).dist (.inr 0) (.inr 2) ≤ 1 at hle
          rw [dist_derivedGraph_inr_zero_two] at hle
          omega
        · have hle := hfa.2.1 (.inr 0) (by simp [pathGraph_adj])
          rw [hdist] at hle
          change (derivedGraph G).dist (.inr 0) (.inr 2) ≤ 1 at hle
          rw [dist_derivedGraph_inr_zero_two] at hle
          omega
        · have hle := hfa.2.2 (.inr 0) (by simp [pathGraph_adj])
          rw [hdist, SimpleGraph.dist_comm] at hle
          change (derivedGraph G).dist (.inr 0) (.inr 2) ≤ 1 at hle
          rw [dist_derivedGraph_inr_zero_two] at hle
          omega

/-- The single-edge walk `.inl 0 — .inl 1` in `derivedGraph (⊤ : SimpleGraph (Fin 2))`. -/
def completeTwoEdgeWalk :
    (derivedGraph (⊤ : SimpleGraph (Fin 2))).Walk (.inl 0) (.inl 1) :=
  Walk.cons (by simp) .nil

/-- Definitional expansion of `completeTwoEdgeWalk`. -/
theorem completeTwoEdgeWalk_def :
    completeTwoEdgeWalk = Walk.cons (by simp) .nil := by
  rfl

/-- `completeTwoEdgeWalk` has length `1`. -/
@[simp]
theorem length_completeTwoEdgeWalk : completeTwoEdgeWalk.length = 1 := by
  rfl

/-- `completeTwoEdgeWalk` has support `[.inl 0, .inl 1]`. -/
@[simp]
theorem support_completeTwoEdgeWalk : completeTwoEdgeWalk.support = [.inl 0, .inl 1] := by
  rfl

/-- `completeTwoEdgeWalk` is a maximal geodesic in `derivedGraph (⊤ : SimpleGraph (Fin 2))`. -/
theorem isMaximalGeodesic_completeTwoEdgeWalk : completeTwoEdgeWalk.IsMaximalGeodesic := by
  have huv : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  rw [completeTwoEdgeWalk_def]
  rw [show (Walk.cons (by simp) .nil :
      (derivedGraph (⊤ : SimpleGraph (Fin 2))).Walk (.inl 0) (.inl 1)) =
      Walk.cons ((derivedGraph_adj_inl_inl (⊤ : SimpleGraph (Fin 2)) 0 1).mpr huv) .nil from rfl]
  rw [isMaximalGeodesic_cons_nil_inl_iff huv]
  ext w
  fin_cases w <;> simp

/-- **Derived graph counterexample (maximal geodesic length)**: in `derivedGraph K₂`, the
single-edge walk `completeTwoEdgeWalk` is a maximal geodesic of length `1 ≠ 2`, refuting the
proof claim that all maximal geodesics in `G'` have length `2`. -/
theorem counterexample_derivedGraph_completeTwo_maximal_geodesic_length_ne_two :
    ∃ (a b : Fin 2 ⊕ Fin 3) (p : (derivedGraph (⊤ : SimpleGraph (Fin 2))).Walk a b),
      p.IsMaximalGeodesic ∧ p.length = 1 ∧ p.length ≠ 2 :=
  ⟨.inl 0, .inl 1, completeTwoEdgeWalk, isMaximalGeodesic_completeTwoEdgeWalk,
    length_completeTwoEdgeWalk, by decide⟩

/-- Negation of the universal length-`2` maximal-geodesic claim on `derivedGraph K₂`. -/
theorem not_forall_isMaximalGeodesic_derivedGraph_completeTwo_length_eq_two :
    ¬ ∀ ⦃a b : Fin 2 ⊕ Fin 3⦄ (p : (derivedGraph (⊤ : SimpleGraph (Fin 2))).Walk a b),
        p.IsMaximalGeodesic → p.length = 2 := by
  intro h
  obtain ⟨_, _, p, hp, _, hne⟩ :=
    counterexample_derivedGraph_completeTwo_maximal_geodesic_length_ne_two
  exact hne (h p hp)

/-- Exact geodesic packing number of `derivedGraph K₂`:
`(derivedGraph K₂).geodesicPackingNum = 2`. -/
theorem geodesicPackingNum_derivedGraph_completeTwo :
    (derivedGraph (⊤ : SimpleGraph (Fin 2))).geodesicPackingNum = 2 := by
  classical
  let K2 : SimpleGraph (Fin 2) := ⊤
  refine le_antisymm ?_ ?_
  · have hle := geodesicPackingNum_le_card_div_of_forall_length (G := derivedGraph K2) (d := 1)
      fun _ _ p hp ↦ length_pos_of_isMaximalGeodesic_derivedGraph hp
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle
    omega
  · let w₁ : Σ a b : Fin 2 ⊕ Fin 3, (derivedGraph K2).Walk a b :=
      ⟨.inl 0, .inl 1, completeTwoEdgeWalk⟩
    let w₂ : Σ a b : Fin 2 ⊕ Fin 3, (derivedGraph K2).Walk a b :=
      ⟨.inr 0, .inr 2, derivedGraphXzyWalk K2⟩
    have hne : w₁ ≠ w₂ := fun h ↦ by
      have hfst := congrArg Sigma.fst h
      cases hfst
    let ℱ : Finset (Σ a b : Fin 2 ⊕ Fin 3, (derivedGraph K2).Walk a b) := {w₁, w₂}
    have hpack : (derivedGraph K2).IsGeodesicPacking (ℱ : Set _) := by
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl
        · exact isMaximalGeodesic_completeTwoEdgeWalk
        · exact isMaximalGeodesic_derivedGraphXzyWalk K2
      · intro q₁ hq₁ q₂ hq₂ hq v hv₁ hv₂
        simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hq₁ hq₂
        rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
        · exact hq rfl
        · simp only [w₁, w₂, support_completeTwoEdgeWalk, support_derivedGraphXzyWalk,
            List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
          rcases hv₁ with rfl | rfl <;> rcases hv₂ with hv₂ | hv₂ | hv₂ <;> cases hv₂
        · simp only [w₁, w₂, support_completeTwoEdgeWalk, support_derivedGraphXzyWalk,
            List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
          rcases hv₁ with rfl | rfl | rfl <;> rcases hv₂ with hv₂ | hv₂ <;> cases hv₂
        · exact hq rfl
    have hcard : ℱ.card = 2 := Finset.card_pair hne
    exact hcard ▸ (derivedGraph K2).card_le_geodesicPackingNum hpack

/-- `K₂` has induced $P_3$-packing number `0`. -/
theorem inducedP3PackingNum_completeTwo : (⊤ : SimpleGraph (Fin 2)).inducedP3PackingNum = 0 := by
  have hle := (⊤ : SimpleGraph (Fin 2)).three_mul_inducedP3PackingNum_le_card
  rw [Fintype.card_fin] at hle
  omega

/-- **Derived graph counterexample (packing identity)**:
`(derivedGraph K₂).geodesicPackingNum = 2 ≠ 1 = 1 + K₂.inducedP3PackingNum`, refuting the
unrestricted identity `gpack(G') = 1 + pack_ind^3(G)`. -/
theorem counterexample_derivedGraph_completeTwo_geodesicPackingNum_ne :
    (derivedGraph (⊤ : SimpleGraph (Fin 2))).geodesicPackingNum = 2 ∧
      1 + (⊤ : SimpleGraph (Fin 2)).inducedP3PackingNum = 1 ∧
      (derivedGraph (⊤ : SimpleGraph (Fin 2))).geodesicPackingNum ≠
        1 + (⊤ : SimpleGraph (Fin 2)).inducedP3PackingNum := by
  rw [geodesicPackingNum_derivedGraph_completeTwo, inducedP3PackingNum_completeTwo]
  exact ⟨rfl, rfl, by decide⟩

/-- **Derived graph counterexample (packing lift)**: taking the single-edge walk family
`Ψ = {Walk.cons adj01 .nil}` in `G = K₂`, its lift together with `derivedGraphXzyWalk K₂` forms a
geodesic packing of `derivedGraph K₂`, yet `Ψ` is not an induced $P_3$-packing of `K₂`, refuting
the unrestricted biconditional reading of Lemma `L:NPcomp`. -/
theorem counterexample_derivedGraph_completeTwo_pack_lift_fails :
    (derivedGraph (⊤ : SimpleGraph (Fin 2))).IsGeodesicPacking
      (insert ⟨.inr 0, .inr 2, derivedGraphXzyWalk (⊤ : SimpleGraph (Fin 2))⟩
        (derivedGraphWalkLift (⊤ : SimpleGraph (Fin 2)) ''
          ({⟨0, 1, Walk.cons (by decide) .nil⟩} :
            Set (Σ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Walk u v)))) ∧
    ¬ (⊤ : SimpleGraph (Fin 2)).IsInducedP3Packing
      ({⟨0, 1, Walk.cons (by decide) .nil⟩} :
        Set (Σ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).Walk u v)) := by
  let K2 : SimpleGraph (Fin 2) := ⊤
  let e01 : Σ u v : Fin 2, K2.Walk u v := ⟨0, 1, Walk.cons (by decide) .nil⟩
  let xzy : Σ a b : Fin 2 ⊕ Fin 3, (derivedGraph K2).Walk a b :=
    ⟨.inr 0, .inr 2, derivedGraphXzyWalk K2⟩
  let lifted : Σ a b : Fin 2 ⊕ Fin 3, (derivedGraph K2).Walk a b :=
    ⟨.inl 0, .inl 1, completeTwoEdgeWalk⟩
  have hlift : derivedGraphWalkLift K2 e01 = lifted := by
    rw [derivedGraphWalkLift_apply]
    refine congrArg
      (fun p ↦ (⟨.inl 0, .inl 1, p⟩ : Σ a b : Fin 2 ⊕ Fin 3, (derivedGraph K2).Walk a b))
      (Walk.ext_support ?_)
    rw [Walk.support_copy, Walk.support_map,
      List.map_congr_left (fun x _ ↦ derivedGraphInlEmbedding_toHom_apply K2 x)]
    simp [e01]
  have himg : derivedGraphWalkLift K2 '' ({e01} : Set _) = {lifted} := by
    ext q
    simp only [Set.mem_image, Set.mem_singleton_iff]
    exact ⟨fun ⟨p, hp, heq⟩ ↦ heq ▸ hp ▸ hlift, fun heq ↦ ⟨e01, rfl, heq ▸ hlift⟩⟩
  refine ⟨?_, ?_⟩
  · rw [himg]
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact isMaximalGeodesic_derivedGraphXzyWalk K2
      · obtain rfl := Set.mem_singleton_iff.mp hq
        exact isMaximalGeodesic_completeTwoEdgeWalk
    · intro q₁ hq₁ q₂ hq₂ hq v hv₁ hv₂
      rcases Set.mem_insert_iff.mp hq₁ with rfl | hq₁ <;>
        rcases Set.mem_insert_iff.mp hq₂ with rfl | hq₂
      · exact hq rfl
      · obtain rfl := Set.mem_singleton_iff.mp hq₂
        simp only [lifted, support_derivedGraphXzyWalk, support_completeTwoEdgeWalk,
          List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
        rcases hv₁ with rfl | rfl | rfl <;> rcases hv₂ with hv₂ | hv₂ <;> cases hv₂
      · obtain rfl := Set.mem_singleton_iff.mp hq₁
        simp only [lifted, support_derivedGraphXzyWalk, support_completeTwoEdgeWalk,
          List.mem_cons, List.not_mem_nil, or_false] at hv₁ hv₂
        rcases hv₁ with rfl | rfl <;> rcases hv₂ with hv₂ | hv₂ | hv₂ <;> cases hv₂
      · obtain rfl := Set.mem_singleton_iff.mp hq₁
        obtain rfl := Set.mem_singleton_iff.mp hq₂
        exact hq rfl
  · intro hpack
    have h := (K2.isInducedP3Packing_singleton e01).mp hpack
    simp [e01] at h

end DerivedGraphClarification

/-! ### 2. Sharp Repair of the Derived Graph Reduction under `HasNoAdjacentTrueTwins` -/

section DerivedGraphRepair

/-- Under `G.HasNoAdjacentTrueTwins`, every maximal geodesic in `derivedGraph G` has exact length
`2`. -/
theorem length_eq_two_of_isMaximalGeodesic_derivedGraph {V : Type*} {G : SimpleGraph V}
    (htwin : G.HasNoAdjacentTrueTwins) {a b : V ⊕ Fin 3}
    {p : (derivedGraph G).Walk a b} (hp : p.IsMaximalGeodesic) :
    p.length = 2 := by
  have hle : p.length ≤ 2 :=
    (Walk.isGeodesic_iff.mp hp.isGeodesic).trans_le (dist_derivedGraph_le_two G a b)
  have hpos : 1 ≤ p.length := length_pos_of_isMaximalGeodesic_derivedGraph hp
  by_contra hne
  have hlen1 : p.length = 1 := by omega
  obtain ⟨u, v, -, -, huv, heq⟩ :=
    inl_endpoints_of_isMaximalGeodesic_derivedGraph_length_one hp hlen1
  exact SimpleGraph.hasNoAdjacentTrueTwins_iff.mp htwin u v huv heq

/-- **Sharp characterization**: every maximal geodesic in `derivedGraph G` has length `2` if and
only if `G.HasNoAdjacentTrueTwins`. -/
theorem forall_isMaximalGeodesic_derivedGraph_length_eq_two_iff {V : Type*} (G : SimpleGraph V) :
    (∀ ⦃a b : V ⊕ Fin 3⦄ (p : (derivedGraph G).Walk a b),
      p.IsMaximalGeodesic → p.length = 2) ↔ G.HasNoAdjacentTrueTwins := by
  rw [SimpleGraph.hasNoAdjacentTrueTwins_iff]
  refine ⟨fun h u v huv heq ↦ ?_, fun htwin _ _ p hp ↦
    length_eq_two_of_isMaximalGeodesic_derivedGraph
      (SimpleGraph.hasNoAdjacentTrueTwins_iff.mpr htwin) hp⟩
  let p : (derivedGraph G).Walk (.inl u) (.inl v) :=
    Walk.cons ((derivedGraph_adj_inl_inl G u v).mpr huv) .nil
  have hmax : p.IsMaximalGeodesic := (isMaximalGeodesic_cons_nil_inl_iff huv).mpr heq
  have h2 := h p hmax
  simp [p] at h2

/-- Forward lift of Lemma `L:NPcomp` (unconditional): every induced $P_3$-packing `Ψ` of `G` lifts
with `derivedGraphXzyWalk G` to a geodesic packing of `derivedGraph G`. -/
theorem isGeodesicPacking_derivedGraph_of_isInducedP3Packing {V : Type*} {G : SimpleGraph V}
    {Ψ : Set (Σ u v : V, G.Walk u v)} (hΨ : G.IsInducedP3Packing Ψ) :
    (derivedGraph G).IsGeodesicPacking
      (insert ⟨.inr 0, .inr 2, derivedGraphXzyWalk G⟩ (derivedGraphWalkLift G '' Ψ)) := by
  refine ⟨?_, ?_⟩
  · intro q hq
    rcases Set.mem_insert_iff.mp hq with rfl | ⟨p, hp, rfl⟩
    · exact isMaximalGeodesic_derivedGraphXzyWalk G
    · obtain ⟨hind, hlen⟩ := ((G.isInducedP3Packing_def Ψ).mp hΨ).1 p hp
      exact isMaximalGeodesic_derivedGraphWalkLift hind hlen
  · intro q₁ hq₁ q₂ hq₂ hq w hw₁ hw₂
    rcases Set.mem_insert_iff.mp hq₁ with rfl | ⟨p₁, hp₁, rfl⟩ <;>
      rcases Set.mem_insert_iff.mp hq₂ with rfl | ⟨p₂, hp₂, rfl⟩
    · exact hq rfl
    · simp only [support_derivedGraphXzyWalk, List.mem_cons, List.not_mem_nil, or_false] at hw₁
      rw [support_derivedGraphWalkLift, List.mem_map] at hw₂
      obtain ⟨u, -, rfl⟩ := hw₂
      rcases hw₁ with h | h | h <;> cases h
    · rw [support_derivedGraphWalkLift, List.mem_map] at hw₁
      obtain ⟨u, -, rfl⟩ := hw₁
      simp only [support_derivedGraphXzyWalk, List.mem_cons, List.not_mem_nil, or_false] at hw₂
      rcases hw₂ with h | h | h <;> cases h
    · have hpne : p₁ ≠ p₂ := fun h ↦ hq (congrArg (derivedGraphWalkLift G) h)
      rw [support_derivedGraphWalkLift, List.mem_map] at hw₁ hw₂
      obtain ⟨u₁, hu₁, rfl⟩ := hw₁
      obtain ⟨u₂, hu₂, heq⟩ := hw₂
      obtain rfl : u₂ = u₁ := Sum.inl_injective heq
      exact ((G.isInducedP3Packing_def Ψ).mp hΨ).2 hp₁ hp₂ hpne u₂ hu₁ hu₂

/-- **Repaired Lemma `L:NPcomp`**: when `G.HasNoAdjacentTrueTwins`, a family `Ψ` of walks in `G`
is an induced $P_3$-packing of `G` iff its lift together with `derivedGraphXzyWalk G` is a
geodesic packing of `derivedGraph G`. -/
theorem isInducedP3Packing_iff_isGeodesicPacking_derivedGraph {V : Type*} {G : SimpleGraph V}
    (htwin : G.HasNoAdjacentTrueTwins) (Ψ : Set (Σ u v : V, G.Walk u v)) :
    G.IsInducedP3Packing Ψ ↔
      (derivedGraph G).IsGeodesicPacking
        (insert ⟨.inr 0, .inr 2, derivedGraphXzyWalk G⟩ (derivedGraphWalkLift G '' Ψ)) := by
  refine ⟨isGeodesicPacking_derivedGraph_of_isInducedP3Packing, fun hpack ↦ ?_⟩
  rw [G.isInducedP3Packing_def]
  refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hpne w hw₁ hw₂ ↦ ?_⟩
  · have hmax : (derivedGraphWalkLift G p).2.2.IsMaximalGeodesic :=
      hpack.1 (derivedGraphWalkLift G p) (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩)
    have hlen : p.2.2.length = 2 := by
      rw [← length_derivedGraphWalkLift G p]
      exact length_eq_two_of_isMaximalGeodesic_derivedGraph htwin hmax
    have hmax' : (p.2.2.map (derivedGraphInlEmbedding G).toHom).IsMaximalGeodesic := by
      rw [derivedGraphWalkLift_apply, isMaximalGeodesic_copy_iff] at hmax
      exact hmax
    have hind : p.2.2.IsInducedPath := by
      have hmap :=
        Walk.isInducedPath_of_length_eq_dist _ (Walk.isGeodesic_iff.mp hmax'.isGeodesic)
      rwa [Walk.isInducedPath_map_embedding_iff (derivedGraphInlEmbedding G)] at hmap
    exact ⟨hind, hlen⟩
  · have hqne : derivedGraphWalkLift G p₁ ≠ derivedGraphWalkLift G p₂ :=
      fun h ↦ hpne (derivedGraphWalkLift_injective G h)
    have hm₁ : (.inl w : V ⊕ Fin 3) ∈ (derivedGraphWalkLift G p₁).2.2.support := by
      rw [support_derivedGraphWalkLift]
      exact List.mem_map_of_mem hw₁
    have hm₂ : (.inl w : V ⊕ Fin 3) ∈ (derivedGraphWalkLift G p₂).2.2.support := by
      rw [support_derivedGraphWalkLift]
      exact List.mem_map_of_mem hw₂
    exact hpack.2 (Set.mem_insert_of_mem _ ⟨p₁, hp₁, rfl⟩)
      (Set.mem_insert_of_mem _ ⟨p₂, hp₂, rfl⟩) hqne (.inl w) hm₁ hm₂

/-- Unconditional packing lower bound:
`1 + G.inducedP3PackingNum ≤ (derivedGraph G).geodesicPackingNum` for every finite graph `G`. -/
theorem one_add_inducedP3PackingNum_le_geodesicPackingNum_derivedGraph {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    1 + G.inducedP3PackingNum ≤ (derivedGraph G).geodesicPackingNum := by
  classical
  obtain ⟨Ψ, hΨcard, hΨ⟩ := G.exists_finset_card_eq_inducedP3PackingNum
  let xzy : Σ a b : V ⊕ Fin 3, (derivedGraph G).Walk a b :=
    ⟨.inr 0, .inr 2, derivedGraphXzyWalk G⟩
  let emb : (Σ u v : V, G.Walk u v) ↪ Σ a b : V ⊕ Fin 3, (derivedGraph G).Walk a b :=
    ⟨derivedGraphWalkLift G, derivedGraphWalkLift_injective G⟩
  let ℱ : Finset (Σ a b : V ⊕ Fin 3, (derivedGraph G).Walk a b) := insert xzy (Ψ.map emb)
  have hxzy_not_mem : xzy ∉ Ψ.map emb := by
    intro hmem
    rw [Finset.mem_map] at hmem
    obtain ⟨p, -, hp⟩ := hmem
    have hfst := congrArg Sigma.fst hp
    change (derivedGraphWalkLift G p).1 = .inr 0 at hfst
    rw [derivedGraphWalkLift_apply] at hfst
    cases hfst
  have hcard : ℱ.card = 1 + G.inducedP3PackingNum := by
    rw [Finset.card_insert_of_notMem hxzy_not_mem, Finset.card_map, hΨcard, add_comm]
  have hcoe :
      (ℱ : Set (Σ a b : V ⊕ Fin 3, (derivedGraph G).Walk a b)) =
        insert xzy (derivedGraphWalkLift G '' (Ψ : Set _)) := by
    ext q
    simp [ℱ, emb]
  have hpack : (derivedGraph G).IsGeodesicPacking (ℱ : Set _) := by
    rw [hcoe]
    exact isGeodesicPacking_derivedGraph_of_isInducedP3Packing hΨ
  exact hcard ▸ (derivedGraph G).card_le_geodesicPackingNum hpack

private lemma support_subset_inl_of_inr_one_not_mem {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V ⊕ Fin 3} (w : (derivedGraph G).Walk a b),
      1 ≤ w.length → (.inr 1 : V ⊕ Fin 3) ∉ w.support →
      ∀ c ∈ w.support, ∃ x : V, c = .inl x
  | _, _, .nil, hlen, _ => by simp at hlen
  | a, b, .cons hadj .nil, _, hnot => fun c hc ↦ by
    have ha_ne : a ≠ .inr 1 := fun h ↦ hnot (h ▸ Walk.start_mem_support _)
    have hb_ne : b ≠ .inr 1 := fun h ↦ hnot (h ▸ Walk.end_mem_support _)
    have inl_of_adj_ne : ∀ {x y : V ⊕ Fin 3}, (derivedGraph G).Adj x y →
        x ≠ .inr 1 → y ≠ .inr 1 → ∃ u : V, x = .inl u := by
      rintro (u | i) (v | j) hadj' hx hy
      · exact ⟨u, rfl⟩
      · rw [derivedGraph_adj_inl_inr] at hadj'; exact absurd (congrArg Sum.inr hadj') hy
      · rw [derivedGraph_adj_inr_inl] at hadj'; exact absurd (congrArg Sum.inr hadj') hx
      · fin_cases i <;> fin_cases j <;> simp [pathGraph_adj] at hadj'
        all_goals first | exact absurd rfl hx | exact absurd rfl hy
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact inl_of_adj_ne hadj ha_ne hb_ne
    · exact inl_of_adj_ne hadj.symm hb_ne ha_ne
  | a, _, .cons (v := m) hadj (.cons hadj₂ w''), _, hnot => fun c hc ↦ by
    have ha_ne : a ≠ .inr 1 := fun h ↦ hnot (h ▸ Walk.start_mem_support _)
    have hw'_not : (.inr 1 : V ⊕ Fin 3) ∉ (Walk.cons hadj₂ w'').support :=
      fun h ↦ hnot (Walk.support_cons _ _ ▸ List.mem_cons_of_mem _ h)
    have hw'_len : 1 ≤ (Walk.cons hadj₂ w'').length := by simp
    have ih :=
      support_subset_inl_of_inr_one_not_mem (Walk.cons hadj₂ w'') hw'_len hw'_not
    rw [Walk.support_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · obtain ⟨v, hv⟩ := ih m (Walk.start_mem_support (Walk.cons hadj₂ w''))
      rcases c with u | i
      · exact ⟨u, rfl⟩
      · rw [hv, derivedGraph_adj_inr_inl] at hadj
        exact absurd (congrArg Sum.inr hadj) ha_ne
    · exact ih c hc

private def unliftWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : (derivedGraph G).Walk (.inl u) (.inl v)),
      (∀ c ∈ w.support, ∃ x : V, c = .inl x) → G.Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons (v := .inl _) hadj w', h =>
    .cons ((derivedGraph_adj_inl_inl G _ _).mp hadj)
      (unliftWalk w' fun c hc ↦ h c (List.mem_cons_of_mem _ hc))
  | _, _, .cons (v := .inr j) _ _, h =>
    False.elim <| by
      obtain ⟨x, hx⟩ := h (.inr j) (by simp)
      cases hx

private lemma support_unliftWalk {V : Type*} {G : SimpleGraph V} :
    ∀ {u v : V} (w : (derivedGraph G).Walk (.inl u) (.inl v))
      (h : ∀ c ∈ w.support, ∃ x : V, c = .inl x),
      (unliftWalk w h).support.map Sum.inl = w.support
  | _, _, .nil, _ => by simp [unliftWalk]
  | _, _, .cons (v := .inl _) hadj w', h => by
    simp only [unliftWalk, Walk.support_cons, List.map_cons]
    congr 1
    exact support_unliftWalk w' _
  | _, _, .cons (v := .inr j) _ _, h =>
    False.elim <| by
      obtain ⟨x, hx⟩ := h (.inr j) (by simp)
      cases hx

private def unliftSigmaWalk {V : Type*} {G : SimpleGraph V} :
    (q : Σ a b : V ⊕ Fin 3, (derivedGraph G).Walk a b) →
    (∀ c ∈ q.2.2.support, ∃ x : V, c = .inl x) →
    Σ u v : V, G.Walk u v
  | ⟨.inl u, .inl v, w⟩, h => ⟨u, v, unliftWalk w h⟩
  | ⟨.inr i, _, w⟩, h => False.elim <| by
    obtain ⟨x, hx⟩ := h (.inr i) w.start_mem_support
    cases hx
  | ⟨_, .inr j, w⟩, h => False.elim <| by
    obtain ⟨x, hx⟩ := h (.inr j) w.end_mem_support
    cases hx

private lemma derivedGraphWalkLift_unliftSigmaWalk {V : Type*} {G : SimpleGraph V}
    (q : Σ a b : V ⊕ Fin 3, (derivedGraph G).Walk a b)
    (hq : ∀ c ∈ q.2.2.support, ∃ x : V, c = .inl x) :
    derivedGraphWalkLift G (unliftSigmaWalk q hq) = q := by
  rcases q with ⟨a, b, w⟩
  rcases a with u | i
  · rcases b with v | j
    · simp only [unliftSigmaWalk, derivedGraphWalkLift_apply]
      congr 1
      refine congrArg
        (fun p ↦ (⟨.inl v, p⟩ : Σ b : V ⊕ Fin 3, (derivedGraph G).Walk (.inl u) b))
        (Walk.ext_support ?_)
      rw [Walk.support_copy, Walk.support_map,
        List.map_congr_left (fun x _ ↦ derivedGraphInlEmbedding_toHom_apply G x)]
      exact support_unliftWalk w hq
    · obtain ⟨x, hx⟩ := hq (.inr j) w.end_mem_support
      cases hx
  · obtain ⟨x, hx⟩ := hq (.inr i) w.start_mem_support
    cases hx

/-- Under `G.HasNoAdjacentTrueTwins`,
`(derivedGraph G).geodesicPackingNum = 1 + G.inducedP3PackingNum` for every finite graph `G`. -/
theorem geodesicPackingNum_derivedGraph_eq {V : Type*} [Finite V] {G : SimpleGraph V}
    (htwin : G.HasNoAdjacentTrueTwins) :
    (derivedGraph G).geodesicPackingNum = 1 + G.inducedP3PackingNum := by
  classical
  refine le_antisymm ?_ (one_add_inducedP3PackingNum_le_geodesicPackingNum_derivedGraph G)
  obtain ⟨ℱ, hℱcard, hℱ⟩ := (derivedGraph G).exists_finset_card_eq_geodesicPackingNum
  let ℱz := ℱ.filter fun q ↦ (.inr 1 : V ⊕ Fin 3) ∈ q.2.2.support
  let ℱG := ℱ.filter fun q ↦ (.inr 1 : V ⊕ Fin 3) ∉ q.2.2.support
  have hsum : ℱ.card = ℱz.card + ℱG.card :=
    (Finset.card_filter_add_card_filter_not (s := ℱ)
      (p := fun q ↦ (.inr 1 : V ⊕ Fin 3) ∈ q.2.2.support)).symm
  have hFz_le : ℱz.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro q₁ hq₁ q₂ hq₂
    simp only [ℱz, Finset.mem_filter] at hq₁ hq₂
    by_contra hne
    exact hℱ.2 hq₁.1 hq₂.1 hne (.inr 1) hq₁.2 hq₂.2
  have h_inl : ∀ q : {q // q ∈ ℱG}, ∀ c ∈ q.1.2.2.support, ∃ x : V, c = .inl x := by
    rintro ⟨q, hq⟩
    simp only [ℱG, Finset.mem_filter] at hq
    have hlen : q.2.2.length = 2 :=
      length_eq_two_of_isMaximalGeodesic_derivedGraph htwin (hℱ.1 q hq.1)
    exact support_subset_inl_of_inr_one_not_mem q.2.2 (by omega) hq.2
  let toBase : {q // q ∈ ℱG} → Σ u v : V, G.Walk u v := fun q ↦ unliftSigmaWalk q.1 (h_inl q)
  have htoBase_lift : ∀ q : {q // q ∈ ℱG}, derivedGraphWalkLift G (toBase q) = q.1 :=
    fun q ↦ derivedGraphWalkLift_unliftSigmaWalk q.1 (h_inl q)
  have htoBase_inj : Function.Injective toBase := fun q₁ q₂ heq ↦ by
    have hq := (htoBase_lift q₁).symm.trans (congrArg (derivedGraphWalkLift G) heq |>.trans
      (htoBase_lift q₂))
    exact Subtype.ext hq
  let Ψ : Finset (Σ u v : V, G.Walk u v) := ℱG.attach.image toBase
  have hΨ_card : Ψ.card = ℱG.card := by
    rw [Finset.card_image_of_injective _ htoBase_inj, Finset.card_attach]
  have hΨ_pack : G.IsInducedP3Packing (Ψ : Set _) := by
    rw [G.isInducedP3Packing_def]
    refine ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hpne w hw₁ hw₂ ↦ ?_⟩
    · simp only [Ψ, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_attach, true_and] at hp
      obtain ⟨⟨q, hq⟩, rfl⟩ := hp
      have hq_mem : q ∈ ℱ := (Finset.mem_filter.mp hq).1
      have hq_max : q.2.2.IsMaximalGeodesic := hℱ.1 q hq_mem
      have hlift_eq := htoBase_lift ⟨q, hq⟩
      have hmax_lift : (derivedGraphWalkLift G (toBase ⟨q, hq⟩)).2.2.IsMaximalGeodesic := by
        rw [hlift_eq]
        exact hq_max
      have hlen : (toBase ⟨q, hq⟩).2.2.length = 2 := by
        rw [← length_derivedGraphWalkLift G (toBase ⟨q, hq⟩)]
        exact length_eq_two_of_isMaximalGeodesic_derivedGraph htwin hmax_lift
      have hmax' :
          ((toBase ⟨q, hq⟩).2.2.map (derivedGraphInlEmbedding G).toHom).IsMaximalGeodesic := by
        rw [derivedGraphWalkLift_apply, isMaximalGeodesic_copy_iff] at hmax_lift
        exact hmax_lift
      have hind : (toBase ⟨q, hq⟩).2.2.IsInducedPath := by
        have hmap :=
          Walk.isInducedPath_of_length_eq_dist _ (Walk.isGeodesic_iff.mp hmax'.isGeodesic)
        rwa [Walk.isInducedPath_map_embedding_iff (derivedGraphInlEmbedding G)] at hmap
      exact ⟨hind, hlen⟩
    · simp only [Ψ, Finset.coe_image, Set.mem_image, Finset.mem_coe,
        Finset.mem_attach, true_and] at hp₁ hp₂
      obtain ⟨⟨q₁, hq₁⟩, rfl⟩ := hp₁
      obtain ⟨⟨q₂, hq₂⟩, rfl⟩ := hp₂
      have hqne : q₁ ≠ q₂ := fun h ↦ by
        apply hpne
        congr 1
        exact Subtype.ext h
      have hw₁' : (.inl w : V ⊕ Fin 3) ∈ q₁.2.2.support := by
        have hq₁_eq : q₁ = derivedGraphWalkLift G (toBase ⟨q₁, hq₁⟩) :=
          (htoBase_lift ⟨q₁, hq₁⟩).symm
        rw [hq₁_eq, support_derivedGraphWalkLift]
        exact List.mem_map_of_mem hw₁
      have hw₂' : (.inl w : V ⊕ Fin 3) ∈ q₂.2.2.support := by
        have hq₂_eq : q₂ = derivedGraphWalkLift G (toBase ⟨q₂, hq₂⟩) :=
          (htoBase_lift ⟨q₂, hq₂⟩).symm
        rw [hq₂_eq, support_derivedGraphWalkLift]
        exact List.mem_map_of_mem hw₂
      exact hℱ.2 (Finset.mem_filter.mp hq₁).1 (Finset.mem_filter.mp hq₂).1 hqne
        (.inl w) hw₁' hw₂'
  have hΨ_le : Ψ.card ≤ G.inducedP3PackingNum := G.card_le_inducedP3PackingNum hΨ_pack
  omega

/-- **Sharp repair of `L:NPcomp`**: if `G.HasNoAdjacentTrueTwins` on a finite graph `G`, then
every maximal geodesic in `derivedGraph G` has length `2` and
`(derivedGraph G).geodesicPackingNum = 1 + G.inducedP3PackingNum`. -/
theorem hasNoAdjacentTrueTwins_derivedGraph_repair {V : Type*} [Finite V] {G : SimpleGraph V}
    (htwin : G.HasNoAdjacentTrueTwins) :
    (∀ ⦃a b : V ⊕ Fin 3⦄ (p : (derivedGraph G).Walk a b),
        p.IsMaximalGeodesic → p.length = 2) ∧
      (derivedGraph G).geodesicPackingNum = 1 + G.inducedP3PackingNum :=
  ⟨fun _ _ _ hp ↦ length_eq_two_of_isMaximalGeodesic_derivedGraph htwin hp,
    geodesicPackingNum_derivedGraph_eq htwin⟩

/-- Every triangle-free graph (`G.CliqueFree 3`) in which every edge has an endpoint of degree at
least `2` (no $K_2$ components) has no adjacent true twins. -/
theorem hasNoAdjacentTrueTwins_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3)
    (hdeg : ∀ u v : V, G.Adj u v → (∃ w, G.Adj u w ∧ w ≠ v) ∨ (∃ w, G.Adj v w ∧ w ≠ u)) :
    G.HasNoAdjacentTrueTwins := by
  classical
  rw [SimpleGraph.hasNoAdjacentTrueTwins_iff_exists_diff]
  intro u v hadj
  have htri : ∀ {a b c : V}, G.Adj a b → G.Adj a c → ¬ G.Adj b c := fun {a b c} hab hac hbc ↦ by
    have hab_ne : a ≠ b := hab.ne
    have hac_ne : a ≠ c := hac.ne
    have hbc_ne : b ≠ c := hbc.ne
    have hclique : G.IsNClique 3 ({a, b, c} : Finset V) := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hab
        · exact hac
        · exact hab.symm
        · exact absurd rfl hxy
        · exact hbc
        · exact hac.symm
        · exact hbc.symm
        · exact absurd rfl hxy
      · rw [Finset.card_insert_of_notMem (by simp [hab_ne, hac_ne]), Finset.card_pair hbc_ne]
    exact hcf {a, b, c} hclique
  rcases hdeg u v hadj with ⟨w, huw, hwv⟩ | ⟨w, hvw, hwu⟩
  · exact ⟨w, Or.inl ⟨huw, hwv, htri hadj huw⟩⟩
  · exact ⟨w, Or.inr ⟨hvw, hwu, htri hadj.symm hvw⟩⟩

/-- Every finite bipartite graph without $K_2$ components satisfies the sharp repair for
`derivedGraph G`. -/
theorem bipartite_noK2_derivedGraph_repair {V : Type*} [Finite V] {G : SimpleGraph V}
    (hbip : G.IsBipartite)
    (hdeg : ∀ u v : V, G.Adj u v → (∃ w, G.Adj u w ∧ w ≠ v) ∨ (∃ w, G.Adj v w ∧ w ≠ u)) :
    (∀ ⦃a b : V ⊕ Fin 3⦄ (p : (derivedGraph G).Walk a b),
        p.IsMaximalGeodesic → p.length = 2) ∧
      (derivedGraph G).geodesicPackingNum = 1 + G.inducedP3PackingNum :=
  hasNoAdjacentTrueTwins_derivedGraph_repair
    (SimpleGraph.hasNoAdjacentTrueTwins_of_isBipartite_of_forall_adj_exists_nontrivial hbip hdeg)

end DerivedGraphRepair

/-! ### 3. Diagonal Grid Boundary Geodesics and Sharp Repairs (`lem:explicit-path`) -/

section DiagonalGridClarification

/-- Explicit vertex `(a, b)` in the $2$-dimensional diagonal grid $P_2 \boxtimes P_5$. -/
def diagGrid25Vert (a : Fin 2) (b : Fin 5) : ∀ i : Fin 2, Fin (![2, 5] i)
  | 0 => a
  | 1 => b

/-- Definitional expansion of `diagGrid25Vert`. -/
theorem diagGrid25Vert_def (a : Fin 2) (b : Fin 5) (i : Fin 2) :
    diagGrid25Vert a b i = match i with | 0 => a | 1 => b := by
  rfl

/-- Coordinate `0` of `diagGrid25Vert a b` is `a`. -/
@[simp]
theorem diagGrid25Vert_zero (a : Fin 2) (b : Fin 5) : diagGrid25Vert a b 0 = a := by
  rfl

/-- Coordinate `1` of `diagGrid25Vert a b` is `b`. -/
@[simp]
theorem diagGrid25Vert_one (a : Fin 2) (b : Fin 5) : diagGrid25Vert a b 1 = b := by
  rfl

/-- Exact distance formula between two vertices of $P_2 \boxtimes P_5$. -/
theorem dist_diagonalGrid_diagGrid25Vert (a₁ a₂ : Fin 2) (b₁ b₂ : Fin 5) :
    (diagonalGrid ![2, 5]).dist (diagGrid25Vert a₁ b₁) (diagGrid25Vert a₂ b₂) =
      max (Int.natAbs ((a₁ : ℤ) - (a₂ : ℤ))) (Int.natAbs ((b₁ : ℤ) - (b₂ : ℤ))) := by
  rw [dist_diagonalGrid_eq_iSup_natAbs (fun i ↦ by fin_cases i <;> decide)]
  let f : Fin 2 → ℕ :=
    fun i ↦ Int.natAbs ((diagGrid25Vert a₁ b₁ i : ℤ) - (diagGrid25Vert a₂ b₂ i : ℤ))
  change ⨆ i, f i = _
  refine le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp [f]) ?_
  exact max_le (le_ciSup (Finite.bddAbove_range f) 0) (le_ciSup (Finite.bddAbove_range f) 1)

/-- **Diagonal grid distance-mismatch counterexample (Lemma 4.2 / `lem:explicit-path` without the
`v3` distance hypothesis)**: in $P_2 \boxtimes P_5$ (`d = ![2, 5]`, `i = 0`), the opposite
boundary vertices `(0, 0)` and `(1, 4)` satisfy `(x 0).1 = 0` and `(y 0).1 = d 0 - 1 = 1`, yet
`(diagonalGrid ![2, 5]).dist x y = 4 ≠ 1`, so no geodesic of length `d 0 - 1 = 1` connects them. -/
theorem counterexample_diagonalGrid_explicit_path_dist :
    (∀ i : Fin 2, 2 ≤ ![2, 5] i) ∧
      (diagGrid25Vert 0 0 0).val = 0 ∧
      (diagGrid25Vert 1 4 0).val = ![2, 5] 0 - 1 ∧
      (diagonalGrid ![2, 5]).dist (diagGrid25Vert 0 0) (diagGrid25Vert 1 4) = 4 ∧
      (diagonalGrid ![2, 5]).dist (diagGrid25Vert 0 0) (diagGrid25Vert 1 4) ≠ ![2, 5] 0 - 1 ∧
      ¬ ∃ p : (diagonalGrid ![2, 5]).Walk (diagGrid25Vert 0 0) (diagGrid25Vert 1 4),
          p.IsMaximalGeodesic ∧ p.length = ![2, 5] 0 - 1 := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, rfl, rfl, ?_, ?_, ?_⟩
  · rw [dist_diagonalGrid_diagGrid25Vert]
    decide
  · rw [dist_diagonalGrid_diagGrid25Vert]
    decide
  · rintro ⟨p, hp, hlen⟩
    have hdist :
        p.length = (diagonalGrid ![2, 5]).dist (diagGrid25Vert 0 0) (diagGrid25Vert 1 4) :=
      Walk.isGeodesic_iff.mp hp.isGeodesic
    rw [dist_diagonalGrid_diagGrid25Vert] at hdist
    have hd4 :
        max (Int.natAbs (((0 : Fin 2) : ℤ) - ((1 : Fin 2) : ℤ)))
          (Int.natAbs (((0 : Fin 5) : ℤ) - ((4 : Fin 5) : ℤ))) = 4 := by decide
    have hd1 : (![2, 5] : Fin 2 → ℕ) 0 - 1 = 1 := rfl
    omega

/-- **Diagonal grid non-maximality counterexample (Lemma 4.2 / `lem:explicit-path`,
`arXiv:2210.15325v3`)**: in $P_2 \boxtimes P_5$ (`d = ![2, 5]`, `i = 0`), even though `(0, 0)` and
`(1, 1)` satisfy `(x 0).1 = 0`, `(y 0).1 = d 0 - 1 = 1`, and the `v3` distance hypothesis
`dist (0, 0) (1, 1) = 1 = d 0 - 1`, no maximal geodesic connects `(0, 0)` to `(1, 1)` because
extending `(1, 1)` to `(1, 2)` increases distance to `2 > 1`. -/
theorem counterexample_diagonalGrid_explicit_path_not_maximal :
    (∀ i : Fin 2, 2 ≤ ![2, 5] i) ∧
      (diagGrid25Vert 0 0 0).val = 0 ∧
      (diagGrid25Vert 1 1 0).val = ![2, 5] 0 - 1 ∧
      (diagonalGrid ![2, 5]).dist (diagGrid25Vert 0 0) (diagGrid25Vert 1 1) = ![2, 5] 0 - 1 ∧
      ¬ ∃ p : (diagonalGrid ![2, 5]).Walk (diagGrid25Vert 0 0) (diagGrid25Vert 1 1),
          p.IsMaximalGeodesic := by
  refine ⟨fun i ↦ by fin_cases i <;> decide, rfl, rfl, ?_, ?_⟩
  · rw [dist_diagonalGrid_diagGrid25Vert]
    rfl
  · rintro ⟨p, hp⟩
    have hadj : (diagonalGrid ![2, 5]).Adj (diagGrid25Vert 1 1) (diagGrid25Vert 1 2) := by
      rw [diagonalGrid_adj]
      refine ⟨fun heq ↦ ?_, fun i ↦ ?_⟩
      · have h1 := congrFun heq 1
        revert h1
        decide
      · fin_cases i
        · left; rfl
        · right; rw [pathGraph_adj]; left; rfl
    have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.2 (diagGrid25Vert 1 2) hadj
    rw [dist_diagonalGrid_diagGrid25Vert, dist_diagonalGrid_diagGrid25Vert] at hle
    revert hle
    decide

/-- Refutation of the distance-unconstrained boundary claim of Lemma 4.2 (`lem:explicit-path`,
as phrased in `arXiv:2210.15325v1`; see `counterexample_diagonalGrid_explicit_path_not_maximal` for
the `arXiv:2210.15325v3` counterexample with `dist x y = d i - 1`). -/
theorem counterexample_diagonalGrid_explicit_path_verbatim_fails :
    ∃ (r : ℕ) (d : Fin r → ℕ) (x y : ∀ j, Fin (d j)) (i : Fin r),
      2 ≤ r ∧ (∀ j, 2 ≤ d j) ∧ (x i).val = 0 ∧ (y i).val = d i - 1 ∧
        ¬ ∃ p : (diagonalGrid d).Walk x y, p.IsMaximalGeodesic ∧ p.length = d i - 1 :=
  ⟨2, ![2, 5], diagGrid25Vert 0 0, diagGrid25Vert 1 4, 0, le_rfl,
    counterexample_diagonalGrid_explicit_path_dist.1, rfl, rfl,
    counterexample_diagonalGrid_explicit_path_dist.2.2.2.2.2⟩

/-- **Sharp repair of Lemma `lem:explicit-path` (necessary and sufficient criterion)**: restated
from `exists_isMaximalGeodesic_diagonalGrid_length_sub_one_iff` in `DiagonalGrids.lean`. -/
theorem diagonalGrid_explicit_path_iff_repair {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 2 ≤ d j)
    {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1) :
    (∃ p : (diagonalGrid d).Walk x y, p.IsMaximalGeodesic ∧ p.length = d i - 1) ↔
      ∀ j : Fin r,
        (pathGraph (d j)).dist (x j) (y j) < d i - 1 ∨
          ((pathGraph (d j)).dist (x j) (y j) = d i - 1 ∧
            (((x j).val = 0 ∧ (y j).val = d j - 1) ∨
              ((x j).val = d j - 1 ∧ (y j).val = 0))) :=
  exists_isMaximalGeodesic_diagonalGrid_length_sub_one_iff hd i hx hy

/-- **Sharp repair 1 of Lemma `lem:explicit-path` (equal off-axis coordinates)**: restated from
`exists_isMaximalGeodesic_diagonalGrid_of_coord_eq` in `DiagonalGrids.lean`. -/
theorem diagonalGrid_explicit_path_coord_eq_repair {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 2 ≤ d j)
    {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1)
    (heq : ∀ j, j ≠ i → x j = y j) :
    ∃ p : (diagonalGrid d).Walk x y, p.IsMaximalGeodesic ∧ p.length = d i - 1 :=
  exists_isMaximalGeodesic_diagonalGrid_of_coord_eq hd i hx hy heq

/-- **Sharp repair 2 of Lemma `lem:explicit-path` (longest factor coordinate)**: restated from
`exists_isMaximalGeodesic_diagonalGrid_of_le` in `DiagonalGrids.lean`. -/
theorem diagonalGrid_explicit_path_max_coord_repair {r : ℕ} {d : Fin r → ℕ} (hd : ∀ j, 2 ≤ d j)
    {x y : ∀ j, Fin (d j)} (i : Fin r) (hx : (x i).val = 0) (hy : (y i).val = d i - 1)
    (hmax : ∀ j, d j ≤ d i) :
    ∃ p : (diagonalGrid d).Walk x y, p.IsMaximalGeodesic ∧ p.length = d i - 1 :=
  exists_isMaximalGeodesic_diagonalGrid_of_le hd i hx hy hmax

/-- Positive contrast witness on $P_2 \boxtimes P_5$ confirming both repairs: `(0, 0)` and
`(1, 0)` admit a maximal geodesic of length `d 0 - 1 = 1` (via
`diagonalGrid_explicit_path_coord_eq_repair`), and `(0, 0)` and `(1, 4)` admit a maximal geodesic
along the longest axis `i = 1` of length `d 1 - 1 = 4` (via
`diagonalGrid_explicit_path_max_coord_repair`). -/
theorem diagonalGrid25_repaired_existence_witness :
    (∃ p : (diagonalGrid ![2, 5]).Walk (diagGrid25Vert 0 0) (diagGrid25Vert 1 0),
        p.IsMaximalGeodesic ∧ p.length = ![2, 5] 0 - 1) ∧
      (∃ p : (diagonalGrid ![2, 5]).Walk (diagGrid25Vert 0 0) (diagGrid25Vert 1 4),
        p.IsMaximalGeodesic ∧ p.length = ![2, 5] 1 - 1) := by
  refine ⟨diagonalGrid_explicit_path_coord_eq_repair (fun i ↦ by fin_cases i <;> decide)
      0 rfl rfl fun j hj ↦ ?_,
    diagonalGrid_explicit_path_max_coord_repair (fun i ↦ by fin_cases i <;> decide)
      1 rfl rfl fun j ↦ by fin_cases j <;> decide⟩
  fin_cases j
  · exact absurd rfl hj
  · rfl

end DiagonalGridClarification

/-! ### 4. End-Support Leaf Count and `K₂` Counterexample (`lem:treepacking`) -/

section TreePackingClarification

private lemma isLeaf_pathGraph_two (v : Fin 2) : (pathGraph 2).IsLeaf v := by
  fin_cases v
  · exact ⟨1, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩
  · exact ⟨0, by decide, fun w hw ↦ by fin_cases w <;> simp_all [pathGraph_adj]⟩

/-- **End-support counterexample (Lemma 3.3 / `lem:treepacking`)**: on `K₂ = pathGraph 2`, `T` is a
tree with no vertices of degree `2` and `0` is an end-support vertex, yet
`(K₂.leafNeighbors 0).ncard = 1 < 2`, refuting the proof claim `s ≥ 2` and the existence of
distinct leaf neighbors `u₁ ≠ u₂` forming a geodesic `u₁ — u — u₂`. -/
theorem counterexample_treepacking_completeTwo :
    (pathGraph 2).IsTree ∧
      (∀ v : Fin 2, ((pathGraph 2).neighborSet v).ncard ≠ 2) ∧
      (pathGraph 2).IsEndSupportVertex 0 ∧
      ((pathGraph 2).leafNeighbors 0).ncard = 1 ∧
      ¬ 2 ≤ ((pathGraph 2).leafNeighbors 0).ncard ∧
      ¬ ∃ u₁ u₂ : Fin 2,
          u₁ ∈ (pathGraph 2).leafNeighbors 0 ∧ u₂ ∈ (pathGraph 2).leafNeighbors 0 ∧ u₁ ≠ u₂ := by
  have htree : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
  have hdeg2 : ∀ v : Fin 2, ((pathGraph 2).neighborSet v).ncard ≠ 2 := fun v ↦ by
    rw [isLeaf_iff_ncard_neighborSet_eq_one.mp (isLeaf_pathGraph_two v)]
    decide
  have hln : (pathGraph 2).leafNeighbors 0 = {1} := by
    ext w
    simp only [mem_leafNeighbors_iff, Set.mem_singleton_iff]
    fin_cases w
    · exact ⟨fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h (by decide)⟩
    · exact ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, isLeaf_pathGraph_two 1⟩⟩
  have hend : (pathGraph 2).IsEndSupportVertex 0 := by
    rw [isEndSupportVertex_iff]
    refine ⟨⟨1, by decide, isLeaf_pathGraph_two 1⟩, fun x hx y hy ↦ ?_⟩
    fin_cases x <;> fin_cases y
    · exact absurd hx.1 (by decide)
    · exact absurd hx.1 (by decide)
    · exact absurd hy.1 (by decide)
    · rfl
  have hncard : ((pathGraph 2).leafNeighbors 0).ncard = 1 := by
    rw [hln, Set.ncard_singleton]
  refine ⟨htree, hdeg2, hend, hncard, by omega, ?_⟩
  rintro ⟨u₁, u₂, hu₁, hu₂, hne⟩
  rw [hln, Set.mem_singleton_iff] at hu₁ hu₂
  exact hne (hu₁.trans hu₂.symm)

/-- **Sharp repair 1 of `lem:treepacking`**: the cardinality identity
`gpack(T) = gpack(T - {u, u₁, ..., u_s}) + 1` holds unconditionally for all finite trees `T` with no
degree-`2` vertices and every end-support vertex `u` (including `K₂` where the complement is empty).
-/
theorem treepacking_eraseEndSupport_card_repair {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2)
    {u : V} (hu : T.IsEndSupportVertex u) :
    T.geodesicPackingNum =
      (T.induce (insert u (T.leafNeighbors u))ᶜ).geodesicPackingNum + 1 := by
  classical
  let R : Set V := (insert u (T.leafNeighbors u))ᶜ
  obtain ⟨ℓ, huℓ, hℓ⟩ := (isEndSupportVertex_iff.mp hu).1
  have hu_ne_ℓ : u ≠ ℓ := T.ne_of_adj huℓ
  have h2V : 2 ≤ Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr ⟨⟨u, ℓ, hu_ne_ℓ⟩⟩
  rcases Nat.lt_or_ge (Nat.card V) 3 with hlt | h3
  · have hcard2 : Nat.card V = 2 := by omega
    let _ : Fintype V := Fintype.ofFinite V
    have huniv : ({u, ℓ} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _
        (by rw [Finset.card_pair hu_ne_ℓ, ← Nat.card_eq_fintype_card]; exact hcard2.symm)
    have hR_empty : R = ∅ := by
      ext x
      simp only [R, Set.mem_compl_iff, Set.mem_insert_iff, mem_leafNeighbors_iff,
        Set.mem_empty_iff_false, iff_false, not_not]
      have hx : x ∈ ({u, ℓ} : Finset V) := huniv ▸ Finset.mem_univ x
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨huℓ, hℓ⟩
    have : IsEmpty R := Set.isEmpty_coe_sort.mpr hR_empty
    have hgp'_zero : (T.induce R).geodesicPackingNum = 0 :=
      Nat.eq_zero_of_le_zero ((T.induce R).geodesicPackingNum_le_geodesicTransversalNum.trans
        (geodesicTransversalNum_le_of_isGeodesicTransversal
          (S := (∅ : Finset R)) fun x _ _ _ ↦ IsEmpty.elim' inferInstance x))
    rw [geodesicPackingNum_eq_one_of_card_eq_two hT hcard2, hgp'_zero]
  · obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ :=
      exists_leafNeighbors_ne_of_isEndSupportVertex hT hdeg2 h3 hu
    exact (geodesicPackingNum_eraseEndSupport hT hdeg2 h3 hu hu₁ hu₂ hne).1

/-- **Sharp repair 2 of `lem:treepacking`**: under `3 ≤ Nat.card V`, `u` has distinct leaf
neighbors `u₁ ≠ u₂` and `T` admits a `gpack`-set containing `u₁ — u — u₂`. -/
theorem treepacking_eraseEndSupport_three_le_repair {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) (h3 : 3 ≤ Nat.card V)
    {u : V} (hu : T.IsEndSupportVertex u) :
    ∃ u₁ u₂ : V, ∃ hu₁ : u₁ ∈ T.leafNeighbors u, ∃ hu₂ : u₂ ∈ T.leafNeighbors u,
      u₁ ≠ u₂ ∧
      T.geodesicPackingNum =
        (T.induce (insert u (T.leafNeighbors u))ᶜ).geodesicPackingNum + 1 ∧
      ∃ ℱ : Finset (Σ x y : V, T.Walk x y), IsGpackSet T ℱ ∧
        (⟨u₁, u₂, Walk.cons hu₁.1.symm (Walk.cons hu₂.1 Walk.nil)⟩ :
          Σ x y : V, T.Walk x y) ∈ ℱ := by
  obtain ⟨u₁, u₂, hu₁, hu₂, hne⟩ := exists_leafNeighbors_ne_of_isEndSupportVertex hT hdeg2 h3 hu
  obtain ⟨heq, ℱ, hℱ, hmem⟩ := geodesicPackingNum_eraseEndSupport hT hdeg2 h3 hu hu₁ hu₂ hne
  exact ⟨u₁, u₂, hu₁, hu₂, hne, heq, ℱ, hℱ, hmem⟩

end TreePackingClarification

/-! ### 5. Singleton-Tree Counterexample (`al:tree` / `thm:tree`) -/

section TreeAlgorithmClarification

/-- **Singleton-tree counterexample (Algorithm 3.1 / `al:tree`, Theorem 3.5 / `thm:tree`)**: on
`K₁ = pathGraph 1`, `treeGpackAlgorithm (pathGraphAdjList 1)` outputs `([], 4)` (`0` pairs) whereas
`(pathGraph 1).geodesicPackingNum = 1`, refuting Algorithm 3.1 on `1`-vertex trees. -/
theorem counterexample_treeAlgorithm_singleton :
    (pathGraph 1).IsTree ∧
      (pathGraphAdjList 1).Represents (pathGraph 1) ∧
      treeGpackAlgorithm (pathGraphAdjList 1) = ([], 4) ∧
      (pathGraph 1).geodesicPackingNum = 1 ∧
      (treeGpackAlgorithm (pathGraphAdjList 1)).1.length ≠ (pathGraph 1).geodesicPackingNum := by
  have htree : (pathGraph 1).IsTree := isTree_pathGraph.mpr (by decide)
  have hrep : (pathGraphAdjList 1).Represents (pathGraph 1) := represents_pathGraphAdjList 1
  have halg : treeGpackAlgorithm (pathGraphAdjList 1) = ([], 4) :=
    treeGpackAlgorithm_pathGraph_one
  have hgp : (pathGraph 1).geodesicPackingNum = 1 :=
    (geodesicPackingNum_and_transversalNum_of_card_eq_one htree (by simp)).1
  have hne : (treeGpackAlgorithm (pathGraphAdjList 1)).1.length ≠
      (pathGraph 1).geodesicPackingNum := by
    rw [halg, hgp]
    decide
  exact ⟨htree, hrep, halg, hgp, hne⟩

/-- **Sharp repair of `al:tree` / `thm:tree`**: `treeGpackAlgorithm` returns distinct leaf
endpoint pairs forming a `gpack`-set in `work ≤ 32 * n` whenever `2 ≤ n`, while
`treeGpackPairsFull` handles `n = 1` via `[(0, 0)]` and recovers a `gpack`-set in `work ≤ 32 * n`
for every finite tree `T` on `Fin n`. -/
theorem treeAlgorithm_repaired_spec {n : ℕ} {A : AdjListGraph n} {T : SimpleGraph (Fin n)}
    (hA : A.Represents T) (hT : T.IsTree) :
    (2 ≤ n →
      let res := treeGpackAlgorithm A
      let ℱ : Finset (Σ u v : Fin n, T.Walk u v) :=
        (res.1.map fun (u, v) ↦ ⟨u, v, hT.uniquePath u v⟩).toFinset
      (∀ p ∈ res.1, p.1 ≠ p.2 ∧ T.IsLeaf p.1 ∧ T.IsLeaf p.2) ∧
        IsGpackSet T ℱ ∧ ℱ.card = res.1.length ∧ res.2 ≤ 32 * n) ∧
    (let res := treeGpackPairsFull A
     let ℱ : Finset (Σ u v : Fin n, T.Walk u v) :=
       (res.1.map fun (u, v) ↦ ⟨u, v, hT.uniquePath u v⟩).toFinset
     IsGpackSet T ℱ ∧ ℱ.card = res.1.length ∧ res.2 ≤ 32 * n) :=
  ⟨fun hn ↦ treeGpackAlgorithm_spec hA hT hn, treeGpackPairsFull_spec hA hT⟩

end TreeAlgorithmClarification

end Papers.arxiv_2210_15325
