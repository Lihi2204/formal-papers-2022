module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2207_00504.Model
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Papers.arxiv_2207_00504.SparseBasisEquiv
import TauCeti.Combinatorics.Graph.Connectivity.Walk.Decomposition

/-!
# Greedy Optimal (GO) Algorithm for 2-Regular and Degree-at-Most-2 Cycle Codes

This module formalizes the Greedy Optimal (GO) local-search algorithm for lossy compression on
binary cycle codes (`arXiv:2207.00504v1`, Section II.B.2, ) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Factor-node edge-indexed multigraph (`factorEdgeGraph`, `factorSimpleGraph`, `goWeight`)**:
   Constructs the factor-node multigraph `G' = (F, E')` whose edges are degree-2 variable nodes
   `i : V` linking their two incident factor nodes `a₁ ≠ a₂`, preserving parallel edges when
   distinct variables share the same check pair, together with the bridge to `SimpleGraph F` under
   `Graph.Simple` and the residual `±1` edge weight `goWeight`.
2. **Closed-trail / cycle flips and exact energy identities (`indicatorWord`,
   `mem_checkedBy_add_indicator_iff_even`, `hammingDist_add_indicator_int`,
   `xorsatEnergy_add_indicator_eq`)**:
   Shows that flipping a subset `L : Finset V` preserves `G.toBinaryMatrix.checkedBy` iff every
   check node has an even number of neighbors in `L`, proves this even-intersection property for
   every closed trail and cycle in `factorEdgeGraph G`, and relates the change in Hamming distance,
   normalized distortion, and Ising energy to `∑ i ∈ L, goWeight x y i`.
3. **Multigraph cycle decomposition and GO global optimality (`exists_cycle_subset_of_even_inter`,
   `exists_cycle_decomposition_of_even_inter`, `isMin_hammingDist_iff_no_neg_cycle`)**:
   Proves that any even-degree subset `D` of degree-2 variables decomposes into edge-disjoint simple
   cycles in `factorEdgeGraph G`. Consequently, on any 2-regular Tanner graph, a codeword `x`
   globally minimizes `hammingDist · y` (and `distortion · y`, `xorsatEnergy`) iff
   `factorEdgeGraph G` has no negative-weight simple cycle (equivalently, no negative-weight closed
   trail).
4. **Termination, correctness, and `{1, 2}`-degree reduction (`goStep`, `goRun`,
   `isMin_hammingDist_goRun`, `addParityCheck`, `checkedBy_addParityCheck_eq`)**:
   Defines the GO iteration `goStep` / `goRun` by well-founded recursion on `hammingDist x y`,
   proves convergence to a global optimum, and formalizes the reduction from cycle codes with
   variable degrees in `{1, 2}` by appending the redundant GF(2) parity-sum check over all leaf
   variables.
5. **Non-vacuity examples**:
   Concrete realizations on a `Fin 3` 2-regular triangle cycle code, a 2-variable 2-check
   parallel-edge multigraph (`¬ Simple`), and a 3-variable `{1, 2}`-degree chain code.

## Main declarations

* `Papers.arxiv_2207_00504.factorEdgeGraph`, `Papers.arxiv_2207_00504.factorSimpleGraph`,
  `Papers.arxiv_2207_00504.goWeight`.
* `Papers.arxiv_2207_00504.indicatorWord`,
  `Papers.arxiv_2207_00504.mem_checkedBy_add_indicator_iff_even`,
  `Papers.arxiv_2207_00504.even_card_inter_edges_toFinset_of_isTrail`,
  `Papers.arxiv_2207_00504.hammingDist_add_indicator_int`,
  `Papers.arxiv_2207_00504.xorsatEnergy_add_indicator_eq`.
* `Papers.arxiv_2207_00504.exists_cycle_decomposition_of_even_inter`,
  `Papers.arxiv_2207_00504.exists_neg_cycle_of_not_isMin_hammingDist`,
  `Papers.arxiv_2207_00504.isMin_hammingDist_iff_no_neg_cycle`.
* `Papers.arxiv_2207_00504.HasNegCycle`, `Papers.arxiv_2207_00504.goStep`,
  `Papers.arxiv_2207_00504.goRun`, `Papers.arxiv_2207_00504.isMin_hammingDist_goRun`,
  `Papers.arxiv_2207_00504.hammingDist_goRun_eq_minHammingDist`.
* `Papers.arxiv_2207_00504.addParityCheck`,
  `Papers.arxiv_2207_00504.vnDegree_addParityCheck_eq_two`,
  `Papers.arxiv_2207_00504.checkedBy_addParityCheck_eq`,
  `Papers.arxiv_2207_00504.isMin_hammingDist_goRun_addParityCheck`.

## Source correspondence

* `sections/deg2_results.tex:165-171`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset Graph Matrix

/-! ### 1. Factor-Node Edge-Indexed Multigraph and Residual Cycle Weights -/

section FactorGraph

variable {V F : Type*} [Fintype V] [Fintype F]

private lemma checkNeighbors_eq_pair_of_isLink [DecidableEq F] {G : TannerGraph V F}
    {i : V} {a₁ a₂ : F} (hdeg : G.vnDegree i = 2) (hne : a₁ ≠ a₂)
    (h₁ : G.adj i a₁) (h₂ : G.adj i a₂) :
    G.checkNeighbors i = {a₁, a₂} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (G.mem_checkNeighbors i a).mpr h₁
    · exact (G.mem_checkNeighbors i a).mpr h₂
  · rw [Finset.card_pair hne, ← G.vnDegree_def, hdeg]

/-- The factor-node multigraph `G' = (F, E')` associated with a Tanner graph `G`, whose vertices are
the check nodes `F` and whose edges are the degree-2 variable nodes `i : V`, each linking its two
distinct incident check nodes without collapsing parallel edges. -/
def factorEdgeGraph (G : TannerGraph V F) : Graph F V where
  vertexSet := Set.univ
  edgeSet := {i : V | G.vnDegree i = 2}
  IsLink i a₁ a₂ := G.vnDegree i = 2 ∧ a₁ ≠ a₂ ∧ G.adj i a₁ ∧ G.adj i a₂
  isLink_symm _ _ := ⟨fun _ _ h ↦ ⟨h.1, h.2.1.symm, h.2.2.2, h.2.2.1⟩⟩
  eq_or_eq_of_isLink_of_isLink i a₁ a₂ b₁ b₂ h h' := by
    classical
    have hset : G.checkNeighbors i = {b₁, b₂} :=
      checkNeighbors_eq_pair_of_isLink h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
    have ha₁ : a₁ ∈ G.checkNeighbors i := (G.mem_checkNeighbors i a₁).mpr h.2.2.1
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at ha₁
    exact ha₁
  edge_mem_iff_exists_isLink i := by
    classical
    refine ⟨fun hdeg ↦ ?_, fun ⟨_, _, h⟩ ↦ h.1⟩
    have hcard : (G.checkNeighbors i).card = 2 := by rw [← G.vnDegree_def]; exact hdeg
    obtain ⟨a₁, a₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
    have ha₁ : G.adj i a₁ := (G.mem_checkNeighbors i a₁).mp (by rw [hset]; simp)
    have ha₂ : G.adj i a₂ := (G.mem_checkNeighbors i a₂).mp (by rw [hset]; simp)
    exact ⟨a₁, a₂, hdeg, hne, ha₁, ha₂⟩

/-- Definitional characterization of `factorEdgeGraph` link incidence. -/
theorem factorEdgeGraph_def (G : TannerGraph V F) :
    (factorEdgeGraph G).IsLink =
      fun i a₁ a₂ ↦ G.vnDegree i = 2 ∧ a₁ ≠ a₂ ∧ G.adj i a₁ ∧ G.adj i a₂ := by
  rfl

/-- Every factor node belongs to `V(factorEdgeGraph G)`. -/
@[simp]
theorem vertexSet_factorEdgeGraph (G : TannerGraph V F) :
    V(factorEdgeGraph G) = Set.univ := by
  rfl

/-- The edge set of `factorEdgeGraph G` consists of all degree-2 variable nodes. -/
@[simp]
theorem edgeSet_factorEdgeGraph (G : TannerGraph V F) :
    E(factorEdgeGraph G) = {i : V | G.vnDegree i = 2} := by
  rfl

/-- Variable node `i` links `a₁` and `a₂` in `factorEdgeGraph G` iff `G.vnDegree i = 2`,
`a₁ ≠ a₂`, and `i` is adjacent to both `a₁` and `a₂`. -/
@[simp, grind =]
theorem factorEdgeGraph_isLink (G : TannerGraph V F) (i : V) (a₁ a₂ : F) :
    (factorEdgeGraph G).IsLink i a₁ a₂ ↔
      G.vnDegree i = 2 ∧ a₁ ≠ a₂ ∧ G.adj i a₁ ∧ G.adj i a₂ := by
  rfl

/-- Variable node `i` is incident to factor node `a` in `factorEdgeGraph G` iff `G.vnDegree i = 2`
and `G.adj i a`. -/
@[simp]
theorem factorEdgeGraph_inc (G : TannerGraph V F) (i : V) (a : F) :
    (factorEdgeGraph G).Inc i a ↔ G.vnDegree i = 2 ∧ G.adj i a := by
  constructor
  · rintro ⟨b, hb⟩
    rw [factorEdgeGraph_isLink] at hb
    exact ⟨hb.1, hb.2.2.1⟩
  · rintro ⟨hdeg, ha⟩
    classical
    have hcard : (G.checkNeighbors i).card = 2 := by rw [← G.vnDegree_def]; exact hdeg
    obtain ⟨a₁, a₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
    have ha₁ : G.adj i a₁ := (G.mem_checkNeighbors i a₁).mp (by rw [hset]; simp)
    have ha₂ : G.adj i a₂ := (G.mem_checkNeighbors i a₂).mp (by rw [hset]; simp)
    have ha_mem : a ∈ ({a₁, a₂} : Finset F) := by
      rw [← hset]
      exact (G.mem_checkNeighbors i a).mpr ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
    rcases ha_mem with rfl | rfl
    · exact ⟨a₂, (factorEdgeGraph_isLink G i a a₂).mpr ⟨hdeg, hne, ha, ha₂⟩⟩
    · exact ⟨a₁, (factorEdgeGraph_isLink G i a a₁).mpr ⟨hdeg, hne.symm, ha, ha₁⟩⟩

/-- Adjacency in `factorEdgeGraph G` holds iff `a₁ ≠ a₂` and some degree-2 variable node is
adjacent to both `a₁` and `a₂`. -/
@[simp]
theorem factorEdgeGraph_adj (G : TannerGraph V F) (a₁ a₂ : F) :
    (factorEdgeGraph G).Adj a₁ a₂ ↔
      a₁ ≠ a₂ ∧ ∃ i : V, G.vnDegree i = 2 ∧ G.adj i a₁ ∧ G.adj i a₂ := by
  constructor
  · rintro ⟨i, hi⟩
    rw [factorEdgeGraph_isLink] at hi
    exact ⟨hi.2.1, i, hi.1, hi.2.2⟩
  · rintro ⟨hne, i, hdeg, h₁, h₂⟩
    exact ⟨i, (factorEdgeGraph_isLink G i a₁ a₂).mpr ⟨hdeg, hne, h₁, h₂⟩⟩

/-- `factorEdgeGraph G` has no self-loops. -/
instance instLooplessFactorEdgeGraph (G : TannerGraph V F) : (factorEdgeGraph G).Loopless where
  not_isLoopAt i a h := by
    rw [← Graph.isLink_self_iff, factorEdgeGraph_isLink] at h
    exact h.2.1 rfl

/-- `factorEdgeGraph G` is simple iff no two distinct degree-2 variable nodes share the same
check-node neighborhood. -/
theorem factorEdgeGraph_simple_iff (G : TannerGraph V F) :
    (factorEdgeGraph G).Simple ↔
      ∀ i j : V, G.vnDegree i = 2 → G.vnDegree j = 2 →
        G.checkNeighbors i = G.checkNeighbors j → i = j := by
  classical
  rw [Graph.simple_iff]
  refine ⟨fun ⟨_, huniq⟩ i j hi hj hsame ↦ ?_, fun huniq ↦ ⟨instLooplessFactorEdgeGraph G, ?_⟩⟩
  · have hcard : (G.checkNeighbors i).card = 2 := by rw [← G.vnDegree_def]; exact hi
    obtain ⟨a₁, a₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
    have ha₁i : G.adj i a₁ := (G.mem_checkNeighbors i a₁).mp (by rw [hset]; simp)
    have ha₂i : G.adj i a₂ := (G.mem_checkNeighbors i a₂).mp (by rw [hset]; simp)
    have ha₁j : G.adj j a₁ := (G.mem_checkNeighbors j a₁).mp (by rw [← hsame, hset]; simp)
    have ha₂j : G.adj j a₂ := (G.mem_checkNeighbors j a₂).mp (by rw [← hsame, hset]; simp)
    exact huniq ((factorEdgeGraph_isLink G i a₁ a₂).mpr ⟨hi, hne, ha₁i, ha₂i⟩)
      ((factorEdgeGraph_isLink G j a₁ a₂).mpr ⟨hj, hne, ha₁j, ha₂j⟩)
  · intro i j a₁ a₂ hi hj
    rw [factorEdgeGraph_isLink] at hi hj
    have hsi := checkNeighbors_eq_pair_of_isLink hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
    have hsj := checkNeighbors_eq_pair_of_isLink hj.1 hj.2.1 hj.2.2.1 hj.2.2.2
    exact huniq i j hi.1 hj.1 (hsi.trans hsj.symm)

/-- The collapsed `SimpleGraph F` obtained from `factorEdgeGraph G` by forgetting edge
multiplicities. -/
def factorSimpleGraph (G : TannerGraph V F) : SimpleGraph F where
  Adj a₁ a₂ := a₁ ≠ a₂ ∧ ∃ i : V, G.vnDegree i = 2 ∧ G.adj i a₁ ∧ G.adj i a₂
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hd, h₁, h₂⟩ ↦ ⟨hd, h₂, h₁⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `factorSimpleGraph G`. -/
theorem factorSimpleGraph_def (G : TannerGraph V F) :
    (factorSimpleGraph G).Adj =
      fun a₁ a₂ ↦ a₁ ≠ a₂ ∧ ∃ i : V, G.vnDegree i = 2 ∧ G.adj i a₁ ∧ G.adj i a₂ := by
  rfl

/-- Adjacency in `factorSimpleGraph G` coincides with adjacency in `factorEdgeGraph G`. -/
@[simp, grind =]
theorem factorSimpleGraph_adj (G : TannerGraph V F) (a₁ a₂ : F) :
    (factorSimpleGraph G).Adj a₁ a₂ ↔ (factorEdgeGraph G).Adj a₁ a₂ := by
  rw [factorEdgeGraph_adj]
  rfl

/-- Graph isomorphism between `(factorEdgeGraph G).toSimpleGraph` and `factorSimpleGraph G`. -/
def factorSimpleGraphIso (G : TannerGraph V F) :
    (factorEdgeGraph G).toSimpleGraph ≃g factorSimpleGraph G where
  toEquiv := Equiv.Set.univ F
  map_rel_iff' := by
    intro a₁ a₂
    change (factorSimpleGraph G).Adj a₁.1 a₂.1 ↔ (factorEdgeGraph G).toSimpleGraph.Adj a₁ a₂
    rw [Graph.toSimpleGraph_adj_iff, factorSimpleGraph_adj]

/-- When `factorEdgeGraph G` is simple, its degree-2 variable edges correspond bijectively to the
edge set of `factorSimpleGraph G`. -/
noncomputable def factorEdgeEquivSimpleEdgeSet (G : TannerGraph V F)
    [(factorEdgeGraph G).Simple] :
    {i : V // G.vnDegree i = 2} ≃ (factorSimpleGraph G).edgeSet := by
  classical
  let memE : ∀ {i : V}, G.vnDegree i = 2 → i ∈ E(factorEdgeGraph G) :=
    fun hi ↦ (edgeSet_factorEdgeGraph G).symm ▸ hi
  let φ : {i : V // G.vnDegree i = 2} → (factorSimpleGraph G).edgeSet := fun i ↦
    let h := (factorEdgeGraph G).exists_isLink_of_mem_edgeSet (memE i.2)
    ⟨s(h.choose, h.choose_spec.choose), by
      rw [SimpleGraph.mem_edgeSet, factorSimpleGraph_adj]
      exact h.choose_spec.choose_spec.adj⟩
  refine Equiv.ofBijective φ ⟨?_, ?_⟩
  · intro i j hij
    have hi := ((factorEdgeGraph G).exists_isLink_of_mem_edgeSet (memE i.2)).choose_spec.choose_spec
    have hj := ((factorEdgeGraph G).exists_isLink_of_mem_edgeSet (memE j.2)).choose_spec.choose_spec
    have hsym : s(_, _) = s(_, _) := congrArg Subtype.val hij
    have hj' : (factorEdgeGraph G).IsLink j.1 _ _ := (hj.isLink_iff_sym2_eq).mpr hsym.symm
    exact Subtype.ext (hi.eq hj')
  · rintro ⟨e, he⟩
    induction e with | h a₁ a₂ =>
    rw [SimpleGraph.mem_edgeSet, factorSimpleGraph_adj] at he
    obtain ⟨i, hi⟩ := he
    refine ⟨⟨i, hi.edge_mem⟩, Subtype.ext ?_⟩
    have hi' := ((factorEdgeGraph G).exists_isLink_of_mem_edgeSet (memE hi.edge_mem)).choose_spec
      |>.choose_spec
    exact (hi'.isLink_iff_sym2_eq).mp hi

/-- Edge weight `w_{(x, y)}(i) = +1` if `x i = y i`, `-1` otherwise, for the GO algorithm. -/
def goWeight (x y : V → ZMod 2) (i : V) : ℤ :=
  if x i = y i then 1 else -1

omit [Fintype V] [Fintype F] in
/-- Definitional unfolding of `goWeight`. -/
theorem goWeight_def :
    (goWeight : (V → ZMod 2) → (V → ZMod 2) → V → ℤ) =
      fun x y i ↦ if x i = y i then 1 else -1 := by
  rfl

omit [Fintype V] [Fintype F] in
/-- Pointwise evaluation of `goWeight`. -/
@[simp, grind =]
theorem goWeight_apply (x y : V → ZMod 2) (i : V) :
    goWeight x y i = if x i = y i then 1 else -1 := by
  rfl

omit [Fintype V] [Fintype F] in
/-- Symmetry of `goWeight` in `x` and `y`. -/
theorem goWeight_comm (x y : V → ZMod 2) (i : V) :
    goWeight x y i = goWeight y x i := by
  simp [goWeight_apply, eq_comm]

omit [Fintype V] [Fintype F] in
/-- `goWeight x y i` always lies in `{1, -1}`. -/
theorem goWeight_eq_one_or_neg_one (x y : V → ZMod 2) (i : V) :
    goWeight x y i = 1 ∨ goWeight x y i = -1 := by
  rw [goWeight_apply]
  split_ifs <;> simp

end FactorGraph

/-! ### 2. Indicator Flips, Even-Parity Invariance, and Energy Identities -/

section FlipAndEnergy

variable {V F : Type*} [Fintype V] [Fintype F]

private lemma natCast_zmod_two_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ Even k := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- Binary indicator vector of `L : Finset V` over `ZMod 2`. -/
def indicatorWord [DecidableEq V] (L : Finset V) : V → ZMod 2 :=
  fun i ↦ if i ∈ L then 1 else 0

omit [Fintype V] [Fintype F] in
/-- Definitional unfolding of `indicatorWord`. -/
theorem indicatorWord_def [DecidableEq V] (L : Finset V) :
    indicatorWord L = fun i ↦ if i ∈ L then (1 : ZMod 2) else 0 := by
  rfl

omit [Fintype V] [Fintype F] in
/-- Pointwise evaluation of `indicatorWord`. -/
@[simp, grind =]
theorem indicatorWord_apply [DecidableEq V] (L : Finset V) (i : V) :
    indicatorWord L i = if i ∈ L then 1 else 0 := by
  rfl

omit [Fintype V] [Fintype F] in
/-- Indicator of the empty subset is `0`. -/
@[simp]
theorem indicatorWord_empty [DecidableEq V] : (indicatorWord (∅ : Finset V)) = 0 := by
  ext i; simp

omit [Fintype V] [Fintype F] in
private lemma sum_indicatorWord_eq_card_inter [DecidableEq V] (s L : Finset V) :
    ∑ i ∈ s, indicatorWord L i = (((s ∩ L).card : ℕ) : ZMod 2) := by
  simp_rw [indicatorWord_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : s.filter (fun i ↦ i ∈ L) = s ∩ L := by
    ext i; simp
  rw [hfilt]

/-- Flipping the variables in `L` produces a codeword iff every check node has an even number of
adjacent variables in `L`. -/
theorem indicatorWord_mem_checkedBy_iff_even [DecidableEq V] (G : TannerGraph V F)
    (L : Finset V) :
    indicatorWord L ∈ G.toBinaryMatrix.checkedBy ↔
      ∀ a : F, Even (G.vnNeighbors a ∩ L).card := by
  rw [G.mem_checkedBy_toBinaryMatrix_iff]
  refine forall_congr' fun a ↦ ?_
  rw [sum_indicatorWord_eq_card_inter, natCast_zmod_two_eq_zero_iff]

/-- Adding `indicatorWord L` to a codeword `x` preserves codeword membership iff every check node
has an even number of neighbors in `L`. -/
theorem mem_checkedBy_add_indicator_iff_even [DecidableEq V] (G : TannerGraph V F)
    {x : V → ZMod 2} (hx : x ∈ G.toBinaryMatrix.checkedBy) (L : Finset V) :
    x + indicatorWord L ∈ G.toBinaryMatrix.checkedBy ↔
      ∀ a : F, Even (G.vnNeighbors a ∩ L).card := by
  rw [Submodule.add_mem_iff_right _ hx, indicatorWord_mem_checkedBy_iff_even]

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

omit [Fintype F] in
/-- Symmetric difference `D = {i | x i ≠ x' i}` satisfies `x' = x + indicatorWord D` over `ZMod 2`.
-/
theorem eq_add_indicatorWord_diff [DecidableEq V] (x x' : V → ZMod 2) :
    x' = x + indicatorWord (Finset.univ.filter fun i : V ↦ x i ≠ x' i) := by
  ext i
  simp only [Pi.add_apply, indicatorWord_apply, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmod2_eq_zero_or_one (x' i) with hx' | hx'
  · simp only [hx, hx', ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
  · rw [hx, hx']; decide
  · rw [hx, hx']; decide
  · simp only [hx, hx', ne_eq, not_true_eq_false, ↓reduceIte, add_zero]

/-- For any two codewords `x, x' ∈ G.toBinaryMatrix.checkedBy`, their difference set has even
intersection with every check-node neighborhood. -/
theorem even_card_inter_diff_of_mem_checkedBy [DecidableEq V] (G : TannerGraph V F)
    {x x' : V → ZMod 2} (hx : x ∈ G.toBinaryMatrix.checkedBy)
    (hx' : x' ∈ G.toBinaryMatrix.checkedBy) (a : F) :
    Even (G.vnNeighbors a ∩ Finset.univ.filter fun i : V ↦ x i ≠ x' i).card := by
  have hsum : x + indicatorWord (Finset.univ.filter fun i : V ↦ x i ≠ x' i) = x' :=
    (eq_add_indicatorWord_diff x x').symm
  have hmem : x + indicatorWord (Finset.univ.filter fun i : V ↦ x i ≠ x' i) ∈
      G.toBinaryMatrix.checkedBy := by
    rw [hsum]; exact hx'
  exact (mem_checkedBy_add_indicator_iff_even G hx _).mp hmem a

private lemma mem_vnNeighbors_iff_eq_or_eq_of_isLink {G : TannerGraph V F} {i : V} {x y a : F}
    (h : (factorEdgeGraph G).IsLink i x y) :
    i ∈ G.vnNeighbors a ↔ a = x ∨ a = y := by
  classical
  rw [factorEdgeGraph_isLink] at h
  have hset := checkNeighbors_eq_pair_of_isLink h.1 h.2.1 h.2.2.1 h.2.2.2
  rw [G.mem_vnNeighbors, ← G.mem_checkNeighbors, hset, Finset.mem_insert, Finset.mem_singleton]

/-- Along any trail `p : (factorEdgeGraph G).Walk x z`, check node `a` touches an even number of
edges of `p` iff either `p` is closed (`x = z`) or `a` is neither endpoint (`a ≠ x ∧ a ≠ z`). -/
theorem even_card_inter_edges_toFinset_iff [DecidableEq V] {G : TannerGraph V F} {x z : F}
    {p : (factorEdgeGraph G).Walk x z} (hp : p.IsTrail) (a : F) :
    Even (G.vnNeighbors a ∩ p.edges.toFinset).card ↔ x = z ∨ (a ≠ x ∧ a ≠ z) := by
  induction p with
  | nil =>
      simp
  | @cons x y z i h q ih =>
      rw [Graph.Walk.isTrail_cons] at hp
      have hne : x ≠ y := h.ne
      have hiq : i ∉ q.edges.toFinset := by simpa using hp.2
      have ihq := ih hp.1
      rw [Graph.Walk.edges_cons, List.toFinset_cons]
      by_cases hayx : a = x ∨ a = y
      · have hi_mem : i ∈ G.vnNeighbors a := (mem_vnNeighbors_iff_eq_or_eq_of_isLink h).mpr hayx
        have hinter : G.vnNeighbors a ∩ insert i q.edges.toFinset =
            insert i (G.vnNeighbors a ∩ q.edges.toFinset) := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hv1, rfl | hv2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hv1, hv2⟩
          · rintro (rfl | ⟨hv1, hv2⟩)
            · exact ⟨hi_mem, Or.inl rfl⟩
            · exact ⟨hv1, Or.inr hv2⟩
        have hinot : i ∉ G.vnNeighbors a ∩ q.edges.toFinset := fun hm ↦
          hiq (Finset.mem_inter.mp hm).2
        rw [hinter, Finset.card_insert_of_notMem hinot, Nat.even_add_one, ihq]
        rcases hayx with hax | hay
        · subst hax
          by_cases hxz : a = z <;> by_cases hyz : y = z
          · subst hxz; exact absurd hyz.symm hne
          · simp [hxz, hyz]
          · simp [hxz, hyz]
          · simp [hxz, hyz, hne]
        · subst hay
          by_cases hxz : a = z <;> by_cases hxx : x = z
          · subst hxz; exact absurd hxx hne
          · simp [hxz, hxx]
          · simp [hxz, hxx]
          · simp [hxz, hxx, hne.symm]
      · have hi_not : i ∉ G.vnNeighbors a := by
          rw [mem_vnNeighbors_iff_eq_or_eq_of_isLink h]
          exact hayx
        have hinter : G.vnNeighbors a ∩ insert i q.edges.toFinset =
            G.vnNeighbors a ∩ q.edges.toFinset := by
          ext v
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨hv1, rfl | hv2⟩
            · exact absurd hv1 hi_not
            · exact ⟨hv1, hv2⟩
          · rintro ⟨hv1, hv2⟩
            exact ⟨hv1, Or.inr hv2⟩
        rw [hinter, ihq]
        push Not at hayx
        by_cases hxz : x = z <;> by_cases hyz : y = z <;> by_cases haz : a = z <;>
          simp_all

/-- Every closed trail in `factorEdgeGraph G` meets each check-node neighborhood in an even number
of variables. -/
theorem even_card_inter_edges_toFinset_of_isTrail [DecidableEq V] {G : TannerGraph V F} {a₀ : F}
    {p : (factorEdgeGraph G).Walk a₀ a₀} (hp : p.IsTrail) (a : F) :
    Even (G.vnNeighbors a ∩ p.edges.toFinset).card :=
  (even_card_inter_edges_toFinset_iff hp a).mpr (Or.inl rfl)

/-- Every simple cycle in `factorEdgeGraph G` meets each check-node neighborhood in an even number
of variables. -/
theorem even_card_inter_edges_toFinset_of_isCycle [DecidableEq V] {G : TannerGraph V F} {a₀ : F}
    {c : (factorEdgeGraph G).Walk a₀ a₀} (hc : c.IsCycle) (a : F) :
    Even (G.vnNeighbors a ∩ c.edges.toFinset).card :=
  even_card_inter_edges_toFinset_of_isTrail hc.isTrail a

/-- Flipping the edges of any closed trail in `factorEdgeGraph G` preserves codeword membership. -/
theorem add_indicator_edges_mem_checkedBy_of_isTrail [DecidableEq V] (G : TannerGraph V F)
    {x : V → ZMod 2} (hx : x ∈ G.toBinaryMatrix.checkedBy) {a₀ : F}
    {p : (factorEdgeGraph G).Walk a₀ a₀} (hp : p.IsTrail) :
    x + indicatorWord p.edges.toFinset ∈ G.toBinaryMatrix.checkedBy :=
  (mem_checkedBy_add_indicator_iff_even G hx p.edges.toFinset).mpr
    (even_card_inter_edges_toFinset_of_isTrail hp)

/-- Flipping the edges of any simple cycle in `factorEdgeGraph G` preserves codeword membership. -/
theorem add_indicator_edges_mem_checkedBy_of_isCycle [DecidableEq V] (G : TannerGraph V F)
    {x : V → ZMod 2} (hx : x ∈ G.toBinaryMatrix.checkedBy) {a₀ : F}
    {c : (factorEdgeGraph G).Walk a₀ a₀} (hc : c.IsCycle) :
    x + indicatorWord c.edges.toFinset ∈ G.toBinaryMatrix.checkedBy :=
  add_indicator_edges_mem_checkedBy_of_isTrail G hx hc.isTrail

private lemma hammingDist_eq_sum_ite_int (x y : V → ZMod 2) :
    (hammingDist x y : ℤ) = ∑ i : V, if x i ≠ y i then (1 : ℤ) else 0 := by
  rw [hammingDist, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Exact integer Hamming-distance shift under flipping `L : Finset V`:
`d_H(x + 1_L, y) = d_H(x, y) + ∑ i ∈ L, goWeight x y i`. -/
theorem hammingDist_add_indicator_int [DecidableEq V] (x y : V → ZMod 2) (L : Finset V) :
    (hammingDist (x + indicatorWord L) y : ℤ) =
      (hammingDist x y : ℤ) + ∑ i ∈ L, goWeight x y i := by
  rw [hammingDist_eq_sum_ite_int, hammingDist_eq_sum_ite_int]
  have hsumL : (∑ i ∈ L, goWeight x y i) =
      ∑ i : V, if i ∈ L then goWeight x y i else 0 := by
    symm
    refine Finset.sum_ite_mem Finset.univ L (goWeight x y) |>.trans ?_
    rw [Finset.univ_inter]
  rw [hsumL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, indicatorWord_apply, goWeight_apply]
  by_cases hi : i ∈ L
  · simp only [hi, ↓reduceIte]
    generalize x i = a
    generalize y i = b
    fin_cases a <;> fin_cases b <;> decide
  · simp [hi]

/-- Flipping a negative-weight subset `L` strictly reduces `hammingDist · y`. -/
theorem hammingDist_add_indicator_lt_of_sum_neg [DecidableEq V] (x y : V → ZMod 2)
    {L : Finset V} (hneg : ∑ i ∈ L, goWeight x y i < 0) :
    hammingDist (x + indicatorWord L) y < hammingDist x y := by
  rw [← Int.ofNat_lt, hammingDist_add_indicator_int]
  omega

/-- Exact normalized distortion shift under flipping `L : Finset V`. -/
theorem distortion_add_indicator_eq [DecidableEq V] [Nonempty V] (x y : V → ZMod 2)
    (L : Finset V) :
    distortion (x + indicatorWord L) y =
      distortion x y + ((∑ i ∈ L, goWeight x y i : ℤ) : ℝ) / (Fintype.card V : ℝ) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hint : (hammingDist (x + indicatorWord L) y : ℝ) =
      (hammingDist x y : ℝ) + ((∑ i ∈ L, goWeight x y i : ℤ) : ℝ) := by
    exact_mod_cast hammingDist_add_indicator_int x y L
  rw [distortion_apply, distortion_apply, hint, add_div]

/-- Flipping a negative-weight subset `L` strictly reduces normalized `distortion · y`. -/
theorem distortion_add_indicator_lt_of_sum_neg [DecidableEq V] [Nonempty V] (x y : V → ZMod 2)
    {L : Finset V} (hneg : ∑ i ∈ L, goWeight x y i < 0) :
    distortion (x + indicatorWord L) y < distortion x y := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hlt : (hammingDist (x + indicatorWord L) y : ℝ) < hammingDist x y :=
    Nat.cast_lt.mpr (hammingDist_add_indicator_lt_of_sum_neg x y hneg)
  rw [distortion_apply, distortion_apply]
  exact div_lt_div_of_pos_right hlt hcard

/-- Exact XORSAT Ising energy shift under flipping `L : Finset V`:
`E(x + 1_L) = E(x) + 2 ∑ i ∈ L, goWeight x y i`. -/
theorem xorsatEnergy_add_indicator_eq [DecidableEq V] (x y : V → ZMod 2) (L : Finset V) :
    xorsatEnergy (fun i ↦ spinOfBit (y i)) (x + indicatorWord L) =
      xorsatEnergy (fun i ↦ spinOfBit (y i)) x + 2 * ((∑ i ∈ L, goWeight x y i : ℤ) : ℝ) := by
  rw [xorsatEnergy_spinOfBit_eq, xorsatEnergy_spinOfBit_eq]
  have hint : (hammingDist (x + indicatorWord L) y : ℝ) =
      (hammingDist x y : ℝ) + ((∑ i ∈ L, goWeight x y i : ℤ) : ℝ) := by
    exact_mod_cast hammingDist_add_indicator_int x y L
  rw [hint]
  ring

/-- Flipping a negative-weight subset `L` strictly reduces `xorsatEnergy`. -/
theorem xorsatEnergy_add_indicator_lt_of_sum_neg [DecidableEq V] (x y : V → ZMod 2)
    {L : Finset V} (hneg : ∑ i ∈ L, goWeight x y i < 0) :
    xorsatEnergy (fun i ↦ spinOfBit (y i)) (x + indicatorWord L) <
      xorsatEnergy (fun i ↦ spinOfBit (y i)) x := by
  rw [xorsatEnergy_add_indicator_eq]
  have hlt : ((∑ i ∈ L, goWeight x y i : ℤ) : ℝ) < 0 := by exact_mod_cast hneg
  linarith

end FlipAndEnergy

/-! ### 3. Cycle Decomposition and GO Global Optimality -/

section CycleDecomposition

variable {V F : Type*} [Fintype V] [Fintype F]

private lemma exists_cycle_of_path [DecidableEq V] {G : TannerGraph V F}
    {D : Finset V} (hdeg : ∀ i ∈ D, G.vnDegree i = 2)
    (heven : ∀ a : F, Even (G.vnNeighbors a ∩ D).card)
    (k : ℕ) :
    ∀ {a₀ x : F} (p : (factorEdgeGraph G).Walk a₀ x),
      p.IsPath → 0 < p.length → p.edges.toFinset ⊆ D →
        D.card - p.edges.toFinset.card ≤ k →
        ∃ (a : F) (c : (factorEdgeGraph G).Walk a a), c.IsCycle ∧ c.edges.toFinset ⊆ D := by
  classical
  induction k with
  | zero =>
      intro a₀ x p hp hlen hsub hk
      have hcard_le : p.edges.toFinset.card ≤ D.card := Finset.card_le_card hsub
      have hcard_eq : p.edges.toFinset.card = D.card := by omega
      have hDeq : p.edges.toFinset = D := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hax : a₀ ≠ x := by
        cases p with
        | nil => simp at hlen
        | @cons _ y _ e he q =>
            rw [Graph.Walk.isPath_cons] at hp
            intro heq
            subst heq
            exact hp.2 q.end_mem_support
      have hodd : ¬ Even (G.vnNeighbors x ∩ p.edges.toFinset).card := by
        rw [even_card_inter_edges_toFinset_iff hp.isTrail x]
        push Not
        exact ⟨hax, fun _ ↦ rfl⟩
      rw [hDeq] at hodd
      exact absurd (heven x) hodd
  | succ k ih =>
      intro a₀ x p hp hlen hsub hk
      have hax : a₀ ≠ x := by
        cases p with
        | nil => simp at hlen
        | @cons _ y _ e he q =>
            rw [Graph.Walk.isPath_cons] at hp
            intro heq
            subst heq
            exact hp.2 q.end_mem_support
      have hodd : ¬ Even (G.vnNeighbors x ∩ p.edges.toFinset).card := by
        rw [even_card_inter_edges_toFinset_iff hp.isTrail x]
        push Not
        exact ⟨hax, fun _ ↦ rfl⟩
      have hrem : (G.vnNeighbors x ∩ (D \ p.edges.toFinset)).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hinter_eq : G.vnNeighbors x ∩ D = G.vnNeighbors x ∩ p.edges.toFinset := by
          ext v
          simp only [Finset.mem_inter]
          constructor
          · rintro ⟨hv1, hv2⟩
            refine ⟨hv1, ?_⟩
            by_contra hvnot
            have hmem : v ∈ G.vnNeighbors x ∩ (D \ p.edges.toFinset) :=
              Finset.mem_inter.mpr ⟨hv1, Finset.mem_sdiff.mpr ⟨hv2, hvnot⟩⟩
            rw [hempty] at hmem
            simp at hmem
          · rintro ⟨hv1, hv2⟩
            exact ⟨hv1, hsub hv2⟩
        rw [← hinter_eq] at hodd
        exact hodd (heven x)
      obtain ⟨e, he⟩ := hrem
      simp only [Finset.mem_inter, Finset.mem_sdiff, G.mem_vnNeighbors, List.mem_toFinset] at he
      obtain ⟨he_adj, he_D, he_not_edges⟩ := he
      have he_inc : (factorEdgeGraph G).Inc e x :=
        (factorEdgeGraph_inc G e x).mpr ⟨hdeg e he_D, he_adj⟩
      obtain ⟨y, hy_link⟩ := he_inc
      by_cases hy_sup : y ∈ p.support
      · refine ⟨x, Graph.Walk.cons e hy_link (p.dropUntil y hy_sup), ?_, ?_⟩
        · have he_notin : e ∉ (p.dropUntil y hy_sup).edges := fun heq ↦
            he_not_edges (p.edges_dropUntil_subset_edges hy_sup heq)
          exact (Graph.Walk.cons_isCycle_iff e hy_link (p.dropUntil y hy_sup)).mpr
            ⟨hp.dropUntil hy_sup, he_notin⟩
        · intro f hf
          simp only [Graph.Walk.edges_cons, List.toFinset_cons, Finset.mem_insert] at hf
          rcases hf with rfl | hf
          · exact he_D
          · rw [List.mem_toFinset] at hf
            exact hsub (List.mem_toFinset.mpr (p.edges_dropUntil_subset_edges hy_sup hf))
      · let p' := p.append hy_link.toWalk
        have hp' : p'.IsPath := by
          rw [Graph.Walk.isPath_def, Graph.Walk.support_append, hy_link.support_toWalk,
            List.tail_cons]
          exact List.Nodup.append hp.support_nodup (List.nodup_singleton y)
            (fun u hu1 hu2 ↦ by
              simp only [List.mem_singleton] at hu2
              subst hu2
              exact hy_sup hu1)
        have hlen' : 0 < p'.length := by
          rw [Graph.Walk.length_append, hy_link.length_toWalk]
          omega
        have hedges' : p'.edges.toFinset = insert e p.edges.toFinset := by
          ext f
          simp [p', Graph.Walk.edges_append, hy_link.edges_toWalk]
        have hsub' : p'.edges.toFinset ⊆ D := by
          rw [hedges']
          exact Finset.insert_subset_iff.mpr ⟨he_D, hsub⟩
        have hcard' : p'.edges.toFinset.card = p.edges.toFinset.card + 1 := by
          rw [hedges']
          exact Finset.card_insert_of_notMem (by simpa using he_not_edges)
        have hk' : D.card - p'.edges.toFinset.card ≤ k := by omega
        exact ih p' hp' hlen' hsub' hk'

/-- Every nonempty set `D` of degree-2 variable nodes with even intersection at every factor node
contains the edge set of a simple cycle in `factorEdgeGraph G`. -/
theorem exists_cycle_subset_of_even_inter [DecidableEq V] {G : TannerGraph V F}
    {D : Finset V} (hD : D.Nonempty) (hdeg : ∀ i ∈ D, G.vnDegree i = 2)
    (heven : ∀ a : F, Even (G.vnNeighbors a ∩ D).card) :
    ∃ (a : F) (c : (factorEdgeGraph G).Walk a a), c.IsCycle ∧ c.edges.toFinset ⊆ D := by
  classical
  obtain ⟨i₀, hi₀⟩ := hD
  have hi₀_edge : i₀ ∈ E(factorEdgeGraph G) := by
    rw [edgeSet_factorEdgeGraph]
    exact hdeg i₀ hi₀
  obtain ⟨x₀, y₀, h₀⟩ := (factorEdgeGraph G).exists_isLink_of_mem_edgeSet hi₀_edge
  have hp₀ : h₀.toWalk.IsPath := (Graph.IsLink.isPath_toWalk_iff h₀).mpr h₀.ne
  have hlen₀ : 0 < h₀.toWalk.length := by simp
  have hsub₀ : h₀.toWalk.edges.toFinset ⊆ D := by
    intro e he
    simp only [Graph.IsLink.edges_toWalk, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.mem_singleton] at he
    subst he
    exact hi₀
  exact exists_cycle_of_path hdeg heven D.card h₀.toWalk hp₀ hlen₀ hsub₀ (Nat.sub_le _ _)

private theorem exists_cycle_decomp_nat [DecidableEq V] {G : TannerGraph V F} :
    ∀ (k : ℕ) (D : Finset V),
      D.card ≤ k →
      (∀ i ∈ D, G.vnDegree i = 2) →
      (∀ a : F, Even (G.vnNeighbors a ∩ D).card) →
      ∃ cs : List (Σ a : F, (factorEdgeGraph G).Walk a a),
        (∀ p ∈ cs, p.2.IsCycle) ∧
        (cs.map fun p ↦ p.2.edges.toFinset).Pairwise Disjoint ∧
        cs.foldr (fun p s ↦ p.2.edges.toFinset ∪ s) ∅ = D := by
  intro k
  induction k with
  | zero =>
      intro D hk _ _
      have hD : D = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hD
      exact ⟨[], by simp, by simp, rfl⟩
  | succ k ih =>
      intro D hk hdeg heven
      by_cases hD : D.Nonempty
      · obtain ⟨a₀, c, hc, hcsub⟩ := exists_cycle_subset_of_even_inter hD hdeg heven
        let L : Finset V := c.edges.toFinset
        let D' : Finset V := D \ L
        have hLne : L.Nonempty := by
          cases c with
          | nil => exact absurd rfl hc.ne_nil
          | cons e _ _ => exact ⟨e, by simp [L]⟩
        have hcard_lt : D'.card < D.card := by
          refine Finset.card_lt_card ?_
          rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
          obtain ⟨e, he⟩ := hLne
          exact ⟨e, hcsub he, fun hmem ↦ (Finset.mem_sdiff.mp hmem).2 he⟩
        have hdeg' : ∀ i ∈ D', G.vnDegree i = 2 := fun i hi ↦
          hdeg i (Finset.sdiff_subset hi)
        have heven' : ∀ a : F, Even (G.vnNeighbors a ∩ D').card := fun a ↦ by
          have hunion : (G.vnNeighbors a ∩ D') ∪ (G.vnNeighbors a ∩ L) = G.vnNeighbors a ∩ D := by
            ext i
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, D']
            constructor
            · rintro (⟨h1, h2, _⟩ | ⟨h1, h2⟩)
              · exact ⟨h1, h2⟩
              · exact ⟨h1, hcsub h2⟩
            · rintro ⟨h1, h2⟩
              by_cases hiL : i ∈ L
              · exact Or.inr ⟨h1, hiL⟩
              · exact Or.inl ⟨h1, h2, hiL⟩
          have hdisj : Disjoint (G.vnNeighbors a ∩ D') (G.vnNeighbors a ∩ L) :=
            Finset.disjoint_left.mpr fun i h1 h2 ↦
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
          have hcard_eq : (G.vnNeighbors a ∩ D').card + (G.vnNeighbors a ∩ L).card =
              (G.vnNeighbors a ∩ D).card := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion]
          have hsum_even : Even ((G.vnNeighbors a ∩ D').card + (G.vnNeighbors a ∩ L).card) := by
            rw [hcard_eq]; exact heven a
          have hL_even : Even (G.vnNeighbors a ∩ L).card :=
            even_card_inter_edges_toFinset_of_isCycle hc a
          exact (Nat.even_add.mp hsum_even).mpr hL_even
        obtain ⟨cs', hcs'_cyc, hcs'_disj, hcs'_fold⟩ := ih D' (by omega) hdeg' heven'
        refine ⟨⟨a₀, c⟩ :: cs', ?_, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hc
          · exact hcs'_cyc p hp
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun S hS ↦ ?_, hcs'_disj⟩
          rw [List.mem_map] at hS
          obtain ⟨p, hp, rfl⟩ := hS
          have hsub_fold : ∀ (l : List (Σ a : F, (factorEdgeGraph G).Walk a a)),
              ∀ q ∈ l, q.2.edges.toFinset ⊆ l.foldr (fun r s ↦ r.2.edges.toFinset ∪ s) ∅ := by
            intro l q hq
            induction l with
            | nil => simp at hq
            | cons r l ihl =>
                simp only [List.mem_cons] at hq
                rcases hq with rfl | hq
                · exact Finset.subset_union_left
                · exact (ihl hq).trans Finset.subset_union_right
          have hpD' : p.2.edges.toFinset ⊆ D' := by
            rw [← hcs'_fold]
            exact hsub_fold cs' p hp
          exact Finset.disjoint_left.mpr fun i hiL hiS ↦
            (Finset.mem_sdiff.mp (hpD' hiS)).2 hiL
        · simp only [List.foldr_cons, hcs'_fold]
          exact Finset.union_sdiff_of_subset hcsub
      · rw [Finset.not_nonempty_iff_eq_empty] at hD
        subst hD
        exact ⟨[], by simp, by simp, rfl⟩

/-- **Cycle Decomposition Theorem**: Every subset `D` of degree-2 variable nodes having even
intersection with every factor-node neighborhood decomposes into a pairwise edge-disjoint list of
simple cycles in `factorEdgeGraph G`. -/
theorem exists_cycle_decomposition_of_even_inter [DecidableEq V] {G : TannerGraph V F}
    {D : Finset V} (hdeg : ∀ i ∈ D, G.vnDegree i = 2)
    (heven : ∀ a : F, Even (G.vnNeighbors a ∩ D).card) :
    ∃ cs : List (Σ a : F, (factorEdgeGraph G).Walk a a),
      (∀ p ∈ cs, p.2.IsCycle) ∧
      (cs.map fun p ↦ p.2.edges.toFinset).Pairwise Disjoint ∧
      cs.foldr (fun p s ↦ p.2.edges.toFinset ∪ s) ∅ = D :=
  exists_cycle_decomp_nat D.card D le_rfl hdeg heven

omit [Fintype V] [Fintype F] in
private lemma sum_eq_sum_foldr_of_pairwise [DecidableEq V] {α : Type*}
    (f : V → ℤ) (g : α → Finset V) (l : List α)
    (hdisj : (l.map g).Pairwise Disjoint) :
    ∑ i ∈ l.foldr (fun a s ↦ g a ∪ s) ∅, f i = (l.map fun a ↦ ∑ i ∈ g a, f i).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.pairwise_cons] at hdisj
      simp only [List.foldr_cons, List.map_cons, List.sum_cons]
      have ha_disj : Disjoint (g a) (l.foldr (fun b s ↦ g b ∪ s) ∅) := by
        rw [Finset.disjoint_left]
        intro i hia hi_fold
        have hex : ∃ b ∈ l, i ∈ g b := by
          clear hdisj ih hia
          induction l with
          | nil => simp at hi_fold
          | cons b l ihl =>
              simp only [List.foldr_cons, Finset.mem_union] at hi_fold
              rcases hi_fold with hib | hi_fold
              · exact ⟨b, List.mem_cons_self, hib⟩
              · obtain ⟨c, hc, hic⟩ := ihl hi_fold
                exact ⟨c, List.mem_cons_of_mem b hc, hic⟩
        obtain ⟨b, hb, hib⟩ := hex
        exact (Finset.disjoint_left.mp (hdisj.1 (g b) (List.mem_map_of_mem hb))) hia hib
      rw [Finset.sum_union ha_disj, ih hdisj.2]

private lemma exists_neg_of_sum_neg (l : List ℤ) (h : l.sum < 0) : ∃ z ∈ l, z < 0 := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
      simp only [List.sum_cons] at h
      by_cases hz : z < 0
      · exact ⟨z, List.mem_cons_self, hz⟩
      · obtain ⟨w, hw, hwneg⟩ := ih (by omega)
        exact ⟨w, List.mem_cons_of_mem z hw, hwneg⟩

/-- Predicate asserting that `factorEdgeGraph G` contains a simple cycle with strictly negative
residual `goWeight x y` sum. -/
def HasNegCycle (G : TannerGraph V F) [DecidableEq V] (x y : V → ZMod 2) : Prop :=
  ∃ (a : F) (c : (factorEdgeGraph G).Walk a a),
    c.IsCycle ∧ ∑ i ∈ c.edges.toFinset, goWeight x y i < 0

/-- Definitional characterization of `HasNegCycle`. -/
theorem hasNegCycle_def (G : TannerGraph V F) [DecidableEq V] (x y : V → ZMod 2) :
    HasNegCycle G x y ↔
      ∃ (a : F) (c : (factorEdgeGraph G).Walk a a),
        c.IsCycle ∧ ∑ i ∈ c.edges.toFinset, goWeight x y i < 0 := by
  rfl

/-- Predicate asserting that `factorEdgeGraph G` contains a closed trail with strictly negative
residual `goWeight x y` sum. -/
def HasNegClosedTrail (G : TannerGraph V F) [DecidableEq V] (x y : V → ZMod 2) : Prop :=
  ∃ (a : F) (p : (factorEdgeGraph G).Walk a a),
    p.IsTrail ∧ ∑ i ∈ p.edges.toFinset, goWeight x y i < 0

/-- Definitional characterization of `HasNegClosedTrail`. -/
theorem hasNegClosedTrail_def (G : TannerGraph V F) [DecidableEq V] (x y : V → ZMod 2) :
    HasNegClosedTrail G x y ↔
      ∃ (a : F) (p : (factorEdgeGraph G).Walk a a),
        p.IsTrail ∧ ∑ i ∈ p.edges.toFinset, goWeight x y i < 0 := by
  rfl

/-- Any negative-weight simple cycle gives a negative-weight closed trail. -/
theorem HasNegCycle.hasNegClosedTrail {G : TannerGraph V F} [DecidableEq V] {x y : V → ZMod 2}
    (h : HasNegCycle G x y) : HasNegClosedTrail G x y := by
  obtain ⟨a, c, hc, hneg⟩ := h
  exact ⟨a, c, hc.isTrail, hneg⟩

/-- **GO Optimality Witness**: On a 2-regular Tanner graph `G`, if a codeword `x` does not globally
minimize `hammingDist · y` over `G.toBinaryMatrix.checkedBy`, then `factorEdgeGraph G` contains a
strictly negative-weight simple cycle under `goWeight x y`. -/
theorem exists_neg_cycle_of_not_isMin_hammingDist [DecidableEq V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x y : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy)
    (hnot : ∃ x' ∈ G.toBinaryMatrix.checkedBy, hammingDist x' y < hammingDist x y) :
    HasNegCycle G x y := by
  obtain ⟨x', hx', hlt⟩ := hnot
  let D : Finset V := Finset.univ.filter fun i : V ↦ x i ≠ x' i
  have hsum_neg : ∑ i ∈ D, goWeight x y i < 0 := by
    have hdiff : x + indicatorWord D = x' := (eq_add_indicatorWord_diff x x').symm
    have hint := hammingDist_add_indicator_int x y D
    rw [hdiff] at hint
    have hlt_int : (hammingDist x' y : ℤ) < (hammingDist x y : ℤ) := Int.ofNat_lt.mpr hlt
    omega
  have heven : ∀ a : F, Even (G.vnNeighbors a ∩ D).card :=
    even_card_inter_diff_of_mem_checkedBy G hx hx'
  obtain ⟨cs, hcs_cyc, hcs_disj, hcs_fold⟩ :=
    exists_cycle_decomposition_of_even_inter (fun i _ ↦ hreg i) heven
  have hsum_split :
      ∑ i ∈ D, goWeight x y i = (cs.map fun p ↦ ∑ i ∈ p.2.edges.toFinset, goWeight x y i).sum := by
    rw [← hcs_fold]
    exact sum_eq_sum_foldr_of_pairwise (goWeight x y) (fun p ↦ p.2.edges.toFinset) cs hcs_disj
  rw [hsum_split] at hsum_neg
  obtain ⟨w, hw_mem, hw_neg⟩ := exists_neg_of_sum_neg _ hsum_neg
  rw [List.mem_map] at hw_mem
  obtain ⟨p, hp_mem, rfl⟩ := hw_mem
  exact ⟨p.1, p.2, hcs_cyc p hp_mem, hw_neg⟩

/-- **Global Optimality Theorem (Hamming distance vs. simple cycles)**: On a 2-regular Tanner
graph `G`, a codeword `x ∈ G.toBinaryMatrix.checkedBy` globally minimizes `hammingDist · y` iff
`factorEdgeGraph G` has no negative-weight simple cycle under `goWeight x y`. -/
theorem isMin_hammingDist_iff_no_neg_cycle [DecidableEq V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x y : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    (∀ x' ∈ G.toBinaryMatrix.checkedBy, hammingDist x y ≤ hammingDist x' y) ↔
      ¬ HasNegCycle G x y := by
  constructor
  · intro hmin ⟨a, c, hc, hneg⟩
    have hx' : x + indicatorWord c.edges.toFinset ∈ G.toBinaryMatrix.checkedBy :=
      add_indicator_edges_mem_checkedBy_of_isCycle G hx hc
    have hlt := hammingDist_add_indicator_lt_of_sum_neg x y hneg
    have hle := hmin _ hx'
    omega
  · intro hno x' hx'
    by_contra hnot
    push Not at hnot
    exact hno (exists_neg_cycle_of_not_isMin_hammingDist G hreg hx ⟨x', hx', hnot⟩)

/-- **Global Optimality Theorem (closed trails)**: On a 2-regular Tanner graph `G`, a codeword `x`
globally minimizes `hammingDist · y` iff `factorEdgeGraph G` has no negative-weight closed trail
under `goWeight x y`. -/
theorem isMin_hammingDist_iff_no_neg_closedTrail [DecidableEq V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x y : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    (∀ x' ∈ G.toBinaryMatrix.checkedBy, hammingDist x y ≤ hammingDist x' y) ↔
      ¬ HasNegClosedTrail G x y := by
  constructor
  · intro hmin ⟨a, p, hp, hneg⟩
    have hx' : x + indicatorWord p.edges.toFinset ∈ G.toBinaryMatrix.checkedBy :=
      add_indicator_edges_mem_checkedBy_of_isTrail G hx hp
    have hlt := hammingDist_add_indicator_lt_of_sum_neg x y hneg
    have hle := hmin _ hx'
    omega
  · intro hno
    exact (isMin_hammingDist_iff_no_neg_cycle G hreg hx).mpr fun hcyc ↦ hno hcyc.hasNegClosedTrail

/-- Characterization of attaining `minHammingDist G.toBinaryMatrix.checkedBy y` via absence of
negative-weight simple cycles. -/
theorem hammingDist_eq_minHammingDist_iff_no_neg_cycle [DecidableEq V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x y : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    hammingDist x y = minHammingDist G.toBinaryMatrix.checkedBy y ↔ ¬ HasNegCycle G x y := by
  rw [← isMin_hammingDist_iff_no_neg_cycle G hreg hx]
  constructor
  · intro heq x' hx'
    rw [heq]
    exact minHammingDist_le_of_mem hx'
  · intro hmin
    obtain ⟨x', hx', hmin'⟩ := exists_mem_hammingDist_eq_minHammingDist G.toBinaryMatrix.checkedBy y
    exact le_antisymm (by rw [← hmin']; exact hmin x' hx') (minHammingDist_le_of_mem hx)

/-- **Global Optimality Theorem (normalized distortion)**: On a nonempty 2-regular Tanner graph
`G`, a codeword `x` minimizes `distortion · y` iff `factorEdgeGraph G` has no negative-weight
simple cycle. -/
theorem isMin_distortion_iff_no_neg_cycle [DecidableEq V] [Nonempty V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x y : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    (∀ x' ∈ G.toBinaryMatrix.checkedBy, distortion x y ≤ distortion x' y) ↔
      ¬ HasNegCycle G x y := by
  rw [← isMin_hammingDist_iff_no_neg_cycle G hreg hx]
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine forall₂_congr fun x' _ ↦ ?_
  rw [distortion_apply, distortion_apply, div_le_div_iff_of_pos_right hcard, Nat.cast_le]

/-- **Global Optimality Theorem (XORSAT Ising energy)**: On a 2-regular Tanner graph `G`, a
codeword `x` minimizes `xorsatEnergy (fun i ↦ spinOfBit (y i))` iff `factorEdgeGraph G` has no
negative-weight simple cycle. -/
theorem isMin_xorsatEnergy_iff_no_neg_cycle [DecidableEq V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x y : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    (∀ x' ∈ G.toBinaryMatrix.checkedBy,
        xorsatEnergy (fun i ↦ spinOfBit (y i)) x ≤
          xorsatEnergy (fun i ↦ spinOfBit (y i)) x') ↔
      ¬ HasNegCycle G x y := by
  rw [← isMin_hammingDist_iff_no_neg_cycle G hreg hx]
  refine forall₂_congr fun x' _ ↦ ?_
  exact xorsatEnergy_spinOfBit_le_iff y x x'

end CycleDecomposition

/-! ### 4. GO Algorithm Definition, Termination, and Exactness -/

section GOAlgorithm

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Single step of the Greedy Optimal (GO) algorithm: if `factorEdgeGraph G` admits a
negative-weight simple cycle under `goWeight x y`, flip the variables on that cycle; otherwise
return `x` unchanged. -/
noncomputable def goStep (G : TannerGraph V F) [DecidableEq V] (x y : V → ZMod 2) :
    V → ZMod 2 :=
  match Classical.propDecidable (HasNegCycle G x y) with
  | isTrue h => x + indicatorWord h.choose_spec.choose.edges.toFinset
  | isFalse _ => x

/-- When no negative-weight cycle exists, `goStep` leaves `x` fixed. -/
theorem goStep_eq_self_of_not_hasNegCycle [DecidableEq V] (G : TannerGraph V F) {x y : V → ZMod 2}
    (h : ¬ HasNegCycle G x y) : goStep G x y = x := by
  classical
  dsimp only [goStep]
  cases hc : Classical.propDecidable (HasNegCycle G x y) with
  | isTrue hyes => exact absurd hyes h
  | isFalse _ => rfl

/-- When a negative-weight cycle exists, `goStep` flips the edges of some negative-weight simple
cycle in `factorEdgeGraph G`. -/
theorem exists_cycle_goStep_of_hasNegCycle [DecidableEq V] (G : TannerGraph V F)
    {x y : V → ZMod 2} (h : HasNegCycle G x y) :
    ∃ (a : F) (c : (factorEdgeGraph G).Walk a a),
      c.IsCycle ∧ ∑ i ∈ c.edges.toFinset, goWeight x y i < 0 ∧
        goStep G x y = x + indicatorWord c.edges.toFinset := by
  dsimp only [goStep]
  cases hc : Classical.propDecidable (HasNegCycle G x y) with
  | isTrue hyes =>
      exact ⟨hyes.choose, hyes.choose_spec.choose, hyes.choose_spec.choose_spec.1,
        hyes.choose_spec.choose_spec.2, rfl⟩
  | isFalse hno => exact absurd h hno

/-- `goStep` preserves codeword membership in `G.toBinaryMatrix.checkedBy`. -/
theorem goStep_mem_checkedBy [DecidableEq V] (G : TannerGraph V F) {x y : V → ZMod 2}
    (hx : x ∈ G.toBinaryMatrix.checkedBy) :
    goStep G x y ∈ G.toBinaryMatrix.checkedBy := by
  by_cases h : HasNegCycle G x y
  · obtain ⟨a, c, hc, _, heq⟩ := exists_cycle_goStep_of_hasNegCycle G h
    rw [heq]
    exact add_indicator_edges_mem_checkedBy_of_isCycle G hx hc
  · rw [goStep_eq_self_of_not_hasNegCycle G h]
    exact hx

/-- If `HasNegCycle G x y` holds, a single GO step strictly decreases `hammingDist · y`. -/
theorem hammingDist_goStep_lt [DecidableEq V] (G : TannerGraph V F) {x y : V → ZMod 2}
    (h : HasNegCycle G x y) :
    hammingDist (goStep G x y) y < hammingDist x y := by
  obtain ⟨a, c, _, hneg, heq⟩ := exists_cycle_goStep_of_hasNegCycle G h
  rw [heq]
  exact hammingDist_add_indicator_lt_of_sum_neg x y hneg

/-- Every GO step is non-increasing in `hammingDist · y`. -/
theorem hammingDist_goStep_le [DecidableEq V] (G : TannerGraph V F) (x y : V → ZMod 2) :
    hammingDist (goStep G x y) y ≤ hammingDist x y := by
  by_cases h : HasNegCycle G x y
  · exact (hammingDist_goStep_lt G h).le
  · rw [goStep_eq_self_of_not_hasNegCycle G h]

/-- Full Greedy Optimal (GO) algorithm iterating `goStep` until no negative-weight simple cycle
remains. Termination is guaranteed by strict decrease of `hammingDist x y : ℕ`. -/
noncomputable def goRun (G : TannerGraph V F) [DecidableEq V] (x y : V → ZMod 2) :
    V → ZMod 2 := by
  classical
  exact if h : HasNegCycle G x y then goRun G (goStep G x y) y else x
termination_by hammingDist x y
decreasing_by
  exact hammingDist_goStep_lt G h

/-- Unfolding equation for `goRun` when a negative-weight cycle exists. -/
theorem goRun_of_hasNegCycle [DecidableEq V] (G : TannerGraph V F) {x y : V → ZMod 2}
    (h : HasNegCycle G x y) :
    goRun G x y = goRun G (goStep G x y) y := by
  classical
  conv_lhs => rw [goRun]
  exact dite_eq_left_of_eq_true (eq_true h) ▸ rfl

/-- Unfolding equation for `goRun` at a local optimum (no negative-weight cycle). -/
theorem goRun_of_not_hasNegCycle [DecidableEq V] (G : TannerGraph V F) {x y : V → ZMod 2}
    (h : ¬ HasNegCycle G x y) :
    goRun G x y = x := by
  classical
  conv_lhs => rw [goRun]
  exact dite_eq_right_of_eq_false (eq_false h) ▸ rfl

/-- `goRun` preserves codeword membership in `G.toBinaryMatrix.checkedBy`. -/
theorem goRun_mem_checkedBy [DecidableEq V] (G : TannerGraph V F) {x₀ y : V → ZMod 2}
    (hx₀ : x₀ ∈ G.toBinaryMatrix.checkedBy) :
    goRun G x₀ y ∈ G.toBinaryMatrix.checkedBy := by
  by_cases h : HasNegCycle G x₀ y
  · rw [goRun_of_hasNegCycle G h]
    exact goRun_mem_checkedBy G (goStep_mem_checkedBy G hx₀)
  · rw [goRun_of_not_hasNegCycle G h]
    exact hx₀
termination_by hammingDist x₀ y
decreasing_by
  exact hammingDist_goStep_lt G h

/-- `goRun` never increases `hammingDist · y`. -/
theorem hammingDist_goRun_le [DecidableEq V] (G : TannerGraph V F) (x₀ y : V → ZMod 2) :
    hammingDist (goRun G x₀ y) y ≤ hammingDist x₀ y := by
  by_cases h : HasNegCycle G x₀ y
  · rw [goRun_of_hasNegCycle G h]
    exact (hammingDist_goRun_le G (goStep G x₀ y) y).trans (hammingDist_goStep_lt G h).le
  · rw [goRun_of_not_hasNegCycle G h]
termination_by hammingDist x₀ y
decreasing_by
  exact hammingDist_goStep_lt G h

/-- Upon termination, the output of `goRun` has no negative-weight simple cycle in
`factorEdgeGraph G`. -/
theorem not_hasNegCycle_goRun [DecidableEq V] (G : TannerGraph V F) (x₀ y : V → ZMod 2) :
    ¬ HasNegCycle G (goRun G x₀ y) y := by
  by_cases h : HasNegCycle G x₀ y
  · rw [goRun_of_hasNegCycle G h]
    exact not_hasNegCycle_goRun G (goStep G x₀ y) y
  · rw [goRun_of_not_hasNegCycle G h]
    exact h
termination_by hammingDist x₀ y
decreasing_by
  exact hammingDist_goStep_lt G h

/-- **Exact Global Optimality of GO**: On any 2-regular Tanner graph `G`, starting from any
codeword `x₀ ∈ G.toBinaryMatrix.checkedBy`, `goRun G x₀ y` returns a codeword globally minimizing
`hammingDist · y` over `G.toBinaryMatrix.checkedBy`. -/
theorem isMin_hammingDist_goRun [DecidableEq V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x₀ y : V → ZMod 2}
    (hx₀ : x₀ ∈ G.toBinaryMatrix.checkedBy) :
    ∀ x' ∈ G.toBinaryMatrix.checkedBy, hammingDist (goRun G x₀ y) y ≤ hammingDist x' y :=
  (isMin_hammingDist_iff_no_neg_cycle G hreg (goRun_mem_checkedBy G hx₀)).mpr
    (not_hasNegCycle_goRun G x₀ y)

/-- Starting from any codeword `x₀` on a 2-regular Tanner graph `G`, `goRun G x₀ y` attains
`minHammingDist G.toBinaryMatrix.checkedBy y`. -/
theorem hammingDist_goRun_eq_minHammingDist [DecidableEq V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x₀ y : V → ZMod 2}
    (hx₀ : x₀ ∈ G.toBinaryMatrix.checkedBy) :
    hammingDist (goRun G x₀ y) y = minHammingDist G.toBinaryMatrix.checkedBy y :=
  (hammingDist_eq_minHammingDist_iff_no_neg_cycle G hreg (goRun_mem_checkedBy G hx₀)).mpr
    (not_hasNegCycle_goRun G x₀ y)

/-- On any 2-regular Tanner graph `G`, `goRun G x₀ y` attains
`minDistortion G.toBinaryMatrix.checkedBy y`. -/
theorem distortion_goRun_eq_minDistortion [DecidableEq V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x₀ y : V → ZMod 2}
    (hx₀ : x₀ ∈ G.toBinaryMatrix.checkedBy) :
    distortion (goRun G x₀ y) y = minDistortion G.toBinaryMatrix.checkedBy y := by
  rw [distortion_apply, minDistortion_apply, hammingDist_goRun_eq_minHammingDist G hreg hx₀]

/-- Starting from any codeword `x₀` on a 2-regular Tanner graph `G`, `goRun G x₀ y` globally
minimizes `xorsatEnergy (fun i ↦ spinOfBit (y i))` over `G.toBinaryMatrix.checkedBy`. -/
theorem xorsatEnergy_goRun_isMin [DecidableEq V] (G : TannerGraph V F)
    (hreg : ∀ i : V, G.vnDegree i = 2) {x₀ y : V → ZMod 2}
    (hx₀ : x₀ ∈ G.toBinaryMatrix.checkedBy) :
    ∀ x' ∈ G.toBinaryMatrix.checkedBy,
      xorsatEnergy (fun i ↦ spinOfBit (y i)) (goRun G x₀ y) ≤
        xorsatEnergy (fun i ↦ spinOfBit (y i)) x' :=
  (isMin_xorsatEnergy_iff_no_neg_cycle G hreg (goRun_mem_checkedBy G hx₀)).mpr
    (not_hasNegCycle_goRun G x₀ y)

end GOAlgorithm

/-! ### 5. Reduction from `{1, 2}`-Degree Cycle Codes via Redundant Parity Check -/

section DegreeOneTwoReduction

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Append a single check node `Sum.inr ()` connected to all degree-1 (leaf) variable nodes of `G`.
For cycle codes with variable degrees in `{1, 2}`, this turns every variable node into a degree-2
node while adding only the GF(2) sum of all existing rows, leaving the checked code unchanged. -/
def addParityCheck (G : TannerGraph V F) : TannerGraph V (F ⊕ Unit) where
  adj v c := match c with
    | .inl a => G.adj v a
    | .inr () => G.vnDegree v = 1
  decAdj v c := match c with
    | .inl a => G.decAdj v a
    | .inr () => inferInstanceAs (Decidable (G.vnDegree v = 1))

/-- Definitional characterization of adjacency in `addParityCheck G`. -/
theorem addParityCheck_def (G : TannerGraph V F) (v : V) (c : F ⊕ Unit) :
    (addParityCheck G).adj v c ↔ match c with
      | .inl a => G.adj v a
      | .inr () => G.vnDegree v = 1 := by
  rfl

/-- Adjacency to an original check node `Sum.inl a` in `addParityCheck G`. -/
@[simp, grind =]
theorem addParityCheck_adj_inl (G : TannerGraph V F) (v : V) (a : F) :
    (addParityCheck G).adj v (Sum.inl a) ↔ G.adj v a := by
  rfl

/-- Adjacency to the appended check node `Sum.inr ()` in `addParityCheck G`. -/
@[simp, grind =]
theorem addParityCheck_adj_inr (G : TannerGraph V F) (v : V) :
    (addParityCheck G).adj v (Sum.inr ()) ↔ G.vnDegree v = 1 := by
  rfl

/-- `addParityCheck G` increases the degree of every degree-1 variable node by `1` and preserves all
other variable degrees. -/
theorem vnDegree_addParityCheck (G : TannerGraph V F) (v : V) :
    (addParityCheck G).vnDegree v =
      if G.vnDegree v = 1 then G.vnDegree v + 1 else G.vnDegree v := by
  classical
  let m : Finset (F ⊕ Unit) := (G.checkNeighbors v).map ⟨Sum.inl, Sum.inl_injective⟩
  have hm_card : m.card = G.vnDegree v := by
    rw [Finset.card_map, ← G.vnDegree_def]
  have hm_not : Sum.inr () ∉ m := by simp [m]
  by_cases hv : G.vnDegree v = 1
  · have hset : (addParityCheck G).checkNeighbors v = insert (Sum.inr ()) m := by
      ext c
      rcases c with a | u
      · simp [m]
      · cases u
        simp [m, hv]
    rw [TannerGraph.vnDegree_def, hset, Finset.card_insert_of_notMem hm_not, hm_card]
    simp [hv]
  · have hset : (addParityCheck G).checkNeighbors v = m := by
      ext c
      rcases c with a | u
      · simp [m]
      · cases u
        simp [m, hv]
    rw [TannerGraph.vnDegree_def, hset, hm_card]
    simp [hv]

/-- If every variable node of `G` has degree `1` or `2`, then `addParityCheck G` is `2`-regular on
variable nodes. -/
theorem vnDegree_addParityCheck_eq_two (G : TannerGraph V F)
    (hdeg : ∀ v : V, G.vnDegree v = 1 ∨ G.vnDegree v = 2) (v : V) :
    (addParityCheck G).vnDegree v = 2 := by
  rw [vnDegree_addParityCheck]
  rcases hdeg v with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Row `Sum.inl a` of `(addParityCheck G).toBinaryMatrix` agrees with row `a` of
`G.toBinaryMatrix`. -/
@[simp]
theorem toBinaryMatrix_addParityCheck_inl (G : TannerGraph V F) (a : F) :
    (addParityCheck G).toBinaryMatrix (Sum.inl a) = G.toBinaryMatrix a := by
  ext v
  simp [TannerGraph.toBinaryMatrix_apply]

/-- When every variable node of `G` has degree at most `2`, the appended check row `Sum.inr ()`
equals the GF(2) sum of all original rows of `G.toBinaryMatrix`. -/
theorem addParityCheck_row_inr_eq_sum (G : TannerGraph V F)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) :
    (addParityCheck G).toBinaryMatrix (Sum.inr ()) = ∑ a : F, G.toBinaryMatrix a := by
  let R : F → V → ZMod 2 := fun a ↦ G.toBinaryMatrix a
  change (addParityCheck G).toBinaryMatrix (Sum.inr ()) = ∑ a : F, R a
  ext v
  rw [TannerGraph.toBinaryMatrix_apply, Finset.sum_apply]
  have hboole : (∑ a : F, R a v) = ((G.vnDegree v : ℕ) : ZMod 2) := by
    simp only [R, TannerGraph.toBinaryMatrix_apply, Finset.sum_boole, G.vnDegree_def,
      G.checkNeighbors_def]
  rw [hboole]
  have hcases : G.vnDegree v = 0 ∨ G.vnDegree v = 1 ∨ G.vnDegree v = 2 := by
    have := hdeg v; omega
  rcases hcases with h0 | h1 | h2
  · have hnot : ¬ (addParityCheck G).adj v (Sum.inr ()) := by
      rw [addParityCheck_adj_inr]; omega
    simp [hnot, h0]
  · have hyes : (addParityCheck G).adj v (Sum.inr ()) := by
      rw [addParityCheck_adj_inr]; exact h1
    simp [hyes, h1]
  · have hnot : ¬ (addParityCheck G).adj v (Sum.inr ()) := by
      rw [addParityCheck_adj_inr]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, h2]
    decide

/-- Appending the leaf parity-sum check preserves the matrix row space when all variable degrees are
at most `2`. -/
theorem generatedBy_addParityCheck_eq (G : TannerGraph V F)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) :
    (addParityCheck G).toBinaryMatrix.generatedBy = G.toBinaryMatrix.generatedBy := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.generatedBy_le_iff]
    rintro (a | ⟨⟩)
    · have hrow : (addParityCheck G).toBinaryMatrix.row (Sum.inl a) = G.toBinaryMatrix.row a :=
        toBinaryMatrix_addParityCheck_inl G a
      rw [hrow]
      exact G.toBinaryMatrix.row_mem_generatedBy a
    · have hrow : (addParityCheck G).toBinaryMatrix.row (Sum.inr ()) =
          ∑ a : F, G.toBinaryMatrix.row a :=
        addParityCheck_row_inr_eq_sum G hdeg
      rw [hrow]
      exact Submodule.sum_mem _ fun a _ ↦ G.toBinaryMatrix.row_mem_generatedBy a
  · rw [Matrix.generatedBy_le_iff]
    intro a
    have hrow : G.toBinaryMatrix.row a = (addParityCheck G).toBinaryMatrix.row (Sum.inl a) :=
      (toBinaryMatrix_addParityCheck_inl G a).symm
    rw [hrow]
    exact (addParityCheck G).toBinaryMatrix.row_mem_generatedBy (Sum.inl a)

/-- **Codebook Invariance under `addParityCheck`**: When every variable node of `G` has degree at
most `2`, the checked linear code of `addParityCheck G` equals that of `G`. -/
theorem checkedBy_addParityCheck_eq (G : TannerGraph V F)
    (hdeg : ∀ v : V, G.vnDegree v ≤ 2) :
    (addParityCheck G).toBinaryMatrix.checkedBy = G.toBinaryMatrix.checkedBy :=
  Matrix.checkedBy_eq_of_generatedBy_eq (generatedBy_addParityCheck_eq G hdeg)

/-- **Reduction of `{1, 2}`-degree cycle codes to GO**: Running `goRun` on `addParityCheck G`
from any codeword `x₀ ∈ G.toBinaryMatrix.checkedBy` produces a codeword of `G` that globally
minimizes `hammingDist · y` over `G.toBinaryMatrix.checkedBy`. -/
theorem isMin_hammingDist_goRun_addParityCheck [DecidableEq V] (G : TannerGraph V F)
    (hdeg : ∀ v : V, G.vnDegree v = 1 ∨ G.vnDegree v = 2) {x₀ y : V → ZMod 2}
    (hx₀ : x₀ ∈ G.toBinaryMatrix.checkedBy) :
    goRun (addParityCheck G) x₀ y ∈ G.toBinaryMatrix.checkedBy ∧
      ∀ x' ∈ G.toBinaryMatrix.checkedBy,
        hammingDist (goRun (addParityCheck G) x₀ y) y ≤ hammingDist x' y := by
  have hle2 : ∀ v : V, G.vnDegree v ≤ 2 := fun v ↦ by rcases hdeg v with h | h <;> omega
  have hcode : (addParityCheck G).toBinaryMatrix.checkedBy = G.toBinaryMatrix.checkedBy :=
    checkedBy_addParityCheck_eq G hle2
  have hx₀' : x₀ ∈ (addParityCheck G).toBinaryMatrix.checkedBy := hcode.symm ▸ hx₀
  have hreg : ∀ v : V, (addParityCheck G).vnDegree v = 2 := vnDegree_addParityCheck_eq_two G hdeg
  refine ⟨hcode ▸ goRun_mem_checkedBy (addParityCheck G) hx₀', fun x' hx' ↦ ?_⟩
  exact isMin_hammingDist_goRun (addParityCheck G) hreg hx₀' x' (hcode.symm ▸ hx')

/-- `goRun` on `addParityCheck G` attains `minHammingDist G.toBinaryMatrix.checkedBy y` for any
`{1, 2}`-degree cycle code `G`. -/
theorem hammingDist_goRun_addParityCheck_eq_minHammingDist [DecidableEq V] (G : TannerGraph V F)
    (hdeg : ∀ v : V, G.vnDegree v = 1 ∨ G.vnDegree v = 2) {x₀ y : V → ZMod 2}
    (hx₀ : x₀ ∈ G.toBinaryMatrix.checkedBy) :
    hammingDist (goRun (addParityCheck G) x₀ y) y =
      minHammingDist G.toBinaryMatrix.checkedBy y := by
  have hle2 : ∀ v : V, G.vnDegree v ≤ 2 := fun v ↦ by rcases hdeg v with h | h <;> omega
  have hcode : (addParityCheck G).toBinaryMatrix.checkedBy = G.toBinaryMatrix.checkedBy :=
    checkedBy_addParityCheck_eq G hle2
  rw [← hcode]
  exact hammingDist_goRun_eq_minHammingDist (addParityCheck G)
    (vnDegree_addParityCheck_eq_two G hdeg) (hcode.symm ▸ hx₀)

end DegreeOneTwoReduction

/-! ### 6. Non-Vacuity Examples -/

section Examples

/-- A 3-variable, 3-check 2-regular cycle Tanner graph (triangle). -/
def triangleTanner : TannerGraph (Fin 3) (Fin 3) where
  adj i a := a = i ∨ a = i + 1

private lemma triangleTanner_vnDegree (i : Fin 3) : triangleTanner.vnDegree i = 2 := by
  fin_cases i <;> decide

/-- `factorEdgeGraph triangleTanner` is simple and GO strictly improves `x₀ = 0` toward
`y = fun _ ↦ 1`, reaching the global minimum distance `0`. -/
theorem triangleTanner_go_example :
    (factorEdgeGraph triangleTanner).Simple ∧
      HasNegCycle triangleTanner 0 (fun _ ↦ 1) ∧
      hammingDist (goRun triangleTanner 0 (fun _ ↦ 1)) (fun _ ↦ 1) = 0 := by
  have hreg : ∀ i : Fin 3, triangleTanner.vnDegree i = 2 := triangleTanner_vnDegree
  have hsimp : (factorEdgeGraph triangleTanner).Simple := by
    rw [factorEdgeGraph_simple_iff]
    intro i j _ _ hsame
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hsame (by decide)
  have h1mem : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ triangleTanner.toBinaryMatrix.checkedBy := by
    rw [triangleTanner.mem_checkedBy_toBinaryMatrix_iff]
    decide
  have hdist0 : hammingDist (fun _ : Fin 3 ↦ (1 : ZMod 2)) (fun _ ↦ 1) = 0 := hammingDist_self _
  have hdist_pos : 0 < hammingDist (0 : Fin 3 → ZMod 2) (fun _ ↦ 1) := by decide
  have hneg : HasNegCycle triangleTanner 0 (fun _ ↦ 1) :=
    exists_neg_cycle_of_not_isMin_hammingDist triangleTanner hreg
      triangleTanner.toBinaryMatrix.checkedBy.zero_mem ⟨fun _ ↦ 1, h1mem, by omega⟩
  have hmin := isMin_hammingDist_goRun triangleTanner hreg
    triangleTanner.toBinaryMatrix.checkedBy.zero_mem (y := fun _ ↦ 1)
    (fun _ ↦ 1) h1mem
  rw [hdist0] at hmin
  exact ⟨hsimp, hneg, Nat.eq_zero_of_le_zero hmin⟩

/-- A 2-variable, 2-check 2-regular Tanner graph whose factor multigraph has parallel edges. -/
def parallelTanner : TannerGraph (Fin 2) (Fin 2) where
  adj _ _ := True

private lemma parallelTanner_vnDegree (i : Fin 2) : parallelTanner.vnDegree i = 2 := by
  fin_cases i <;> decide

/-- `factorEdgeGraph parallelTanner` is not simple (witnessing parallel edges), admits a
negative-weight 2-cycle, and `goRun` attains global optimality at distance `0`. -/
theorem parallelTanner_multigraph_example :
    ¬ (factorEdgeGraph parallelTanner).Simple ∧
      HasNegCycle parallelTanner 0 (fun _ ↦ 1) ∧
      hammingDist (goRun parallelTanner 0 (fun _ ↦ 1)) (fun _ ↦ 1) = 0 := by
  have hreg : ∀ i : Fin 2, parallelTanner.vnDegree i = 2 := parallelTanner_vnDegree
  have hnsimp : ¬ (factorEdgeGraph parallelTanner).Simple := by
    rw [factorEdgeGraph_simple_iff]
    intro h
    have h01 : (0 : Fin 2) = 1 :=
      h 0 1 (hreg 0) (hreg 1) (by decide)
    exact absurd h01 (by decide)
  have h1mem : (fun _ : Fin 2 ↦ (1 : ZMod 2)) ∈ parallelTanner.toBinaryMatrix.checkedBy := by
    rw [parallelTanner.mem_checkedBy_toBinaryMatrix_iff]
    decide
  have h01 : (factorEdgeGraph parallelTanner).IsLink 0 0 1 := by
    rw [factorEdgeGraph_isLink]
    exact ⟨hreg 0, by decide, trivial, trivial⟩
  have h10 : (factorEdgeGraph parallelTanner).IsLink 1 1 0 := by
    rw [factorEdgeGraph_isLink]
    exact ⟨hreg 1, by decide, trivial, trivial⟩
  let c : (factorEdgeGraph parallelTanner).Walk 0 0 :=
    Graph.Walk.cons 0 h01 (Graph.Walk.cons 1 h10 .nil)
  have hcyc : c.IsCycle := by
    rw [Graph.Walk.cons_isCycle_iff]
    refine ⟨?_, by simp⟩
    rw [Graph.Walk.isPath_cons]
    exact ⟨by simp, by simp⟩
  have hsum : ∑ i ∈ c.edges.toFinset, goWeight (0 : Fin 2 → ZMod 2) (fun _ ↦ 1) i < 0 := by
    have hedges : c.edges.toFinset = {0, 1} := by
      simp [c]
    rw [hedges, Finset.sum_pair (by decide)]
    decide
  have hmin := isMin_hammingDist_goRun parallelTanner hreg
    parallelTanner.toBinaryMatrix.checkedBy.zero_mem (y := fun _ ↦ 1)
    (fun _ ↦ 1) h1mem
  rw [hammingDist_self] at hmin
  exact ⟨hnsimp, ⟨0, c, hcyc, hsum⟩, Nat.eq_zero_of_le_zero hmin⟩

/-- A 3-variable, 2-check chain Tanner graph with variable degrees `{1, 2, 1}`. -/
def chainDeg12Tanner : TannerGraph (Fin 3) (Fin 2) where
  adj i a := (a = 0 ∧ (i = 0 ∨ i = 1)) ∨ (a = 1 ∧ (i = 1 ∨ i = 2))

private lemma chainDeg12Tanner_deg :
    chainDeg12Tanner.vnDegree 0 = 1 ∧
      chainDeg12Tanner.vnDegree 1 = 2 ∧
      chainDeg12Tanner.vnDegree 2 = 1 := by
  decide

/-- The `addParityCheck` reduction converts `chainDeg12Tanner` into a 2-regular graph while
preserving the codebook, and `goRun` finds the optimal all-ones codeword at distance `0`. -/
theorem chainDeg12Tanner_reduction_example :
    (∀ v : Fin 3, (addParityCheck chainDeg12Tanner).vnDegree v = 2) ∧
      (addParityCheck chainDeg12Tanner).toBinaryMatrix.checkedBy =
        chainDeg12Tanner.toBinaryMatrix.checkedBy ∧
      hammingDist (goRun (addParityCheck chainDeg12Tanner) 0 (fun _ ↦ 1)) (fun _ ↦ 1) = 0 := by
  have hdeg12 : ∀ v : Fin 3, chainDeg12Tanner.vnDegree v = 1 ∨ chainDeg12Tanner.vnDegree v = 2 := by
    intro v
    fin_cases v
    · exact Or.inl chainDeg12Tanner_deg.1
    · exact Or.inr chainDeg12Tanner_deg.2.1
    · exact Or.inl chainDeg12Tanner_deg.2.2
  have hle2 : ∀ v : Fin 3, chainDeg12Tanner.vnDegree v ≤ 2 := fun v ↦ by
    rcases hdeg12 v with h | h <;> omega
  have h1mem : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ chainDeg12Tanner.toBinaryMatrix.checkedBy := by
    rw [chainDeg12Tanner.mem_checkedBy_toBinaryMatrix_iff]
    decide
  have hopt := isMin_hammingDist_goRun_addParityCheck chainDeg12Tanner hdeg12
    chainDeg12Tanner.toBinaryMatrix.checkedBy.zero_mem (y := fun _ ↦ 1)
  have hle0 := hopt.2 (fun _ ↦ 1) h1mem
  rw [hammingDist_self] at hle0
  exact ⟨vnDegree_addParityCheck_eq_two chainDeg12Tanner hdeg12,
    checkedBy_addParityCheck_eq chainDeg12Tanner hle2,
    Nat.eq_zero_of_le_zero hle0⟩

end Examples

end Papers.arxiv_2207_00504
