module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy McLennan-Smith, Alexander
   Kalloniatis, Simon Watt, Zlatko Jovanoski, Harvinder Sidhu, Dale Roberts, Isaac Towers,
   "Mathematical modelling of decision cycles in a competitive environment with neutral
   parties", arXiv:2212.07029 (v2), https://arxiv.org/abs/2212.07029. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2212_07029.GeneralModel
public import Papers.arxiv_2212_07029.TwoCluster

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Population Networks, Non-Trophic Rates, and Full Hybrid ODE

This module formalizes Sections 5.1–5.2 of `arXiv:2212.07029v2` under standard Lean axioms: the
concrete `Fin 21` organisational networks (`blueTreeGraph`, `greenRingGraph`, and
`threePopCombinedGraph`), the $3 \times 3$ block coupling matrices and graph Laplacians bridged to
Mathlib's `SimpleGraph.lapMatrix`, the non-trophic ecological and Holling tactical-agility rate
functions with dimensional-to-nondimensional rescaling, and the full three-population hybrid
Lanchester–Kuramoto ODE as an exact specialisation of `generalLanchesterRHS` and
`generalKuramotoRHS`.

## Main declarations

* **Concrete `Fin 21` networks and three-population block matrices**:
  `blueTreeGraph`, `blueTreeGraph_degree_root`, `blueTreeGraph_degree_depthOne`,
  `blueTreeGraph_degree_leaf`, `blueTreeGraph_edge_count`, `blueTreeGraph_connected`,
  `blueTreeGraph_isTree`, `greenRingGraph`, `greenRingGraph_isRegular`,
  `greenRingGraph_edge_count`, `threeEmb₁`, `threeEmb₂`, `threeEmb₃`, `threePopCombinedGraph`,
  `threePopCombinedGraph_red_strategic_no_inter`, `threePopCombinedGraph_comap_blue`,
  `threePopCombinedGraph_comap_red`, `threePopCombinedGraph_comap_green`, `fromThreeBlocks`,
  `threeAdj`, `threeCrossDeg`, `threeTotalCrossDeg`, `threeTotalCrossDeg_symm`, `threeDegMatrix`,
  `threeDegMatrix_mulVec_apply`, `threeIntraLaplacian`, `threeIntraLaplacian_eq_lapMatrix`,
  `threeIntraLaplacian_mulVec_const`, `threePopWeightMatrix`, `threePopFrustrationMatrix`,
  `threePopCombinedGraph_totalCrossDeg₁₂`, `threePopCombinedGraph_totalCrossDeg₁₃`,
  `threePopCombinedGraph_totalCrossDeg₂₃`, and `threePopCombinedGraph_red_strategic_crossDeg_zero`.
* **Non-trophic ecological and tactical rate functions**:
  `blueAgilityRate`, `blueAgilityRate_nonneg`, `blueAgilityRate_lt`, `blueAgilityRate_mono_P₂`,
  `tendsto_blueAgilityRate_atTop`, `greenGrowthRate`, `greenGrowthRate_mem_Icc`,
  `tendsto_greenGrowthRate_atTop`, `blueTacticalAgility`, `sub_blueTacticalAgility_eq`,
  `blueTacticalAgility_mem_Icc`, `tendsto_blueTacticalAgility_atTop`, `hollingResponse`,
  `hollingResponse_nonneg`, `hollingResponse_lt_inv`, `hollingResponse_sub_linear`,
  `abs_hollingResponse_sub_linear`, `tendsto_hollingResponse_atTop`, `greenFatigueRate`,
  `greenFatigueRate_mem_Icc`, and `hollingResponse_nondimensional_rescale`.
* **Full three-population hybrid ODE**:
  `threePopStress`, `threePopNodes`, `threePopCompetitionFn`,
  `threePopCompetitionFn_isNonCompetingPop_green`,
  `threePopCompetitionFn_isActivelyCompetingPop_blue`,
  `threePopCompetitionFn_isActivelyCompetingPop_red`, `threePopLanchesterRHS`,
  `generalLanchesterRHS_threePop_eq`, and `threePopPhaseRHS`.

## Source correspondence

* `main.tex` (arXiv:2212.07029v2):
  * Section 5.1, `\eqref{eq:matrices}` (lines 293–305): `blueTreeGraph`, `greenRingGraph`,
    `threePopCombinedGraph`, `threePopWeightMatrix`, `threePopFrustrationMatrix`.
  * Section 5.2, `\eqref{eq:fullcombatmodel}`–`\eqref{eq:nontrophic3}` and line 421:
    `blueAgilityRate`, `greenGrowthRate`, `blueTacticalAgility`, `hollingResponse`,
    `greenFatigueRate`, `hollingResponse_nondimensional_rescale`, `threePopStress`,
    `threePopNodes`, `threePopCompetitionFn`, `threePopLanchesterRHS`, `threePopPhaseRHS`.

## Formalization notes

None in the declarations of this module; Proposition 5.1 and Supplement Section 1.3 centroid/block
discrepancies are proved and documented in `ThreePopulation.lean` and
`README.md#formalization-notes`.
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2212_07029

/-! ### 1. Concrete `Fin 21` Organisational Networks and Three-Population Block Matrices -/

/-- Blue's hierarchical 4-ary depth-2 tree on `Fin 21` (`0` = root, `1..4` = depth-1 nodes,
`4*k+1..4*k+4` = leaves of depth-1 node `k`). -/
def blueTreeGraph : SimpleGraph (Fin 21) where
  Adj u v := (0 < v.val ∧ u.val = (v.val - 1) / 4) ∨ (0 < u.val ∧ v.val = (u.val - 1) / 4)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

/-- Decidability of adjacency for `blueTreeGraph`. -/
instance instDecidableRelBlueTreeGraphAdj : DecidableRel blueTreeGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((0 < v.val ∧ u.val = (v.val - 1) / 4) ∨ (0 < u.val ∧ v.val = (u.val - 1) / 4)))

/-- The root vertex `0` of `blueTreeGraph` has degree `4`. -/
theorem blueTreeGraph_degree_root : blueTreeGraph.degree 0 = 4 := by
  decide

/-- Every depth-1 node `k ∈ {1, 2, 3, 4}` of `blueTreeGraph` has degree `5` (parent `0` plus four
children). -/
theorem blueTreeGraph_degree_depthOne (k : Fin 21) (hk₁ : 1 ≤ k.val) (hk₂ : k.val ≤ 4) :
    blueTreeGraph.degree k = 5 := by
  revert hk₁ hk₂ k
  decide

/-- Every depth-2 leaf node `k ∈ {5, ..., 20}` of `blueTreeGraph` has degree `1`. -/
theorem blueTreeGraph_degree_leaf (k : Fin 21) (hk : 5 ≤ k.val) :
    blueTreeGraph.degree k = 1 := by
  revert hk k
  decide

/-- `blueTreeGraph` has exactly `20` edges. -/
theorem blueTreeGraph_edge_count : blueTreeGraph.edgeFinset.card = 20 := by
  have hsum := blueTreeGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 21, blueTreeGraph.degree v = 40 := by decide
  omega

/-- `blueTreeGraph` is connected: every node reaches the root `0` in at most two edges. -/
theorem blueTreeGraph_connected : blueTreeGraph.Connected := by
  have h0 : ∀ v : Fin 21, blueTreeGraph.Reachable 0 v := fun v ↦ by
    by_cases hv0 : v.val = 0
    · have : v = 0 := Fin.ext hv0
      subst this
      exact SimpleGraph.Reachable.refl 0
    · by_cases hv4 : v.val ≤ 4
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨by omega, by omega⟩)
      · let p : Fin 21 := ⟨(v.val - 1) / 4, by omega⟩
        have h0p : blueTreeGraph.Adj 0 p := Or.inl ⟨by dsimp [p]; omega, by dsimp [p]; omega⟩
        have hpv : blueTreeGraph.Adj p v := Or.inl ⟨by omega, rfl⟩
        exact h0p.reachable.trans hpv.reachable
  exact SimpleGraph.Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)

/-- `blueTreeGraph` is a tree (connected and acyclic). -/
theorem blueTreeGraph_isTree : blueTreeGraph.IsTree := by
  obtain ⟨T, hTG, hTtree⟩ := blueTreeGraph_connected.exists_isTree_le
  classical
  have hTcard : T.edgeFinset.card = 20 := by
    have h := hTtree.card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  have hsub : T.edgeFinset ⊆ blueTreeGraph.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTG he
  have heq_fin : T.edgeFinset = blueTreeGraph.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, blueTreeGraph_edge_count])
  have heq : T = blueTreeGraph := by
    rw [← SimpleGraph.edgeSet_inj]
    ext e
    simpa [SimpleGraph.mem_edgeFinset] using Finset.ext_iff.mp heq_fin e
  rwa [← heq]

/-- Green's initial 6-regular nearest-neighbour ring lattice on `Fin 21`, where distinct nodes `i`
and `j` are adjacent iff their circular distance on `ℤ/21ℤ` is at most `3`. -/
def greenRingGraph : SimpleGraph (Fin 21) where
  Adj i j := i ≠ j ∧ min (i - j).val (j - i).val ≤ 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [min_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency for `greenRingGraph`. -/
instance instDecidableRelGreenRingGraphAdj : DecidableRel greenRingGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i ≠ j ∧ min (i - j).val (j - i).val ≤ 3))

/-- Every vertex of `greenRingGraph` has degree `6`. -/
theorem greenRingGraph_isRegular : ∀ v : Fin 21, greenRingGraph.degree v = 6 := by
  decide

/-- `greenRingGraph` has exactly `63` edges. -/
theorem greenRingGraph_edge_count : greenRingGraph.edgeFinset.card = 63 := by
  have hsum := greenRingGraph.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin 21, greenRingGraph.degree v = 126 := by
    simp [greenRingGraph_isRegular]
  omega

/-- Canonical embedding of population `1` (Blue) into `V₁ ⊕ V₂ ⊕ V₃`. -/
def threeEmb₁ {V₁ V₂ V₃ : Type*} : V₁ → V₁ ⊕ V₂ ⊕ V₃ := Sum.inl

/-- Canonical embedding of population `2` (Red) into `V₁ ⊕ V₂ ⊕ V₃`. -/
def threeEmb₂ {V₁ V₂ V₃ : Type*} : V₂ → V₁ ⊕ V₂ ⊕ V₃ := Sum.inr ∘ Sum.inl

/-- Canonical embedding of population `3` (Green) into `V₁ ⊕ V₂ ⊕ V₃`. -/
def threeEmb₃ {V₁ V₂ V₃ : Type*} : V₃ → V₁ ⊕ V₂ ⊕ V₃ := Sum.inr ∘ Sum.inr

private lemma threeEmb₁_injective {V₁ V₂ V₃ : Type*} :
    Function.Injective (threeEmb₁ (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)) :=
  Sum.inl_injective

private lemma threeEmb₂_injective {V₁ V₂ V₃ : Type*} :
    Function.Injective (threeEmb₂ (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)) :=
  Sum.inr_injective.comp Sum.inl_injective

private lemma threeEmb₃_injective {V₁ V₂ V₃ : Type*} :
    Function.Injective (threeEmb₃ (V₁ := V₁) (V₂ := V₂) (V₃ := V₃)) :=
  Sum.inr_injective.comp Sum.inr_injective

/-- Concrete Section 5.1 three-population combined graph on `Fin 21 ⊕ Fin 21 ⊕ Fin 21` combining
intra-population graphs `G₁` (Blue), `G₂` (Red), and `G₃` (Green) with the inter-network links:
Blue `0..4` ↔ Green `0..4`, Blue `5..20` ↔ Red `5..20`, and Red `5..20` ↔ Green `5..20` (with Red
`0..4` having zero inter-network connections). -/
def threePopCombinedGraph (G₁ G₂ G₃ : SimpleGraph (Fin 21)) :
    SimpleGraph (Fin 21 ⊕ Fin 21 ⊕ Fin 21) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inl i' => G₁.Adj i i'
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => G₂.Adj j j'
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => G₃.Adj k k'
    | Sum.inl i, Sum.inr (Sum.inr k) => i = k ∧ i.val < 5
    | Sum.inr (Sum.inr k), Sum.inl i => i = k ∧ i.val < 5
    | Sum.inl i, Sum.inr (Sum.inl j) => i = j ∧ 5 ≤ i.val
    | Sum.inr (Sum.inl j), Sum.inl i => i = j ∧ 5 ≤ i.val
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k) => j = k ∧ 5 ≤ j.val
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j) => j = k ∧ 5 ≤ j.val
  symm := ⟨fun u v h ↦ by
    rcases u with i | j | k <;> rcases v with i' | j' | k'
    · exact G₁.adj_symm h
    · exact h
    · exact h
    · exact h
    · exact G₂.adj_symm h
    · exact h
    · exact h
    · exact h
    · exact G₃.adj_symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases u with i | j | k
    · exact G₁.ne_of_adj h rfl
    · exact G₂.ne_of_adj h rfl
    · exact G₃.ne_of_adj h rfl⟩

/-- Decidability of adjacency for `threePopCombinedGraph` whenever `G₁, G₂, G₃` are decidable. -/
instance instDecidableRelThreePopCombinedGraphAdj (G₁ G₂ G₃ : SimpleGraph (Fin 21))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel G₃.Adj] :
    DecidableRel (threePopCombinedGraph G₁ G₂ G₃).Adj := by
  intro u v
  rcases u with i | j | k <;> rcases v with i' | j' | k'
  · exact inferInstanceAs (Decidable (G₁.Adj i i'))
  · exact inferInstanceAs (Decidable (i = j' ∧ 5 ≤ i.val))
  · exact inferInstanceAs (Decidable (i = k' ∧ i.val < 5))
  · exact inferInstanceAs (Decidable (i' = j ∧ 5 ≤ i'.val))
  · exact inferInstanceAs (Decidable (G₂.Adj j j'))
  · exact inferInstanceAs (Decidable (j = k' ∧ 5 ≤ j.val))
  · exact inferInstanceAs (Decidable (i' = k ∧ i'.val < 5))
  · exact inferInstanceAs (Decidable (j' = k ∧ 5 ≤ j'.val))
  · exact inferInstanceAs (Decidable (G₃.Adj k k'))

/-- In `threePopCombinedGraph`, Red strategic nodes `j ∈ {0, ..., 4}` (paper labels `1..5`) have no
inter-network edges to either Blue or Green. -/
theorem threePopCombinedGraph_red_strategic_no_inter (G₁ G₂ G₃ : SimpleGraph (Fin 21))
    {j : Fin 21} (hj : j.val < 5) :
    (∀ i : Fin 21, ¬ (threePopCombinedGraph G₁ G₂ G₃).Adj (threeEmb₂ j) (threeEmb₁ i)) ∧
      (∀ k : Fin 21, ¬ (threePopCombinedGraph G₁ G₂ G₃).Adj (threeEmb₂ j) (threeEmb₃ k)) := by
  refine ⟨fun i h ↦ ?_, fun k h ↦ ?_⟩
  · rcases h with ⟨rfl, h5⟩
    omega
  · rcases h with ⟨_, h5⟩
    omega

/-- Blue and Green nodes with matching index `< 5` are adjacent in `threePopCombinedGraph`. -/
theorem threePopCombinedGraph_adj_emb₁_emb₃ (G₁ G₂ G₃ : SimpleGraph (Fin 21))
    {i : Fin 21} (hi : i.val < 5) :
    (threePopCombinedGraph G₁ G₂ G₃).Adj (threeEmb₁ i) (threeEmb₃ i) :=
  ⟨rfl, hi⟩

/-- The induced Blue subgraph of `threePopCombinedGraph G₁ G₂ G₃` is `G₁`. -/
theorem threePopCombinedGraph_comap_blue (G₁ G₂ G₃ : SimpleGraph (Fin 21)) :
    (threePopCombinedGraph G₁ G₂ G₃).comap threeEmb₁ = G₁ := by
  ext i j
  rfl

/-- The induced Red subgraph of `threePopCombinedGraph G₁ G₂ G₃` is `G₂`. -/
theorem threePopCombinedGraph_comap_red (G₁ G₂ G₃ : SimpleGraph (Fin 21)) :
    (threePopCombinedGraph G₁ G₂ G₃).comap threeEmb₂ = G₂ := by
  ext i j
  rfl

/-- The induced Green subgraph of `threePopCombinedGraph G₁ G₂ G₃` is `G₃`. -/
theorem threePopCombinedGraph_comap_green (G₁ G₂ G₃ : SimpleGraph (Fin 21)) :
    (threePopCombinedGraph G₁ G₂ G₃).comap threeEmb₃ = G₃ := by
  ext i j
  rfl

/-- `3 × 3` block matrix constructor on `V₁ ⊕ V₂ ⊕ V₃`. -/
def fromThreeBlocks {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R) :
    Matrix (V₁ ⊕ V₂ ⊕ V₃) (V₁ ⊕ V₂ ⊕ V₃) R :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl i, Sum.inl i' => A₁₁ i i'
    | Sum.inl i, Sum.inr (Sum.inl j') => A₁₂ i j'
    | Sum.inl i, Sum.inr (Sum.inr k') => A₁₃ i k'
    | Sum.inr (Sum.inl j), Sum.inl i' => A₂₁ j i'
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inl j') => A₂₂ j j'
    | Sum.inr (Sum.inl j), Sum.inr (Sum.inr k') => A₂₃ j k'
    | Sum.inr (Sum.inr k), Sum.inl i' => A₃₁ k i'
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inl j') => A₃₂ k j'
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inr k') => A₃₃ k k'

@[simp, grind =]
theorem fromThreeBlocks_apply₁₁ {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R)
    (i i' : V₁) :
    fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃ (Sum.inl i) (Sum.inl i') = A₁₁ i i' := by
  rfl

@[simp, grind =]
theorem fromThreeBlocks_apply₁₂ {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R)
    (i : V₁) (j' : V₂) :
    fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl i) (Sum.inr (Sum.inl j')) = A₁₂ i j' := by
  rfl

@[simp, grind =]
theorem fromThreeBlocks_apply₁₃ {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R)
    (i : V₁) (k' : V₃) :
    fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inl i) (Sum.inr (Sum.inr k')) = A₁₃ i k' := by
  rfl

@[simp, grind =]
theorem fromThreeBlocks_apply₂₁ {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R)
    (j : V₂) (i' : V₁) :
    fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr (Sum.inl j)) (Sum.inl i') = A₂₁ j i' := by
  rfl

@[simp, grind =]
theorem fromThreeBlocks_apply₂₂ {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R)
    (j j' : V₂) :
    fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inl j')) = A₂₂ j j' := by
  rfl

@[simp, grind =]
theorem fromThreeBlocks_apply₂₃ {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R)
    (j : V₂) (k' : V₃) :
    fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr (Sum.inl j)) (Sum.inr (Sum.inr k')) = A₂₃ j k' := by
  rfl

@[simp, grind =]
theorem fromThreeBlocks_apply₃₁ {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R)
    (k : V₃) (i' : V₁) :
    fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr (Sum.inr k)) (Sum.inl i') = A₃₁ k i' := by
  rfl

@[simp, grind =]
theorem fromThreeBlocks_apply₃₂ {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R)
    (k : V₃) (j' : V₂) :
    fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl j')) = A₃₂ k j' := by
  rfl

@[simp, grind =]
theorem fromThreeBlocks_apply₃₃ {V₁ V₂ V₃ R : Type*}
    (A₁₁ : Matrix V₁ V₁ R) (A₁₂ : Matrix V₁ V₂ R) (A₁₃ : Matrix V₁ V₃ R)
    (A₂₁ : Matrix V₂ V₁ R) (A₂₂ : Matrix V₂ V₂ R) (A₂₃ : Matrix V₂ V₃ R)
    (A₃₁ : Matrix V₃ V₁ R) (A₃₂ : Matrix V₃ V₂ R) (A₃₃ : Matrix V₃ V₃ R)
    (k k' : V₃) :
    fromThreeBlocks A₁₁ A₁₂ A₁₃ A₂₁ A₂₂ A₂₃ A₃₁ A₃₂ A₃₃
      (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k')) = A₃₃ k k' := by
  rfl

/-- Real adjacency block $A^{(ab)}$ between populations embedded by `eA : A → V` and `eB : B → V`
in a graph `G : SimpleGraph V`. -/
noncomputable def threeAdj {V A B : Type*} (G : SimpleGraph V) (eA : A → V) (eB : B → V) :
    Matrix A B ℝ :=
  by classical exact Matrix.of fun a b ↦ if G.Adj (eA a) (eB b) then 1 else 0

/-- Entrywise evaluation of `threeAdj` when adjacency is decidable. -/
@[simp, grind =]
theorem threeAdj_apply {V A B : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (eA : A → V) (eB : B → V) (a : A) (b : B) :
    threeAdj G eA eB a b = if G.Adj (eA a) (eB b) then 1 else 0 := by
  simp only [threeAdj, Matrix.of_apply]
  congr 1

/-- Looplessness makes diagonal entries of any intra-population adjacency block vanish. -/
@[simp, grind =]
theorem threeAdj_diag {V A : Type*} (G : SimpleGraph V) (eA : A → V) (a : A) :
    threeAdj G eA eA a a = 0 := by
  classical
  simp

/-- Symmetry between opposing adjacency blocks $A^{(ab)}_{ij} = A^{(ba)}_{ji}$. -/
theorem threeAdj_symm {V A B : Type*} (G : SimpleGraph V) (eA : A → V) (eB : B → V)
    (a : A) (b : B) :
    threeAdj G eA eB a b = threeAdj G eB eA b a := by
  classical
  simp [G.adj_comm]

/-- Matrix transpose relation `(threeAdj G eA eB)ᵀ = threeAdj G eB eA`. -/
@[simp, grind =]
theorem transpose_threeAdj {V A B : Type*} (G : SimpleGraph V) (eA : A → V) (eB : B → V) :
    (threeAdj G eA eB)ᵀ = threeAdj G eB eA := by
  ext b a
  exact threeAdj_symm G eA eB a b

/-- Cross-population (or intra-population when `eA = eB`) degree $d_a^{(ab)} = \sum_b A^{(ab)}_{ab}$
of node `a : A`. -/
noncomputable def threeCrossDeg {V A B : Type*} [Fintype B] (G : SimpleGraph V)
    (eA : A → V) (eB : B → V) (a : A) : ℝ :=
  ∑ b : B, threeAdj G eA eB a b

/-- Definitional unfolding of `threeCrossDeg`. -/
theorem threeCrossDeg_def {V A B : Type*} [Fintype B] (G : SimpleGraph V)
    (eA : A → V) (eB : B → V) (a : A) :
    threeCrossDeg G eA eB a = ∑ b : B, threeAdj G eA eB a b := by rfl

/-- Total cross-edge count $d_T^{(ab)} = \sum_a d_a^{(ab)}$ from population `A` to `B`. -/
noncomputable def threeTotalCrossDeg {V A B : Type*} [Fintype A] [Fintype B] (G : SimpleGraph V)
    (eA : A → V) (eB : B → V) : ℝ :=
  ∑ a : A, threeCrossDeg G eA eB a

/-- Definitional unfolding of `threeTotalCrossDeg`. -/
theorem threeTotalCrossDeg_def {V A B : Type*} [Fintype A] [Fintype B] (G : SimpleGraph V)
    (eA : A → V) (eB : B → V) :
    threeTotalCrossDeg G eA eB = ∑ a : A, threeCrossDeg G eA eB a := by rfl

/-- Undirected edge-count symmetry $d_T^{(ba)} = d_T^{(ab)}$ for any pair of population embeddings.
-/
theorem threeTotalCrossDeg_symm {V A B : Type*} [Fintype A] [Fintype B] (G : SimpleGraph V)
    (eA : A → V) (eB : B → V) :
    threeTotalCrossDeg G eB eA = threeTotalCrossDeg G eA eB := by
  calc
    threeTotalCrossDeg G eB eA = ∑ b : B, ∑ a : A, threeAdj G eB eA b a := by rfl
    _ = ∑ a : A, ∑ b : B, threeAdj G eB eA b a := Finset.sum_comm
    _ = ∑ a : A, ∑ b : B, threeAdj G eA eB a b :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ threeAdj_symm G eB eA b a
    _ = threeTotalCrossDeg G eA eB := by rfl

/-- Diagonal degree matrix $D^{(ab)} = \mathrm{diag}(d_a^{(ab)})$ on population `A`. -/
noncomputable def threeDegMatrix {V A B : Type*} [Fintype B] (G : SimpleGraph V)
    (eA : A → V) (eB : B → V) : Matrix A A ℝ :=
  by classical exact Matrix.diagonal (threeCrossDeg G eA eB)

/-- Action of `threeDegMatrix G eA eB` on a vector `v : A → ℝ`. -/
theorem threeDegMatrix_mulVec_apply {V A B : Type*} [Fintype A] [Fintype B]
    (G : SimpleGraph V) (eA : A → V) (eB : B → V) (v : A → ℝ) (i : A) :
    (threeDegMatrix G eA eB *ᵥ v) i = threeCrossDeg G eA eB i * v i := by
  unfold threeDegMatrix
  classical
  have hdiag :
      (by classical exact Matrix.diagonal (threeCrossDeg G eA eB) : Matrix A A ℝ) =
        Matrix.diagonal (threeCrossDeg G eA eB) := by
    ext a b
    simp only [Matrix.diagonal_apply]
  rw [hdiag, Matrix.mulVec_diagonal]

/-- Intra-population graph Laplacian $L^{(aa)} = D^{(aa)} - A^{(aa)}$ on population `A`. -/
noncomputable def threeIntraLaplacian {V A : Type*} [Fintype A] (G : SimpleGraph V)
    (eA : A → V) : Matrix A A ℝ :=
  threeDegMatrix G eA eA - threeAdj G eA eA

/-- Definitional unfolding of `threeIntraLaplacian`. -/
theorem threeIntraLaplacian_def {V A : Type*} [Fintype A] (G : SimpleGraph V) (eA : A → V) :
    threeIntraLaplacian G eA = threeDegMatrix G eA eA - threeAdj G eA eA := by rfl

/-- Bridge to Mathlib's canonical `SimpleGraph.lapMatrix`: `threeIntraLaplacian G eA` coincides
with `(G.comap eA).lapMatrix ℝ`. -/
theorem threeIntraLaplacian_eq_lapMatrix {V A : Type*} [Fintype A] [DecidableEq A]
    (G : SimpleGraph V) (eA : A → V) [DecidableRel (G.comap eA).Adj] :
    threeIntraLaplacian G eA = (G.comap eA).lapMatrix ℝ := by
  have hadj : ∀ x y : A, threeAdj G eA eA x y = if (G.comap eA).Adj x y then 1 else 0 := by
    intro x y
    unfold threeAdj
    simp only [Matrix.of_apply]
    split_ifs <;> simp_all [SimpleGraph.comap_adj]
  ext i j
  rw [threeIntraLaplacian, Matrix.sub_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply]
  have hdiag : threeDegMatrix G eA eA i j = if i = j then threeCrossDeg G eA eA i else 0 := by
    unfold threeDegMatrix
    classical
    simp [Matrix.diagonal_apply]
  rw [hdiag]
  by_cases hij : i = j
  · subst hij
    have hdeg : threeCrossDeg G eA eA i = ((G.comap eA).degree i : ℝ) := by
      rw [threeCrossDeg, ← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones,
        Nat.cast_sum]
      simp only [Nat.cast_one]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hmem : G.Adj (eA i) (eA k) := by simpa [SimpleGraph.comap_adj] using hk
        simp [hadj i k, hmem]
      · intro k _ hk
        have hmem : ¬ G.Adj (eA i) (eA k) := by simpa [SimpleGraph.comap_adj] using hk
        simp [hadj i k, hmem]
    simp [hdeg, threeAdj_diag]
  · simp [hij, hadj]

/-- Constant vectors lie in the kernel of `threeIntraLaplacian G eA`. -/
@[simp]
theorem threeIntraLaplacian_mulVec_const {V A : Type*} [Fintype A] (G : SimpleGraph V)
    (eA : A → V) (c : ℝ) :
    threeIntraLaplacian G eA *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  rw [threeIntraLaplacian, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply,
    threeDegMatrix_mulVec_apply]
  simp [Matrix.mulVec, dotProduct, threeCrossDeg, ← Finset.sum_mul]

/-- Three-population block weighted adjacency matrix $W$ from `\eqref{eq:matrices}`. -/
noncomputable def threePopWeightMatrix {V₁ V₂ V₃ : Type*} (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃))
    (σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ : ℝ) :
    Matrix (V₁ ⊕ V₂ ⊕ V₃) (V₁ ⊕ V₂ ⊕ V₃) ℝ :=
  fromThreeBlocks
    (σ₁ • threeAdj G threeEmb₁ threeEmb₁)
    (ξ₁₂ • threeAdj G threeEmb₁ threeEmb₂)
    (ξ₁₃ • threeAdj G threeEmb₁ threeEmb₃)
    (ξ₂₁ • threeAdj G threeEmb₂ threeEmb₁)
    (σ₂ • threeAdj G threeEmb₂ threeEmb₂)
    (ξ₂₃ • threeAdj G threeEmb₂ threeEmb₃)
    (ξ₃₁ • threeAdj G threeEmb₃ threeEmb₁)
    (ξ₃₂ • threeAdj G threeEmb₃ threeEmb₂)
    (σ₃ • threeAdj G threeEmb₃ threeEmb₃)

/-- Definitional unfolding of `threePopWeightMatrix`. -/
theorem threePopWeightMatrix_def {V₁ V₂ V₃ : Type*} (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃))
    (σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ : ℝ) :
    threePopWeightMatrix G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ =
      fromThreeBlocks
        (σ₁ • threeAdj G threeEmb₁ threeEmb₁)
        (ξ₁₂ • threeAdj G threeEmb₁ threeEmb₂)
        (ξ₁₃ • threeAdj G threeEmb₁ threeEmb₃)
        (ξ₂₁ • threeAdj G threeEmb₂ threeEmb₁)
        (σ₂ • threeAdj G threeEmb₂ threeEmb₂)
        (ξ₂₃ • threeAdj G threeEmb₂ threeEmb₃)
        (ξ₃₁ • threeAdj G threeEmb₃ threeEmb₁)
        (ξ₃₂ • threeAdj G threeEmb₃ threeEmb₂)
        (σ₃ • threeAdj G threeEmb₃ threeEmb₃) := by rfl

/-- Three-population block frustration matrix $\Phi$ from `\eqref{eq:matrices}`, placing
$\phi \mathbf{J}^{(12)}$ and $\psi \mathbf{J}^{(21)}$ on the Blue–Red blocks and `0` elsewhere. -/
def threePopFrustrationMatrix (V₁ V₂ V₃ : Type*) (φ ψ : ℝ) :
    Matrix (V₁ ⊕ V₂ ⊕ V₃) (V₁ ⊕ V₂ ⊕ V₃) ℝ :=
  fromThreeBlocks
    0 (φ • onesBlock V₁ V₂) 0
    (ψ • onesBlock V₂ V₁) 0 0
    0 0 0

/-- Definitional unfolding of `threePopFrustrationMatrix`. -/
theorem threePopFrustrationMatrix_def (V₁ V₂ V₃ : Type*) (φ ψ : ℝ) :
    threePopFrustrationMatrix V₁ V₂ V₃ φ ψ =
      fromThreeBlocks
        0 (φ • onesBlock V₁ V₂) 0
        (ψ • onesBlock V₂ V₁) 0 0
        0 0 0 := by rfl

/-- Blue–Red total cross-edge count $d_T^{(12)} = 16$ in `threePopCombinedGraph`. -/
theorem threePopCombinedGraph_totalCrossDeg₁₂ (G₁ G₂ G₃ : SimpleGraph (Fin 21)) :
    threeTotalCrossDeg (threePopCombinedGraph G₁ G₂ G₃) threeEmb₁ threeEmb₂ = 16 := by
  classical
  have hterm : ∀ i : Fin 21,
      threeCrossDeg (threePopCombinedGraph G₁ G₂ G₃) threeEmb₁ threeEmb₂ i =
        if 5 ≤ i.val then (1 : ℝ) else 0 := fun i ↦ by
    simp only [threeCrossDeg, threeAdj_apply, threeEmb₁, threeEmb₂, Function.comp_apply,
      threePopCombinedGraph]
    by_cases hi : 5 ≤ i.val
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j _ hji
        simp [hji.symm]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    · simp [hi]
  simp only [threeTotalCrossDeg, hterm]
  have hcast : (∑ i : Fin 21, if 5 ≤ i.val then (1 : ℝ) else 0) =
      ((∑ i : Fin 21, if 5 ≤ i.val then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hcast]
  have hnat : (∑ i : Fin 21, if 5 ≤ i.val then (1 : ℕ) else 0) = 16 := by decide
  rw [hnat]
  norm_num

/-- Blue–Green total cross-edge count $d_T^{(13)} = 5$ in `threePopCombinedGraph`. -/
theorem threePopCombinedGraph_totalCrossDeg₁₃ (G₁ G₂ G₃ : SimpleGraph (Fin 21)) :
    threeTotalCrossDeg (threePopCombinedGraph G₁ G₂ G₃) threeEmb₁ threeEmb₃ = 5 := by
  classical
  have hterm : ∀ i : Fin 21,
      threeCrossDeg (threePopCombinedGraph G₁ G₂ G₃) threeEmb₁ threeEmb₃ i =
        if i.val < 5 then (1 : ℝ) else 0 := fun i ↦ by
    simp only [threeCrossDeg, threeAdj_apply, threeEmb₁, threeEmb₃, Function.comp_apply,
      threePopCombinedGraph]
    by_cases hi : i.val < 5
    · rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro k _ hki
        simp [hki.symm]
      · intro hi'
        exact absurd (Finset.mem_univ i) hi'
    · simp [hi]
  simp only [threeTotalCrossDeg, hterm]
  have hcast : (∑ i : Fin 21, if i.val < 5 then (1 : ℝ) else 0) =
      ((∑ i : Fin 21, if i.val < 5 then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hcast]
  have hnat : (∑ i : Fin 21, if i.val < 5 then (1 : ℕ) else 0) = 5 := by decide
  rw [hnat]
  norm_num

/-- Red–Green total cross-edge count $d_T^{(23)} = 16$ in `threePopCombinedGraph`. -/
theorem threePopCombinedGraph_totalCrossDeg₂₃ (G₁ G₂ G₃ : SimpleGraph (Fin 21)) :
    threeTotalCrossDeg (threePopCombinedGraph G₁ G₂ G₃) threeEmb₂ threeEmb₃ = 16 := by
  classical
  have hterm : ∀ j : Fin 21,
      threeCrossDeg (threePopCombinedGraph G₁ G₂ G₃) threeEmb₂ threeEmb₃ j =
        if 5 ≤ j.val then (1 : ℝ) else 0 := fun j ↦ by
    simp only [threeCrossDeg, threeAdj_apply, threeEmb₂, threeEmb₃, Function.comp_apply,
      threePopCombinedGraph]
    by_cases hj : 5 ≤ j.val
    · rw [Finset.sum_eq_single j]
      · simp [hj]
      · intro k _ hkj
        simp [hkj.symm]
      · intro hj'
        exact absurd (Finset.mem_univ j) hj'
    · simp [hj]
  simp only [threeTotalCrossDeg, hterm]
  have hcast : (∑ j : Fin 21, if 5 ≤ j.val then (1 : ℝ) else 0) =
      ((∑ j : Fin 21, if 5 ≤ j.val then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hcast]
  have hnat : (∑ j : Fin 21, if 5 ≤ j.val then (1 : ℕ) else 0) = 16 := by decide
  rw [hnat]
  norm_num

/-- Every Red strategic node `j.val < 5` has zero cross-degree to both Blue and Green in
`threePopCombinedGraph`. -/
theorem threePopCombinedGraph_red_strategic_crossDeg_zero (G₁ G₂ G₃ : SimpleGraph (Fin 21))
    {j : Fin 21} (hj : j.val < 5) :
    threeCrossDeg (threePopCombinedGraph G₁ G₂ G₃) threeEmb₂ threeEmb₁ j = 0 ∧
      threeCrossDeg (threePopCombinedGraph G₁ G₂ G₃) threeEmb₂ threeEmb₃ j = 0 := by
  classical
  obtain ⟨hB, hG⟩ := threePopCombinedGraph_red_strategic_no_inter G₁ G₂ G₃ hj
  refine ⟨?_, ?_⟩
  · simp [threeCrossDeg, hB]
  · simp [threeCrossDeg, hG]

/-! ### 2. Non-Trophic Ecological and Tactical Rate Functions -/

private lemma tendsto_linear_div_linear_atTop (a b c : ℝ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun x : ℝ ↦ (a + b * x) / (c + d * x)) atTop (nhds (b / d)) := by
  have hlim : Tendsto (fun x : ℝ ↦ (a * x⁻¹ + b) / (c * x⁻¹ + d)) atTop (nhds (b / d)) := by
    have hnum : Tendsto (fun x : ℝ ↦ a * x⁻¹ + b) atTop (nhds b) := by
      simpa using (tendsto_inv_atTop_zero.const_mul a).add_const b
    have hden : Tendsto (fun x : ℝ ↦ c * x⁻¹ + d) atTop (nhds d) := by
      simpa using (tendsto_inv_atTop_zero.const_mul c).add_const d
    exact hnum.div hden hd.ne'
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : x ≠ 0 := hx.ne'
  field_simp [hx0]

/-- Strategic agility recruitment rate $r_1^* = r_1 \frac{\alpha P_2}{1 + \alpha P_2}$ of Blue
from `\eqref{eq:nontrophic1}`. -/
noncomputable def blueAgilityRate (r₁ α P₂ : ℝ) : ℝ :=
  r₁ * (α * P₂ / (1 + α * P₂))

/-- Definitional unfolding of `blueAgilityRate`. -/
theorem blueAgilityRate_def (r₁ α P₂ : ℝ) :
    blueAgilityRate r₁ α P₂ = r₁ * (α * P₂ / (1 + α * P₂)) := by rfl

@[simp, grind =]
theorem blueAgilityRate_zero (r₁ α : ℝ) : blueAgilityRate r₁ α 0 = 0 := by
  simp [blueAgilityRate]

/-- Nonnegativity of `blueAgilityRate` for nonnegative `r₁, α, P₂`. -/
theorem blueAgilityRate_nonneg {r₁ α P₂ : ℝ} (hr₁ : 0 ≤ r₁) (hα : 0 ≤ α) (hP₂ : 0 ≤ P₂) :
    0 ≤ blueAgilityRate r₁ α P₂ := by
  unfold blueAgilityRate
  positivity

/-- Strict upper bound `blueAgilityRate r₁ α P₂ < r₁` for `r₁ > 0` and `α, P₂ ≥ 0`. -/
theorem blueAgilityRate_lt {r₁ α P₂ : ℝ} (hr₁ : 0 < r₁) (hα : 0 ≤ α) (hP₂ : 0 ≤ P₂) :
    blueAgilityRate r₁ α P₂ < r₁ := by
  unfold blueAgilityRate
  have hfrac : α * P₂ / (1 + α * P₂) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  nlinarith

/-- Monotonicity of `blueAgilityRate` in Red density `P₂ ≥ 0` for `r₁, α ≥ 0`. -/
theorem blueAgilityRate_mono_P₂ {r₁ α P₂ P₂' : ℝ} (hr₁ : 0 ≤ r₁) (hα : 0 ≤ α)
    (hP₂ : 0 ≤ P₂) (hle : P₂ ≤ P₂') :
    blueAgilityRate r₁ α P₂ ≤ blueAgilityRate r₁ α P₂' := by
  unfold blueAgilityRate
  have h1 : 0 < 1 + α * P₂ := by positivity
  have h2 : 0 < 1 + α * P₂' := by nlinarith
  have hfrac : α * P₂ / (1 + α * P₂) ≤ α * P₂' / (1 + α * P₂') := by
    rw [div_le_div_iff₀ h1 h2]
    nlinarith
  exact mul_le_mul_of_nonneg_left hfrac hr₁

/-- Saturation limit `blueAgilityRate r₁ α P₂ → r₁` as `P₂ → ∞` for `α > 0`. -/
theorem tendsto_blueAgilityRate_atTop (r₁ : ℝ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun P₂ : ℝ ↦ blueAgilityRate r₁ α P₂) atTop (nhds r₁) := by
  have h := (tendsto_linear_div_linear_atTop 0 α 1 hα).const_mul r₁
  simpa [blueAgilityRate, div_self hα.ne'] using h

/-- Green logistic growth rate $r_3^* = \frac{r_3 + r_3^{(\max)} P_1}{1 + P_1}$ enhanced by Blue
from `\eqref{eq:nontrophic1}`. -/
noncomputable def greenGrowthRate (r₃ r₃Max P₁ : ℝ) : ℝ :=
  (r₃ + r₃Max * P₁) / (1 + P₁)

/-- Definitional unfolding of `greenGrowthRate`. -/
theorem greenGrowthRate_def (r₃ r₃Max P₁ : ℝ) :
    greenGrowthRate r₃ r₃Max P₁ = (r₃ + r₃Max * P₁) / (1 + P₁) := by rfl

@[simp, grind =]
theorem greenGrowthRate_zero (r₃ r₃Max : ℝ) : greenGrowthRate r₃ r₃Max 0 = r₃ := by
  simp [greenGrowthRate]

/-- Bounds `greenGrowthRate r₃ r₃Max P₁ ∈ [r₃, r₃Max]` for `r₃ ≤ r₃Max` and `P₁ ≥ 0`. -/
theorem greenGrowthRate_mem_Icc {r₃ r₃Max P₁ : ℝ} (hle : r₃ ≤ r₃Max) (hP₁ : 0 ≤ P₁) :
    greenGrowthRate r₃ r₃Max P₁ ∈ Set.Icc r₃ r₃Max := by
  have hden : 0 < 1 + P₁ := by linarith
  refine ⟨?_, ?_⟩
  · rw [greenGrowthRate, le_div_iff₀ hden]
    nlinarith
  · rw [greenGrowthRate, div_le_iff₀ hden]
    nlinarith

/-- Saturation limit `greenGrowthRate r₃ r₃Max P₁ → r₃Max` as `P₁ → ∞`. -/
theorem tendsto_greenGrowthRate_atTop (r₃ r₃Max : ℝ) :
    Tendsto (fun P₁ : ℝ ↦ greenGrowthRate r₃ r₃Max P₁) atTop (nhds r₃Max) := by
  simpa [greenGrowthRate] using tendsto_linear_div_linear_atTop r₃ r₃Max 1 one_pos

/-- Blue tactical agility $\beta_1^* = \frac{\beta_1 + \beta_1^{(\min)} P_3}{1 + P_3}$ attenuated
by Green refuge provisioning from `\eqref{eq:nontrophic2}`. -/
noncomputable def blueTacticalAgility (β₁ β₁Min P₃ : ℝ) : ℝ :=
  (β₁ + β₁Min * P₃) / (1 + P₃)

/-- Definitional unfolding of `blueTacticalAgility`. -/
theorem blueTacticalAgility_def (β₁ β₁Min P₃ : ℝ) :
    blueTacticalAgility β₁ β₁Min P₃ = (β₁ + β₁Min * P₃) / (1 + P₃) := by rfl

@[simp, grind =]
theorem blueTacticalAgility_zero (β₁ β₁Min : ℝ) : blueTacticalAgility β₁ β₁Min 0 = β₁ := by
  simp [blueTacticalAgility]

/-- Refuge shift identity $\beta_1 - \beta_1^* = (\beta_1 - \beta_1^{(\min)}) P_3 / (1 + P_3)$
quantifying the compensation required in the presence of Green (`main.tex` line 421). -/
theorem sub_blueTacticalAgility_eq (β₁ β₁Min P₃ : ℝ) (hden : 1 + P₃ ≠ 0) :
    β₁ - blueTacticalAgility β₁ β₁Min P₃ = (β₁ - β₁Min) * P₃ / (1 + P₃) := by
  unfold blueTacticalAgility
  field_simp [hden]
  ring

/-- Bounds `blueTacticalAgility β₁ β₁Min P₃ ∈ [β₁Min, β₁]` for `β₁Min ≤ β₁` and `P₃ ≥ 0`. -/
theorem blueTacticalAgility_mem_Icc {β₁ β₁Min P₃ : ℝ} (hle : β₁Min ≤ β₁) (hP₃ : 0 ≤ P₃) :
    blueTacticalAgility β₁ β₁Min P₃ ∈ Set.Icc β₁Min β₁ := by
  have hden : 0 < 1 + P₃ := by linarith
  refine ⟨?_, ?_⟩
  · rw [blueTacticalAgility, le_div_iff₀ hden]
    nlinarith
  · rw [blueTacticalAgility, div_le_iff₀ hden]
    nlinarith

/-- High-refuge limit `blueTacticalAgility β₁ β₁Min P₃ → β₁Min` as `P₃ → ∞`. -/
theorem tendsto_blueTacticalAgility_atTop (β₁ β₁Min : ℝ) :
    Tendsto (fun P₃ : ℝ ↦ blueTacticalAgility β₁ β₁Min P₃) atTop (nhds β₁Min) := by
  simpa [blueTacticalAgility] using tendsto_linear_div_linear_atTop β₁ β₁Min 1 one_pos

/-- Holling type-II functional response $F_{12}^* = \frac{\beta_1^* P_2}{1 + \tau \beta_1^* P_2}$
from `\eqref{eq:nontrophic2}`. -/
noncomputable def hollingResponse (β₁Star τ P₂ : ℝ) : ℝ :=
  β₁Star * P₂ / (1 + τ * β₁Star * P₂)

/-- Definitional unfolding of `hollingResponse`. -/
theorem hollingResponse_def (β₁Star τ P₂ : ℝ) :
    hollingResponse β₁Star τ P₂ = β₁Star * P₂ / (1 + τ * β₁Star * P₂) := by rfl

@[simp, grind =]
theorem hollingResponse_zero (β₁Star τ : ℝ) : hollingResponse β₁Star τ 0 = 0 := by
  simp [hollingResponse]

/-- Nonnegativity of `hollingResponse` for nonnegative `β₁Star, τ, P₂`. -/
theorem hollingResponse_nonneg {β₁Star τ P₂ : ℝ} (hβ : 0 ≤ β₁Star) (hτ : 0 ≤ τ) (hP₂ : 0 ≤ P₂) :
    0 ≤ hollingResponse β₁Star τ P₂ := by
  unfold hollingResponse
  positivity

/-- Strict saturation ceiling `hollingResponse β₁Star τ P₂ < 1 / τ` for `τ > 0` and
`β₁Star, P₂ ≥ 0`. -/
theorem hollingResponse_lt_inv {β₁Star τ P₂ : ℝ} (hβ : 0 ≤ β₁Star) (hτ : 0 < τ) (hP₂ : 0 ≤ P₂) :
    hollingResponse β₁Star τ P₂ < 1 / τ := by
  unfold hollingResponse
  have hden : 0 < 1 + τ * β₁Star * P₂ := by positivity
  rw [div_lt_div_iff₀ hden hτ]
  nlinarith

/-- Exact deviation between the small-`P₂` indirect linear form `β₁Star * P₂` and
`hollingResponse β₁Star τ P₂`. -/
theorem hollingResponse_sub_linear (β₁Star τ P₂ : ℝ) (hden : 1 + τ * β₁Star * P₂ ≠ 0) :
    β₁Star * P₂ - hollingResponse β₁Star τ P₂ =
      τ * (β₁Star * P₂) ^ 2 / (1 + τ * β₁Star * P₂) := by
  unfold hollingResponse
  generalize hd_eq : 1 + τ * β₁Star * P₂ = d at hden ⊢
  field_simp [hden]
  linear_combination -(β₁Star * P₂) * hd_eq

/-- Absolute small-`P₂` linear approximation error
`|hollingResponse β₁Star τ P₂ - β₁Star * P₂| = τ * (β₁Star * P₂)^2 / (1 + τ * β₁Star * P₂)`
for nonnegative `β₁Star, τ, P₂`. -/
theorem abs_hollingResponse_sub_linear {β₁Star τ P₂ : ℝ} (hβ : 0 ≤ β₁Star) (hτ : 0 ≤ τ)
    (hP₂ : 0 ≤ P₂) :
    |hollingResponse β₁Star τ P₂ - β₁Star * P₂| =
      τ * (β₁Star * P₂) ^ 2 / (1 + τ * β₁Star * P₂) := by
  have hden : 0 < 1 + τ * β₁Star * P₂ := by positivity
  rw [abs_sub_comm, hollingResponse_sub_linear β₁Star τ P₂ hden.ne',
    abs_of_nonneg (by positivity)]

/-- Holling saturation limit `hollingResponse β₁Star τ P₂ → 1 / τ` as `P₂ → ∞` for `β₁Star, τ > 0`.
-/
theorem tendsto_hollingResponse_atTop {β₁Star τ : ℝ} (hβ : 0 < β₁Star) (hτ : 0 < τ) :
    Tendsto (fun P₂ : ℝ ↦ hollingResponse β₁Star τ P₂) atTop (nhds (1 / τ)) := by
  have h := tendsto_linear_div_linear_atTop 0 β₁Star 1 (mul_pos hτ hβ)
  have hval : β₁Star / (τ * β₁Star) = 1 / τ := by
    field_simp [hβ.ne', hτ.ne']
  rw [hval] at h
  exact h.congr fun P₂ ↦ by simp [hollingResponse, mul_assoc]

/-- Green fatigue rate
$x_3^* = x_3 - \frac{(x_3 - x_3^{(\min)}) P_1}{1 + P_1} + \frac{(x_3^{(\max)} - x_3) P_2}{1 + P_2}$
from `\eqref{eq:nontrophic3}`. -/
noncomputable def greenFatigueRate (x₃ x₃Min x₃Max P₁ P₂ : ℝ) : ℝ :=
  x₃ - (x₃ - x₃Min) * P₁ / (1 + P₁) + (x₃Max - x₃) * P₂ / (1 + P₂)

/-- Definitional unfolding of `greenFatigueRate`. -/
theorem greenFatigueRate_def (x₃ x₃Min x₃Max P₁ P₂ : ℝ) :
    greenFatigueRate x₃ x₃Min x₃Max P₁ P₂ =
      x₃ - (x₃ - x₃Min) * P₁ / (1 + P₁) + (x₃Max - x₃) * P₂ / (1 + P₂) := by rfl

@[simp, grind =]
theorem greenFatigueRate_zero (x₃ x₃Min x₃Max : ℝ) :
    greenFatigueRate x₃ x₃Min x₃Max 0 0 = x₃ := by
  simp [greenFatigueRate]

/-- Bounds `greenFatigueRate x₃ x₃Min x₃Max P₁ P₂ ∈ [x₃Min, x₃Max]` whenever
`x₃Min ≤ x₃ ≤ x₃Max` and `0 ≤ P₁, 0 ≤ P₂`. -/
theorem greenFatigueRate_mem_Icc {x₃ x₃Min x₃Max P₁ P₂ : ℝ}
    (hmin : x₃Min ≤ x₃) (hmax : x₃ ≤ x₃Max) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    greenFatigueRate x₃ x₃Min x₃Max P₁ P₂ ∈ Set.Icc x₃Min x₃Max := by
  have h1 : 0 ≤ P₁ / (1 + P₁) := by positivity
  have h1_le : P₁ / (1 + P₁) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h2 : 0 ≤ P₂ / (1 + P₂) := by positivity
  have h2_le : P₂ / (1 + P₂) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hterm1_nn : 0 ≤ (x₃ - x₃Min) * (P₁ / (1 + P₁)) := mul_nonneg (by linarith) h1
  have hterm1_le : (x₃ - x₃Min) * (P₁ / (1 + P₁)) ≤ x₃ - x₃Min := by nlinarith
  have hterm2_nn : 0 ≤ (x₃Max - x₃) * (P₂ / (1 + P₂)) := mul_nonneg (by linarith) h2
  have hterm2_le : (x₃Max - x₃) * (P₂ / (1 + P₂)) ≤ x₃Max - x₃ := by nlinarith
  unfold greenFatigueRate
  rw [mul_div_assoc, mul_div_assoc]
  exact ⟨by linarith, by linarith⟩

/-- Dimensional-to-nondimensional rescaling of the Holling reduction term (`main.tex` line 421):
under $\tilde{P}_i = P_i / K_i$, $\tilde{\beta}_1 = K_1 \beta_1$,
$\tilde{\beta}_1^{(\min)} = K_1 \beta_1^{(\min)}$, and $\tilde{\tau} = (K_2 / K_1) \tau$, the
rescaled attrition rate $K_2^{-1} F_{12}^* P_1$ coincides with the nondimensional Holling term. -/
theorem hollingResponse_nondimensional_rescale (β₁ β₁Min τ P₁ P₂ P₃ K₁ K₂ : ℝ)
    (hK₁ : K₁ ≠ 0) (hK₂ : K₂ ≠ 0) :
    hollingResponse (blueTacticalAgility β₁ β₁Min P₃) τ P₂ * P₁ / K₂ =
      hollingResponse (blueTacticalAgility (K₁ * β₁) (K₁ * β₁Min) P₃)
        ((K₂ / K₁) * τ) (P₂ / K₂) * (P₁ / K₁) := by
  have hβ : blueTacticalAgility (K₁ * β₁) (K₁ * β₁Min) P₃ =
      K₁ * blueTacticalAgility β₁ β₁Min P₃ := by
    unfold blueTacticalAgility
    ring
  rw [hβ]
  unfold hollingResponse
  have hden :
      1 + (K₂ / K₁) * τ * (K₁ * blueTacticalAgility β₁ β₁Min P₃) * (P₂ / K₂) =
        1 + τ * blueTacticalAgility β₁ β₁Min P₃ * P₂ := by
    field_simp [hK₁, hK₂]
  rw [hden]
  generalize 1 + τ * blueTacticalAgility β₁ β₁Min P₃ * P₂ = d
  field_simp [hK₁, hK₂]

/-! ### 3. Full Three-Population Hybrid Lanchester–Kuramoto ODE -/

/-- Three-population decision stress $H_k(P)$ from `\eqref{eq:feedbackforms_eco}`: `1 - P 1` on
Blue (`V₁`), `1 - P 0` on Red (`V₂`), and `1` on Green (`V₃`). -/
def threePopStress {V₁ V₂ V₃ : Type*} (P : Fin 3 → ℝ) (k : V₁ ⊕ V₂ ⊕ V₃) : ℝ :=
  match k with
  | Sum.inl _ => 1 - P 1
  | Sum.inr (Sum.inl _) => 1 - P 0
  | Sum.inr (Sum.inr _) => 1

@[simp, grind =]
theorem threePopStress_inl {V₁ V₂ V₃ : Type*} (P : Fin 3 → ℝ) (i : V₁) :
    threePopStress (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) P (Sum.inl i) = 1 - P 1 := by rfl

@[simp, grind =]
theorem threePopStress_inr_inl {V₁ V₂ V₃ : Type*} (P : Fin 3 → ℝ) (j : V₂) :
    threePopStress (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) P (Sum.inr (Sum.inl j)) = 1 - P 0 := by rfl

@[simp, grind =]
theorem threePopStress_inr_inr {V₁ V₂ V₃ : Type*} (P : Fin 3 → ℝ) (k : V₃) :
    threePopStress (V₁ := V₁) (V₂ := V₂) (V₃ := V₃) P (Sum.inr (Sum.inr k)) = 1 := by rfl

/-- Canonical embedding of the three population vertex sets `V₁, V₂, V₃` as `Finset`s inside
`V₁ ⊕ V₂ ⊕ V₃`. -/
def threePopNodes (V₁ V₂ V₃ : Type*) [Fintype V₁] [Fintype V₂] [Fintype V₃] :
    Fin 3 → Finset (V₁ ⊕ V₂ ⊕ V₃) :=
  ![Finset.univ.map ⟨threeEmb₁, threeEmb₁_injective⟩,
    Finset.univ.map ⟨threeEmb₂, threeEmb₂_injective⟩,
    Finset.univ.map ⟨threeEmb₃, threeEmb₃_injective⟩]

@[simp]
theorem finsetPhaseCentroid_threePopNodes_zero {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) :
    finsetPhaseCentroid (threePopNodes V₁ V₂ V₃ 0) θ =
      (Fintype.card V₁ : ℝ)⁻¹ * ∑ i : V₁, θ (Sum.inl i) := by
  rw [finsetPhaseCentroid_def]
  simp [threePopNodes, threeEmb₁]

@[simp]
theorem finsetPhaseCentroid_threePopNodes_one {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) :
    finsetPhaseCentroid (threePopNodes V₁ V₂ V₃ 1) θ =
      (Fintype.card V₂ : ℝ)⁻¹ * ∑ j : V₂, θ (Sum.inr (Sum.inl j)) := by
  rw [finsetPhaseCentroid_def]
  simp [threePopNodes, threeEmb₂]

@[simp]
theorem finsetPhaseCentroid_threePopNodes_two {V₁ V₂ V₃ : Type*}
    [Fintype V₁] [Fintype V₂] [Fintype V₃] (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) :
    finsetPhaseCentroid (threePopNodes V₁ V₂ V₃ 2) θ =
      (Fintype.card V₃ : ℝ)⁻¹ * ∑ k : V₃, θ (Sum.inr (Sum.inr k)) := by
  rw [finsetPhaseCentroid_def]
  simp [threePopNodes, threeEmb₃]

/-- Direct competition rate matrix $F_{ji}(P)$ of the three-population model: Blue reduces Red at
Holling rate $F_{12}^*$, Red reduces Blue at rate $F_{21}^* = \beta_2 P_1$, and all other entries
(including all Green rows $F_{3, i}$) vanish. -/
noncomputable def threePopCompetitionFn (β₁ β₁Min β₂ τ : ℝ) (P : Fin 3 → ℝ) (j i : Fin 3) : ℝ :=
  match j, i with
  | 0, 1 => hollingResponse (blueTacticalAgility β₁ β₁Min (P 2)) τ (P 1)
  | 1, 0 => β₂ * P 0
  | _, _ => 0

/-- Green (`2 : Fin 3`) is strictly non-competing (`IsNonCompetingPop`) for every parameter choice
and resource state. -/
theorem threePopCompetitionFn_isNonCompetingPop_green (β₁ β₁Min β₂ τ : ℝ) (P : Fin 3 → ℝ) :
    IsNonCompetingPop (threePopCompetitionFn β₁ β₁Min β₂ τ) P 2 := by
  rw [isNonCompetingPop_iff]
  intro i
  fin_cases i <;> rfl

/-- Blue (`0 : Fin 3`) is actively competing whenever its tactical agility and Red density are
strictly positive and `τ ≥ 0`. -/
theorem threePopCompetitionFn_isActivelyCompetingPop_blue {β₁ β₁Min β₂ τ : ℝ} {P : Fin 3 → ℝ}
    (hβ : 0 < blueTacticalAgility β₁ β₁Min (P 2)) (hτ : 0 ≤ τ) (hP₁ : 0 < P 1) :
    IsActivelyCompetingPop (threePopCompetitionFn β₁ β₁Min β₂ τ) P 0 := by
  rw [isActivelyCompetingPop_iff]
  refine ⟨1, ?_⟩
  change 0 < hollingResponse (blueTacticalAgility β₁ β₁Min (P 2)) τ (P 1)
  unfold hollingResponse
  positivity

/-- Red (`1 : Fin 3`) is actively competing whenever `β₂ > 0` and Blue density `P 0 > 0`. -/
theorem threePopCompetitionFn_isActivelyCompetingPop_red {β₁ β₁Min β₂ τ : ℝ} {P : Fin 3 → ℝ}
    (hβ₂ : 0 < β₂) (hP₀ : 0 < P 0) :
    IsActivelyCompetingPop (threePopCompetitionFn β₁ β₁Min β₂ τ) P 1 := by
  rw [isActivelyCompetingPop_iff]
  exact ⟨0, mul_pos hβ₂ hP₀⟩

/-- Explicit three-population Lanchester resource vector field matching `\eqref{eq:fullcombatmodel}`
(`main.tex` lines 312–314). -/
noncomputable def threePopLanchesterRHS {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃ : ℝ)
    (stratSubpop tactSubpop : Fin 3 → Finset (V₁ ⊕ V₂ ⊕ V₃))
    (P : Fin 3 → ℝ) (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) : Fin 3 → ℝ :=
  ![blueAgilityRate r₁ α (P 1) * P 0 * (1 - P 0 / K₁) * subsetOrderParam (stratSubpop 0) θ -
      (β₂ * P 0) * P 1 * subsetOrderParam (tactSubpop 1) θ *
        (Real.sin (finsetPhaseCentroid (threePopNodes V₁ V₂ V₃ 1) θ -
          finsetPhaseCentroid (threePopNodes V₁ V₂ V₃ 0) θ) + 2) / 2 -
      x₁ * P 0,
    r₂ * P 1 * (1 - P 1 / K₂) * subsetOrderParam (stratSubpop 1) θ -
      hollingResponse (blueTacticalAgility β₁ β₁Min (P 2)) τ (P 1) * P 0 *
        subsetOrderParam (tactSubpop 0) θ *
        (Real.sin (finsetPhaseCentroid (threePopNodes V₁ V₂ V₃ 0) θ -
          finsetPhaseCentroid (threePopNodes V₁ V₂ V₃ 1) θ) + 2) / 2,
    greenGrowthRate r₃ r₃Max (P 0) * P 2 * (1 - P 2 / K₃) * subsetOrderParam (stratSubpop 2) θ -
      greenFatigueRate x₃ x₃Min x₃Max (P 0) (P 1) * P 2]

/-- Exact specialisation of `generalLanchesterRHS` to `threePopLanchesterRHS` for every population
index `i : Fin 3`. -/
theorem generalLanchesterRHS_threePop_eq {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃ : ℝ)
    (stratSubpop tactSubpop : Fin 3 → Finset (V₁ ⊕ V₂ ⊕ V₃))
    (P : Fin 3 → ℝ) (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (i : Fin 3) :
    generalLanchesterRHS
        (fun Q k ↦
          ![blueAgilityRate r₁ α (Q 1) * Q 0 * (1 - Q 0 / K₁),
            r₂ * Q 1 * (1 - Q 1 / K₂),
            greenGrowthRate r₃ r₃Max (Q 0) * Q 2 * (1 - Q 2 / K₃)] k)
        (threePopCompetitionFn β₁ β₁Min β₂ τ)
        (fun Q k ↦ ![x₁ * Q 0, 0, greenFatigueRate x₃ x₃Min x₃Max (Q 0) (Q 1) * Q 2] k)
        (fun x ↦ x) initiativeFn stratSubpop tactSubpop (threePopNodes V₁ V₂ V₃) P θ i =
      threePopLanchesterRHS r₁ r₂ r₃ r₃Max α β₁ β₁Min β₂ τ x₁ x₃ x₃Min x₃Max K₁ K₂ K₃
        stratSubpop tactSubpop P θ i := by
  rw [generalLanchesterRHS_def]
  fin_cases i
  · rw [Fin.sum_univ_three]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, threePopCompetitionFn,
      threePopLanchesterRHS, initiativeFn_def, zero_mul, zero_add, add_zero]
    ring
  · rw [Fin.sum_univ_three]
    simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      threePopCompetitionFn, threePopLanchesterRHS, initiativeFn_def, zero_mul, add_zero, sub_zero]
    ring
  · rw [Fin.sum_univ_three]
    simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, threePopCompetitionFn, threePopLanchesterRHS, zero_mul, add_zero, sub_zero]

/-- Full three-population Kuramoto–Sakaguchi phase right-hand side obtained by specialising
`generalKuramotoRHS` with `threePopStress`, `threePopWeightMatrix`, and
`threePopFrustrationMatrix`. -/
noncomputable def threePopPhaseRHS {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃)) (σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ : ℝ)
    (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (P : Fin 3 → ℝ) (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (k : V₁ ⊕ V₂ ⊕ V₃) : ℝ :=
  generalKuramotoRHS ω threePopStress
    (threePopWeightMatrix G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂)
    (threePopFrustrationMatrix V₁ V₂ V₃ φ ψ) P θ k

/-- Definitional unfolding of `threePopPhaseRHS`. -/
theorem threePopPhaseRHS_def {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    (G : SimpleGraph (V₁ ⊕ V₂ ⊕ V₃)) (σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ : ℝ)
    (ω : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (P : Fin 3 → ℝ) (θ : V₁ ⊕ V₂ ⊕ V₃ → ℝ) (k : V₁ ⊕ V₂ ⊕ V₃) :
    threePopPhaseRHS G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂ φ ψ ω P θ k =
      generalKuramotoRHS ω threePopStress
        (threePopWeightMatrix G σ₁ σ₂ σ₃ ξ₁₂ ξ₁₃ ξ₂₁ ξ₂₃ ξ₃₁ ξ₃₂)
        (threePopFrustrationMatrix V₁ V₂ V₃ φ ψ) P θ k := by rfl

end Papers.arxiv_2212_07029
