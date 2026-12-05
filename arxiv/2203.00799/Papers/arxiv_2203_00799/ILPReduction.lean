module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Dijkstra, Andrei Gagarin, Vadim
   Zverovich, "Weighted domination models and randomized heuristics", arXiv:2203.00799v2,
   https://arxiv.org/abs/2203.00799. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Fractional
public import PaperLib.Combinatorics.Domination.Weighted
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Integer Linear Programming Reduction for Two-Objective Weighted Domination

Formalization of Section 2 (*ILP formulation and reduction to the minimum weight problem*) of
Lukas Dijkstra, Andrei Gagarin, and Vadim Zverovich, *Weighted domination models and randomized
heuristics* (`arXiv:2203.00799v2`), covering the Integer Linear Programming (ILP) reduction from
the minimum-weight minimum-cardinality dominating set problem to the single-objective
minimum-weight dominating set problem, weight rescaling into $(0, 1)$, and LP relaxation lower
bounds, all proved under standard Lean axioms.

## Main declarations

- **Closed-neighborhood incidence matrix and reduced weights**:
  `Papers.arxiv_2203_00799.closedAdjMatrix`, `Papers.arxiv_2203_00799.closedAdjMatrix_mulVec`,
  `Papers.arxiv_2203_00799.reducedWeight`, `Papers.arxiv_2203_00799.ilpObjective`,
  `Papers.arxiv_2203_00799.ilpObjective_eq_sum_reducedWeight`.
- **Binary ILP feasibility and optimality**:
  `Papers.arxiv_2203_00799.IsDomILPFeasible`,
  `Papers.arxiv_2203_00799.isDomILPFeasible_indicator_iff`,
  `Papers.arxiv_2203_00799.IsDomILPFeasible.isIneqPrimalFeasible`,
  `Papers.arxiv_2203_00799.IsDomILPFeasible.sum_div_univWeight_mul_mem_Ioo`,
  `Papers.arxiv_2203_00799.IsDomILPOptimal`,
  `Papers.arxiv_2203_00799.exists_isDomILPOptimal`.
- **Two-objective reduction theorem**:
  `Papers.arxiv_2203_00799.weightedDominationNumber_reducedWeight`,
  `Papers.arxiv_2203_00799.minCardWeightedDominationNumber_eq_univWeight_mul`,
  `Papers.arxiv_2203_00799.IsDomILPOptimal.sum_eq_dominationNumber`,
  `Papers.arxiv_2203_00799.IsDomILPOptimal.sum_weight_mul_eq_minCardWeightedDominationNumber`,
  `Papers.arxiv_2203_00799.floor_weightedDominationNumber_reducedWeight_of_exists_adj`.
- **Weight rescaling into $(0, 1)$**:
  `Papers.arxiv_2203_00799.scaledUnitIntervalWeight`,
  `Papers.arxiv_2203_00799.scaledUnitIntervalWeight_mem_Ioo`,
  `Papers.arxiv_2203_00799.weightedDominationNumber_eq_mul_scaledUnitIntervalWeight`.
- **Linear programming relaxation and lower bounds**:
  `Papers.arxiv_2203_00799.lpRelaxationOpt`,
  `Papers.arxiv_2203_00799.exists_isFracDomination_isIneqPrimalOptimal_lpRelaxationOpt`,
  `Papers.arxiv_2203_00799.lpRelaxationOpt_le_weightedDominationNumber_reducedWeight`,
  `Papers.arxiv_2203_00799.fracDominationNumber_le_lpRelaxationOpt`,
  `Papers.arxiv_2203_00799.ceil_fracDominationNumber_le_dominationNumber`,
  `Papers.arxiv_2203_00799.natCeil_fracDominationNumber_le_dominationNumber`,
  `Papers.arxiv_2203_00799.floor_lpRelaxationOpt_le_dominationNumber`,
  `Papers.arxiv_2203_00799.univWeight_mul_lpRelaxationOpt_sub_le_minCardWeightedDominationNumber`,
  `Papers.arxiv_2203_00799.exists_lpRelaxationOpt_ceil_lower_bound`.
- **Concrete evaluations and sharpness witnesses**:
  `Papers.arxiv_2203_00799.ilpReduction_witness_pathGraph_three`,
  `Papers.arxiv_2203_00799.ilpReduction_witness_cycleGraph_five`,
  `Papers.arxiv_2203_00799.not_floor_lpRelaxationOpt_le_dominationNumber_bot_fin_two`.

## Source correspondence

Corresponds to `DGZ_weighted_dom_arxiv_v2.tex`, Section 2
(*ILP formulation and reduction to the minimum weight problem*, lines 288–335):
- Models `(ILP1)` and `(ILP2)`: `closedAdjMatrix`, `reducedWeight`, `ilpObjective`,
  `IsDomILPFeasible`, `IsDomILPOptimal`.
- Lines 310–327: `div_univWeight_mem_Ioo_of_nontrivial`,
  `IsDomILPFeasible.sum_div_univWeight_mul_mem_Ioo`, `weightedDominationNumber_reducedWeight`,
  `minCardWeightedDominationNumber_eq_univWeight_mul`,
  `IsDomILPOptimal.sum_eq_dominationNumber`,
  `IsDomILPOptimal.sum_weight_mul_eq_minCardWeightedDominationNumber`.
- Line 329: `one_lt_reducedWeight_of_pos`, `reducedWeight_lt_two_of_nontrivial`,
  `reducedWeight_mem_Ioo_one_two`.
- Line 330 (positive-weight scaling): `scaledUnitIntervalWeight`,
  `scaledUnitIntervalWeight_mem_Ioo`, `weightedDominationNumber_eq_mul_scaledUnitIntervalWeight`.
- Lines 331–333 (LP relaxation and bounds): `lpRelaxationOpt`,
  `exists_isFracDomination_isIneqPrimalOptimal_lpRelaxationOpt`,
  `lpRelaxationOpt_le_weightedDominationNumber_reducedWeight`,
  `fracDominationNumber_le_lpRelaxationOpt`,
  `ceil_fracDominationNumber_le_dominationNumber`,
  `natCeil_fracDominationNumber_le_dominationNumber`,
  `floor_lpRelaxationOpt_le_dominationNumber`,
  `univWeight_mul_lpRelaxationOpt_sub_le_minCardWeightedDominationNumber`,
  `dominationNumber_le_sum_ceil_of_isFracDomination`, `exists_lpRelaxationOpt_ceil_lower_bound`,
  `IsDomILPFeasible.exists_isDominatingSet_recover`.

See `README.md` (`## Formalization Notes`) for notes on the standing non-empty graph assumption
for `floor_lpRelaxationOpt_le_dominationNumber` and on zero-weight vertex removal.
-/

@[expose] public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2203_00799

/-! ### 1. Closed-Neighborhood Incidence Matrix and Reduced Weights -/

section IncidenceAndWeights

variable {V : Type*}

/-- Closed-neighborhood incidence matrix of `G`: entry `(v, u)` is `1` if `u ∈ N_G[v]` and `0`
otherwise. -/
noncomputable def closedAdjMatrix (G : SimpleGraph V) : Matrix V V ℝ :=
  let _ := Classical.propDecidable
  Matrix.of fun v u ↦ if u ∈ G.closedNeighborSet v then 1 else 0

/-- Definitional expansion of `closedAdjMatrix`. -/
lemma closedAdjMatrix_def (G : SimpleGraph V) :
    closedAdjMatrix G =
      let _ := Classical.propDecidable
      Matrix.of fun v u ↦ if u ∈ G.closedNeighborSet v then 1 else 0 :=
  rfl

/-- Entry of `closedAdjMatrix G` at `(v, u)` when `u ∈ N_G[v]`. -/
@[simp]
lemma closedAdjMatrix_apply_of_mem {G : SimpleGraph V} {v u : V}
    (h : u ∈ G.closedNeighborSet v) : closedAdjMatrix G v u = 1 := by
  classical
  simp only [closedAdjMatrix, Matrix.of_apply, ite_eq_left_iff]
  exact fun h' ↦ absurd h h'

/-- Entry of `closedAdjMatrix G` at `(v, u)` when `u ∉ N_G[v]`. -/
@[simp]
lemma closedAdjMatrix_apply_of_notMem {G : SimpleGraph V} {v u : V}
    (h : u ∉ G.closedNeighborSet v) : closedAdjMatrix G v u = 0 := by
  classical
  simp only [closedAdjMatrix, Matrix.of_apply, ite_eq_right_iff]
  exact fun h' ↦ absurd h' h

/-- Explicit `ite` evaluation of `closedAdjMatrix G v u` using any decidability instance. -/
lemma closedAdjMatrix_apply (G : SimpleGraph V) (v u : V)
    [Decidable (u ∈ G.closedNeighborSet v)] :
    closedAdjMatrix G v u = if u ∈ G.closedNeighborSet v then 1 else 0 := by
  by_cases h : u ∈ G.closedNeighborSet v
  · rw [closedAdjMatrix_apply_of_mem h, ite_eq_left_iff.mpr fun h' ↦ absurd h h']
  · rw [closedAdjMatrix_apply_of_notMem h, ite_eq_right_iff.mpr fun h' ↦ absurd h' h]

/-- Symmetry of `closedAdjMatrix`: `(closedAdjMatrix G)ᵀ = closedAdjMatrix G`. -/
@[simp]
theorem closedAdjMatrix_transpose (G : SimpleGraph V) :
    (closedAdjMatrix G)ᵀ = closedAdjMatrix G := by
  classical
  ext u v
  simp only [Matrix.transpose_apply, closedAdjMatrix, Matrix.of_apply]
  have h : v ∈ G.closedNeighborSet u ↔ u ∈ G.closedNeighborSet v := by
    simp [mem_closedNeighborSet, eq_comm, adj_comm]
  simp [h]

/-- Every nonempty vertex subset has strictly positive weight when all vertex weights are positive.
-/
theorem subsetWeight_pos_of_nonempty_pos {w : V → ℝ} (hw : ∀ v, 0 < w v) {S : Finset V}
    (hS : S.Nonempty) : 0 < subsetWeight w S := by
  obtain ⟨v, hv⟩ := hS
  have hle : w v ≤ subsetWeight w S := by
    simpa [subsetWeight_singleton] using
      subsetWeight_mono (fun u ↦ (hw u).le) (Finset.singleton_subset_iff.mpr hv)
  exact (hw v).trans_le hle

variable [Fintype V]

/-- Matrix–vector multiplication by `closedAdjMatrix G` computes `G.closedNeighborSum`. -/
@[simp]
theorem closedAdjMatrix_mulVec (G : SimpleGraph V) (x : V → ℝ) (v : V) :
    (closedAdjMatrix G *ᵥ x) v = G.closedNeighborSum x v := by
  classical
  simp only [Matrix.mulVec, dotProduct, closedAdjMatrix, Matrix.of_apply, ite_mul, one_mul,
    zero_mul]
  rw [closedNeighborSum_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext u
  simp

/-- Reduced vertex weight $w'(v) = 1 + w(v) / W(V)$ used to collapse the two-objective
minimum-weight minimum-cardinality domination problem into single-objective weighted domination. -/
noncomputable def reducedWeight (w : V → ℝ) (v : V) : ℝ :=
  1 + w v / univWeight w

/-- Definitional expansion of `reducedWeight`. -/
lemma reducedWeight_def (w : V → ℝ) (v : V) :
    reducedWeight w v = 1 + w v / univWeight w :=
  rfl

/-- If `V` is nonempty and every vertex has strictly positive weight, the total weight is strictly
positive. -/
theorem univWeight_pos_of_pos [Nonempty V] {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    0 < univWeight w := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hle : w v₀ ≤ univWeight w := by
    simpa [subsetWeight_singleton] using
      subsetWeight_le_univWeight (fun v ↦ (hw v).le) ({v₀} : Finset V)
  exact (hw v₀).trans_le hle

/-- Under strictly positive vertex weights, every proper vertex finset has weight strictly less
than `univWeight w`. -/
theorem subsetWeight_lt_univWeight_of_ne_univ {w : V → ℝ} (hw : ∀ v, 0 < w v) {S : Finset V}
    (hS : S ≠ Finset.univ) : subsetWeight w S < univWeight w := by
  classical
  have hne : (Finset.univ \ S).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem
    apply hS
    exact Finset.eq_univ_iff_forall.mpr fun u ↦ by
      by_contra hu
      have hmem : u ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
      rw [hem] at hmem
      simp at hmem
  have hsplit : univWeight w = subsetWeight w S + subsetWeight w (Finset.univ \ S) := by
    rw [univWeight_eq_subsetWeight_univ, ← subsetWeight_union_disjoint w disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hpos := subsetWeight_pos_of_nonempty_pos hw hne
  linarith

/-- Under `[Nontrivial V]` and strictly positive weights, each normalized weight
`w v / univWeight w` lies strictly inside `(0, 1)`. -/
theorem div_univWeight_mem_Ioo_of_nontrivial [Nontrivial V] {w : V → ℝ} (hw : ∀ v, 0 < w v)
    (v : V) : w v / univWeight w ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  have htot : 0 < univWeight w := univWeight_pos_of_pos hw
  have hne_univ : ({v} : Finset V) ≠ Finset.univ := by
    obtain ⟨u, v', huv⟩ := exists_pair_ne V
    intro h
    have hu : u ∈ ({v} : Finset V) := h ▸ Finset.mem_univ u
    have hv' : v' ∈ ({v} : Finset V) := h ▸ Finset.mem_univ v'
    rw [Finset.mem_singleton] at hu hv'
    exact huv (hu.trans hv'.symm)
  have hlt : w v < univWeight w := by
    simpa [subsetWeight_singleton] using subsetWeight_lt_univWeight_of_ne_univ hw hne_univ
  exact ⟨div_pos (hw v) htot, (div_lt_one htot).mpr hlt⟩

/-- For nonnegative weights, `1 ≤ reducedWeight w v` for every vertex `v`. -/
theorem one_le_reducedWeight_of_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (v : V) :
    1 ≤ reducedWeight w v := by
  rw [reducedWeight_def]
  have htot : 0 ≤ univWeight w := subsetWeight_nonneg hw Finset.univ
  have hdiv : 0 ≤ w v / univWeight w := div_nonneg (hw v) htot
  linarith

/-- Under `[Nonempty V]` and strictly positive weights, `1 < reducedWeight w v`. -/
theorem one_lt_reducedWeight_of_pos [Nonempty V] {w : V → ℝ} (hw : ∀ v, 0 < w v) (v : V) :
    1 < reducedWeight w v := by
  rw [reducedWeight_def]
  have hdiv : 0 < w v / univWeight w := div_pos (hw v) (univWeight_pos_of_pos hw)
  linarith

/-- Under `[Nontrivial V]` and strictly positive weights, `reducedWeight w v < 2`. -/
theorem reducedWeight_lt_two_of_nontrivial [Nontrivial V] {w : V → ℝ} (hw : ∀ v, 0 < w v) (v : V) :
    reducedWeight w v < 2 := by
  rw [reducedWeight_def]
  have hlt : w v / univWeight w < 1 := (div_univWeight_mem_Ioo_of_nontrivial hw v).2
  linarith

/-- Under `[Nontrivial V]` and strictly positive weights, `reducedWeight w v ∈ Set.Ioo 1 2`. -/
theorem reducedWeight_mem_Ioo_one_two [Nontrivial V] {w : V → ℝ} (hw : ∀ v, 0 < w v) (v : V) :
    reducedWeight w v ∈ Set.Ioo (1 : ℝ) 2 :=
  ⟨one_lt_reducedWeight_of_pos hw v, reducedWeight_lt_two_of_nontrivial hw v⟩

/-- Two-term ILP objective function $z(x) = \sum_{v \in V} x_v + \sum_{v \in V} (w_v / W(V)) x_v$.
-/
noncomputable def ilpObjective (w x : V → ℝ) : ℝ :=
  ∑ v : V, x v + ∑ v : V, (w v / univWeight w) * x v

/-- Definitional expansion of `ilpObjective`. -/
lemma ilpObjective_def (w x : V → ℝ) :
    ilpObjective w x = ∑ v : V, x v + ∑ v : V, (w v / univWeight w) * x v :=
  rfl

/-- Exact algebraic equivalence between the two-sum ILP objective and the reduced-weight objective
$\sum_{v \in V} w'(v)\,x_v$. -/
theorem ilpObjective_eq_sum_reducedWeight (w x : V → ℝ) :
    ilpObjective w x = ∑ v : V, reducedWeight w v * x v := by
  rw [ilpObjective_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [reducedWeight_def]
  ring

/-- Dot-product form of `ilpObjective`: `ilpObjective w x = reducedWeight w ⬝ᵥ x`. -/
theorem ilpObjective_eq_dotProduct (w x : V → ℝ) :
    ilpObjective w x = reducedWeight w ⬝ᵥ x :=
  ilpObjective_eq_sum_reducedWeight w x

/-- Exact decomposition of the reduced subset weight:
`subsetWeight (reducedWeight w) S = |S| + subsetWeight w S / univWeight w`. -/
theorem subsetWeight_reducedWeight (w : V → ℝ) (S : Finset V) :
    subsetWeight (reducedWeight w) S = (S.card : ℝ) + subsetWeight w S / univWeight w := by
  simp only [subsetWeight_def, reducedWeight_def, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, mul_one, ← Finset.sum_div]

/-- Evaluating `ilpObjective w` on the indicator vector of a finset `S` yields
`subsetWeight (reducedWeight w) S`. -/
theorem ilpObjective_indicator [DecidableEq V] (w : V → ℝ) (S : Finset V) :
    ilpObjective w (fun v ↦ if v ∈ S then (1 : ℝ) else 0) = subsetWeight (reducedWeight w) S := by
  rw [ilpObjective_eq_sum_reducedWeight, subsetWeight_def]
  have hfilter : Finset.univ.filter (fun v ↦ v ∈ S) = S := by ext v; simp
  calc
    ∑ v : V, reducedWeight w v * (if v ∈ S then (1 : ℝ) else 0) =
        ∑ v : V, if v ∈ S then reducedWeight w v else 0 :=
      Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    _ = ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ S), reducedWeight w v := by
      rw [Finset.sum_filter]
    _ = ∑ v ∈ S, reducedWeight w v := by rw [hfilter]

/-- Indicator evaluation of `ilpObjective` decomposed into cardinality plus normalized weight. -/
theorem ilpObjective_indicator_eq_card_add [DecidableEq V] (w : V → ℝ) (S : Finset V) :
    ilpObjective w (fun v ↦ if v ∈ S then (1 : ℝ) else 0) =
      (S.card : ℝ) + subsetWeight w S / univWeight w := by
  rw [ilpObjective_indicator, subsetWeight_reducedWeight]

end IncidenceAndWeights

/-! ### 2. Binary ILP Feasibility, Optimality, and Dominating-Set Equivalence -/

section DomILP

variable {V : Type*} [Fintype V]

/-- Feasibility predicate for the dominating-set ILP: `x v ∈ {0, 1}` for every vertex `v` and
$\sum_{u \in N_G[v]} x_u \ge 1$ for every vertex `v`. -/
def IsDomILPFeasible (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  (∀ v : V, x v = 0 ∨ x v = 1) ∧ ∀ v : V, 1 ≤ G.closedNeighborSum x v

/-- Definitional expansion of `IsDomILPFeasible`. -/
lemma isDomILPFeasible_def (G : SimpleGraph V) (x : V → ℝ) :
    IsDomILPFeasible G x =
      ((∀ v : V, x v = 0 ∨ x v = 1) ∧ ∀ v : V, 1 ≤ G.closedNeighborSum x v) :=
  rfl

/-- Logical characterization of `IsDomILPFeasible`. -/
@[simp, grind =]
lemma isDomILPFeasible_iff (G : SimpleGraph V) (x : V → ℝ) :
    IsDomILPFeasible G x ↔
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ ∀ v : V, 1 ≤ G.closedNeighborSum x v :=
  Iff.rfl

/-- Every coordinate of an ILP-feasible vector is `0` or `1`. -/
theorem IsDomILPFeasible.zero_or_one {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsDomILPFeasible G x) (v : V) : x v = 0 ∨ x v = 1 :=
  hx.1 v

/-- Every closed neighborhood of an ILP-feasible vector sums to at least `1`. -/
theorem IsDomILPFeasible.one_le_closedNeighborSum {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsDomILPFeasible G x) (v : V) : 1 ≤ G.closedNeighborSum x v :=
  hx.2 v

/-- Every coordinate of an ILP-feasible vector is nonnegative. -/
theorem IsDomILPFeasible.nonneg {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsDomILPFeasible G x) (v : V) : 0 ≤ x v := by
  rcases hx.zero_or_one v with h0 | h1 <;> linarith

/-- Every coordinate of an ILP-feasible vector is at most `1`. -/
theorem IsDomILPFeasible.le_one {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsDomILPFeasible G x) (v : V) : x v ≤ 1 := by
  rcases hx.zero_or_one v with h0 | h1 <;> linarith

/-- Every coordinate of an ILP-feasible vector lies in `[0, 1]`. -/
theorem IsDomILPFeasible.mem_Icc {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsDomILPFeasible G x) (v : V) : x v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hx.nonneg v, hx.le_one v⟩

/-- Every ILP-feasible vector is a fractional dominating function. -/
theorem IsDomILPFeasible.isFracDomination {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsDomILPFeasible G x) : G.IsFracDomination x :=
  ⟨hx.mem_Icc, hx.one_le_closedNeighborSum⟩

/-- Every ILP-feasible vector is inequality-form LP primal feasible for `closedAdjMatrix G` and
right-hand side `fun _ ↦ 1`. -/
theorem IsDomILPFeasible.isIneqPrimalFeasible {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsDomILPFeasible G x) :
    LinearProgramming.IsIneqPrimalFeasible (closedAdjMatrix G) (fun _ ↦ 1) x := by
  refine LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun v ↦ ?_, hx.nonneg⟩
  rw [closedAdjMatrix_mulVec]
  exact hx.one_le_closedNeighborSum v

/-- The constant vector `1` is always ILP-feasible. -/
theorem isDomILPFeasible_one (G : SimpleGraph V) : IsDomILPFeasible G (fun _ ↦ 1) :=
  ⟨fun _ ↦ Or.inr rfl, G.isFracDomination_one.one_le_closedNeighborSum⟩

/-- The indicator vector of a finset `S` is ILP-feasible iff `S` is a dominating set of `G`. -/
theorem isDomILPFeasible_indicator_iff [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    IsDomILPFeasible G (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ↔
      G.IsDominatingSet (S : Set V) := by
  rw [← G.isFracDomination_indicator_iff S, isDomILPFeasible_iff, isFracDomination_iff]
  refine ⟨fun ⟨_, hsum⟩ ↦ ⟨fun v ↦ by split_ifs <;> norm_num, hsum⟩, fun ⟨_, hsum⟩ ↦ ⟨fun v ↦ ?_,
    hsum⟩⟩
  split_ifs <;> simp

/-- Equivalence between `IsDomILPFeasible G x` and indicator vectors of dominating finsets. -/
theorem isDomILPFeasible_iff_exists_isDominatingSet [DecidableEq V] (G : SimpleGraph V)
    (x : V → ℝ) :
    IsDomILPFeasible G x ↔
      ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧
        x = fun v ↦ if v ∈ S then (1 : ℝ) else 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · classical
    let S : Finset V := Finset.univ.filter fun v ↦ x v = 1
    have hxeq : x = fun v ↦ if v ∈ S then (1 : ℝ) else 0 := by
      ext v
      by_cases hv : x v = 1
      · have hm : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        simp [hm, hv]
      · have h0 : x v = 0 := (hx.zero_or_one v).resolve_right hv
        have hm : v ∉ S := by simp [S, hv]
        simp [hm, h0]
    refine ⟨S, (isDomILPFeasible_indicator_iff G S).mp ?_, hxeq⟩
    simpa [← hxeq] using hx
  · rintro ⟨S, hS, rfl⟩
    exact (isDomILPFeasible_indicator_iff G S).mpr hS

/-- Recovering the dominating finset, cardinality, and weight from any binary ILP-feasible vector.
-/
theorem IsDomILPFeasible.exists_isDominatingSet_recover {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsDomILPFeasible G x) (w : V → ℝ) :
    ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧
      (S.card : ℝ) = ∑ v : V, x v ∧
      subsetWeight w S = ∑ v : V, w v * x v ∧
      G.dominationNumber ≤ S.card ∧
      G.weightedDominationNumber w ≤ ∑ v : V, w v * x v ∧
      G.weightedDominationNumber (reducedWeight w) ≤ ilpObjective w x := by
  classical
  obtain ⟨S, hS, hxeq⟩ := (isDomILPFeasible_iff_exists_isDominatingSet G x).mp hx
  have hcard : (S.card : ℝ) = ∑ v : V, x v := by rw [hxeq]; simp
  have hwt : subsetWeight w S = ∑ v : V, w v * x v := by
    simp_rw [hxeq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, subsetWeight_def]
    exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  have hilp : ilpObjective w x = subsetWeight (reducedWeight w) S := by
    rw [hxeq, ilpObjective_indicator]
  exact ⟨S, hS, hcard, hwt, G.dominationNumber_le_of_isDominatingSet hS,
    hwt ▸ G.weightedDominationNumber_le_of_isDominatingSet hS w,
    hilp ▸ G.weightedDominationNumber_le_of_isDominatingSet hS (reducedWeight w)⟩

/-- For any non-trivial binary ILP-feasible solution (`x ≠ fun _ ↦ 1`) on a nonempty vertex set
with strictly positive weights, the normalized weight sum lies strictly inside `(0, 1)`. -/
theorem IsDomILPFeasible.sum_div_univWeight_mul_mem_Ioo [Nonempty V] {G : SimpleGraph V}
    {w x : V → ℝ} (hw : ∀ v, 0 < w v) (hx : IsDomILPFeasible G x) (hne : x ≠ fun _ ↦ 1) :
    (∑ v : V, (w v / univWeight w) * x v) ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  obtain ⟨S, hS, hxeq⟩ := (isDomILPFeasible_iff_exists_isDominatingSet G x).mp hx
  have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hem ↦ by simp [hem] at hS
  have hS_univ : S ≠ Finset.univ := fun huniv ↦ hne (by ext v; simp [hxeq, huniv])
  have htot : 0 < univWeight w := univWeight_pos_of_pos hw
  have hsum : ∑ v : V, (w v / univWeight w) * x v = subsetWeight w S / univWeight w := by
    simp_rw [hxeq, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, subsetWeight_def,
      Finset.sum_div]
    exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  rw [hsum]
  exact ⟨div_pos (subsetWeight_pos_of_nonempty_pos hw hS_ne) htot,
    (div_lt_one htot).mpr (subsetWeight_lt_univWeight_of_ne_univ hw hS_univ)⟩

/-- Binary LP equivalence: `IsDomILPFeasible G x` holds iff `x` is inequality-form LP primal
feasible for `closedAdjMatrix G` and `{0, 1}`-valued. -/
theorem isDomILPFeasible_iff_isIneqPrimalFeasible_binary (G : SimpleGraph V) (x : V → ℝ) :
    IsDomILPFeasible G x ↔
      LinearProgramming.IsIneqPrimalFeasible (closedAdjMatrix G) (fun _ ↦ 1) x ∧
        ∀ v : V, x v = 0 ∨ x v = 1 := by
  refine ⟨fun hx ↦ ⟨hx.isIneqPrimalFeasible, hx.zero_or_one⟩, fun ⟨hp, hbin⟩ ↦ ⟨hbin, ?_⟩⟩
  intro v; rw [← closedAdjMatrix_mulVec]; exact hp.le_mulVec v

/-- Fractional LP equivalence: `G.IsFracDomination x` holds iff `x` is inequality-form LP primal
feasible for `closedAdjMatrix G` and bounded above by `1`. -/
theorem isFracDomination_iff_isIneqPrimalFeasible (G : SimpleGraph V) (x : V → ℝ) :
    G.IsFracDomination x ↔
      LinearProgramming.IsIneqPrimalFeasible (closedAdjMatrix G) (fun _ ↦ 1) x ∧
        ∀ v : V, x v ≤ 1 := by
  rw [isFracDomination_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  refine ⟨fun ⟨hIcc, hsum⟩ ↦ ⟨⟨fun v ↦ ?_, fun v ↦ (hIcc v).1⟩, fun v ↦ (hIcc v).2⟩,
    fun ⟨⟨hmv, hnonneg⟩, hle⟩ ↦ ⟨fun v ↦ ⟨hnonneg v, hle v⟩, fun v ↦ ?_⟩⟩
  · rw [closedAdjMatrix_mulVec]; exact hsum v
  · rw [← closedAdjMatrix_mulVec]; exact hmv v

/-- Optimality predicate for the dominating-set ILP: `x` is ILP-feasible and minimizes
`ilpObjective w x` among all ILP-feasible vectors. -/
def IsDomILPOptimal (G : SimpleGraph V) (w x : V → ℝ) : Prop :=
  IsDomILPFeasible G x ∧ ∀ x' : V → ℝ, IsDomILPFeasible G x' → ilpObjective w x ≤ ilpObjective w x'

/-- Definitional expansion of `IsDomILPOptimal`. -/
lemma isDomILPOptimal_def (G : SimpleGraph V) (w x : V → ℝ) :
    IsDomILPOptimal G w x =
      (IsDomILPFeasible G x ∧
        ∀ x' : V → ℝ, IsDomILPFeasible G x' → ilpObjective w x ≤ ilpObjective w x') :=
  rfl

/-- Logical characterization of `IsDomILPOptimal`. -/
@[simp, grind =]
lemma isDomILPOptimal_iff (G : SimpleGraph V) (w x : V → ℝ) :
    IsDomILPOptimal G w x ↔
      IsDomILPFeasible G x ∧
        ∀ x' : V → ℝ, IsDomILPFeasible G x' → ilpObjective w x ≤ ilpObjective w x' :=
  Iff.rfl

/-- Every ILP-optimal vector is ILP-feasible. -/
theorem IsDomILPOptimal.isDomILPFeasible {G : SimpleGraph V} {w x : V → ℝ}
    (hx : IsDomILPOptimal G w x) : IsDomILPFeasible G x :=
  hx.1

/-- An ILP-optimal vector minimizes `ilpObjective w` over all ILP-feasible vectors. -/
theorem IsDomILPOptimal.le_ilpObjective {G : SimpleGraph V} {w x : V → ℝ}
    (hx : IsDomILPOptimal G w x) {x' : V → ℝ} (hx' : IsDomILPFeasible G x') :
    ilpObjective w x ≤ ilpObjective w x' :=
  hx.2 x' hx'

/-- Reduced-weight dot-product formulation of `IsDomILPOptimal`. -/
theorem isDomILPOptimal_iff_dotProduct (G : SimpleGraph V) (w x : V → ℝ) :
    IsDomILPOptimal G w x ↔
      IsDomILPFeasible G x ∧
        ∀ x' : V → ℝ, IsDomILPFeasible G x' → reducedWeight w ⬝ᵥ x ≤ reducedWeight w ⬝ᵥ x' := by
  simp only [isDomILPOptimal_iff, ilpObjective_eq_dotProduct]

/-- The indicator vector of a finset `S` is ILP-optimal iff `S` is a dominating set minimizing
`subsetWeight (reducedWeight w)`. -/
theorem isDomILPOptimal_indicator_iff [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ)
    (S : Finset V) :
    IsDomILPOptimal G w (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ↔
      G.IsDominatingSet (S : Set V) ∧
        subsetWeight (reducedWeight w) S = G.weightedDominationNumber (reducedWeight w) := by
  rw [isDomILPOptimal_iff, isDomILPFeasible_indicator_iff]
  refine ⟨fun ⟨hS, hmin⟩ ↦ ⟨hS, le_antisymm ?_
      (G.weightedDominationNumber_le_of_isDominatingSet hS (reducedWeight w))⟩,
    fun ⟨hS, hEq⟩ ↦ ⟨hS, fun x' hx' ↦ ?_⟩⟩
  · obtain ⟨T, hT, hEqT⟩ :=
      G.exists_isDominatingSet_weight_eq_weightedDominationNumber (reducedWeight w)
    have hxT : IsDomILPFeasible G (fun v ↦ if v ∈ T then (1 : ℝ) else 0) :=
      (isDomILPFeasible_indicator_iff G T).mpr hT
    have hle := hmin _ hxT
    rwa [ilpObjective_indicator, ilpObjective_indicator, hEqT] at hle
  · obtain ⟨T, hT, hxeq⟩ := (isDomILPFeasible_iff_exists_isDominatingSet G x').mp hx'
    rw [hxeq, ilpObjective_indicator, ilpObjective_indicator, hEq]
    exact G.weightedDominationNumber_le_of_isDominatingSet hT (reducedWeight w)

/-- Every finite simple graph admits an ILP-optimal solution for any vertex weight `w`. -/
theorem exists_isDomILPOptimal (G : SimpleGraph V) (w : V → ℝ) :
    ∃ x : V → ℝ, IsDomILPOptimal G w x := by
  classical
  obtain ⟨S, hS, hEq⟩ :=
    G.exists_isDominatingSet_weight_eq_weightedDominationNumber (reducedWeight w)
  exact ⟨fun v ↦ if v ∈ S then 1 else 0, (isDomILPOptimal_indicator_iff G w S).mpr ⟨hS, hEq⟩⟩

private lemma exists_isDominatingSet_of_isDomILPOptimal [DecidableEq V] {G : SimpleGraph V}
    {w x : V → ℝ} (hx : IsDomILPOptimal G w x) :
    ∃ S : Finset V, G.IsDominatingSet (S : Set V) ∧
      x = (fun v ↦ if v ∈ S then (1 : ℝ) else 0) ∧
      subsetWeight (reducedWeight w) S = G.weightedDominationNumber (reducedWeight w) := by
  obtain ⟨S, hS, hxeq⟩ := (isDomILPFeasible_iff_exists_isDominatingSet G x).mp hx.isDomILPFeasible
  have hSopt : IsDomILPOptimal G w (fun v ↦ if v ∈ S then (1 : ℝ) else 0) := by
    simpa [← hxeq] using hx
  exact ⟨S, hS, hxeq, ((isDomILPOptimal_indicator_iff G w S).mp hSopt).2⟩

/-- Every ILP-optimal solution achieves `G.weightedDominationNumber (reducedWeight w)`. -/
theorem IsDomILPOptimal.ilpObjective_eq_weightedDominationNumber {G : SimpleGraph V} {w x : V → ℝ}
    (hx : IsDomILPOptimal G w x) :
    ilpObjective w x = G.weightedDominationNumber (reducedWeight w) := by
  classical
  obtain ⟨_, _, hxeq, hEq⟩ := exists_isDominatingSet_of_isDomILPOptimal hx
  rw [hxeq, ilpObjective_indicator, hEq]

end DomILP

/-! ### 3. Exact Two-Objective Reduction Theorem -/

section TwoObjectiveReduction

variable {V : Type*} [Fintype V]

/-- Any finite graph with at least one edge has domination number strictly smaller than `|V|`. -/
theorem exists_adj_imp_dominationNumber_lt_card {G : SimpleGraph V}
    (hadj : ∃ u v : V, G.Adj u v) : G.dominationNumber < Fintype.card V := by
  classical
  obtain ⟨u, v, huv⟩ := hadj
  let S : Finset V := Finset.univ.erase u
  have hS : G.IsDominatingSet (S : Set V) := by
    intro w hw
    have hwu : w = u := by
      by_contra hne
      exact hw (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩))
    subst hwu
    exact ⟨v, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨huv.ne.symm, Finset.mem_univ v⟩), huv⟩
  have hle := G.dominationNumber_le_of_isDominatingSet hS
  have hcard : S.card < Fintype.card V := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨u⟩) zero_lt_one
  exact lt_of_le_of_lt hle hcard

/-- Core cardinality-dominance lemma for the reduced weight: under strictly positive weights,
any vertex finset of strictly smaller cardinality has strictly smaller reduced weight
`subsetWeight (reducedWeight w)` than any larger vertex finset. -/
theorem subsetWeight_reducedWeight_lt_of_card_lt {w : V → ℝ} (hw : ∀ v, 0 < w v)
    {D₀ D₁ : Finset V} (hlt : D₀.card < D₁.card) :
    subsetWeight (reducedWeight w) D₀ < subsetWeight (reducedWeight w) D₁ := by
  have hD₁_ne : D₁.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hlt)
  have : Nonempty V := ⟨hD₁_ne.choose⟩
  have htot : 0 < univWeight w := univWeight_pos_of_pos hw
  have hD₀_lt_card : D₀.card < Fintype.card V := lt_of_lt_of_le hlt D₁.card_le_univ
  have hD₀_ne_univ : D₀ ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ] at hD₀_lt_card
    exact lt_irrefl _ hD₀_lt_card
  have hw₀_lt : subsetWeight w D₀ / univWeight w < 1 :=
    (div_lt_one htot).mpr (subsetWeight_lt_univWeight_of_ne_univ hw hD₀_ne_univ)
  have hw₁_pos : 0 < subsetWeight w D₁ / univWeight w :=
    div_pos (subsetWeight_pos_of_nonempty_pos hw hD₁_ne) htot
  have hcast : (D₀.card : ℝ) + 1 ≤ (D₁.card : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  rw [subsetWeight_reducedWeight, subsetWeight_reducedWeight]
  linarith

/-- Every dominating set achieving `G.weightedDominationNumber (reducedWeight w)` under strictly
positive weights has minimum cardinality `G.dominationNumber`. -/
theorem card_eq_dominationNumber_of_weightedDominationNumber_reducedWeight
    {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 < w v) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V))
    (hEq : subsetWeight (reducedWeight w) D = G.weightedDominationNumber (reducedWeight w)) :
    D.card = G.dominationNumber := by
  refine le_antisymm ?_ (G.dominationNumber_le_of_isDominatingSet hD)
  by_contra! hlt
  obtain ⟨D₀, hD₀, hc₀⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hlt_w := subsetWeight_reducedWeight_lt_of_card_lt hw (hc₀.symm ▸ hlt)
  have hle_w := G.weightedDominationNumber_le_of_isDominatingSet hD₀ (reducedWeight w)
  linarith

/-- Every dominating set achieving `G.weightedDominationNumber (reducedWeight w)` under strictly
positive weights on a nonempty graph also minimizes the original weight among minimum-cardinality
dominating sets. -/
theorem subsetWeight_eq_minCard_of_weightedDominationNumber_reducedWeight
    [Nonempty V] {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 < w v) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V))
    (hEq : subsetWeight (reducedWeight w) D = G.weightedDominationNumber (reducedWeight w)) :
    subsetWeight w D = G.minCardWeightedDominationNumber w := by
  have hcD : D.card = G.dominationNumber :=
    card_eq_dominationNumber_of_weightedDominationNumber_reducedWeight hw hD hEq
  refine le_antisymm ?_
    (G.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq hD hcD w)
  obtain ⟨D₀, hD₀, hc₀, hEq₀⟩ :=
    G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
  have hle : subsetWeight (reducedWeight w) D ≤ subsetWeight (reducedWeight w) D₀ :=
    hEq ▸ G.weightedDominationNumber_le_of_isDominatingSet hD₀ (reducedWeight w)
  rw [subsetWeight_reducedWeight, subsetWeight_reducedWeight, hcD, hc₀] at hle
  have hdiv : subsetWeight w D / univWeight w ≤ subsetWeight w D₀ / univWeight w := by linarith
  have htot : 0 < univWeight w := univWeight_pos_of_pos hw
  have hwd : subsetWeight w D ≤ subsetWeight w D₀ :=
    (div_le_div_iff_of_pos_right htot).mp hdiv
  exact hwd.trans_eq hEq₀

/-- Conversely, every minimum-cardinality dominating set attaining `minCardWeightedDominationNumber`
also attains `G.weightedDominationNumber (reducedWeight w)`. -/
theorem weightedDominationNumber_reducedWeight_eq_of_minCardWeightedDominationNumber [Nonempty V]
    {G : SimpleGraph V} {w : V → ℝ} (hw : ∀ v, 0 < w v) {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (hc : D.card = G.dominationNumber)
    (hEq : subsetWeight w D = G.minCardWeightedDominationNumber w) :
    subsetWeight (reducedWeight w) D = G.weightedDominationNumber (reducedWeight w) := by
  refine le_antisymm ?_ (G.weightedDominationNumber_le_of_isDominatingSet hD (reducedWeight w))
  obtain ⟨D', hD', hEq'⟩ :=
    G.exists_isDominatingSet_weight_eq_weightedDominationNumber (reducedWeight w)
  have hc' : D'.card = G.dominationNumber :=
    card_eq_dominationNumber_of_weightedDominationNumber_reducedWeight hw hD' hEq'
  have hmin' : subsetWeight w D' = G.minCardWeightedDominationNumber w :=
    subsetWeight_eq_minCard_of_weightedDominationNumber_reducedWeight
      hw hD' hEq'
  rw [← hEq', subsetWeight_reducedWeight, subsetWeight_reducedWeight, hc, hc', hEq, hmin']

/-- **Two-objective ILP reduction theorem** (forward identity): for every nonempty finite graph `G`
and strictly positive weights `w`,
$\gamma_{w'}(G) = \gamma(G) + \gamma_w^*(G) / W(V)$. -/
theorem weightedDominationNumber_reducedWeight [Nonempty V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 < w v) :
    G.weightedDominationNumber (reducedWeight w) =
      (G.dominationNumber : ℝ) + G.minCardWeightedDominationNumber w / univWeight w := by
  obtain ⟨D, hD, hEq⟩ :=
    G.exists_isDominatingSet_weight_eq_weightedDominationNumber (reducedWeight w)
  have hc : D.card = G.dominationNumber :=
    card_eq_dominationNumber_of_weightedDominationNumber_reducedWeight hw hD hEq
  have hmin : subsetWeight w D = G.minCardWeightedDominationNumber w :=
    subsetWeight_eq_minCard_of_weightedDominationNumber_reducedWeight
      hw hD hEq
  rw [← hEq, subsetWeight_reducedWeight, hc, hmin]

/-- **Two-objective ILP reduction theorem** (recovery identity): for every nonempty finite graph `G`
and strictly positive weights `w`,
$\gamma_w^*(G) = W(V)\bigl(\gamma_{w'}(G) - \gamma(G)\bigr)$. -/
theorem minCardWeightedDominationNumber_eq_univWeight_mul [Nonempty V] (G : SimpleGraph V)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    G.minCardWeightedDominationNumber w =
      univWeight w *
        (G.weightedDominationNumber (reducedWeight w) - (G.dominationNumber : ℝ)) := by
  have htot : univWeight w ≠ 0 := (univWeight_pos_of_pos hw).ne'
  rw [weightedDominationNumber_reducedWeight G hw]
  field_simp [htot]
  ring

/-- Any ILP-optimal solution `x` satisfies $\sum_{v \in V} x_v = \gamma(G)$. -/
theorem IsDomILPOptimal.sum_eq_dominationNumber {G : SimpleGraph V} {w x : V → ℝ}
    (hw : ∀ v, 0 < w v) (hx : IsDomILPOptimal G w x) :
    ∑ v : V, x v = (G.dominationNumber : ℝ) := by
  classical
  obtain ⟨S, hS, hxeq, hEq⟩ := exists_isDominatingSet_of_isDomILPOptimal hx
  have hc := card_eq_dominationNumber_of_weightedDominationNumber_reducedWeight hw hS hEq
  have hsum : ∑ v : V, x v = (S.card : ℝ) := by rw [hxeq]; simp
  rw [hsum, hc]

/-- Any ILP-optimal solution `x` satisfies $\sum_{v \in V} w_v x_v = \gamma_w^*(G)$. -/
theorem IsDomILPOptimal.sum_weight_mul_eq_minCardWeightedDominationNumber [Nonempty V]
    {G : SimpleGraph V} {w x : V → ℝ} (hw : ∀ v, 0 < w v) (hx : IsDomILPOptimal G w x) :
    ∑ v : V, w v * x v = G.minCardWeightedDominationNumber w := by
  classical
  obtain ⟨S, hS, hxeq, hEq⟩ := exists_isDominatingSet_of_isDomILPOptimal hx
  have hmin :=
    subsetWeight_eq_minCard_of_weightedDominationNumber_reducedWeight
      hw hS hEq
  have hsum : ∑ v : V, w v * x v = subsetWeight w S := by
    rw [hxeq, subsetWeight_def]
    calc
      ∑ v : V, w v * (if v ∈ S then (1 : ℝ) else 0) = ∑ v : V, if v ∈ S then w v else 0 :=
        Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
      _ = ∑ v ∈ S, w v := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  rw [hsum, hmin]

/-- Direct ILP-optimum form of the reduction:
$\gamma_w^*(G) = W(V)\,(z(x^*) - \gamma(G))$. -/
theorem IsDomILPOptimal.minCardWeightedDominationNumber_eq_univWeight_mul [Nonempty V]
    {G : SimpleGraph V} {w x : V → ℝ} (hw : ∀ v, 0 < w v) (hx : IsDomILPOptimal G w x) :
    G.minCardWeightedDominationNumber w =
      univWeight w * (ilpObjective w x - (G.dominationNumber : ℝ)) := by
  rw [hx.ilpObjective_eq_weightedDominationNumber,
    Papers.arxiv_2203_00799.minCardWeightedDominationNumber_eq_univWeight_mul G hw]

/-- When `G` has at least one edge and strictly positive weights, $\gamma_{w'}(G)$ lies in the
half-open unit interval $(\gamma(G), \gamma(G) + 1)$, so $\lfloor \gamma_{w'}(G) \rfloor =
\gamma(G)$. -/
theorem floor_weightedDominationNumber_reducedWeight_of_exists_adj {G : SimpleGraph V}
    (hadj : ∃ u v : V, G.Adj u v) {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    ⌊G.weightedDominationNumber (reducedWeight w)⌋ = (G.dominationNumber : ℤ) := by
  have : Nonempty V := let ⟨u, _, _⟩ := hadj; ⟨u⟩
  obtain ⟨D, hD, hcard, hmin⟩ :=
    G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
  have hlt_card : G.dominationNumber < Fintype.card V :=
    exists_adj_imp_dominationNumber_lt_card hadj
  have hne_univ : D ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ] at hcard; exact lt_irrefl _ (hcard ▸ hlt_card)
  have hD_ne : D.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hem; subst hem
    rw [Finset.coe_empty, isDominatingSet_empty_iff] at hD
    exact not_isEmpty_of_nonempty V hD
  have htot : 0 < univWeight w := univWeight_pos_of_pos hw
  have hfrac_pos : 0 < G.minCardWeightedDominationNumber w / univWeight w :=
    div_pos (hmin ▸ subsetWeight_pos_of_nonempty_pos hw hD_ne) htot
  have hfrac_lt : G.minCardWeightedDominationNumber w / univWeight w < 1 :=
    (div_lt_one htot).mpr (hmin ▸ subsetWeight_lt_univWeight_of_ne_univ hw hne_univ)
  have hred := weightedDominationNumber_reducedWeight G hw
  rw [Int.floor_eq_iff]
  refine ⟨by push_cast; linarith, by push_cast; linarith⟩

/-- On the edgeless graph $\bot$, `Finset.univ` is the unique dominating set, so
`weightedDominationNumber (reducedWeight w) = |V| + 1` whenever `V` is nonempty and weights are
positive. -/
theorem weightedDominationNumber_reducedWeight_bot_of_nonempty [Nonempty V] {w : V → ℝ}
    (hw : ∀ v, 0 < w v) :
    (⊥ : SimpleGraph V).weightedDominationNumber (reducedWeight w) = (Fintype.card V : ℝ) + 1 := by
  have hbot : (⊥ : SimpleGraph V).dominationNumber = Fintype.card V := by
    refine le_antisymm (⊥ : SimpleGraph V).dominationNumber_le_card ?_
    obtain ⟨S, hS, hc⟩ := (⊥ : SimpleGraph V).exists_isDominatingSet_card_eq_dominationNumber
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
      by_contra hu; obtain ⟨v, _, hadj⟩ := hS u hu; exact (bot_adj u v).mp hadj
    rw [← hc, huniv, Finset.card_univ]
  have hmin : (⊥ : SimpleGraph V).minCardWeightedDominationNumber w = univWeight w := by
    obtain ⟨S, hS, _, hEq⟩ :=
      (⊥ : SimpleGraph V).exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun u ↦ by
      by_contra hu; obtain ⟨v, _, hadj⟩ := hS u hu; exact (bot_adj u v).mp hadj
    rw [← hEq, huniv, univWeight_eq_subsetWeight_univ]
  have htot : (univWeight w) ≠ 0 := (univWeight_pos_of_pos hw).ne'
  rw [weightedDominationNumber_reducedWeight _ hw, hbot, hmin, div_self htot]

end TwoObjectiveReduction

/-! ### 4. Rescaling Positive Weights into `(0, 1)` -/

section WeightScaling

variable {V : Type*} [Fintype V] [Nonempty V]

/-- Rescaling of vertex weights into $(0, 1)$ by dividing by $w_{\max} + 1$. -/
noncomputable def scaledUnitIntervalWeight (w : V → ℝ) (v : V) : ℝ :=
  w v / (maxWeight w + 1)

/-- Definitional expansion of `scaledUnitIntervalWeight`. -/
lemma scaledUnitIntervalWeight_def (w : V → ℝ) (v : V) :
    scaledUnitIntervalWeight w v = w v / (maxWeight w + 1) := rfl

/-- Strictly positive vertex weights rescale strictly into the open unit interval `(0, 1)`. -/
theorem scaledUnitIntervalWeight_mem_Ioo {w : V → ℝ} (hw : ∀ v, 0 < w v) (v : V) :
    scaledUnitIntervalWeight w v ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [scaledUnitIntervalWeight_def]
  have hmax : w v ≤ maxWeight w := le_maxWeight w v
  have hden : 0 < maxWeight w + 1 := by linarith [hw v]
  exact ⟨div_pos (hw v) hden, (div_lt_one hden).mpr (by linarith)⟩

/-- Scaling vertex weights into `(0, 1)` preserves `weightedDominationNumber` up to multiplication
by `maxWeight w + 1`. -/
theorem weightedDominationNumber_eq_mul_scaledUnitIntervalWeight (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    G.weightedDominationNumber w =
      (maxWeight w + 1) * G.weightedDominationNumber (scaledUnitIntervalWeight w) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hden : 0 < maxWeight w + 1 := by linarith [hw v₀, le_maxWeight w v₀]
  have hEq : w = fun v ↦ (maxWeight w + 1) * scaledUnitIntervalWeight w v := by
    ext v; rw [scaledUnitIntervalWeight_def, mul_div_cancel₀ _ hden.ne']
  conv_lhs => rw [hEq]
  exact G.weightedDominationNumber_smul_pos hden _

/-- Scaling vertex weights into `(0, 1)` preserves `minCardWeightedDominationNumber` up to
multiplication by `maxWeight w + 1`. -/
theorem minCardWeightedDominationNumber_eq_mul_scaledUnitIntervalWeight (G : SimpleGraph V)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    G.minCardWeightedDominationNumber w =
      (maxWeight w + 1) * G.minCardWeightedDominationNumber (scaledUnitIntervalWeight w) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hden : 0 < maxWeight w + 1 := by linarith [hw v₀, le_maxWeight w v₀]
  have hEq : w = fun v ↦ (maxWeight w + 1) * scaledUnitIntervalWeight w v := by
    ext v; rw [scaledUnitIntervalWeight_def, mul_div_cancel₀ _ hden.ne']
  conv_lhs => rw [hEq]
  exact G.minCardWeightedDominationNumber_smul_nonneg hden.le _

end WeightScaling

/-! ### 5. Linear Programming Relaxation and Lower Bounds -/

section LPRelaxation

variable {V : Type*} [Fintype V]

/-- Optimal value $z'$ of the linear programming relaxation of the reduced-weight dominating set
ILP, minimizing $\sum_{v \in V} w'(v)\,x_v$ over all fractional dominating functions
`x : V → ℝ` (`G.IsFracDomination x`). -/
noncomputable def lpRelaxationOpt (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  sInf {z : ℝ | ∃ x : V → ℝ, G.IsFracDomination x ∧ ∑ v : V, reducedWeight w v * x v = z}

/-- Definitional expansion of `lpRelaxationOpt`. -/
lemma lpRelaxationOpt_def (G : SimpleGraph V) (w : V → ℝ) :
    lpRelaxationOpt G w =
      sInf {z : ℝ | ∃ x : V → ℝ, G.IsFracDomination x ∧ ∑ v : V, reducedWeight w v * x v = z} :=
  rfl

private lemma bddBelow_lpRelaxationOpt (G : SimpleGraph V) (w : V → ℝ) :
    BddBelow
      {z : ℝ | ∃ x : V → ℝ, G.IsFracDomination x ∧ ∑ v : V, reducedWeight w v * x v = z} := by
  refine ⟨-(∑ v : V, |reducedWeight w v|), ?_⟩
  rintro z ⟨x, hx, rfl⟩
  have hle : ∑ v : V, -(|reducedWeight w v|) ≤ ∑ v : V, reducedWeight w v * x v := by
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have h1 : |reducedWeight w v * x v| ≤ |reducedWeight w v| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hx.nonneg v], hx.le_one v⟩)
    exact neg_le_of_abs_le h1
  simpa [Finset.sum_neg_distrib] using hle

private lemma nonempty_lpRelaxationOpt (G : SimpleGraph V) (w : V → ℝ) :
    {z : ℝ | ∃ x : V → ℝ, G.IsFracDomination x ∧
      ∑ v : V, reducedWeight w v * x v = z}.Nonempty :=
  ⟨_, fun _ ↦ 1, G.isFracDomination_one, rfl⟩

/-- Every fractional dominating function bounds `lpRelaxationOpt G w` from above by its
reduced-weight objective. -/
theorem lpRelaxationOpt_le_of_isFracDomination {G : SimpleGraph V} {w x : V → ℝ}
    (hx : G.IsFracDomination x) :
    lpRelaxationOpt G w ≤ ∑ v : V, reducedWeight w v * x v :=
  csInf_le (bddBelow_lpRelaxationOpt G w) ⟨x, hx, rfl⟩

/-- To bound `lpRelaxationOpt G w` from below by `c`, it suffices to verify
`c ≤ ∑ v, reducedWeight w v * x v` for every fractional dominating function `x`. -/
theorem le_lpRelaxationOpt_of_forall {G : SimpleGraph V} {w : V → ℝ} {c : ℝ}
    (h : ∀ x : V → ℝ, G.IsFracDomination x → c ≤ ∑ v : V, reducedWeight w v * x v) :
    c ≤ lpRelaxationOpt G w :=
  le_csInf (nonempty_lpRelaxationOpt G w) (by rintro z ⟨x, hx, rfl⟩; exact h x hx)

private lemma exists_truncation_of_isIneqPrimalFeasible {G : SimpleGraph V} {x : V → ℝ}
    (hx : LinearProgramming.IsIneqPrimalFeasible (closedAdjMatrix G) (fun _ ↦ 1) x) :
    let x' : V → ℝ := fun v ↦ min (x v) 1
    G.IsFracDomination x' ∧ ∀ v : V, x' v ≤ x v := by
  intro x'
  refine ⟨⟨fun v ↦ ⟨le_min (hx.nonneg v) zero_le_one, min_le_right _ _⟩, fun v ↦ ?_⟩,
    fun v ↦ min_le_left _ _⟩
  by_cases hge : ∃ u ∈ G.closedNeighborSet v, 1 ≤ x u
  · obtain ⟨u, hu, hux⟩ := hge
    have hxu : x' u = 1 := min_eq_right hux
    exact hxu ▸ le_closedNeighborSum_of_mem (fun w _ ↦ le_min (hx.nonneg w) zero_le_one) hu
  · push Not at hge
    have hcongr : G.closedNeighborSum x' v = G.closedNeighborSum x v :=
      closedNeighborSum_congr fun u hu ↦ min_eq_left (hge u hu).le
    rw [hcongr, ← closedAdjMatrix_mulVec]
    exact hx.le_mulVec v

/-- When `∀ v, 0 ≤ w v`, `lpRelaxationOpt G w` equals the infimal objective of the unbounded-above
inequality-form LP `closedAdjMatrix G *ᵥ x ≥ 1, x ≥ 0`. -/
theorem lpRelaxationOpt_eq_sInf_isIneqPrimalFeasible (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    lpRelaxationOpt G w =
      sInf ((reducedWeight w ⬝ᵥ ·) ''
        {x : V → ℝ |
          LinearProgramming.IsIneqPrimalFeasible (closedAdjMatrix G) (fun _ ↦ 1) x}) := by
  have h1 : ∀ v, 1 ≤ reducedWeight w v := one_le_reducedWeight_of_nonneg hw
  have hpos : ∀ v, 0 ≤ reducedWeight w v := fun v ↦ zero_le_one.trans (h1 v)
  refine le_antisymm ?_ ?_
  · refine le_csInf ?_ ?_
    · exact ⟨_, fun _ ↦ 1,
        ((isFracDomination_iff_isIneqPrimalFeasible G _).mp G.isFracDomination_one).1, rfl⟩
    · rintro z ⟨x, hx, rfl⟩
      obtain ⟨hfrac, hle⟩ := exists_truncation_of_isIneqPrimalFeasible hx
      calc
        lpRelaxationOpt G w ≤ ∑ v : V, reducedWeight w v * min (x v) 1 :=
          lpRelaxationOpt_le_of_isFracDomination hfrac
        _ ≤ reducedWeight w ⬝ᵥ x :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hle v) (hpos v)
  · refine le_lpRelaxationOpt_of_forall fun x hx ↦ ?_
    have hfeas : LinearProgramming.IsIneqPrimalFeasible (closedAdjMatrix G) (fun _ ↦ 1) x :=
      ((isFracDomination_iff_isIneqPrimalFeasible G x).mp hx).1
    refine csInf_le ⟨0, ?_⟩ ⟨x, hfeas, rfl⟩
    rintro _ ⟨x', hx', rfl⟩
    exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hpos v) (hx'.nonneg v)

/-- When `∀ v, 0 ≤ w v`, every inequality-form LP optimum automatically satisfies `x v ≤ 1`, so
`IsIneqPrimalOptimal` over `closedAdjMatrix G *ᵥ x ≥ 1, x ≥ 0` coincides with optimality over
`G.IsFracDomination`. -/
theorem isIneqPrimalOptimal_reducedWeight_iff (G : SimpleGraph V) {w x : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    LinearProgramming.IsIneqPrimalOptimal (closedAdjMatrix G) (fun _ ↦ 1) (reducedWeight w) x ↔
      G.IsFracDomination x ∧
        ∀ x' : V → ℝ, G.IsFracDomination x' →
          ∑ v : V, reducedWeight w v * x v ≤ ∑ v : V, reducedWeight w v * x' v := by
  have hred : ∀ v, 0 < reducedWeight w v := fun v ↦ lt_of_lt_of_le zero_lt_one
    (one_le_reducedWeight_of_nonneg hw v)
  refine ⟨fun hxOpt ↦ ?_, fun ⟨hxFrac, hmin⟩ ↦ ?_⟩
  · have hxFeas := hxOpt.isIneqPrimalFeasible
    obtain ⟨hfrac, hle⟩ := exists_truncation_of_isIneqPrimalFeasible hxFeas
    have hx'Feas : LinearProgramming.IsIneqPrimalFeasible (closedAdjMatrix G) (fun _ ↦ 1)
        (fun v ↦ min (x v) 1) :=
      ((isFracDomination_iff_isIneqPrimalFeasible G _).mp hfrac).1
    have hopt_le : ∑ v : V, reducedWeight w v * x v ≤
        ∑ v : V, reducedWeight w v * min (x v) 1 :=
      hxOpt.le_dotProduct hx'Feas
    have hdiff_zero : ∑ v : V, reducedWeight w v * (x v - min (x v) 1) = 0 := by
      have hnonneg : 0 ≤ ∑ v : V, reducedWeight w v * (x v - min (x v) 1) :=
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (hred v).le (sub_nonneg.mpr (hle v))
      have hnonpos : ∑ v : V, reducedWeight w v * (x v - min (x v) 1) ≤ 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        linarith
      exact le_antisymm hnonpos hnonneg
    have hterm_zero : ∀ v ∈ (Finset.univ : Finset V),
        reducedWeight w v * (x v - min (x v) 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
        mul_nonneg (hred v).le (sub_nonneg.mpr (hle v))).mp hdiff_zero
    have hx_le_one : ∀ v : V, x v ≤ 1 := fun v ↦ by
      have h0 : x v - min (x v) 1 = 0 :=
        (mul_eq_zero.mp (hterm_zero v (Finset.mem_univ v))).resolve_left (hred v).ne'
      have hmin_eq : min (x v) 1 = x v := (sub_eq_zero.mp h0).symm
      exact hmin_eq ▸ min_le_right (x v) 1
    have hxFrac : G.IsFracDomination x :=
      (isFracDomination_iff_isIneqPrimalFeasible G x).mpr ⟨hxFeas, hx_le_one⟩
    refine ⟨hxFrac, fun x' hx' ↦ ?_⟩
    exact hxOpt.le_dotProduct ((isFracDomination_iff_isIneqPrimalFeasible G x').mp hx').1
  · refine ⟨((isFracDomination_iff_isIneqPrimalFeasible G x).mp hxFrac).1, fun x' hx' ↦ ?_⟩
    obtain ⟨hfrac', hle'⟩ := exists_truncation_of_isIneqPrimalFeasible hx'
    calc
      reducedWeight w ⬝ᵥ x ≤ ∑ v : V, reducedWeight w v * min (x' v) 1 := hmin _ hfrac'
      _ ≤ reducedWeight w ⬝ᵥ x' :=
        Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hle' v) (hred v).le

/-- Attainment of the LP relaxation optimum via strong LP duality: whenever `∀ v, 0 ≤ w v`, there
exists a fractional dominating function `x'` that is inequality-form LP primal optimal and achieves
`ilpObjective w x' = lpRelaxationOpt G w`. -/
theorem exists_isFracDomination_isIneqPrimalOptimal_lpRelaxationOpt (G : SimpleGraph V)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ x' : V → ℝ, G.IsFracDomination x' ∧
      LinearProgramming.IsIneqPrimalOptimal (closedAdjMatrix G) (fun _ ↦ 1) (reducedWeight w) x' ∧
      ilpObjective w x' = lpRelaxationOpt G w := by
  have h1 : ∀ v, 1 ≤ reducedWeight w v := one_le_reducedWeight_of_nonneg hw
  have hP : ∃ x : V → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (closedAdjMatrix G) (fun _ ↦ 1) x :=
    ⟨fun _ ↦ 1, ((isFracDomination_iff_isIneqPrimalFeasible G _).mp G.isFracDomination_one).1⟩
  have hD : ∃ y : V → ℝ,
      LinearProgramming.IsIneqDualFeasible (closedAdjMatrix G) (reducedWeight w) y := by
    refine ⟨0, LinearProgramming.isIneqDualFeasible_iff.mpr ⟨fun v ↦ ?_, fun _ ↦ le_rfl⟩⟩
    rw [closedAdjMatrix_transpose, closedAdjMatrix_mulVec, closedNeighborSum_zero]
    exact zero_le_one.trans (h1 v)
  obtain ⟨x', _, hxOpt, _, _⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hxFrac : G.IsFracDomination x' :=
    ((isIneqPrimalOptimal_reducedWeight_iff G hw).mp hxOpt).1
  have hEq : ilpObjective w x' = lpRelaxationOpt G w := by
    rw [ilpObjective_eq_dotProduct, hxOpt.dotProduct_eq_sInf,
      ← lpRelaxationOpt_eq_sInf_isIneqPrimalFeasible G hw]
  exact ⟨x', hxFrac, hxOpt, hEq⟩

/-- The LP relaxation optimum never exceeds the integral reduced-weight domination number:
$z' \le \gamma_{w'}(G)$. -/
theorem lpRelaxationOpt_le_weightedDominationNumber_reducedWeight (G : SimpleGraph V)
    (w : V → ℝ) :
    lpRelaxationOpt G w ≤ G.weightedDominationNumber (reducedWeight w) := by
  classical
  obtain ⟨D, hD, hEq⟩ :=
    G.exists_isDominatingSet_weight_eq_weightedDominationNumber (reducedWeight w)
  let x : V → ℝ := fun v ↦ if v ∈ D then 1 else 0
  have hxFrac : G.IsFracDomination x := (G.isFracDomination_indicator_iff D).mpr hD
  have hobj : ∑ v : V, reducedWeight w v * x v = G.weightedDominationNumber (reducedWeight w) := by
    rw [← ilpObjective_eq_sum_reducedWeight, ilpObjective_indicator, hEq]
  exact hobj ▸ lpRelaxationOpt_le_of_isFracDomination hxFrac

/-- Under nonnegative vertex weights, the unweighted fractional domination number bounds the LP
relaxation optimum from below: $\gamma_f(G) \le z'$. -/
theorem fracDominationNumber_le_lpRelaxationOpt (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    G.fracDominationNumber ≤ lpRelaxationOpt G w := by
  refine le_lpRelaxationOpt_of_forall fun x hx ↦ ?_
  calc
    G.fracDominationNumber ≤ ∑ v : V, x v := G.fracDominationNumber_le_of_isFracDomination hx
    _ ≤ ∑ v : V, reducedWeight w v * x v := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      simpa using mul_le_mul_of_nonneg_right (one_le_reducedWeight_of_nonneg hw v) (hx.nonneg v)

/-- Integer ceiling lower bound from fractional domination:
$\lceil \gamma_f(G) \rceil \le \gamma(G)$ in `ℤ`. -/
theorem ceil_fracDominationNumber_le_dominationNumber (G : SimpleGraph V) :
    ⌈G.fracDominationNumber⌉ ≤ (G.dominationNumber : ℤ) :=
  Int.ceil_le.mpr (by simpa using G.fracDominationNumber_le_dominationNumber)

/-- Natural-number ceiling lower bound from fractional domination:
$\lceil \gamma_f(G) \rceil_+ \le \gamma(G)$ in `ℕ`. -/
theorem natCeil_fracDominationNumber_le_dominationNumber (G : SimpleGraph V) :
    ⌈G.fracDominationNumber⌉₊ ≤ G.dominationNumber :=
  Nat.ceil_le.mpr G.fracDominationNumber_le_dominationNumber

/-- Under strictly positive vertex weights on a graph with at least one edge, the floor of the
LP relaxation optimum bounds the domination number from below: $\lfloor z' \rfloor \le \gamma(G)$.
-/
theorem floor_lpRelaxationOpt_le_dominationNumber {G : SimpleGraph V}
    (hadj : ∃ u v : V, G.Adj u v) {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    ⌊lpRelaxationOpt G w⌋ ≤ (G.dominationNumber : ℤ) := by
  have : Nonempty V := let ⟨u, _, _⟩ := hadj; ⟨u⟩
  obtain ⟨D, hD, hcard, hmin⟩ :=
    G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
  have hlt_card : G.dominationNumber < Fintype.card V :=
    exists_adj_imp_dominationNumber_lt_card hadj
  have hne_univ : D ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ] at hcard; exact lt_irrefl _ (hcard ▸ hlt_card)
  have htot : 0 < univWeight w := univWeight_pos_of_pos hw
  have hfrac_lt : G.minCardWeightedDominationNumber w / univWeight w < 1 :=
    (div_lt_one htot).mpr (hmin ▸ subsetWeight_lt_univWeight_of_ne_univ hw hne_univ)
  have hlt_lp : lpRelaxationOpt G w < ((G.dominationNumber : ℤ) + 1 : ℝ) := by
    calc
      lpRelaxationOpt G w ≤ G.weightedDominationNumber (reducedWeight w) :=
        lpRelaxationOpt_le_weightedDominationNumber_reducedWeight G w
      _ = (G.dominationNumber : ℝ) + G.minCardWeightedDominationNumber w / univWeight w :=
        weightedDominationNumber_reducedWeight G hw
      _ < ((G.dominationNumber : ℤ) + 1 : ℝ) := by push_cast; linarith
  have hfloor_lt : ⌊lpRelaxationOpt G w⌋ < (G.dominationNumber : ℤ) + 1 :=
    Int.floor_lt.mpr (by exact_mod_cast hlt_lp)
  omega

/-- Generic LP relaxation lower bound on $\gamma_w^*(G)$: whenever `(G.dominationNumber : ℝ) ≤ U`,
$W(V)(z' - U) \le \gamma_w^*(G)$. -/
theorem univWeight_mul_lpRelaxationOpt_sub_le_minCardWeightedDominationNumber [Nonempty V]
    (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v) {U : ℝ}
    (hU : (G.dominationNumber : ℝ) ≤ U) :
    univWeight w * (lpRelaxationOpt G w - U) ≤ G.minCardWeightedDominationNumber w := by
  have htot : 0 ≤ univWeight w := (univWeight_pos_of_pos hw).le
  have hsub : lpRelaxationOpt G w - U ≤
      G.weightedDominationNumber (reducedWeight w) - (G.dominationNumber : ℝ) := by
    linarith [lpRelaxationOpt_le_weightedDominationNumber_reducedWeight G w, hU]
  calc
    univWeight w * (lpRelaxationOpt G w - U) ≤
        univWeight w * (G.weightedDominationNumber (reducedWeight w) - (G.dominationNumber : ℝ)) :=
      mul_le_mul_of_nonneg_left hsub htot
    _ = G.minCardWeightedDominationNumber w :=
      (minCardWeightedDominationNumber_eq_univWeight_mul G hw).symm

/-- The positive support `{v | 0 < x' v}` of any fractional dominating function is a dominating set
of `G`. -/
theorem isDominatingSet_support_of_isFracDomination {G : SimpleGraph V} {x' : V → ℝ}
    (hx' : G.IsFracDomination x') :
    G.IsDominatingSet {v : V | 0 < x' v} := by
  intro u hu
  have hu0 : x' u = 0 := le_antisymm (not_lt.mp hu) (hx'.nonneg u)
  have hsum : 1 ≤ G.closedNeighborSum x' u := hx'.one_le_closedNeighborSum u
  have hex : ∃ v ∈ G.closedNeighborSet u, 0 < x' v := by
    by_contra! hnonpos
    have hle : G.closedNeighborSum x' u ≤ 0 := by
      rw [closedNeighborSum_def]
      exact Finset.sum_nonpos fun v hv ↦ hnonpos v ((Set.Finite.mem_toFinset _).mp hv)
    linarith
  obtain ⟨v, hv, hvpos⟩ := hex
  have hv_ne : v ≠ u := fun heq ↦ by subst heq; linarith [hu0, hvpos]
  rw [mem_closedNeighborSet] at hv
  exact ⟨v, hvpos, hv.resolve_left hv_ne⟩

/-- For any fractional dominating function `x'`, the sum $\sum_{v \in V} \lceil x'_v \rceil$
equals the cardinality of its positive support. -/
theorem sum_ceil_eq_ncard_support_of_isFracDomination {G : SimpleGraph V} {x' : V → ℝ}
    (hx' : G.IsFracDomination x') :
    ∑ v : V, (⌈x' v⌉ : ℝ) = ({v : V | 0 < x' v}.ncard : ℝ) := by
  classical
  let S : Finset V := (Set.toFinite {v : V | 0 < x' v}).toFinset
  have hS_ncard : S.card = {v : V | 0 < x' v}.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hterm : ∀ v : V, (⌈x' v⌉ : ℝ) = if v ∈ S then 1 else 0 := by
    intro v
    by_cases hv : 0 < x' v
    · have hm : v ∈ S := (Set.Finite.mem_toFinset _).mpr hv
      have hceil : ⌈x' v⌉ = 1 :=
        Int.ceil_eq_iff.mpr ⟨by norm_num; exact hv, by exact_mod_cast hx'.le_one v⟩
      rw [hceil, ite_eq_left_iff.mpr fun h ↦ absurd hm h]; norm_num
    · have h0 : x' v = 0 := le_antisymm (not_lt.mp hv) (hx'.nonneg v)
      have hm : v ∉ S := fun h ↦ hv ((Set.Finite.mem_toFinset _).mp h)
      rw [h0, Int.ceil_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hm]; norm_num
  calc
    ∑ v : V, (⌈x' v⌉ : ℝ) = ∑ v : V, if v ∈ S then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun v _ ↦ hterm v
    _ = ∑ _v ∈ S, (1 : ℝ) := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
    _ = ({v : V | 0 < x' v}.ncard : ℝ) := by simp [hS_ncard]

/-- For any fractional dominating function `x'`, $\gamma(G) \le \sum_{v \in V} \lceil x'_v \rceil$.
-/
theorem dominationNumber_le_sum_ceil_of_isFracDomination {G : SimpleGraph V} {x' : V → ℝ}
    (hx' : G.IsFracDomination x') :
    (G.dominationNumber : ℝ) ≤ ∑ v : V, (⌈x' v⌉ : ℝ) := by
  let S : Finset V := (Set.toFinite {v : V | 0 < x' v}).toFinset
  have hdom : G.IsDominatingSet (S : Set V) := by
    rw [Set.Finite.coe_toFinset]
    exact isDominatingSet_support_of_isFracDomination hx'
  have hncard : S.card = {v : V | 0 < x' v}.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hle : (G.dominationNumber : ℝ) ≤ ({v : V | 0 < x' v}.ncard : ℝ) := by
    exact_mod_cast (G.dominationNumber_le_of_isDominatingSet hdom).trans_eq hncard
  exact hle.trans_eq (sum_ceil_eq_ncard_support_of_isFracDomination hx').symm

/-- Explicit ceiling-rounding lower bound for $\gamma_w^*(G)$:
$W(V)\bigl(z' - \sum_{v \in V} \lceil x'_v \rceil\bigr) \le \gamma_w^*(G)$ for every fractional
dominating function `x'`. -/
theorem univWeight_mul_lpRelaxationOpt_sub_sum_ceil_le_minCardWeightedDominationNumber
    [Nonempty V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ v, 0 < w v) {x' : V → ℝ}
    (hx' : G.IsFracDomination x') :
    univWeight w * (lpRelaxationOpt G w - ∑ v : V, (⌈x' v⌉ : ℝ)) ≤
      G.minCardWeightedDominationNumber w :=
  univWeight_mul_lpRelaxationOpt_sub_le_minCardWeightedDominationNumber G hw
    (dominationNumber_le_sum_ceil_of_isFracDomination hx')

/-- Existence of an LP-relaxation optimal solution `x'` together with the ceiling upper bound on
$\gamma(G)$ and the resulting lower bound on $\gamma_w^*(G)$. -/
theorem exists_lpRelaxationOpt_ceil_lower_bound [Nonempty V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 < w v) :
    ∃ x' : V → ℝ, G.IsFracDomination x' ∧
      LinearProgramming.IsIneqPrimalOptimal (closedAdjMatrix G) (fun _ ↦ 1) (reducedWeight w) x' ∧
      ilpObjective w x' = lpRelaxationOpt G w ∧
      (G.dominationNumber : ℝ) ≤ ∑ v : V, (⌈x' v⌉ : ℝ) ∧
      univWeight w * (lpRelaxationOpt G w - ∑ v : V, (⌈x' v⌉ : ℝ)) ≤
        G.minCardWeightedDominationNumber w := by
  obtain ⟨x', hxFrac, hxOpt, hobj⟩ :=
    exists_isFracDomination_isIneqPrimalOptimal_lpRelaxationOpt G fun v ↦ (hw v).le
  exact ⟨x', hxFrac, hxOpt, hobj, dominationNumber_le_sum_ceil_of_isFracDomination hxFrac,
    univWeight_mul_lpRelaxationOpt_sub_sum_ceil_le_minCardWeightedDominationNumber G hw hxFrac⟩

end LPRelaxation

/-! ### 6. Concrete Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive witness for `IsDomILPFeasible` on any nontrivial vertex type: the constant vector `1`
is ILP-feasible and has total sum at least `2`. -/
theorem exists_isDomILPFeasible_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    ∃ x : V → ℝ, 2 ≤ ∑ v : V, x v ∧ IsDomILPFeasible G x := by
  refine ⟨fun _ ↦ 1, ?_, isDomILPFeasible_one G⟩
  simpa using (show (2 : ℝ) ≤ (Fintype.card V : ℝ) from by exact_mod_cast Fintype.one_lt_card)

/-- Negative witness for `IsDomILPFeasible` on any nontrivial vertex type: the zero vector fails
closed-neighborhood domination. -/
theorem exists_not_isDomILPFeasible_nontrivial {V : Type*} [Fintype V] [Nontrivial V]
    (G : SimpleGraph V) :
    ∃ x : V → ℝ, ¬ IsDomILPFeasible G x := by
  refine ⟨0, fun h ↦ ?_⟩
  obtain ⟨v, _, _⟩ := exists_pair_ne V
  have hv := h.one_le_closedNeighborSum v
  simp [closedNeighborSum_zero] at hv
  norm_num at hv

private lemma isDominatingSet_path3_one :
    (pathGraph 3).IsDominatingSet (({1} : Finset (Fin 3)) : Set (Fin 3)) := by
  intro u hu
  fin_cases u
  · exact ⟨1, by simp, by decide⟩
  · exact absurd (by simp) hu
  · exact ⟨1, by simp, by decide⟩

private lemma dominationNumber_path3 : (pathGraph 3).dominationNumber = 1 :=
  le_antisymm ((pathGraph 3).dominationNumber_le_of_isDominatingSet isDominatingSet_path3_one)
    (pathGraph 3).one_le_dominationNumber_of_nonempty

private lemma unique_minDom_path3 (D : Finset (Fin 3))
    (hD : (pathGraph 3).IsDominatingSet (D : Set (Fin 3))) (hc : D.card = 1) : D = {1} := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
  fin_cases v
  · exfalso; obtain ⟨w, hw, hadj⟩ := hD 2 (by simp)
    obtain rfl : w = 0 := Finset.mem_singleton.mp hw; revert hadj; decide
  · rfl
  · exfalso; obtain ⟨w, hw, hadj⟩ := hD 0 (by simp)
    obtain rfl : w = 2 := Finset.mem_singleton.mp hw; revert hadj; decide

/-- Concrete ILP-reduction evaluation on the 3-vertex path $P_3$ (`pathGraph 3`) with asymmetric
positive weights $w = (1, 20, 1)$:
- unconstrained weighted domination chooses `{0, 2}` with $\gamma_w(P_3) = 2$, whereas
  $\gamma_w^*(P_3) = 20$ at the unique minimum-cardinality dominating set `{1}`;
- reduced weights $w' = (23/22, 21/11, 23/22)$ shift the optimal dominating set to `{1}`, giving
  $\gamma_{w'}(P_3) = 21/11 = 1 + 20/22$;
- the LP relaxation attains $z' = 21/11$ at $x' = (0, 1, 0)$ (certified by dual vector
  $y = (21/22, 0, 21/22)$), with $\lfloor z' \rfloor = 1 \le \gamma(P_3)$ and exact lower bound
  $w_G(z' - \sum \lceil x'_i \rceil) = 20 = \gamma_w^*(P_3)$. -/
theorem ilpReduction_witness_pathGraph_three :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let w : Fin 3 → ℝ := ![1, 20, 1]
    let x' : Fin 3 → ℝ := ![0, 1, 0]
    (∀ v, 0 < w v) ∧
      (∀ v, reducedWeight w v ∈ Set.Ioo (1 : ℝ) 2) ∧
      (∀ v, scaledUnitIntervalWeight w v ∈ Set.Ioo (0 : ℝ) 1) ∧
      G.weightedDominationNumber w = 2 ∧
      G.minCardWeightedDominationNumber w = 20 ∧
      G.weightedDominationNumber (reducedWeight w) = 21 / 11 ∧
      lpRelaxationOpt G w = 21 / 11 ∧
      G.IsFracDomination x' ∧
      ilpObjective w x' = lpRelaxationOpt G w ∧
      ⌊lpRelaxationOpt G w⌋ ≤ (G.dominationNumber : ℤ) ∧
      univWeight w * (lpRelaxationOpt G w - ∑ v : Fin 3, (⌈x' v⌉ : ℝ)) =
        G.minCardWeightedDominationNumber w := by
  dsimp only
  let G : SimpleGraph (Fin 3) := pathGraph 3
  let w : Fin 3 → ℝ := ![1, 20, 1]
  let x' : Fin 3 → ℝ := ![0, 1, 0]
  have hwpos : ∀ v : Fin 3, 0 < w v := fun v ↦ by fin_cases v <;> norm_num [w]
  have htot : univWeight w = 22 := by
    rw [univWeight_def, Fin.sum_univ_three]; norm_num [w]
  have hmcd : G.minCardWeightedDominationNumber w = 20 := by
    obtain ⟨D, hD, hc, hEq⟩ :=
      G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
    rw [dominationNumber_path3] at hc
    rw [← hEq, unique_minDom_path3 D hD hc, subsetWeight_singleton]; norm_num [w]
  have hdom02 : G.IsDominatingSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u hu; fin_cases u
    · exact absurd (by simp) hu
    · exact ⟨0, by simp, by decide⟩
    · exact absurd (by simp) hu
  have hwd : G.weightedDominationNumber w = 2 := by
    refine le_antisymm ?_ ?_
    · refine (G.weightedDominationNumber_le_of_isDominatingSet hdom02 w).trans_eq ?_
      rw [subsetWeight_insert _ (by decide), subsetWeight_singleton]; norm_num [w]
    · refine le_weightedDominationNumber_of_forall fun D hD ↦ ?_
      by_cases h1 : (1 : Fin 3) ∈ D
      · calc
          (2 : ℝ) ≤ 20 := by norm_num
          _ = subsetWeight w {1} := by rw [subsetWeight_singleton]; norm_num [w]
          _ ≤ subsetWeight w D :=
            subsetWeight_mono (fun v ↦ (hwpos v).le) (Finset.singleton_subset_iff.mpr h1)
      · have h0 : (0 : Fin 3) ∈ D := by
          by_contra h0; obtain ⟨u, hu, hadj⟩ := hD 0 h0
          fin_cases u
          · exact h0 hu
          · exact h1 hu
          · revert hadj; decide
        have h2 : (2 : Fin 3) ∈ D := by
          by_contra h2; obtain ⟨u, hu, hadj⟩ := hD 2 h2
          fin_cases u
          · revert hadj; decide
          · exact h1 hu
          · exact h2 hu
        have hsub : ({0, 2} : Finset (Fin 3)) ⊆ D := fun u hu ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl <;> assumption
        calc
          (2 : ℝ) = subsetWeight w {0, 2} := by
            rw [subsetWeight_insert _ (by decide), subsetWeight_singleton]; norm_num [w]
          _ ≤ subsetWeight w D := subsetWeight_mono (fun v ↦ (hwpos v).le) hsub
  have hw_red : G.weightedDominationNumber (reducedWeight w) = 21 / 11 := by
    rw [weightedDominationNumber_reducedWeight G hwpos, dominationNumber_path3, hmcd, htot]
    norm_num
  have hx'eq : x' = fun v ↦ if v ∈ ({1} : Finset (Fin 3)) then (1 : ℝ) else 0 := by
    ext v; fin_cases v <;> simp [x']
  have hx'Frac : G.IsFracDomination x' :=
    hx'eq ▸ (G.isFracDomination_indicator_iff {1}).mpr isDominatingSet_path3_one
  have hobj_x' : ilpObjective w x' = 21 / 11 := by
    rw [ilpObjective_eq_sum_reducedWeight, Fin.sum_univ_three]
    norm_num [reducedWeight_def, htot, x', w]
  let y : Fin 3 → ℝ := ![21 / 22, 0, 21 / 22]
  have hyDual : LinearProgramming.IsIneqDualFeasible (closedAdjMatrix G) (reducedWeight w) y := by
    rw [LinearProgramming.isIneqDualFeasible_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [y]⟩
    rw [closedAdjMatrix_transpose, closedAdjMatrix_mulVec,
      closedNeighborSum_eq_sum_closedNeighborFinset]
    fin_cases j
    · change ∑ u ∈ G.closedNeighborFinset 0, y u ≤ reducedWeight w 0
      have h0 : G.closedNeighborFinset 0 = {0, 1} := by
        ext u; simp only [mem_closedNeighborFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases u <;> decide
      rw [h0, Finset.sum_pair (by decide)]; norm_num [reducedWeight_def, htot, w, y]
    · change ∑ u ∈ G.closedNeighborFinset 1, y u ≤ reducedWeight w 1
      have h1 : G.closedNeighborFinset 1 = {0, 1, 2} := by
        ext u; simp only [mem_closedNeighborFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases u <;> decide
      rw [h1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [reducedWeight_def, htot, w, y]
    · change ∑ u ∈ G.closedNeighborFinset 2, y u ≤ reducedWeight w 2
      have h2 : G.closedNeighborFinset 2 = {1, 2} := by
        ext u; simp only [mem_closedNeighborFinset, Finset.mem_insert, Finset.mem_singleton]
        fin_cases u <;> decide
      rw [h2, Finset.sum_pair (by decide)]; norm_num [reducedWeight_def, htot, w, y]
  have hlp : lpRelaxationOpt G w = 21 / 11 := by
    refine le_antisymm ?_ (le_lpRelaxationOpt_of_forall fun z hz ↦ ?_)
    · exact (lpRelaxationOpt_le_of_isFracDomination hx'Frac).trans_eq
        (by rwa [← ilpObjective_eq_sum_reducedWeight])
    · have hzP := ((isFracDomination_iff_isIneqPrimalFeasible G z).mp hz).1
      have hweak := LinearProgramming.ineq_weak_duality hzP hyDual
      have hby : (fun _ : Fin 3 ↦ (1 : ℝ)) ⬝ᵥ y = 21 / 11 := by
        rw [dotProduct, Fin.sum_univ_three]; norm_num [y]
      have hcz : reducedWeight w ⬝ᵥ z = ∑ v : Fin 3, reducedWeight w v * z v := rfl
      linarith
  have hceil : ∑ v : Fin 3, (⌈x' v⌉ : ℝ) = 1 := by rw [Fin.sum_univ_three]; norm_num [x']
  refine ⟨hwpos, fun v ↦ reducedWeight_mem_Ioo_one_two hwpos v,
    fun v ↦ scaledUnitIntervalWeight_mem_Ioo hwpos v, hwd, hmcd, hw_red, hlp, hx'Frac,
    by rw [hobj_x', hlp], floor_lpRelaxationOpt_le_dominationNumber ⟨0, 1, by decide⟩ hwpos, ?_⟩
  rw [htot, hlp, hceil, hmcd]; norm_num

/-- Concrete ILP-reduction and LP-relaxation witness on the 5-cycle $C_5$ (`cycleGraph 5`) with
heterogeneous positive weights $w = (1, 1, 1, 1, 6)$ ($W(V) = 10$):
- $w'(v) \in (1, 2)$ and `scaledUnitIntervalWeight w v ∈ (0, 1)` for all $v \in V$;
- $\gamma_w(C_5) = \gamma_w^*(C_5) = 2$ (attained at `{1, 3}`) and $\gamma_{w'}(C_5) = 11/5$;
- strict separation across all three relaxation levels:
  $\gamma_f(C_5) = 5/3 < z' = 2 < \gamma_{w'}(C_5) = 11/5$,
  with optimal fractional primal $x' = (1/3, \dots, 1/3)$ and dual certificate
  $y = (7/10, 1/5, 1/5, 7/10, 1/5)$. -/
theorem ilpReduction_witness_cycleGraph_five :
    let G : SimpleGraph (Fin 5) := cycleGraph 5
    let w : Fin 5 → ℝ := ![1, 1, 1, 1, 6]
    let x' : Fin 5 → ℝ := fun _ ↦ 1 / 3
    (∀ v, 0 < w v) ∧
      (∀ v, reducedWeight w v ∈ Set.Ioo (1 : ℝ) 2) ∧
      (∀ v, scaledUnitIntervalWeight w v ∈ Set.Ioo (0 : ℝ) 1) ∧
      G.minCardWeightedDominationNumber w = 2 ∧
      G.weightedDominationNumber (reducedWeight w) = 11 / 5 ∧
      lpRelaxationOpt G w = 2 ∧
      G.fracDominationNumber < lpRelaxationOpt G w ∧
      lpRelaxationOpt G w < G.weightedDominationNumber (reducedWeight w) ∧
      G.IsFracDomination x' ∧
      ilpObjective w x' = lpRelaxationOpt G w ∧
      ⌊lpRelaxationOpt G w⌋ ≤ (G.dominationNumber : ℤ) ∧
      univWeight w * (lpRelaxationOpt G w - ∑ v : Fin 5, (⌈x' v⌉ : ℝ)) ≤
        G.minCardWeightedDominationNumber w := by
  dsimp only
  let G : SimpleGraph (Fin 5) := cycleGraph 5
  let w : Fin 5 → ℝ := ![1, 1, 1, 1, 6]
  let x' : Fin 5 → ℝ := fun _ ↦ 1 / 3
  have hwpos : ∀ v : Fin 5, 0 < w v := fun v ↦ by fin_cases v <;> norm_num [w]
  have htot : univWeight w = 10 := by rw [univWeight_def, Fin.sum_univ_five]; norm_num [w]
  have hdom13 : G.IsDominatingSet (({1, 3} : Finset (Fin 5)) : Set (Fin 5)) := by
    intro u hu; fin_cases u
    exacts [⟨1, by simp, by decide⟩, absurd (by simp) hu, ⟨1, by simp, by decide⟩,
      absurd (by simp) hu, ⟨3, by simp, by decide⟩]
  have hmin_ge : (2 : ℝ) ≤ G.minCardWeightedDominationNumber w := by
    obtain ⟨D, hD, hc, hEq⟩ :=
      G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
    rw [dominationNumber_cycleGraph_five] at hc; rw [← hEq]
    calc
      (2 : ℝ) = subsetWeight (fun _ ↦ (1 : ℝ)) D := by
        rw [subsetWeight_const, hc]; norm_num
      _ ≤ subsetWeight w D := Finset.sum_le_sum fun v _ ↦ by fin_cases v <;> norm_num [w]
  have hmcd : G.minCardWeightedDominationNumber w = 2 := by
    refine le_antisymm ?_ hmin_ge
    have hc13 : ({1, 3} : Finset (Fin 5)).card = G.dominationNumber := by
      rw [dominationNumber_cycleGraph_five]; rfl
    have hwt : subsetWeight w ({1, 3} : Finset (Fin 5)) = 2 := by
      rw [subsetWeight_insert _ (by decide), subsetWeight_singleton]; norm_num [w]
    exact (G.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq hdom13 hc13 w).trans_eq
      hwt
  have hw_red : G.weightedDominationNumber (reducedWeight w) = 11 / 5 := by
    rw [weightedDominationNumber_reducedWeight G hwpos, dominationNumber_cycleGraph_five, hmcd,
      htot]; norm_num
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 2)
  have hx'Frac : G.IsFracDomination x' := by
    refine ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, fun v ↦ ?_⟩
    rw [closedNeighborSum_const, ncard_closedNeighborSet_eq_degree_add_one, hreg v]; norm_num
  have hobj_x' : ilpObjective w x' = 2 := by
    rw [ilpObjective_eq_sum_reducedWeight, Fin.sum_univ_five]
    norm_num [reducedWeight_def, htot, w, x']
  let y : Fin 5 → ℝ := ![7 / 10, 1 / 5, 1 / 5, 7 / 10, 1 / 5]
  have hyDual : LinearProgramming.IsIneqDualFeasible (closedAdjMatrix G) (reducedWeight w) y := by
    rw [LinearProgramming.isIneqDualFeasible_iff]
    refine ⟨fun j ↦ ?_, fun i ↦ by fin_cases i <;> norm_num [y]⟩
    rw [closedAdjMatrix_transpose, closedAdjMatrix_mulVec,
      closedNeighborSum_eq_sum_closedNeighborFinset]
    have hchk (j a b c : Fin 5)
        (hmem : ∀ u, (u = j ∨ G.Adj j u) ↔ u = a ∨ u = b ∨ u = c)
        (ha : a ∉ ({b, c} : Finset (Fin 5))) (hb : b ≠ c)
        (hle : y a + (y b + y c) ≤ reducedWeight w j) :
        ∑ u ∈ G.closedNeighborFinset j, y u ≤ reducedWeight w j := by
      have hset : G.closedNeighborFinset j = {a, b, c} := by
        ext u; simp [mem_closedNeighborFinset, hmem u]
      rwa [hset, Finset.sum_insert ha, Finset.sum_pair hb]
    fin_cases j
    · exact hchk 0 4 0 1 (by intro u; fin_cases u <;> decide) (by decide) (by decide)
        (by norm_num [reducedWeight_def, htot, w, y])
    · exact hchk 1 0 1 2 (by intro u; fin_cases u <;> decide) (by decide) (by decide)
        (by norm_num [reducedWeight_def, htot, w, y])
    · exact hchk 2 1 2 3 (by intro u; fin_cases u <;> decide) (by decide) (by decide)
        (by norm_num [reducedWeight_def, htot, w, y])
    · exact hchk 3 2 3 4 (by intro u; fin_cases u <;> decide) (by decide) (by decide)
        (by norm_num [reducedWeight_def, htot, w, y])
    · exact hchk 4 3 4 0 (by intro u; fin_cases u <;> decide) (by decide) (by decide)
        (by norm_num [reducedWeight_def, htot, w, y])
  have hlp : lpRelaxationOpt G w = 2 := by
    refine le_antisymm ?_ (le_lpRelaxationOpt_of_forall fun z hz ↦ ?_)
    · exact (lpRelaxationOpt_le_of_isFracDomination hx'Frac).trans_eq
        (by rwa [← ilpObjective_eq_sum_reducedWeight])
    · have hzP := ((isFracDomination_iff_isIneqPrimalFeasible G z).mp hz).1
      have hweak := LinearProgramming.ineq_weak_duality hzP hyDual
      have hby : (fun _ : Fin 5 ↦ (1 : ℝ)) ⬝ᵥ y = 2 := by
        rw [dotProduct, Fin.sum_univ_five]; norm_num [y]
      have hcz : reducedWeight w ⬝ᵥ z = ∑ v : Fin 5, reducedWeight w v * z v := rfl
      linarith
  have hlt1 : G.fracDominationNumber < lpRelaxationOpt G w := by
    rw [fracDominationNumber_cycleGraph_five, hlp]; norm_num
  have hlt2 : lpRelaxationOpt G w < G.weightedDominationNumber (reducedWeight w) := by
    rw [hlp, hw_red]; norm_num
  exact ⟨hwpos, fun v ↦ reducedWeight_mem_Ioo_one_two hwpos v,
    fun v ↦ scaledUnitIntervalWeight_mem_Ioo hwpos v, hmcd, hw_red, hlp, hlt1, hlt2, hx'Frac,
    by rw [hobj_x', hlp], floor_lpRelaxationOpt_le_dominationNumber ⟨0, 1, by decide⟩ hwpos,
    univWeight_mul_lpRelaxationOpt_sub_sum_ceil_le_minCardWeightedDominationNumber G hwpos hx'Frac⟩

/-- Sharpness counterexample showing why the edge-nonemptiness assumption `∃ u v, G.Adj u v` cannot
be omitted in `floor_lpRelaxationOpt_le_dominationNumber`: on $\overline{K_2}$ (`⊥ : SimpleGraph
(Fin 2)`) with unit weights, the unique fractional dominating function is `fun _ ↦ 1`, yielding
$z' = 3$ and $\lfloor z' \rfloor = 3 > 2 = \gamma(\overline{K_2})$. -/
theorem not_floor_lpRelaxationOpt_le_dominationNumber_bot_fin_two :
    let G : SimpleGraph (Fin 2) := ⊥
    let w : Fin 2 → ℝ := fun _ ↦ 1
    lpRelaxationOpt G w = 3 ∧
      G.dominationNumber = 2 ∧
      ¬ (⌊lpRelaxationOpt G w⌋ ≤ (G.dominationNumber : ℤ)) := by
  dsimp only
  let G : SimpleGraph (Fin 2) := ⊥
  let w : Fin 2 → ℝ := fun _ ↦ 1
  have htot : univWeight w = 2 := by simp [w]
  have hred : ∀ v : Fin 2, reducedWeight w v = 3 / 2 := fun v ↦ by
    rw [reducedWeight_def, htot]; norm_num [w]
  have hlp : lpRelaxationOpt G w = 3 := by
    refine le_antisymm ?_ ?_
    · have h1 := lpRelaxationOpt_le_of_isFracDomination (w := w) G.isFracDomination_one
      have hsum : ∑ v : Fin 2, reducedWeight w v * (1 : ℝ) = 3 := by simp_rw [hred]; norm_num
      exact h1.trans_eq hsum
    · refine le_lpRelaxationOpt_of_forall fun x hx ↦ ?_
      have hx1 : ∀ v : Fin 2, x v = 1 := (isFracDomination_bot_iff x).mp hx
      have hsum : ∑ v : Fin 2, reducedWeight w v * x v = 3 := by simp_rw [hred, hx1]; norm_num
      exact hsum.ge
  refine ⟨hlp, dominationNumber_bot_fin_two, ?_⟩
  rw [hlp, dominationNumber_bot_fin_two]; norm_num

end Witnesses

end Papers.arxiv_2203_00799
