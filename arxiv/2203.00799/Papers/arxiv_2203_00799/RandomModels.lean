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

public import PaperLib.Combinatorics.StructuralDecomposition.Split
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
public import Papers.arxiv_2203_00799.ILPReduction
public import Papers.arxiv_2203_00799.ProbabilisticBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.List.Sort

/-!
# Experimental Evaluation, Minimal Dominating Subsets, and Random Graph Models

Formalization of Section 4 (*Experimental evaluation*) of Lukas Dijkstra, Andrei Gagarin, and
Vadim Zverovich, *"Weighted domination models and randomized heuristics"* (`arXiv:2203.00799v2`),
under standard Lean axioms.

## Main declarations

- **Minimal dominating subset heuristic** (using `Papers.arxiv_2203_00799.IsMinimalDominatingSet`):
  `Papers.arxiv_2203_00799.alg2Order`,
  `Papers.arxiv_2203_00799.alg2MinimalDomSubset`,
  `Papers.arxiv_2203_00799.alg2Complete`,
  `Papers.arxiv_2203_00799.isMinimalDominatingSet_alg2MinimalDomSubset`,
  `Papers.arxiv_2203_00799.isMinimalDominatingSet_alg2Complete`,
  `Papers.arxiv_2203_00799.integral_alg2MinimalDomSubset_domAlteration_alg1ProbUniform`,
  `Papers.arxiv_2203_00799.integral_alg2MinimalDomSubset_domAlteration_alg1ProbNonUniform`,
  `Papers.arxiv_2203_00799.integral_alg2MinimalDomSubset_domAlteration_alg1ProbInverse`,
  `Papers.arxiv_2203_00799.alg2_witness_cycleGraph_four`.
- **Reduced-weight average and parameter comparison**:
  `Papers.arxiv_2203_00799.aveWeight_reducedWeight`,
  `Papers.arxiv_2203_00799.maxWeight_reducedWeight_div_aveWeight_lt_two`,
  `Papers.arxiv_2203_00799.maxWeight_reducedWeight_div_minWeight_lt_two`,
  `Papers.arxiv_2203_00799.nonUniform_admissible_reducedWeight`,
  `Papers.arxiv_2203_00799.weightedDominationNumber_nonUniform_reducedWeight`,
  `Papers.arxiv_2203_00799.weightedDominationNumber_inverse_reducedWeight`.
- **Erdős–Rényi random graph model `G(Fin n, p)` and experimental weights**:
  `Papers.arxiv_2203_00799.hasLaw_degree_erdosRenyi`,
  `Papers.arxiv_2203_00799.integral_degree_erdosRenyi`,
  `Papers.arxiv_2203_00799.integral_edgeSet_ncard_erdosRenyi`,
  `Papers.arxiv_2203_00799.tendsto_erdosRenyi_one_le_minDegree`,
  `Papers.arxiv_2203_00799.tendsto_erdosRenyi_one_le_minDegree_const`,
  `Papers.arxiv_2203_00799.IsExpWeight`,
  `Papers.arxiv_2203_00799.maxWeight_div_minWeight_le_of_mem_Icc_101_200`,
  `Papers.arxiv_2203_00799.weightedDominationNumber_nonUniform_of_isExpWeight`,
  `Papers.arxiv_2203_00799.weightedDominationNumber_inverse_of_isExpWeight`,
  `Papers.arxiv_2203_00799.erdosRenyi_experimental_params`.
- **Random sun graph model**:
  `Papers.arxiv_2203_00799.sunCliqueCard`,
  `Papers.arxiv_2203_00799.SunVertex`,
  `Papers.arxiv_2203_00799.SunCrossEdges`,
  `Papers.arxiv_2203_00799.sunGraph`,
  `Papers.arxiv_2203_00799.sunGraph_isSplit`,
  `Papers.arxiv_2203_00799.sunGraph_minDegree_eq`,
  `Papers.arxiv_2203_00799.sunGraph_card_edgeFinset`,
  `Papers.arxiv_2203_00799.sunGraphMeasure`,
  `Papers.arxiv_2203_00799.isProbabilityMeasure_sunGraphMeasure`,
  `Papers.arxiv_2203_00799.sunGraphMeasure_singleton`,
  `Papers.arxiv_2203_00799.sunGraphMeasure_real_isSplit`,
  `Papers.arxiv_2203_00799.sunGraphMeasure_real_card_edgeSet`,
  `Papers.arxiv_2203_00799.sunGraphMeasure_real_minDegree`,
  `Papers.arxiv_2203_00799.sunGraph_experimental_orders`,
  `Papers.arxiv_2203_00799.sunGraph_witness_three`,
  `Papers.arxiv_2203_00799.sunGraph_witness_four`.

## Source correspondence

Corresponds to `DGZ_weighted_dom_arxiv_v2.tex`, Section 4
(*Experimental evaluation*, lines 681–1537):
- Algorithm 2 (*Minimal Dominating Subset*, lines 698–716): `alg2Order`, `alg2MinimalDomSubset`,
  `alg2Complete`, `isMinimalDominatingSet_alg2MinimalDomSubset`,
  `isMinimalDominatingSet_alg2Complete`, `integral_alg2MinimalDomSubset_domAlteration_alg1Prob*`,
  and `alg2_witness_cycleGraph_four`.
- Reduced-weight parameter comparison (line 723): `aveWeight_reducedWeight`,
  `maxWeight_reducedWeight_div_aveWeight_lt_two`, `maxWeight_reducedWeight_div_minWeight_lt_two`,
  `nonUniform_admissible_reducedWeight`, `weightedDominationNumber_nonUniform_reducedWeight`,
  `weightedDominationNumber_inverse_reducedWeight`.
- Subsection 4.1 (*Erdős–Rényi random graph model*, lines 732–1150): `G(Fin n, p)`,
  `hasLaw_degree_erdosRenyi`, `integral_degree_erdosRenyi`,
  `integral_edgeSet_ncard_erdosRenyi`, `tendsto_erdosRenyi_one_le_minDegree`, `IsExpWeight`,
  admissibility on `[101, 200]`, and `erdosRenyi_experimental_params` ($p = 1/3$, $n = 100k$;
  $p = 1/10$, $n = 20000, 40000$).
- Subsection 4.2 (*Sun graphs*, lines 1155–1537): `sunCliqueCard`, `sunGraph`,
  `sunGraph_isSplit`, `sunGraph_minDegree_eq`, `sunGraph_card_edgeFinset`, `sunGraphMeasure`,
  `sunGraph_experimental_orders` ($\delta \in \{50, 100, 150, 200, 1250, 2500\}$), and witnesses
  `sunGraph_witness_three`, `sunGraph_witness_four`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2203_00799

/-! ### 1. Minimal Dominating Subset Heuristic (Algorithm 2) -/

section MinimalDominatingSubset

/-- Ordering of a vertex finset `D` in nondecreasing order of outer-neighbor cardinality
$|N_G(v) \setminus D|$, produced by stable merge sort on `D.sort (· ≤ ·)`. -/
def alg2Order {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) : List V :=
  (D.sort (· ≤ ·)).mergeSort
    fun u v ↦ decide ((G.neighborFinset u \ D).card ≤ (G.neighborFinset v \ D).card)

/-- Definitional expansion of `alg2Order`. -/
theorem alg2Order_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    alg2Order G D = (D.sort (· ≤ ·)).mergeSort
      fun u v ↦ decide ((G.neighborFinset u \ D).card ≤ (G.neighborFinset v \ D).card) :=
  rfl

/-- `alg2Order G D` is a permutation of `D.sort (· ≤ ·)`. -/
theorem alg2Order_perm {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    (alg2Order G D).Perm (D.sort (· ≤ ·)) :=
  List.mergeSort_perm _ _

/-- `alg2Order G D` has no duplicate vertices. -/
theorem nodup_alg2Order {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    (alg2Order G D).Nodup :=
  (alg2Order_perm G D).nodup_iff.mpr (D.sort_nodup _)

/-- Membership characterization for `alg2Order G D`. -/
@[simp, grind =]
theorem mem_alg2Order {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) (v : V) :
    v ∈ alg2Order G D ↔ v ∈ D :=
  (alg2Order_perm G D).mem_iff.trans (Finset.mem_sort _)

/-- `alg2Order G D` is pairwise sorted in nondecreasing order of outer-neighbor count
$|N_G(v) \setminus D|$. -/
theorem sorted_alg2Order {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    (alg2Order G D).Pairwise
      fun u v ↦ (G.neighborFinset u \ D).card ≤ (G.neighborFinset v \ D).card := by
  have hp := List.pairwise_mergeSort
    (le := fun u v : V ↦
      decide ((G.neighborFinset u \ D).card ≤ (G.neighborFinset v \ D).card))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (D.sort (· ≤ ·))
  exact hp.imp fun h ↦ by simpa only [decide_eq_true_eq] using h

/-- Inclusion-minimal dominating subset heuristic: sequentially prune vertices from `D` along
`alg2Order G D`, removing a vertex whenever its removal preserves domination. -/
def alg2MinimalDomSubset {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) : Finset V :=
  pruneAlongList G (alg2Order G D) D

/-- Definitional expansion of `alg2MinimalDomSubset`. -/
theorem alg2MinimalDomSubset_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    alg2MinimalDomSubset G D = pruneAlongList G (alg2Order G D) D :=
  rfl

/-- `alg2MinimalDomSubset G D` is always a subset of `D`. -/
theorem alg2MinimalDomSubset_subset {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Finset V) :
    alg2MinimalDomSubset G D ⊆ D :=
  pruneAlongList_subset G (alg2Order G D) D

/-- `alg2MinimalDomSubset G D` dominates `G` whenever `D` dominates `G`. -/
theorem isDominatingSet_alg2MinimalDomSubset {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    G.IsDominatingSet ((alg2MinimalDomSubset G D : Finset V) : Set V) :=
  isDominatingSet_pruneAlongList G (alg2Order G D) hD

/-- `alg2MinimalDomSubset G D` is an inclusion-minimal dominating set whenever `D` dominates `G`.
-/
theorem isMinimalDominatingSet_alg2MinimalDomSubset {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) :
    IsMinimalDominatingSet G ((alg2MinimalDomSubset G D : Finset V) : Set V) :=
  isMinimalDominatingSet_pruneAlongList G (alg2Order G D) hD fun _ hv ↦
    (mem_alg2Order G D _).mpr hv

/-- Under nonnegative vertex weights, `alg2MinimalDomSubset G D` never exceeds `D` in weight. -/
theorem subsetWeight_alg2MinimalDomSubset_le {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    SimpleGraph.subsetWeight w (alg2MinimalDomSubset G D) ≤ SimpleGraph.subsetWeight w D :=
  subsetWeight_pruneAlongList_le G (alg2Order G D) D hw

/-- Two-stage deterministic completion for the randomized heuristic: greedily extend an initial
subset `A` to a dominating set, then prune it along `alg2Order`. -/
noncomputable def alg2Complete {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  alg2MinimalDomSubset G (greedyExtendToDom G A)

/-- Definitional expansion of `alg2Complete`. -/
theorem alg2Complete_def {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) :
    alg2Complete G A = alg2MinimalDomSubset G (greedyExtendToDom G A) :=
  rfl

/-- `alg2Complete G A` is always a subset of `greedyExtendToDom G A`. -/
theorem alg2Complete_subset_greedyExtendToDom {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    alg2Complete G A ⊆ greedyExtendToDom G A :=
  alg2MinimalDomSubset_subset G (greedyExtendToDom G A)

/-- `alg2Complete G A` is always an inclusion-minimal dominating set of `G`. -/
theorem isMinimalDominatingSet_alg2Complete {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :
    IsMinimalDominatingSet G ((alg2Complete G A : Finset V) : Set V) :=
  isMinimalDominatingSet_alg2MinimalDomSubset G (isDominatingSet_greedyExtendToDom G A)

/-- Under nonnegative vertex weights, `alg2Complete G A` never exceeds `greedyExtendToDom G A` in
weight. -/
theorem subsetWeight_alg2Complete_le_greedyExtendToDom {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    SimpleGraph.subsetWeight w (alg2Complete G A) ≤
      SimpleGraph.subsetWeight w (greedyExtendToDom G A) :=
  subsetWeight_alg2MinimalDomSubset_le G (greedyExtendToDom G A) hw

private theorem integral_alg2MinimalDomSubset_domAlteration_le {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (p : V → unitInterval) :
    ∫ A : Set V, SimpleGraph.subsetWeight w
          (alg2MinimalDomSubset G (G.domAlteration (Set.toFinite A).toFinset))
        ∂(ProbabilityTheory.inhomogeneousSetMeasure p) ≤
      ∫ A : Set V, SimpleGraph.subsetWeight w (G.domAlteration (Set.toFinite A).toFinset)
        ∂(ProbabilityTheory.inhomogeneousSetMeasure p) :=
   integral_mono Integrable.of_finite (integrable_subsetWeight_domAlteration G w p)
    fun _ ↦ subsetWeight_alg2MinimalDomSubset_le G _ hw

/-- Expected weight bound after pruning `G.domAlteration` via `alg2MinimalDomSubset` under
`alg1ProbUniform`. -/
theorem integral_alg2MinimalDomSubset_domAlteration_alg1ProbUniform {V : Type*} [Fintype V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∫ A : Set V, SimpleGraph.subsetWeight w
          (alg2MinimalDomSubset G (G.domAlteration (Set.toFinite A).toFinset))
        ∂(ProbabilityTheory.inhomogeneousSetMeasure (alg1ProbUniform G hδ)) ≤
      (1 - (G.minDegree : ℝ) /
        (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * SimpleGraph.univWeight w :=
  (integral_alg2MinimalDomSubset_domAlteration_le G hw (alg1ProbUniform G hδ)).trans
    (integral_domAlteration_alg1ProbUniform G hδ w hw)

/-- Expected weight bound after pruning `G.domAlteration` via `alg2MinimalDomSubset` under
`alg1ProbNonUniform`. -/
theorem integral_alg2MinimalDomSubset_domAlteration_alg1ProbNonUniform {V : Type*} [Fintype V]
    [Nonempty V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 1 ≤ G.minDegree) (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hk : SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1)
    (hp : 1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
        ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
      SimpleGraph.minWeight w / SimpleGraph.maxWeight w) :
    let k := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
    ∫ A : Set V, SimpleGraph.subsetWeight w
          (alg2MinimalDomSubset G (G.domAlteration (Set.toFinite A).toFinset))
        ∂(ProbabilityTheory.inhomogeneousSetMeasure (alg1ProbNonUniform G hδ w hw hk hp)) ≤
      (1 - (G.minDegree : ℝ) * k ^ (1 / (G.minDegree : ℝ)) /
        ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
        k * SimpleGraph.univWeight w := by
  dsimp only
  obtain ⟨hexp, htail⟩ := integral_domAlteration_alg1ProbNonUniform G hδ w hw hk hp
  exact (integral_alg2MinimalDomSubset_domAlteration_le G (fun v ↦ (hw v).le) _).trans
    (hexp.trans htail)

/-- Expected weight bound after pruning `G.domAlteration` via `alg2MinimalDomSubset` under
`alg1ProbInverse`. -/
theorem integral_alg2MinimalDomSubset_domAlteration_alg1ProbInverse {V : Type*} [Fintype V]
    [Nonempty V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hδ : 1 ≤ G.minDegree) (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hz : SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1) :
    let z := SimpleGraph.maxWeight w / SimpleGraph.minWeight w
    ∫ A : Set V, SimpleGraph.subsetWeight w
          (alg2MinimalDomSubset G (G.domAlteration (Set.toFinite A).toFinset))
        ∂(ProbabilityTheory.inhomogeneousSetMeasure (alg1ProbInverse G hδ w hw hz)) ≤
      (1 - (G.minDegree : ℝ) * z ^ (1 / (G.minDegree : ℝ)) /
        ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
        z * SimpleGraph.univWeight w := by
  dsimp only
  obtain ⟨hexp, htail⟩ := integral_domAlteration_alg1ProbInverse G hδ w hw hz
  exact (integral_alg2MinimalDomSubset_domAlteration_le G (fun v ↦ (hw v).le) _).trans
    (hexp.trans htail)

/-- Concrete witness on `cycleGraph 4` with `D = {0, 1, 2}`: `alg2Order` genuinely reorders
`[0, 1, 2]` to `[1, 0, 2]` (placing vertex `1`, which has `0` outer neighbors, ahead of `0` and `2`,
which each have `1`), `alg2MinimalDomSubset` strictly prunes `D` to `{0, 2}`, and under weights
`![1, 10, 1, 5]` it attains a strictly smaller weight (`2 < 11`) than index-order pruning. -/
theorem alg2_witness_cycleGraph_four :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let D : Finset (Fin 4) := {0, 1, 2}
    let w : Fin 4 → ℝ := ![1, 10, 1, 5]
    D.sort (· ≤ ·) = [0, 1, 2] ∧
      alg2Order G D = [1, 0, 2] ∧
      alg2Order G D ≠ D.sort (· ≤ ·) ∧
      alg2MinimalDomSubset G D = ({0, 2} : Finset (Fin 4)) ∧
      alg2MinimalDomSubset G D ⊂ D ∧
      IsMinimalDominatingSet G ((alg2MinimalDomSubset G D : Finset (Fin 4)) : Set (Fin 4)) ∧
      minimalDomSubset G D = ({1, 2} : Finset (Fin 4)) ∧
      SimpleGraph.subsetWeight w (alg2MinimalDomSubset G D) = 2 ∧
      SimpleGraph.subsetWeight w (minimalDomSubset G D) = 11 := by
  dsimp only
  let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
  let D : Finset (Fin 4) := {0, 1, 2}
  let w : Fin 4 → ℝ := ![1, 10, 1, 5]
  have hD_toFinset : D = ([0, 1, 2] : List (Fin 4)).toFinset := by decide
  have hsort : D.sort (· ≤ ·) = [0, 1, 2] := by
    rw [hD_toFinset]
    exact (List.toFinset_sort (· ≤ ·) (by decide : ([0, 1, 2] : List (Fin 4)).Nodup)).mpr
      (by decide)
  have halg2Order : alg2Order G D = [1, 0, 2] := by
    let le : Fin 4 → Fin 4 → Bool :=
      fun u v ↦ decide ((G.neighborFinset u \ D).card ≤ (G.neighborFinset v \ D).card)
    have h01 : ¬ le 0 1 := by decide
    have h12 : le 1 2 := by decide
    have h02 : le 0 2 := by decide
    rw [alg2Order_def, hsort]
    change (([0, 1] ++ [2] : List (Fin 4))).mergeSort le = [1, 0, 2]
    rw [List.mergeSort_append ([0, 1] : List (Fin 4)) [2] (by simp) (by simp),
      List.mergeSort_pair, List.mergeSort_singleton, ite_eq_right h01,
      List.cons_merge_cons_pos _ _ _ h12, List.cons_merge_cons_pos _ _ _ h02, List.nil_merge]
  have hdomD : G.IsDominatingSet (D : Set (Fin 4)) := by
    intro v hv; fin_cases v
    exacts [absurd (by simp [D]) hv, absurd (by simp [D]) hv, absurd (by simp [D]) hv,
      ⟨0, by simp [D], by decide⟩]
  have hdom02 : G.IsDominatingSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro v hv; fin_cases v
    exacts [absurd (by simp) hv, ⟨0, by simp, by decide⟩, absurd (by simp) hv,
      ⟨2, by simp, by decide⟩]
  have hdom12 : G.IsDominatingSet (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
    intro v hv; fin_cases v
    exacts [⟨1, by simp, by decide⟩, absurd (by simp) hv, absurd (by simp) hv,
      ⟨2, by simp, by decide⟩]
  have hnotDom2 : ¬ G.IsDominatingSet (({2} : Finset (Fin 4)) : Set (Fin 4)) := fun h ↦ by
    obtain ⟨u, hu, hadj⟩ := h 0 (by simp); obtain rfl : u = 2 := by simpa using hu
    revert hadj; decide
  have hnotDom0 : ¬ G.IsDominatingSet (({0} : Finset (Fin 4)) : Set (Fin 4)) := fun h ↦ by
    obtain ⟨u, hu, hadj⟩ := h 2 (by simp); obtain rfl : u = 0 := by simpa using hu
    revert hadj; decide
  have hnotDom1 : ¬ G.IsDominatingSet (({1} : Finset (Fin 4)) : Set (Fin 4)) := fun h ↦ by
    obtain ⟨u, hu, hadj⟩ := h 3 (by simp); obtain rfl : u = 1 := by simpa using hu
    revert hadj; decide
  have halg2Sub : alg2MinimalDomSubset G D = ({0, 2} : Finset (Fin 4)) := by
    rw [alg2MinimalDomSubset_def, halg2Order, pruneAlongList_cons,
      ite_eq_left (by
        simpa [D, show D.erase 1 = ({0, 2} : Finset (Fin 4)) by decide] using hdom02),
      show D.erase 1 = ({0, 2} : Finset (Fin 4)) by decide, pruneAlongList_cons,
      ite_eq_right (by
        simpa [show ({0, 2} : Finset (Fin 4)).erase 0 = {2} by decide] using hnotDom2),
      pruneAlongList_cons,
      ite_eq_right (by
        simpa [show ({0, 2} : Finset (Fin 4)).erase 2 = {0} by decide] using hnotDom0),
      pruneAlongList_nil]
  have hminSub : minimalDomSubset G D = ({1, 2} : Finset (Fin 4)) := by
    rw [minimalDomSubset_def, hsort, pruneAlongList_cons,
      ite_eq_left (by
        simpa [D, show D.erase 0 = ({1, 2} : Finset (Fin 4)) by decide] using hdom12),
      show D.erase 0 = ({1, 2} : Finset (Fin 4)) by decide, pruneAlongList_cons,
      ite_eq_right (by
        simpa [show ({1, 2} : Finset (Fin 4)).erase 1 = {2} by decide] using hnotDom2),
      pruneAlongList_cons,
      ite_eq_right (by
        simpa [show ({1, 2} : Finset (Fin 4)).erase 2 = {1} by decide] using hnotDom1),
      pruneAlongList_nil]
  have hw_alg2 : SimpleGraph.subsetWeight w (alg2MinimalDomSubset G D) = 2 := by
    rw [halg2Sub, SimpleGraph.subsetWeight_insert _ (by decide), SimpleGraph.subsetWeight_singleton]
    norm_num [w]
  have hw_min : SimpleGraph.subsetWeight w (minimalDomSubset G D) = 11 := by
    rw [hminSub, SimpleGraph.subsetWeight_insert _ (by decide), SimpleGraph.subsetWeight_singleton]
    norm_num [w]
  refine ⟨hsort, halg2Order, by rw [halg2Order, hsort]; decide, halg2Sub,
    by rw [halg2Sub]; decide, isMinimalDominatingSet_alg2MinimalDomSubset G hdomD,
    hminSub, hw_alg2, hw_min⟩

end MinimalDominatingSubset

/-! ### 2. Reduced-Weight Average and Parameter Comparison -/

section ReducedWeightComparison

private lemma one_sub_rpow_le_half_of_one_le {δ : ℕ} (hδ : 1 ≤ δ) {k : ℝ} (hk : 1 ≤ k) :
    1 - (k / ((δ : ℝ) + 1)) ^ (1 / (δ : ℝ)) ≤ 1 / 2 := by
  have hpow : δ + 1 ≤ 2 ^ δ := by
    induction δ with
    | zero => omega
    | succ d ih =>
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
      · decide
      · have ih' := ih (by omega); rw [pow_succ]; omega
  have hd_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr hδ
  have hd1_pos : (0 : ℝ) < (δ : ℝ) + 1 := by positivity
  have hpow_r : (δ : ℝ) + 1 ≤ (2 : ℝ) ^ δ := by exact_mod_cast hpow
  have hbase : ((1 / 2 : ℝ) ^ δ) ≤ k / ((δ : ℝ) + 1) := by
    calc
      ((1 / 2 : ℝ) ^ δ) = 1 / (2 : ℝ) ^ δ := by rw [one_div, inv_pow, one_div]
      _ ≤ 1 / ((δ : ℝ) + 1) := one_div_le_one_div_of_le hd1_pos hpow_r
      _ ≤ k / ((δ : ℝ) + 1) := div_le_div_of_nonneg_right hk hd1_pos.le
  have hrpow : (1 / 2 : ℝ) ≤ (k / ((δ : ℝ) + 1)) ^ (1 / (δ : ℝ)) := by
    have hle := Real.rpow_le_rpow (by positivity) hbase (by positivity : (0 : ℝ) ≤ 1 / (δ : ℝ))
    have hlhs : ((1 / 2 : ℝ) ^ δ) ^ (1 / (δ : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) δ, ← Real.rpow_mul (by norm_num)]
      rw [mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    exact hlhs ▸ hle
  linarith

private lemma nontrivial_of_one_le_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) : Nontrivial V :=
  not_subsingleton_iff_nontrivial.mp fun h ↦ by
    have hz : G.minDegree = 0 := G.minDegree_of_subsingleton; omega

/-- Average vertex weight of the ILP reduced weights $w'(v) = 1 + w(v) / W(V)$:
$w'_{\mathrm{ave}} = 1 + 1 / |V|$ whenever $V$ is nonempty and all vertex weights are positive. -/
theorem aveWeight_reducedWeight {V : Type*} [Fintype V] [Nonempty V] {w : V → ℝ}
    (hw : ∀ v, 0 < w v) :
    SimpleGraph.aveWeight (reducedWeight w) = 1 + 1 / (Fintype.card V : ℝ) := by
  have htot : 0 < SimpleGraph.univWeight w := univWeight_pos_of_pos hw
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [SimpleGraph.aveWeight_def]
  have hsum : ∑ v : V, reducedWeight w v = (Fintype.card V : ℝ) + 1 := by
    simp_rw [reducedWeight_def, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ← Finset.sum_div, ← SimpleGraph.univWeight_def,
      div_self htot.ne']
  rw [hsum]; field_simp [hcard]

/-- On a nonempty finite vertex type with positive constant weights $w \equiv c > 0$, the reduced
weights are constant $w' \equiv 1 + 1 / |V|$. -/
theorem reducedWeight_const {V : Type*} [Fintype V] [Nonempty V] {c : ℝ} (hc : 0 < c) (v : V) :
    reducedWeight (fun _ : V ↦ c) v = 1 + 1 / (Fintype.card V : ℝ) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [reducedWeight_def, SimpleGraph.univWeight_const]
  field_simp [hc.ne', hcard]

/-- For nontrivial vertex sets and positive weights, the reduced weight ratio
$k = w'_{\max} / w'_{\mathrm{ave}}$ is strictly less than $2$. -/
theorem maxWeight_reducedWeight_div_aveWeight_lt_two {V : Type*} [Fintype V] [Nontrivial V]
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    SimpleGraph.maxWeight (reducedWeight w) / SimpleGraph.aveWeight (reducedWeight w) < 2 := by
  obtain ⟨v₀, hv₀⟩ := SimpleGraph.exists_eq_maxWeight (reducedWeight w)
  have hmax_lt : SimpleGraph.maxWeight (reducedWeight w) < 2 :=
    hv₀ ▸ reducedWeight_lt_two_of_nontrivial hw v₀
  have have_eq : SimpleGraph.aveWeight (reducedWeight w) = 1 + 1 / (Fintype.card V : ℝ) :=
    aveWeight_reducedWeight hw
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have have_gt_one : 1 < SimpleGraph.aveWeight (reducedWeight w) := by
    rw [have_eq]; linarith [one_div_pos.mpr hcard_pos]
  exact (div_lt_iff₀ (zero_lt_one.trans have_gt_one)).mpr (by linarith)

/-- For nontrivial vertex sets and positive weights, the reduced weight ratio
$z = w'_{\max} / w'_{\min}$ is strictly less than $2$. -/
theorem maxWeight_reducedWeight_div_minWeight_lt_two {V : Type*} [Fintype V] [Nontrivial V]
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    SimpleGraph.maxWeight (reducedWeight w) / SimpleGraph.minWeight (reducedWeight w) < 2 := by
  obtain ⟨v₀, hv₀⟩ := SimpleGraph.exists_eq_maxWeight (reducedWeight w)
  obtain ⟨v₁, hv₁⟩ := SimpleGraph.exists_eq_minWeight (reducedWeight w)
  have hmax_lt : SimpleGraph.maxWeight (reducedWeight w) < 2 :=
    hv₀ ▸ reducedWeight_lt_two_of_nontrivial hw v₀
  have hmin_gt : 1 < SimpleGraph.minWeight (reducedWeight w) :=
    hv₁ ▸ one_lt_reducedWeight_of_pos hw v₁
  exact (div_lt_iff₀ (zero_lt_one.trans hmin_gt)).mpr (by linarith)

/-- Whenever `1 ≤ G.minDegree` and `w` is positive, the reduced weights satisfy
$w'_{\max} / w'_{\mathrm{ave}} \le \delta + 1$. -/
theorem maxWeight_reducedWeight_div_aveWeight_le_minDegree_add_one {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    SimpleGraph.maxWeight (reducedWeight w) / SimpleGraph.aveWeight (reducedWeight w) ≤
      (G.minDegree : ℝ) + 1 := by
  have : Nontrivial V := nontrivial_of_one_le_minDegree G hδ
  have hd : (1 : ℝ) ≤ (G.minDegree : ℝ) := Nat.one_le_cast.mpr hδ
  exact (maxWeight_reducedWeight_div_aveWeight_lt_two hw).le.trans (by linarith)

/-- Whenever `1 ≤ G.minDegree` and `w` is positive, the reduced weights satisfy
$w'_{\max} / w'_{\min} \le \delta + 1$. -/
theorem maxWeight_reducedWeight_div_minWeight_le_minDegree_add_one {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    SimpleGraph.maxWeight (reducedWeight w) / SimpleGraph.minWeight (reducedWeight w) ≤
      (G.minDegree : ℝ) + 1 := by
  have : Nontrivial V := nontrivial_of_one_le_minDegree G hδ
  have hd : (1 : ℝ) ≤ (G.minDegree : ℝ) := Nat.one_le_cast.mpr hδ
  exact (maxWeight_reducedWeight_div_minWeight_lt_two hw).le.trans (by linarith)

/-- For every graph with `1 ≤ G.minDegree` and every positive weight function `w`, the reduced
weights `reducedWeight w` satisfy the probability admissibility inequality required for the
reciprocal-weight randomized heuristic (`alg1ProbNonUniform`). -/
theorem nonUniform_admissible_reducedWeight {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    1 - (SimpleGraph.maxWeight (reducedWeight w) / SimpleGraph.aveWeight (reducedWeight w) /
        ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
      SimpleGraph.minWeight (reducedWeight w) / SimpleGraph.maxWeight (reducedWeight w) := by
  have : Nontrivial V := nontrivial_of_one_le_minDegree G hδ
  obtain ⟨v₀, hv₀⟩ := SimpleGraph.exists_eq_maxWeight (reducedWeight w)
  obtain ⟨v₁, hv₁⟩ := SimpleGraph.exists_eq_minWeight (reducedWeight w)
  have hmax_lt : SimpleGraph.maxWeight (reducedWeight w) < 2 :=
    hv₀ ▸ reducedWeight_lt_two_of_nontrivial hw v₀
  have hmin_gt : 1 < SimpleGraph.minWeight (reducedWeight w) :=
    hv₁ ▸ one_lt_reducedWeight_of_pos hw v₁
  have hmin_le_max :
      SimpleGraph.minWeight (reducedWeight w) ≤ SimpleGraph.maxWeight (reducedWeight w) :=
    SimpleGraph.minWeight_le_maxWeight (reducedWeight w)
  have have_pos : 0 < SimpleGraph.aveWeight (reducedWeight w) := by
    have : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    rw [aveWeight_reducedWeight hw]; positivity
  have hk_ge_one :
      1 ≤ SimpleGraph.maxWeight (reducedWeight w) / SimpleGraph.aveWeight (reducedWeight w) :=
    (one_le_div have_pos).mpr (SimpleGraph.aveWeight_le_maxWeight (reducedWeight w))
  have hhalf_le : 1 / 2 ≤
      SimpleGraph.minWeight (reducedWeight w) / SimpleGraph.maxWeight (reducedWeight w) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  exact (one_sub_rpow_le_half_of_one_le hδ hk_ge_one).trans hhalf_le

/-- Unconditional applicability of the reciprocal-weight weighted domination upper bound to the
ILP reduced weights `reducedWeight w` whenever `1 ≤ G.minDegree` and `w` is positive. -/
theorem weightedDominationNumber_nonUniform_reducedWeight {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    let w' := reducedWeight w
    let k := SimpleGraph.maxWeight w' / SimpleGraph.aveWeight w'
    let p := 1 - (k / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    G.weightedDominationNumber w' ≤
        (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w' +
          ∑ v : V, w' v * (1 - p) ^ (G.degree v + 1) ∧
      (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w' +
          ∑ v : V, w' v * (1 - p) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * k ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          k * SimpleGraph.univWeight w' :=
  weightedDominationNumber_nonUniform G hδ (reducedWeight w)
    (fun v ↦ zero_lt_one.trans (one_lt_reducedWeight_of_pos hw v))
    (maxWeight_reducedWeight_div_aveWeight_le_minDegree_add_one G hδ hw)
    (nonUniform_admissible_reducedWeight G hδ hw)

/-- Unconditional applicability of the affine-inverse weighted domination upper bound to the ILP
reduced weights `reducedWeight w` whenever `1 ≤ G.minDegree` and `w` is positive. -/
theorem weightedDominationNumber_inverse_reducedWeight {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    let w' := reducedWeight w
    let z := SimpleGraph.maxWeight w' / SimpleGraph.minWeight w'
    let q := 1 - (z / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    G.weightedDominationNumber w' ≤
        q * z * SimpleGraph.univWeight w' + ∑ v : V, w' v * (1 - q) ^ (G.degree v + 1) ∧
      q * z * SimpleGraph.univWeight w' + ∑ v : V, w' v * (1 - q) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * z ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          z * SimpleGraph.univWeight w' :=
  weightedDominationNumber_inverse G hδ (reducedWeight w)
    (fun v ↦ zero_lt_one.trans (one_lt_reducedWeight_of_pos hw v))
    (maxWeight_reducedWeight_div_minWeight_le_minDegree_add_one G hδ hw)

end ReducedWeightComparison

/-! ### 3. Erdős–Rényi Random Graph Model and Experimental Weight Bounds -/

section ErdosRenyiModel

/-- Exact binomial degree marginal under `G(Fin n, p)`: every vertex `v : Fin n` has degree
`(G.neighborSet v).ncard` distributed as `Bin(n - 1, p)`. -/
theorem hasLaw_degree_erdosRenyi {n : ℕ} (v : Fin n) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦ (G.neighborSet v).ncard) Bin(n - 1, p)
      G(Fin n, p) := by
  let _ : ∀ G : SimpleGraph (Fin n), DecidableRel G.Adj := fun G ↦ Classical.decRel G.Adj
  have h : (fun G : SimpleGraph (Fin n) ↦ (G.neighborSet v).ncard) = fun G ↦ G.degree v := by
    ext G; exact G.ncard_neighborSet v
  rw [h]
  simpa [Fintype.card_fin] using
    SimpleGraph.hasLaw_degree_binomialRandom (V := Fin n) v p

/-- Expected vertex degree under `G(Fin n, p)`: `E[d_v] = (n - 1) * p`. -/
theorem integral_degree_erdosRenyi {n : ℕ} (v : Fin n) (p : unitInterval) :
    ∫ G, ((G.neighborSet v).ncard : ℝ) ∂G(Fin n, p) =
      ((n - 1 : ℕ) : ℝ) * (p : ℝ) := by
  let _ : ∀ G : SimpleGraph (Fin n), DecidableRel G.Adj := fun G ↦ Classical.decRel G.Adj
  have h : ∀ G : SimpleGraph (Fin n), ((G.neighborSet v).ncard : ℝ) = (G.degree v : ℝ) :=
    fun G ↦ by exact_mod_cast G.ncard_neighborSet v
  simp_rw [h]
  simpa [Fintype.card_fin] using
    SimpleGraph.integral_degree_binomialRandom (V := Fin n) v p

/-- Expected edge count under `G(Fin n, p)`: `E[|E(G)|] = C(n, 2) * p`. -/
theorem integral_edgeSet_ncard_erdosRenyi (n : ℕ) (p : unitInterval) :
    ∫ G, (G.edgeSet.ncard : ℝ) ∂G(Fin n, p) = (n.choose 2 : ℝ) * (p : ℝ) := by
  let _ : ∀ G : SimpleGraph (Fin n), Fintype G.edgeSet := fun G ↦ (G.edgeSet.toFinite).fintype
  have h : ∀ G : SimpleGraph (Fin n), (G.edgeSet.ncard : ℝ) = (G.edgeFinset.card : ℝ) := fun G ↦ by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  simp_rw [h]
  simpa [Fintype.card_fin] using
    SimpleGraph.integral_card_edgeFinset_binomialRandom (V := Fin n) p

/-- Asymptotic almost sure absence of isolated vertices in `G(Fin n, p n)`: whenever
`n * p n / log n → ∞`, `P(1 ≤ δ(G)) → 1`. -/
theorem tendsto_erdosRenyi_one_le_minDegree {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) |
            Nonempty (Fin n) ∧ ∀ v : Fin n, 1 ≤ (G.neighborSet v).ncard})
      atTop (nhds 1) := by
  let _ : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), DecidableRel G.Adj :=
    fun _ G ↦ Classical.decRel G.Adj
  have heq : ∀ n : ℕ,
      {G : SimpleGraph (Fin n) |
        Nonempty (Fin n) ∧ ∀ v : Fin n, 1 ≤ (G.neighborSet v).ncard} =
        {G : SimpleGraph (Fin n) | 1 ≤ G.minDegree} := fun n ↦ by
    ext G
    change (Nonempty (Fin n) ∧ ∀ v : Fin n, 1 ≤ (G.neighborSet v).ncard) ↔ 1 ≤ G.minDegree
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      simp only [hne, true_and, G.ncard_neighborSet]
      exact ⟨G.le_minDegree_of_forall_le_degree 1, fun h v ↦ h.trans (G.minDegree_le_degree v)⟩
  simp_rw [heq]
  exact SimpleGraph.tendsto_binomialRandom_real_one_le_minDegree hp

/-- For any strictly positive constant `c > 0`, `n * c / Real.log n → ∞` as `n → ∞`. -/
theorem tendsto_const_mul_div_log_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * c / Real.log (n : ℝ)) atTop atTop := by
  have hlog : Tendsto (fun x : ℝ ↦ Real.log x / (c * x)) atTop (nhds 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop c 0 1 hc.ne' |>.congr fun x ↦ by
      simp only [pow_one, add_zero]
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x / (c * x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (Real.log_pos hx) (mul_pos hc (by linarith))
  have hnhds : Tendsto (fun x : ℝ ↦ Real.log x / (c * x)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog hpos
  have hinv : Tendsto (fun x : ℝ ↦ x * c / Real.log x) atTop atTop := by
    refine (tendsto_inv_nhdsGT_zero.comp hnhds).congr fun x ↦ ?_
    simp only [Function.comp_apply, inv_div]; ring
  exact hinv.comp tendsto_natCast_atTop_atTop

/-- For any fixed positive edge probability `p > 0`, `P(1 ≤ δ(G)) → 1` under `G(Fin n, p)`. -/
theorem tendsto_erdosRenyi_one_le_minDegree_const (p : unitInterval) (hp : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p)).real
          {G : SimpleGraph (Fin n) |
            Nonempty (Fin n) ∧ ∀ v : Fin n, 1 ≤ (G.neighborSet v).ncard})
      atTop (nhds 1) :=
  tendsto_erdosRenyi_one_le_minDegree (tendsto_const_mul_div_log_atTop hp)

/-- Experimental edge probability `p = 1 / 3` used on `ER(100k, 1/3)` (`k = 1, ..., 10`). -/
noncomputable def erProbThird : unitInterval :=
  ⟨1 / 3, by norm_num, by norm_num⟩

/-- Experimental edge probability `p = 1 / 10` used on large Erdős–Rényi graphs
(`n = 20000, 40000`). -/
noncomputable def erProbTenth : unitInterval :=
  ⟨1 / 10, by norm_num, by norm_num⟩

/-- Under `G(Fin n, erProbThird)` (`p = 1/3`), `P(1 ≤ δ(G)) → 1`. -/
theorem tendsto_erdosRenyi_one_le_minDegree_third :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, erProbThird)).real
          {G : SimpleGraph (Fin n) |
            Nonempty (Fin n) ∧ ∀ v : Fin n, 1 ≤ (G.neighborSet v).ncard})
      atTop (nhds 1) :=
  tendsto_erdosRenyi_one_le_minDegree_const erProbThird (by norm_num [erProbThird])

/-- Under `G(Fin n, erProbTenth)` (`p = 1/10`), `P(1 ≤ δ(G)) → 1`. -/
theorem tendsto_erdosRenyi_one_le_minDegree_tenth :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, erProbTenth)).real
          {G : SimpleGraph (Fin n) |
            Nonempty (Fin n) ∧ ∀ v : Fin n, 1 ≤ (G.neighborSet v).ncard})
      atTop (nhds 1) :=
  tendsto_erdosRenyi_one_le_minDegree_const erProbTenth (by norm_num [erProbTenth])

/-- Exact expected degrees and edge counts for the experimental Erdős–Rényi parameter regimes
`G(Fin (100 * k), 1/3)` (`1 ≤ k ≤ 10`), `G(Fin 20000, 1/10)`, and `G(Fin 40000, 1/10)`. -/
theorem erdosRenyi_experimental_params :
    (∀ k : ℕ, 1 ≤ k → k ≤ 10 → ∀ v : Fin (100 * k),
      ∫ G, ((G.neighborSet v).ncard : ℝ) ∂G(Fin (100 * k), erProbThird) =
        (((100 * k - 1 : ℕ) : ℝ) / 3) ∧
      ∫ G, (G.edgeSet.ncard : ℝ) ∂G(Fin (100 * k), erProbThird) =
        ((100 * k).choose 2 : ℝ) / 3) ∧
    (∀ v : Fin 20000,
      ∫ G, ((G.neighborSet v).ncard : ℝ) ∂G(Fin 20000, erProbTenth) = 1999.9) ∧
    ∫ G, (G.edgeSet.ncard : ℝ) ∂G(Fin 20000, erProbTenth) = 19999000 ∧
    (∀ v : Fin 40000,
      ∫ G, ((G.neighborSet v).ncard : ℝ) ∂G(Fin 40000, erProbTenth) = 3999.9) ∧
    ∫ G, (G.edgeSet.ncard : ℝ) ∂G(Fin 40000, erProbTenth) = 79998000 := by
  refine ⟨fun k _ _ v ↦ ?_, fun v ↦ ?_, ?_, fun v ↦ ?_, ?_⟩
  · rw [integral_degree_erdosRenyi v erProbThird, integral_edgeSet_ncard_erdosRenyi]
    norm_num [erProbThird, div_eq_mul_inv]
  · rw [integral_degree_erdosRenyi v erProbTenth]; norm_num [erProbTenth]
  · rw [integral_edgeSet_ncard_erdosRenyi]; norm_num [erProbTenth, Nat.choose_two_right]
  · rw [integral_degree_erdosRenyi v erProbTenth]; norm_num [erProbTenth]
  · rw [integral_edgeSet_ncard_erdosRenyi]; norm_num [erProbTenth, Nat.choose_two_right]

/-- Predicate characterizing the experimental vertex weight range `{101, 102, ..., 200}`: each
vertex is assigned an integer weight between `101` and `200`. -/
def IsExpWeight {V : Type*} (w : V → ℝ) : Prop :=
  ∀ v, ∃ k : ℕ, 101 ≤ k ∧ k ≤ 200 ∧ w v = (k : ℝ)

/-- Definitional expansion of `IsExpWeight`. -/
theorem isExpWeight_def {V : Type*} (w : V → ℝ) :
    IsExpWeight w = (∀ v, ∃ k : ℕ, 101 ≤ k ∧ k ≤ 200 ∧ w v = (k : ℝ)) :=
  rfl

/-- Logical characterization of `IsExpWeight`. -/
@[simp, grind =]
theorem isExpWeight_iff {V : Type*} (w : V → ℝ) :
    IsExpWeight w ↔ ∀ v, ∃ k : ℕ, 101 ≤ k ∧ k ≤ 200 ∧ w v = (k : ℝ) :=
  Iff.rfl

/-- Every `IsExpWeight` takes values in the closed interval `[101, 200]`. -/
theorem IsExpWeight.mem_Icc {V : Type*} {w : V → ℝ} (hw : IsExpWeight w) (v : V) :
    w v ∈ Set.Icc (101 : ℝ) 200 := by
  obtain ⟨k, hlo, hhi, hEq⟩ := hw v; rw [hEq]
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

/-- Every `IsExpWeight` is strictly positive on every vertex. -/
theorem IsExpWeight.pos {V : Type*} {w : V → ℝ} (hw : IsExpWeight w) (v : V) : 0 < w v :=
  lt_of_lt_of_le (by norm_num) (hw.mem_Icc v).1

/-- For any weights taking values in `[101, 200]` on a nonempty finite vertex set, the extremal
weight ratio satisfies $w_{\max} / w_{\min} \le 200 / 101$. -/
theorem maxWeight_div_minWeight_le_of_mem_Icc_101_200 {V : Type*} [Fintype V] [Nonempty V]
    {w : V → ℝ} (hw : ∀ v, w v ∈ Set.Icc (101 : ℝ) 200) :
    SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ 200 / 101 := by
  obtain ⟨v₀, hv₀⟩ := SimpleGraph.exists_eq_maxWeight w
  obtain ⟨v₁, hv₁⟩ := SimpleGraph.exists_eq_minWeight w
  have hmax_le : SimpleGraph.maxWeight w ≤ 200 := hv₀ ▸ (hw v₀).2
  have hmin_ge : (101 : ℝ) ≤ SimpleGraph.minWeight w := hv₁ ▸ (hw v₁).1
  exact div_le_div₀ (by norm_num) hmax_le (by norm_num) hmin_ge

/-- For any weights taking values in `[101, 200]` on a nonempty finite vertex set,
$w_{\max} / w_{\min} < 2$. -/
theorem maxWeight_div_minWeight_lt_two_of_mem_Icc_101_200 {V : Type*} [Fintype V] [Nonempty V]
    {w : V → ℝ} (hw : ∀ v, w v ∈ Set.Icc (101 : ℝ) 200) :
    SimpleGraph.maxWeight w / SimpleGraph.minWeight w < 2 :=
  (maxWeight_div_minWeight_le_of_mem_Icc_101_200 hw).trans_lt (by norm_num)

/-- Every weight function in `[101, 200]` satisfies all admissibility hypotheses of the
reciprocal-weight heuristic (`alg1ProbNonUniform`) on every graph with `1 ≤ G.minDegree`. -/
theorem nonUniform_admissible_of_mem_Icc_101_200 {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {w : V → ℝ} (hw : ∀ v, w v ∈ Set.Icc (101 : ℝ) 200) :
    SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1 ∧
      1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
          ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ)) ≤
        SimpleGraph.minWeight w / SimpleGraph.maxWeight w := by
  obtain ⟨v₀, hv₀⟩ := SimpleGraph.exists_eq_maxWeight w
  obtain ⟨v₁, hv₁⟩ := SimpleGraph.exists_eq_minWeight w
  have hmax_le : SimpleGraph.maxWeight w ≤ 200 := hv₀ ▸ (hw v₀).2
  have hmin_ge : (101 : ℝ) ≤ SimpleGraph.minWeight w := hv₁ ▸ (hw v₁).1
  have hmin_pos : 0 < SimpleGraph.minWeight w := by linarith
  have hmin_le_max : SimpleGraph.minWeight w ≤ SimpleGraph.maxWeight w :=
    SimpleGraph.minWeight_le_maxWeight w
  have have_pos : 0 < SimpleGraph.aveWeight w :=
    hmin_pos.trans_le (SimpleGraph.minWeight_le_aveWeight w)
  have hk_le_z :
      SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤
        SimpleGraph.maxWeight w / SimpleGraph.minWeight w :=
    div_le_div_of_nonneg_left (by linarith) hmin_pos (SimpleGraph.minWeight_le_aveWeight w)
  have hd : (1 : ℝ) ≤ (G.minDegree : ℝ) := Nat.one_le_cast.mpr hδ
  have hk_le : SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (G.minDegree : ℝ) + 1 :=
    hk_le_z.trans ((maxWeight_div_minWeight_lt_two_of_mem_Icc_101_200 hw).le.trans (by linarith))
  have hk_ge_one : 1 ≤ SimpleGraph.maxWeight w / SimpleGraph.aveWeight w :=
    (one_le_div have_pos).mpr (SimpleGraph.aveWeight_le_maxWeight w)
  have hratio_ge : (1 / 2 : ℝ) ≤ SimpleGraph.minWeight w / SimpleGraph.maxWeight w := by
    have h1 : (101 : ℝ) / 200 ≤ SimpleGraph.minWeight w / SimpleGraph.maxWeight w :=
      div_le_div₀ hmin_pos.le hmin_ge (by linarith) hmax_le
    linarith
  exact ⟨hk_le, (one_sub_rpow_le_half_of_one_le hδ hk_ge_one).trans hratio_ge⟩

/-- Unconditional reciprocal-weight upper bound for any weights in `[101, 200]` on any graph
with `1 ≤ G.minDegree`. -/
theorem weightedDominationNumber_nonUniform_of_mem_Icc_101_200 {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc (101 : ℝ) 200) :
    let k := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
    let p := 1 - (k / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    G.weightedDominationNumber w ≤
        (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : V, w v * (1 - p) ^ (G.degree v + 1) ∧
      (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : V, w v * (1 - p) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * k ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          k * SimpleGraph.univWeight w :=
  have hadm := nonUniform_admissible_of_mem_Icc_101_200 G hδ hw
  weightedDominationNumber_nonUniform G hδ w (fun v ↦ by linarith [(hw v).1]) hadm.1 hadm.2

/-- Unconditional affine-inverse upper bound for any weights in `[101, 200]` on any graph with
`1 ≤ G.minDegree`. -/
theorem weightedDominationNumber_inverse_of_mem_Icc_101_200 {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, w v ∈ Set.Icc (101 : ℝ) 200) :
    let z := SimpleGraph.maxWeight w / SimpleGraph.minWeight w
    let q := 1 - (z / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    G.weightedDominationNumber w ≤
        q * z * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ∧
      q * z * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * z ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          z * SimpleGraph.univWeight w :=
  weightedDominationNumber_inverse G hδ w (fun v ↦ by linarith [(hw v).1])
    ((maxWeight_div_minWeight_lt_two_of_mem_Icc_101_200 hw).le.trans
      (by have : (1 : ℝ) ≤ (G.minDegree : ℝ) := Nat.one_le_cast.mpr hδ; linarith))

/-- Unconditional reciprocal-weight upper bound for any experimental integer weight
`IsExpWeight w` on any graph with `1 ≤ G.minDegree`. -/
theorem weightedDominationNumber_nonUniform_of_isExpWeight {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : IsExpWeight w) :
    let k := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
    let p := 1 - (k / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    G.weightedDominationNumber w ≤
        (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : V, w v * (1 - p) ^ (G.degree v + 1) ∧
      (Fintype.card V : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : V, w v * (1 - p) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * k ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          k * SimpleGraph.univWeight w :=
  weightedDominationNumber_nonUniform_of_mem_Icc_101_200 G hδ w hw.mem_Icc

/-- Unconditional affine-inverse upper bound for any experimental integer weight `IsExpWeight w` on
any graph with `1 ≤ G.minDegree`. -/
theorem weightedDominationNumber_inverse_of_isExpWeight {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : IsExpWeight w) :
    let z := SimpleGraph.maxWeight w / SimpleGraph.minWeight w
    let q := 1 - (z / ((G.minDegree : ℝ) + 1)) ^ (1 / (G.minDegree : ℝ))
    G.weightedDominationNumber w ≤
        q * z * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ∧
      q * z * SimpleGraph.univWeight w + ∑ v : V, w v * (1 - q) ^ (G.degree v + 1) ≤
        (1 - (G.minDegree : ℝ) * z ^ (1 / (G.minDegree : ℝ)) /
          ((G.minDegree : ℝ) + 1) ^ (1 + 1 / (G.minDegree : ℝ))) *
          z * SimpleGraph.univWeight w :=
  weightedDominationNumber_inverse_of_mem_Icc_101_200 G hδ w hw.mem_Icc

/-- Under `G(Fin (n + 1), p)` with fixed `p > 0`, the event of graphs for which every
experimental weight function in `[101, 200]` satisfies the admissibility conditions of both
reciprocal-weight and affine-inverse heuristics has probability tending to `1`. -/
theorem tendsto_erdosRenyi_expWeight_admissible_const (p : unitInterval) (hp : 0 < (p : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (G(Fin (n + 1), p)).real
          {G : SimpleGraph (Fin (n + 1)) |
            let d : ℕ := Finset.univ.inf' Finset.univ_nonempty fun v ↦ (G.neighborSet v).ncard
            1 ≤ d ∧
            ∀ w : Fin (n + 1) → ℝ, (∀ v, w v ∈ Set.Icc (101 : ℝ) 200) →
              SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (d : ℝ) + 1 ∧
              SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (d : ℝ) + 1 ∧
              1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
                  ((d : ℝ) + 1)) ^ (1 / (d : ℝ)) ≤
                SimpleGraph.minWeight w / SimpleGraph.maxWeight w})
      atTop (nhds 1) := by
  have heq : ∀ n : ℕ,
      {G : SimpleGraph (Fin (n + 1)) |
        let d : ℕ := Finset.univ.inf' Finset.univ_nonempty fun v ↦ (G.neighborSet v).ncard
        1 ≤ d ∧
        ∀ w : Fin (n + 1) → ℝ, (∀ v, w v ∈ Set.Icc (101 : ℝ) 200) →
          SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (d : ℝ) + 1 ∧
          SimpleGraph.maxWeight w / SimpleGraph.aveWeight w ≤ (d : ℝ) + 1 ∧
          1 - (SimpleGraph.maxWeight w / SimpleGraph.aveWeight w /
              ((d : ℝ) + 1)) ^ (1 / (d : ℝ)) ≤
            SimpleGraph.minWeight w / SimpleGraph.maxWeight w} =
      {G : SimpleGraph (Fin (n + 1)) |
        Nonempty (Fin (n + 1)) ∧ ∀ v : Fin (n + 1), 1 ≤ (G.neighborSet v).ncard} := fun n ↦ by
    ext G
    let _ : DecidableRel G.Adj := Classical.decRel G.Adj
    set d : ℕ := Finset.univ.inf' Finset.univ_nonempty fun v ↦ (G.neighborSet v).ncard
    have hd_eq : d = G.minDegree := le_antisymm
      (G.le_minDegree_of_forall_le_degree d fun v ↦ by
        rw [← G.ncard_neighborSet]; exact Finset.inf'_le _ (Finset.mem_univ v))
      ((Finset.le_inf'_iff _ _).mpr fun v _ ↦ by
        rw [G.ncard_neighborSet]; exact G.minDegree_le_degree v)
    have h1d : 1 ≤ d ↔ Nonempty (Fin (n + 1)) ∧ ∀ v : Fin (n + 1), 1 ≤ (G.neighborSet v).ncard :=
      ⟨fun h ↦ ⟨inferInstance, fun v ↦ h.trans (Finset.inf'_le _ (Finset.mem_univ v))⟩,
        fun ⟨_, h⟩ ↦ (Finset.le_inf'_iff _ _).mpr fun v _ ↦ h v⟩
    refine ⟨fun h ↦ h1d.mp h.1, fun h ↦ ?_⟩
    have hd1 : 1 ≤ d := h1d.mpr h
    have hδ : 1 ≤ G.minDegree := hd_eq ▸ hd1
    refine ⟨hd1, fun w hw ↦ ?_⟩
    have hadm := nonUniform_admissible_of_mem_Icc_101_200 G hδ hw
    rw [← hd_eq] at hadm
    have hd_cast : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have h2 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact ⟨(maxWeight_div_minWeight_lt_two_of_mem_Icc_101_200 hw).le.trans h2,
      hadm.1, hadm.2⟩
  simp_rw [heq]
  exact (tendsto_erdosRenyi_one_le_minDegree_const p hp).comp (tendsto_add_atTop_nat 1)

end ErdosRenyiModel

/-! ### 4. Random Sun Graph Model `SG(δ)` -/

section SunGraphModel

/-- Clique size $\lfloor \delta \ln \delta \rfloor$ of the random sun graph $SG(\delta)$. -/
noncomputable def sunCliqueCard (δ : ℕ) : ℕ :=
  Nat.floor ((δ : ℝ) * Real.log δ)

/-- Definitional expansion of `sunCliqueCard`. -/
theorem sunCliqueCard_def (δ : ℕ) :
    sunCliqueCard δ = Nat.floor ((δ : ℝ) * Real.log δ) :=
  rfl

/-- At `δ = 3`, `sunCliqueCard 3 = 3`. -/
theorem sunCliqueCard_eq_three : sunCliqueCard 3 = 3 := by
  rw [sunCliqueCard_def, Nat.floor_eq_iff (by positivity)]
  norm_num
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

/-- At `δ = 4`, `sunCliqueCard 4 = 5`. -/
theorem sunCliqueCard_eq_four : sunCliqueCard 4 = 5 := by
  rw [sunCliqueCard_def, Nat.floor_eq_iff (by positivity)]
  norm_num [Real.log_four_eq]
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- For every `δ ≥ 3`, `δ ≤ sunCliqueCard δ`. -/
theorem le_sunCliqueCard_of_three_le {δ : ℕ} (hδ : 3 ≤ δ) : δ ≤ sunCliqueCard δ := by
  rw [sunCliqueCard_def]
  refine Nat.le_floor ?_
  have hlog : (1 : ℝ) ≤ Real.log (δ : ℝ) := by
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (δ : ℝ) := by
        refine Real.log_le_log (Real.exp_pos 1) ?_
        have h3 : (3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
        linarith [Real.exp_one_lt_three]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hlog

/-- For every `δ ≥ 4`, `δ + 1 ≤ sunCliqueCard δ`. -/
theorem add_one_le_sunCliqueCard_of_four_le {δ : ℕ} (hδ : 4 ≤ δ) : δ + 1 ≤ sunCliqueCard δ := by
  rw [sunCliqueCard_def]
  refine Nat.le_floor ?_
  have hd_pos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (by omega : 0 < δ)
  have hd_ge : (4 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ
  have hlog_ge : (1.386 : ℝ) ≤ Real.log (δ : ℝ) := by
    calc
      (1.386 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
      _ = Real.log 4 := Real.log_four_eq.symm
      _ ≤ Real.log (δ : ℝ) := Real.log_le_log (by norm_num) hd_ge
  have h1_div : 1 + 1 / (δ : ℝ) ≤ 5 / 4 := by
    have : 1 / (δ : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hd_ge
    linarith
  have hmul : (δ : ℝ) * (1 + 1 / (δ : ℝ)) ≤ (δ : ℝ) * Real.log (δ : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) hd_pos.le
  have hcast : ((δ + 1 : ℕ) : ℝ) = (δ : ℝ) * (1 + 1 / (δ : ℝ)) := by
    push_cast
    field_simp [hd_pos.ne']
  exact hcast ▸ hmul

/-- Vertex set of a sun graph $SG(\delta)$: disjoint union of the clique `Fin (sunCliqueCard δ)`
and the outer independent set `Fin δ`. -/
abbrev SunVertex (δ : ℕ) : Type :=
  Fin (sunCliqueCard δ) ⊕ Fin δ

/-- Space of cross-edge neighbor assignments for `SG(δ)`: each outer vertex `i : Fin δ` selects
a `δ`-element subset of the clique `Fin (sunCliqueCard δ)`. -/
abbrev SunCrossEdges (δ : ℕ) : Type :=
  Fin δ → {s : Finset (Fin (sunCliqueCard δ)) // s.card = δ}

/-- When `3 ≤ δ`, the configuration space `SunCrossEdges δ` is nonempty. -/
theorem nonempty_sunCrossEdges_of_three_le {δ : ℕ} (hδ : 3 ≤ δ) : Nonempty (SunCrossEdges δ) := by
  have hcard : δ ≤ (Finset.univ : Finset (Fin (sunCliqueCard δ))).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using le_sunCliqueCard_of_three_le hδ
  obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨fun _ ↦ ⟨s, hs⟩⟩

/-- For `δ ∈ {1, 2}`, `sunCliqueCard δ < δ`, so `SunCrossEdges δ` is empty (justifying the
standing requirement `3 ≤ δ` in `SG(δ)`). -/
theorem isEmpty_sunCrossEdges_of_one_two {δ : ℕ} (h1 : 1 ≤ δ) (h3 : δ < 3) :
    IsEmpty (SunCrossEdges δ) := by
  have hlt : sunCliqueCard δ < δ := by
    interval_cases δ
    · rw [sunCliqueCard_def]; norm_num
    · rw [sunCliqueCard_def, Nat.floor_lt (by positivity)]
      norm_num
      linarith [Real.log_two_lt_d9]
  refine ⟨fun nbrs ↦ ?_⟩
  have hle : (nbrs ⟨0, by omega⟩).1.card ≤ sunCliqueCard δ := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (nbrs ⟨0, by omega⟩).1
  rw [(nbrs ⟨0, by omega⟩).2] at hle
  omega

/-- Deterministic sun graph realization associated with cross-edge neighbor assignment
`nbrs : SunCrossEdges δ`. -/
def sunGraph {δ : ℕ} (nbrs : SunCrossEdges δ) : SimpleGraph (SunVertex δ) where
  Adj x y := match x, y with
    | .inl u, .inl v => u ≠ v
    | .inl u, .inr i => u ∈ (nbrs i).1
    | .inr i, .inl u => u ∈ (nbrs i).1
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact Ne.symm h | exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> simp at h⟩

/-- Decidable adjacency instance for `sunGraph nbrs`. -/
noncomputable instance instDecidableRelSunGraphAdj {δ : ℕ} (nbrs : SunCrossEdges δ) :
    DecidableRel (sunGraph nbrs).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (u ≠ v))
  | .inl u, .inr i => inferInstanceAs (Decidable (u ∈ (nbrs i).1))
  | .inr i, .inl u => inferInstanceAs (Decidable (u ∈ (nbrs i).1))
  | .inr _, .inr _ => isFalse id

/-- Definitional adjacency characterization on clique vertices of `sunGraph nbrs`. -/
@[simp]
theorem sunGraph_adj_inl_inl {δ : ℕ} (nbrs : SunCrossEdges δ) (u v : Fin (sunCliqueCard δ)) :
    (sunGraph nbrs).Adj (.inl u) (.inl v) ↔ u ≠ v :=
  Iff.rfl

/-- Definitional adjacency characterization between a clique vertex and an outer vertex of
`sunGraph nbrs`. -/
@[simp]
theorem sunGraph_adj_inl_inr {δ : ℕ} (nbrs : SunCrossEdges δ) (u : Fin (sunCliqueCard δ))
    (i : Fin δ) :
    (sunGraph nbrs).Adj (.inl u) (.inr i) ↔ u ∈ (nbrs i).1 :=
  Iff.rfl

/-- Definitional adjacency characterization between an outer vertex and a clique vertex of
`sunGraph nbrs`. -/
@[simp]
theorem sunGraph_adj_inr_inl {δ : ℕ} (nbrs : SunCrossEdges δ) (i : Fin δ)
    (u : Fin (sunCliqueCard δ)) :
    (sunGraph nbrs).Adj (.inr i) (.inl u) ↔ u ∈ (nbrs i).1 :=
  Iff.rfl

/-- No edges exist between outer vertices in `sunGraph nbrs`. -/
@[simp]
theorem not_sunGraph_adj_inr_inr {δ : ℕ} (nbrs : SunCrossEdges δ) (i j : Fin δ) :
    ¬ (sunGraph nbrs).Adj (.inr i) (.inr j) :=
  id

/-- `sunGraph` is injective on cross-edge neighbor assignments `SunCrossEdges δ`. -/
theorem sunGraph_injective (δ : ℕ) : Function.Injective (sunGraph (δ := δ)) := by
  intro nbrs₁ nbrs₂ hEq; ext i u
  simpa using congr_arg (fun G ↦ G.Adj (.inl u) (.inr i)) hEq

/-- Vertex count of `SunVertex δ`: `sunCliqueCard δ + δ`. -/
theorem sunGraph_card_verts (δ : ℕ) :
    Fintype.card (SunVertex δ) = sunCliqueCard δ + δ := by
  simp [SunVertex, Fintype.card_sum]

/-- `(Set.range Sum.inl, Set.range Sum.inr)` is a split partition of `sunGraph nbrs`. -/
theorem sunGraph_isSplitPartition {δ : ℕ} (nbrs : SunCrossEdges δ) :
    (sunGraph nbrs).IsSplitPartition (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨Set.disjoint_left.mpr ?_, by ext x; cases x <;> simp, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ ⟨i, h⟩; simp at h
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hne; simpa using hne
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ hadj; exact not_sunGraph_adj_inr_inr nbrs i j hadj

/-- Every realization `sunGraph nbrs` is a split graph. -/
theorem sunGraph_isSplit {δ : ℕ} (nbrs : SunCrossEdges δ) : (sunGraph nbrs).IsSplit :=
  ⟨Set.range Sum.inl, Set.range Sum.inr, sunGraph_isSplitPartition nbrs⟩

/-- Neighbor finset of an outer vertex `.inr i` in `sunGraph nbrs`. -/
theorem sunGraph_neighborFinset_inr {δ : ℕ} (nbrs : SunCrossEdges δ) (i : Fin δ) :
    (sunGraph nbrs).neighborFinset (.inr i) = (nbrs i).1.map ⟨Sum.inl, Sum.inl_injective⟩ := by
  ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset]

/-- Every outer vertex `.inr i` in `sunGraph nbrs` has degree `δ`. -/
theorem sunGraph_degree_inr {δ : ℕ} (nbrs : SunCrossEdges δ) (i : Fin δ) :
    (sunGraph nbrs).degree (.inr i) = δ := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, sunGraph_neighborFinset_inr, Finset.card_map,
    (nbrs i).2]

/-- Neighbor finset of a clique vertex `.inl u` in `sunGraph nbrs`. -/
theorem sunGraph_neighborFinset_inl {δ : ℕ} (nbrs : SunCrossEdges δ) (u : Fin (sunCliqueCard δ)) :
    (sunGraph nbrs).neighborFinset (.inl u) =
      (Finset.univ.erase u).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter fun i : Fin δ ↦ u ∈ (nbrs i).1).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext x; cases x <;> simp [SimpleGraph.mem_neighborFinset, ne_comm]

/-- Every clique vertex `.inl u` in `sunGraph nbrs` has degree
`(sunCliqueCard δ - 1) + #{i : Fin δ | u ∈ (nbrs i).1}`. -/
theorem sunGraph_degree_inl {δ : ℕ} (nbrs : SunCrossEdges δ) (u : Fin (sunCliqueCard δ)) :
    (sunGraph nbrs).degree (.inl u) =
      (sunCliqueCard δ - 1) + (Finset.univ.filter fun i : Fin δ ↦ u ∈ (nbrs i).1).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, sunGraph_neighborFinset_inl,
    Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx1
    obtain ⟨i, _, hEq⟩ := Finset.mem_map.mp hx2; simp at hEq

/-- Every realization `sunGraph nbrs` with `3 ≤ δ` has exact minimum degree `δ`. -/
theorem sunGraph_minDegree_eq {δ : ℕ} (hδ : 3 ≤ δ) (nbrs : SunCrossEdges δ) :
    (sunGraph nbrs).minDegree = δ := by
  have : Nonempty (SunVertex δ) := ⟨.inr ⟨0, by omega⟩⟩
  refine le_antisymm ?_ ?_
  · calc
      (sunGraph nbrs).minDegree ≤ (sunGraph nbrs).degree (.inr ⟨0, by omega⟩) :=
        (sunGraph nbrs).minDegree_le_degree (.inr ⟨0, by omega⟩)
      _ = δ := sunGraph_degree_inr nbrs ⟨0, by omega⟩
  · refine (sunGraph nbrs).le_minDegree_of_forall_le_degree δ fun x ↦ ?_
    cases x with
    | inr i => rw [sunGraph_degree_inr]
    | inl u =>
      rw [sunGraph_degree_inl]
      rcases eq_or_lt_of_le hδ with rfl | h4
      · have hall : (Finset.univ.filter fun i : Fin 3 ↦ u ∈ (nbrs i).1) = Finset.univ := by
          rw [Finset.filter_eq_self]; intro i _
          have huniv : (nbrs i).1 = Finset.univ := Finset.eq_univ_of_card _
            (by simpa [sunCliqueCard_eq_three] using (nbrs i).2)
          exact huniv ▸ Finset.mem_univ u
        rw [hall, Finset.card_univ, Fintype.card_fin]; omega
      · have hle : δ + 1 ≤ sunCliqueCard δ := add_one_le_sunCliqueCard_of_four_le (by omega)
        omega

/-- Every realization `sunGraph nbrs` has exact edge count
`C(sunCliqueCard δ, 2) + δ ^ 2`. -/
theorem sunGraph_card_edgeFinset {δ : ℕ} (nbrs : SunCrossEdges δ) :
    (sunGraph nbrs).edgeFinset.card = (sunCliqueCard δ).choose 2 + δ ^ 2 := by
  have hsum : ∑ x : SunVertex δ, (sunGraph nbrs).degree x = 2 * (sunGraph nbrs).edgeFinset.card :=
    (sunGraph nbrs).sum_degrees_eq_twice_card_edges
  have hsplit : ∑ x : SunVertex δ, (sunGraph nbrs).degree x =
      (∑ u : Fin (sunCliqueCard δ), (sunGraph nbrs).degree (.inl u)) +
        (∑ i : Fin δ, (sunGraph nbrs).degree (.inr i)) :=
    Fintype.sum_sum_type _
  have hinr : ∑ i : Fin δ, (sunGraph nbrs).degree (.inr i) = δ ^ 2 := by
    simp_rw [sunGraph_degree_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, sq]
  have hdouble :
      ∑ u : Fin (sunCliqueCard δ), (Finset.univ.filter fun i : Fin δ ↦ u ∈ (nbrs i).1).card =
        δ ^ 2 := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have hinner : ∀ i : Fin δ,
        (∑ u : Fin (sunCliqueCard δ), if u ∈ (nbrs i).1 then 1 else 0) = δ := fun i ↦ by
      rw [← Finset.card_filter]
      have hf : Finset.univ.filter (fun u ↦ u ∈ (nbrs i).1) = (nbrs i).1 := by ext u; simp
      rw [hf, (nbrs i).2]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]
  have hinl :
      ∑ u : Fin (sunCliqueCard δ), (sunGraph nbrs).degree (.inl u) =
        sunCliqueCard δ * (sunCliqueCard δ - 1) + δ ^ 2 := by
    simp_rw [sunGraph_degree_inl, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hdouble]
  have hchoose : 2 * (sunCliqueCard δ).choose 2 = sunCliqueCard δ * (sunCliqueCard δ - 1) := by
    have h := Nat.choose_two_right (sunCliqueCard δ)
    have hdvd : 2 ∣ sunCliqueCard δ * (sunCliqueCard δ - 1) := by
      rcases Nat.even_or_odd (sunCliqueCard δ) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact dvd_mul_of_dvd_left ⟨k, by omega⟩ _
      · rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · simp [hk]
        · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
    omega
  omega

/-- Edge-set cardinality of `sunGraph nbrs` in `Set.ncard` form. -/
theorem sunGraph_edgeSet_ncard {δ : ℕ} (nbrs : SunCrossEdges δ) :
    (sunGraph nbrs).edgeSet.ncard = (sunCliqueCard δ).choose 2 + δ ^ 2 := by
  rw [← SimpleGraph.coe_edgeFinset (sunGraph nbrs), Set.ncard_coe_finset,
    sunGraph_card_edgeFinset]

/-- The random sun graph probability distribution `SG(δ)` on `SimpleGraph (SunVertex δ)`: each
outer vertex `i : Fin δ` independently chooses a `δ`-element neighbor subset in the clique
`Fin (sunCliqueCard δ)` uniformly at random. -/
noncomputable def sunGraphMeasure (δ : ℕ) : Measure (SimpleGraph (SunVertex δ)) :=
  (Measure.pi fun _ : Fin δ ↦
      ProbabilityTheory.uniformOn
        (Set.univ : Set {s : Finset (Fin (sunCliqueCard δ)) // s.card = δ})).map
    sunGraph

/-- Definitional expansion of `sunGraphMeasure`. -/
theorem sunGraphMeasure_def (δ : ℕ) :
    sunGraphMeasure δ =
      (Measure.pi fun _ : Fin δ ↦
          ProbabilityTheory.uniformOn
            (Set.univ : Set {s : Finset (Fin (sunCliqueCard δ)) // s.card = δ})).map
        sunGraph :=
  rfl

private lemma measurable_sunGraph (δ : ℕ) : Measurable (sunGraph (δ := δ)) :=
  fun _ _ ↦ (Set.toFinite _).measurableSet

private lemma card_sunNeighborChoice (c δ : ℕ) :
    Fintype.card {s : Finset (Fin c) // s.card = δ} = c.choose δ := by
  let e : {s : Finset (Fin c) // s.card = δ} ≃ ↥(Finset.univ.powersetCard δ) :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.mp s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- For every `3 ≤ δ`, `sunGraphMeasure δ` is a probability measure. -/
theorem isProbabilityMeasure_sunGraphMeasure {δ : ℕ} (hδ : 3 ≤ δ) :
    IsProbabilityMeasure (sunGraphMeasure δ) := by
  rw [sunGraphMeasure_def]
  have hne_all := nonempty_sunCrossEdges_of_three_le hδ
  have : Nonempty {s : Finset (Fin (sunCliqueCard δ)) // s.card = δ} :=
    ⟨hne_all.some ⟨0, by omega⟩⟩
  exact (Measure.isProbabilityMeasure_map_iff (measurable_sunGraph δ).aemeasurable).mpr
    inferInstance

/-- Exact singleton probability under `sunGraphMeasure δ` (`3 ≤ δ`) for any deterministic
realization `sunGraph nbrs`: `((sunCliqueCard δ).choose δ ^ δ)⁻¹`. -/
theorem sunGraphMeasure_singleton {δ : ℕ} (hδ : 3 ≤ δ) (nbrs : SunCrossEdges δ) :
    (sunGraphMeasure δ).real {sunGraph nbrs} =
      ((((sunCliqueCard δ).choose δ) ^ δ : ℕ) : ℝ)⁻¹ := by
  rw [measureReal_def, sunGraphMeasure_def]
  have : Nonempty {s : Finset (Fin (sunCliqueCard δ)) // s.card = δ} :=
    ⟨nbrs ⟨0, by omega⟩⟩
  rw [Measure.map_apply (measurable_sunGraph δ) (measurableSet_singleton _),
    show sunGraph ⁻¹' {sunGraph nbrs} = {nbrs} from by
      ext x; exact (sunGraph_injective δ).eq_iff,
    Measure.pi_singleton]
  have hterm : ∀ i : Fin δ,
      ProbabilityTheory.uniformOn
          (Set.univ : Set {s : Finset (Fin (sunCliqueCard δ)) // s.card = δ}) {nbrs i} =
        (((sunCliqueCard δ).choose δ : ℝ≥0∞))⁻¹ := fun i ↦ by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, one_div,
      card_sunNeighborChoice]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← inv_pow,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, Nat.cast_pow]

/-- Every graph sampled from `sunGraphMeasure δ` (`3 ≤ δ`) lies in `Set.range sunGraph` with
probability `1`. -/
theorem sunGraphMeasure_real_mem_range {δ : ℕ} (hδ : 3 ≤ δ) :
    (sunGraphMeasure δ).real (Set.range (sunGraph (δ := δ))) = 1 := by
  have : IsProbabilityMeasure (sunGraphMeasure δ) := isProbabilityMeasure_sunGraphMeasure hδ
  rw [measureReal_def, sunGraphMeasure_def]
  have hne := nonempty_sunCrossEdges_of_three_le hδ
  have : Nonempty {s : Finset (Fin (sunCliqueCard δ)) // s.card = δ} :=
    ⟨hne.some ⟨0, by omega⟩⟩
  rw [Measure.map_apply (measurable_sunGraph δ) (Set.toFinite _).measurableSet,
    Set.preimage_range, measure_univ]; simp

private theorem sunGraphMeasure_real_eq_one_of_forall {δ : ℕ} (hδ : 3 ≤ δ)
    {A : Set (SimpleGraph (SunVertex δ))} (hA : ∀ nbrs : SunCrossEdges δ, sunGraph nbrs ∈ A) :
    (sunGraphMeasure δ).real A = 1 := by
  have : IsProbabilityMeasure (sunGraphMeasure δ) := isProbabilityMeasure_sunGraphMeasure hδ
  have hsub : Set.range (sunGraph (δ := δ)) ⊆ A := by rintro _ ⟨nbrs, rfl⟩; exact hA nbrs
  have hle : (sunGraphMeasure δ).real (Set.range (sunGraph (δ := δ))) ≤
      (sunGraphMeasure δ).real A :=
    measureReal_mono hsub (measure_ne_top _ _)
  rw [sunGraphMeasure_real_mem_range hδ] at hle
  exact le_antisymm measureReal_le_one hle

/-- With probability `1` under `sunGraphMeasure δ` (`3 ≤ δ`), the sampled graph is a split graph.
-/
theorem sunGraphMeasure_real_isSplit {δ : ℕ} (hδ : 3 ≤ δ) :
    (sunGraphMeasure δ).real {G : SimpleGraph (SunVertex δ) | G.IsSplit} = 1 :=
  sunGraphMeasure_real_eq_one_of_forall hδ fun nbrs ↦ sunGraph_isSplit nbrs

/-- With probability `1` under `sunGraphMeasure δ` (`3 ≤ δ`), the sampled graph has exact edge
count `C(sunCliqueCard δ, 2) + δ ^ 2`. -/
theorem sunGraphMeasure_real_card_edgeSet {δ : ℕ} (hδ : 3 ≤ δ) :
    (sunGraphMeasure δ).real
        {G : SimpleGraph (SunVertex δ) | G.edgeSet.ncard = (sunCliqueCard δ).choose 2 + δ ^ 2} =
      1 :=
  sunGraphMeasure_real_eq_one_of_forall hδ fun nbrs ↦ sunGraph_edgeSet_ncard nbrs

/-- With probability `1` under `sunGraphMeasure δ` (`3 ≤ δ`), every vertex has degree at least
`δ` and some vertex has degree `δ` (so the minimum degree is `δ`). -/
theorem sunGraphMeasure_real_minDegree {δ : ℕ} (hδ : 3 ≤ δ) :
    (sunGraphMeasure δ).real
        {G : SimpleGraph (SunVertex δ) |
          (∀ v, δ ≤ (G.neighborSet v).ncard) ∧ ∃ v, (G.neighborSet v).ncard = δ} = 1 :=
  sunGraphMeasure_real_eq_one_of_forall hδ fun nbrs ↦ by
    have hmin : (sunGraph nbrs).minDegree = δ := sunGraph_minDegree_eq hδ nbrs
    refine ⟨fun v ↦ ?_, .inr ⟨0, by omega⟩, ?_⟩
    · rw [(sunGraph nbrs).ncard_neighborSet]
      exact hmin.symm.le.trans ((sunGraph nbrs).minDegree_le_degree v)
    · rw [(sunGraph nbrs).ncard_neighborSet]
      exact sunGraph_degree_inr nbrs ⟨0, by omega⟩

private lemma sunCliqueCard_eq_of_factor {δ a b c n : ℕ}
    (hfac : ((δ : ℕ) : ℝ) = 2 ^ a * 3 ^ b * 5 ^ c)
    (hlo : (n : ℝ) ≤ (δ : ℝ) * (a * 0.6931471803 + b * 1.0986122885 + c * 1.6094379123))
    (hhi : (δ : ℝ) * (a * 0.6931471808 + b * 1.0986122888 + c * 1.6094379126) < (n : ℝ) + 1) :
    sunCliqueCard δ = n := by
  rw [sunCliqueCard_def, Nat.floor_eq_iff (by positivity)]
  have hlog : Real.log ((δ : ℕ) : ℝ) = a * Real.log 2 + b * Real.log 3 + c * Real.log 5 := by
    rw [hfac, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  rw [hlog]
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hlog_lo : (a : ℝ) * 0.6931471803 + b * 1.0986122885 + c * 1.6094379123 ≤
      a * Real.log 2 + b * Real.log 3 + c * Real.log 5 := by
    gcongr; exacts [Real.log_two_gt_d9.le, Real.log_three_gt_d9.le, Real.log_five_gt_d9.le]
  have hlog_hi : (a : ℝ) * Real.log 2 + b * Real.log 3 + c * Real.log 5 ≤
      a * 0.6931471808 + b * 1.0986122888 + c * 1.6094379126 := by
    gcongr; exacts [Real.log_two_lt_d9.le, Real.log_three_lt_d9.le, Real.log_five_lt_d9.le]
  refine ⟨hlo.trans (mul_le_mul_of_nonneg_left hlog_lo (Nat.cast_nonneg _)),
    (mul_le_mul_of_nonneg_left hlog_hi (Nat.cast_nonneg _)).trans_lt hhi⟩

/-- Exact clique size at `δ = 50`: `sunCliqueCard 50 = 195`. -/
theorem sunCliqueCard_50 : sunCliqueCard 50 = 195 :=
  sunCliqueCard_eq_of_factor (a := 1) (b := 0) (c := 2) (by norm_num) (by norm_num) (by norm_num)

/-- Exact clique size at `δ = 100`: `sunCliqueCard 100 = 460`. -/
theorem sunCliqueCard_100 : sunCliqueCard 100 = 460 :=
  sunCliqueCard_eq_of_factor (a := 2) (b := 0) (c := 2) (by norm_num) (by norm_num) (by norm_num)

/-- Exact clique size at `δ = 150`: `sunCliqueCard 150 = 751`. -/
theorem sunCliqueCard_150 : sunCliqueCard 150 = 751 :=
  sunCliqueCard_eq_of_factor (a := 1) (b := 1) (c := 2) (by norm_num) (by norm_num) (by norm_num)

/-- Exact clique size at `δ = 200`: `sunCliqueCard 200 = 1059`. -/
theorem sunCliqueCard_200 : sunCliqueCard 200 = 1059 :=
  sunCliqueCard_eq_of_factor (a := 3) (b := 0) (c := 2) (by norm_num) (by norm_num) (by norm_num)

/-- Exact clique size at `δ = 1250`: `sunCliqueCard 1250 = 8913`. -/
theorem sunCliqueCard_1250 : sunCliqueCard 1250 = 8913 :=
  sunCliqueCard_eq_of_factor (a := 1) (b := 0) (c := 4) (by norm_num) (by norm_num) (by norm_num)

/-- Exact clique size at `δ = 2500`: `sunCliqueCard 2500 = 19560`. -/
theorem sunCliqueCard_2500 : sunCliqueCard 2500 = 19560 :=
  sunCliqueCard_eq_of_factor (a := 2) (b := 0) (c := 4) (by norm_num) (by norm_num) (by norm_num)

/-- Exact vertex counts of `SunVertex δ` for experimental sun graph minimum degrees
`δ ∈ {50, 100, 150, 200, 1250, 2500}`:
`50 ↦ 245`, `100 ↦ 560`, `150 ↦ 901`, `200 ↦ 1259`, `1250 ↦ 10163`, and `2500 ↦ 22060`. -/
theorem sunGraph_experimental_orders :
    Fintype.card (SunVertex 50) = 245 ∧
      Fintype.card (SunVertex 100) = 560 ∧
      Fintype.card (SunVertex 150) = 901 ∧
      Fintype.card (SunVertex 200) = 1259 ∧
      Fintype.card (SunVertex 1250) = 10163 ∧
      Fintype.card (SunVertex 2500) = 22060 := by
  rw [sunGraph_card_verts 50, sunGraph_card_verts 100, sunGraph_card_verts 150,
    sunGraph_card_verts 200, sunGraph_card_verts 1250, sunGraph_card_verts 2500,
    sunCliqueCard_50, sunCliqueCard_100, sunCliqueCard_150, sunCliqueCard_200,
    sunCliqueCard_1250, sunCliqueCard_2500]
  norm_num

/-- Every sun graph realization `sunGraph nbrs` (`3 ≤ δ`) with experimental integer weights
`IsExpWeight w` unconditionally satisfies the reciprocal-weight upper bound. -/
theorem weightedDominationNumber_nonUniform_sunGraph_of_isExpWeight {δ : ℕ} (hδ : 3 ≤ δ)
    (nbrs : SunCrossEdges δ) (w : SunVertex δ → ℝ) (hw : IsExpWeight w) :
    let _ : Nonempty (SunVertex δ) := ⟨.inr ⟨0, by omega⟩⟩
    let G := sunGraph nbrs
    let k := SimpleGraph.maxWeight w / SimpleGraph.aveWeight w
    let p := 1 - (k / ((δ : ℝ) + 1)) ^ (1 / (δ : ℝ))
    G.weightedDominationNumber w ≤
        (Fintype.card (SunVertex δ) : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : SunVertex δ, w v * (1 - p) ^ (G.degree v + 1) ∧
      (Fintype.card (SunVertex δ) : ℝ) * p * SimpleGraph.maxWeight w +
          ∑ v : SunVertex δ, w v * (1 - p) ^ (G.degree v + 1) ≤
        (1 - (δ : ℝ) * k ^ (1 / (δ : ℝ)) / ((δ : ℝ) + 1) ^ (1 + 1 / (δ : ℝ))) *
          k * SimpleGraph.univWeight w := by
  have : Nonempty (SunVertex δ) := ⟨.inr ⟨0, by omega⟩⟩
  have hminDeg : (sunGraph nbrs).minDegree = δ := sunGraph_minDegree_eq hδ nbrs
  have h1 : 1 ≤ (sunGraph nbrs).minDegree := by omega
  simpa [hminDeg] using
    weightedDominationNumber_nonUniform_of_isExpWeight (sunGraph nbrs) h1 w hw

/-- Every sun graph realization `sunGraph nbrs` (`3 ≤ δ`) with experimental integer weights
`IsExpWeight w` unconditionally satisfies the affine-inverse upper bound. -/
theorem weightedDominationNumber_inverse_sunGraph_of_isExpWeight {δ : ℕ} (hδ : 3 ≤ δ)
    (nbrs : SunCrossEdges δ) (w : SunVertex δ → ℝ) (hw : IsExpWeight w) :
    let _ : Nonempty (SunVertex δ) := ⟨.inr ⟨0, by omega⟩⟩
    let G := sunGraph nbrs
    let z := SimpleGraph.maxWeight w / SimpleGraph.minWeight w
    let q := 1 - (z / ((δ : ℝ) + 1)) ^ (1 / (δ : ℝ))
    G.weightedDominationNumber w ≤
        q * z * SimpleGraph.univWeight w +
          ∑ v : SunVertex δ, w v * (1 - q) ^ (G.degree v + 1) ∧
      q * z * SimpleGraph.univWeight w +
          ∑ v : SunVertex δ, w v * (1 - q) ^ (G.degree v + 1) ≤
        (1 - (δ : ℝ) * z ^ (1 / (δ : ℝ)) / ((δ : ℝ) + 1) ^ (1 + 1 / (δ : ℝ))) *
          z * SimpleGraph.univWeight w := by
  have : Nonempty (SunVertex δ) := ⟨.inr ⟨0, by omega⟩⟩
  have hminDeg : (sunGraph nbrs).minDegree = δ := sunGraph_minDegree_eq hδ nbrs
  have h1 : 1 ≤ (sunGraph nbrs).minDegree := by omega
  simpa [hminDeg] using
    weightedDominationNumber_inverse_of_isExpWeight (sunGraph nbrs) h1 w hw

/-- Concrete witness for the smallest sun graph model `SG(3)`: `sunCliqueCard 3 = 3`, `6` vertices,
`12` edges, `minDegree = 3`, split graph structure, and exact singleton probability
`((3.choose 3) ^ 3)⁻¹ = 1` under `sunGraphMeasure 3`. -/
theorem sunGraph_witness_three :
    let nbrs : SunCrossEdges 3 := fun _ ↦ ⟨Finset.univ, by simp [sunCliqueCard_eq_three]⟩
    let G := sunGraph nbrs
    sunCliqueCard 3 = 3 ∧ Fintype.card (SunVertex 3) = 6 ∧ G.edgeFinset.card = 12 ∧
      G.minDegree = 3 ∧ G.IsSplit ∧ (sunGraphMeasure 3).real {G} = 1 := by
  dsimp only
  let nbrs : SunCrossEdges 3 := fun _ ↦ ⟨Finset.univ, by simp [sunCliqueCard_eq_three]⟩
  refine ⟨sunCliqueCard_eq_three, ?_, ?_, sunGraph_minDegree_eq (by omega) nbrs,
    sunGraph_isSplit nbrs, ?_⟩
  · rw [sunGraph_card_verts, sunCliqueCard_eq_three]
  · rw [sunGraph_card_edgeFinset, sunCliqueCard_eq_three]; norm_num
  · rw [sunGraphMeasure_singleton (by omega) nbrs, sunCliqueCard_eq_three]; norm_num

/-- Concrete nontrivial witness in `SG(4)`: `sunCliqueCard 4 = 5`, `9` vertices, `26` edges,
`minDegree = 4`, split graph structure with genuinely proper `4`-subsets of `Fin 5` as outer
neighborhoods, non-unit singleton probability `5 ^ (-4) = 1 / 625`, and unconditional admissibility
for an experimental weight function in `{101, ..., 200}`. -/
theorem sunGraph_witness_four :
    let nbrs : SunCrossEdges 4 := fun i ↦
      ⟨Finset.univ.erase ⟨i.1, by rw [sunCliqueCard_eq_four]; omega⟩, by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          sunCliqueCard_eq_four]⟩
    let G := sunGraph nbrs
    let w : SunVertex 4 → ℝ :=
      fun x ↦ match x with | .inl u => 101 + (u.1 : ℝ) | .inr i => 180 + (i.1 : ℝ)
    sunCliqueCard 4 = 5 ∧ Fintype.card (SunVertex 4) = 9 ∧ G.edgeFinset.card = 26 ∧
      G.minDegree = 4 ∧ G.IsSplit ∧ (sunGraphMeasure 4).real {G} = 1 / 625 ∧
      IsExpWeight w ∧
      SimpleGraph.maxWeight w / SimpleGraph.minWeight w ≤ (G.minDegree : ℝ) + 1 := by
  dsimp only
  let nbrs : SunCrossEdges 4 := fun i ↦
    ⟨Finset.univ.erase ⟨i.1, by rw [sunCliqueCard_eq_four]; omega⟩, by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        sunCliqueCard_eq_four]⟩
  let G := sunGraph nbrs
  let w : SunVertex 4 → ℝ :=
    fun x ↦ match x with | .inl u => 101 + (u.1 : ℝ) | .inr i => 180 + (i.1 : ℝ)
  have hw : IsExpWeight w := by
    intro x; cases x with
    | inl u =>
      have hu : u.1 < 5 := by simpa [sunCliqueCard_eq_four] using u.2
      refine ⟨101 + u.1, by omega, by omega, ?_⟩
      dsimp only [w]; push_cast; rfl
    | inr i =>
      refine ⟨180 + i.1, by omega, by omega, ?_⟩
      dsimp only [w]; push_cast; rfl
  have hminDeg : G.minDegree = 4 := sunGraph_minDegree_eq (by omega) nbrs
  refine ⟨sunCliqueCard_eq_four, ?_, ?_, hminDeg, sunGraph_isSplit nbrs, ?_, hw, ?_⟩
  · rw [sunGraph_card_verts, sunCliqueCard_eq_four]
  · rw [sunGraph_card_edgeFinset, sunCliqueCard_eq_four]
    norm_num [Nat.choose_two_right]
  · rw [sunGraphMeasure_singleton (by omega) nbrs, sunCliqueCard_eq_four]; norm_num
  · have : Nonempty (SunVertex 4) := ⟨.inr 0⟩
    rw [hminDeg]
    exact (maxWeight_div_minWeight_lt_two_of_mem_Icc_101_200 hw.mem_Icc).le.trans (by norm_num)

end SunGraphModel

end Papers.arxiv_2203_00799
