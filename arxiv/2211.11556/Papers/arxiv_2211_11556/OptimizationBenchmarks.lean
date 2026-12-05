module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Vandenbroucque, Ezequiel Ignacio
   Rodríguez Chiacchio, Ewan Munro, "The Houdayer Algorithm: Overview, Extensions, and
   Applications", arXiv:2211.11556 (v1), https://arxiv.org/abs/2211.11556. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11556.GeneticAlgorithm
public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FinCases

/-!
# Maximum Cut, Minimum Vertex Cover, and Hausdorff Diversity Benchmarks

Combinatorial optimization formulations, zero-field `++` agreement-cluster crossover, Minimum
Vertex Cover penalty thresholds, improvement ratio, and Hamming–Hausdorff diversity metrics from
`arXiv:2211.11556v1`, proved under standard Lean axioms.

## Main declarations
- `cutFinset`, `maxCutHamiltonian`, `groundEnergy_maxCut`, `mem_groundStates_maxCut_iff_isMaxCut`,
  `signFlipBool`, `plusPlusCrossoverPair`, `gaOptimalRunWith_plusPlus_isMaxCut`.
- `coverFinset`, `coverSet`, `mvcPenalty`, `mvcBoolPenalty`, `mvcBoolPenalty_lt_iff_isVertexCover`,
  `mvcBoolPenalty_min_isVertexCover_and_card_eq`, `mvcBoolPenalty_houdayerMove_isVertexCover`.
- `gaImprovementRatio`, `sortedListMedian`, `finsetMedian`, `hammingHausdorffDist`,
  `hammingHausdorffDist_eq_hausdorffDist`, `modifiedHausdorffDist`, `prism_optimization_witness`.

## Source correspondence
- `background/background.tex` (line 24, $\mathrm{med}(P)$): `sortedListMedian`, `finsetMedian`,
  `min'_le_finsetMedian`, `finsetMedian_le_max'`, `finsetMedian_singleton`, `finsetMedian_pair`.
- `numerical_experiments/maximum_cut.tex` (Section 6.2, Remark 6.1,
  `\label{equation:maxcut_ising_formulation}`): `cutFinset`, `maxCutHamiltonian`,
  `groundEnergy_maxCut`, `plusPlusCrossoverPair`, `gaOptimalRunWith_plusPlus_isMaxCut`.
- `numerical_experiments/constrained_optimization.tex` (Section 6.3,
  `\label{equation:hausdorff_distance}`): `mvcPenalty`, `mvcBoolPenalty`, `gaImprovementRatio`,
  `hammingHausdorffDist`, `modifiedHausdorffDist`, `prism_optimization_witness`.
-/

public section
namespace Papers.arxiv_2211_11556
open Finset SimpleGraph

section MaxCutAndPlusPlus
/-- Vertex subset $\{i \in V : \omega_i = \mathrm{true}\}$ induced by `ω : V → Bool`. -/
def cutFinset {V : Type*} [Fintype V] (ω : V → Bool) : Finset V := univ.filter (ω · = true)
/-- Definitional unfolding of `cutFinset`. -/
theorem cutFinset_def {V : Type*} [Fintype V] (ω : V → Bool) :
    cutFinset ω = univ.filter (fun i ↦ ω i = true) := by rfl
/-- Membership characterization for `cutFinset ω`. -/
@[simp, grind =] theorem mem_cutFinset_iff {V : Type*} [Fintype V] (ω : V → Bool) (i : V) :
    i ∈ cutFinset ω ↔ ω i = true := by simp [cutFinset]
/-- Antiferromagnetic zero-field Ising Hamiltonian $\sum_{e \in E} \sigma_i \sigma_j$. -/
noncomputable def maxCutHamiltonian {V : Type*} [Fintype V] (G : SimpleGraph V) (ω : V → Bool) :
    ℝ := graphHamiltonian G (fun _ ↦ -1) 0 (spinReal ω)
/-- Definitional unfolding of `maxCutHamiltonian`. -/
theorem maxCutHamiltonian_def {V : Type*} [Fintype V] (G : SimpleGraph V) (ω : V → Bool) :
    maxCutHamiltonian G ω = graphHamiltonian G (fun _ ↦ -1) 0 (spinReal ω) := by rfl
/-- Explicit edge-sum formula $\mathcal{H}(\omega) = \sum_{e \in E(G)} \sigma_i \sigma_j$. -/
theorem maxCutHamiltonian_eq_sum_edges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (ω : V → Bool) :
    maxCutHamiltonian G ω = ∑ e ∈ G.edgeFinset, edgeSpinProd (spinReal ω) e := by
  rw [maxCutHamiltonian_def, graphHamiltonian_def, graphHamiltonianQuad_def,
    graphHamiltonianLin_zero_field, add_zero]; simp [sum_neg_distrib]
section CutBridge
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
/-- Exact Maximum Cut energy identity $\mathcal{H}(\omega) = |E(G)| - 2\,|E(A, A^c)|$. -/
theorem maxCutHamiltonian_eq_card_sub_two_mul_cutEdgeCount (ω : V → Bool) :
    maxCutHamiltonian G ω =
      (G.edgeFinset.card : ℝ) - 2 * (G.cutEdgeCount (cutFinset ω) (cutFinset ω)ᶜ : ℝ) := by
  have hb (a b : Bool) : ProbabilityTheory.isingSpin a * ProbabilityTheory.isingSpin b =
      1 - 2 * (if (a != b) = true then (1 : ℝ) else 0) := by
    cases a <;> cases b <;> simp <;> norm_num
  have hsymm (u v : V) : (ω u != ω v) = (ω v != ω u) := by cases ω u <;> cases ω v <;> rfl
  have hterm : ∀ e ∈ G.edgeFinset, edgeSpinProd (spinReal ω) e =
      1 - 2 * (if Sym2.lift ⟨fun u v ↦ ω u != ω v, hsymm⟩ e = true then (1 : ℝ) else 0) := by
    intro e _; induction e using Sym2.ind with | _ u v =>
      simp only [edgeSpinProd_mk, spinReal_apply, Sym2.lift_mk]; exact hb (ω u) (ω v)
  have hcut : (G.edgeFinset.filter
      (fun e ↦ Sym2.lift ⟨fun u v ↦ ω u != ω v, hsymm⟩ e = true)).card =
        G.cutEdgeCount (cutFinset ω) (cutFinset ω)ᶜ := by
    rw [G.cutEdgeCount_eq_card_edgeFinset_between disjoint_compl_right]
    refine congrArg card (Finset.ext fun e ↦ ?_); induction e using Sym2.ind with | _ u v =>
      simp only [mem_filter, mem_edgeFinset, mem_edgeSet, between_adj, coe_compl,
        Set.mem_compl_iff, mem_coe, mem_cutFinset_iff, Sym2.lift_mk]
      cases ω u <;> cases ω v <;> simp
  rw [maxCutHamiltonian_eq_sum_edges, sum_congr rfl hterm, sum_sub_distrib, sum_const,
    nsmul_eq_mul, mul_one, ← mul_sum, sum_boole, hcut]
/-- Ground-state energy of `G` at `J = -1, h = 0` equals $|E(G)| - 2\,\mathrm{maxCutSize}(G)$. -/
theorem groundEnergy_maxCut : groundEnergy G (fun _ ↦ -1) 0 =
    (G.edgeFinset.card : ℝ) - 2 * (G.maxCutSize : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, Y, hmax⟩ := G.exists_isMaxCut
    rcases (G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mp hmax with ⟨hbip, hcut⟩
    have hle := groundEnergy_le G (fun _ ↦ -1) 0 (fun i ↦ decide (i ∈ X))
    rwa [← maxCutHamiltonian_def, maxCutHamiltonian_eq_card_sub_two_mul_cutEdgeCount,
      show cutFinset (fun i ↦ decide (i ∈ X)) = X by ext i; simp, hbip.compl_eq, hcut] at hle
  · obtain ⟨ω, hω⟩ := exists_groundState G (fun _ ↦ -1) 0
    rw [← hω, ← maxCutHamiltonian_def, maxCutHamiltonian_eq_card_sub_two_mul_cutEdgeCount]
    linarith [show (G.cutEdgeCount (cutFinset ω) (cutFinset ω)ᶜ : ℝ) ≤ G.maxCutSize by
      exact_mod_cast G.cutEdgeCount_compl_le_maxCutSize (cutFinset ω)]
/-- `ω ∈ groundStates G (fun _ ↦ -1) 0` iff `(cutFinset ω, (cutFinset ω)ᶜ)` is a maximum cut. -/
theorem mem_groundStates_maxCut_iff_isMaxCut (ω : V → Bool) :
    ω ∈ groundStates G (fun _ ↦ -1) 0 ↔ G.IsMaxCut (cutFinset ω) (cutFinset ω)ᶜ := by
  rw [mem_groundStates_iff, ← maxCutHamiltonian_def,
    maxCutHamiltonian_eq_card_sub_two_mul_cutEdgeCount, groundEnergy_maxCut,
    G.isMaxCut_iff_cutEdgeCount_eq_maxCutSize]
  refine ⟨fun h ↦ ⟨isBipartition_compl _, ?_⟩, fun ⟨_, hcut⟩ ↦ by rw [hcut]⟩
  exact_mod_cast (by linarith : (G.cutEdgeCount (cutFinset ω) (cutFinset ω)ᶜ : ℝ) = G.maxCutSize)
end CutBridge
/-- Simultaneous Boolean negation of a pair `p` of configurations on a vertex subset `S`. -/
noncomputable def signFlipBool {V : Type*} (p : (V → Bool) × (V → Bool)) (S : Finset V) :
    (V → Bool) × (V → Bool) := let _ := Classical.decEq V
  (fun i ↦ if i ∈ S then !p.1 i else p.1 i, fun i ↦ if i ∈ S then !p.2 i else p.2 i)
/-- Definitional unfolding of `signFlipBool` for an arbitrary `DecidableEq V` instance. -/
theorem signFlipBool_def {V : Type*} [DecidableEq V] (p : (V → Bool) × (V → Bool))
    (S : Finset V) : signFlipBool p S =
      (fun i ↦ if i ∈ S then !p.1 i else p.1 i, fun i ↦ if i ∈ S then !p.2 i else p.2 i) := by
  ext i <;> dsimp only [signFlipBool] <;> split_ifs <;> rfl
/-- First component of `signFlipBool p S` at site `i`. -/
@[simp, grind =] theorem signFlipBool_fst_apply {V : Type*} [DecidableEq V]
    (p : (V → Bool) × (V → Bool)) (S : Finset V) (i : V) :
    (signFlipBool p S).1 i = if i ∈ S then !p.1 i else p.1 i := by rw [signFlipBool_def]
/-- Second component of `signFlipBool p S` at site `i`. -/
@[simp, grind =] theorem signFlipBool_snd_apply {V : Type*} [DecidableEq V]
    (p : (V → Bool) × (V → Bool)) (S : Finset V) (i : V) :
    (signFlipBool p S).2 i = if i ∈ S then !p.2 i else p.2 i := by rw [signFlipBool_def]
/-- `spinReal` intertwines `signFlipBool` with `signFlipMove`. -/
theorem spinReal_signFlipBool {V : Type*} (p : (V → Bool) × (V → Bool)) (S : Finset V) :
    (spinReal (signFlipBool p S).1, spinReal (signFlipBool p S).2) =
      signFlipMove (spinReal p.1, spinReal p.2) S := by
  classical
  ext i <;> simp only [spinReal_apply, signFlipBool_fst_apply, signFlipBool_snd_apply,
    signFlipMove_fst_apply, signFlipMove_snd_apply]
  · split_ifs <;> [cases p.1 i <;> simp; rfl]
  · split_ifs <;> [cases p.2 i <;> simp; rfl]
section PlusPlusPool
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
/-- Zero-field `++` crossover pool flipping subsets of `agreeClusters` and `houdayerClusters`. -/
noncomputable def plusPlusCrossoverPair (p : (V → Bool) × (V → Bool)) : Finset (V → Bool) :=
  let _ := Classical.decEq V; let _ := Classical.decEq (V → Bool)
  (agreeClusters G p).powerset.biUnion fun Tpos ↦ (houdayerClusters G p).powerset.biUnion
    fun Tneg ↦ let S := Tpos.biUnion id ∪ Tneg.biUnion id
      {(signFlipBool p S).1, (signFlipBool p S).2}
/-- Definitional unfolding of `plusPlusCrossoverPair` for explicit `DecidableEq` instances. -/
theorem plusPlusCrossoverPair_def [instV : DecidableEq V] [instF : DecidableEq (V → Bool)]
    (p : (V → Bool) × (V → Bool)) : plusPlusCrossoverPair G p =
      (agreeClusters G p).powerset.biUnion fun Tpos ↦ (houdayerClusters G p).powerset.biUnion
        fun Tneg ↦ let S := Tpos.biUnion id ∪ Tneg.biUnion id
          {(signFlipBool p S).1, (signFlipBool p S).2} := by
  dsimp only [plusPlusCrossoverPair]; cases Subsingleton.elim (Classical.decEq V) instV
  cases Subsingleton.elim (Classical.decEq (V → Bool)) instF; rfl
/-- Membership characterization for `plusPlusCrossoverPair G p`. -/
@[simp, grind =] theorem mem_plusPlusCrossoverPair_iff [DecidableEq V]
    (p : (V → Bool) × (V → Bool)) (ω : V → Bool) :
    ω ∈ plusPlusCrossoverPair G p ↔ ∃ Tpos ⊆ agreeClusters G p, ∃ Tneg ⊆ houdayerClusters G p,
      ω = (signFlipBool p (Tpos.biUnion id ∪ Tneg.biUnion id)).1 ∨
        ω = (signFlipBool p (Tpos.biUnion id ∪ Tneg.biUnion id)).2 := by
  classical
  rw [plusPlusCrossoverPair_def]; simp only [mem_biUnion, mem_powerset, mem_insert, mem_singleton]
/-- Generalized Houdayer crossover `genCrossoverPair` is contained in `plusPlusCrossoverPair`. -/
theorem genCrossoverPair_subset_plusPlusCrossoverPair (p : (V → Bool) × (V → Bool)) :
    genCrossoverPair G p ⊆ plusPlusCrossoverPair G p := by
  classical
  intro ω hω; rcases (mem_genCrossoverPair_iff G p ω).mp hω with ⟨Tneg, hTneg, hω_eq⟩
  have heq : signFlipBool p ((∅ : Finset (Finset V)).biUnion id ∪ Tneg.biUnion id) =
      houdayerMove p Tneg := by
    rw [biUnion_empty, empty_union, signFlipBool_def, houdayerMove_eq_not_bool hTneg]
  exact (mem_plusPlusCrossoverPair_iff G p ω).mpr
    ⟨∅, empty_subset _, Tneg, hTneg, heq.symm ▸ hω_eq⟩
private lemma agreeClusters_spinReal (p : (V → Bool) × (V → Bool)) :
    agreeClusters G (spinReal p.1, spinReal p.2) = agreeClusters G p := by
  have heq (u : V) : spinReal p.1 u = spinReal p.2 u ↔ p.1 u = p.2 u := by
    simp only [spinReal_apply]; cases p.1 u <;> cases p.2 u <;> simp <;> norm_num
  have hG : agreeGraph G (spinReal p.1, spinReal p.2) = agreeGraph G p := by
    ext u v; simp only [agreeGraph_adj, heq]
  ext C; rw [mem_agreeClusters_iff_component, mem_agreeClusters_iff_component]
  simp only [heq]; rw [hG]
/-- Zero-field ground-state preservation for `plusPlusCrossoverPair`. -/
theorem plusPlusCrossoverPair_subset_groundStates_zero_field [DecidableEq V] (J : Sym2 V → ℝ)
    {p : (V → Bool) × (V → Bool)} (hp1 : p.1 ∈ groundStates G J 0)
    (hp2 : p.2 ∈ groundStates G J 0) : plusPlusCrossoverPair G p ⊆ groundStates G J 0 := by
  intro ω hω; rw [mem_groundStates_iff] at hp1 hp2 ⊢
  rcases (mem_plusPlusCrossoverPair_iff G p ω).mp hω with ⟨Tpos, hpos, Tneg, hneg, hω_eq⟩
  set S := Tpos.biUnion id ∪ Tneg.biUnion id
  have his (η : V → Bool) : IsAlphabetConfig (-1) 1 (spinReal η) := fun i ↦ by
    cases h : η i <;> simp [h]
  have hcons := graphHamiltonian_signFlipMove_add_zero_field G J 1 (spinReal p.1, spinReal p.2)
    (his p.1) (his p.2) ((agreeClusters_spinReal G p).symm ▸ hpos)
    ((houdayerClusters_spinReal G p).symm ▸ hneg)
  dsimp only at hcons; rw [← congrArg Prod.fst (spinReal_signFlipBool p S),
    ← congrArg Prod.snd (spinReal_signFlipBool p S)] at hcons
  have h1 := groundEnergy_le G J 0 (signFlipBool p S).1
  have h2 := groundEnergy_le G J 0 (signFlipBool p S).2
  rcases hω_eq with rfl | rfl <;> exact le_antisymm (by linarith) (by assumption)
/-- Iterated `gaOptimalRunWith G plusPlusCrossoverPair N P₀` stays inside `groundStates G J 0`. -/
theorem gaOptimalRunWith_plusPlus_subset_groundStates_zero_field [DecidableEq V] (J : Sym2 V → ℝ)
    (N : ℕ) {P₀ : Finset (V → Bool)} (hP₀ : P₀ ⊆ groundStates G J 0) :
    gaOptimalRunWith G plusPlusCrossoverPair N P₀ ⊆ groundStates G J 0 := by
  rw [gaOptimalRunWith_def]; induction N with
  | zero => simpa using hP₀
  | succ N ih =>
    classical
    rw [Function.iterate_succ_apply', gaOptimalStepWith_def]; intro ω hω
    refine (mem_union.mp hω).elim (fun h ↦ ih h) fun hcross ↦ ?_
    rcases (mem_pairCrossoverPool_iff G plusPlusCrossoverPair _ ω).mp hcross with ⟨p, hp, hωp⟩
    rcases (mem_gaPairs_iff _ p).mp hp with ⟨hp1, hp2, _⟩
    exact plusPlusCrossoverPair_subset_groundStates_zero_field G J (ih hp1) (ih hp2) hωp
/-- Iterated `gaOptimalRunWith` with `plusPlusCrossoverPair` preserves `G.IsMaxCut` solutions. -/
theorem gaOptimalRunWith_plusPlus_isMaxCut [DecidableEq V] [DecidableRel G.Adj] (N : ℕ)
    {P₀ : Finset (V → Bool)} (hP₀ : ∀ ω ∈ P₀, G.IsMaxCut (cutFinset ω) (cutFinset ω)ᶜ) :
    ∀ ω ∈ gaOptimalRunWith G plusPlusCrossoverPair N P₀,
      G.IsMaxCut (cutFinset ω) (cutFinset ω)ᶜ :=
  fun ω hω ↦ (mem_groundStates_maxCut_iff_isMaxCut G ω).mp
    (gaOptimalRunWith_plusPlus_subset_groundStates_zero_field G (fun _ ↦ -1) N
      (fun η hη ↦ (mem_groundStates_maxCut_iff_isMaxCut G η).mpr (hP₀ η hη)) hω)
end PlusPlusPool
end MaxCutAndPlusPlus

section MinimumVertexCover
/-- Finite vertex subset $\{i \in V : \omega_i = \mathrm{true}\}$ selected by `ω : V → Bool`. -/
def coverFinset {V : Type*} [Fintype V] (ω : V → Bool) : Finset V := univ.filter (ω · = true)
/-- Definitional unfolding of `coverFinset`. -/
theorem coverFinset_def {V : Type*} [Fintype V] (ω : V → Bool) :
    coverFinset ω = univ.filter (fun i ↦ ω i = true) := by rfl
/-- Membership characterization for `coverFinset ω`. -/
@[simp, grind =] theorem mem_coverFinset_iff {V : Type*} [Fintype V] (ω : V → Bool) (i : V) :
    i ∈ coverFinset ω ↔ ω i = true := by simp [coverFinset]
/-- Set of vertices $\{i \in V : \omega_i = \mathrm{true}\}$ selected by `ω : V → Bool`. -/
def coverSet {V : Type*} (ω : V → Bool) : Set V := {i | ω i = true}
/-- Definitional unfolding of `coverSet`. -/
theorem coverSet_def {V : Type*} (ω : V → Bool) : coverSet ω = {i | ω i = true} := by rfl
/-- Membership characterization for `coverSet ω`. -/
@[simp, grind =] theorem mem_coverSet_iff {V : Type*} (ω : V → Bool) (i : V) :
    i ∈ coverSet ω ↔ ω i = true := by rfl
/-- Coercing `coverFinset ω` to `Set V` equals `coverSet ω`. -/
@[simp, grind =] theorem coe_coverFinset {V : Type*} [Fintype V] (ω : V → Bool) :
    (coverFinset ω : Set V) = coverSet ω := by ext i; simp
/-- Pairwise coupling `mvcCoupling G P` representing `mvcPenalty G P` as a graph Hamiltonian. -/
noncomputable def mvcCoupling {V : Type*} (G : SimpleGraph V) (P : ℝ) (e : Sym2 V) : ℝ :=
  let _ := Classical.propDecidable (e ∈ G.edgeSet); if e ∈ G.edgeSet then -P else 0
/-- Unfolding of `mvcCoupling` with an explicit decidability instance. -/
theorem mvcCoupling_apply {V : Type*} (G : SimpleGraph V) (P : ℝ) (e : Sym2 V)
    [inst : Decidable (e ∈ G.edgeSet)] : mvcCoupling G P e = if e ∈ G.edgeSet then -P else 0 := by
  dsimp only [mvcCoupling]; cases Subsingleton.elim (Classical.propDecidable _) inst; rfl
section MvcOnGraph
variable {V : Type*} [Fintype V] (G : SimpleGraph V)
/-- Minimum Vertex Cover penalty $\sum_i x_i + P \sum_{(i,j) \in E} (1 - x_i)(1 - x_j)$. -/
noncomputable def mvcPenalty (P : ℝ) (x : V → ℝ) : ℝ := let _ := Classical.decRel G.Adj
  (∑ i : V, x i) + P * ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun i j ↦ (1 - x i) * (1 - x j), fun _ _ ↦ mul_comm _ _⟩ e
/-- Definitional unfolding of `mvcPenalty` for an arbitrary `Fintype G.edgeSet` instance. -/
theorem mvcPenalty_def [Fintype G.edgeSet] (P : ℝ) (x : V → ℝ) : mvcPenalty G P x =
    (∑ i : V, x i) + P * ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j ↦ (1 - x i) * (1 - x j), fun _ _ ↦ mul_comm _ _⟩ e := by
  classical
  dsimp only [mvcPenalty]; congr 3; exact congrArg (@edgeFinset V G) (Subsingleton.elim _ _)
/-- Boolean MVC penalty evaluating `mvcPenalty G P` on `spinVecToAlphabetVec 0 1`. -/
noncomputable def mvcBoolPenalty (P : ℝ) (ω : V → Bool) : ℝ :=
  mvcPenalty G P (spinVecToAlphabetVec 0 1 ω)
/-- Definitional unfolding of `mvcBoolPenalty`. -/
theorem mvcBoolPenalty_def (P : ℝ) (ω : V → Bool) :
    mvcBoolPenalty G P ω = mvcPenalty G P (spinVecToAlphabetVec 0 1 ω) := by rfl
/-- Linear field $h_i = P \deg_G(i) - 1$ representing `mvcPenalty G P` as a graph Hamiltonian. -/
noncomputable def mvcField (P : ℝ) (i : V) : ℝ :=
  let _ := Classical.decRel G.Adj; P * (G.degree i : ℝ) - 1
/-- Unfolding of `mvcField` for an arbitrary `DecidableRel G.Adj` instance. -/
theorem mvcField_apply [DecidableRel G.Adj] (P : ℝ) (i : V) :
    mvcField G P i = P * (G.degree i : ℝ) - 1 := by
  dsimp only [mvcField]; congr 2
  exact congrArg (fun inst ↦ (@degree V G i inst : ℝ)) (Subsingleton.elim _ _)
/-- Constant energy offset $P\,|E(G)|$ representing `mvcPenalty G P` as a graph Hamiltonian. -/
noncomputable def mvcConst (P : ℝ) : ℝ :=
  let _ := Classical.decRel G.Adj; P * (G.edgeFinset.card : ℝ)
/-- Unfolding of `mvcConst` for an arbitrary `Fintype G.edgeSet` instance. -/
theorem mvcConst_def [Fintype G.edgeSet] (P : ℝ) : mvcConst G P = P * (G.edgeFinset.card : ℝ) := by
  classical
  dsimp only [mvcConst]; exact congrArg (fun s : Finset (Sym2 V) ↦ P * (s.card : ℝ))
    (congrArg (@edgeFinset V G) (Subsingleton.elim _ _))
private lemma sum_edgeFinset_endpoints [DecidableRel G.Adj] (x : V → ℝ) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ x i + x j, fun _ _ ↦ add_comm _ _⟩ e =
      ∑ i : V, (G.degree i : ℝ) * x i := by
  classical
  trans ∑ e ∈ G.edgeFinset, ∑ i : V, if i ∈ e then x i else 0
  · refine sum_congr rfl fun e he ↦ ?_; induction e using Sym2.ind with | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he))
      rw [Sym2.lift_mk, ← sum_filter, show (univ.filter (· ∈ s(u, v))) = {u, v} by
        ext i; simp [Sym2.mem_iff], sum_pair huv]
  · rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← G.card_incidenceFinset_eq_degree i]
    exact congrArg (fun s : Finset (Sym2 V) ↦ (s.card : ℝ) * x i)
      (Finset.ext fun e ↦ by simp [incidenceSet, and_comm])
/-- Graph-Hamiltonian decomposition `mvcPenalty G P x = graphHamiltonian ... x + mvcConst G P`. -/
theorem mvcPenalty_eq_graphHamiltonian_add_const (P : ℝ) (x : V → ℝ) :
    mvcPenalty G P x = graphHamiltonian G (mvcCoupling G P) (mvcField G P) x + mvcConst G P := by
  classical
  have hexp : ∀ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun i j ↦ (1 - x i) * (1 - x j), fun _ _ ↦ mul_comm _ _⟩ e =
        1 - Sym2.lift ⟨fun i j ↦ x i + x j, fun _ _ ↦ add_comm _ _⟩ e + edgeSpinProd x e := by
    intro e _; induction e using Sym2.ind with | _ i j => simp [edgeSpinProd_mk]; ring
  have hcoupl (e) (he : e ∈ G.edgeFinset) :
      mvcCoupling G P e * edgeSpinProd x e = -P * edgeSpinProd x e := by
    have hem := G.mem_edgeFinset.mp he; rw [mvcCoupling_apply]; simp [hem]
  have hlin : ∑ i : V, mvcField G P i * x i = ∑ i : V, (P * ((G.degree i : ℝ) * x i) - x i) :=
    sum_congr rfl fun i _ ↦ by rw [mvcField_apply]; ring
  rw [mvcPenalty_def, sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, sum_const,
    nsmul_eq_mul, mul_one, sum_edgeFinset_endpoints, graphHamiltonian_def,
    graphHamiltonianQuad_def, sum_congr rfl hcoupl, ← mul_sum, graphHamiltonianLin_def, hlin,
    sum_sub_distrib, ← mul_sum, mvcConst_def]; ring
/-- Affine Ising conversion of `mvcBoolPenalty` to a `{-1, +1}` Ising Hamiltonian plus offset. -/
theorem mvcBoolPenalty_eq_ising (P : ℝ) (ω : V → Bool) : mvcBoolPenalty G P ω =
    graphHamiltonian G (alphabetCoupling 0 1 (mvcCoupling G P))
      (alphabetField G (mvcCoupling G P) (mvcField G P) 0 1) (spinReal ω) +
      (alphabetConstShift G (mvcCoupling G P) (mvcField G P) 0 1 + mvcConst G P) := by
  rw [mvcBoolPenalty_def, mvcPenalty_eq_graphHamiltonian_add_const, spinVecToAlphabetVec_def,
    graphHamiltonian_spinToAlphabet, add_assoc]
/-- Combinatorial evaluation of `mvcBoolPenalty`: cover size plus `P` times uncovered edges. -/
theorem mvcBoolPenalty_eq_card_add_uncovered [DecidableEq V] [DecidableRel G.Adj] (P : ℝ)
    (ω : V → Bool) : mvcBoolPenalty G P ω = ((coverFinset ω).card : ℝ) +
      P * ((G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, ω v = false)).card : ℝ) := by
  have h01 (i : V) : spinVecToAlphabetVec 0 1 ω i = if ω i = true then 1 else 0 := by
    cases h : ω i <;> simp [h]
  rw [mvcBoolPenalty_def, mvcPenalty_def]; simp_rw [h01]
  rw [show (∑ i : V, if ω i = true then (1 : ℝ) else 0) = (coverFinset ω).card by
    rw [coverFinset_def, card_filter]; push_cast; rfl]; congr 2
  rw [card_filter]; push_cast; refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v =>
    simp only [Sym2.lift_mk, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
    cases ω u <;> cases ω v <;> norm_num
/-- `coverSet ω` is a vertex cover of `G` iff no edge has both endpoints assigned `false`. -/
theorem isVertexCover_coverSet_iff_filter_eq_empty [DecidableEq V] [DecidableRel G.Adj]
    (ω : V → Bool) :
    G.IsVertexCover (coverSet ω) ↔ G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, ω v = false) = ∅ := by
  rw [filter_eq_empty_iff]; refine ⟨fun hc e he hall ↦ ?_, fun hemp u v hadj ↦ ?_⟩
  · induction e using Sym2.ind with | _ u v =>
      exact (hc (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he))).elim
        (fun hu ↦ Bool.false_ne_true ((hall u (Sym2.mem_mk_left u v)).symm.trans hu))
        (fun hv ↦ Bool.false_ne_true ((hall v (Sym2.mem_mk_right u v)).symm.trans hv))
  · have hnot := hemp (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj))
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, not_and_or] at hnot
    exact hnot.imp Bool.eq_true_of_not_eq_false Bool.eq_true_of_not_eq_false
/-- On any vertex cover `coverSet ω`, `mvcBoolPenalty G P ω` equals `(coverFinset ω).card`. -/
theorem mvcBoolPenalty_of_isVertexCover (P : ℝ) {ω : V → Bool}
    (hc : G.IsVertexCover (coverSet ω)) : mvcBoolPenalty G P ω = ((coverFinset ω).card : ℝ) := by
  classical
  simp [mvcBoolPenalty_eq_card_add_uncovered,
    (isVertexCover_coverSet_iff_filter_eq_empty G ω).mp hc]
/-- For `0 ≤ P`, `mvcBoolPenalty G P ω` is nonnegative for every Boolean configuration `ω`. -/
theorem mvcBoolPenalty_nonneg {P : ℝ} (hP : 0 ≤ P) (ω : V → Bool) : 0 ≤ mvcBoolPenalty G P ω := by
  classical
  rw [mvcBoolPenalty_eq_card_add_uncovered]; positivity
/-- Exactness of the MVC penalty for `1 < P`: any global minimizer achieves `G.vertexCoverNum`. -/
theorem mvcBoolPenalty_min_isVertexCover_and_card_eq {P : ℝ} (hP : 1 < P) {ω : V → Bool}
    (hmin : ∀ η : V → Bool, mvcBoolPenalty G P ω ≤ mvcBoolPenalty G P η) :
    G.IsVertexCover (coverSet ω) ∧ ((coverFinset ω).card : ℕ∞) = G.vertexCoverNum := by
  classical
  have hc : G.IsVertexCover (coverSet ω) := by
    rw [isVertexCover_coverSet_iff_filter_eq_empty]; by_contra hne
    obtain ⟨e₀, he₀⟩ := nonempty_iff_ne_empty.mpr hne
    induction e₀ using Sym2.ind with | _ u v =>
      have huv_mem := he₀; rw [mem_filter] at he₀; let η : V → Bool := Function.update ω u true
      have hcard_η : (coverFinset η).card = (coverFinset ω).card + 1 := by
        rw [show coverFinset η = insert u (coverFinset ω) by
          ext x; by_cases hxu : x = u <;> simp [η, hxu],
          card_insert_of_notMem (by simp [he₀.2 u (Sym2.mem_mk_left u v)])]
      have hssub : G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, η w = false) ⊂
          G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, ω w = false) := by
        refine ssubset_iff_of_subset ?_ |>.mpr ⟨s(u, v), huv_mem, fun h ↦ Bool.false_ne_true
          (((mem_filter.mp h).2 u (Sym2.mem_mk_left u v)).symm.trans
            (Function.update_self u true ω))⟩
        intro e he; rw [mem_filter] at he ⊢; refine ⟨he.1, fun w hw ↦ ?_⟩
        have hwu : w ≠ u := fun hwu ↦ Bool.false_ne_true ((he.2 w hw).symm.trans
          (by subst hwu; exact Function.update_self w true ω))
        simpa [η, Function.update_of_ne hwu] using he.2 w hw
      have hle_pen := hmin η
      rw [mvcBoolPenalty_eq_card_add_uncovered G P ω, mvcBoolPenalty_eq_card_add_uncovered G P η,
        hcard_η] at hle_pen; push_cast at hle_pen
      nlinarith [show ((G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, η w = false)).card : ℝ) + 1 ≤
        (G.edgeFinset.filter (fun e ↦ ∀ w ∈ e, ω w = false)).card by
        exact_mod_cast Nat.succ_le_of_lt (card_lt_card hssub)]
  refine ⟨hc, le_antisymm ?_
    (by rw [← Set.encard_coe_eq_coe_finsetCard, coe_coverFinset]; exact hc.vertexCoverNum_le)⟩
  obtain ⟨s, hs_card, hs_cov⟩ := vertexCoverNum_exists G
  let η : V → Bool := fun i ↦ @decide (i ∈ s) (Classical.propDecidable _)
  have hs_eq : coverSet η = s := by ext i; simp [η, coverSet]
  have hle := hmin η; rw [mvcBoolPenalty_of_isVertexCover G P hc,
    mvcBoolPenalty_of_isVertexCover G P (hs_eq ▸ hs_cov)] at hle
  rw [← hs_card, ← hs_eq, ← coe_coverFinset, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (by exact_mod_cast hle : (coverFinset ω).card ≤ (coverFinset η).card)
/-- Feasibility threshold: when `|V| < P`, `mvcBoolPenalty G P ω < P ↔ G.IsVertexCover`. -/
theorem mvcBoolPenalty_lt_iff_isVertexCover {P : ℝ} (hP : (Fintype.card V : ℝ) < P)
    (ω : V → Bool) : mvcBoolPenalty G P ω < P ↔ G.IsVertexCover (coverSet ω) := by
  classical
  refine ⟨fun hlt ↦ ?_, fun hc ↦ (mvcBoolPenalty_of_isVertexCover G P hc).trans_lt
    (lt_of_le_of_lt (by exact_mod_cast card_le_univ (coverFinset ω)) hP)⟩
  rw [isVertexCover_coverSet_iff_filter_eq_empty]; by_contra hne
  rw [mvcBoolPenalty_eq_card_add_uncovered] at hlt
  nlinarith [show (1 : ℝ) ≤ (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, ω v = false)).card by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hne),
    lt_of_le_of_lt (Nat.cast_nonneg _) hP, (Nat.cast_nonneg (coverFinset ω).card : (0 : ℝ) ≤ _)]
/-- Constrained Houdayer feasibility for MVC below `P + G.vertexCoverNum.toNat`. -/
theorem mvcBoolPenalty_houdayerMove_isVertexCover {P : ℝ} (hP : (Fintype.card V : ℝ) < P)
    {p : (V → Bool) × (V → Bool)} {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p)
    (hlt : mvcBoolPenalty G P p.1 + mvcBoolPenalty G P p.2 < P + (G.vertexCoverNum.toNat : ℝ)) :
    G.IsVertexCover (coverSet (houdayerMove p T).1) ∧
      G.IsVertexCover (coverSet (houdayerMove p T).2) := by
  by_cases hV : Nonempty V; swap
  · rw [not_nonempty_iff] at hV; exact ⟨fun u _ _ ↦ hV.elim u, fun u _ _ ↦ hV.elim u⟩
  classical
  set J := mvcCoupling G P; set h := mvcField G P; set c := mvcConst G P
  have hmin_eq : groundEnergy G (alphabetCoupling 0 1 J) (alphabetField G J h 0 1) +
      (alphabetConstShift G J h 0 1 + c) = (G.vertexCoverNum.toNat : ℝ) := by
    obtain ⟨ω₀, hω₀⟩ := exists_groundState G (alphabetCoupling 0 1 J) (alphabetField G J h 0 1)
    have h1P : 1 < P := lt_of_le_of_lt (by exact_mod_cast Fintype.card_pos) hP
    have hmin_ω₀ (η : V → Bool) : mvcBoolPenalty G P ω₀ ≤ mvcBoolPenalty G P η := by
      rw [mvcBoolPenalty_eq_ising G P ω₀, mvcBoolPenalty_eq_ising G P η, hω₀]
      linarith [groundEnergy_le G (alphabetCoupling 0 1 J) (alphabetField G J h 0 1) η]
    rcases mvcBoolPenalty_min_isVertexCover_and_card_eq G h1P hmin_ω₀ with ⟨hc₀, hcard₀⟩
    have hpen₀ := mvcBoolPenalty_of_isVertexCover G P hc₀; rw [mvcBoolPenalty_eq_ising G P ω₀,
      hω₀] at hpen₀
    rw [show G.vertexCoverNum.toNat = (coverFinset ω₀).card by rw [← hcard₀]; rfl, ← hpen₀]
  have hp1 : mvcBoolPenalty G P p.1 = _ := mvcPenalty_eq_graphHamiltonian_add_const G P _
  have hp2 : mvcBoolPenalty G P p.2 = _ := mvcPenalty_eq_graphHamiltonian_add_const G P _
  rcases constrained_optimization_alphabet G J h 0 1 (P - c) hT (by linarith) with ⟨ho1, ho2⟩
  exact ⟨(mvcBoolPenalty_lt_iff_isVertexCover G hP _).mp
      (by rw [mvcBoolPenalty_def, mvcPenalty_eq_graphHamiltonian_add_const]; linarith),
    (mvcBoolPenalty_lt_iff_isVertexCover G hP _).mp
      (by rw [mvcBoolPenalty_def, mvcPenalty_eq_graphHamiltonian_add_const]; linarith)⟩
end MvcOnGraph
/-- Improvement ratio `(hInit - hFinal) / hInit` between initial and final pool minima. -/
noncomputable def gaImprovementRatio (hInit hFinal : ℝ) : ℝ := (hInit - hFinal) / hInit
/-- Definitional unfolding of `gaImprovementRatio`. -/
theorem gaImprovementRatio_def (hInit hFinal : ℝ) :
    gaImprovementRatio hInit hFinal = (hInit - hFinal) / hInit := by rfl
/-- Quotient identity `1 - hFinal / hInit = gaImprovementRatio hInit hFinal` when `hInit ≠ 0`. -/
theorem one_sub_div_eq_gaImprovementRatio {hInit : ℝ} (h_ne : hInit ≠ 0) (hFinal : ℝ) :
    1 - hFinal / hInit = gaImprovementRatio hInit hFinal := by
  rw [gaImprovementRatio_def, sub_div, div_self h_ne]
/-- Whenever `0 ≤ hFinal ≤ hInit` and `0 < hInit`, `gaImprovementRatio` lies in `Set.Icc 0 1`. -/
theorem gaImprovementRatio_mem_Icc {hInit hFinal : ℝ} (hnonneg : 0 ≤ hFinal)
    (hle : hFinal ≤ hInit) (hpos : 0 < hInit) : gaImprovementRatio hInit hFinal ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (sub_nonneg.mpr hle) hpos.le, (div_le_one hpos).mpr (by linarith)⟩
/-- Improvement ratio of `gaRun` lies in `Set.Icc 0 1` when `0 ≤ groundEnergy G J h`. -/
theorem gaImprovementRatio_gaRun_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) {k : ℕ} (hk : 0 < k)
    (crossover : SimpleGraph V → (V → Bool) × (V → Bool) → Finset (V → Bool))
    (mutate : (V → Bool) → Finset (V → Bool)) (N : ℕ) {P₀ : Finset (V → Bool)}
    (hP₀ : P₀.Nonempty) (hge : 0 ≤ groundEnergy G J h) (hpos : 0 < poolMinEnergy G J h P₀ hP₀) :
    gaImprovementRatio (poolMinEnergy G J h P₀ hP₀)
      (poolMinEnergy G J h (gaRun G J h k crossover mutate N P₀)
        (gaRun_nonempty G J h hk crossover mutate N hP₀)) ∈ Set.Icc 0 1 := by
  obtain ⟨ω, _, hω_eq⟩ := exists_mem_poolMinEnergy_eq G J h
    (gaRun_nonempty G J h hk crossover mutate N hP₀)
  exact gaImprovementRatio_mem_Icc (hω_eq ▸ hge.trans (groundEnergy_le G J h ω))
    (poolMinEnergy_gaRun_le G J h hk crossover mutate N hP₀) hpos
end MinimumVertexCover

section HausdorffMetrics
/-- Median of a sorted real list `L` (`0` on `[]`). -/
noncomputable def sortedListMedian (L : List ℝ) : ℝ :=
  if h : 0 < L.length then
    if L.length % 2 = 1 then L[L.length / 2]'(Nat.div_lt_self h (by decide))
    else (L[L.length / 2 - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.div_lt_self h (by decide))) + L[L.length / 2]'(Nat.div_lt_self h (by decide))) / 2
  else 0
/-- Definitional unfolding of `sortedListMedian`. -/
theorem sortedListMedian_def (L : List ℝ) : sortedListMedian L = if h : 0 < L.length then
    if L.length % 2 = 1 then L[L.length / 2]'(Nat.div_lt_self h (by decide))
    else (L[L.length / 2 - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.div_lt_self h (by decide))) + L[L.length / 2]'(Nat.div_lt_self h (by decide))) / 2
    else 0 := by rfl
/-- `sortedListMedian` on `[x]` equals `x`. -/
@[simp, grind =] theorem sortedListMedian_singleton (x : ℝ) : sortedListMedian [x] = x := by
  simp [sortedListMedian_def]
/-- Median $\mathrm{med}(P)$ of a finite set `P : Finset ℝ` via `P.sort (· ≤ ·)`. -/
noncomputable def finsetMedian (P : Finset ℝ) : ℝ := sortedListMedian (P.sort (· ≤ ·))
/-- Definitional unfolding of `finsetMedian`. -/
theorem finsetMedian_def (P : Finset ℝ) :
    finsetMedian P = sortedListMedian (P.sort (· ≤ ·)) := by rfl
/-- `finsetMedian` of `{x}` equals `x`. -/
@[simp, grind =] theorem finsetMedian_singleton (x : ℝ) :
    finsetMedian {x} = x := by simp [finsetMedian_def]
/-- `finsetMedian` of a two-element set `{x, y}` (`x ≠ y`) is `(x + y) / 2`. -/
theorem finsetMedian_pair {x y : ℝ} (hxy : x ≠ y) : finsetMedian {x, y} = (x + y) / 2 := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp ((length_sort (r := (· ≤ ·))).trans (card_pair hxy))
  have ha : a ∈ ({x, y} : Finset ℝ) := (mem_sort (· ≤ ·)).mp (by rw [hab]; simp)
  have hb : b ∈ ({x, y} : Finset ℝ) := (mem_sort (· ≤ ·)).mp (by rw [hab]; simp)
  have hlt : a < b := List.pairwise_pair.mp
    (List.sortedLT_iff_pairwise.mp (hab ▸ sortedLT_sort ({x, y} : Finset ℝ)))
  simp only [finsetMedian_def, hab, sortedListMedian_def, List.length_cons, List.length_nil,
    mem_insert, mem_singleton] at ha hb ⊢
  norm_num; rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith
private lemma finsetMedian_mem_Icc {P : Finset ℝ} (hP : P.Nonempty) {lo hi : ℝ}
    (h : ∀ x ∈ P, lo ≤ x ∧ x ≤ hi) : lo ≤ finsetMedian P ∧ finsetMedian P ≤ hi := by
  have hlen : 0 < (P.sort (· ≤ ·)).length := by rw [length_sort]; exact card_pos.mpr hP
  rw [finsetMedian_def, sortedListMedian_def]; simp only [hlen, ↓reduceDIte]
  have hbnd (i : ℕ) (hi' : i < (P.sort (· ≤ ·)).length) :=
    h _ ((mem_sort (· ≤ ·)).mp (List.getElem_mem hi'))
  split_ifs
  · exact hbnd _ _
  · have h2lt := Nat.div_lt_self hlen (by decide : 1 < 2)
    have h1 := hbnd _ (Nat.lt_of_le_of_lt (Nat.sub_le _ 1) h2lt); have h2 := hbnd _ h2lt
    exact ⟨by linarith, by linarith⟩
/-- For any nonempty finite set `P : Finset ℝ`, `P.min' hP ≤ finsetMedian P`. -/
theorem min'_le_finsetMedian {P : Finset ℝ} (hP : P.Nonempty) : P.min' hP ≤ finsetMedian P :=
  (finsetMedian_mem_Icc hP (lo := P.min' hP) (hi := P.max' hP)
    fun x hx ↦ ⟨min'_le P x hx, le_max' P x hx⟩).1
/-- For any nonempty finite set `P : Finset ℝ`, `finsetMedian P ≤ P.max' hP`. -/
theorem finsetMedian_le_max' {P : Finset ℝ} (hP : P.Nonempty) : finsetMedian P ≤ P.max' hP :=
  (finsetMedian_mem_Icc hP (lo := P.min' hP) (hi := P.max' hP)
    fun x hx ↦ ⟨min'_le P x hx, le_max' P x hx⟩).2
section PoolDistances
variable {V α : Type*} [Fintype V] [DecidableEq α]
/-- Set Hamming–Hausdorff distance between nonempty configuration pools `S` and `T`. -/
def hammingHausdorffDist {S T : Finset (V → α)} (hS : S.Nonempty) (hT : T.Nonempty) : ℕ :=
  max (T.sup' hT (fun τ ↦ hammingDistToSet τ hS)) (S.sup' hS (fun σ ↦ hammingDistToSet σ hT))
/-- Definitional unfolding of `hammingHausdorffDist`. -/
theorem hammingHausdorffDist_def {S T : Finset (V → α)} (hS : S.Nonempty) (hT : T.Nonempty) :
    hammingHausdorffDist hS hT = max (T.sup' hT (fun τ ↦ hammingDistToSet τ hS))
      (S.sup' hS (fun σ ↦ hammingDistToSet σ hT)) := by rfl
/-- Symmetry of `hammingHausdorffDist`. -/
theorem hammingHausdorffDist_comm {S T : Finset (V → α)} (hS : S.Nonempty) (hT : T.Nonempty) :
    hammingHausdorffDist hS hT = hammingHausdorffDist hT hS := by
  rw [hammingHausdorffDist_def, hammingHausdorffDist_def, max_comm]
/-- `hammingHausdorffDist hS hT` vanishes if and only if `S = T`. -/
@[simp, grind =] theorem hammingHausdorffDist_eq_zero_iff {S T : Finset (V → α)}
    (hS : S.Nonempty) (hT : T.Nonempty) : hammingHausdorffDist hS hT = 0 ↔ S = T := by
  rw [hammingHausdorffDist_def, ← Nat.le_zero, max_le_iff, sup'_le_iff, sup'_le_iff]
  simp only [Nat.le_zero, hammingDistToSet_eq_zero_iff]
  exact ⟨fun ⟨hTS, hST⟩ ↦ Subset.antisymm hST hTS,
    fun h ↦ by subst h; exact ⟨fun _ hx ↦ hx, fun _ hx ↦ hx⟩⟩
/-- `hammingHausdorffDist hS hT` never exceeds `Fintype.card V`. -/
theorem hammingHausdorffDist_le_card {S T : Finset (V → α)} (hS : S.Nonempty) (hT : T.Nonempty) :
    hammingHausdorffDist hS hT ≤ Fintype.card V := by
  rw [hammingHausdorffDist_def, max_le_iff, sup'_le_iff, sup'_le_iff]
  exact ⟨fun τ _ ↦ let ⟨σ₀, hσ₀⟩ := hS
      (hammingDistToSet_le_of_mem τ hS hσ₀).trans (hammingDistance_le_card τ σ₀),
    fun σ _ ↦ let ⟨τ₀, hτ₀⟩ := hT
      (hammingDistToSet_le_of_mem σ hT hτ₀).trans (hammingDistance_le_card σ τ₀)⟩
/-- Canonical metric bridge equating `hammingHausdorffDist` with `Metric.hausdorffDist`. -/
theorem hammingHausdorffDist_eq_hausdorffDist {S T : Finset (V → α)}
    (hS : S.Nonempty) (hT : T.Nonempty) : (hammingHausdorffDist hS hT : ℝ) =
      Metric.hausdorffDist (⇑(@Hamming.toHamming V (fun _ ↦ α)) '' (S : Set (V → α)))
        (⇑(@Hamming.toHamming V (fun _ ↦ α)) '' (T : Set (V → α))) := by
  set Φ : (V → α) → Hamming (fun _ : V ↦ α) := ⇑(@Hamming.toHamming V (fun _ ↦ α))
  have hsup {A B : Finset (V → α)} (hA : A.Nonempty) (hB : B.Nonempty) :
      ((A.sup' hA fun a ↦ hammingDistToSet a hB : ℕ) : ℝ) ≤
        Metric.hausdorffDist (Φ '' (A : Set (V → α))) (Φ '' (B : Set (V → α))) := by
    have hfin : Metric.hausdorffEDist (Φ '' (A : Set (V → α))) (Φ '' (B : Set (V → α))) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (hA.to_set.image Φ)
        (hB.to_set.image Φ) (A.finite_toSet.image Φ).isBounded (B.finite_toSet.image Φ).isBounded
    obtain ⟨a₀, ha₀, heq⟩ := exists_mem_eq_sup' hA (fun a ↦ hammingDistToSet a hB)
    rw [heq]; by_contra! hlt
    obtain ⟨_, ⟨b, hbB, rfl⟩, hdist⟩ :=
      Metric.exists_dist_lt_of_hausdorffDist_lt (Set.mem_image_of_mem Φ ha₀) hlt hfin
    rw [Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming, Hamming.ofHamming_toHamming,
      ← hammingDistance_eq_hammingDist] at hdist
    linarith [show (hammingDistToSet a₀ hB : ℝ) ≤ hammingDistance a₀ b by
      exact_mod_cast hammingDistToSet_le_of_mem a₀ hB hbB]
  have hex {A B : Finset (V → α)} (hA : A.Nonempty) (hB : B.Nonempty) :
      ∀ x ∈ Φ '' (A : Set (V → α)), ∃ y ∈ Φ '' (B : Set (V → α)),
        dist x y ≤ ((A.sup' hA fun a ↦ hammingDistToSet a hB : ℕ) : ℝ) := by
    rintro _ ⟨a, haA, rfl⟩; obtain ⟨b, hbB, heq⟩ := exists_mem_hammingDistToSet_eq a hB
    refine ⟨Φ b, Set.mem_image_of_mem Φ hbB, ?_⟩
    rw [Hamming.dist_eq_hammingDist, Hamming.ofHamming_toHamming, Hamming.ofHamming_toHamming,
      ← hammingDistance_eq_hammingDist, ← heq]
    exact_mod_cast le_sup' (fun a' ↦ hammingDistToSet a' hB) haA
  refine le_antisymm ?_ (Metric.hausdorffDist_le_of_mem_dist (Nat.cast_nonneg _) ?_ ?_)
  · rw [hammingHausdorffDist_def, Nat.cast_max, max_le_iff]
    exact ⟨by rw [Metric.hausdorffDist_comm]; exact hsup hT hS, hsup hS hT⟩
  · intro x hx; obtain ⟨y, hy, hxy⟩ := hex hS hT x hx
    exact ⟨y, hy, hxy.trans (by rw [hammingHausdorffDist_def]; exact_mod_cast le_max_right _ _)⟩
  · intro y hy; obtain ⟨x, hx, hyx⟩ := hex hT hS y hy
    exact ⟨x, hx, hyx.trans (by rw [hammingHausdorffDist_def]; exact_mod_cast le_max_left _ _)⟩
/-- Triangle inequality for `hammingHausdorffDist`. -/
theorem hammingHausdorffDist_triangle {S T U : Finset (V → α)}
    (hS : S.Nonempty) (hT : T.Nonempty) (hU : U.Nonempty) :
    hammingHausdorffDist hS hU ≤ hammingHausdorffDist hS hT + hammingHausdorffDist hT hU := by
  set Φ : (V → α) → Hamming (fun _ : V ↦ α) := ⇑(@Hamming.toHamming V (fun _ ↦ α))
  exact_mod_cast (show (hammingHausdorffDist hS hU : ℝ) ≤
      (hammingHausdorffDist hS hT : ℝ) + (hammingHausdorffDist hT hU : ℝ) by
    rw [hammingHausdorffDist_eq_hausdorffDist hS hU, hammingHausdorffDist_eq_hausdorffDist hS hT,
      hammingHausdorffDist_eq_hausdorffDist hT hU]
    exact Metric.hausdorffDist_triangle (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (hS.to_set.image Φ) (hT.to_set.image Φ) (S.finite_toSet.image Φ).isBounded
      (T.finite_toSet.image Φ).isBounded))
/-- Outlier-robust normalized modified Hausdorff distance $\tilde{H}(S, T) \in [0, 1]$. -/
noncomputable def modifiedHausdorffDist {S T : Finset (V → α)}
    (hS : S.Nonempty) (hT : T.Nonempty) : ℝ := let _ := Classical.decEq ℝ
  (finsetMedian (T.image (fun τ ↦ (hammingDistToSet τ hS : ℝ))) +
    finsetMedian (S.image (fun σ ↦ (hammingDistToSet σ hT : ℝ)))) / (2 * (Fintype.card V : ℝ))
/-- Unfolding of `modifiedHausdorffDist` for an arbitrary `DecidableEq ℝ` instance. -/
theorem modifiedHausdorffDist_def [inst : DecidableEq ℝ] {S T : Finset (V → α)}
    (hS : S.Nonempty) (hT : T.Nonempty) : modifiedHausdorffDist hS hT =
      (finsetMedian (T.image (fun τ ↦ (hammingDistToSet τ hS : ℝ))) +
        finsetMedian (S.image (fun σ ↦ (hammingDistToSet σ hT : ℝ)))) /
        (2 * (Fintype.card V : ℝ)) := by
  dsimp only [modifiedHausdorffDist]; cases Subsingleton.elim (Classical.decEq ℝ) inst; rfl
/-- Symmetry of `modifiedHausdorffDist`. -/
theorem modifiedHausdorffDist_comm {S T : Finset (V → α)} (hS : S.Nonempty) (hT : T.Nonempty) :
    modifiedHausdorffDist hS hT = modifiedHausdorffDist hT hS := by
  classical
  rw [modifiedHausdorffDist_def, modifiedHausdorffDist_def, add_comm]
/-- `modifiedHausdorffDist hS hS` vanishes identically. -/
@[simp, grind =] theorem modifiedHausdorffDist_self {S : Finset (V → α)} (hS : S.Nonempty) :
    modifiedHausdorffDist hS hS = 0 := by
  classical
  have himg : S.image (fun σ ↦ (hammingDistToSet σ hS : ℝ)) = {0} := by
    ext x; simp only [mem_image, mem_singleton]
    exact ⟨fun ⟨σ, hσ, hx⟩ ↦ hx ▸ by exact_mod_cast (hammingDistToSet_eq_zero_iff σ hS).mpr hσ,
      fun hx ↦ let ⟨σ, hσ⟩ := hS
        ⟨σ, hσ, hx ▸ by exact_mod_cast (hammingDistToSet_eq_zero_iff σ hS).mpr hσ⟩⟩
  rw [modifiedHausdorffDist_def, himg, finsetMedian_singleton, add_zero, zero_div]
end PoolDistances
/-- For a nonempty vertex set `V`, `modifiedHausdorffDist hS hT` always lies in `Set.Icc 0 1`. -/
theorem modifiedHausdorffDist_mem_Icc {V α : Type*} [Fintype V] [Nonempty V] [DecidableEq α]
    {S T : Finset (V → α)} (hS : S.Nonempty) (hT : T.Nonempty) :
    modifiedHausdorffDist hS hT ∈ Set.Icc 0 1 := by
  classical
  rw [modifiedHausdorffDist_def, Set.mem_Icc]
  have hbnd {A B : Finset (V → α)} (hA : A.Nonempty) (hB : B.Nonempty) :=
    finsetMedian_mem_Icc (hA.image fun a ↦ (hammingDistToSet a hB : ℝ)) (lo := 0)
      (hi := Fintype.card V) fun x hx ↦ by
        rcases mem_image.mp hx with ⟨a, _, rfl⟩; let ⟨b, hb⟩ := hB; refine ⟨Nat.cast_nonneg _, ?_⟩
        exact_mod_cast (hammingDistToSet_le_of_mem a hB hb).trans (hammingDistance_le_card a b)
  have hdenom : 0 < 2 * (Fintype.card V : ℝ) := by
    linarith [show (0 : ℝ) < Fintype.card V by exact_mod_cast Fintype.card_pos]
  exact ⟨div_nonneg (add_nonneg (hbnd hT hS).1 (hbnd hS hT).1) hdenom.le,
    (div_le_one hdenom).mpr (by linarith [(hbnd hT hS).2, (hbnd hS hT).2])⟩
end HausdorffMetrics
section PrismWitness
/-- 6-vertex 3-regular triangular prism graph $K_3 \square K_2$ on `Fin 6`. -/
@[expose] def prismGraph6 : SimpleGraph (Fin 6) where
  Adj i j := i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
/-- Decidable adjacency instance for `prismGraph6`. -/
instance instDecidableRelPrismGraph6Adj : DecidableRel prismGraph6.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))
/-- Pair of Maximum Cut ground states on `prismGraph6` agreeing on `{0, 3}`. -/
@[expose] def prismCutPair : (Fin 6 → Bool) × (Fin 6 → Bool) :=
  (![true, true, false, false, false, true], ![true, false, true, false, true, false])
/-- Minimum vertex cover of size `4` on `prismGraph6`. -/
@[expose] def prismWitnessCover : Fin 6 → Bool := ![true, true, false, true, false, true]
private lemma prismGraph6_maxCutSize : prismGraph6.maxCutSize = 7 := by
  refine le_antisymm (Finset.sup_le fun X _ ↦ ?_)
    ((by decide : prismGraph6.cutEdgeCount {0, 1, 5} {0, 1, 5}ᶜ = 7) ▸
      prismGraph6.cutEdgeCount_compl_le_maxCutSize {0, 1, 5})
  rw [show X = cutFinset ![decide (0 ∈ X), decide (1 ∈ X), decide (2 ∈ X),
    decide (3 ∈ X), decide (4 ∈ X), decide (5 ∈ X)] by ext i; fin_cases i <;> simp, cutFinset_def]
  generalize decide ((0 : Fin 6) ∈ X) = b0, decide ((1 : Fin 6) ∈ X) = b1,
    decide ((2 : Fin 6) ∈ X) = b2, decide ((3 : Fin 6) ∈ X) = b3,
    decide ((4 : Fin 6) ∈ X) = b4, decide ((5 : Fin 6) ∈ X) = b5
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
/-- Strict-enlargement witness: `prismCutPair` are MaxCut ground states on `prismGraph6` with
`genCrossoverPair prismGraph6 prismCutPair ⊂ plusPlusCrossoverPair prismGraph6 prismCutPair`. -/
theorem prismPlusPlus_strict_ssubset :
    prismCutPair.1 ∈ groundStates prismGraph6 (fun _ ↦ -1) 0 ∧
      prismCutPair.2 ∈ groundStates prismGraph6 (fun _ ↦ -1) 0 ∧
      prismGraph6.IsMaxCut (cutFinset prismCutPair.1) (cutFinset prismCutPair.1)ᶜ ∧
      prismGraph6.IsMaxCut (cutFinset prismCutPair.2) (cutFinset prismCutPair.2)ᶜ ∧
      genCrossoverPair prismGraph6 prismCutPair ⊂
        plusPlusCrossoverPair prismGraph6 prismCutPair := by
  have hmc {ω : Fin 6 → Bool} (h : prismGraph6.cutEdgeCount (cutFinset ω) (cutFinset ω)ᶜ = 7) :
      prismGraph6.IsMaxCut (cutFinset ω) (cutFinset ω)ᶜ :=
    (prismGraph6.isMaxCut_iff_cutEdgeCount_eq_maxCutSize).mpr
      ⟨isBipartition_compl _, h.trans prismGraph6_maxCutSize.symm⟩
  have hmc1 := hmc (ω := prismCutPair.1) (by rw [cutFinset_def]; decide)
  have hmc2 := hmc (ω := prismCutPair.2) (by rw [cutFinset_def]; decide)
  refine ⟨(mem_groundStates_maxCut_iff_isMaxCut _ _).mpr hmc1,
    (mem_groundStates_maxCut_iff_isMaxCut _ _).mpr hmc2, hmc1, hmc2,
    Finset.ssubset_iff_subset_ne.mpr ⟨genCrossoverPair_subset_plusPlusCrossoverPair _ _,
      fun heq ↦ ?_⟩⟩
  let ω₃ : Fin 6 → Bool := ![false, true, false, true, false, true]
  have hω₃_pp : ω₃ ∈ plusPlusCrossoverPair prismGraph6 prismCutPair :=
    (mem_plusPlusCrossoverPair_iff _ _ _).mpr ⟨agreeClusters prismGraph6 prismCutPair, Subset.rfl,
      ∅, empty_subset _, Or.inl <| by ext i; simp only [signFlipBool_fst_apply, biUnion_empty,
        union_empty, mem_biUnion_agreeClusters_iff]; fin_cases i <;> simp [ω₃, prismCutPair]⟩
  refine (?_ : ω₃ ∉ genCrossoverPair prismGraph6 prismCutPair) (heq ▸ hω₃_pp)
  rw [mem_genCrossoverPair_iff]; rintro ⟨T, hT, hω_eq⟩
  have h0 : (0 : Fin 6) ∉ T.biUnion id := fun h0 ↦
    (mem_biUnion_houdayerClusters_iff prismGraph6 prismCutPair 0).mp
      (biUnion_subset_biUnion_of_subset_left id hT h0) rfl
  rcases hω_eq with h1 | h2 <;> [have hv := congrFun h1 0; have hv := congrFun h2 0] <;>
    simp [houdayerMove_fst_apply, houdayerMove_snd_apply, h0, ω₃, prismCutPair] at hv
/-- Joint benchmark non-vacuity theorem on the 3-regular prism `prismGraph6` verifying MaxCut,
strict `++` crossover enlargement, MVC (`P = 7`), GA improvement ratio, and Hausdorff metrics. -/
theorem prism_optimization_witness :
    let hS := insert_nonempty prismCutPair.1 {prismCutPair.2}
    let hT := insert_nonempty prismCutPair.1
      {prismCutPair.2, ![false, true, false, true, false, true]}
    prismGraph6.IsRegularOfDegree 3 ∧ prismGraph6.maxCutSize = 7 ∧
      groundEnergy prismGraph6 (fun _ ↦ -1) 0 = -5 ∧
      genCrossoverPair prismGraph6 prismCutPair ⊂ plusPlusCrossoverPair prismGraph6 prismCutPair ∧
      prismGraph6.IsVertexCover (coverSet prismWitnessCover) ∧
      prismGraph6.vertexCoverNum = 4 ∧ mvcBoolPenalty prismGraph6 7 prismWitnessCover = 4 ∧
      gaImprovementRatio 6 (mvcBoolPenalty prismGraph6 7 prismWitnessCover) = 1 / 3 ∧
      hammingHausdorffDist hS hT = 2 ∧ modifiedHausdorffDist hS hT = 1 / 12 := by
  dsimp only; set ω₃ : Fin 6 → Bool := ![false, true, false, true, false, true]
  set hS := insert_nonempty prismCutPair.1 {prismCutPair.2}
  set hT := insert_nonempty prismCutPair.1 {prismCutPair.2, ω₃}
  have hcov : prismGraph6.IsVertexCover (coverSet prismWitnessCover) := by
    rw [isVertexCover_coverSet_iff_filter_eq_empty]; decide
  have hc4 : (coverFinset prismWitnessCover).card = 4 := by rw [coverFinset_def]; decide
  have hpen : mvcBoolPenalty prismGraph6 7 prismWitnessCover = 4 := by
    rw [mvcBoolPenalty_of_isVertexCover prismGraph6 7 hcov, hc4]; norm_num
  have hvcn : prismGraph6.vertexCoverNum = 4 := by
    have hmin (η : Fin 6 → Bool) :
        mvcBoolPenalty prismGraph6 7 prismWitnessCover ≤ mvcBoolPenalty prismGraph6 7 η := by
      by_cases hη : prismGraph6.IsVertexCover (coverSet η)
      · rw [hpen, mvcBoolPenalty_of_isVertexCover prismGraph6 7 hη]
        have ht (u v : Fin 6) (ha : prismGraph6.Adj u v) : η u = true ∨ η v = true := hη ha
        have h01 := ht 0 1 (by decide); have h12 := ht 1 2 (by decide)
        have h02 := ht 0 2 (by decide); have h34 := ht 3 4 (by decide)
        have h45 := ht 4 5 (by decide); have h35 := ht 3 5 (by decide)
        exact_mod_cast (show 4 ≤ (coverFinset η).card by
          rw [coverFinset_def, card_filter, Fin.sum_univ_six]
          cases h0 : η 0 <;> cases h1 : η 1 <;> cases h2 : η 2 <;>
            cases h3 : η 3 <;> cases h4 : η 4 <;> cases h5 : η 5 <;> simp_all)
      · linarith [mt (mvcBoolPenalty_lt_iff_isVertexCover prismGraph6
          (by norm_num : (Fintype.card (Fin 6) : ℝ) < 7) η).mp hη]
    rw [← (mvcBoolPenalty_min_isVertexCover_and_card_eq prismGraph6 (by norm_num : (1 : ℝ) < 7)
      hmin).2, hc4]; rfl
  have hmhd : modifiedHausdorffDist hS hT = 1 / 12 := by
    classical
    rw [modifiedHausdorffDist_def]; simp only [image_insert, image_singleton,
      show hammingDistToSet prismCutPair.1 hS = 0 by decide,
      show hammingDistToSet prismCutPair.2 hS = 0 by decide,
      show hammingDistToSet ω₃ hS = 2 by decide, Fintype.card_fin,
      show hammingDistToSet prismCutPair.1 hT = 0 by decide,
      show hammingDistToSet prismCutPair.2 hT = 0 by decide, Nat.cast_zero, Nat.cast_ofNat,
      insert_idem, finsetMedian_pair (by norm_num : (0 : ℝ) ≠ 2)]; norm_num
  exact ⟨fun v ↦ by fin_cases v <;> decide, prismGraph6_maxCutSize,
    by rw [groundEnergy_maxCut, show prismGraph6.edgeFinset.card = 9 by decide,
      prismGraph6_maxCutSize]; norm_num, prismPlusPlus_strict_ssubset.2.2.2.2, hcov, hvcn, hpen,
    by rw [hpen, gaImprovementRatio_def]; norm_num, by rw [hammingHausdorffDist_def]; decide,
    hmhd⟩
end PrismWitness
end Papers.arxiv_2211_11556
