module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Inhomogeneous Random Graph Model with Pareto Fitness Weights

This module defines the inhomogeneous Erdős–Rényi random graph ensemble $\mathbf{G}_n(\alpha,
\varepsilon)$ from Section 2 of Avena, Garlaschelli, Hazra, and Lalli (`arXiv:2212.08462`, v3),
equipped with i.i.d. $\mathrm{Pareto}(1, \alpha)$ vertex fitness weights $(W_i)_{i \in [n]}$
($\alpha \in (0, 1)$) and conditionally independent edge probabilities
$p_{ij} = 1 - \exp(-\varepsilon W_i W_j)$ for distinct $i, j \in \mathrm{Fin}\,n$, together with
the degree, wedge, triangle, and isolated-vertex observables.

## Main declarations

- `paretoWeightMeasure`: i.i.d. $\mathrm{Pareto}(1, \alpha)$ measure on `Fin n → ℝ`.
- `edgeConnProb`: connection probability $p_{ij}(w_1, w_2) = 1 - \exp(-\varepsilon w_1 w_2)$.
- `condGraphMeasure`, `inhomogeneousGraphKernel`: conditional random graph law given weights.
- `inhomogeneousGraphJointMeasure`, `inhomogeneousGraphMeasure`: joint weight–graph probability
  measure and annealed law of $\mathbf{G}_n(\alpha, \varepsilon)$ on `SimpleGraph (Fin n)`.
- `vertexDegree`, `vertexWedges`, `vertexTriangles`, `totalWedges`, `totalTriangles`,
  `isolatedVertexCount`, `hasDust`: graph observables from Section 2.

## Source correspondence

- `RevisedversionOct2024.tex`
  (`\label{Section: Model and main results}`, eqs. `\label{eq:connectionprob0}`): ensemble
  definition, edge probabilities, and observables.

## Formalization notes

None in the Section 2 model and observable definitions (discrepancies in later theorem statements
are documented in `Papers/arxiv_2212_08462/README.md` under `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped Topology Finset ENNReal NNReal

/-! ### 1. Connection Probabilities and Weight Distribution -/

/-- The i.i.d. $\mathrm{Pareto}(1, \alpha)$ weight distribution on `Fin n → ℝ`. -/
@[expose] noncomputable def paretoWeightMeasure (n : ℕ) (α : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ paretoMeasure 1 α

lemma isProbabilityMeasure_paretoWeightMeasure (n : ℕ) {α : ℝ} (hα : 0 < α) :
    IsProbabilityMeasure (paretoWeightMeasure n α) := by
  have : ∀ _ : Fin n, IsProbabilityMeasure (paretoMeasure 1 α) :=
    fun _ ↦ isProbabilityMeasure_paretoMeasure zero_lt_one hα
  unfold paretoWeightMeasure
  infer_instance

/-- Conditional edge connection probability $p(w_1, w_2) = 1 - \exp(-\varepsilon w_1 w_2)$. -/
@[expose] noncomputable def edgeConnProb (ε w₁ w₂ : ℝ) : ℝ :=
  1 - Real.exp (-ε * w₁ * w₂)

@[simp]
lemma edgeConnProb_apply (ε w₁ w₂ : ℝ) :
    edgeConnProb ε w₁ w₂ = 1 - Real.exp (-ε * w₁ * w₂) := rfl

lemma edgeConnProb_comm (ε w₁ w₂ : ℝ) :
    edgeConnProb ε w₁ w₂ = edgeConnProb ε w₂ w₁ := by
  simp only [edgeConnProb]; ring_nf

lemma edgeConnProb_nonneg {ε w₁ w₂ : ℝ} (hε : 0 ≤ ε) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    0 ≤ edgeConnProb ε w₁ w₂ := by
  simp only [edgeConnProb, sub_nonneg]
  have hprod : 0 ≤ ε * w₁ * w₂ := mul_nonneg (mul_nonneg hε hw₁) hw₂
  exact Real.exp_le_one_iff.mpr (by linarith)

lemma edgeConnProb_le_one (ε w₁ w₂ : ℝ) :
    edgeConnProb ε w₁ w₂ ≤ 1 := by
  simp only [edgeConnProb, sub_le_self_iff]
  exact Real.exp_nonneg _

/-- Clamped edge probability in `unitInterval` so the conditional graph kernel is well-defined
everywhere on `Fin n → ℝ` and agrees with `edgeConnProb` on non-negative weights. -/
@[expose] noncomputable def edgeConnUnitInterval (ε w₁ w₂ : ℝ) : unitInterval :=
  ⟨max 0 (min 1 (edgeConnProb ε w₁ w₂)),
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

lemma edgeConnUnitInterval_coe_of_nonneg {ε w₁ w₂ : ℝ}
    (hε : 0 ≤ ε) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) :
    (edgeConnUnitInterval ε w₁ w₂ : ℝ) = edgeConnProb ε w₁ w₂ := by
  simp only [edgeConnUnitInterval]
  rw [min_eq_right (edgeConnProb_le_one ε w₁ w₂),
    max_eq_right (edgeConnProb_nonneg hε hw₁ hw₂)]

/-- Symmetric edge probability on non-diagonal unordered pairs. -/
@[expose] noncomputable def edgeSym2Prob {n : ℕ} (ε : ℝ) (w : Fin n → ℝ)
    (e : {e : Sym2 (Fin n) // ¬ e.IsDiag}) : unitInterval :=
  Sym2.lift ⟨fun i j ↦ edgeConnUnitInterval ε (w i) (w j), fun i j ↦ by
    ext
    simp only [edgeConnUnitInterval, edgeConnProb_comm]⟩ e.1

@[simp]
lemma edgeSym2Prob_mk {n : ℕ} (ε : ℝ) (w : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j) :
    edgeSym2Prob ε w ⟨s(i, j), Sym2.mk_isDiag_iff.not.mpr hij⟩ =
      edgeConnUnitInterval ε (w i) (w j) := rfl

lemma measurable_edgeSym2Prob_coe {n : ℕ} (ε : ℝ) (e : {e : Sym2 (Fin n) // ¬ e.IsDiag}) :
    Measurable fun w : Fin n → ℝ ↦ (edgeSym2Prob ε w e : ℝ) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ i j =>
    dsimp only [edgeSym2Prob, Sym2.lift_mk, edgeConnUnitInterval, edgeConnProb]
    fun_prop

/-! ### 2. Conditional Random Graph Kernel and Joint Ensemble Measure -/

private noncomputable def edgeBoolEquiv (V : Type*) :
    ({e : Sym2 V // ¬ e.IsDiag} → Bool) ≃ SimpleGraph V where
  toFun ω :=
    { Adj := fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
      symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  invFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  left_inv ω := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      cases hval : ω ⟨s(u, v), he⟩ <;> simp [huv, hval]
  right_inv G := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.irrefl]
    · classical
      simp only [huv, ne_eq, not_false_eq_true, exists_true_left, mem_edgeSet, decide_eq_true_eq]

private noncomputable def edgeBoolMeasurableEquiv (V : Type*) [Fintype V] :
    ({e : Sym2 V // ¬ e.IsDiag} → Bool) ≃ᵐ SimpleGraph V where
  toEquiv := edgeBoolEquiv V
  measurable_toFun _ _ := (Set.toFinite _).measurableSet
  measurable_invFun _ _ := (Set.toFinite _).measurableSet

private noncomputable def singleEdgeBoolMeasure (p : unitInterval) : Measure Bool :=
  bernoulliMeasure true false p

private instance instIsProbabilityMeasureSingleEdgeBool (p : unitInterval) :
    IsProbabilityMeasure (singleEdgeBoolMeasure p) := by
  unfold singleEdgeBoolMeasure
  infer_instance

private lemma singleEdgeBoolMeasure_singleton_true (p : unitInterval) :
    singleEdgeBoolMeasure p {true} = ENNReal.ofReal (p : ℝ) := by
  unfold singleEdgeBoolMeasure
  rw [bernoulliMeasure_apply p (measurableSet_singleton true),
    ENNReal.ofReal_eq_coe_nnreal p.2.1]
  rfl

private lemma singleEdgeBoolMeasure_singleton_false (p : unitInterval) :
    singleEdgeBoolMeasure p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  unfold singleEdgeBoolMeasure
  rw [bernoulliMeasure_apply p (measurableSet_singleton false),
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
  rfl

/-- Product Bernoulli measure on Boolean edge configurations indexed by non-diagonal unordered
pairs of `Fin n`. -/
noncomputable def inhomogeneousBoolMeasure {n : ℕ} (ε : ℝ) (w : Fin n → ℝ) :
    Measure ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) :=
  Measure.pi fun e ↦ singleEdgeBoolMeasure (edgeSym2Prob ε w e)

lemma inhomogeneousBoolMeasure_def {n : ℕ} (ε : ℝ) (w : Fin n → ℝ) :
    inhomogeneousBoolMeasure ε w =
      Measure.pi fun e ↦ bernoulliMeasure true false (edgeSym2Prob ε w e) := by rfl

instance instIsProbabilityMeasureInhomogeneousBool {n : ℕ} (ε : ℝ) (w : Fin n → ℝ) :
    IsProbabilityMeasure (inhomogeneousBoolMeasure ε w) := by
  unfold inhomogeneousBoolMeasure
  infer_instance

/-- Conditional law of the inhomogeneous random graph $\mathbf{G}_n(\alpha, \varepsilon)$ on
`SimpleGraph (Fin n)` given vertex weights `w : Fin n → ℝ`. -/
noncomputable def condGraphMeasure (n : ℕ) (ε : ℝ) (w : Fin n → ℝ) :
    Measure (SimpleGraph (Fin n)) :=
  (inhomogeneousBoolMeasure ε w).map (edgeBoolMeasurableEquiv (Fin n))

lemma condGraphMeasure_apply (n : ℕ) (ε : ℝ) (w : Fin n → ℝ) {s : Set (SimpleGraph (Fin n))} :
    condGraphMeasure n ε w s =
      inhomogeneousBoolMeasure ε w {ω |
        (⟨fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true,
          ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩,
          ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩⟩ : SimpleGraph (Fin n)) ∈ s} := by
  rw [condGraphMeasure, Measure.map_apply (edgeBoolMeasurableEquiv (Fin n)).measurable
    (Set.toFinite s).measurableSet]
  rfl

lemma integral_condGraphMeasure {n : ℕ} (ε : ℝ) (w : Fin n → ℝ) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂(condGraphMeasure n ε w) =
      ∫ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool,
        f ⟨fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true,
          ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩,
          ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩⟩ ∂(inhomogeneousBoolMeasure ε w) := by
  have hmeas : Measurable f := fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [condGraphMeasure,
    integral_map (edgeBoolMeasurableEquiv (Fin n)).measurable.aemeasurable
      hmeas.aestronglyMeasurable]
  rfl

instance instIsProbabilityMeasureCondGraph (n : ℕ) (ε : ℝ) (w : Fin n → ℝ) :
    IsProbabilityMeasure (condGraphMeasure n ε w) :=
  ⟨by rw [condGraphMeasure, Measure.map_apply (edgeBoolMeasurableEquiv (Fin n)).measurable .univ,
    Set.preimage_univ, measure_univ]⟩

lemma condGraphMeasure_singleton (n : ℕ) (ε : ℝ) (w : Fin n → ℝ) (G : SimpleGraph (Fin n)) :
    condGraphMeasure n ε w {G} =
      ∏ e : {e : Sym2 (Fin n) // ¬ e.IsDiag},
        if @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _) then
          ENNReal.ofReal (edgeSym2Prob ε w e : ℝ)
        else ENNReal.ofReal (1 - (edgeSym2Prob ε w e : ℝ)) := by
  have hpre : (edgeBoolMeasurableEquiv (Fin n)) ⁻¹' {G} =
      Set.univ.pi fun e ↦ {(edgeBoolEquiv (Fin n)).symm G e} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
    exact (Equiv.eq_symm_apply (edgeBoolEquiv (Fin n))).symm.trans funext_iff
  rw [condGraphMeasure,
    Measure.map_apply (edgeBoolMeasurableEquiv (Fin n)).measurable (Set.toFinite {G}).measurableSet,
    hpre, inhomogeneousBoolMeasure, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  dsimp only [edgeBoolEquiv, Equiv.coe_fn_symm_mk]
  split_ifs with h
  · simp [h, singleEdgeBoolMeasure_singleton_true]
  · simp [h, singleEdgeBoolMeasure_singleton_false]

/-- Measurable Markov kernel `w ↦ condGraphMeasure n ε w` from weight vectors to simple graphs. -/
noncomputable def inhomogeneousGraphKernel (n : ℕ) (ε : ℝ) :
    Kernel (Fin n → ℝ) (SimpleGraph (Fin n)) where
  toFun := condGraphMeasure n ε
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hs_fin : s.Finite := Set.toFinite s
    have hsum : (fun w ↦ condGraphMeasure n ε w s) =
        fun w ↦ ∑ G ∈ hs_fin.toFinset, condGraphMeasure n ε w {G} := by
      ext w
      rw [sum_measure_singleton]
      congr 1
      ext G
      simp
    rw [hsum]
    refine Finset.measurable_sum _ fun G _ ↦ ?_
    simp_rw [condGraphMeasure_singleton]
    refine Finset.measurable_prod _ fun e _ ↦ ?_
    split_ifs
    · exact ENNReal.measurable_ofReal.comp (measurable_edgeSym2Prob_coe ε e)
    · exact ENNReal.measurable_ofReal.comp
        (measurable_const.sub (measurable_edgeSym2Prob_coe ε e))

@[simp]
lemma inhomogeneousGraphKernel_apply (n : ℕ) (ε : ℝ) (w : Fin n → ℝ) :
    inhomogeneousGraphKernel n ε w = condGraphMeasure n ε w := by rfl

instance instIsMarkovKernelInhomogeneousGraph (n : ℕ) (ε : ℝ) :
    IsMarkovKernel (inhomogeneousGraphKernel n ε) :=
  ⟨fun w ↦ instIsProbabilityMeasureCondGraph n ε w⟩

/-- Joint probability measure $\mathbf{P}_{n,\alpha,\varepsilon}$ of the fitness weights and
inhomogeneous random graph $(W, \mathbf{G}_n(\alpha, \varepsilon))$ on
`(Fin n → ℝ) × SimpleGraph (Fin n)`. -/
noncomputable def inhomogeneousGraphJointMeasure (n : ℕ) (α ε : ℝ) :
    Measure ((Fin n → ℝ) × SimpleGraph (Fin n)) :=
  (paretoWeightMeasure n α).compProd (inhomogeneousGraphKernel n ε)

lemma inhomogeneousGraphJointMeasure_def (n : ℕ) (α ε : ℝ) :
    inhomogeneousGraphJointMeasure n α ε =
      (paretoWeightMeasure n α).compProd (inhomogeneousGraphKernel n ε) := by rfl

lemma isProbabilityMeasure_inhomogeneousGraphJointMeasure
    (n : ℕ) {α : ℝ} (hα : 0 < α) (ε : ℝ) :
    IsProbabilityMeasure (inhomogeneousGraphJointMeasure n α ε) := by
  have := isProbabilityMeasure_paretoWeightMeasure n hα
  unfold inhomogeneousGraphJointMeasure
  infer_instance

/-- Annealed law of the inhomogeneous random graph $\mathbf{G}_n(\alpha, \varepsilon)$ on
`SimpleGraph (Fin n)`. -/
noncomputable def inhomogeneousGraphMeasure (n : ℕ) (α ε : ℝ) :
    Measure (SimpleGraph (Fin n)) :=
  (inhomogeneousGraphJointMeasure n α ε).map Prod.snd

lemma inhomogeneousGraphMeasure_def (n : ℕ) (α ε : ℝ) :
    inhomogeneousGraphMeasure n α ε =
      (inhomogeneousGraphJointMeasure n α ε).map Prod.snd := by rfl

lemma isProbabilityMeasure_inhomogeneousGraphMeasure
    (n : ℕ) {α : ℝ} (hα : 0 < α) (ε : ℝ) :
    IsProbabilityMeasure (inhomogeneousGraphMeasure n α ε) := by
  have := isProbabilityMeasure_inhomogeneousGraphJointMeasure n hα ε
  exact ⟨by rw [inhomogeneousGraphMeasure, Measure.map_apply measurable_snd .univ,
    Set.preimage_univ, measure_univ]⟩

/-! ### 3. Graph Observables (Degrees, Wedges, Triangles, Dust) -/

/-- Edge indicator $a_{ij}(G) = \mathbf{1}_{i \leftrightarrow j} \in \{0, 1\}$. -/
noncomputable def edgeInd {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  by classical exact if G.Adj i j then 1 else 0

lemma edgeInd_apply {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    edgeInd G i j = by classical exact if G.Adj i j then 1 else 0 := by rfl

lemma edgeInd_comm {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    edgeInd G i j = edgeInd G j i := by
  classical simp [edgeInd, SimpleGraph.adj_comm]

lemma edgeInd_self {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    edgeInd G i i = 0 := by
  classical simp [edgeInd]

/-- Degree $D_n(i) = \sum_{j \ne i} a_{ij}$ of vertex $i$. -/
noncomputable def vertexDegree {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℕ :=
  by classical exact G.degree i

lemma vertexDegree_apply {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    vertexDegree G i = by classical exact G.degree i := by rfl

lemma vertexDegree_cast_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    (vertexDegree G i : ℝ) = ∑ j ∈ Finset.univ.erase i, edgeInd G i j := by
  classical
  simp only [vertexDegree, edgeInd, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset, Finset.sum_boole]
  norm_cast
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_toFinset, mem_neighborSet,
    Finset.mem_erase, ne_eq]
  exact ⟨fun h ↦ ⟨⟨G.ne_of_adj h.symm, trivial⟩, h⟩, fun h ↦ h.2⟩

/-- Number of wedges $\mathbb{W}_n(i) = \frac{1}{2} \sum_{j \ne i} \sum_{k \ne i, j} a_{ij} a_{ik}$
centered at vertex $i$. -/
noncomputable def vertexWedges {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    edgeInd G i j * edgeInd G i k

lemma vertexWedges_apply {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    vertexWedges G i =
      (1 / 2 : ℝ) * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        edgeInd G i j * edgeInd G i k := by rfl

lemma vertexWedges_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    vertexWedges G i = (vertexDegree G i : ℝ) * ((vertexDegree G i : ℝ) - 1) / 2 := by
  have hdeg := vertexDegree_cast_eq_sum G i
  have hsq : (vertexDegree G i : ℝ) ^ 2 =
      (∑ j ∈ Finset.univ.erase i, edgeInd G i j ^ 2) +
        ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
          edgeInd G i j * edgeInd G i k := by
    rw [hdeg, sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr (M := ℝ) rfl fun j hj ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hj, sq]
  have hdiag : ∀ j ∈ Finset.univ.erase i, edgeInd G i j ^ 2 = edgeInd G i j := by
    intro j _
    classical
    by_cases hadj : G.Adj i j <;> simp [edgeInd, hadj]
  have hsum_diag :
      (∑ j ∈ Finset.univ.erase i, edgeInd G i j ^ 2) =
        ∑ j ∈ Finset.univ.erase i, edgeInd G i j :=
    Finset.sum_congr (M := ℝ) rfl hdiag
  rw [hsum_diag, ← hdeg] at hsq
  unfold vertexWedges
  linarith

/-- Number of triangles $\Delta_n(i) = \frac{1}{6} \sum_{j \ne i} \sum_{k \ne i, j}
a_{ij} a_{ik} a_{jk}$ containing vertex $i$. -/
noncomputable def vertexTriangles {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) : ℝ :=
  (1 / 6 : ℝ) * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
    edgeInd G i j * edgeInd G i k * edgeInd G j k

lemma vertexTriangles_apply {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    vertexTriangles G i =
      (1 / 6 : ℝ) * ∑ j ∈ Finset.univ.erase i, ∑ k ∈ (Finset.univ.erase i).erase j,
        edgeInd G i j * edgeInd G i k * edgeInd G j k := by rfl

/-- Total number of wedges $\mathbb{W}_n = \sum_{i \in [n]} \mathbb{W}_n(i)$. -/
noncomputable def totalWedges {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin n, vertexWedges G i

lemma totalWedges_apply {n : ℕ} (G : SimpleGraph (Fin n)) :
    totalWedges G = ∑ i : Fin n, vertexWedges G i := by rfl

/-- Total number of triangles $\Delta_n = \sum_{i \in [n]} \Delta_n(i)$. -/
noncomputable def totalTriangles {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ i : Fin n, vertexTriangles G i

lemma totalTriangles_apply {n : ℕ} (G : SimpleGraph (Fin n)) :
    totalTriangles G = ∑ i : Fin n, vertexTriangles G i := by rfl

/-- Number of isolated vertices $N_0 = \sum_{i=1}^n \mathbf{1}_{\{i \text{ is isolated}\}}$. -/
noncomputable def isolatedVertexCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  by classical exact (Finset.univ.filter fun i : Fin n ↦ G.degree i = 0).card

lemma isolatedVertexCount_apply {n : ℕ} (G : SimpleGraph (Fin n)) :
    isolatedVertexCount G =
      by classical exact (Finset.univ.filter fun i : Fin n ↦ G.degree i = 0).card := by rfl

/-- Event $\{N_0 > 0\}$ that the graph contains at least one isolated node ("dust"). -/
def hasDust {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  0 < isolatedVertexCount G

lemma hasDust_iff_exists_isolated {n : ℕ} (G : SimpleGraph (Fin n)) :
    hasDust G ↔ ∃ i : Fin n, vertexDegree G i = 0 := by
  classical
  simp [hasDust, isolatedVertexCount, vertexDegree, Finset.card_pos, Finset.Nonempty]

lemma not_hasDust_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    ¬ hasDust G ↔ isolatedVertexCount G = 0 := by
  simp [hasDust]

end Papers.arxiv_2212_08462
