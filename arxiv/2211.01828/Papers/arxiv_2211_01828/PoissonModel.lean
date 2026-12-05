module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Probability.Distributions.Poisson.Basic
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic

import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
import Mathlib.Data.Finset.Sort
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.HasLaw

/-!
# The Poissonized Erdős–Rényi Model `G_{Poi}(α, p)` and Its Markov Property

This module formalizes the `G_{Poi}(α, p)` random graph model and its one-step exploration Markov
property from Section 1 of Nicolas Curien's *Erdős–Rényi Poissonized* (`arXiv:2211.01828`,
lines 196–212):

1. **The `G_{Poi}(α, p)` random graph model**: `PoissonERGraph` models a random graph with
   core size $N \sim \mathrm{Poisson}(\alpha)$ on `ℕ ⊕ Fin N`, where `Sum.inr j`
   ($j \in \mathrm{Fin}\,N$) are core vertices and `Sum.inl i` ($i \in \mathbb{N}$) are stack
   vertices, edges within the core and between stack and core are independent
   $\mathrm{Bernoulli}(p)$, and no stack-stack edges are present.
2. **Markov property of exploration**: revealing the core neighborhood of a stack vertex $\rho$
   yields $K \sim \mathrm{Poisson}(\alpha p)$ neighbors independent of the residual graph obtained
   by removing $\rho$ and moving those $K$ neighbors onto the stack (erasing stack-stack edges),
   which has law `G_{Poi}(α(1 - p), p)`.

The iterated Lukasiewicz exploration, component-excursion invariants, root-connectedness criteria,
and simultaneous Poisson-process representation follow in `Exploration` and `WalkRepresentation`.

## Source correspondence

`PoissonER.tex` (lines 196–212):
- Section 1 (`\mathrm{G_{Poi}}(\alpha, p)`): `PoissonERGraph`, `nonStackEdges`, `poissonERCond`,
  `poissonErdosRenyi`, `coreGraph`, `corePlusRootGraph`, `map_comap_inr_poissonERCond`,
  `map_corePlusRoot_poissonERCond`, `hasLaw_fst_poissonErdosRenyi`,
  `poissonErdosRenyi_no_stack_edges`.
- Lemma `\label{lem:Markov}`: `stackCoreNeighbors`, `stackCoreDegree`, `exploreCoreStepEmb`,
  `exploreEmbOfFinset`, `stepGraphOfEmb`, `exploreStepAt`, `exploreStep`,
  `map_exploreStepAt_poissonErdosRenyi`, `map_exploreStep_poissonErdosRenyi`,
  `hasLaw_stackCoreDegree_poissonErdosRenyi`, `hasLaw_exploreStepAt_snd_poissonErdosRenyi`,
  `indepFun_stackCoreDegree_exploreStepAt`.
-/

@[expose] public section

namespace Papers.arxiv_2211_01828

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal NNReal Finset

/-! ### 1. Carrier and Law `G_{Poi}(α, p)` -/

/-- State space of the Poissonized Erdős–Rényi random graph: a core size `N : ℕ` paired with a
simple graph on `ℕ ⊕ Fin N` (stack vertices `Sum.inl i` and core vertices `Sum.inr j`). -/
abbrev PoissonERGraph : Type := (N : ℕ) × SimpleGraph (ℕ ⊕ Fin N)

private lemma sigmaMk_inj (N : ℕ) :
    Function.Injective (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) := by
  intro G₁ G₂ h; simpa using h

/-- The fiber inclusion `G ↦ ⟨N, G⟩` into `PoissonERGraph` is measurable. -/
theorem measurable_sigmaMkER (N : ℕ) :
    Measurable (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) :=
  fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mp hs N

/-- A map out of `PoissonERGraph` is measurable whenever its restriction to each fiber `N` is
measurable. -/
theorem measurable_sigma_of_fiber {β : Type*} [MeasurableSpace β]
    (f : PoissonERGraph → β)
    (hf : ∀ N : ℕ, Measurable fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ f ⟨N, G⟩) :
    Measurable f := fun _ hs ↦ MeasurableSpace.measurableSet_iInf.mpr fun N ↦ hf N hs

/-- The core-size projection `Sigma.fst : PoissonERGraph → ℕ` is measurable. -/
theorem measurable_poissonER_fst : Measurable (Sigma.fst : PoissonERGraph → ℕ) :=
  measurable_sigma_of_fiber Sigma.fst fun _ ↦ measurable_const

private lemma measurableSet_sigmaMkER_image {N : ℕ} {C : Set (SimpleGraph (ℕ ⊕ Fin N))}
    (hC : MeasurableSet C) :
    MeasurableSet ((fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) '' C) := by
  rw [MeasurableSpace.measurableSet_iInf]
  intro M
  by_cases hMN : M = N
  · subst hMN
    change MeasurableSet
      ((fun G : SimpleGraph (ℕ ⊕ Fin M) ↦ (⟨M, G⟩ : PoissonERGraph)) ⁻¹'
        ((fun G : SimpleGraph (ℕ ⊕ Fin M) ↦ (⟨M, G⟩ : PoissonERGraph)) '' C))
    simpa [Set.preimage_image_eq _ (sigmaMk_inj M)] using hC
  · have hempty : (fun G : SimpleGraph (ℕ ⊕ Fin M) ↦ (⟨M, G⟩ : PoissonERGraph)) ⁻¹'
        ((fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) '' C) = ∅ := by
      ext G
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      exact fun H _ hmk ↦ hMN (congrArg Sigma.fst hmk).symm
    change MeasurableSet
      ((fun G : SimpleGraph (ℕ ⊕ Fin M) ↦ (⟨M, G⟩ : PoissonERGraph)) ⁻¹'
        ((fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) '' C))
    rw [hempty]
    exact MeasurableSet.empty

private lemma sigmaMkER_mem_image_iff {M N : ℕ} (h : M = N) (H : SimpleGraph (ℕ ⊕ Fin M))
    (C : Set (SimpleGraph (ℕ ⊕ Fin N))) :
    (⟨M, H⟩ : PoissonERGraph) ∈
        (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) '' C ↔
      H.comap (Sum.map id (Fin.cast h.symm)) ∈ C := by
  subst h; simp

private lemma sym2_map_injective_of {V W : Type*} {f : V → W} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro e₁ e₂ he
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ c d =>
  simp only [Sym2.map_mk, Sym2.eq_iff] at he ⊢
  rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨hf h₁, hf h₂⟩
  · exact Or.inr ⟨hf h₁, hf h₂⟩

/-- Candidate edges of `G_{Poi}(N, p)` on `ℕ ⊕ Fin N`: all non-diagonal pairs except those
joining two stack vertices `Sum.inl i` and `Sum.inl j`. -/
def nonStackEdges (N : ℕ) : Set (Sym2 (ℕ ⊕ Fin N)) :=
  {e | ¬ e.IsDiag ∧ ¬ (∃ i j : ℕ, e = s(Sum.inl i, Sum.inl j))}

/-- Membership in `nonStackEdges N` on a pair `s(u, v)`. -/
@[simp]
theorem mem_nonStackEdges_sym2_iff {N : ℕ} {u v : ℕ ⊕ Fin N} :
    s(u, v) ∈ nonStackEdges N ↔ u ≠ v ∧ ¬ (u.isLeft ∧ v.isLeft) := by
  simp only [nonStackEdges, Set.mem_ofPred_eq, Sym2.mk_isDiag_iff, ne_eq]
  refine and_congr_right fun _ ↦ not_congr ?_
  constructor
  · rintro ⟨i, j, h⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rintro ⟨hu, hv⟩
    cases u with
    | inl i =>
      cases v with
      | inl j => exact ⟨i, j, rfl⟩
      | inr _ => simp at hv
    | inr _ => simp at hu

/-- `nonStackEdges N` contains no diagonal loops. -/
theorem nonStackEdges_subset_compl_diagSet (N : ℕ) :
    nonStackEdges N ⊆ (Sym2.diagSetᶜ : Set (Sym2 (ℕ ⊕ Fin N))) :=
  fun _ he ↦ he.1

/-- Conditional distribution of `G_{Poi}(α, p)` given core size `N`. -/
noncomputable def poissonERCond (N : ℕ) (p : unitInterval) : Measure (SimpleGraph (ℕ ⊕ Fin N)) :=
  setBer(nonStackEdges N, p).map SimpleGraph.fromEdgeSet

/-- Definitional unfolding of `poissonERCond`. -/
theorem poissonERCond_def (N : ℕ) (p : unitInterval) :
    poissonERCond N p = setBer(nonStackEdges N, p).map SimpleGraph.fromEdgeSet :=
  rfl

/-- `poissonERCond N p` is a probability measure. -/
instance instIsProbabilityMeasurePoissonERCond (N : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (poissonERCond N p) :=
  ⟨by rw [poissonERCond_def, Measure.map_apply measurable_fromEdgeSet .univ,
        Set.preimage_univ, measure_univ]⟩

/-- Under `poissonERCond N p`, almost surely there are no edges between stack vertices. -/
theorem poissonERCond_no_stack_edges (N : ℕ) (p : unitInterval) :
    ∀ᵐ G ∂poissonERCond N p, ∀ i j : ℕ, ¬ G.Adj (Sum.inl i) (Sum.inl j) := by
  rw [poissonERCond_def, ae_map_iff measurable_fromEdgeSet.aemeasurable]
  · filter_upwards [setBernoulli_ae_subset] with S hS i j hadj
    simp only [fromEdgeSet_adj, ne_eq] at hadj
    have hns := hS hadj.1
    simp at hns
  · exact (Measurable.forall fun i ↦ Measurable.forall fun j ↦
      (measurable_iff_adj.mp measurable_id (Sum.inl i) (Sum.inl j)).not).setOf

/-- The Poissonized Erdős–Rényi random graph measure `G_{Poi}(α, p)` on `PoissonERGraph`. -/
noncomputable def poissonErdosRenyi (α : ℝ≥0) (p : unitInterval) : Measure PoissonERGraph :=
  (ProbabilityTheory.poissonMeasure α).bind
    (fun N ↦ (poissonERCond N p).map
      (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)))

/-- Definitional unfolding of `poissonErdosRenyi`. -/
theorem poissonErdosRenyi_def (α : ℝ≥0) (p : unitInterval) :
    poissonErdosRenyi α p =
      (ProbabilityTheory.poissonMeasure α).bind
        (fun N ↦ (poissonERCond N p).map
          (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph))) :=
  rfl

/-- `poissonErdosRenyi α p` is a probability measure. -/
instance instIsProbabilityMeasurePoissonErdosRenyi (α : ℝ≥0) (p : unitInterval) :
    IsProbabilityMeasure (poissonErdosRenyi α p) := by
  refine ⟨?_⟩
  rw [poissonErdosRenyi_def, Measure.bind_apply .univ (measurable_of_countable _).aemeasurable]
  have h1 : (fun N : ℕ ↦
      ((poissonERCond N p).map
        (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph))) Set.univ) =
      fun _ ↦ 1 := by
    funext N; rw [Measure.map_apply (measurable_sigmaMkER N) .univ]; simp
  rw [h1, lintegral_const, measure_univ, mul_one]

/-- Under `poissonErdosRenyi α p`, the core size `Sigma.fst` has law `poissonMeasure α`. -/
theorem hasLaw_fst_poissonErdosRenyi (α : ℝ≥0) (p : unitInterval) :
    HasLaw Sigma.fst (ProbabilityTheory.poissonMeasure α) (poissonErdosRenyi α p) := by
  refine ⟨measurable_poissonER_fst.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_poissonER_fst hs, poissonErdosRenyi_def,
    Measure.bind_apply (measurable_poissonER_fst hs) (measurable_of_countable _).aemeasurable]
  have heq : (fun N : ℕ ↦
      ((poissonERCond N p).map
        (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph))) (Sigma.fst ⁻¹' s)) =
      s.indicator 1 := by
    funext N
    rw [Measure.map_apply (measurable_sigmaMkER N) (measurable_poissonER_fst hs)]
    by_cases hN : N ∈ s
    · have hpre : (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) ⁻¹'
          (Sigma.fst ⁻¹' s) = Set.univ := by ext G; simp [hN]
      simp [hN, hpre]
    · have hpre : (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) ⁻¹'
          (Sigma.fst ⁻¹' s) = ∅ := by ext G; simp [hN]
      simp [hN, hpre]
  rw [heq, lintegral_indicator hs]; simp

/-- Under `poissonErdosRenyi α p`, almost surely there are no edges between stack vertices. -/
theorem poissonErdosRenyi_no_stack_edges (α : ℝ≥0) (p : unitInterval) :
    ∀ᵐ g ∂poissonErdosRenyi α p, ∀ i j : ℕ, ¬ g.2.Adj (Sum.inl i) (Sum.inl j) := by
  let bad : Set PoissonERGraph := {g | ¬ ∀ i j : ℕ, ¬ g.2.Adj (Sum.inl i) (Sum.inl j)}
  have hbad_meas : MeasurableSet bad :=
    (measurable_sigma_of_fiber _ fun N ↦ Measurable.forall fun i ↦ Measurable.forall fun j ↦
      (measurable_iff_adj.mp measurable_id (Sum.inl i) (Sum.inl j)).not).not.setOf
  change poissonErdosRenyi α p bad = 0
  rw [poissonErdosRenyi_def, Measure.bind_apply hbad_meas (measurable_of_countable _).aemeasurable]
  have h0 : (fun N : ℕ ↦
      ((poissonERCond N p).map
        (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph))) bad) = fun _ ↦ 0 := by
    funext N
    rw [Measure.map_apply (measurable_sigmaMkER N) hbad_meas]
    exact ae_iff.mp (poissonERCond_no_stack_edges N p)
  simp [h0]

/-- The induced core graph on `Fin g.1` of a `PoissonERGraph`. -/
def coreGraph (g : PoissonERGraph) : SimpleGraph (Fin g.1) :=
  g.2.comap Sum.inr

/-- Definitional unfolding of `coreGraph`. -/
theorem coreGraph_def (g : PoissonERGraph) : coreGraph g = g.2.comap Sum.inr := rfl

/-- Adjacency in `coreGraph g`. -/
@[simp]
theorem coreGraph_adj (g : PoissonERGraph) (i j : Fin g.1) :
    (coreGraph g).Adj i j ↔ g.2.Adj (Sum.inr i) (Sum.inr j) := Iff.rfl

/-- The induced graph on `Unit ⊕ Fin g.1` formed by the root stack vertex `Sum.inl 0` together
with the core `Fin g.1`. -/
def corePlusRootGraph (g : PoissonERGraph) : SimpleGraph (Unit ⊕ Fin g.1) :=
  g.2.comap (Sum.elim (fun _ ↦ Sum.inl 0) Sum.inr)

/-- Definitional unfolding of `corePlusRootGraph`. -/
theorem corePlusRootGraph_def (g : PoissonERGraph) :
    corePlusRootGraph g = g.2.comap (Sum.elim (fun _ ↦ Sum.inl 0) Sum.inr) := rfl

/-- Adjacency in `corePlusRootGraph g`. -/
@[simp]
theorem corePlusRootGraph_adj (g : PoissonERGraph) (u v : Unit ⊕ Fin g.1) :
    (corePlusRootGraph g).Adj u v ↔
      g.2.Adj (Sum.elim (fun _ ↦ Sum.inl 0) Sum.inr u)
        (Sum.elim (fun _ ↦ Sum.inl 0) Sum.inr v) := Iff.rfl

private lemma fromEdgeSet_comap_of_injective {V W : Type*} {f : V → W}
    (hf : Function.Injective f) (S : Set (Sym2 W)) :
    (SimpleGraph.fromEdgeSet S).comap f = SimpleGraph.fromEdgeSet (Sym2.map f ⁻¹' S) := by
  ext u v; simp only [comap_adj, fromEdgeSet_adj, Set.mem_preimage, Sym2.map_mk, ne_eq, hf.eq_iff]

/-- Conditionally on core size `N`, the core subgraph of `G_{Poi}(α, p)` has the binomial
Erdős–Rényi law `G(Fin N, p)`. -/
theorem map_comap_inr_poissonERCond (N : ℕ) (p : unitInterval) :
    (poissonERCond N p).map (SimpleGraph.comap (Sum.inr : Fin N → ℕ ⊕ Fin N)) = G(Fin N, p) := by
  have hinj : Function.Injective (Sum.inr : Fin N → ℕ ⊕ Fin N) := Sum.inr_injective
  rw [poissonERCond_def, Measure.map_map (measurable_comap _) measurable_fromEdgeSet]
  have hcomp : (SimpleGraph.comap (Sum.inr : Fin N → ℕ ⊕ Fin N)) ∘ SimpleGraph.fromEdgeSet =
      SimpleGraph.fromEdgeSet ∘ Set.preimage (Sym2.map (Sum.inr : Fin N → ℕ ⊕ Fin N)) :=
    funext fun S ↦ fromEdgeSet_comap_of_injective hinj S
  have hpre : Sym2.map (Sum.inr : Fin N → ℕ ⊕ Fin N) ⁻¹' nonStackEdges N = Sym2.diagSetᶜ := by
    ext e; induction e using Sym2.ind with | _ a b => simp [Sym2.mk_isDiag_iff]
  rw [hcomp, ← Measure.map_map measurable_fromEdgeSet (measurable_preimage_set _),
    map_preimage_setBernoulli_of_injective (sym2_map_injective_of hinj), hpre,
    ← binomialRandom_eq_map]

/-- Conditionally on core size `N`, the graph formed by the first stack vertex `Sum.inl 0`
together with the core `Fin N` has the binomial Erdős–Rényi law `G(Unit ⊕ Fin N, p)`. -/
theorem map_corePlusRoot_poissonERCond (N : ℕ) (p : unitInterval) :
    (poissonERCond N p).map
        (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ G.comap (Sum.elim (fun _ ↦ Sum.inl 0) Sum.inr)) =
      G(Unit ⊕ Fin N, p) := by
  let f : Unit ⊕ Fin N → ℕ ⊕ Fin N := Sum.elim (fun _ ↦ Sum.inl 0) Sum.inr
  have hinj : Function.Injective f := by
    rintro (_ | a) (_ | b) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simpa [f] using h
  rw [poissonERCond_def, Measure.map_map (measurable_comap _) measurable_fromEdgeSet]
  have hcomp : (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ G.comap f) ∘ SimpleGraph.fromEdgeSet =
      SimpleGraph.fromEdgeSet ∘ Set.preimage (Sym2.map f) :=
    funext fun S ↦ fromEdgeSet_comap_of_injective hinj S
  have hpre : Sym2.map f ⁻¹' nonStackEdges N = Sym2.diagSetᶜ := by
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [Set.mem_preimage, Sym2.map_mk, mem_nonStackEdges_sym2_iff, Set.mem_compl_iff,
      ne_eq, f]
    change _ ↔ ¬ s(a, b).IsDiag
    rw [Sym2.mk_isDiag_iff]
    cases a <;> cases b <;> simp
  rw [hcomp, ← Measure.map_map measurable_fromEdgeSet (measurable_preimage_set _),
    map_preimage_setBernoulli_of_injective (sym2_map_injective_of hinj), hpre,
    ← binomialRandom_eq_map]

/-! ### 2. Exploration Step and Markov Property (`lem:Markov`) -/

/-- The core neighbors of stack vertex `Sum.inl r₀` in `g`. -/
noncomputable def stackCoreNeighbors (r₀ : ℕ) (g : PoissonERGraph) : Finset (Fin g.1) := by
  classical
  exact Finset.univ.filter fun j : Fin g.1 ↦ g.2.Adj (Sum.inl r₀) (Sum.inr j)

/-- Membership in `stackCoreNeighbors r₀ g`. -/
@[simp]
theorem mem_stackCoreNeighbors {r₀ : ℕ} {g : PoissonERGraph} {j : Fin g.1} :
    j ∈ stackCoreNeighbors r₀ g ↔ g.2.Adj (Sum.inl r₀) (Sum.inr j) := by
  simp only [stackCoreNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership in `stackCoreNeighbors r₀ ⟨N, G⟩`. -/
@[simp]
theorem mem_stackCoreNeighbors_mk {r₀ N : ℕ} {G : SimpleGraph (ℕ ⊕ Fin N)} {j : Fin N} :
    j ∈ stackCoreNeighbors r₀ ⟨N, G⟩ ↔ G.Adj (Sum.inl r₀) (Sum.inr j) :=
  mem_stackCoreNeighbors

private lemma stackCoreNeighbors_eq_iff {r₀ N : ℕ} {G : SimpleGraph (ℕ ⊕ Fin N)}
    {S : Finset (Fin N)} :
    stackCoreNeighbors r₀ ⟨N, G⟩ = S ↔
      ∀ j : Fin N, G.Adj (Sum.inl r₀) (Sum.inr j) ↔ j ∈ S := by
  rw [Finset.ext_iff]
  exact forall_congr' fun j ↦ by rw [mem_stackCoreNeighbors]

/-- The number of core neighbors of stack vertex `Sum.inl r₀` in `g`. -/
noncomputable def stackCoreDegree (r₀ : ℕ) (g : PoissonERGraph) : ℕ :=
  (stackCoreNeighbors r₀ g).card

/-- Definitional unfolding of `stackCoreDegree`. -/
theorem stackCoreDegree_def (r₀ : ℕ) (g : PoissonERGraph) :
    stackCoreDegree r₀ g = (stackCoreNeighbors r₀ g).card := rfl

/-- Canonical embedding of the remaining core vertices `Fin (N - S.card)` into `Fin N` as `Sᶜ`. -/
noncomputable def exploreCoreStepEmb (N : ℕ) (S : Finset (Fin N)) : Fin (N - S.card) ↪ Fin N :=
  ((Sᶜ).orderEmbOfFin (by simp [Finset.card_compl])).toEmbedding

/-- Every vertex in the range of `exploreCoreStepEmb N S` lies outside `S`. -/
theorem exploreCoreStepEmb_notMem (N : ℕ) (S : Finset (Fin N)) (j : Fin (N - S.card)) :
    exploreCoreStepEmb N S j ∉ S :=
  Finset.mem_compl.mp ((Sᶜ).orderEmbOfFin_mem (by simp [Finset.card_compl]) j)

/-- The range of `exploreCoreStepEmb N S` is precisely `Sᶜ`. -/
theorem range_exploreCoreStepEmb (N : ℕ) (S : Finset (Fin N)) :
    Set.range (exploreCoreStepEmb N S) = ((Sᶜ : Finset (Fin N)) : Set (Fin N)) := by
  exact (Sᶜ).range_orderEmbOfFin (by simp [Finset.card_compl])

/-- Canonical vertex embedding of the residual graph after removing stack vertex `Sum.inl r₀` and
moving `S : Finset (Fin N)` onto the top stack positions `0..S.card-1`. -/
noncomputable def exploreEmbOfFinset (r₀ N : ℕ) (S : Finset (Fin N)) :
    ℕ ⊕ Fin (N - S.card) ↪ ℕ ⊕ Fin N where
  toFun
    | Sum.inl t =>
      if ht : t < S.card then Sum.inr (S.orderEmbOfFin rfl ⟨t, ht⟩)
      else Sum.inl (if t - S.card < r₀ then t - S.card else t - S.card + 1)
    | Sum.inr j => Sum.inr (exploreCoreStepEmb N S j)
  inj' := by
    rintro (t₁ | j₁) (t₂ | j₂) h <;> dsimp only at h
    · by_cases h₁ : t₁ < S.card <;> by_cases h₂ : t₂ < S.card
      · simp only [h₁, ↓reduceDIte, h₂] at h
        exact congrArg Sum.inl (congrArg Fin.val ((S.orderEmbOfFin rfl).injective (Sum.inr.inj h)))
      · simp only [h₁, ↓reduceDIte, h₂] at h; cases h
      · simp only [h₁, ↓reduceDIte, h₂] at h; cases h
      · simp only [h₁, ↓reduceDIte, h₂] at h
        have h' := Sum.inl.inj h
        have hm : t₁ - S.card = t₂ - S.card := by split_ifs at h' with ha hb <;> omega
        exact congrArg Sum.inl (by omega)
    · by_cases h₁ : t₁ < S.card
      · simp only [h₁, ↓reduceDIte] at h
        have hm₁ := S.orderEmbOfFin_mem rfl ⟨t₁, h₁⟩
        rw [Sum.inr.inj h] at hm₁; exact absurd hm₁ (exploreCoreStepEmb_notMem N S j₂)
      · simp only [h₁, ↓reduceDIte] at h; cases h
    · by_cases h₂ : t₂ < S.card
      · simp only [h₂, ↓reduceDIte] at h
        have hm₂ := S.orderEmbOfFin_mem rfl ⟨t₂, h₂⟩
        rw [← Sum.inr.inj h] at hm₂; exact absurd hm₂ (exploreCoreStepEmb_notMem N S j₁)
      · simp only [h₂, ↓reduceDIte] at h; cases h
    · exact congrArg Sum.inr ((exploreCoreStepEmb N S).injective (Sum.inr.inj h))

/-- Evaluation of `exploreEmbOfFinset` on remaining core vertices `Sum.inr j`. -/
@[simp]
theorem exploreEmbOfFinset_inr (r₀ N : ℕ) (S : Finset (Fin N)) (j : Fin (N - S.card)) :
    exploreEmbOfFinset r₀ N S (Sum.inr j) = Sum.inr (exploreCoreStepEmb N S j) := rfl

/-- Evaluation of `exploreEmbOfFinset` on stack positions `t < S.card`. -/
theorem exploreEmbOfFinset_inl_of_lt {r₀ N : ℕ} {S : Finset (Fin N)} {t : ℕ} (ht : t < S.card) :
    exploreEmbOfFinset r₀ N S (Sum.inl t) = Sum.inr (S.orderEmbOfFin rfl ⟨t, ht⟩) := by
  simp only [exploreEmbOfFinset, Function.Embedding.coeFn_mk, ht, ↓reduceDIte]

/-- Evaluation of `exploreEmbOfFinset 0` on stack positions `t ≥ S.card`. -/
theorem exploreEmbOfFinset_zero_inl_of_ge {N : ℕ} {S : Finset (Fin N)} {t : ℕ} (ht : S.card ≤ t) :
    exploreEmbOfFinset 0 N S (Sum.inl t) = Sum.inl (t - S.card + 1) := by
  have hnot : ¬ t < S.card := Nat.not_lt_of_ge ht
  have hnot0 : ¬ t - S.card < 0 := Nat.not_lt_zero _
  simp only [exploreEmbOfFinset, Function.Embedding.coeFn_mk, hnot, ↓reduceDIte, hnot0, ↓reduceIte]

private lemma exploreEmbOfFinset_ne_inl (r₀ N : ℕ) (S : Finset (Fin N))
    (u : ℕ ⊕ Fin (N - S.card)) : exploreEmbOfFinset r₀ N S u ≠ Sum.inl r₀ := by
  cases u with
  | inl t =>
    dsimp only [exploreEmbOfFinset, Function.Embedding.coeFn_mk]
    by_cases h₁ : t < S.card
    · simp [h₁]
    · simp only [h₁, ↓reduceDIte, ne_eq, Sum.inl.injEq]; split_ifs <;> omega
  | inr j => simp [exploreEmbOfFinset]

/-- If `exploreEmbOfFinset r₀ N S u` is a stack vertex, then `u` is already a stack vertex. -/
theorem exploreEmbOfFinset_isLeft_imp {r₀ N : ℕ} {S : Finset (Fin N)}
    {u : ℕ ⊕ Fin (N - S.card)} (hu : (exploreEmbOfFinset r₀ N S u).isLeft) : u.isLeft := by
  cases u with
  | inl _ => rfl
  | inr _ => simp [exploreEmbOfFinset] at hu

/-- Pulling back a graph along an embedding `emb` and erasing all edges between stack vertices. -/
def stepGraphOfEmb {N N' : ℕ} (emb : ℕ ⊕ Fin N' ↪ ℕ ⊕ Fin N)
    (G : SimpleGraph (ℕ ⊕ Fin N)) : SimpleGraph (ℕ ⊕ Fin N') where
  Adj u v := G.Adj (emb u) (emb v) ∧ ¬ (u.isLeft ∧ v.isLeft)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨hv, hu⟩ ↦ h.2 ⟨hu, hv⟩⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Adjacency in `stepGraphOfEmb emb G`. -/
@[simp]
theorem stepGraphOfEmb_adj {N N' : ℕ} (emb : ℕ ⊕ Fin N' ↪ ℕ ⊕ Fin N)
    (G : SimpleGraph (ℕ ⊕ Fin N)) (u v : ℕ ⊕ Fin N') :
    (stepGraphOfEmb emb G).Adj u v ↔ G.Adj (emb u) (emb v) ∧ ¬ (u.isLeft ∧ v.isLeft) :=
  Iff.rfl

private lemma measurable_stepGraphOfEmb {N N' : ℕ} (emb : ℕ ⊕ Fin N' ↪ ℕ ⊕ Fin N) :
    Measurable (stepGraphOfEmb emb) := by
  rw [measurable_iff_adj]
  intro u v
  simp only [stepGraphOfEmb_adj]
  exact (measurable_iff_adj.mp measurable_id (emb u) (emb v)).and measurable_const

/-- One step of exploration from stack vertex `Sum.inl r₀`: returns `(K, g')` where `K` is the
core degree of `Sum.inl r₀` and `g'` is the residual graph obtained by removing `Sum.inl r₀`,
placing its `K` core neighbors onto the top of the stack `0..K-1`, shifting the remaining stack
vertices, relabeling the remaining core to `Fin (g.1 - K)`, and erasing stack-stack edges. -/
noncomputable def exploreStepAt (r₀ : ℕ) (g : PoissonERGraph) : ℕ × PoissonERGraph :=
  let S := stackCoreNeighbors r₀ g
  (S.card, ⟨g.1 - S.card, stepGraphOfEmb (exploreEmbOfFinset r₀ g.1 S) g.2⟩)

/-- Definitional unfolding of `exploreStepAt`. -/
theorem exploreStepAt_def (r₀ : ℕ) (g : PoissonERGraph) :
    exploreStepAt r₀ g =
      let S := stackCoreNeighbors r₀ g
      (S.card, ⟨g.1 - S.card, stepGraphOfEmb (exploreEmbOfFinset r₀ g.1 S) g.2⟩) := rfl

/-- One step of Lukasiewicz exploration, always exploring the top stack vertex `Sum.inl 0`. -/
noncomputable def exploreStep (g : PoissonERGraph) : ℕ × PoissonERGraph :=
  exploreStepAt 0 g

/-- Definitional unfolding of `exploreStep`. -/
theorem exploreStep_def (g : PoissonERGraph) : exploreStep g = exploreStepAt 0 g := rfl

/-- The first coordinate of `exploreStepAt r₀ g` is `stackCoreDegree r₀ g`. -/
@[simp]
theorem exploreStepAt_fst (r₀ : ℕ) (g : PoissonERGraph) :
    (exploreStepAt r₀ g).1 = stackCoreDegree r₀ g := rfl

/-- The core size after `exploreStepAt r₀ g` is `g.1 - stackCoreDegree r₀ g`. -/
@[simp]
theorem exploreStepAt_snd_fst (r₀ : ℕ) (g : PoissonERGraph) :
    (exploreStepAt r₀ g).2.1 = g.1 - stackCoreDegree r₀ g := rfl

/-- Adjacency in the residual graph `(exploreStepAt r₀ g).2.2`. -/
theorem exploreStepAt_snd_adj (r₀ : ℕ) (g : PoissonERGraph)
    (u v : ℕ ⊕ Fin (exploreStepAt r₀ g).2.1) :
    (exploreStepAt r₀ g).2.2.Adj u v ↔
      g.2.Adj (exploreEmbOfFinset r₀ g.1 (stackCoreNeighbors r₀ g) u)
        (exploreEmbOfFinset r₀ g.1 (stackCoreNeighbors r₀ g) v) ∧
        ¬ (u.isLeft ∧ v.isLeft) := Iff.rfl

/-- After an exploration step, the resulting graph has no edges between stack vertices. -/
theorem exploreStepAt_no_stack_edges (r₀ : ℕ) (g : PoissonERGraph) (i j : ℕ) :
    ¬ (exploreStepAt r₀ g).2.2.Adj (Sum.inl i) (Sum.inl j) := by
  simp [exploreStepAt_def]

/-- `exploreStepAt r₀` is measurable on `PoissonERGraph`. -/
@[fun_prop]
theorem measurable_exploreStepAt (r₀ : ℕ) : Measurable (exploreStepAt r₀) := by
  refine measurable_sigma_of_fiber (exploreStepAt r₀) fun N A hA ↦ ?_
  have hpart : (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ exploreStepAt r₀ ⟨N, G⟩) ⁻¹' A =
      ⋃ S : Finset (Fin N),
        {G : SimpleGraph (ℕ ⊕ Fin N) | stackCoreNeighbors r₀ ⟨N, G⟩ = S} ∩
          ((fun G : SimpleGraph (ℕ ⊕ Fin N) ↦
            (S.card,
              (⟨N - S.card, stepGraphOfEmb (exploreEmbOfFinset r₀ N S) G⟩ : PoissonERGraph))) ⁻¹'
            A) := by
    ext G
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨stackCoreNeighbors r₀ ⟨N, G⟩, rfl, by simpa [exploreStepAt_def] using h⟩,
      fun ⟨S, hS, h⟩ ↦ by rw [← hS] at h; simpa [exploreStepAt_def] using h⟩
  rw [hpart]
  refine MeasurableSet.iUnion fun S ↦ MeasurableSet.inter ?_ ?_
  · have heq : {G : SimpleGraph (ℕ ⊕ Fin N) | stackCoreNeighbors r₀ ⟨N, G⟩ = S} =
        ⋂ j : Fin N, {G | G.Adj (Sum.inl r₀) (Sum.inr j) ↔ j ∈ S} := by
      ext G
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      rw [stackCoreNeighbors_eq_iff]
    rw [heq]
    exact MeasurableSet.iInter fun j ↦
      ((measurable_iff_adj.mp measurable_id (Sum.inl r₀) (Sum.inr j)).iff measurable_const).setOf
  · have hf : Measurable (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦
        (S.card,
          (⟨N - S.card, stepGraphOfEmb (exploreEmbOfFinset r₀ N S) G⟩ : PoissonERGraph))) :=
      measurable_const.prodMk
        ((measurable_sigmaMkER (N - S.card)).comp (measurable_stepGraphOfEmb _))
    exact hf hA

/-- `exploreStep` is measurable on `PoissonERGraph`. -/
@[fun_prop]
theorem measurable_exploreStep : Measurable exploreStep := measurable_exploreStepAt 0

/-- `stackCoreDegree r₀` is measurable on `PoissonERGraph`. -/
@[fun_prop]
theorem measurable_stackCoreDegree (r₀ : ℕ) : Measurable (stackCoreDegree r₀) :=
  measurable_fst.comp (measurable_exploreStepAt r₀)

private lemma poisson_mul_choose_eq (α : ℝ≥0) (p : unitInterval) (n k : ℕ) :
    (Real.exp (-(α : ℝ)) * (α : ℝ) ^ (n + k) / (Nat.factorial (n + k) : ℝ)) *
        (((n + k).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ n) =
      (Real.exp (-((α * toNNReal p : ℝ≥0) : ℝ)) *
          ((α * toNNReal p : ℝ≥0) : ℝ) ^ k / (Nat.factorial k : ℝ)) *
        (Real.exp (-((α * toNNReal (σ p) : ℝ≥0) : ℝ)) *
          ((α * toNNReal (σ p) : ℝ≥0) : ℝ) ^ n / (Nat.factorial n : ℝ)) := by
  have hch : ((n + k).choose k : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial k : ℝ) =
      (Nat.factorial (n + k) : ℝ) := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n k
  have hch_ne : ((n + k).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left k n)).ne'
  have hkfac : (Nat.factorial k : ℝ) ≠ 0 := by positivity
  have hnfac : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  have hnkfac : (Nat.factorial (n + k) : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp (-(α : ℝ)) =
      Real.exp (-((α * toNNReal p : ℝ≥0) : ℝ)) *
        Real.exp (-((α * toNNReal (σ p) : ℝ≥0) : ℝ)) := by
    rw [← Real.exp_add]; congr 1
    simp only [NNReal.coe_mul, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]; ring
  simp only [NNReal.coe_mul, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq] at hexp ⊢
  rw [hexp, pow_add, mul_pow, mul_pow, ← hch]
  field_simp

private lemma poissonERCond_step_fiber_eq (r₀ n k : ℕ) (p : unitInterval)
    (C : Set (SimpleGraph (ℕ ⊕ Fin n))) (hC : MeasurableSet C) :
    (poissonERCond (n + k) p)
        ((fun G ↦ exploreStepAt r₀ ⟨n + k, G⟩) ⁻¹'
          ({k} ×ˢ ((fun H : SimpleGraph (ℕ ⊕ Fin n) ↦ (⟨n, H⟩ : PoissonERGraph)) '' C))) =
      ENNReal.ofReal ((((n + k).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ n)) *
        poissonERCond n p C := by
  classical
  let U : Set (Sym2 (ℕ ⊕ Fin (n + k))) := nonStackEdges (n + k)
  let V₁ : Set (Sym2 (ℕ ⊕ Fin (n + k))) :=
    {e | ∃ j : Fin (n + k), e = s(Sum.inl r₀, Sum.inr j)}
  let embOf (S : Finset (Fin (n + k))) (hS : S.card = k) : ℕ ⊕ Fin n ↪ ℕ ⊕ Fin (n + k) :=
    ⟨fun u ↦ exploreEmbOfFinset r₀ (n + k) S
        (Sum.map id (Fin.cast (by omega : n = n + k - S.card)) u), by
      intro u v huv
      have h1 := (exploreEmbOfFinset r₀ (n + k) S).injective huv
      cases u <;> cases v <;> simp at h1 <;> simp [h1]⟩
  have hemb_isLeft {S : Finset (Fin (n + k))} (hS : S.card = k) {u : ℕ ⊕ Fin n} :
      (embOf S hS u).isLeft → u.isLeft := by
    intro hu; have h1 := exploreEmbOfFinset_isLeft_imp hu; cases u <;> simp at h1 ⊢
  let pred : Finset (Fin (n + k)) → Set (Sym2 (ℕ ⊕ Fin (n + k))) → Prop := fun S E ↦
    stackCoreNeighbors r₀ ⟨n + k, fromEdgeSet E⟩ = S ∧
      ∃ hS : S.card = k,
        (stepGraphOfEmb (exploreEmbOfFinset r₀ (n + k) S) (fromEdgeSet E)).comap
          (Sum.map id (Fin.cast (by omega : n = n + k - S.card))) ∈ C
  have hpre_split :
      SimpleGraph.fromEdgeSet ⁻¹'
          ((fun G ↦ exploreStepAt r₀ ⟨n + k, G⟩) ⁻¹'
            ({k} ×ˢ ((fun H : SimpleGraph (ℕ ⊕ Fin n) ↦ (⟨n, H⟩ : PoissonERGraph)) '' C))) =
        ⋃ S ∈ (Finset.univ : Finset (Fin (n + k))).powersetCard k, {E | pred S E} := by
    ext E
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_iUnion,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, Set.mem_ofPred_eq, pred]
    constructor
    · rintro ⟨hk, hC'⟩
      simp only [exploreStepAt_fst, stackCoreDegree_def] at hk
      refine ⟨_, hk, rfl, hk, ?_⟩
      change (⟨n + k - (stackCoreNeighbors r₀ ⟨n + k, fromEdgeSet E⟩).card,
          stepGraphOfEmb _ (fromEdgeSet E)⟩ : PoissonERGraph) ∈ _ at hC'
      rwa [sigmaMkER_mem_image_iff (by rw [hk]; exact Nat.add_sub_cancel n k)] at hC'
    · rintro ⟨S, hS, rfl, _, hC'⟩
      refine ⟨hS, ?_⟩
      change (⟨n + k - (stackCoreNeighbors r₀ ⟨n + k, fromEdgeSet E⟩).card,
          stepGraphOfEmb _ (fromEdgeSet E)⟩ : PoissonERGraph) ∈ _
      rwa [sigmaMkER_mem_image_iff (by rw [hS]; exact Nat.add_sub_cancel n k)]
  rw [poissonERCond_def, Measure.map_apply measurable_fromEdgeSet]
  swap
  · exact ((measurable_exploreStepAt r₀).comp (measurable_sigmaMkER (n + k)))
      ((MeasurableSet.singleton k).prod (measurableSet_sigmaMkER_image hC))
  rw [hpre_split, measure_biUnion_finset]
  · have hterm : ∀ S ∈ (Finset.univ : Finset (Fin (n + k))).powersetCard k,
        setBer(U, p) {E | pred S E} =
          (toNNReal p : ℝ≥0∞) ^ k * (toNNReal (σ p) : ℝ≥0∞) ^ n * poissonERCond n p C := by
      intro S hS_mem
      have hS : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
      let emb := embOf S hS
      let V₂ : Set (Sym2 (ℕ ⊕ Fin (n + k))) := Sym2.map emb '' nonStackEdges n
      have hV₁V₂ : Disjoint V₁ V₂ := by
        rw [Set.disjoint_left]
        rintro e ⟨j, rfl⟩ ⟨e', _, he'⟩
        induction e' using Sym2.ind with | _ u v =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at he'
        rcases he' with ⟨hu, _⟩ | ⟨_, hv⟩
        · exact exploreEmbOfFinset_ne_inl r₀ (n + k) S _ hu
        · exact exploreEmbOfFinset_ne_inl r₀ (n + k) S _ hv
      have hV₂_sub : V₂ ⊆ U := by
        rintro e ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ u v =>
        simp only [mem_nonStackEdges_sym2_iff] at he'
        simp only [Sym2.map_mk, mem_nonStackEdges_sym2_iff, U]
        exact ⟨fun huv ↦ he'.1 (emb.injective huv),
          fun ⟨hu, hv⟩ ↦ he'.2 ⟨hemb_isLeft hS hu, hemb_isLeft hS hv⟩⟩
      let edgeIso : Fin (n + k) → Sym2 (ℕ ⊕ Fin (n + k)) := fun j ↦ s(Sum.inl r₀, Sum.inr j)
      have hedgeIso_inj : Function.Injective edgeIso := by
        intro j₁ j₂ h; simp only [edgeIso, Sym2.eq_iff] at h
        rcases h with ⟨_, h⟩ | ⟨h, _⟩
        · exact Sum.inr.inj h
        · cases h
      let B : Finset (Sym2 (ℕ ⊕ Fin (n + k))) := S.image edgeIso
      let Cfin : Finset (Sym2 (ℕ ⊕ Fin (n + k))) := (Sᶜ).image edgeIso
      have hBU : (B : Set _) ⊆ U := fun e he ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); simp [edgeIso, U]
      have hCU : (Cfin : Set _) ⊆ U := fun e he ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); simp [edgeIso, U]
      have hBC : Disjoint B Cfin := by
        rw [Finset.disjoint_left]
        intro e hB hC'
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨j₂, hj₂, heq⟩ := Finset.mem_image.mp hC'
        rw [hedgeIso_inj heq] at hj₂; exact (Finset.mem_compl.mp hj₂) hj₁
      let A₁ : Set (Set (Sym2 (ℕ ⊕ Fin (n + k)))) :=
        {T | (B : Set _) ⊆ T ∧ Disjoint (Cfin : Set _) T}
      let A₂ : Set (Set (Sym2 (ℕ ⊕ Fin (n + k)))) :=
        {T | fromEdgeSet (Sym2.map emb ⁻¹' T) ∈ C}
      have hA₁_meas : MeasurableSet A₁ :=
        (measurableSet_subset_finset B).inter (measurableSet_disjoint_finset Cfin)
      have hA₂_meas : MeasurableSet A₂ :=
        (measurable_fromEdgeSet.comp (measurable_preimage_set (Sym2.map emb))) hC
      have hind := indepFun_inter_setBernoulli U p hV₁V₂
      have heq_set : {E | pred S E} =
          ((fun E ↦ E ∩ V₁) ⁻¹' A₁) ∩ ((fun E ↦ E ∩ V₂) ⁻¹' A₂) := by
        ext E
        have h1 : stackCoreNeighbors r₀ ⟨n + k, fromEdgeSet E⟩ = S ↔ (E ∩ V₁) ∈ A₁ := by
          rw [stackCoreNeighbors_eq_iff]
          simp only [fromEdgeSet_adj, ne_eq, Set.mem_ofPred_eq, A₁, B, Cfin, V₁, edgeIso]
          constructor
          · intro h
            refine ⟨fun e he ↦ ?_, Set.disjoint_left.mpr fun e he ⟨heE, _⟩ ↦ ?_⟩
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
              exact ⟨((h j).mpr hj).1, j, rfl⟩
            · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
              exact (Finset.mem_compl.mp hj) ((h j).mp ⟨heE, by simp⟩)
          · rintro ⟨hsub, hdisj⟩ j
            refine ⟨fun ⟨heE, _⟩ ↦ by_contra fun hj ↦ ?_, fun hj ↦ ?_⟩
            · exact Set.disjoint_left.mp hdisj
                (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_compl.mpr hj, rfl⟩))
                ⟨heE, j, rfl⟩
            · exact ⟨(hsub (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, hj, rfl⟩))).1, by simp⟩
        have h2 : (stepGraphOfEmb (exploreEmbOfFinset r₀ (n + k) S) (fromEdgeSet E)).comap
              (Sum.map id (Fin.cast (by omega : n = n + k - S.card))) =
            fromEdgeSet (Sym2.map emb ⁻¹' (E ∩ V₂)) := by
          ext u v
          simp only [comap_adj, stepGraphOfEmb_adj, fromEdgeSet_adj, Set.mem_preimage,
            Set.mem_inter_iff, Sym2.map_mk]
          have hcast : ∀ w : ℕ ⊕ Fin n,
              (Sum.map id (Fin.cast (by omega : n = n + k - S.card)) w).isLeft = w.isLeft := by
            intro w; cases w <;> rfl
          rw [hcast u, hcast v]
          change ((s(emb u, emb v) ∈ E ∧ emb u ≠ emb v) ∧ ¬(u.isLeft = true ∧ v.isLeft = true)) ↔
            (s(emb u, emb v) ∈ E ∧ s(emb u, emb v) ∈ V₂) ∧ u ≠ v
          constructor
          · rintro ⟨⟨heE, hne⟩, hns⟩
            refine ⟨⟨heE, s(u, v), ?_, rfl⟩, fun huv ↦ hne (congrArg emb huv)⟩
            simp only [mem_nonStackEdges_sym2_iff]
            exact ⟨fun huv ↦ hne (congrArg emb huv), hns⟩
          · rintro ⟨⟨heE, e', he', heq⟩, huv⟩
            refine ⟨⟨heE, fun hne ↦ huv (emb.injective hne)⟩, ?_⟩
            induction e' using Sym2.ind with | _ a b =>
            simp only [mem_nonStackEdges_sym2_iff] at he'
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · rw [← emb.injective ha, ← emb.injective hb]; exact he'.2
            · rw [← emb.injective ha, ← emb.injective hb]; exact fun ⟨hb', ha'⟩ ↦ he'.2 ⟨ha', hb'⟩
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, A₂, pred]
        rw [h1]
        exact ⟨fun ⟨hL, _, hR⟩ ↦ ⟨hL, by rwa [← h2]⟩, fun ⟨hL, hR⟩ ↦ ⟨hL, hS, by rwa [h2]⟩⟩
      rw [heq_set, hind.measure_inter_preimage_eq_mul A₁ A₂ hA₁_meas hA₂_meas]
      have hV₁_pre : (fun E : Set (Sym2 (ℕ ⊕ Fin (n + k))) ↦ E ∩ V₁) ⁻¹' A₁ = A₁ := by
        ext E
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, A₁]
        have hBV₁ : (B : Set _) ⊆ V₁ := fun e he ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); exact ⟨j, rfl⟩
        have hCV₁ : (Cfin : Set _) ⊆ V₁ := fun e he ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he); exact ⟨j, rfl⟩
        exact ⟨fun ⟨hs, hd⟩ ↦ ⟨fun e he ↦ (hs he).1, Set.disjoint_left.mpr fun e heC heE ↦
            Set.disjoint_left.mp hd heC ⟨heE, hCV₁ heC⟩⟩,
          fun ⟨hs, hd⟩ ↦ ⟨fun e he ↦ ⟨hs he, hBV₁ he⟩, Set.disjoint_left.mpr fun e heC ⟨heE, _⟩ ↦
            Set.disjoint_left.mp hd heC heE⟩⟩
      have hm₁ : setBer(U, p) ((fun E ↦ E ∩ V₁) ⁻¹' A₁) =
          (toNNReal p : ℝ≥0∞) ^ k * (toNNReal (σ p) : ℝ≥0∞) ^ n := by
        rw [hV₁_pre]
        have hBc : B.card = k := by rw [Finset.card_image_of_injective S hedgeIso_inj, hS]
        have hCc : Cfin.card = n := by
          rw [Finset.card_image_of_injective Sᶜ hedgeIso_inj, Finset.card_compl, Fintype.card_fin,
            hS]; omega
        simpa [A₁, hBc, hCc] using setBernoulli_subset_inter_disjoint_finset p hBU hCU hBC
      have hm₂ : setBer(U, p) ((fun E ↦ E ∩ V₂) ⁻¹' A₂) = poissonERCond n p C := by
        rw [← Measure.map_apply (measurable_inter_const V₂) hA₂_meas, map_inter_setBernoulli,
          Set.inter_eq_right.mpr hV₂_sub]
        change setBer(V₂, p) (Set.preimage (Sym2.map emb) ⁻¹' (fromEdgeSet ⁻¹' C)) = _
        rw [← Measure.map_apply (measurable_preimage_set _) (measurable_fromEdgeSet hC),
          map_preimage_setBernoulli_of_injective (sym2_map_injective_of emb.injective)]
        have hpreV₂ : Sym2.map emb ⁻¹' V₂ = nonStackEdges n := by
          ext e; simp [V₂, (sym2_map_injective_of emb.injective).eq_iff]
        rw [hpreV₂, poissonERCond_def, Measure.map_apply measurable_fromEdgeSet hC]
      rw [hm₁, hm₂]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    congr 1
    have hp_coe : ENNReal.ofReal (p : ℝ) = (toNNReal p : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]
    have hsp_coe : ENNReal.ofReal (1 - (p : ℝ)) = (toNNReal (σ p) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (unitInterval.nonneg p) _)),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (unitInterval.nonneg p),
      ENNReal.ofReal_pow (sub_nonneg.mpr (unitInterval.le_one p)), hp_coe, hsp_coe]
  · intro S₁ _ S₂ _ hne
    refine Set.disjoint_left.mpr ?_
    rintro E ⟨rfl, _⟩ ⟨rfl, _⟩
    exact hne rfl
  · intro S hS_mem
    have hS : S.card = k := (Finset.mem_powersetCard.mp hS_mem).2
    have heq_set : {E : Set (Sym2 (ℕ ⊕ Fin (n + k))) | pred S E} =
        {E | stackCoreNeighbors r₀ ⟨n + k, fromEdgeSet E⟩ = S} ∩
          {E | (stepGraphOfEmb (exploreEmbOfFinset r₀ (n + k) S) (fromEdgeSet E)).comap
            (Sum.map id (Fin.cast (by omega : n = n + k - S.card))) ∈ C} := by
      ext E; simp [pred, hS]
    rw [heq_set]
    refine MeasurableSet.inter ?_ ?_
    · have heq : {E : Set (Sym2 (ℕ ⊕ Fin (n + k))) |
            stackCoreNeighbors r₀ ⟨n + k, fromEdgeSet E⟩ = S} =
          ⋂ j : Fin (n + k),
            {E | (fromEdgeSet E).Adj (Sum.inl r₀) (Sum.inr j) ↔ j ∈ S} := by
        ext E
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        rw [stackCoreNeighbors_eq_iff]
      rw [heq]
      exact MeasurableSet.iInter fun j ↦
        (((measurable_iff_adj.mp measurable_fromEdgeSet) (Sum.inl r₀) (Sum.inr j)).iff
          measurable_const).setOf
    · exact ((measurable_comap _).comp
        ((measurable_stepGraphOfEmb _).comp measurable_fromEdgeSet)) hC

private lemma prod_poissonER_ext {μ ν : Measure (ℕ × PoissonERGraph)}
    (h : ∀ (k n : ℕ) {C : Set (SimpleGraph (ℕ ⊕ Fin n))}, MeasurableSet C →
      μ ({k} ×ˢ ((fun H : SimpleGraph (ℕ ⊕ Fin n) ↦ (⟨n, H⟩ : PoissonERGraph)) '' C)) =
        ν ({k} ×ˢ ((fun H : SimpleGraph (ℕ ⊕ Fin n) ↦ (⟨n, H⟩ : PoissonERGraph)) '' C))) :
    μ = ν := by
  ext E hE
  let piece : ℕ × ℕ → Set (ℕ × PoissonERGraph) := fun kn ↦
    {kn.1} ×ˢ
      ((fun H : SimpleGraph (ℕ ⊕ Fin kn.2) ↦ (⟨kn.2, H⟩ : PoissonERGraph)) ''
        {H : SimpleGraph (ℕ ⊕ Fin kn.2) | (kn.1, ⟨kn.2, H⟩) ∈ E})
  have hpiece_meas : ∀ kn : ℕ × ℕ, MeasurableSet (piece kn) := fun ⟨k, n⟩ ↦
    (MeasurableSet.singleton k).prod (measurableSet_sigmaMkER_image
      (((measurable_const (a := k)).prodMk (measurable_sigmaMkER n)) hE))
  have hpart : E = ⋃ kn : ℕ × ℕ, piece kn := by
    ext ⟨k, ⟨n, H⟩⟩
    simp only [Set.mem_iUnion, piece, Set.mem_prod, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · intro hknH; exact ⟨(k, n), rfl, H, hknH, rfl⟩
    · rintro ⟨⟨k', n'⟩, rfl, H', hH', hmk⟩
      have hn' : n' = n := congrArg Sigma.fst hmk; subst hn'
      rwa [← sigmaMk_inj _ hmk]
  have hdisj : Pairwise fun a b ↦ Disjoint (piece a) (piece b) := by
    rintro ⟨k₁, n₁⟩ ⟨k₂, n₂⟩ hne
    rw [Set.disjoint_left]
    rintro ⟨k, ⟨n, H⟩⟩ ⟨hk₁, H₁, _, h₁⟩ ⟨hk₂, H₂, _, h₂⟩
    have hk' : k₁ = k₂ := (Set.mem_singleton_iff.mp hk₁).symm.trans (Set.mem_singleton_iff.mp hk₂)
    exact hne (Prod.ext hk' ((congrArg Sigma.fst h₁).trans (congrArg Sigma.fst h₂).symm))
  rw [hpart, measure_iUnion hdisj hpiece_meas, measure_iUnion hdisj hpiece_meas]
  exact tsum_congr fun ⟨k, n⟩ ↦ h k n
    (((measurable_const (a := k)).prodMk (measurable_sigmaMkER n)) hE)

/-- **Markov property of `G_{Poi}(α, p)`** (`lem:Markov`): exploring a stack vertex `Sum.inl r₀`
produces a core degree `K ~ Poisson(α p)` independent of the residual graph, which has law
`G_{Poi}(α(1 - p), p)`. -/
theorem map_exploreStepAt_poissonErdosRenyi (α : ℝ≥0) (p : unitInterval) (r₀ : ℕ) :
    (poissonErdosRenyi α p).map (exploreStepAt r₀) =
      (ProbabilityTheory.poissonMeasure (α * toNNReal p)).prod
        (poissonErdosRenyi (α * toNNReal (σ p)) p) := by
  refine prod_poissonER_ext fun k n {C} hC ↦ ?_
  have hS_meas : MeasurableSet
      ({k} ×ˢ ((fun H : SimpleGraph (ℕ ⊕ Fin n) ↦ (⟨n, H⟩ : PoissonERGraph)) '' C)) :=
    (MeasurableSet.singleton k).prod (measurableSet_sigmaMkER_image hC)
  rw [Measure.map_apply (measurable_exploreStepAt r₀) hS_meas, poissonErdosRenyi_def,
    Measure.bind_apply ((measurable_exploreStepAt r₀) hS_meas)
      (measurable_of_countable _).aemeasurable,
    Measure.prod_prod, poissonErdosRenyi_def,
    Measure.bind_apply (measurableSet_sigmaMkER_image hC)
      (measurable_of_countable _).aemeasurable,
    lintegral_countable', lintegral_countable']
  have hLHS : ∀ N : ℕ,
      ((poissonERCond N p).map
          (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)))
          (exploreStepAt r₀ ⁻¹'
            ({k} ×ˢ ((fun H : SimpleGraph (ℕ ⊕ Fin n) ↦ (⟨n, H⟩ : PoissonERGraph)) '' C))) *
          (ProbabilityTheory.poissonMeasure α) {N} =
        if N = n + k then
          (ENNReal.ofReal (((n + k).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ n) *
            poissonERCond n p C) *
            ProbabilityTheory.poissonMeasure α {n + k}
        else 0 := by
    intro N
    rw [Measure.map_apply (measurable_sigmaMkER N) ((measurable_exploreStepAt r₀) hS_meas)]
    by_cases hN : N = n + k
    · subst hN; rw [ite_eq_left rfl]; congr 1; exact poissonERCond_step_fiber_eq r₀ n k p C hC
    · rw [ite_eq_right hN]
      have hempty :
          (fun G : SimpleGraph (ℕ ⊕ Fin N) ↦ (⟨N, G⟩ : PoissonERGraph)) ⁻¹'
            (exploreStepAt r₀ ⁻¹'
              ({k} ×ˢ ((fun H : SimpleGraph (ℕ ⊕ Fin n) ↦ (⟨n, H⟩ : PoissonERGraph)) '' C))) =
            ∅ := by
        ext G
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hk hmem
        have hfst : (exploreStepAt r₀ ⟨N, G⟩).2.1 = n := by
          obtain ⟨H, _, hH⟩ := hmem; exact (congrArg Sigma.fst hH).symm
        have hle : (stackCoreNeighbors r₀ ⟨N, G⟩).card ≤ N := by
          simpa using (stackCoreNeighbors r₀ ⟨N, G⟩).card_le_univ
        simp only [exploreStepAt_fst, stackCoreDegree_def] at hk
        simp only [exploreStepAt_snd_fst, stackCoreDegree_def] at hfst
        omega
      rw [hempty, measure_empty, zero_mul]
  have hRHS : ∀ m : ℕ,
      ((poissonERCond m p).map
          (fun G : SimpleGraph (ℕ ⊕ Fin m) ↦ (⟨m, G⟩ : PoissonERGraph)))
          ((fun H : SimpleGraph (ℕ ⊕ Fin n) ↦ (⟨n, H⟩ : PoissonERGraph)) '' C) *
          (ProbabilityTheory.poissonMeasure (α * toNNReal (σ p))) {m} =
        if m = n then
          poissonERCond n p C * ProbabilityTheory.poissonMeasure (α * toNNReal (σ p)) {n}
        else 0 := by
    intro m
    rw [Measure.map_apply (measurable_sigmaMkER m) (measurableSet_sigmaMkER_image hC)]
    by_cases hm : m = n
    · subst hm; rw [ite_eq_left rfl, Set.preimage_image_eq _ (sigmaMk_inj m)]
    · rw [ite_eq_right hm]
      have hempty :
          (fun G : SimpleGraph (ℕ ⊕ Fin m) ↦ (⟨m, G⟩ : PoissonERGraph)) ⁻¹'
            ((fun H : SimpleGraph (ℕ ⊕ Fin n) ↦ (⟨n, H⟩ : PoissonERGraph)) '' C) = ∅ := by
        ext G; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        exact fun H _ hH ↦ hm (congrArg Sigma.fst hH).symm
      rw [hempty, measure_empty, zero_mul]
  rw [tsum_congr hLHS, tsum_congr hRHS, tsum_ite_eq, tsum_ite_eq]
  have hrearr :
      ENNReal.ofReal (((n + k).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ n) *
          poissonERCond n p C * ProbabilityTheory.poissonMeasure α {n + k} =
        (ProbabilityTheory.poissonMeasure α {n + k} *
          ENNReal.ofReal (((n + k).choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ n)) *
          poissonERCond n p C := by ring
  have hrearrR :
      ProbabilityTheory.poissonMeasure (α * toNNReal p) {k} *
          (poissonERCond n p C * ProbabilityTheory.poissonMeasure (α * toNNReal (σ p)) {n}) =
        (ProbabilityTheory.poissonMeasure (α * toNNReal p) {k} *
          ProbabilityTheory.poissonMeasure (α * toNNReal (σ p)) {n}) * poissonERCond n p C := by
    ring
  rw [hrearr, hrearrR]
  congr 1
  rw [poissonMeasure_singleton, poissonMeasure_singleton, poissonMeasure_singleton,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    poisson_mul_choose_eq α p n k]

/-- Specialization of the Markov property to the top stack vertex `Sum.inl 0`. -/
theorem map_exploreStep_poissonErdosRenyi (α : ℝ≥0) (p : unitInterval) :
    (poissonErdosRenyi α p).map exploreStep =
      (ProbabilityTheory.poissonMeasure (α * toNNReal p)).prod
        (poissonErdosRenyi (α * toNNReal (σ p)) p) :=
  map_exploreStepAt_poissonErdosRenyi α p 0

/-- Under `G_{Poi}(α, p)`, the core degree of stack vertex `Sum.inl r₀` has law
`Poisson(α p)`. -/
theorem hasLaw_stackCoreDegree_poissonErdosRenyi (α : ℝ≥0) (p : unitInterval) (r₀ : ℕ) :
    HasLaw (stackCoreDegree r₀) (ProbabilityTheory.poissonMeasure (α * toNNReal p))
      (poissonErdosRenyi α p) := by
  refine ⟨(measurable_stackCoreDegree r₀).aemeasurable, ?_⟩
  have hcomp : stackCoreDegree r₀ = Prod.fst ∘ exploreStepAt r₀ := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_exploreStepAt r₀),
    map_exploreStepAt_poissonErdosRenyi]
  simp

/-- Under `G_{Poi}(α, p)`, the residual graph after exploring `Sum.inl r₀` has law
`G_{Poi}(α(1 - p), p)`. -/
theorem hasLaw_exploreStepAt_snd_poissonErdosRenyi (α : ℝ≥0) (p : unitInterval) (r₀ : ℕ) :
    HasLaw (fun g ↦ (exploreStepAt r₀ g).2)
      (poissonErdosRenyi (α * toNNReal (σ p)) p) (poissonErdosRenyi α p) := by
  refine ⟨(measurable_snd.comp (measurable_exploreStepAt r₀)).aemeasurable, ?_⟩
  have hcomp : (fun g ↦ (exploreStepAt r₀ g).2) = Prod.snd ∘ exploreStepAt r₀ := rfl
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_exploreStepAt r₀),
    map_exploreStepAt_poissonErdosRenyi]
  simp

/-- Under `G_{Poi}(α, p)`, the discovered degree `stackCoreDegree r₀` and the residual graph
`(exploreStepAt r₀ ·).2` are independent. -/
theorem indepFun_stackCoreDegree_exploreStepAt (α : ℝ≥0) (p : unitInterval) (r₀ : ℕ) :
    IndepFun (stackCoreDegree r₀) (fun g ↦ (exploreStepAt r₀ g).2)
      (poissonErdosRenyi α p) := by
  rw [indepFun_iff_hasLaw_prodMk_prod (hasLaw_stackCoreDegree_poissonErdosRenyi α p r₀)
    (hasLaw_exploreStepAt_snd_poissonErdosRenyi α p r₀)]
  refine ⟨((measurable_stackCoreDegree r₀).prodMk
    (measurable_snd.comp (measurable_exploreStepAt r₀))).aemeasurable, ?_⟩
  have hpair : (fun g ↦ (stackCoreDegree r₀ g, (exploreStepAt r₀ g).2)) = exploreStepAt r₀ :=
    funext fun g ↦ Prod.ext rfl rfl
  rw [hpair, map_exploreStepAt_poissonErdosRenyi]

end Papers.arxiv_2211_01828
