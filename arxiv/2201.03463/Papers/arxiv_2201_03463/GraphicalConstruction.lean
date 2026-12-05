module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, "Universality of cutoff for
   exclusion with reservoirs", arXiv:2201.03463, https://arxiv.org/abs/2201.03463, DOI:
   https://doi.org/10.1214/22-aop1600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03463.ExclusionProcess
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Graphical Construction of the Exclusion Process with Reservoirs

Formalizes the canonical graphical probability space and coupled trajectory laws of Section 3.1
(`\label{sec:graphical}`) of Justin Salez, *Universality of cutoff for exclusion with reservoirs*
(`arXiv:2201.03463`, `draft.tex`, lines 506–545):

1. **Canonical graphical probability space and coupled trajectories**: `GraphSpace`, `graphMeasure`,
   `graphicalCount`, `graphicalX` ($X$), `graphicalXStar` ($X^\star$), `graphicalY` ($Y$), and
   `graphicalZ` ($Z$), with pathwise perturbation identities `graphicalX_eq_perturbMap`,
   `coordReal_graphicalX_eq`, and `graphicalX_extremal_eq_perturbMap`.
2. **Measurability and transition-law identity**: measurability of all graphical trajectories and
   `prob_graphicalX_eq_exclTransition` identifying the marginal law of `graphicalX x t` under
   `graphMeasure` with `exclTransition G ρ t x`.

## Main declarations

- `GraphSpace`, `graphMeasure`, `graphMeasure_def`, `graphicalCount`, `graphicalCount_def`,
  `graphicalX`, `graphicalX_def`, `graphicalXStar`, `graphicalXStar_def`, `graphicalY`,
  `graphicalY_def`, `graphicalZ`, `graphicalZ_def`.
- `graphicalX_eq_perturbMap`, `coordReal_graphicalX_eq`, `graphicalX_extremal_eq_perturbMap`.
- `measurable_uncurry_countable`, `measurable_graphicalFold_pair`, `measurable_graphicalFold_false`,
  `measurable_graphicalCount`, `measurable_graphicalX`, `measurable_graphicalY`,
  `measurable_graphicalZ`, `measurable_graphicalXStar`, `prob_graphicalX_eq_exclTransition`.

## Source correspondence

- `draft.tex` (`arXiv:2201.03463`):
  - Section 3.1 (`lines 506–545`, `\label{def:X}`, `\label{def:Z}`, `\label{perturbation}`):
    `GraphSpace`, `graphMeasure`, `graphicalCount`, `graphicalX`, `graphicalXStar`, `graphicalY`,
    `graphicalZ`, `graphicalX_eq_perturbMap`, `coordReal_graphicalX_eq`,
    `graphicalX_extremal_eq_perturbMap`, `prob_graphicalX_eq_exclTransition`.

-/

@[expose] public section

namespace Papers.arxiv_2201_03463

noncomputable section

open scoped BigOperators Matrix NNReal ENNReal Topology
open Filter Finset Function MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Graphical probability space and trajectories (`\label{def:X}`, `\label{def:Z}`) -/

section GraphicalSpace

/-- Canonical sample space `GraphSpace V` for the graphical construction:
`(((ℕ → ℝ≥0) × (ℕ → GraphEvent V)) × (ℕ → Bool)) × (V → Bool)`, grouping clock arrival times and
clock marks in the first factor so product projections factor cleanly. -/
abbrev GraphSpace (V : Type*) :=
  (((ℕ → ℝ≥0) × (ℕ → GraphEvent V)) × (ℕ → Bool)) × (V → Bool)

/-- Discrete measurable space structure on `GraphEvent V`. -/
instance instMeasurableSpaceGraphEvent (V : Type*) : MeasurableSpace (GraphEvent V) := ⊤

/-- Singleton measurability on `GraphEvent V`. -/
instance instMeasurableSingletonClassGraphEvent (V : Type*) :
    MeasurableSingletonClass (GraphEvent V) := ⟨fun _ ↦ trivial⟩

/-- Graphical product probability measure `graphMeasure G h0 h1` on `GraphSpace V`. -/
def graphMeasure {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : Measure (GraphSpace V) :=
  (((Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (graphClockRate G : ℝ)).prod
      (Measure.infinitePi fun _ : ℕ ↦ (isProbDist_eventDist G).toPMF.toMeasure)).prod
    (Measure.infinitePi fun _ : ℕ ↦ (isProbDist_boolBitDist h0 h1).toPMF.toMeasure)).prod
      (isProbDist_bernoulliProdDist h0 h1).toPMF.toMeasure

/-- Definitional expansion of `graphMeasure`. -/
theorem graphMeasure_def {V : Type*} [Fintype V] [DecidableEq V] (G : ReservoirNetwork V) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    graphMeasure G h0 h1 =
      (((Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure (graphClockRate G : ℝ)).prod
          (Measure.infinitePi fun _ : ℕ ↦ (isProbDist_eventDist G).toPMF.toMeasure)).prod
        (Measure.infinitePi fun _ : ℕ ↦ (isProbDist_boolBitDist h0 h1).toPMF.toMeasure)).prod
          (isProbDist_bernoulliProdDist h0 h1).toPMF.toMeasure := rfl

/-- `graphMeasure G h0 h1` is a probability measure on `GraphSpace V`. -/
instance instIsProbabilityMeasureGraphMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    IsProbabilityMeasure (graphMeasure G h0 h1) := by
  let _ : IsProbabilityMeasure (nnrealExpMeasure (graphClockRate G : ℝ)) :=
    isProbabilityMeasure_nnrealExpMeasure (graphClockRate_pos G)
  rw [graphMeasure_def]; infer_instance

/-- Total number of graphical clock arrivals by time `t : ℝ≥0`. -/
def graphicalCount {V : Type*} (t : ℝ≥0) (ω : GraphSpace V) : ℕ :=
  renewalCountNat (fun k (w : ℕ → ℝ≥0) ↦ w k) t ω.1.1.1

/-- Definitional expansion of `graphicalCount`. -/
theorem graphicalCount_def {V : Type*} (t : ℝ≥0) (ω : GraphSpace V) :
    graphicalCount t ω = renewalCountNat (fun k (w : ℕ → ℝ≥0) ↦ w k) t ω.1.1.1 := rfl

/-- Coupled exclusion trajectory `X(t)` starting from `x : V → Bool`. -/
def graphicalX {V : Type*} [DecidableEq V] (x : V → Bool) (t : ℝ≥0) (ω : GraphSpace V) :
    V → Bool :=
  graphicalFold ω.1.1.2 ω.1.2 (graphicalCount t ω) x

/-- Definitional expansion of `graphicalX`. -/
theorem graphicalX_def {V : Type*} [DecidableEq V] (x : V → Bool) (t : ℝ≥0) (ω : GraphSpace V) :
    graphicalX x t ω = graphicalFold ω.1.1.2 ω.1.2 (graphicalCount t ω) x := rfl

/-- Stationary coupled exclusion trajectory `X^\star(t)` starting from `ζ ~ π`. -/
def graphicalXStar {V : Type*} [DecidableEq V] (t : ℝ≥0) (ω : GraphSpace V) : V → Bool :=
  graphicalFold ω.1.1.2 ω.1.2 (graphicalCount t ω) ω.2

/-- Definitional expansion of `graphicalXStar`. -/
theorem graphicalXStar_def {V : Type*} [DecidableEq V] (t : ℝ≥0) (ω : GraphSpace V) :
    graphicalXStar t ω = graphicalFold ω.1.1.2 ω.1.2 (graphicalCount t ω) ω.2 := rfl

/-- Auxiliary zero-reservoir trajectory `Y(t)` starting from `x : V → Bool`. -/
def graphicalY {V : Type*} [DecidableEq V] (x : V → Bool) (t : ℝ≥0) (ω : GraphSpace V) :
    V → Bool :=
  graphicalFold ω.1.1.2 (fun _ ↦ false) (graphicalCount t ω) x

/-- Definitional expansion of `graphicalY`. -/
theorem graphicalY_def {V : Type*} [DecidableEq V] (x : V → Bool) (t : ℝ≥0) (ω : GraphSpace V) :
    graphicalY x t ω = graphicalFold ω.1.1.2 (fun _ ↦ false) (graphicalCount t ω) x := rfl

/-- Auxiliary zero-reservoir trajectory `Z(t)` starting from the all-occupied configuration `1`. -/
def graphicalZ {V : Type*} [DecidableEq V] (t : ℝ≥0) (ω : GraphSpace V) : V → Bool :=
  graphicalFold ω.1.1.2 (fun _ ↦ false) (graphicalCount t ω) (fun _ ↦ true)

/-- Definitional expansion of `graphicalZ`. -/
theorem graphicalZ_def {V : Type*} [DecidableEq V] (t : ℝ≥0) (ω : GraphSpace V) :
    graphicalZ t ω = graphicalFold ω.1.1.2 (fun _ ↦ false) (graphicalCount t ω) (fun _ ↦ true) :=
  rfl

/-- Pathwise perturbative coupling identity: at every time `t : ℝ≥0` and sample `ω`,
`X(t) = perturbMap (X^\star(t)) (Y(t)) (Z(t))`. -/
theorem graphicalX_eq_perturbMap {V : Type*} [DecidableEq V] (x : V → Bool) (t : ℝ≥0)
    (ω : GraphSpace V) :
    graphicalX x t ω = perturbMap (graphicalXStar t ω) (graphicalY x t ω) (graphicalZ t ω) :=
  graphicalFold_perturbMap ω.1.1.2 ω.1.2 (graphicalCount t ω) ω.2 x

/-- Coordinatewise algebraic perturbation identity:
`X_i(t) = (1 - Z_i(t)) X_i^\star(t) + Z_i(t) Y_i(t)`. -/
theorem coordReal_graphicalX_eq {V : Type*} [DecidableEq V] (x : V → Bool) (t : ℝ≥0)
    (ω : GraphSpace V) (i : V) :
    coordReal i (graphicalX x t ω) =
      (1 - coordReal i (graphicalZ t ω)) * coordReal i (graphicalXStar t ω) +
        coordReal i (graphicalZ t ω) * coordReal i (graphicalY x t ω) := by
  rw [graphicalX_eq_perturbMap, coordReal_perturbMap]

/-- When `x = fun _ ↦ false`, `graphicalY (fun _ ↦ false) t ω = fun _ ↦ false`. -/
@[simp, grind =]
theorem graphicalY_const_false {V : Type*} [DecidableEq V] (t : ℝ≥0) (ω : GraphSpace V) :
    graphicalY (fun _ ↦ false) t ω = fun _ ↦ false :=
  graphicalFold_false_const_false ω.1.1.2 (graphicalCount t ω)

/-- When `x = fun _ ↦ true`, `graphicalY (fun _ ↦ true) t ω = graphicalZ t ω`. -/
@[simp, grind =]
theorem graphicalY_const_true {V : Type*} [DecidableEq V] (t : ℝ≥0) (ω : GraphSpace V) :
    graphicalY (fun _ ↦ true) t ω = graphicalZ t ω := rfl

/-- Extremal replacement simplification: when `x = extremalState V ρ`, `Y(t)` in `perturbMap` can
be replaced deterministically by `extremalState V ρ`. -/
theorem graphicalX_extremal_eq_perturbMap {V : Type*} [DecidableEq V] (ρ : ℝ) (t : ℝ≥0)
    (ω : GraphSpace V) :
    graphicalX (extremalState V ρ) t ω =
      perturbMap (graphicalXStar t ω) (extremalState V ρ) (graphicalZ t ω) := by
  rw [graphicalX_eq_perturbMap]
  by_cases hρ : ρ ≤ 1 / 2
  · have hext : extremalState V ρ = fun _ ↦ true := by
      ext i; simp only [extremalState_apply, decide_eq_true_eq]; exact hρ
    ext i; rw [hext]; simp only [graphicalY_const_true, perturbMap_apply, perturbCoord_def]
    cases graphicalZ t ω i <;> rfl
  · have hext : extremalState V ρ = fun _ ↦ false := by
      ext i; simp only [extremalState_apply, decide_eq_false_iff_not]; exact hρ
    rw [hext, graphicalY_const_false]

/-! ### 2. Measurability and transition-law identities -/

/-- Uncurried measurability when the second coordinate is countable with measurable singletons. -/
theorem measurable_uncurry_countable {α β γ : Type*} [MeasurableSpace α]
    [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ b, Measurable (fun a ↦ f a b)) :
    Measurable (fun p : α × β ↦ f p.1 p.2) := by
  intro s hs
  have heq : (fun p : α × β ↦ f p.1 p.2) ⁻¹' s =
      ⋃ b : β, ((fun a ↦ f a b) ⁻¹' s) ×ˢ ({b} : Set β) := by
    ext ⟨a, b⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun b ↦ (hf b hs).prod (measurableSet_singleton b)

/-- Measurability of the `n`-step graphical fold map. -/
theorem measurable_graphicalFold_pair {V : Type*} [Finite V] [DecidableEq V]
    (n : ℕ) (x : V → Bool) :
    Measurable (fun p : (ℕ → GraphEvent V) × (ℕ → Bool) ↦ graphicalFold p.1 p.2 n x) := by
  induction n generalizing x with
  | zero => exact measurable_const
  | succ n ih =>
    have hstep : Measurable (fun p : (ℕ → GraphEvent V) × (ℕ → Bool) ↦
        graphicalStep (p.1 0) (p.2 0) x) := by
      have h1 : Measurable (fun q : GraphEvent V × Bool ↦ graphicalStep q.1 q.2 x) :=
        measurable_uncurry_countable (f := fun (e : GraphEvent V) (b : Bool) ↦ graphicalStep e b x)
          fun _ ↦ measurable_from_top
      have h0e : Measurable (fun p : (ℕ → GraphEvent V) × (ℕ → Bool) ↦ p.1 0) :=
        (measurable_pi_apply 0).comp measurable_fst
      have h0b : Measurable (fun p : (ℕ → GraphEvent V) × (ℕ → Bool) ↦ p.2 0) :=
        (measurable_pi_apply 0).comp measurable_snd
      exact h1.comp (h0e.prodMk h0b)
    have hshift : Measurable (fun p : (ℕ → GraphEvent V) × (ℕ → Bool) ↦
        ((fun k ↦ p.1 (k + 1)), (fun k ↦ p.2 (k + 1)))) :=
      (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_fst).prodMk
        (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (k + 1)).comp measurable_snd)
    have hun : Measurable (fun q : ((ℕ → GraphEvent V) × (ℕ → Bool)) × (V → Bool) ↦
        graphicalFold q.1.1 q.1.2 n q.2) :=
      measurable_uncurry_countable fun z ↦ ih z
    exact hun.comp (hshift.prodMk hstep)

/-- Measurability of the `n`-step zero-bit graphical fold map. -/
theorem measurable_graphicalFold_false {V : Type*} [Finite V] [DecidableEq V]
    (n : ℕ) (x : V → Bool) :
    Measurable (fun e : ℕ → GraphEvent V ↦ graphicalFold e (fun _ ↦ false) n x) :=
  (measurable_graphicalFold_pair n x).comp (measurable_id.prodMk measurable_const)

/-- Measurability of `graphicalCount t`. -/
theorem measurable_graphicalCount {V : Type*} (t : ℝ≥0) :
    Measurable (graphicalCount (V := V) t) :=
  (measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) t).comp
    (measurable_fst.comp (measurable_fst.comp measurable_fst))

/-- Measurability of `graphicalX x t`. -/
theorem measurable_graphicalX {V : Type*} [Finite V] [DecidableEq V]
    (x : V → Bool) (t : ℝ≥0) : Measurable (graphicalX x t) := by
  have hun : Measurable (fun q : ((ℕ → GraphEvent V) × (ℕ → Bool)) × ℕ ↦
      graphicalFold q.1.1 q.1.2 q.2 x) :=
    measurable_uncurry_countable fun n ↦ measurable_graphicalFold_pair n x
  exact hun.comp (((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk (measurable_graphicalCount t))

/-- Measurability of `graphicalY x t`. -/
theorem measurable_graphicalY {V : Type*} [Finite V] [DecidableEq V]
    (x : V → Bool) (t : ℝ≥0) : Measurable (graphicalY x t) := by
  have hun : Measurable (fun q : (ℕ → GraphEvent V) × ℕ ↦
      graphicalFold q.1 (fun _ ↦ false) q.2 x) :=
    measurable_uncurry_countable fun n ↦ measurable_graphicalFold_false n x
  exact hun.comp
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_graphicalCount t))

/-- Measurability of `graphicalZ t`. -/
theorem measurable_graphicalZ {V : Type*} [Finite V] [DecidableEq V] (t : ℝ≥0) :
    Measurable (graphicalZ (V := V) t) :=
  measurable_graphicalY (fun _ ↦ true) t

/-- Measurability of `graphicalXStar t`. -/
theorem measurable_graphicalXStar {V : Type*} [Finite V] [DecidableEq V] (t : ℝ≥0) :
    Measurable (graphicalXStar (V := V) t) :=
  (measurable_uncurry_countable fun z ↦ measurable_graphicalX z t).comp
    (measurable_id.prodMk measurable_snd)

/-- Prepend a single head element `a` to a sequence `w : ℕ → α`. -/
def consSeq {α : Type*} (a : α) (w : ℕ → α) : ℕ → α
  | 0 => a
  | n + 1 => w n

/-- Measurability of `consSeq` on the product `α × (ℕ → α)`. -/
theorem measurable_consSeq {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : α × (ℕ → α) ↦ consSeq p.1 p.2) :=
  measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => exact measurable_fst
    | succ k => exact (measurable_pi_apply k).comp measurable_snd

/-- Pushforward of `μ₀.prod (Measure.infinitePi (fun _ ↦ μ₀))` under `consSeq` equals
`Measure.infinitePi (fun _ ↦ μ₀)` for any probability measure `μ₀`. -/
theorem map_prod_consSeq_infinitePi {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] :
    (μ₀.prod (Measure.infinitePi fun _ : ℕ ↦ μ₀)).map
        (fun p : α × (ℕ → α) ↦ consSeq p.1 p.2) =
      Measure.infinitePi fun _ : ℕ ↦ μ₀ := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_consSeq
    (.pi (Finset.countable_toSet s) fun i _ ↦ ht i)]
  classical
  let s' : Finset ℕ := s.preimage Nat.succ (Nat.succ_injective.injOn)
  by_cases h0 : 0 ∈ s
  · have hpre : (fun p : α × (ℕ → α) ↦ consSeq p.1 p.2) ⁻¹'
        Set.pi (↑s) t = t 0 ×ˢ Set.pi (↑s') (fun k ↦ t (k + 1)) := by
      ext ⟨a, w⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, s',
        Finset.mem_preimage]
      refine ⟨fun h ↦ ⟨h 0 h0, fun k hk ↦ h (k + 1) hk⟩, fun ⟨ha, hw⟩ n hn ↦ ?_⟩
      cases n with
      | zero => exact ha
      | succ k => exact hw k hn
    rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun k _ ↦ ht (k + 1),
      ← Finset.mul_prod_erase s _ h0]
    congr 1
    refine Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ Finset.mem_erase.mpr
      ⟨Nat.succ_ne_zero k, (Finset.mem_preimage (f := Nat.succ)).mp hk⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨hn0, hns⟩ := Finset.mem_erase.mp hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact ⟨k, (Finset.mem_preimage (f := Nat.succ)).mpr hns, rfl⟩
  · have hpre : (fun p : α × (ℕ → α) ↦ consSeq p.1 p.2) ⁻¹'
        Set.pi (↑s) t = Set.univ ×ˢ Set.pi (↑s') (fun k ↦ t (k + 1)) := by
      ext ⟨a, w⟩; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod,
        Set.mem_univ, true_and, s', Finset.mem_preimage]
      refine ⟨fun h k hk ↦ h (k + 1) hk, fun hw n hn ↦ ?_⟩
      cases n with
      | zero => exact absurd hn h0
      | succ k => exact hw k hn
    rw [hpre, Measure.prod_prod, measure_univ, one_mul,
      Measure.infinitePi_pi _ fun k _ ↦ ht (k + 1)]
    refine Finset.prod_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ (Finset.mem_preimage (f := Nat.succ)).mp hk)
      (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun n hn ↦ ?_) (fun _ _ ↦ rfl)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (fun hn0 ↦ h0 (hn0 ▸ hn))
    exact ⟨k, (Finset.mem_preimage (f := Nat.succ)).mpr hn, rfl⟩

private lemma measure_graphicalFold_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (n : ℕ) (x y : V → Bool) :
    ((Measure.infinitePi fun _ : ℕ ↦ (isProbDist_eventDist G).toPMF.toMeasure).prod
        (Measure.infinitePi fun _ : ℕ ↦ (isProbDist_boolBitDist h0 h1).toPMF.toMeasure))
      {q | graphicalFold q.1 q.2 n x = y} =
      ENNReal.ofReal
        ((Matrix.uniformizedChain (exclGenerator G ρ) (graphClockRate G : ℝ) ^ n) x y) := by
  let μE := (isProbDist_eventDist G).toPMF.toMeasure
  let μB := (isProbDist_boolBitDist h0 h1).toPMF.toMeasure
  let PE := Measure.infinitePi fun _ : ℕ ↦ μE
  let PB := Measure.infinitePi fun _ : ℕ ↦ μB
  let P := Matrix.uniformizedChain (exclGenerator G ρ) (graphClockRate G : ℝ)
  have hdep := departureRate_exclGenerator_le_graphClockRate G h0 h1
  induction n generalizing x with
  | zero =>
    by_cases hxy : x = y
    · subst hxy
      have huniv : {q : (ℕ → GraphEvent V) × (ℕ → Bool) | graphicalFold q.1 q.2 0 x = x} =
          Set.univ := by ext q; simp
      rw [huniv, measure_univ]; simp
    · have hemp : {q : (ℕ → GraphEvent V) × (ℕ → Bool) | graphicalFold q.1 q.2 0 x = y} =
          ∅ := by ext q; simp [hxy]
      rw [hemp, measure_empty]; simp [hxy]
  | succ n ih =>
    have hPn_nn : ∀ a b, 0 ≤ (P ^ n) a b := fun a b ↦
      (Matrix.isStochasticMatrix_uniformizedChain_pow (isMarkovGenerator_exclGenerator G h0 h1)
        (graphClockRate_pos G) hdep n).nonneg a b
    let S : Set ((ℕ → GraphEvent V) × (ℕ → Bool)) := {q | graphicalFold q.1 q.2 (n + 1) x = y}
    have hS : MeasurableSet S :=
      (measurable_graphicalFold_pair (n + 1) x) (measurableSet_singleton y)
    have hrew : (PE.prod PB) S = ∫⁻ q, S.indicator 1 q ∂(PE.prod PB) :=
      (lintegral_indicator_one hS).symm
    change (PE.prod PB) S = ENNReal.ofReal ((P ^ (n + 1)) x y)
    rw [hrew, lintegral_prod (S.indicator 1) (measurable_const.indicator hS).aemeasurable]
    have houter :
        (∫⁻ e, ∫⁻ u, S.indicator 1 (e, u) ∂PB ∂PE) =
          ∫⁻ e₀, ∫⁻ e', ∫⁻ u₀, ∫⁻ u',
            ({q : (ℕ → GraphEvent V) × (ℕ → Bool) |
              graphicalFold q.1 q.2 n (graphicalStep e₀ u₀ x) = y}).indicator 1 (e', u')
              ∂PB ∂μB ∂PE ∂μE := by
      have hm_inner : Measurable (fun e : ℕ → GraphEvent V ↦ ∫⁻ u, S.indicator 1 (e, u) ∂PB) :=
        Measurable.lintegral_prod_right' (measurable_const.indicator hS)
      have hPE_cons : (μE.prod PE).map (fun p : GraphEvent V × (ℕ → GraphEvent V) ↦
          consSeq p.1 p.2) = PE := map_prod_consSeq_infinitePi μE
      have hPB_cons : (μB.prod PB).map (fun p : Bool × (ℕ → Bool) ↦
          consSeq p.1 p.2) = PB := map_prod_consSeq_infinitePi μB
      have hm_a : Measurable (fun a : GraphEvent V × (ℕ → GraphEvent V) ↦
          ∫⁻ u, S.indicator 1 (consSeq a.1 a.2, u) ∂PB) := hm_inner.comp measurable_consSeq
      nth_rw 1 [← hPE_cons]
      rw [lintegral_map hm_inner measurable_consSeq, lintegral_prod _ hm_a.aemeasurable]
      refine lintegral_congr fun e₀ ↦ lintegral_congr fun e' ↦ ?_
      have hm_u : Measurable (fun u : ℕ → Bool ↦ S.indicator 1 (consSeq e₀ e', u)) :=
        ((measurable_const (a := (1 : ℝ≥0∞))).indicator hS).comp
          ((measurable_const (a := consSeq e₀ e')).prodMk measurable_id)
      have hm_b : Measurable (fun a : Bool × (ℕ → Bool) ↦
          S.indicator 1 (consSeq e₀ e', consSeq a.1 a.2)) := hm_u.comp measurable_consSeq
      nth_rw 1 [← hPB_cons]
      rw [lintegral_map hm_u measurable_consSeq, lintegral_prod _ hm_b.aemeasurable]
      refine lintegral_congr fun u₀ ↦ lintegral_congr fun u' ↦ ?_
      have heq_mem : (consSeq e₀ e', consSeq u₀ u') ∈ S ↔
          graphicalFold e' u' n (graphicalStep e₀ u₀ x) = y := by
        simp [S, graphicalFold_succ, consSeq]
      by_cases h : graphicalFold e' u' n (graphicalStep e₀ u₀ x) = y
      · simp [heq_mem, h]
      · simp [heq_mem, h]
    rw [houter]
    have hinner (e₀ : GraphEvent V) (u₀ : Bool) :
        (∫⁻ e', ∫⁻ u', ({q : (ℕ → GraphEvent V) × (ℕ → Bool) |
            graphicalFold q.1 q.2 n (graphicalStep e₀ u₀ x) = y}).indicator 1 (e', u') ∂PB ∂PE) =
          ENNReal.ofReal ((P ^ n) (graphicalStep e₀ u₀ x) y) := by
      let Sn : Set ((ℕ → GraphEvent V) × (ℕ → Bool)) :=
        {q | graphicalFold q.1 q.2 n (graphicalStep e₀ u₀ x) = y}
      have hSn : MeasurableSet Sn :=
        (measurable_graphicalFold_pair n (graphicalStep e₀ u₀ x)) (measurableSet_singleton y)
      calc (∫⁻ e', ∫⁻ u', Sn.indicator 1 (e', u') ∂PB ∂PE)
          = ∫⁻ q, Sn.indicator 1 q ∂(PE.prod PB) :=
            (lintegral_prod (Sn.indicator 1) (measurable_const.indicator hSn).aemeasurable).symm
        _ = (PE.prod PB) Sn := lintegral_indicator_one hSn
        _ = ENNReal.ofReal ((P ^ n) (graphicalStep e₀ u₀ x) y) := ih (graphicalStep e₀ u₀ x)
    have hswap_int (e₀ : GraphEvent V) :
        (∫⁻ e', ∫⁻ u₀, ∫⁻ u', ({q : (ℕ → GraphEvent V) × (ℕ → Bool) |
            graphicalFold q.1 q.2 n (graphicalStep e₀ u₀ x) = y}).indicator 1 (e', u')
            ∂PB ∂μB ∂PE) =
          ∫⁻ u₀, ENNReal.ofReal ((P ^ n) (graphicalStep e₀ u₀ x) y) ∂μB := by
      have hm_u0 (u₀ : Bool) :
          Measurable (fun e' : ℕ → GraphEvent V ↦
            ∫⁻ u', ({q : (ℕ → GraphEvent V) × (ℕ → Bool) |
              graphicalFold q.1 q.2 n (graphicalStep e₀ u₀ x) = y}).indicator 1 (e', u') ∂PB) :=
        Measurable.lintegral_prod_right' (measurable_const.indicator
          ((measurable_graphicalFold_pair n (graphicalStep e₀ u₀ x)) (measurableSet_singleton y)))
      have hind : Measurable (fun p : (ℕ → GraphEvent V) × Bool ↦
          ∫⁻ u', ({q : (ℕ → GraphEvent V) × (ℕ → Bool) |
            graphicalFold q.1 q.2 n (graphicalStep e₀ p.2 x) = y}).indicator 1 (p.1, u') ∂PB) :=
        measurable_uncurry_countable hm_u0
      rw [lintegral_lintegral_swap hind.aemeasurable]
      exact lintegral_congr fun u₀ ↦ hinner e₀ u₀
    have hfin_int :
        (∫⁻ e₀, ∫⁻ e', ∫⁻ u₀, ∫⁻ u', ({q : (ℕ → GraphEvent V) × (ℕ → Bool) |
            graphicalFold q.1 q.2 n (graphicalStep e₀ u₀ x) = y}).indicator 1 (e', u')
            ∂PB ∂μB ∂PE ∂μE) =
          ∑ e₀ : GraphEvent V, ENNReal.ofReal (eventDist G e₀) *
            ∑ u₀ : Bool, ENNReal.ofReal (boolBitDist ρ u₀) *
              ENNReal.ofReal ((P ^ n) (graphicalStep e₀ u₀ x) y) := by
      have h1 : (∫⁻ e₀, ∫⁻ e', ∫⁻ u₀, ∫⁻ u', ({q : (ℕ → GraphEvent V) × (ℕ → Bool) |
            graphicalFold q.1 q.2 n (graphicalStep e₀ u₀ x) = y}).indicator 1 (e', u')
            ∂PB ∂μB ∂PE ∂μE) =
          ∫⁻ e₀, ∫⁻ u₀, ENNReal.ofReal ((P ^ n) (graphicalStep e₀ u₀ x) y) ∂μB ∂μE :=
        lintegral_congr fun e₀ ↦ hswap_int e₀
      rw [h1, lintegral_fintype]
      refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
      rw [lintegral_fintype]
      have hμE : μE {e₀} = ENNReal.ofReal (eventDist G e₀) := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton e₀), IsProbDist.toPMF_apply]
      rw [hμE, mul_comm]; congr 1
      refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
      have hμB : μB {u₀} = ENNReal.ofReal (boolBitDist ρ u₀) := by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton u₀), IsProbDist.toPMF_apply]
      rw [hμB, mul_comm]
    rw [hfin_int]
    have hterm (e₀ : GraphEvent V) (u₀ : Bool) :
        ENNReal.ofReal (eventDist G e₀) *
            (ENNReal.ofReal (boolBitDist ρ u₀) *
              ENNReal.ofReal ((P ^ n) (graphicalStep e₀ u₀ x) y)) =
          ENNReal.ofReal (eventDist G e₀ * boolBitDist ρ u₀ *
            (P ^ n) (graphicalStep e₀ u₀ x) y) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul ((isProbDist_eventDist G).nonneg e₀),
        ← ENNReal.ofReal_mul (mul_nonneg ((isProbDist_eventDist G).nonneg e₀)
          ((isProbDist_boolBitDist h0 h1).nonneg u₀))]
    have hsum_u (e₀ : GraphEvent V) :
        ENNReal.ofReal (eventDist G e₀) *
            (∑ u₀ : Bool, ENNReal.ofReal (boolBitDist ρ u₀) *
              ENNReal.ofReal ((P ^ n) (graphicalStep e₀ u₀ x) y)) =
          ENNReal.ofReal (∑ u₀ : Bool,
            eventDist G e₀ * boolBitDist ρ u₀ * (P ^ n) (graphicalStep e₀ u₀ x) y) := by
      rw [Finset.mul_sum]
      simp_rw [hterm e₀]
      rw [← ENNReal.ofReal_sum_of_nonneg fun u₀ _ ↦
        mul_nonneg (mul_nonneg ((isProbDist_eventDist G).nonneg e₀)
          ((isProbDist_boolBitDist h0 h1).nonneg u₀)) (hPn_nn _ _)]
    simp_rw [hsum_u]
    rw [← ENNReal.ofReal_sum_of_nonneg fun e₀ _ ↦ Finset.sum_nonneg fun u₀ _ ↦
      mul_nonneg (mul_nonneg ((isProbDist_eventDist G).nonneg e₀)
        ((isProbDist_boolBitDist h0 h1).nonneg u₀)) (hPn_nn _ _)]
    congr 1
    have hsplit (e₀ : GraphEvent V) (u₀ : Bool) :
        eventDist G e₀ * boolBitDist ρ u₀ * (P ^ n) (graphicalStep e₀ u₀ x) y =
          ∑ z : V → Bool, (eventDist G e₀ * boolBitDist ρ u₀ *
            (if graphicalStep e₀ u₀ x = z then 1 else 0)) * (P ^ n) z y := by
      have hite (z : V → Bool) :
          (eventDist G e₀ * boolBitDist ρ u₀ *
              (if graphicalStep e₀ u₀ x = z then 1 else 0)) * (P ^ n) z y =
            if z = graphicalStep e₀ u₀ x then
              eventDist G e₀ * boolBitDist ρ u₀ * (P ^ n) (graphicalStep e₀ u₀ x) y else 0 := by
        by_cases hz : graphicalStep e₀ u₀ x = z
        · subst hz; simp
        · simp [hz, Ne.symm hz]
      simp_rw [hite]; simp
    simp_rw [hsplit]
    calc ∑ e₀ : GraphEvent V, ∑ u₀ : Bool, ∑ z : V → Bool,
          (eventDist G e₀ * boolBitDist ρ u₀ *
            (if graphicalStep e₀ u₀ x = z then 1 else 0)) * (P ^ n) z y
        = ∑ e₀ : GraphEvent V, ∑ z : V → Bool, ∑ u₀ : Bool,
            (eventDist G e₀ * boolBitDist ρ u₀ *
              (if graphicalStep e₀ u₀ x = z then 1 else 0)) * (P ^ n) z y :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ z : V → Bool, ∑ e₀ : GraphEvent V, ∑ u₀ : Bool,
            (eventDist G e₀ * boolBitDist ρ u₀ *
              (if graphicalStep e₀ u₀ x = z then 1 else 0)) * (P ^ n) z y :=
          Finset.sum_comm
      _ = ∑ z : V → Bool, P x z * (P ^ n) z y := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          simp_rw [← Finset.sum_mul]
          congr 1; exact sum_eventDist_boolBitDist_graphicalStep G ρ x z
      _ = (P ^ (n + 1)) x y := by rw [pow_succ', Matrix.mul_apply]

/-- Transition distribution identity: for all `0 ≤ ρ ≤ 1`, `0 ≤ t`, and `x, y : V → Bool`,
`(graphMeasure G h0 h1).real {ω | graphicalX x ⟨t, ht⟩ ω = y} = exclTransition G ρ t x y`. -/
theorem prob_graphicalX_eq_exclTransition {V : Type*} [Fintype V] [DecidableEq V]
    (G : ReservoirNetwork V) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (x y : V → Bool) :
    (graphMeasure G h0 h1).real {ω | graphicalX x ⟨t, ht⟩ ω = y} =
      exclTransition G ρ t x y := by
  let tNN : ℝ≥0 := ⟨t, ht⟩
  let μT := nnrealExpMeasure (graphClockRate G : ℝ)
  let PT := Measure.infinitePi fun _ : ℕ ↦ μT
  let μE := (isProbDist_eventDist G).toPMF.toMeasure
  let PE := Measure.infinitePi fun _ : ℕ ↦ μE
  let μB := (isProbDist_boolBitDist h0 h1).toPMF.toMeasure
  let PB := Measure.infinitePi fun _ : ℕ ↦ μB
  let μPi := (isProbDist_bernoulliProdDist (V := V) h0 h1).toPMF.toMeasure
  let P := Matrix.uniformizedChain (exclGenerator G ρ) (graphClockRate G : ℝ)
  let _ : IsProbabilityMeasure μT := isProbabilityMeasure_nnrealExpMeasure (graphClockRate_pos G)
  have hT_law : ∀ k : ℕ, HasLaw (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ))
      (expMeasure (graphClockRate G : ℝ)) PT := fun k ↦ by
    refine ⟨measurable_coe_nnreal_real.comp (measurable_pi_apply k) |>.aemeasurable, ?_⟩
    have hcomp : (fun w : ℕ → ℝ≥0 ↦ (w k : ℝ)) = NNReal.toReal ∘ (fun w : ℕ → ℝ≥0 ↦ w k) := rfl
    rw [hcomp, ← Measure.map_map measurable_coe_nnreal_real (measurable_pi_apply k),
      Measure.infinitePi_map_eval]
    change (nnrealExpMeasure (graphClockRate G : ℝ)).map NNReal.toReal =
      expMeasure (graphClockRate G : ℝ)
    rw [nnrealExpMeasure_def, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    have hae : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[expMeasure (graphClockRate G : ℝ)] id := by
      filter_upwards [ae_pos_expMeasure (graphClockRate G : ℝ)] with r hr
      exact Real.coe_toNNReal r hr.le
    rw [Measure.map_congr hae, Measure.map_id]
  have hindep : iIndepFun (fun k (w : ℕ → ℝ≥0) ↦ w k) PT :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hcount_law (n : ℕ) :
      PT.real {w | renewalCountNat (fun k w ↦ w k) tNN w = n} =
        Real.exp (-((graphClockRate G : ℝ) * t)) *
          (((graphClockRate G : ℝ) * t) ^ n / (n.factorial : ℝ)) := by
    rw [measureReal_renewalCountNat_eq_of_expMeasure hindep hT_law]
    have ht_coe : (tNN : ℝ) = t := rfl
    rw [ht_coe, mul_div_assoc]
  let S_n (n : ℕ) : Set (GraphSpace V) :=
    {ω | renewalCountNat (fun k w ↦ w k) tNN ω.1.1.1 = n ∧ graphicalFold ω.1.1.2 ω.1.2 n x = y}
  have hunion : {ω : GraphSpace V | graphicalX x tNN ω = y} = ⋃ n : ℕ, S_n n := by
    ext ω; simp [S_n, graphicalX_def, graphicalCount_def]
  have hdisj : Pairwise (Disjoint on S_n) := by
    intro m n hmn; change Disjoint (S_n m) (S_n n); rw [Set.disjoint_left]
    rintro ω ⟨hm, _⟩ ⟨hn, _⟩
    exact hmn (hm.symm.trans hn)
  have hmeas_n (n : ℕ) : MeasurableSet (S_n n) :=
    ((measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) tNN).comp
        (measurable_fst.comp (measurable_fst.comp measurable_fst))
        (measurableSet_singleton n)).inter
      (((measurable_graphicalFold_pair n x).comp
        ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))) (measurableSet_singleton y))
  have hSn_meas (n : ℕ) :
      (graphMeasure G h0 h1) (S_n n) =
        PT {w | renewalCountNat (fun k w ↦ w k) tNN w = n} *
          (PE.prod PB) {q | graphicalFold q.1 q.2 n x = y} := by
    let A : Set (ℕ → ℝ≥0) := {w | renewalCountNat (fun k w ↦ w k) tNN w = n}
    let B : Set ((ℕ → GraphEvent V) × (ℕ → Bool)) := {q | graphicalFold q.1 q.2 n x = y}
    have hA : MeasurableSet A :=
      (measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) tNN) (measurableSet_singleton n)
    have hB : MeasurableSet B := (measurable_graphicalFold_pair n x) (measurableSet_singleton y)
    let S' : Set (((ℕ → ℝ≥0) × (ℕ → GraphEvent V)) × (ℕ → Bool)) :=
      {r | r.1.1 ∈ A ∧ (r.1.2, r.2) ∈ B}
    have hEq : S_n n = S' ×ˢ Set.univ := by ext ω; simp [S_n, S', A, B]
    rw [hEq]; change (((PT.prod PE).prod PB).prod μPi) (S' ×ˢ Set.univ) = PT A * (PE.prod PB) B
    rw [Measure.prod_prod, measure_univ, mul_one]
    have hS' : MeasurableSet S' :=
      (hA.preimage (measurable_fst.comp measurable_fst)).inter
        (hB.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    rw [← lintegral_indicator_one hS',
      lintegral_prod (S'.indicator 1) (measurable_const.indicator hS').aemeasurable]
    have hinner (p : (ℕ → ℝ≥0) × (ℕ → GraphEvent V)) :
        (∫⁻ u, S'.indicator 1 (p, u) ∂PB) =
          A.indicator 1 p.1 * ∫⁻ u, B.indicator 1 (p.2, u) ∂PB := by
      by_cases hp : p.1 ∈ A
      · simp only [Set.indicator_of_mem hp, Pi.one_apply, one_mul]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : (p.2, u) ∈ B <;> simp [S', hp, hu]
      · simp only [Set.indicator_of_notMem hp, zero_mul]
        refine (lintegral_congr fun u ↦ ?_).trans lintegral_zero
        simp [S', hp]
    simp_rw [hinner]
    have hm_p : Measurable (fun p : (ℕ → ℝ≥0) × (ℕ → GraphEvent V) ↦
        A.indicator 1 p.1 * ∫⁻ u, B.indicator 1 (p.2, u) ∂PB) :=
      (((measurable_const (a := (1 : ℝ≥0∞))).indicator hA).comp measurable_fst).mul
        ((Measurable.lintegral_prod_right'
          ((measurable_const (a := (1 : ℝ≥0∞))).indicator hB)).comp measurable_snd)
    rw [lintegral_prod _ hm_p.aemeasurable]
    have hpull (w : ℕ → ℝ≥0) :
        (∫⁻ e, A.indicator (1 : (ℕ → ℝ≥0) → ℝ≥0∞) w * (∫⁻ u, B.indicator 1 (e, u) ∂PB) ∂PE) =
          A.indicator 1 w * ∫⁻ e, ∫⁻ u, B.indicator 1 (e, u) ∂PB ∂PE :=
      lintegral_const_mul _ (Measurable.lintegral_prod_right' (measurable_const.indicator hB))
    have hA_ind : Measurable (A.indicator (1 : (ℕ → ℝ≥0) → ℝ≥0∞)) :=
      (show Measurable (1 : (ℕ → ℝ≥0) → ℝ≥0∞) from measurable_const).indicator hA
    simp_rw [hpull]
    rw [lintegral_mul_const _ hA_ind, lintegral_indicator_one hA,
      ← lintegral_prod (B.indicator 1) (measurable_const.indicator hB).aemeasurable,
      lintegral_indicator_one hB]
  have hmeas_prob :
      (graphMeasure G h0 h1) {ω | graphicalX x tNN ω = y} =
        ∑' n : ℕ, ENNReal.ofReal
          (Real.exp (-((graphClockRate G : ℝ) * t)) *
            (((graphClockRate G : ℝ) * t) ^ n / (n.factorial : ℝ)) * (P ^ n) x y) := by
    rw [hunion, measure_iUnion hdisj hmeas_n]
    refine tsum_congr fun n ↦ ?_
    rw [hSn_meas n, measure_graphicalFold_eq_pow G h0 h1 n x y, ← ofReal_measureReal, hcount_law n,
      ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg
        (mul_nonneg (graphClockRate_pos G).le ht) n) (Nat.cast_nonneg _)))]
  have hsum_unif := Matrix.hasSum_exp_smul_uniformizedChain_apply
    (exclGenerator G ρ) (graphClockRate_pos G).ne' t x y
  have hdep := departureRate_exclGenerator_le_graphClockRate G h0 h1
  have htsum_eq :
      (∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-((graphClockRate G : ℝ) * t)) *
          (((graphClockRate G : ℝ) * t) ^ n / (n.factorial : ℝ)) * (P ^ n) x y)) =
        ENNReal.ofReal (exclTransition G ρ t x y) := by
    have hnn (n : ℕ) : 0 ≤ Real.exp (-((graphClockRate G : ℝ) * t)) *
        (((graphClockRate G : ℝ) * t) ^ n / (n.factorial : ℝ)) * (P ^ n) x y :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg (pow_nonneg
        (mul_nonneg (graphClockRate_pos G).le ht) n) (Nat.cast_nonneg _)))
        ((Matrix.isStochasticMatrix_uniformizedChain_pow
          (isMarkovGenerator_exclGenerator G h0 h1) (graphClockRate_pos G) hdep n).nonneg x y)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_unif.summable, hsum_unif.tsum_eq]
    rfl
  rw [measureReal_def, hmeas_prob, htsum_eq,
    ENNReal.toReal_ofReal ((isProbDist_exclTransition G h0 h1 ht x).nonneg y)]

end GraphicalSpace

end

end Papers.arxiv_2201_03463
