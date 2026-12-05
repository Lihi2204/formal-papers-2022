module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael J. Neely, "Random Variables with
   Measurability Constraints with Application to Opportunistic Scheduling", arXiv:2207.02345,
   https://arxiv.org/abs/2207.02345. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2207_02345.RateRegion
public import Papers.arxiv_2207_02345.StochasticControl

import PaperLib.Probability.Martingale.AdaptiveStrongLaw
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Martingale.Basic
import TauCeti.MeasureTheory.Measure.UnitIntervalMap
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Opportunistic Scheduling: Rate-Region Bounds, Achievability, and Benchmark

This module formalizes the rate-region converse bounds for arbitrary measurable policies, the
converse achievability theorems for targets in `closure (rateRegion C lam)`, and a concrete
non-degenerate `m = 2` wireless scheduling benchmark for Michael J. Neely, *Random Variables with
Measurability Constraints with Application to Opportunistic Scheduling* (`arXiv:2207.02345`,
Section IV-B), proved under standard Lean axioms.

The rate region `rateRegion C lam`, its randomization-law invariance, convexity/compactness
geometry, countable closed-half-space intersection representation, and product-space extension
helper `exists_prod_unitInterval_extension` live in `Papers.«arxiv-2207.02345».RateRegion`.

## Main declarations

- **Past-decision filtration and rate-region converse bounds**:
  `pastDecisionSigma`, `pastDecisionSigma_def`, `pastDecisionSigma_zero`,
  `pastDecisionSigma_mono`, `pastDecisionSigma_le`, `pastDecisionFiltration`,
  `pastDecisionFiltration_apply`,
  `integral_mem_rateRegion_of_forall_mem`, `integral_mem_rateRegion_of_integrable`,
  `cesaro_integral_mem_rateRegion_of_forall_mem`,
  `cesaro_Icc_integral_mem_rateRegion_of_forall_mem`,
  `ae_condExp_mem_closure_rateRegion`,
  `ae_tendsto_infDist_cesaro_closure_rateRegion_zero`,
  `ae_tendsto_infDist_cesaro_succ_closure_rateRegion_zero`,
  `opportunistic_scheduling_converse_bounds`.
- **Converse achievability (via splitting `U ~ U[0, 1]` into i.i.d. uniform `(U_k)`)**:
  `exists_iid_uniform_seq_of_uniform`,
  `exists_causal_policy_tendsto_cesaro_integral_eq_of_mem_closure`,
  `exists_causal_policy_ae_tendsto_cesaro_eq_of_mem_closure`.
- **Concrete `m = 2` wireless link scheduling benchmark**:
  `twoLinkRateRegionConstraint`, `twoLinkRateRegionConstraint_def`,
  `mem_twoLinkRateRegionConstraint_iff`, `exists_twoLink_opportunistic_scheduling_benchmark`.

## Source correspondence

- `random-variable-representation17.tex`:
  - Section IV-B (`\subsection{Opportunistic scheduling}`, lines 739–897):
    - Assumption 3, Footnote 3 (integrable unbounded variant, lines 758–759):
      `integral_mem_rateRegion_of_integrable`.
    - Proposition 3(a)–(c) (lines 778–861):
      `pastDecisionSigma`, `pastDecisionFiltration`, `pastDecisionFiltration_apply`,
      `integral_mem_rateRegion_of_forall_mem`, `cesaro_integral_mem_rateRegion_of_forall_mem`,
      `cesaro_Icc_integral_mem_rateRegion_of_forall_mem`,
      `ae_condExp_mem_closure_rateRegion`,
      `ae_tendsto_infDist_cesaro_closure_rateRegion_zero`,
      `ae_tendsto_infDist_cesaro_succ_closure_rateRegion_zero`,
      `opportunistic_scheduling_converse_bounds`.
    - Converse achievability for $x \in \overline{\Gamma}$ via splitting $U$ into i.i.d. $(U_k)$
      (lines 863–871):
      `exists_iid_uniform_seq_of_uniform`,
      `exists_causal_policy_tendsto_cesaro_integral_eq_of_mem_closure`,
      `exists_causal_policy_ae_tendsto_cesaro_eq_of_mem_closure`.
-/

@[expose] public section

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2207_02345

/-! ### Rate-Region Converse Bounds for Arbitrary Measurable Policies -/

/-- Past-decision $\sigma$-algebra $\mathcal{H}_k = \sigma(X_0, \ldots, X_{k - 1})$ (in `0`-indexed
time: $\mathcal{H}_0 = \bot$ and $\mathcal{H}_{k + 1} = \sigma(X_0, \ldots, X_k)$). -/
@[instance_reducible]
def pastDecisionSigma {Ω Ω_X : Type*} [mX : MeasurableSpace Ω_X]
    (X : ℕ → Ω → Ω_X) (k : ℕ) : MeasurableSpace Ω :=
  ⨆ i : Fin k, mX.comap (X i.1)

/-- Definitional unfolding of `pastDecisionSigma`. -/
theorem pastDecisionSigma_def {Ω Ω_X : Type*} [mX : MeasurableSpace Ω_X]
    (X : ℕ → Ω → Ω_X) (k : ℕ) :
    pastDecisionSigma X k = ⨆ i : Fin k, mX.comap (X i.1) :=
  rfl

/-- At `k = 0`, `pastDecisionSigma X 0 = ⊥`. -/
@[simp]
theorem pastDecisionSigma_zero {Ω Ω_X : Type*} [MeasurableSpace Ω_X]
    (X : ℕ → Ω → Ω_X) :
    pastDecisionSigma X 0 = ⊥ := by
  simp [pastDecisionSigma_def]

/-- Monotonicity of the past-decision filtration `pastDecisionSigma X`. -/
theorem pastDecisionSigma_mono {Ω Ω_X : Type*} [MeasurableSpace Ω_X]
    (X : ℕ → Ω → Ω_X) {j k : ℕ} (hjk : j ≤ k) :
    pastDecisionSigma X j ≤ pastDecisionSigma X k := by
  refine iSup_le fun i ↦ ?_
  exact le_iSup (fun r : Fin k ↦ (inferInstance : MeasurableSpace Ω_X).comap (X r.1))
    ⟨i.1, lt_of_lt_of_le i.2 hjk⟩

/-- `pastDecisionSigma X k` is a sub-$\sigma$-algebra of the ambient space when each `X i` is
measurable. -/
theorem pastDecisionSigma_le {Ω Ω_X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_X]
    {X : ℕ → Ω → Ω_X} (hX : ∀ k, Measurable (X k)) (k : ℕ) :
    pastDecisionSigma X k ≤ ‹MeasurableSpace Ω› :=
  iSup_le fun i ↦ (hX i.1).comap_le

/-- Measurable filtration structure associated with `pastDecisionSigma X`. -/
def pastDecisionFiltration {Ω Ω_X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_X]
    {X : ℕ → Ω → Ω_X} (hX : ∀ k, Measurable (X k)) :
    MeasureTheory.Filtration ℕ ‹MeasurableSpace Ω› where
  seq := pastDecisionSigma X
  mono' _ _ hij := pastDecisionSigma_mono X hij
  le' := pastDecisionSigma_le hX

/-- Evaluation of `pastDecisionFiltration` at step `k`. -/
@[simp, grind =]
theorem pastDecisionFiltration_apply {Ω Ω_X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω_X]
    {X : ℕ → Ω → Ω_X} (hX : ∀ k, Measurable (X k)) (k : ℕ) :
    pastDecisionFiltration hX k = pastDecisionSigma X k :=
  rfl

/-- **Single-slot rate-region expectation bound**: for any sequence of measurable feasible vectors
`X k ∈ C (S k)` on a probability space `(Ω, P)` with identically distributed states `S k` having
law `lam` under a bounded nonempty measurable-choice graph constraint `C`, we have
`∫ ω, X k ω ∂P ∈ rateRegion C lam` for every `k : ℕ`. -/
theorem integral_mem_rateRegion_of_forall_mem {Ω Ω_S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hC_bdd : IsBoundedNonemptyConstraint C)
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hX : ∀ k, Measurable (X k)) (hXC : ∀ k ω, X k ω ∈ C (S k ω)) (k : ℕ) :
    (∫ ω, X k ω ∂P) ∈ rateRegion C lam := by
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let P' : MeasureTheory.Measure (Ω × unitInterval) := P.prod μI
  let S' : ℕ → Ω × unitInterval → Ω_S := fun j p ↦ S j p.1
  let X' : ℕ → Ω × unitInterval → EuclideanSpace ℝ (Fin m) := fun j p ↦ X j p.1
  let U : Ω × unitInterval → unitInterval := Prod.snd
  obtain ⟨_, hS', hX', hU, hU_indep, _, hmap_S⟩ := exists_prod_unitInterval_extension P hS hX
  have hX'C : ∀ j p, X' j p ∈ C (S' j p) := fun j p ↦ hXC j p.1
  obtain ⟨W', _, v, hW'_unif, hW'_indep, _, _, hv, hvC, _, hXv⟩ :=
    exists_seq_policy_eq_of_indep_uniform P' hC_choice hC_graph hS' hX' hX'C hU hU_indep
  have hv_mem : (∫ p, v k (S' k p, W' k p) ∂P') ∈ rateRegion C lam :=
    mem_rateRegion_of_indepFun_of_bounded hC_bdd (hS' k) ((hmap_S k).trans (hS_law k))
      (hW'_unif k) (hW'_indep k).symm (hv k) (hvC k)
  have hint_eq : ∫ ω, X k ω ∂P = ∫ p, v k (S' k p, W' k p) ∂P' := by
    have hX'_int : ∫ ω, X k ω ∂P = ∫ p, X' k p ∂P' := by
      have h_fst : ∫ ω, X k ω ∂(P'.map Prod.fst) = ∫ p, X' k p ∂P' :=
        MeasureTheory.integral_map measurable_fst.aemeasurable (hX k).aestronglyMeasurable
      have h_fst_map : P'.map Prod.fst = P := by simp [P', μI]
      rw [← h_fst, h_fst_map]
    rw [hX'_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    exact hXv k p
  exact hint_eq ▸ hv_mem

/-- **Integrable single-slot rate-region expectation bound**: for any sequence of measurable
Bochner-integrable feasible vectors `X k ∈ C (S k)` on a probability space `(Ω, P)` with
identically distributed states `S k` having law `lam` under `HasMeasurableChoice C` and
`IsMeasurableConstraintGraph C` (without assuming uniform boundedness of `C`), we have
`∫ ω, X k ω ∂P ∈ rateRegion C lam` for every `k : ℕ`. -/
theorem integral_mem_rateRegion_of_integrable {Ω Ω_S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hX : ∀ k, Measurable (X k)) (hXC : ∀ k ω, X k ω ∈ C (S k ω))
    (hX_int : ∀ k, MeasureTheory.Integrable (X k) P) (k : ℕ) :
    (∫ ω, X k ω ∂P) ∈ rateRegion C lam := by
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let P' : MeasureTheory.Measure (Ω × unitInterval) := P.prod μI
  let S' : ℕ → Ω × unitInterval → Ω_S := fun j p ↦ S j p.1
  let X' : ℕ → Ω × unitInterval → EuclideanSpace ℝ (Fin m) := fun j p ↦ X j p.1
  let U : Ω × unitInterval → unitInterval := Prod.snd
  obtain ⟨_, hS', hX', hU, hU_indep, _, hmap_S⟩ := exists_prod_unitInterval_extension P hS hX
  have hX'C : ∀ j p, X' j p ∈ C (S' j p) := fun j p ↦ hXC j p.1
  obtain ⟨W', _, v, hW'_unif, hW'_indep, _, _, hv, hvC, _, hXv⟩ :=
    exists_seq_policy_eq_of_indep_uniform P' hC_choice hC_graph hS' hX' hX'C hU hU_indep
  have hX'_int : MeasureTheory.Integrable (X' k) P' := by
    have hfst : P'.map Prod.fst = P := by simp [P', μI]
    refine (MeasureTheory.integrable_map_measure (hX k).aestronglyMeasurable
      measurable_fst.aemeasurable).mp ?_
    rw [hfst]
    exact hX_int k
  have hv_int : MeasureTheory.Integrable (fun p ↦ v k (S' k p, W' k p)) P' :=
    hX'_int.congr (Filter.Eventually.of_forall fun p ↦ hXv k p)
  have hv_mem : (∫ p, v k (S' k p, W' k p) ∂P') ∈ rateRegion C lam :=
    mem_rateRegion_of_indepFun (hS' k) ((hmap_S k).trans (hS_law k))
      (hW'_unif k) (hW'_indep k).symm (hv k) (hvC k) hv_int
  have hint_eq : ∫ ω, X k ω ∂P = ∫ p, v k (S' k p, W' k p) ∂P' := by
    have hX'_eq : ∫ ω, X k ω ∂P = ∫ p, X' k p ∂P' := by
      have h_fst : ∫ ω, X k ω ∂(P'.map Prod.fst) = ∫ p, X' k p ∂P' :=
        MeasureTheory.integral_map measurable_fst.aemeasurable (hX k).aestronglyMeasurable
      have h_fst_map : P'.map Prod.fst = P := by simp [P', μI]
      rw [← h_fst, h_fst_map]
    rw [hX'_eq]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ hXv k p)
  exact hint_eq ▸ hv_mem

/-- **Cesàro expectation rate-region bound (`0`-indexed `Finset.range (k + 1)`)**:
for any measurable feasible sequence `X k ∈ C (S k)` with `S k ~ lam` under a bounded nonempty
measurable-choice graph constraint `C`, the time-average expectation
`((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1), ∫ ω, X i ω ∂P` lies in `rateRegion C lam`
for every `k : ℕ`. -/
theorem cesaro_integral_mem_rateRegion_of_forall_mem {Ω Ω_S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hC_bdd : IsBoundedNonemptyConstraint C)
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hX : ∀ k, Measurable (X k)) (hXC : ∀ k ω, X k ω ∈ C (S k ω)) (k : ℕ) :
    (((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1), ∫ ω, X i ω ∂P) ∈ rateRegion C lam := by
  let w : ℕ → ℝ := fun _ ↦ ((k : ℝ) + 1)⁻¹
  have hw0 : ∀ i ∈ Finset.range (k + 1), 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i ∈ Finset.range (k + 1), w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk]
  have hmem : ∀ i ∈ Finset.range (k + 1), (∫ ω, X i ω ∂P) ∈ rateRegion C lam := fun i _ ↦
    integral_mem_rateRegion_of_forall_mem hC_choice hC_graph hC_bdd hS hS_law hX hXC i
  have hcomb := (rateRegion_convex hC_bdd lam).sum_mem hw0 hw1 hmem
  simpa only [w, Finset.smul_sum] using hcomb

/-- **Cesàro expectation rate-region bound (`1`-indexed `Finset.Icc 1 k`)**: for any
measurable feasible sequence `X k ∈ C (S k)` with `S k ~ lam` under a bounded nonempty
measurable-choice graph constraint `C`, the time-average expectation
`(k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, ∫ ω, X i ω ∂P` lies in `rateRegion C lam` for all `1 ≤ k`. -/
theorem cesaro_Icc_integral_mem_rateRegion_of_forall_mem {Ω Ω_S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hC_bdd : IsBoundedNonemptyConstraint C)
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hX : ∀ k, Measurable (X k)) (hXC : ∀ k ω, X k ω ∈ C (S k ω))
    {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ)⁻¹ • ∑ i ∈ Finset.Icc 1 k, ∫ ω, X i ω ∂P) ∈ rateRegion C lam := by
  let w : ℕ → ℝ := fun _ ↦ (k : ℝ)⁻¹
  have hw0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ w i := fun _ _ ↦ by positivity
  have hw1 : ∑ i ∈ Finset.Icc 1 k, w i = 1 := by
    simp only [w, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hcard]
    field_simp [hk_pos]
  have hmem : ∀ i ∈ Finset.Icc 1 k, (∫ ω, X i ω ∂P) ∈ rateRegion C lam := fun i _ ↦
    integral_mem_rateRegion_of_forall_mem hC_choice hC_graph hC_bdd hS hS_law hX hXC i
  have hcomb := (rateRegion_convex hC_bdd lam).sum_mem hw0 hw1 hmem
  simpa only [w, Finset.smul_sum] using hcomb

/-- **Proposition 3(b)**: if `(S k)` is identically distributed with law `lam`, `X k ∈ C (S k)`
everywhere, and `S k` is independent of `pastDecisionSigma X k = σ(X 0, …, X (k - 1))` for all
`k : ℕ` (which holds automatically at `k = 0` since `pastDecisionSigma X 0 = ⊥`, and holds for
all `k` whenever `(S k)` is i.i.d. and `S k` is independent of `(X 0, …, X (k - 1))`), then
`P[X k | pastDecisionSigma X k] ∈ closure (rateRegion C lam)` almost surely. -/
theorem ae_condExp_mem_closure_rateRegion {Ω Ω_S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hC_bdd : IsBoundedNonemptyConstraint C)
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hX : ∀ k, Measurable (X k)) (hXC : ∀ k ω, X k ω ∈ C (S k ω))
    (hS_indep : ∀ k : ℕ, ProbabilityTheory.Indep
      ((inferInstance : MeasurableSpace Ω_S).comap (S k)) (pastDecisionSigma X k) P)
    (k : ℕ) :
    ∀ᵐ ω ∂P, P[X k | pastDecisionSigma X k] ω ∈ closure (rateRegion C lam) := by
  classical
  let Z : Ω → EuclideanSpace ℝ (Fin m) := P[X k | pastDecisionSigma X k]
  have hZ_sm : StronglyMeasurable[pastDecisionSigma X k] Z :=
    MeasureTheory.stronglyMeasurable_condExp
  have hHk_le : pastDecisionSigma X k ≤ ‹MeasurableSpace Ω› := pastDecisionSigma_le hX k
  obtain ⟨a, b, hclosure⟩ := exists_countable_halfSpaces_eq_closure_rateRegion hC_bdd lam
  have hhalf : ∀ i : ℕ, ∀ᵐ ω ∂P, ⟪a i, Z ω⟫_ℝ ≤ b i := fun i ↦ by
    let A : Set Ω := {ω | b i < ⟪a i, Z ω⟫_ℝ}
    have hA_meas : MeasurableSet[pastDecisionSigma X k] A := by
      let _ : MeasurableSpace Ω := pastDecisionSigma X k
      exact measurableSet_lt measurable_const
        ((continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable.comp
          hZ_sm.measurable)
    have hA_amb : MeasurableSet A := hHk_le A hA_meas
    by_contra hnot
    have hP_pos : 0 < P.real A := by
      have hPA_ne0 : P A ≠ 0 := by
        intro hPA0
        apply hnot
        rw [Filter.eventually_iff, MeasureTheory.mem_ae_iff]
        have hcompl : {ω : Ω | ⟪a i, Z ω⟫_ℝ ≤ b i}ᶜ = A := by
          ext ω
          simp [A]
        rwa [hcompl]
      exact ENNReal.toReal_pos hPA_ne0 (MeasureTheory.measure_ne_top P A)
    have hX_int : MeasureTheory.Integrable (X k) P :=
      integrable_of_bounded_mem hC_bdd (hX k) (hXC k)
    have hZ_int : MeasureTheory.Integrable Z P := MeasureTheory.integrable_condExp
    have hset_eq : ∫ ω in A, Z ω ∂P = ∫ ω in A, X k ω ∂P :=
      MeasureTheory.setIntegral_condExp hHk_le hX_int hA_meas
    let indA : Ω → Bool := fun ω ↦ decide (ω ∈ A)
    have hindA_meas : Measurable indA := by
      rw [show indA = fun ω ↦ if ω ∈ A then true else false from by
        ext ω; by_cases hω : ω ∈ A <;> simp [indA, hω]]
      exact Measurable.ite hA_amb measurable_const measurable_const
    let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
    let P' : MeasureTheory.Measure (Ω × unitInterval) := P.prod μI
    let S' : Ω × unitInterval → Ω_S := fun p ↦ S k p.1
    let X' : Ω × unitInterval → EuclideanSpace ℝ (Fin m) := fun p ↦ X k p.1
    let indA' : Ω × unitInterval → Bool := fun p ↦ indA p.1
    let U' : Ω × unitInterval → unitInterval := Prod.snd
    have hS' : Measurable S' := (hS k).comp measurable_fst
    have hX' : Measurable X' := (hX k).comp measurable_fst
    have hindA' : Measurable indA' := hindA_meas.comp measurable_fst
    have hU' : IsUniformUnitInterval U' P' :=
      isUniformUnitInterval_iff.mpr ⟨measurable_snd, by simp [P', U', μI]⟩
    have hU'_indep : ProbabilityTheory.IndepFun U' (fun p ↦ ((S' p, indA' p), X' p)) P' := by
      have hpair : ProbabilityTheory.IndepFun Prod.snd Prod.fst P' :=
        (ProbabilityTheory.indepFun_prod (μ := P) (ν := μI) measurable_id measurable_id).symm
      exact hpair.comp measurable_id (((hS k).prodMk hindA_meas).prodMk (hX k))
    let C' : Ω_S × Bool → Set (EuclideanSpace ℝ (Fin m)) := fun q ↦ C q.1
    have hC'_choice : HasMeasurableChoice C' := by
      obtain ⟨s₀, hs₀_meas, hs₀_mem⟩ := hasMeasurableChoice_iff.mp hC_choice
      exact hasMeasurableChoice_iff.mpr ⟨fun q ↦ s₀ q.1, hs₀_meas.comp measurable_fst,
        fun q ↦ hs₀_mem q.1⟩
    have hC'_graph : IsMeasurableConstraintGraph C' := by
      rw [isMeasurableConstraintGraph_iff]
      exact hC_graph.measurableSet_mem (measurable_fst.comp measurable_fst) measurable_snd
    obtain ⟨v, W, hv, hvC, hW_unif, hW_indep, _, hXv⟩ :=
      exists_single_policy_eq_of_indep_uniform P' hC'_choice hC'_graph
        (hS'.prodMk hindA') hX' (fun p ↦ hXC k p.1) hU' hU'_indep
    have hindA_comap : (inferInstance : MeasurableSpace Bool).comap indA ≤
        pastDecisionSigma X k := by
      refine Measurable.comap_le ?_
      let _ : MeasurableSpace Ω := pastDecisionSigma X k
      rw [show indA = fun ω ↦ if ω ∈ A then true else false from by
        ext ω; by_cases hω : ω ∈ A <;> simp [indA, hω]]
      exact Measurable.ite hA_meas measurable_const measurable_const
    have hS_indep_indA : ProbabilityTheory.IndepFun S' indA' P' := by
      have hSI_P : ProbabilityTheory.IndepFun (S k) indA P :=
        ProbabilityTheory.indep_of_indep_of_le_right (hS_indep k) hindA_comap
      have hcomp : (fun ω : Ω × unitInterval ↦ (S' ω, indA' ω)) =
          (fun ω : Ω ↦ (S k ω, indA ω)) ∘ Prod.fst := rfl
      have hcompS : S' = S k ∘ Prod.fst := rfl
      have hcompI : indA' = indA ∘ Prod.fst := rfl
      refine (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        hS'.aemeasurable hindA'.aemeasurable).mpr ?_
      have hp := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hS k).aemeasurable hindA_meas.aemeasurable).mp hSI_P
      have hfst : P'.map Prod.fst = P := by simp [P', μI]
      rw [hcomp, ← MeasureTheory.Measure.map_map ((hS k).prodMk hindA_meas) measurable_fst,
        hfst, hp, hcompS, hcompI,
        ← MeasureTheory.Measure.map_map (hS k) measurable_fst, hfst,
        ← MeasureTheory.Measure.map_map hindA_meas measurable_fst, hfst]
    have hSW_indA : ProbabilityTheory.IndepFun (fun p ↦ (S' p, W p)) indA' P' := by
      have hW_law : P'.map W = μI := hW_unif.map_eq
      have hS'_law : P'.map S' = lam := by
        have hcomp : S' = S k ∘ Prod.fst := rfl
        rw [hcomp, ← MeasureTheory.Measure.map_map (hS k) measurable_fst,
          MeasureTheory.Measure.map_fst_prod]
        simpa [μI] using hS_law k
      have hSI_law : P'.map (fun p ↦ (S' p, indA' p)) = lam.prod (P'.map indA') := by
        rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          hS'.aemeasurable hindA'.aemeasurable).mp hS_indep_indA, hS'_law]
      have hWSI_law : P'.map (fun p ↦ (W p, (S' p, indA' p))) =
          μI.prod (lam.prod (P'.map indA')) := by
        rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          hW_unif.measurable.aemeasurable (hS'.prodMk hindA').aemeasurable).mp hW_indep,
          hW_law, hSI_law]
      rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hS'.prodMk hW_unif.measurable).aemeasurable hindA'.aemeasurable]
      let ψ : unitInterval × Ω_S × Bool → (Ω_S × unitInterval) × Bool :=
        fun q ↦ ((q.2.1, q.1), q.2.2)
      have hψ : Measurable ψ :=
        (measurable_fst.comp measurable_snd).prodMk measurable_fst |>.prodMk
          (measurable_snd.comp measurable_snd)
      have hSW_law : P'.map (fun p ↦ (S' p, W p)) = lam.prod μI := by
        have hWS'_indep : ProbabilityTheory.IndepFun S' W P' :=
          (hW_indep.comp measurable_id measurable_fst).symm
        rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          hS'.aemeasurable hW_unif.measurable.aemeasurable).mp hWS'_indep, hS'_law, hW_law]
      rw [hSW_law]
      have hmap_ψ : (P'.map (fun p ↦ (W p, (S' p, indA' p)))).map ψ =
          P'.map (fun p ↦ ((S' p, W p), indA' p)) := by
        rw [MeasureTheory.Measure.map_map hψ
          (hW_unif.measurable.prodMk (hS'.prodMk hindA'))]
        rfl
      rw [← hmap_ψ, hWSI_law]
      have hlam_prob : MeasureTheory.IsProbabilityMeasure lam := by
        rw [← hS_law k]
        exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff (hS k).aemeasurable).mpr
          inferInstance
      have hν_prob : MeasureTheory.IsProbabilityMeasure (P'.map indA') :=
        (MeasureTheory.Measure.isProbabilityMeasure_map_iff hindA'.aemeasurable).mpr inferInstance
      refine (MeasureTheory.Measure.ext_prod₃' fun {s t u} hs ht hu ↦ ?_).symm
      rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod,
        MeasureTheory.Measure.map_apply hψ (hs.prod ht |>.prod hu)]
      have hpre_ψ : ψ ⁻¹' ((s ×ˢ t) ×ˢ u) = t ×ˢ (s ×ˢ u) := by
        ext ⟨w, q, b⟩
        simp [ψ, and_left_comm, and_assoc]
      rw [hpre_ψ, MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.prod_prod]
      ring
    let A' : Set (Ω × unitInterval) := Prod.fst ⁻¹' A
    have hA'_meas : MeasurableSet A' := hA_amb.preimage measurable_fst
    have hA'_eq : A' = indA' ⁻¹' {true} := by
      ext p
      simp [A', indA', indA]
    let vTrue : Ω_S × unitInterval → EuclideanSpace ℝ (Fin m) := fun q ↦ v ((q.1, true), q.2)
    have hvTrue_meas : Measurable vTrue :=
      hv.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    have hvTrueC : ∀ s w, vTrue (s, w) ∈ C s := fun s w ↦ hvC (s, true) w
    let y : EuclideanSpace ℝ (Fin m) :=
      ∫ q, vTrue q ∂(lam.prod μI)
    have hy_mem : y ∈ rateRegion C lam := by
      have hlam_prob : MeasureTheory.IsProbabilityMeasure lam := by
        rw [← hS_law k]
        exact (MeasureTheory.Measure.isProbabilityMeasure_map_iff (hS k).aemeasurable).mpr
          inferInstance
      exact ⟨hlam_prob, vTrue, hvTrue_meas, hvTrueC,
        integrable_of_bounded_mem hC_bdd hvTrue_meas (fun q ↦ hvTrueC q.1 q.2), rfl⟩
    have hy_half : ⟪a i, y⟫_ℝ ≤ b i := by
      have hy_cl : y ∈ closure (rateRegion C lam) := subset_closure hy_mem
      rw [← hclosure] at hy_cl
      exact Set.mem_iInter.mp hy_cl i
    have h_int_A : ∫ ω in A, X k ω ∂P = ∫ p in A', X' p ∂P' := by
      rw [← MeasureTheory.integral_indicator hA_amb, ← MeasureTheory.integral_indicator hA'_meas]
      have hind_comp : A'.indicator X' = fun p ↦ (A.indicator (X k)) p.1 := by
        ext p
        by_cases hp : p.1 ∈ A
        · have hp' : p ∈ A' := hp
          simp [hp, hp', X']
        · have hp' : p ∉ A' := hp
          simp [hp, hp']
      rw [hind_comp, ← MeasureTheory.integral_map measurable_fst.aemeasurable
        ((hX k).indicator hA_amb).aestronglyMeasurable]
      simp [P', μI]
    have h_int_A'_eq : ∫ p in A', X' p ∂P' = (P.real A) • y := by
      have h_on_A' : ∀ p ∈ A', X' p = vTrue (S' p, W p) := fun p hp ↦ by
        have hind_true : indA' p = true := by
          change decide (p.1 ∈ A) = true
          exact decide_eq_true hp
        rw [hXv p]
        simp [vTrue, hind_true]
      have hset_eq2 : ∫ p in A', X' p ∂P' = ∫ p in A', vTrue (S' p, W p) ∂P' :=
        MeasureTheory.setIntegral_congr_fun hA'_meas h_on_A'
      rw [hset_eq2, ← MeasureTheory.integral_indicator hA'_meas, hA'_eq]
      let gInd : Bool → ℝ := fun b ↦ if b then 1 else 0
      have hgInd : Measurable gInd := Measurable.of_discrete
      let f₁ : Ω × unitInterval → EuclideanSpace ℝ (Fin m) := fun p ↦ vTrue (S' p, W p)
      let f₂ : Ω × unitInterval → ℝ := fun p ↦ gInd (indA' p)
      have hf₁_meas : Measurable f₁ := hvTrue_meas.comp (hS'.prodMk hW_unif.measurable)
      have hf₂_meas : Measurable f₂ := hgInd.comp hindA'
      have h_ind_eq : (indA' ⁻¹' {true}).indicator f₁ = fun p ↦ f₂ p • f₁ p := by
        ext p
        by_cases hp : indA' p = true
        · have hp' : p ∈ indA' ⁻¹' {true} := hp
          simp [hp, hp', f₂, gInd]
        · have hp' : p ∉ indA' ⁻¹' {true} := hp
          simp [hp, hp', f₂, gInd]
      rw [show (indA' ⁻¹' {true}).indicator (fun p ↦ vTrue (S' p, W p)) = fun p ↦ f₂ p • f₁ p from
        h_ind_eq]
      have h_indep_f : ProbabilityTheory.IndepFun f₂ f₁ P' :=
        (hSW_indA.symm).comp hgInd hvTrue_meas
      have hf₁_int : MeasureTheory.Integrable f₁ P' :=
        integrable_of_bounded_mem hC_bdd hf₁_meas fun p ↦ hvTrueC (S' p) (W p)
      have hf₂_int : MeasureTheory.Integrable f₂ P' := by
        refine MeasureTheory.Integrable.of_bound hf₂_meas.aestronglyMeasurable 1 ?_
        exact Filter.Eventually.of_forall fun p ↦ by
          dsimp only [f₂, gInd]; split_ifs <;> norm_num
      have h_prod_law_f : P'.map (fun p ↦ (f₂ p, f₁ p)) = (P'.map f₂).prod (P'.map f₁) :=
        (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          hf₂_meas.aemeasurable hf₁_meas.aemeasurable).mp h_indep_f
      have h_int_smul : ∫ p, f₂ p • f₁ p ∂P' = (∫ p, f₂ p ∂P') • (∫ p, f₁ p ∂P') := by
        have h_prod_smul : MeasureTheory.Integrable
            (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ q.1 • q.2) (P'.map (fun p ↦ (f₂ p, f₁ p))) := by
          refine (MeasureTheory.integrable_map_measure
            (continuous_smul.aestronglyMeasurable)
            (hf₂_meas.prodMk hf₁_meas).aemeasurable).mpr ?_
          exact hf₁_int.bdd_smul 1 hf₂_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall fun p ↦ by
              dsimp only [f₂, gInd]; split_ifs <;> norm_num)
        have h_int_prod : MeasureTheory.Integrable
            (fun q : ℝ × EuclideanSpace ℝ (Fin m) ↦ q.1 • q.2)
            ((P'.map f₂).prod (P'.map f₁)) :=
          h_prod_law_f ▸ h_prod_smul
        have hf₂_map_int : MeasureTheory.Integrable (fun x : ℝ ↦ x) (P'.map f₂) :=
          (MeasureTheory.integrable_map_measure measurable_id.aestronglyMeasurable
            hf₂_meas.aemeasurable).mpr hf₂_int
        calc ∫ p, f₂ p • f₁ p ∂P'
            = ∫ q : ℝ × EuclideanSpace ℝ (Fin m), q.1 • q.2 ∂(P'.map fun p ↦ (f₂ p, f₁ p)) :=
              (MeasureTheory.integral_map (hf₂_meas.prodMk hf₁_meas).aemeasurable
                continuous_smul.aestronglyMeasurable).symm
          _ = ∫ q : ℝ × EuclideanSpace ℝ (Fin m), q.1 • q.2 ∂((P'.map f₂).prod (P'.map f₁)) := by
              rw [h_prod_law_f]
          _ = ∫ x : ℝ, ∫ y' : EuclideanSpace ℝ (Fin m), x • y' ∂(P'.map f₁) ∂(P'.map f₂) :=
              MeasureTheory.integral_prod _ h_int_prod
          _ = ∫ x : ℝ, x • (∫ y' : EuclideanSpace ℝ (Fin m), y' ∂(P'.map f₁)) ∂(P'.map f₂) := by
              refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
              exact MeasureTheory.integral_smul x _
          _ = (∫ x : ℝ, x ∂(P'.map f₂)) • (∫ y' : EuclideanSpace ℝ (Fin m), y' ∂(P'.map f₁)) := by
              let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m) :=
                (1 : ℝ →L[ℝ] ℝ).smulRight (∫ y' : EuclideanSpace ℝ (Fin m), y' ∂(P'.map f₁))
              simpa [L] using L.integral_comp_comm hf₂_map_int
          _ = (∫ p, f₂ p ∂P') • (∫ p, f₁ p ∂P') := by
              have hm₂ : (∫ x : ℝ, x ∂(P'.map f₂)) = ∫ p, f₂ p ∂P' :=
                MeasureTheory.integral_map hf₂_meas.aemeasurable
                  measurable_id.aestronglyMeasurable
              have hm₁ : (∫ y' : EuclideanSpace ℝ (Fin m), y' ∂(P'.map f₁)) = ∫ p, f₁ p ∂P' :=
                MeasureTheory.integral_map hf₁_meas.aemeasurable
                  measurable_id.aestronglyMeasurable
              rw [hm₂, hm₁]
      have hf₂_eq : ∫ p, f₂ p ∂P' = P.real A := by
        have hf₂_ind : f₂ = (indA' ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) := by
          ext p; dsimp only [f₂, gInd]
          by_cases hp : indA' p = true <;> simp [hp]
        rw [hf₂_ind, MeasureTheory.integral_indicator (hindA' (measurableSet_singleton true)),
          MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, ← hA'_eq]
        have hPA'_eq : P' A' = P A := by
          have hfst_map : P'.map Prod.fst = P := by simp [P', μI]
          rw [← hfst_map, MeasureTheory.Measure.map_apply measurable_fst hA_amb]
        simp [MeasureTheory.Measure.real, hPA'_eq]
      have hf₁_eq : ∫ p, f₁ p ∂P' = y := by
        have hSW_law : P'.map (fun p ↦ (S' p, W p)) = lam.prod μI := by
          have hS'_law : P'.map S' = lam := by
            have hcomp : S' = S k ∘ Prod.fst := rfl
            rw [hcomp, ← MeasureTheory.Measure.map_map (hS k) measurable_fst,
              MeasureTheory.Measure.map_fst_prod]
            simpa [μI] using hS_law k
          have hWS'_indep : ProbabilityTheory.IndepFun S' W P' :=
            (hW_indep.comp measurable_id measurable_fst).symm
          rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
            hS'.aemeasurable hW_unif.measurable.aemeasurable).mp hWS'_indep,
            hS'_law, hW_unif.map_eq]
        calc ∫ p, vTrue (S' p, W p) ∂P'
            = ∫ q, vTrue q ∂(P'.map fun p ↦ (S' p, W p)) :=
              (MeasureTheory.integral_map (hS'.prodMk hW_unif.measurable).aemeasurable
                hvTrue_meas.aestronglyMeasurable).symm
          _ = y := by rw [hSW_law]
      rw [h_int_smul, hf₂_eq, hf₁_eq]
    have h_inner_set : ∫ ω in A, ⟪a i, Z ω⟫_ℝ ∂P = P.real A * ⟪a i, y⟫_ℝ := by
      have hcomm : ∫ ω in A, ⟪a i, Z ω⟫_ℝ ∂P = ⟪a i, ∫ ω in A, Z ω ∂P⟫_ℝ := by
        let L : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := innerSL ℝ (a i)
        simpa only [L, innerSL_apply_apply] using
          L.integral_comp_comm (hZ_int.integrableOn (s := A))
      rw [hcomm, hset_eq, h_int_A, h_int_A'_eq, inner_smul_right]
    have h_diff_le : ∫ ω in A, (⟪a i, Z ω⟫_ℝ - b i) ∂P ≤ 0 := by
      have hint_lhs : MeasureTheory.IntegrableOn (fun ω ↦ ⟪a i, Z ω⟫_ℝ) A P :=
        (innerSL ℝ (a i)).integrable_comp hZ_int.integrableOn
      rw [MeasureTheory.integral_sub hint_lhs MeasureTheory.integrableOn_const,
        h_inner_set, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm (P.real A) (b i)]
      nlinarith [hy_half, hP_pos]
    have h_diff_pos : 0 < ∫ ω in A, (⟪a i, Z ω⟫_ℝ - b i) ∂P := by
      have hint_sub : MeasureTheory.IntegrableOn (fun ω ↦ ⟪a i, Z ω⟫_ℝ - b i) A P :=
        ((innerSL ℝ (a i)).integrable_comp hZ_int.integrableOn).sub MeasureTheory.integrableOn_const
      refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint_sub).mpr ?_
      · filter_upwards [MeasureTheory.ae_restrict_mem hA_amb] with ω hω
        exact sub_nonneg.mpr (le_of_lt hω)
      · have hsub : A ⊆ Function.support (fun ω ↦ ⟪a i, Z ω⟫_ℝ - b i) ∩ A := fun ω hω ↦
          ⟨sub_ne_zero.mpr (ne_of_gt hω), hω⟩
        have hPA_pos : 0 < P A := by
          by_contra h0
          have hPA0 : P A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
          simp [MeasureTheory.Measure.real, hPA0] at hP_pos
        exact lt_of_lt_of_le hPA_pos (MeasureTheory.measure_mono hsub)
    linarith
  filter_upwards [MeasureTheory.ae_all_iff.mpr hhalf] with ω hω
  rw [← hclosure]
  exact Set.mem_iInter.mpr fun i ↦ hω i

/-- **Proposition 3(c), `0`-indexed `Finset.range n` form**: if `(S k)` is identically distributed
with law `lam`, `X k ∈ C (S k)` everywhere, and `S k` is independent of `pastDecisionSigma X k`
for all `k : ℕ`, then the sample-path Cesàro averages converge to `closure (rateRegion C lam)`
almost surely:
`Tendsto (fun n ↦ Metric.infDist (n⁻¹ • ∑ i ∈ Finset.range n, X i ω)
  (closure (rateRegion C lam))) atTop (𝓝 0)` almost surely. -/
theorem ae_tendsto_infDist_cesaro_closure_rateRegion_zero {Ω Ω_S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hC_bdd : IsBoundedNonemptyConstraint C)
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hX : ∀ k, Measurable (X k)) (hXC : ∀ k ω, X k ω ∈ C (S k ω))
    (hS_indep : ∀ k : ℕ, ProbabilityTheory.Indep
      ((inferInstance : MeasurableSpace Ω_S).comap (S k)) (pastDecisionSigma X k) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ Metric.infDist
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) (closure (rateRegion C lam)))
      Filter.atTop (𝓝 0) := by
  let ℱ := pastDecisionFiltration hX
  let Z : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ↦ P[X k | ℱ k]
  let M : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦ X k ω - Z k ω
  obtain ⟨R, _, hR⟩ := hC_bdd.exists_norm_le
  have hM_coord : ∀ j : Fin m,
      ∀ᵐ ω ∂P, Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (M i ω) j) Filter.atTop (𝓝 0) := by
    intro j
    let e : ℕ → Ω → ℝ := fun k ω ↦ (M k ω) j
    have he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e k) := fun k ↦ by
      have hXk : StronglyMeasurable[ℱ (k + 1)] (X k) := by
        let _ : MeasurableSpace Ω := ℱ (k + 1)
        exact ((measurable_iff_comap_le).mpr
          (le_iSup (fun r : Fin (k + 1) ↦
            (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin m))).comap (X r.1))
            ⟨k, Nat.lt_succ_self k⟩)).stronglyMeasurable
      have hZk : StronglyMeasurable[ℱ (k + 1)] (Z k) :=
        MeasureTheory.stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))
      have hMk : StronglyMeasurable[ℱ (k + 1)] (M k) := hXk.sub hZk
      exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp_stronglyMeasurable hMk
    have hX_norm : ∀ k ω, ‖X k ω‖ ≤ R := fun k ω ↦ hR (S k ω) (X k ω) (hXC k ω)
    have hZ_norm : ∀ k, ∀ᵐ ω ∂P, ‖Z k ω‖ ≤ R := fun k ↦
      MeasureTheory.ae_bdd_norm_condExp_of_ae_bdd_norm (Filter.Eventually.of_forall (hX_norm k))
    have hM_bound : ∀ k, ∀ᵐ ω ∂P, |e k ω| ≤ 2 * R := fun k ↦ by
      filter_upwards [hZ_norm k] with ω hZω
      have h1 : |e k ω| ≤ ‖M k ω‖ := by
        simpa [e, Real.norm_eq_abs] using PiLp.norm_apply_le (M k ω) j
      have h2 : ‖M k ω‖ ≤ ‖X k ω‖ + ‖Z k ω‖ := norm_sub_le _ _
      linarith [hX_norm k ω]
    have he_L2 : ∀ k : ℕ, MeasureTheory.MemLp (e k) 2 P := fun k ↦ by
      have haesm : MeasureTheory.AEStronglyMeasurable (e k) P :=
        ((he_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable
      exact MeasureTheory.MemLp.of_bound haesm (2 * R)
        (by simpa [Real.norm_eq_abs] using hM_bound k)
    have he_int : ∀ k : ℕ, MeasureTheory.Integrable (e k) P := fun k ↦
      (he_L2 k).integrable one_le_two
    have he_cond : ∀ k : ℕ, P[e k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
      let proj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) j
      have hX_int : MeasureTheory.Integrable (X k) P :=
        integrable_of_bounded_mem hC_bdd (hX k) (hXC k)
      have hZ_int : MeasureTheory.Integrable (Z k) P := MeasureTheory.integrable_condExp
      have hM_int : MeasureTheory.Integrable (M k) P := hX_int.sub hZ_int
      have hcomm : (proj ∘ P[M k | ℱ k]) =ᵐ[P] P[proj ∘ M k | ℱ k] :=
        proj.comp_condExp_comm hM_int
      have hM_cond : P[M k | ℱ k] =ᵐ[P] 0 := by
        filter_upwards [MeasureTheory.condExp_sub hX_int hZ_int (ℱ k),
          MeasureTheory.condExp_condExp_of_le (μ := P) (f := X k) le_rfl (ℱ.le k)] with ω hsub hcc
        have h_eval : (P[X k - P[X k | ℱ k] | ℱ k] : Ω → EuclideanSpace ℝ (Fin m)) ω =
            P[M k | ℱ k] ω := rfl
        rw [← h_eval, hsub]
        simp only [Pi.sub_apply]
        change Z k ω - P[Z k | ℱ k] ω = 0
        rw [hcc, sub_self]
      have he_eq : e k = proj ∘ M k := rfl
      rw [he_eq]
      filter_upwards [hcomm, hM_cond] with ω hc hm
      rw [← hc]
      simp [hm]
    have he_md : MeasureTheory.IsMartingaleDifference e ℱ P :=
      MeasureTheory.isMartingaleDifference_iff.mpr ⟨he_meas, he_int, he_cond⟩
    have he_bdd : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ω ≤ C := by
      have hsq_le : ∀ k, P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (2 * R) ^ 2 := fun k ↦ by
        have h_mono : P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ≤ᵐ[P] P[fun _ ↦ (2 * R) ^ 2 | ℱ k] := by
          refine MeasureTheory.condExp_mono (he_L2 k).integrable_sq
            (MeasureTheory.integrable_const ((2 * R) ^ 2)) ?_
          filter_upwards [hM_bound k] with ω hω
          have hsq : e k ω ^ 2 ≤ (2 * R) ^ 2 := by
            have h0 : 0 ≤ 2 * R := by
              have h1 : 0 ≤ |e k ω| := abs_nonneg _
              linarith
            nlinarith [sq_abs (e k ω), abs_le.mp hω]
          exact hsq
        filter_upwards [h_mono] with ω hω
        simpa [MeasureTheory.condExp_const (ℱ.le k) ((2 * R) ^ 2)] using hω
      filter_upwards [MeasureTheory.ae_all_iff.mpr hsq_le] with ω hω
      exact ⟨(2 * R) ^ 2, hω⟩
    have hZ_one_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun _ : Ω ↦ (1 : ℝ)) :=
      fun _ ↦ MeasureTheory.stronglyMeasurable_const
    have hZ_one_bdd : ∀ᵐ ω ∂P, ∃ M' : ℝ, ∀ k : ℕ, ‖(1 : ℝ)‖ ≤ M' :=
      Filter.Eventually.of_forall fun _ ↦ ⟨1, fun _ ↦ by norm_num⟩
    filter_upwards [ProbabilityTheory.ae_tendsto_inv_smul_sum_range_smul_zero
      he_md he_L2 he_bdd hZ_one_meas hZ_one_bdd] with ω hω
    simpa [smul_eq_mul, mul_one] using hω
  have hM_tendsto : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) Filter.atTop (𝓝 0) := by
    have hfin : ∀ᵐ ω ∂P, ∀ j : Fin m, Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (M i ω) j) Filter.atTop (𝓝 0) :=
      MeasureTheory.ae_all_iff.mpr hM_coord
    filter_upwards [hfin] with ω hω
    rw [Metric.tendsto_nhds]
    intro ε hε
    by_cases hm0 : m = 0
    · subst hm0
      exact Filter.Eventually.of_forall fun n ↦ by
        simp [EuclideanSpace.norm_eq, hε]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      let δ : ℝ := ε / Real.sqrt (m : ℝ)
      have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hm_pos)
      have hev_j : ∀ j : Fin m, ∀ᶠ n : ℕ in Filter.atTop,
          |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (M i ω) j| < δ := fun j ↦ by
        filter_upwards [(Metric.tendsto_nhds.mp (hω j)) δ hδ] with n hn
        simpa [Real.dist_eq, sub_zero] using hn
      filter_upwards [Filter.eventually_all.mpr hev_j] with n hn
      rw [dist_zero_right, EuclideanSpace.norm_eq]
      have hsum_lt : ∑ j : Fin m, ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j‖ ^ 2 < ε ^ 2 := by
        have hterm : ∀ j : Fin m,
            ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j‖ ^ 2 < δ ^ 2 := fun j ↦ by
          have heval : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j =
              (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (M i ω) j := by
            simp [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
          rw [heval, Real.norm_eq_abs, sq_lt_sq, abs_abs, abs_of_pos hδ]
          exact hn j
        have hfin_nonempty : (Finset.univ : Finset (Fin m)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
        calc ∑ j : Fin m, ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j‖ ^ 2
            < ∑ _j : Fin m, δ ^ 2 := Finset.sum_lt_sum_of_nonempty hfin_nonempty fun j _ ↦ hterm j
          _ = (m : ℝ) * δ ^ 2 := by simp [Finset.sum_const]
          _ = ε ^ 2 := by
              dsimp only [δ]
              rw [div_pow, Real.sq_sqrt hm_pos.le]
              field_simp [hm_pos.ne']
      calc Real.sqrt (∑ j : Fin m, ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j‖ ^ 2)
          < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt
        _ = ε := Real.sqrt_sq hε.le
  have hZ_cl : ∀ᵐ ω ∂P, ∀ k : ℕ, Z k ω ∈ closure (rateRegion C lam) :=
    MeasureTheory.ae_all_iff.mpr fun k ↦
      ae_condExp_mem_closure_rateRegion hC_choice hC_graph hC_bdd hS hS_law hX hXC hS_indep k
  have hcl_conv := closure_rateRegion_convex hC_bdd lam
  filter_upwards [hM_tendsto, hZ_cl] with ω hMω hZω
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hMω) ε hε, Filter.eventually_ge_atTop 1] with n hnM hn1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  let avgZ : EuclideanSpace ℝ (Fin m) := (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, Z i ω
  have havgZ_mem : avgZ ∈ closure (rateRegion C lam) := by
    let w : ℕ → ℝ := fun _ ↦ (n : ℝ)⁻¹
    have hw0 : ∀ i ∈ Finset.range n, 0 ≤ w i := fun _ _ ↦ by positivity
    have hw1 : ∑ i ∈ Finset.range n, w i = 1 := by
      simp only [w, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn_ne]
    have hcomb := hcl_conv.sum_mem hw0 hw1 fun i _ ↦ hZω i
    simpa only [w, Finset.smul_sum, avgZ] using hcomb
  have hdiff : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) - avgZ =
      (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω := by
    dsimp only [avgZ, M]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
  calc Metric.infDist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) (closure (rateRegion C lam))
      ≤ dist ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) avgZ :=
        Metric.infDist_le_dist_of_mem havgZ_mem
    _ = ‖(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω‖ := by rw [dist_eq_norm, hdiff]
    _ < ε := by simpa [dist_zero_right] using hnM

/-- **Proposition 3(c), `((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1), X i ω` form**:
almost-sure distance convergence of the nonempty Cesàro averages to `closure (rateRegion C lam)`. -/
theorem ae_tendsto_infDist_cesaro_succ_closure_rateRegion_zero {Ω Ω_S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hC_bdd : IsBoundedNonemptyConstraint C)
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hX : ∀ k, Measurable (X k)) (hXC : ∀ k ω, X k ω ∈ C (S k ω))
    (hS_indep : ∀ k : ℕ, ProbabilityTheory.Indep
      ((inferInstance : MeasurableSpace Ω_S).comap (S k)) (pastDecisionSigma X k) P) :
    ∀ᵐ ω ∂P, Filter.Tendsto
      (fun k : ℕ ↦ Metric.infDist
        (((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1), X i ω) (closure (rateRegion C lam)))
      Filter.atTop (𝓝 0) := by
  filter_upwards [ae_tendsto_infDist_cesaro_closure_rateRegion_zero
    hC_choice hC_graph hC_bdd hS hS_law hX hXC hS_indep] with ω hω
  exact (hω.comp (Filter.tendsto_add_atTop_nat 1)).congr fun k ↦ by
    simp [Nat.cast_add, Nat.cast_one]

/-- **Combined Proposition 3**: under `HasMeasurableChoice C`, `IsMeasurableConstraintGraph C`, and
`IsBoundedNonemptyConstraint C`, any measurable sequence `X k ∈ C (S k)` with identically
distributed `S k ~ lam` satisfies all parts (a), (b), and (c) whenever `S k` is independent of
`pastDecisionSigma X k` for parts (b)-(c). -/
theorem opportunistic_scheduling_converse_bounds {Ω Ω_S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    (hC_choice : HasMeasurableChoice C) (hC_graph : IsMeasurableConstraintGraph C)
    (hC_bdd : IsBoundedNonemptyConstraint C)
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} {X : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hX : ∀ k, Measurable (X k)) (hXC : ∀ k ω, X k ω ∈ C (S k ω))
    (hS_indep : ∀ k : ℕ, ProbabilityTheory.Indep
      ((inferInstance : MeasurableSpace Ω_S).comap (S k)) (pastDecisionSigma X k) P) :
    (∀ k : ℕ, (∫ ω, X k ω ∂P) ∈ rateRegion C lam) ∧
    (∀ k : ℕ, (((k : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (k + 1), ∫ ω, X i ω ∂P) ∈
      rateRegion C lam) ∧
    (∀ k : ℕ, ∀ᵐ ω ∂P, P[X k | pastDecisionSigma X k] ω ∈ closure (rateRegion C lam)) ∧
    (∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ Metric.infDist
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) (closure (rateRegion C lam)))
      Filter.atTop (𝓝 0)) :=
  ⟨integral_mem_rateRegion_of_forall_mem hC_choice hC_graph hC_bdd hS hS_law hX hXC,
   cesaro_integral_mem_rateRegion_of_forall_mem hC_choice hC_graph hC_bdd hS hS_law hX hXC,
   ae_condExp_mem_closure_rateRegion hC_choice hC_graph hC_bdd hS hS_law hX hXC hS_indep,
   ae_tendsto_infDist_cesaro_closure_rateRegion_zero
     hC_choice hC_graph hC_bdd hS hS_law hX hXC hS_indep⟩

/-! ### Converse Achievability for `x ∈ closure (rateRegion C lam)` via Splitting `U ~ U[0, 1]` -/

/-- Any single `G`-measurable uniform `[0, 1]` random variable `U : Ω → unitInterval` splits
measurably into a sequence of i.i.d. `U[0, 1]` random variables `(W_k)` that are all
`G`-measurable. -/
theorem exists_iid_uniform_seq_of_uniform {Ω : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (hG : G ≤ mΩ)
    {P : MeasureTheory.Measure Ω}
    {U : Ω → unitInterval} (hUG : Measurable[G] U) (hU : IsUniformUnitInterval U P) :
    ∃ W : ℕ → Ω → unitInterval,
      (∀ k, Measurable[G] (W k)) ∧
      (∀ k, IsUniformUnitInterval (W k) P) ∧
      ProbabilityTheory.iIndepFun W P := by
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let ρ : MeasureTheory.Measure (ℕ → unitInterval) := MeasureTheory.Measure.infinitePi fun _ ↦ μI
  have _ : MeasureTheory.IsProbabilityMeasure ρ := inferInstance
  have _ : StandardBorelSpace (ℕ → unitInterval) := inferInstance
  obtain ⟨φ, hφ_meas, hφ_map⟩ := MeasureTheory.Measure.exists_measurable_map_eq ρ
  let W : ℕ → Ω → unitInterval := fun k ω ↦ φ (U ω) k
  have hW_G : ∀ k, Measurable[G] (W k) := fun k ↦
    (measurable_pi_apply k).comp (hφ_meas.comp hUG)
  have hW_meas : ∀ k, Measurable (W k) := fun k ↦ (hW_G k).mono hG le_rfl
  have hρ_map : P.map (fun ω k ↦ W k ω) = ρ := by
    have hcomp : (fun ω k ↦ W k ω) = φ ∘ U := rfl
    rw [hcomp, ← MeasureTheory.Measure.map_map hφ_meas hU.measurable, hU.map_eq, hφ_map]
  have hW_unif : ∀ k, IsUniformUnitInterval (W k) P := fun k ↦ by
    refine isUniformUnitInterval_iff.mpr ⟨hW_meas k, ?_⟩
    have hcomp : W k = Function.eval k ∘ (fun ω j ↦ W j ω) := rfl
    rw [hcomp, ← MeasureTheory.Measure.map_map (measurable_pi_apply k)
      (Measurable.of_eval hW_meas), hρ_map]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μI) k).map_eq
  have hW_indep : ProbabilityTheory.iIndepFun W P := by
    have h_pi : ProbabilityTheory.iIndepFun (fun (k : ℕ) (x : ℕ → unitInterval) ↦ x k) ρ :=
      TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μI)
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at h_pi ⊢
    intro S sets hsets
    have h_eval_meas : Measurable (fun ω k ↦ W k ω) := Measurable.of_eval hW_meas
    have h_pre_inter : (⋂ i ∈ S, W i ⁻¹' sets i) =
        (fun ω k ↦ W k ω) ⁻¹' (⋂ i ∈ S, (fun x : ℕ → unitInterval ↦ x i) ⁻¹' sets i) := by
      ext ω
      simp
    have h_meas_inter :
        MeasurableSet (⋂ i ∈ S, (fun x : ℕ → unitInterval ↦ x i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S fun i hi ↦ measurable_pi_apply i (hsets i hi)
    rw [h_pre_inter, ← MeasureTheory.Measure.map_apply h_eval_meas h_meas_inter, hρ_map]
    rw [h_pi S (sets := sets) hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hpre_i : W i ⁻¹' sets i =
        (fun ω k ↦ W k ω) ⁻¹' ((fun x : ℕ → unitInterval ↦ x i) ⁻¹' sets i) := rfl
    rw [hpre_i, ← MeasureTheory.Measure.map_apply h_eval_meas (measurable_pi_apply i (hsets i hi)),
      hρ_map]
  exact ⟨W, hW_G, hW_unif, hW_indep⟩

/-- **Converse achievability (identically distributed states)**: for any target
`x ∈ closure (rateRegion C lam)`, if `(S k)` is identically distributed with law `lam` and `G ≤ mΩ`
is independent of `(S k)` with a `G`-measurable `U ~ U[0, 1]`, there exists a causally measurable
constrained policy `X k ∈ C (S k)` whose Cesàro expectation averages converge to `x`. -/
theorem exists_causal_policy_tendsto_cesaro_integral_eq_of_mem_closure {Ω Ω_S : Type*}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hG : G ≤ mΩ)
    {U : Ω → unitInterval} (hUG : Measurable[G] U) (hU : IsUniformUnitInterval U P)
    (hG_indep : ProbabilityTheory.Indep G
      (⨆ k : ℕ, (inferInstance : MeasurableSpace Ω_S).comap (S k)) P)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ closure (rateRegion C lam)) :
    ∃ (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)),
      IsCausalMeasurable S G X ∧
      (∀ k, Measurable (X k)) ∧
      (∀ k ω, X k ω ∈ C (S k ω)) ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ∫ ω, X i ω ∂P)
        Filter.atTop (𝓝 x) := by
  classical
  have hx_seq : ∃ y : ℕ → EuclideanSpace ℝ (Fin m),
      (∀ k, y k ∈ rateRegion C lam) ∧ Filter.Tendsto y Filter.atTop (𝓝 x) :=
    mem_closure_iff_seq_limit.mp hx
  obtain ⟨y, hy_mem, hy_lim⟩ := hx_seq
  choose _ v hv hvC _ hy_eq using hy_mem
  obtain ⟨W, hW_G, hW_unif, _⟩ := exists_iid_uniform_seq_of_uniform hG hUG hU
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦ v k (S k ω, W k ω)
  have hX_causal : IsCausalMeasurable S G X := by
    rw [isCausalMeasurable_iff]
    intro k
    let _ : MeasurableSpace Ω := causalSigma S G k
    have hSk_causal : Measurable (S k) := measurable_state_causalSigma_self
    have hWk_causal : Measurable (W k) := (hW_G k).mono le_causalSigma_right le_rfl
    exact (hv k).comp (hSk_causal.prodMk hWk_causal)
  have hX_meas : ∀ k, Measurable (X k) := hX_causal.measurable hS hG
  have hXC : ∀ k ω, X k ω ∈ C (S k ω) := fun k ω ↦ hvC k (S k ω) (W k ω)
  have hint_eq : ∀ k : ℕ, ∫ ω, X k ω ∂P = y k := fun k ↦ by
    have hSW_indep : ProbabilityTheory.IndepFun (S k) (W k) P := by
      have hSk_comap : (inferInstance : MeasurableSpace Ω_S).comap (S k) ≤
          ⨆ j : ℕ, (inferInstance : MeasurableSpace Ω_S).comap (S j) :=
        le_iSup (fun j : ℕ ↦ (inferInstance : MeasurableSpace Ω_S).comap (S j)) k
      have hWk_comap : (inferInstance : MeasurableSpace unitInterval).comap (W k) ≤ G :=
        @Measurable.comap_le _ _ G _ _ (hW_G k)
      exact (ProbabilityTheory.IndepFun_iff_Indep (S k) (W k) P).mpr
        (ProbabilityTheory.indep_of_indep_of_le_left
          (ProbabilityTheory.indep_of_indep_of_le_right hG_indep hSk_comap) hWk_comap).symm
    have hprod_law : P.map (fun ω ↦ (S k ω, W k ω)) =
        lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hS k).aemeasurable (hW_unif k).aemeasurable).mp hSW_indep,
        hS_law k, (hW_unif k).map_eq]
    calc ∫ ω, X k ω ∂P
        = ∫ p, v k p ∂(P.map fun ω ↦ (S k ω, W k ω)) :=
          (MeasureTheory.integral_map ((hS k).prodMk (hW_unif k).measurable).aemeasurable
            (hv k).aestronglyMeasurable).symm
      _ = y k := by rw [hprod_law, hy_eq k]
  have hcesaro : Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ∫ ω, X i ω ∂P) Filter.atTop (𝓝 x) := by
    have hEq_fun : (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ∫ ω, X i ω ∂P) =
        fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, y i := by
      ext n
      rw [Finset.sum_congr rfl fun i _ ↦ hint_eq i]
    rw [hEq_fun]
    exact Filter.Tendsto.cesaro_smul hy_lim
  exact ⟨X, hX_causal, hX_meas, hXC, hcesaro⟩

/-- **Converse achievability (i.i.d. states, almost-sure sample-path convergence)**: when `(S k)`
is i.i.d. with law `lam` and `G` is independent of `σ(S 0, S 1, …)`, for any
`x ∈ closure (rateRegion C lam)`, the causally measurable policy `X k = v_k (S_k, W_k)` achieves
almost-sure sample-path Cesàro convergence `(n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω → x`. -/
theorem exists_causal_policy_ae_tendsto_cesaro_eq_of_mem_closure {Ω Ω_S : Type*}
    {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ω_S]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {m : ℕ} {C : Ω_S → Set (EuclideanSpace ℝ (Fin m))}
    (hC_bdd : IsBoundedNonemptyConstraint C)
    {lam : MeasureTheory.Measure Ω_S}
    {S : ℕ → Ω → Ω_S} (hS : ∀ k, Measurable (S k)) (hS_law : ∀ k, P.map (S k) = lam)
    (hS_indep : ProbabilityTheory.iIndepFun S P)
    (hG : G ≤ mΩ)
    {U : Ω → unitInterval} (hUG : Measurable[G] U) (hU : IsUniformUnitInterval U P)
    (hG_indep : ProbabilityTheory.Indep G
      (⨆ k : ℕ, (inferInstance : MeasurableSpace Ω_S).comap (S k)) P)
    {x : EuclideanSpace ℝ (Fin m)} (hx : x ∈ closure (rateRegion C lam)) :
    ∃ (X : ℕ → Ω → EuclideanSpace ℝ (Fin m)),
      IsCausalMeasurable S G X ∧
      (∀ k, Measurable (X k)) ∧
      (∀ k ω, X k ω ∈ C (S k ω)) ∧
      (∀ᵐ ω ∂P, Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω)
        Filter.atTop (𝓝 x)) := by
  classical
  have hx_seq : ∃ y : ℕ → EuclideanSpace ℝ (Fin m),
      (∀ k, y k ∈ rateRegion C lam) ∧ Filter.Tendsto y Filter.atTop (𝓝 x) :=
    mem_closure_iff_seq_limit.mp hx
  obtain ⟨y, hy_mem, hy_lim⟩ := hx_seq
  choose _ v hv hvC _ hy_eq using hy_mem
  obtain ⟨W, hW_G, hW_unif, hW_indep⟩ := exists_iid_uniform_seq_of_uniform hG hUG hU
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦ v k (S k ω, W k ω)
  have hX_causal : IsCausalMeasurable S G X := by
    rw [isCausalMeasurable_iff]
    intro k
    let _ : MeasurableSpace Ω := causalSigma S G k
    have hSk_causal : Measurable (S k) := measurable_state_causalSigma_self
    have hWk_causal : Measurable (W k) := (hW_G k).mono le_causalSigma_right le_rfl
    exact (hv k).comp (hSk_causal.prodMk hWk_causal)
  have hX_meas : ∀ k, Measurable (X k) := hX_causal.measurable hS hG
  have hXC : ∀ k ω, X k ω ∈ C (S k ω) := fun k ω ↦ hvC k (S k ω) (W k ω)
  have hint_eq : ∀ k : ℕ, ∫ ω, X k ω ∂P = y k := fun k ↦ by
    have hSW_indep : ProbabilityTheory.IndepFun (S k) (W k) P := by
      have hSk_comap : (inferInstance : MeasurableSpace Ω_S).comap (S k) ≤
          ⨆ j : ℕ, (inferInstance : MeasurableSpace Ω_S).comap (S j) :=
        le_iSup (fun j : ℕ ↦ (inferInstance : MeasurableSpace Ω_S).comap (S j)) k
      have hWk_comap : (inferInstance : MeasurableSpace unitInterval).comap (W k) ≤ G :=
        @Measurable.comap_le _ _ G _ _ (hW_G k)
      exact (ProbabilityTheory.IndepFun_iff_Indep (S k) (W k) P).mpr
        (ProbabilityTheory.indep_of_indep_of_le_left
          (ProbabilityTheory.indep_of_indep_of_le_right hG_indep hSk_comap) hWk_comap).symm
    have hprod_law : P.map (fun ω ↦ (S k ω, W k ω)) =
        lam.prod (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
      rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
        (hS k).aemeasurable (hW_unif k).aemeasurable).mp hSW_indep,
        hS_law k, (hW_unif k).map_eq]
    calc ∫ ω, X k ω ∂P
        = ∫ p, v k p ∂(P.map fun ω ↦ (S k ω, W k ω)) :=
          (MeasureTheory.integral_map ((hS k).prodMk (hW_unif k).measurable).aemeasurable
            (hv k).aestronglyMeasurable).symm
      _ = y k := by rw [hprod_law, hy_eq k]
  have hSW_iIndep : ProbabilityTheory.iIndepFun (fun k ω ↦ (S k ω, W k ω)) P := by
    have hmS : (MeasurableSpace.pi : MeasurableSpace (ℕ → Ω_S)).comap (fun ω k ↦ S k ω) =
        ⨆ k : ℕ, (inferInstance : MeasurableSpace Ω_S).comap (S k) := by
      rw [MeasurableSpace.pi_eq_generateFrom_projections, MeasurableSpace.comap_generateFrom,
        iSup_eq_generateFrom_iUnion]
      refine le_antisymm ?_ ?_
      · refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨_, ⟨k, A, hA, rfl⟩, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          (Set.mem_iUnion.mpr ⟨k, A, hA, rfl⟩)
      · refine MeasurableSpace.generateFrom_le ?_
        intro E hE
        rcases Set.mem_iUnion.mp hE with ⟨k, A, hA, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Function.eval k ⁻¹' A, ⟨k, A, hA, rfl⟩, rfl⟩
    have h_S_and_W : ProbabilityTheory.IndepFun (fun ω k ↦ S k ω) (fun ω k ↦ W k ω) P := by
      have hmW : (MeasurableSpace.pi : MeasurableSpace (ℕ → unitInterval)).comap
          (fun ω k ↦ W k ω) ≤ G :=
        @Measurable.comap_le _ _ G _ _ (@Measurable.of_eval _ _ _ G _ _ fun k ↦ hW_G k)
      rw [ProbabilityTheory.IndepFun_iff_Indep, hmS]
      exact (ProbabilityTheory.indep_of_indep_of_le_left hG_indep hmW).symm
    let π : ℕ → Set (Set Ω) := fun k ↦
      {E | ∃ (A : Set Ω_S) (B : Set unitInterval),
        MeasurableSet A ∧ MeasurableSet B ∧ E = (fun ω ↦ (S k ω, W k ω)) ⁻¹' (A ×ˢ B)}
    have hπ_pi : ∀ k, IsPiSystem (π k) := fun k ↦ by
      rintro _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
      refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
      ext ω
      simp [and_left_comm, and_assoc]
    have hπ_gen : ∀ k, (inferInstance : MeasurableSpace (Ω_S × unitInterval)).comap
        (fun ω ↦ (S k ω, W k ω)) = MeasurableSpace.generateFrom (π k) := fun k ↦ by
      rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
      congr 1
      ext E
      simp only [π, Set.mem_image, Set.mem_ofPred_eq, Set.mem_image2]
      constructor
      · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩
        exact ⟨A, B, hA, hB, rfl⟩
      · rintro ⟨A, B, hA, hB, rfl⟩
        exact ⟨A ×ˢ B, ⟨A, hA, B, hB, rfl⟩, rfl⟩
    rw [ProbabilityTheory.iIndepFun_iff_iIndep]
    refine ProbabilityTheory.iIndepSets.iIndep
      (fun k ↦ ((hS k).prodMk (hW_unif k).measurable).comap_le) π hπ_pi hπ_gen ?_
    rw [ProbabilityTheory.iIndepSets_iff]
    · intro F f hf
      choose A B hA hB hf_eq using fun i : F ↦ hf i.1 i.2
      have h_inter_S : MeasurableSet[⨆ i : ℕ, (inferInstance : MeasurableSpace Ω_S).comap (S i)]
          (⋂ i : F, S i.1 ⁻¹' A i) := by
        refine MeasurableSet.iInter fun i ↦ ?_
        exact (le_iSup (fun j : ℕ ↦ (inferInstance : MeasurableSpace Ω_S).comap (S j)) i.1) _
          ⟨A i, hA i, rfl⟩
      have h_inter_W : MeasurableSet[
          (MeasurableSpace.pi : MeasurableSpace (ℕ → unitInterval)).comap (fun ω k ↦ W k ω)]
          (⋂ i : F, W i.1 ⁻¹' B i) := by
        refine MeasurableSet.iInter fun i ↦ ?_
        exact ⟨Function.eval i.1 ⁻¹' B i, measurable_pi_apply i.1 (hB i), rfl⟩
      have h_indep_SW_sets :
          P ((⋂ i : F, S i.1 ⁻¹' A i) ∩ (⋂ i : F, W i.1 ⁻¹' B i)) =
            P (⋂ i : F, S i.1 ⁻¹' A i) * P (⋂ i : F, W i.1 ⁻¹' B i) := by
        have h_indep_sigma : ProbabilityTheory.Indep
            (⨆ k : ℕ, (inferInstance : MeasurableSpace Ω_S).comap (S k))
            ((MeasurableSpace.pi : MeasurableSpace (ℕ → unitInterval)).comap
              (fun ω k ↦ W k ω)) P := by
          rw [← hmS, ← ProbabilityTheory.IndepFun_iff_Indep]
          exact h_S_and_W
        exact (ProbabilityTheory.Indep_iff _ _ P).mp h_indep_sigma _ _ h_inter_S h_inter_W
      have h_biInter_eq : (⋂ i ∈ F, f i) =
          (⋂ i : F, S i.1 ⁻¹' A i) ∩ (⋂ i : F, W i.1 ⁻¹' B i) := by
        ext ω
        simp only [Set.mem_iInter, Set.mem_inter_iff, Subtype.forall]
        constructor
        · intro hω
          refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
          · have h1 := hω i hi
            rw [hf_eq ⟨i, hi⟩] at h1
            exact h1.1
          · have h1 := hω i hi
            rw [hf_eq ⟨i, hi⟩] at h1
            exact h1.2
        · rintro ⟨h1, h2⟩ i hi
          rw [hf_eq ⟨i, hi⟩]
          exact ⟨h1 i hi, h2 i hi⟩
      have hS_prod_F : P (⋂ i : F, S i.1 ⁻¹' A i) = ∏ i : F, P (S i.1 ⁻¹' A i) := by
        have hF_bi : (⋂ i : F, S i.1 ⁻¹' A i) =
            ⋂ i ∈ (Finset.univ : Finset F), S i.1 ⁻¹' A i := by
          ext ω; simp
        rw [hF_bi]
        exact (hS_indep.precomp Subtype.coe_injective).meas_biInter (S := Finset.univ)
          fun i _ ↦ ⟨A i, hA i, rfl⟩
      have hW_prod_F : P (⋂ i : F, W i.1 ⁻¹' B i) = ∏ i : F, P (W i.1 ⁻¹' B i) := by
        have hF_bi : (⋂ i : F, W i.1 ⁻¹' B i) =
            ⋂ i ∈ (Finset.univ : Finset F), W i.1 ⁻¹' B i := by
          ext ω; simp
        rw [hF_bi]
        exact (hW_indep.precomp Subtype.coe_injective).meas_biInter (S := Finset.univ)
          fun i _ ↦ ⟨B i, hB i, rfl⟩
      have hSW_single : ∀ i : F, P (f i.1) = P (S i.1 ⁻¹' A i) * P (W i.1 ⁻¹' B i) := fun i ↦ by
        have hSW_indep_i : ProbabilityTheory.IndepFun (S i.1) (W i.1) P := by
          have hSk_comap : (inferInstance : MeasurableSpace Ω_S).comap (S i.1) ≤
              ⨆ j : ℕ, (inferInstance : MeasurableSpace Ω_S).comap (S j) :=
            le_iSup (fun j : ℕ ↦ (inferInstance : MeasurableSpace Ω_S).comap (S j)) i.1
          have hWk_comap : (inferInstance : MeasurableSpace unitInterval).comap (W i.1) ≤ G :=
            @Measurable.comap_le _ _ G _ _ (hW_G i.1)
          exact (ProbabilityTheory.IndepFun_iff_Indep (S i.1) (W i.1) P).mpr
            (ProbabilityTheory.indep_of_indep_of_le_left
              (ProbabilityTheory.indep_of_indep_of_le_right hG_indep hSk_comap)
              hWk_comap).symm
        have hpre : f i.1 = (S i.1 ⁻¹' A i) ∩ (W i.1 ⁻¹' B i) := by
          rw [hf_eq i]
          ext ω
          simp
        rw [hpre]
        exact (ProbabilityTheory.IndepFun_iff _ _ P).mp hSW_indep_i _ _
          ⟨A i, hA i, rfl⟩ ⟨B i, hB i, rfl⟩
      rw [h_biInter_eq, h_indep_SW_sets, hS_prod_F, hW_prod_F, ← Finset.prod_mul_distrib]
      rw [← Finset.prod_attach (f := fun i ↦ P (f i))]
      refine Finset.prod_congr rfl fun i _ ↦ (hSW_single i).symm
  have hX_iIndep : ProbabilityTheory.iIndepFun X P :=
    hSW_iIndep.comp (fun k ↦ v k) hv
  have hX_ae_tendsto : ∀ᵐ ω ∂P, Filter.Tendsto
      (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) Filter.atTop (𝓝 x) := by
    let ℱ := pastDecisionFiltration hX_meas
    let M : ℕ → Ω → EuclideanSpace ℝ (Fin m) := fun k ω ↦ X k ω - y k
    have hM_coord : ∀ j : Fin m,
        ∀ᵐ ω ∂P, Filter.Tendsto
          (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (M i ω) j) Filter.atTop (𝓝 0) := by
      intro j
      let e : ℕ → Ω → ℝ := fun k ω ↦ (M k ω) j
      have he_meas : ∀ k : ℕ, StronglyMeasurable[ℱ (k + 1)] (e k) := fun k ↦ by
        have hXk : StronglyMeasurable[ℱ (k + 1)] (X k) := by
          let _ : MeasurableSpace Ω := ℱ (k + 1)
          exact ((measurable_iff_comap_le).mpr
            (le_iSup (fun r : Fin (k + 1) ↦
              (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin m))).comap (X r.1))
              ⟨k, Nat.lt_succ_self k⟩)).stronglyMeasurable
        have hMk : StronglyMeasurable[ℱ (k + 1)] (M k) :=
          hXk.sub MeasureTheory.stronglyMeasurable_const
        exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp_stronglyMeasurable hMk
      obtain ⟨R, _, hR⟩ := hC_bdd.exists_norm_le
      have hy_norm : ∀ k, ‖y k‖ ≤ R := fun k ↦ by
        rw [← hint_eq k]
        calc ‖∫ ω, X k ω ∂P‖
            ≤ ∫ ω, ‖X k ω‖ ∂P := MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ _ : Ω, R ∂P :=
              MeasureTheory.integral_mono_of_nonneg
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
                (MeasureTheory.integrable_const R)
                (Filter.Eventually.of_forall fun ω ↦ hR (S k ω) (X k ω) (hXC k ω))
          _ = R := by simp [MeasureTheory.integral_const]
      have hM_bound : ∀ k ω, |e k ω| ≤ 2 * R := fun k ω ↦ by
        have h1 : |e k ω| ≤ ‖M k ω‖ := by
          simpa [e, Real.norm_eq_abs] using PiLp.norm_apply_le (M k ω) j
        have h2 : ‖M k ω‖ ≤ ‖X k ω‖ + ‖y k‖ := norm_sub_le _ _
        linarith [hR (S k ω) (X k ω) (hXC k ω), hy_norm k]
      have he_L2 : ∀ k : ℕ, MeasureTheory.MemLp (e k) 2 P := fun k ↦
        MeasureTheory.MemLp.of_bound ((he_meas k).mono (ℱ.le (k + 1))).aestronglyMeasurable (2 * R)
          (Filter.Eventually.of_forall fun ω ↦ by
            simpa [Real.norm_eq_abs] using hM_bound k ω)
      have he_int : ∀ k : ℕ, MeasureTheory.Integrable (e k) P := fun k ↦
        (he_L2 k).integrable one_le_two
      have he_cond : ∀ k : ℕ, P[e k | ℱ k] =ᵐ[P] 0 := fun k ↦ by
        have h_indep_k : ProbabilityTheory.Indep
            ((inferInstance : MeasurableSpace ℝ).comap (e k)) (ℱ k) P := by
          have h_e_comap : (inferInstance : MeasurableSpace ℝ).comap (e k) ≤
              (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin m))).comap (X k) := by
            let proj : EuclideanSpace ℝ (Fin m) → ℝ := fun z ↦ z j - y k j
            have hproj : Measurable proj :=
              ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).sub continuous_const).measurable
            have hcomp : e k = proj ∘ X k := rfl
            rw [hcomp, ← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono hproj.comap_le
          have hdisj : Disjoint ({k} : Set ℕ) (Finset.range k : Set ℕ) := by
            simp
          have hind := ProbabilityTheory.indep_iSup_of_disjoint
            (fun i ↦ (hX_meas i).comap_le) hX_iIndep.iIndep hdisj
          have h_left_le : (inferInstance : MeasurableSpace ℝ).comap (e k) ≤
              ⨆ i ∈ ({k} : Set ℕ),
                (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin m))).comap (X i) :=
            h_e_comap.trans (le_iSup_of_le k (le_iSup
              (fun _ : k ∈ ({k} : Set ℕ) ↦
                (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin m))).comap (X k))
              (Set.mem_singleton k)))
          have h_right_le : ℱ k ≤ ⨆ i ∈ (Finset.range k : Set ℕ),
              (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin m))).comap (X i) := by
            refine iSup_le fun i ↦ ?_
            exact le_iSup_of_le i.1 (le_iSup
              (fun _ : i.1 ∈ (Finset.range k : Set ℕ) ↦
                (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin m))).comap (X i.1))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr i.2)))
          exact ProbabilityTheory.indep_of_indep_of_le_left
            (ProbabilityTheory.indep_of_indep_of_le_right hind h_right_le) h_left_le
        have he_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).comap (e k)] (e k) :=
          Measurable.stronglyMeasurable (by
            let _ : MeasurableSpace Ω := (inferInstance : MeasurableSpace ℝ).comap (e k)
            exact (measurable_iff_comap_le).mpr le_rfl)
        have hce := MeasureTheory.condExp_indep_eq
          ((he_meas k).mono (ℱ.le (k + 1))).measurable.comap_le (ℱ.le k) he_sm h_indep_k
        have h_mean_zero : ∫ ω, e k ω ∂P = 0 := by
          let proj : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m ↦ ℝ) j
          have hX_int : MeasureTheory.Integrable (X k) P :=
            integrable_of_bounded_mem hC_bdd (hX_meas k) (hXC k)
          have hcomm : ∫ ω, proj (X k ω) ∂P = proj (∫ ω, X k ω ∂P) :=
            proj.integral_comp_comm hX_int
          have he_sub : e k = fun ω ↦ proj (X k ω) - y k j := rfl
          rw [he_sub, MeasureTheory.integral_sub (proj.integrable_comp hX_int)
            (MeasureTheory.integrable_const _), hcomm, hint_eq k, MeasureTheory.integral_const,
            MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
          simp [proj, sub_self]
        filter_upwards [hce] with ω hω
        rw [hω, h_mean_zero]
        rfl
      have he_md : MeasureTheory.IsMartingaleDifference e ℱ P :=
        MeasureTheory.isMartingaleDifference_iff.mpr ⟨he_meas, he_int, he_cond⟩
      have he_bdd' : ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ k : ℕ, P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ω ≤ C := by
        have hsq_le : ∀ k, P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ≤ᵐ[P] fun _ ↦ (2 * R) ^ 2 := fun k ↦ by
          have h_mono : P[fun ω' ↦ (e k ω') ^ 2 | ℱ k] ≤ᵐ[P] P[fun _ ↦ (2 * R) ^ 2 | ℱ k] := by
            refine MeasureTheory.condExp_mono (he_L2 k).integrable_sq
              (MeasureTheory.integrable_const ((2 * R) ^ 2)) ?_
            refine Filter.Eventually.of_forall fun ω ↦ ?_
            have h0 : 0 ≤ 2 * R := (abs_nonneg (e k ω)).trans (hM_bound k ω)
            nlinarith [sq_abs (e k ω), abs_le.mp (hM_bound k ω)]
          filter_upwards [h_mono] with ω hω
          simpa [MeasureTheory.condExp_const (ℱ.le k) ((2 * R) ^ 2)] using hω
        filter_upwards [MeasureTheory.ae_all_iff.mpr hsq_le] with ω hω
        exact ⟨(2 * R) ^ 2, hω⟩
      have hZ_one_meas : ∀ k : ℕ, StronglyMeasurable[ℱ k] (fun _ : Ω ↦ (1 : ℝ)) :=
        fun _ ↦ MeasureTheory.stronglyMeasurable_const
      have hZ_one_bdd : ∀ᵐ ω ∂P, ∃ M' : ℝ, ∀ k : ℕ, ‖(1 : ℝ)‖ ≤ M' :=
        Filter.Eventually.of_forall fun _ ↦ ⟨1, fun _ ↦ by norm_num⟩
      filter_upwards [ProbabilityTheory.ae_tendsto_inv_smul_sum_range_smul_zero
        he_md he_L2 he_bdd' hZ_one_meas hZ_one_bdd] with ω hω
      simpa [smul_eq_mul, mul_one] using hω
    have hM_tendsto : ∀ᵐ ω ∂P, Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) Filter.atTop (𝓝 0) := by
      filter_upwards [MeasureTheory.ae_all_iff.mpr hM_coord] with ω hω
      rw [Metric.tendsto_nhds]
      intro ε hε
      by_cases hm0 : m = 0
      · subst hm0
        exact Filter.Eventually.of_forall fun n ↦ by
          simp [EuclideanSpace.norm_eq, hε]
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        let δ : ℝ := ε / Real.sqrt (m : ℝ)
        have hδ : 0 < δ := div_pos hε (Real.sqrt_pos.mpr hm_pos)
        have hev_j : ∀ j : Fin m, ∀ᶠ n : ℕ in Filter.atTop,
            |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (M i ω) j| < δ := fun j ↦ by
          filter_upwards [(Metric.tendsto_nhds.mp (hω j)) δ hδ] with n hn
          simpa [Real.dist_eq, sub_zero] using hn
        filter_upwards [Filter.eventually_all.mpr hev_j] with n hn
        rw [dist_zero_right, EuclideanSpace.norm_eq]
        have hsum_lt : ∑ j : Fin m, ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j‖ ^ 2 < ε ^ 2 := by
          have hterm : ∀ j : Fin m,
              ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j‖ ^ 2 < δ ^ 2 := fun j ↦ by
            have heval : ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j =
                (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (M i ω) j := by
              simp [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
            rw [heval, Real.norm_eq_abs, sq_lt_sq, abs_abs, abs_of_pos hδ]
            exact hn j
          have hfin_nonempty : (Finset.univ : Finset (Fin m)).Nonempty :=
            ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, Finset.mem_univ _⟩
          calc ∑ j : Fin m, ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j‖ ^ 2
              < ∑ _j : Fin m, δ ^ 2 := Finset.sum_lt_sum_of_nonempty hfin_nonempty fun j _ ↦ hterm j
            _ = (m : ℝ) * δ ^ 2 := by simp [Finset.sum_const]
            _ = ε ^ 2 := by
                dsimp only [δ]
                rw [div_pow, Real.sq_sqrt hm_pos.le]
                field_simp [hm_pos.ne']
        calc Real.sqrt (∑ j : Fin m, ‖((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) j‖ ^ 2)
            < Real.sqrt (ε ^ 2) :=
              Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_lt
          _ = ε := Real.sqrt_sq hε.le
    have hY_cesaro : Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, y i) Filter.atTop (𝓝 x) :=
      Filter.Tendsto.cesaro_smul hy_lim
    filter_upwards [hM_tendsto] with ω hMω
    have h_sum_eq : (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) =
        fun n : ℕ ↦
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M i ω) +
            ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, y i) := by
      ext n
      rw [← smul_add, ← Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl fun i _ ↦ (sub_add_cancel (X i ω) (y i)).symm]
    rw [h_sum_eq, show x = 0 + x by rw [zero_add]]
    exact hMω.add hY_cesaro
  exact ⟨X, hX_causal, hX_meas, hXC, hX_ae_tendsto⟩

/-! ### Concrete `m = 2` Wireless Link Opportunistic Scheduling Benchmark -/

/-- Concrete time-varying two-link wireless rate constraint for `s : unitInterval`:
`C s = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (s : ℝ) + 1}`. -/
def twoLinkRateRegionConstraint (s : unitInterval) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ (s : ℝ) + 1}

/-- Concrete non-vacuous benchmark for `rateRegion` and Proposition 3(a)-(c) on `m = 2` links with
continuous states `unitInterval` and uniform channel distribution `volume`:
all standing assumptions (`HasMeasurableChoice`, `IsMeasurableConstraintGraph`,
`IsBoundedNonemptyConstraint`) hold simultaneously, and a nontrivial randomized policy achieves the
vector `(1/4, 1/4) ∈ rateRegion twoLinkRateRegionConstraint volume`. -/
theorem exists_twoLink_opportunistic_scheduling_benchmark :
    HasMeasurableChoice twoLinkRateRegionConstraint ∧
    IsMeasurableConstraintGraph twoLinkRateRegionConstraint ∧
    IsBoundedNonemptyConstraint twoLinkRateRegionConstraint ∧
    (WithLp.toLp 2 ![((1 : ℝ) / 4), ((1 : ℝ) / 4)] : EuclideanSpace ℝ (Fin 2)) ∈
      rateRegion twoLinkRateRegionConstraint
        (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
  have hC_choice : HasMeasurableChoice twoLinkRateRegionConstraint := by
    refine hasMeasurableChoice_iff.mpr ⟨fun _ ↦ 0, measurable_const, fun s ↦ ?_⟩
    refine ⟨le_rfl, le_rfl, ?_⟩
    simp only [PiLp.zero_apply, add_zero]
    linarith [s.2.1]
  have hC_graph : IsMeasurableConstraintGraph twoLinkRateRegionConstraint := by
    rw [isMeasurableConstraintGraph_iff]
    have heq : {p : unitInterval × EuclideanSpace ℝ (Fin 2) |
        p.2 ∈ twoLinkRateRegionConstraint p.1} =
        {p | 0 ≤ p.2 0} ∩ {p | 0 ≤ p.2 1} ∩
          {p | p.2 0 + p.2 1 ≤ (p.1 : ℝ) + 1} := by
      ext ⟨s, x⟩
      simp [twoLinkRateRegionConstraint, and_assoc]
    rw [heq]
    have h0 : Measurable fun p : unitInterval × EuclideanSpace ℝ (Fin 2) ↦ p.2 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_snd
    have h1 : Measurable fun p : unitInterval × EuclideanSpace ℝ (Fin 2) ↦ p.2 1 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp measurable_snd
    have hs : Measurable fun p : unitInterval × EuclideanSpace ℝ (Fin 2) ↦ (p.1 : ℝ) + 1 :=
      (measurable_subtype_coe.comp measurable_fst).add_const 1
    exact ((measurableSet_le measurable_const h0).inter
      (measurableSet_le measurable_const h1)).inter (measurableSet_le (h0.add h1) hs)
  have hC_bdd : IsBoundedNonemptyConstraint twoLinkRateRegionConstraint := by
    refine isBoundedNonemptyConstraint_iff.mpr
      ⟨Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2, Metric.isBounded_closedBall, fun s ↦ ?_⟩
    refine ⟨⟨0, le_rfl, le_rfl, by simp; linarith [s.2.1]⟩, fun x hx ↦ ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hsum : x 0 + x 1 ≤ 2 := hx.2.2.trans (by linarith [s.2.2])
    have hx0 : x 0 ≤ 2 := by linarith [hx.2.1]
    have hx1 : x 1 ≤ 2 := by linarith [hx.1]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 4 := by
      nlinarith [hx.1, hx.2.1]
    calc Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2)
        ≤ Real.sqrt (2 ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          simpa [Real.norm_eq_abs, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
      _ = 2 := Real.sqrt_sq (by norm_num)
  refine ⟨hC_choice, hC_graph, hC_bdd, ?_⟩
  let v1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((1 : ℝ) / 2), 0]
  let v2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, ((1 : ℝ) / 2)]
  let A : Set (unitInterval × unitInterval) := {p | (p.2 : ℝ) ≤ 1 / 2}
  have hA : MeasurableSet A :=
    measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const
  let v : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) :=
    A.piecewise (fun _ ↦ v1) (fun _ ↦ v2)
  have hv_meas : Measurable v := Measurable.piecewise hA measurable_const measurable_const
  have hvC : ∀ s w, v (s, w) ∈ twoLinkRateRegionConstraint s := fun s w ↦ by
    dsimp only [v]
    by_cases hw : (s, w) ∈ A
    · rw [Set.piecewise_eq_of_mem _ _ _ hw]
      refine ⟨by simp [v1], by simp [v1], ?_⟩
      simp only [v1, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
      linarith [s.2.1]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hw]
      refine ⟨by simp [v2], by simp [v2], ?_⟩
      simp only [v2, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
      linarith [s.2.1]
  refine ⟨inferInstance, v, hv_meas, hvC,
    integrable_of_bounded_mem hC_bdd hv_meas (fun q ↦ hvC q.1 q.2), ?_⟩
  let μI : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  let P : MeasureTheory.Measure (unitInterval × unitInterval) := μI.prod μI
  let f1 : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) := A.indicator (fun _ ↦ v1)
  let f2 : unitInterval × unitInterval → EuclideanSpace ℝ (Fin 2) := Aᶜ.indicator (fun _ ↦ v2)
  have hv_eq : v = fun p ↦ f1 p + f2 p := by
    ext p i
    dsimp only [v, f1, f2]
    by_cases hp : p ∈ A <;> simp [hp]
  have hf1_int : MeasureTheory.Integrable f1 P :=
    (MeasureTheory.integrable_const v1).indicator hA
  have hf2_int : MeasureTheory.Integrable f2 P :=
    (MeasureTheory.integrable_const v2).indicator hA.compl
  have hPA : P A = 1 / 2 := by
    have hA_eq : A = (Set.univ : Set unitInterval) ×ˢ {w : unitInterval | (w : ℝ) ≤ 1 / 2} := by
      ext ⟨s, w⟩
      simp [A]
    rw [hA_eq, MeasureTheory.Measure.prod_prod, MeasureTheory.measure_univ, one_mul]
    have hIic : {w : unitInterval | (w : ℝ) ≤ 1 / 2} = Set.Iic ⟨1 / 2, by norm_num⟩ := rfl
    rw [hIic, unitInterval.volume_Iic]
    norm_num [ENNReal.ofReal_div_of_pos]
  have hPAc : P Aᶜ = 1 / 2 := by
    rw [MeasureTheory.measure_compl hA (MeasureTheory.measure_ne_top P A),
      MeasureTheory.measure_univ, hPA]
    norm_num [ENNReal.one_sub_inv_two]
  change WithLp.toLp 2 ![1 / 4, 1 / 4] = ∫ p, v p ∂P
  rw [hv_eq, MeasureTheory.integral_add hf1_int hf2_int]
  dsimp only [f1, f2]
  rw [MeasureTheory.integral_indicator hA, MeasureTheory.setIntegral_const,
    MeasureTheory.integral_indicator hA.compl, MeasureTheory.setIntegral_const]
  simp only [MeasureTheory.Measure.real, hPA, hPAc]
  norm_num [ENNReal.toReal_div]
  ext i
  fin_cases i <;> simp [v1, v2] <;> norm_num

end Papers.arxiv_2207_02345

