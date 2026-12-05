module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Nohrouzian, Anatoliy Malyarenko,
   Ying Ni, "Constructing Trinomial Models Based on Cubature Method on Wiener Space:
   Applications to Pricing Financial Derivatives", arXiv:2204.10692 (v1),
   https://arxiv.org/abs/2204.10692. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Modulus
public import PaperLib.Probability.FunctionalLimit.PathConvergence
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Continuous-Path Distributions, Relative Compactness, and Modulus-of-Continuity Tightness

This module formalizes the general continuous-path weak-convergence and relative-compactness
framework reviewed in Section 4 (`Nohrouzianetal.tex:348-396, 585-604`, following Billingsley) of
Hossein Nohrouzian, Anatoliy Malyarenko, and Ying Ni, "Constructing Trinomial Models Based on
Cubature Method on Wiener Space: Applications to Pricing Financial Derivatives"
(`arXiv:2204.10692v1`), on the canonical continuous-function space `C(Set.Icc (0 : ℝ) T, ℝ)`:

1. **Uniform metric, path distribution, and canonical coordinate realization (Definition 1 &
   Remark 1, `Nohrouzianetal.tex:348-364`)**:
   supremum-norm metric characterization (`dist_continuousMap_Icc_eq_sSup`,
   `exists_abs_sub_eq_dist_Icc`), induced Borel probability measure `processDistribution` on
   `C(Set.Icc (0 : ℝ) T, ℝ)` (`processDistribution_apply`), and canonical coordinate realization
   `processDistribution_id` / `surjective_processDistribution`.
2. **Weak convergence in distribution on `C[0, T]` (Definition 2, `Nohrouzianetal.tex:366-372`,
   repaired with bounded continuous test functions)**:
   Portmanteau integral characterization
   `tendstoInDistribution_iff_forall_boundedContinuous_integral_tendsto` against bounded continuous
   test functions `v : C(Set.Icc (0 : ℝ) T, ℝ) →ᵇ ℝ`.
3. **Natural projections and finite-dimensional distributions (Definitions 3 & 4,
   `Nohrouzianetal.tex:374-388`)**:
   coordinate evaluation `naturalProjection` at `k`-tuples `t : Fin k → Set.Icc (0 : ℝ) T` and
   pushforward finite-dimensional laws `finiteDimDistribution`.
4. **Relative compactness and Prokhorov's theorem (Definition 5 & Theorem 1,
   `Nohrouzianetal.tex:390-396`)**:
   sequential relative compactness `IsRelativelyCompactProbFamily`, Prokhorov's equivalence with
   tightness `isRelativelyCompactProbFamily_iff_isTightMeasureSet`, and path-space convergence in
   distribution from relative compactness plus finite-dimensional convergence
   `tendstoInDistribution_of_isRelativelyCompact_of_fdd`.
5. **Modulus of continuity and Billingsley's Theorem 7.5 (Definition 6  & Theorem 2
   , `Nohrouzianetal.tex:585-604`)**:
   supremum formula `modulusOfContinuity_Icc_eq_sSup` for `ContinuousMap.modulusOfContinuity` on
   `[0, T]`, attainment `exists_abs_sub_eq_modulusOfContinuity_Icc`, and weak convergence on
   `C(Set.Icc (0 : ℝ) T, ℝ)` from finite-dimensional convergence `(C₁)` together with the `limsup`
   modulus-of-continuity condition `(C₂)` (`tendstoInDistribution_of_fdd_and_limsup_modulus`).

## Main declarations

* `Papers.arxiv_2204_10692.processDistribution`,
  `Papers.arxiv_2204_10692.processDistribution_apply`,
  `Papers.arxiv_2204_10692.processDistribution_id`,
  `Papers.arxiv_2204_10692.surjective_processDistribution`.
* `Papers.arxiv_2204_10692.tendstoInDistribution_iff_forall_boundedContinuous_integral_tendsto`.
* `Papers.arxiv_2204_10692.naturalProjection`,
  `Papers.arxiv_2204_10692.finiteDimDistribution`,
  `Papers.arxiv_2204_10692.finiteDimDistribution_apply`.
* `Papers.arxiv_2204_10692.IsRelativelyCompactProbFamily`,
  `Papers.arxiv_2204_10692.isRelativelyCompactProbFamily_iff_isTightMeasureSet`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_of_isRelativelyCompact_of_fdd`.
* `Papers.arxiv_2204_10692.modulusOfContinuity_Icc_eq_sSup`,
  `Papers.arxiv_2204_10692.exists_abs_sub_eq_modulusOfContinuity_Icc`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_of_fdd_and_limsup_modulus`.

## Source correspondence

* Section 4, preamble (`Nohrouzianetal.tex:348-353`):
  `dist_continuousMap_Icc_eq_sSup`, `exists_abs_sub_eq_dist_Icc`.
* Section 4, Definition 1 & Remark 1 (`Nohrouzianetal.tex:355-364`):
  `processDistribution`, `processDistribution_def`, `coe_processDistribution`,
  `processDistribution_apply`, `processDistribution_id`, `surjective_processDistribution`.
* Section 4, Definition 2 (`Nohrouzianetal.tex:366-372`):
  `tendstoInDistribution_iff_forall_boundedContinuous_integral_tendsto`,
  `tendsto_processDistribution_iff_forall_boundedContinuous_integral_tendsto`.
* Section 4, Definitions 3 & 4 (`Nohrouzianetal.tex:374-388`):
  `naturalProjection`, `naturalProjection_def`, `naturalProjection_apply`,
  `continuous_naturalProjection`, `measurable_naturalProjection`,
  `finiteDimDistribution`, `finiteDimDistribution_def`, `coe_finiteDimDistribution`,
  `finiteDimDistribution_apply`, `coe_finiteDimDistribution_eq_map`.
* Section 4, Definition 5 & Theorem 1 (`Nohrouzianetal.tex:390-396`):
  `IsRelativelyCompactProbFamily`, `isRelativelyCompactProbFamily_def`,
  `isRelativelyCompactProbFamily_iff_isTightMeasureSet`,
  `tendstoInDistribution_of_isRelativelyCompact_of_fdd`.
* Section 4.2, Definition 6 & Theorem 2
  (`Nohrouzianetal.tex:585-604`):
  `modulusOfContinuity_Icc_eq_sSup`, `exists_abs_sub_eq_modulusOfContinuity_Icc`,
  `tendstoInDistribution_of_fdd_and_limsup_modulus`.

## Formalization Notes

* Section 4, Definition 2 (`Nohrouzianetal.tex`, lines 368--371): states weak convergence on
  `C[0, T]` as convergence of `∫ v(f) dP_n(f)` for every continuous `v : C[0, T] → ℝ`, omitting
  boundedness of `v`. Here `tendstoInDistribution_iff_forall_boundedContinuous_integral_tendsto`
  uses bounded continuous test functions `v : C(Set.Icc (0 : ℝ) T, ℝ) →ᵇ ℝ`, and
  `Papers/arxiv_2204_10692/ConvergenceErrata.lean` (`erratum_unbounded_continuous_counterexample`)
  proves on the paper's own cubature trinomial model (`c = 3`) that an unbounded continuous
  functional can be integrable under every `P_n` while non-integrable under the limiting geometric
  Brownian motion law.
-/

public section

namespace Papers.arxiv_2204_10692

open BoundedContinuousFunction Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Uniform metric, path distributions, and Portmanteau characterization (Definitions 1 & 2) -/

section ProcessDistributionAndWeakConvergence

/-- On `[0, T]` (`0 ≤ T`), the uniform distance `dist a b` on `C(Set.Icc (0 : ℝ) T, ℝ)` equals
`sSup ((fun t ↦ |a t - b t|) '' Set.univ)` (`Nohrouzianetal.tex:348-351`). -/
theorem dist_continuousMap_Icc_eq_sSup {T : ℝ} (hT : 0 ≤ T)
    (a b : C(Set.Icc (0 : ℝ) T, ℝ)) :
    dist a b = sSup ((fun t : Set.Icc (0 : ℝ) T ↦ |a t - b t|) '' Set.univ) := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  have hcomp : IsCompact ((fun t : Set.Icc (0 : ℝ) T ↦ |a t - b t|) '' Set.univ) :=
    isCompact_univ.image (a.continuous.sub b.continuous).abs
  refine le_antisymm ?_ ?_
  · obtain ⟨t, -, hmax⟩ := hcomp.sSup_mem ⟨|a t₀ - b t₀|, t₀, Set.mem_univ t₀, rfl⟩
    rw [ContinuousMap.dist_le (Real.sSup_nonneg (by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _))]
    intro s
    rw [Real.dist_eq]
    exact le_csSup hcomp.bddAbove ⟨s, Set.mem_univ s, rfl⟩
  · refine Real.sSup_le ?_ dist_nonneg
    rintro _ ⟨t, -, rfl⟩
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist t (f := a) (g := b)

/-- On `[0, T]` (`0 ≤ T`), the uniform distance `dist a b` on `C(Set.Icc (0 : ℝ) T, ℝ)` is attained
as `|a t - b t|` at some `t ∈ [0, T]` (`d(a, b) = max_{t ∈ [0, T]} |a(t) - b(t)|`,
`Nohrouzianetal.tex:349-351`). -/
theorem exists_abs_sub_eq_dist_Icc {T : ℝ} (hT : 0 ≤ T)
    (a b : C(Set.Icc (0 : ℝ) T, ℝ)) :
    ∃ t : Set.Icc (0 : ℝ) T, dist a b = |a t - b t| := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  have hcomp : IsCompact ((fun t : Set.Icc (0 : ℝ) T ↦ |a t - b t|) '' Set.univ) :=
    isCompact_univ.image (a.continuous.sub b.continuous).abs
  obtain ⟨t, -, ht⟩ := hcomp.sSup_mem ⟨|a t₀ - b t₀|, t₀, Set.mem_univ t₀, rfl⟩
  exact ⟨t, (dist_continuousMap_Icc_eq_sSup hT a b).trans ht.symm⟩

/-- **Definition 1 (`Nohrouzianetal.tex:355-360`)**: the distribution of a continuous-path
stochastic process `X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)` on `(Ω, P)` is the pushforward Borel
probability measure `P.map X` on `C(Set.Icc (0 : ℝ) T, ℝ)`. -/
noncomputable def processDistribution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : AEMeasurable X P) : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ) :=
  ⟨P.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩

/-- Definitional formula for `processDistribution`. -/
theorem processDistribution_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : AEMeasurable X P) :
    processDistribution P hX =
      ⟨P.map X, (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance⟩ := by rfl

/-- Underlying Borel measure of `processDistribution P hX` is `P.map X`. -/
@[simp] theorem coe_processDistribution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : AEMeasurable X P) :
    ((processDistribution P hX : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
        Measure C(Set.Icc (0 : ℝ) T, ℝ)) = P.map X := by rfl

/-- Borel set evaluation `P_X(A) = P(X ⁻¹' A)` (`Nohrouzianetal.tex:357-359`). -/
theorem processDistribution_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : AEMeasurable X P) {A : Set C(Set.Icc (0 : ℝ) T, ℝ)} (hA : MeasurableSet A) :
    ((processDistribution P hX : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
        Measure C(Set.Icc (0 : ℝ) T, ℝ)) A = P (X ⁻¹' A) := by
  rw [coe_processDistribution, Measure.map_apply_of_aemeasurable hX hA]

/-- **Remark 1 (`Nohrouzianetal.tex:362-364`)**: canonical coordinate realization on
`C(Set.Icc (0 : ℝ) T, ℝ)` — every Borel probability measure `Q` on `C(Set.Icc (0 : ℝ) T, ℝ)` is
recovered as the distribution of the identity process `id : C(Set.Icc (0 : ℝ) T, ℝ) →
C(Set.Icc (0 : ℝ) T, ℝ)` on the canonical path probability space `(C(Set.Icc (0 : ℝ) T, ℝ), Q)`. -/
@[simp] theorem processDistribution_id {T : ℝ}
    (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
    processDistribution (Q : Measure C(Set.Icc (0 : ℝ) T, ℝ)) measurable_id.aemeasurable = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_processDistribution, Measure.map_id]

/-- Surjectivity half of Remark 1 (`Nohrouzianetal.tex:362-364`): every Borel probability measure
`Q` on `C(Set.Icc (0 : ℝ) T, ℝ)` arises as `processDistribution` of a measurable continuous-path
process on `C(Set.Icc (0 : ℝ) T, ℝ)`. -/
theorem surjective_processDistribution {T : ℝ}
    (Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
    ∃ (X : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ))
      (hX : Measurable X),
      processDistribution (Q : Measure C(Set.Icc (0 : ℝ) T, ℝ)) hX.aemeasurable = Q :=
  ⟨id, measurable_id, processDistribution_id Q⟩

/-- **Definition 2 (`Nohrouzianetal.tex:366-372`, repaired with bounded continuous test
functions)**: a sequence of continuous-path stochastic processes `X n` converges in distribution to
`Z` on `C(Set.Icc (0 : ℝ) T, ℝ)` if and only if each `X n` and `Z` are a.e. measurable and
`∫ f, v f ∂((P n).map (X n)) → ∫ f, v f ∂(P'.map Z)` for every bounded continuous functional
`v : C(Set.Icc (0 : ℝ) T, ℝ) →ᵇ ℝ`. -/
theorem tendstoInDistribution_iff_forall_boundedContinuous_integral_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} {X : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, ℝ)}
    {Z : Ω' → C(Set.Icc (0 : ℝ) T, ℝ)} :
    TendstoInDistribution X atTop Z P P' ↔
      ((∀ n, AEMeasurable (X n) (P n)) ∧ AEMeasurable Z P') ∧
        ∀ v : C(Set.Icc (0 : ℝ) T, ℝ) →ᵇ ℝ,
          Tendsto (fun n ↦ ∫ f, v f ∂((P n).map (X n))) atTop
            (𝓝 (∫ f, v f ∂(P'.map Z))) :=
  ⟨fun h ↦ ⟨⟨h.forall_aemeasurable, h.aemeasurable_limit⟩,
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.tendsto⟩,
   fun ⟨⟨hX, hZ⟩, hv⟩ ↦ ⟨hX, hZ,
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr hv⟩⟩

/-- Measure-level form of Definition 2 in terms of `processDistribution`. -/
theorem tendsto_processDistribution_iff_forall_boundedContinuous_integral_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} {X : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, ℝ)}
    {Z : Ω' → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P') :
    Tendsto (fun n ↦ processDistribution (P n) (hX n)) atTop (𝓝 (processDistribution P' hZ)) ↔
      ∀ v : C(Set.Icc (0 : ℝ) T, ℝ) →ᵇ ℝ,
        Tendsto (fun n ↦ ∫ f, v f ∂(processDistribution (P n) (hX n) : Measure _)) atTop
          (𝓝 (∫ f, v f ∂(processDistribution P' hZ : Measure _))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto

end ProcessDistributionAndWeakConvergence

/-! ### Natural projections and finite-dimensional distributions (Definitions 3 & 4) -/

section NaturalProjectionAndFDD

/-- **Definition 3 (`Nohrouzianetal.tex:374-381`)**: the natural projection
`π_{t_1, …, t_k} : C(Set.Icc (0 : ℝ) T, ℝ) → (Fin k → ℝ)` evaluating a continuous path `f` at the
points `t : Fin k → Set.Icc (0 : ℝ) T`. -/
def naturalProjection {T : ℝ} {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T)
    (f : C(Set.Icc (0 : ℝ) T, ℝ)) : Fin k → ℝ :=
  fun i ↦ f (t i)

/-- Definitional formula for `naturalProjection`. -/
theorem naturalProjection_def {T : ℝ} {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T)
    (f : C(Set.Icc (0 : ℝ) T, ℝ)) :
    naturalProjection t f = fun i ↦ f (t i) := by rfl

/-- Coordinate evaluation `naturalProjection t f i = f (t i)`. -/
@[simp, grind =] theorem naturalProjection_apply {T : ℝ} {k : ℕ}
    (t : Fin k → Set.Icc (0 : ℝ) T) (f : C(Set.Icc (0 : ℝ) T, ℝ)) (i : Fin k) :
    naturalProjection t f i = f (t i) := by rfl

/-- Continuity of `naturalProjection t` from `C(Set.Icc (0 : ℝ) T, ℝ)` to `Fin k → ℝ`. -/
@[continuity, fun_prop] theorem continuous_naturalProjection {T : ℝ} {k : ℕ}
    (t : Fin k → Set.Icc (0 : ℝ) T) :
    Continuous (naturalProjection t) :=
  continuous_pi fun i ↦ continuous_eval_const (t i)

/-- Borel measurability of `naturalProjection t`. -/
@[fun_prop] theorem measurable_naturalProjection {T : ℝ} {k : ℕ}
    (t : Fin k → Set.Icc (0 : ℝ) T) :
    Measurable (naturalProjection t) :=
  (continuous_naturalProjection t).measurable

/-- **Definition 4 (`Nohrouzianetal.tex:383-388`)**: the `k`-point finite-dimensional distribution
`P_{X} ∘ π_{t_1, …, t_k}⁻¹` on `Fin k → ℝ` of a continuous-path process `X`. -/
noncomputable def finiteDimDistribution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : AEMeasurable X P) {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T) :
    ProbabilityMeasure (Fin k → ℝ) :=
  (processDistribution P hX).map (naturalProjection t)

/-- Definitional formula for `finiteDimDistribution`. -/
theorem finiteDimDistribution_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : AEMeasurable X P) {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T) :
    finiteDimDistribution P hX t =
      (processDistribution P hX).map (naturalProjection t) := by rfl

/-- Underlying Borel measure of `finiteDimDistribution P hX t`. -/
@[simp] theorem coe_finiteDimDistribution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : AEMeasurable X P) {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T) :
    ((finiteDimDistribution P hX t : ProbabilityMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ)) =
      (processDistribution P hX : Measure C(Set.Icc (0 : ℝ) T, ℝ)).map (naturalProjection t) := by
  rw [finiteDimDistribution_def, ProbabilityMeasure.toMeasure_map]

/-- Borel set evaluation `(P ∘ π_{t_1, …, t_k}⁻¹)(A) = P(π_{t_1, …, t_k}⁻¹(A))`
(`Nohrouzianetal.tex:385-387`). -/
theorem finiteDimDistribution_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : AEMeasurable X P) {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T)
    {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) :
    ((finiteDimDistribution P hX t : ProbabilityMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ)) A =
      (processDistribution P hX : Measure C(Set.Icc (0 : ℝ) T, ℝ))
        (naturalProjection t ⁻¹' A) := by
  rw [coe_finiteDimDistribution, Measure.map_apply (measurable_naturalProjection t) hA]

/-- Direct pushforward identity `(finiteDimDistribution P hX t : Measure _) =
P.map (fun ω ↦ naturalProjection t (X ω))`. -/
theorem coe_finiteDimDistribution_eq_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {T : ℝ} {X : Ω → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : AEMeasurable X P) {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T) :
    ((finiteDimDistribution P hX t : ProbabilityMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ)) =
      P.map (fun ω ↦ naturalProjection t (X ω)) := by
  rw [coe_finiteDimDistribution, coe_processDistribution,
    AEMeasurable.map_map_of_aemeasurable (measurable_naturalProjection t).aemeasurable hX]
  rfl

end NaturalProjectionAndFDD

/-! ### Relative compactness and Prokhorov's theorem (Definition 5 & Theorem 1) -/

section RelativeCompactnessAndTheorem1

/-- **Definition 5 (`Nohrouzianetal.tex:390-392`)**: a family `S` of Borel probability measures on
`C(Set.Icc (0 : ℝ) T, ℝ)` is *relatively compact* if every sequence in `S` admits a weakly
convergent subsequence (with limit in `ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)`). -/
def IsRelativelyCompactProbFamily {T : ℝ}
    (S : Set (ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))) : Prop :=
  ∀ u : ℕ → ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ), (∀ n, u n ∈ S) →
    ∃ Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 Q)

/-- Definitional expansion of `IsRelativelyCompactProbFamily`. -/
theorem isRelativelyCompactProbFamily_def {T : ℝ}
    (S : Set (ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))) :
    IsRelativelyCompactProbFamily S ↔
      ∀ u : ℕ → ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ), (∀ n, u n ∈ S) →
        ∃ Q : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ), ∃ φ : ℕ → ℕ,
          StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 Q) := by rfl

/-- **Prokhorov's theorem on `C(Set.Icc (0 : ℝ) T, ℝ)`**: a family `S` of Borel probability
measures on `C(Set.Icc (0 : ℝ) T, ℝ)` is sequentially relatively compact if and only if the
underlying family of Borel measures is tight. -/
theorem isRelativelyCompactProbFamily_iff_isTightMeasureSet {T : ℝ}
    (S : Set (ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ))) :
    IsRelativelyCompactProbFamily S ↔
      IsTightMeasureSet
        (((↑) : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ) →
          Measure C(Set.Icc (0 : ℝ) T, ℝ)) '' S) := by
  refine ⟨fun hrc ↦ ?_, fun hTight u hu ↦ ?_⟩
  · refine MeasureTheory.isTightMeasureSet_of_isCompact_closure (isCompact_iff_isSeqCompact.mpr ?_)
    let : MetricSpace (ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :=
      TopologicalSpace.metrizableSpaceMetric _
    intro v hv
    have hex : ∀ n : ℕ, ∃ q ∈ S, dist (v n) q < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨q, hq, hdist⟩ :=
        Metric.mem_closure_iff.mp (hv n) (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨q, hq, hdist⟩
    choose u hu hdist using hex
    obtain ⟨Q, φ, hφ, hlim⟩ := hrc u hu
    have hQ_mem : Q ∈ closure S :=
      isClosed_closure.mem_of_tendsto hlim (.of_forall fun k ↦ subset_closure (hu (φ k)))
    refine ⟨Q, hQ_mem, φ, hφ, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
    have hbound : ∀ k : ℕ,
        dist (v (φ k)) Q ≤ 1 / ((k : ℝ) + 1) + dist (u (φ k)) Q := fun k ↦ by
      have hk_le : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (hφ.id_le k) 1
      have h1 : dist (v (φ k)) (u (φ k)) ≤ 1 / ((k : ℝ) + 1) :=
        (hdist (φ k)).le.trans (one_div_le_one_div_of_le (by positivity) hk_le)
      exact (dist_triangle (v (φ k)) (u (φ k)) Q).trans (add_le_add h1 le_rfl)
    have hzero : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + dist (u (φ k)) Q) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add
        (tendsto_iff_dist_tendsto_zero.mp hlim)
    exact squeeze_zero (fun _ ↦ dist_nonneg) hbound hzero
  · obtain ⟨Q, -, φ, hφ, hlim⟩ :=
      (isCompact_closure_of_isTightMeasureSet hTight).tendsto_subseq fun n ↦
        subset_closure (hu n)
    exact ⟨Q, φ, hφ, hlim⟩

/-- Bridge from injective-tuple `naturalProjection` convergence (`1 ≤ k`) to arbitrary finite-set
`ContinuousMap.evalFinset I` convergence on `C(Set.Icc (0 : ℝ) T, ℝ)`. -/
private lemma tendsto_evalFinset_of_injective_naturalProjection
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} {X : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, ℝ)}
    {Z : Ω' → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P')
    (hfdd : ∀ (k : ℕ), 1 ≤ k → ∀ t : Fin k → Set.Icc (0 : ℝ) T, Function.Injective t →
      TendstoInDistribution (fun n ω ↦ naturalProjection t (X n ω)) atTop
        (fun ω' ↦ naturalProjection t (Z ω')) P P')
    (I : Finset (Set.Icc (0 : ℝ) T)) :
    Tendsto
      (fun n ↦ (processDistribution (P n) (hX n)).map (ContinuousMap.evalFinset I))
      atTop (𝓝 ((processDistribution P' hZ).map (ContinuousMap.evalFinset I))) := by
  rcases Finset.eq_empty_or_nonempty I with rfl | hI
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    apply ProbabilityMeasure.toMeasure_injective
    have hev : (ContinuousMap.evalFinset (∅ : Finset (Set.Icc (0 : ℝ) T)) :
        C(Set.Icc (0 : ℝ) T, ℝ) → ((∅ : Finset (Set.Icc (0 : ℝ) T)) → ℝ)) =
        fun _ ↦ isEmptyElim :=
      Subsingleton.elim _ _
    simp [ProbabilityMeasure.toMeasure_map, coe_processDistribution, hev, Measure.map_const]
  · let m : ℕ := Fintype.card I
    have hm : 1 ≤ m := Fintype.card_pos_iff.mpr hI.coe_sort
    let e : I ≃ Fin m := Fintype.equivFin I
    let t : Fin m → Set.Icc (0 : ℝ) T := fun i ↦ (e.symm i : Set.Icc (0 : ℝ) T)
    have ht_inj : Function.Injective t := Subtype.val_injective.comp e.symm.injective
    let Φ : (Fin m → ℝ) → (I → ℝ) := fun v x ↦ v (e x)
    have hΦ_cont : Continuous Φ := continuous_pi fun x ↦ continuous_apply (e x)
    have hconv := ((hfdd m hm t ht_inj).continuous_comp hΦ_cont).tendsto
    have hlim_eq : ((processDistribution P' hZ).map (ContinuousMap.evalFinset I)) =
        ⟨P'.map (Φ ∘ fun ω' ↦ naturalProjection t (Z ω')), inferInstance⟩ := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map, coe_processDistribution]
      rw [AEMeasurable.map_map_of_aemeasurable
        (ContinuousMap.measurable_evalFinset I).aemeasurable hZ]
      refine congrArg (Measure.map · P') (funext fun ω' ↦ funext fun x ↦ ?_)
      simp [Φ, t]
    rw [hlim_eq]
    refine hconv.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.toMeasure_map, coe_processDistribution]
    rw [AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_evalFinset I).aemeasurable (hX n)]
    refine (congrArg (Measure.map · (P n)) (funext fun ω ↦ funext fun x ↦ ?_)).symm
    simp [Φ, t]

/-- **Theorem 1 (`Nohrouzianetal.tex:394-396`)**: if the distributions `{P_n}` of continuous-path
stochastic processes `{X_n}` form a relatively compact family on `C(Set.Icc (0 : ℝ) T, ℝ)` and all
finite-dimensional distributions along distinct time tuples `(t_1, …, t_k)` (`k ≥ 1`) converge
weakly to those of `Z`, then `X_n` converges in distribution to `Z`. -/
theorem tendstoInDistribution_of_isRelativelyCompact_of_fdd
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} {X : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, ℝ)}
    {Z : Ω' → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hX : ∀ n, AEMeasurable (X n) (P n)) (hZ : AEMeasurable Z P')
    (hrc : IsRelativelyCompactProbFamily
      (Set.range fun n ↦ processDistribution (P n) (hX n)))
    (hfdd : ∀ (k : ℕ), 1 ≤ k → ∀ t : Fin k → Set.Icc (0 : ℝ) T, Function.Injective t →
      TendstoInDistribution (fun n ω ↦ naturalProjection t (X n ω)) atTop
        (fun ω' ↦ naturalProjection t (Z ω')) P P') :
    TendstoInDistribution X atTop Z P P' := by
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) := by
    have h := (isRelativelyCompactProbFamily_iff_isTightMeasureSet _).mp hrc
    rwa [← Set.range_comp] at h
  refine ⟨hX, hZ, ?_⟩
  change Tendsto (fun n ↦ processDistribution (P n) (hX n)) atTop (𝓝 (processDistribution P' hZ))
  exact ProbabilityMeasure.tendsto_continuousMap_iff_isTightMeasureSet_and_forall_finset.mpr
    ⟨hTight, tendsto_evalFinset_of_injective_naturalProjection hX hZ hfdd⟩

end RelativeCompactnessAndTheorem1

/-! ### Modulus of continuity and Billingsley's Theorem 7.5 (Definition 6 & Theorem 2) -/

section ModulusAndTheorem2

/-- **Definition 6 (, `Nohrouzianetal.tex:585-591`)**: for `0 ≤ δ`, the pathwise
modulus of continuity `f.modulusOfContinuity δ` on `C(Set.Icc (0 : ℝ) T, ℝ)` equals the supremum
`sup_{|z - z_0| ≤ δ} |f(z) - f(z_0)|`. -/
theorem modulusOfContinuity_Icc_eq_sSup {T : ℝ} (f : C(Set.Icc (0 : ℝ) T, ℝ))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    f.modulusOfContinuity δ =
      sSup ((fun p : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ |f p.1 - f p.2|) ''
        {p | |(p.1 : ℝ) - (p.2 : ℝ)| ≤ δ}) := by
  rw [ContinuousMap.modulusOfContinuity_def, max_eq_right hδ]
  simp only [Subtype.dist_eq, Real.dist_eq]

/-- On `[0, T]` (`0 ≤ T`), for every `0 ≤ δ`, the modulus of continuity `f.modulusOfContinuity δ`
is attained at a pair `z, z₀ ∈ [0, T]` with `|z - z₀| ≤ δ`. -/
theorem exists_abs_sub_eq_modulusOfContinuity_Icc {T : ℝ} (hT : 0 ≤ T)
    (f : C(Set.Icc (0 : ℝ) T, ℝ)) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ z z₀ : Set.Icc (0 : ℝ) T,
      |(z : ℝ) - (z₀ : ℝ)| ≤ δ ∧ |f z - f z₀| = f.modulusOfContinuity δ := by
  let : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, Set.left_mem_Icc.mpr hT⟩⟩
  obtain ⟨z, z₀, hdist, hEq⟩ := f.exists_dist_eq_modulusOfContinuity hδ
  rw [Subtype.dist_eq, Real.dist_eq] at hdist
  rw [Real.dist_eq] at hEq
  exact ⟨z, z₀, hdist, hEq⟩

/-- **Theorem 2 (, `Nohrouzianetal.tex:593-604`, Billingsley Theorem 7.5)**:
for `0 ≤ T`, if random functions `S_seq n : Ω n → C(Set.Icc (0 : ℝ) T, ℝ)` satisfy
`(C₁)` convergence of all finite-dimensional distributions along distinct tuples in `[0, T]` to
those of `S_lim` and `(C₂)` `lim_{δ ↓ 0} limsup_{n → ∞} P_n {g(S^n, δ) ≥ ε} = 0` for every `ε > 0`,
then `S_seq` converges in distribution to `S_lim` on `C(Set.Icc (0 : ℝ) T, ℝ)`. -/
theorem tendstoInDistribution_of_fdd_and_limsup_modulus
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} (hT : 0 ≤ T)
    {S_seq : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, ℝ)}
    {S_lim : Ω' → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hS : ∀ n, Measurable (S_seq n))
    (hS_lim : AEMeasurable S_lim P')
    (hC1 : ∀ (k : ℕ), 1 ≤ k → ∀ t : Fin k → Set.Icc (0 : ℝ) T, Function.Injective t →
      TendstoInDistribution (fun n ω ↦ naturalProjection t (S_seq n ω)) atTop
        (fun ω' ↦ naturalProjection t (S_lim ω')) P P')
    (hC2 : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun δ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦ (P n) {ω | ε ≤ (S_seq n ω).modulusOfContinuity δ}) atTop)
        (𝓝[>] 0) (𝓝 0)) :
    TendstoInDistribution S_seq atTop S_lim P P' := by
  let a₀ : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  have hTight : IsTightMeasureSet (Set.range fun n ↦ (P n).map (S_seq n)) := by
    rw [MeasureTheory.isTightMeasureSet_continuousMap_Icc_iff_eval_left_and_modulus hT]
    refine ⟨?_, ?_⟩
    · have h0_conv : TendstoInDistribution (fun n ω ↦ S_seq n ω a₀) atTop
          (fun ω' ↦ S_lim ω' a₀) P P' := by
        simpa [Function.comp_def, naturalProjection_apply] using
          (hC1 1 le_rfl (fun _ : Fin 1 ↦ a₀)
            (Function.injective_of_subsingleton _)).continuous_comp (continuous_apply (0 : Fin 1))
      have h0_tight := TauCeti.isTightMeasureSet_range_of_tendsto h0_conv.tendsto
      rw [← Set.range_comp]
      refine h0_tight.subset ?_
      rintro - ⟨n, rfl⟩
      refine ⟨n, ?_⟩
      change (P n).map (fun ω ↦ S_seq n ω a₀) =
        ((P n).map (S_seq n)).map (fun γ : C(Set.Icc (0 : ℝ) T, ℝ) ↦ γ a₀)
      exact (Measure.map_map (continuous_eval_const a₀).measurable (hS n)).symm
    · intro η hη ε hε
      have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
          Filter.limsup (fun n : ℕ ↦ (P n) {ω | η ≤ (S_seq n ω).modulusOfContinuity δ}) atTop <
            ε :=
        (hC2 η hη).eventually (Iio_mem_nhds hε)
      have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
      obtain ⟨δ₁, hlim_lt, hδ₁_pos⟩ := (hev.and self_mem_nhdsWithin).exists
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Filter.eventually_lt_of_limsup_lt hlim_lt ⟨⊤, .of_forall fun _ ↦ le_top⟩)
      let F_prob : Set (ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :=
        (fun n : ℕ ↦ processDistribution (P n) (hS n).aemeasurable) '' (Finset.range N : Set ℕ)
      have hF_comp : IsCompact (closure F_prob) := by
        have hfin : F_prob.Finite := (Finset.finite_toSet (Finset.range N)).image _
        rw [hfin.isCompact.isClosed.closure_eq]
        exact hfin.isCompact
      have hF_tight := MeasureTheory.isTightMeasureSet_of_isCompact_closure hF_comp
      obtain ⟨δ₂, hδ₂_pos, hδ₂_bound⟩ :=
        ((MeasureTheory.isTightMeasureSet_continuousMap_Icc_iff_eval_left_and_modulus hT).mp
          hF_tight).2 η hη ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
      rintro - ⟨n, rfl⟩
      dsimp only
      rcases lt_or_ge n N with hn_lt | hn_ge
      · have hmem : (P n).map (S_seq n) ∈
            {((μ : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ)) :
              Measure C(Set.Icc (0 : ℝ) T, ℝ)) | μ ∈ F_prob} :=
          ⟨processDistribution (P n) (hS n).aemeasurable,
            ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn_lt), rfl⟩, rfl⟩
        refine (measure_mono fun γ hγ ↦ ?_).trans (hδ₂_bound _ hmem)
        exact le_trans hγ (γ.modulusOfContinuity_mono (min_le_right δ₁ δ₂))
      · rw [Measure.map_apply (hS n)
          (isClosed_le continuous_const
            (ContinuousMap.continuous_modulusOfContinuity (min δ₁ δ₂))).measurableSet]
        refine (measure_mono fun ω hω ↦ ?_).trans (hN n hn_ge).le
        exact le_trans hω ((S_seq n ω).modulusOfContinuity_mono (min_le_left δ₁ δ₂))
  refine ⟨fun n ↦ (hS n).aemeasurable, hS_lim, ?_⟩
  change Tendsto (fun n ↦ processDistribution (P n) (hS n).aemeasurable) atTop
    (𝓝 (processDistribution P' hS_lim))
  exact ProbabilityMeasure.tendsto_continuousMap_iff_isTightMeasureSet_and_forall_finset.mpr
    ⟨hTight, tendsto_evalFinset_of_injective_naturalProjection
      (fun n ↦ (hS n).aemeasurable) hS_lim hC1⟩

end ModulusAndTheorem2

end Papers.arxiv_2204_10692
