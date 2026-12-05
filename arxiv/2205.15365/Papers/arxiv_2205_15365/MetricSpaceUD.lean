module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "Metrics on N and the
   distribution of sequences", arXiv:2205.15365, https://arxiv.org/abs/2205.15365. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Topology.Bases
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2205_15365.AsymptoticDensity
public import Papers.arxiv_2205_15365.Distribution

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Preliminaries: Uniform Distribution in Compact Metric Spaces and $P$-Continuity Sets

Formalization of Section 2.3 (lines 303–368) of Milan Paštéka,
*Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`), under standard
Lean axioms.

## Main declarations

- `IsUniformlyDistributedIn`: uniform distribution of a sequence `v : ℕ+ → M` with respect to a
  measure `P`.
- `weaklyRegular_of_metric_probabilityMeasure`: Point `\ref{regularmeasure}` (Point 6), weak
  regularity of Borel probability measures on metric spaces.
- `IsPContinuitySet`: Borel sets whose topological boundary has `P`-measure `0`.
- `isUniformlyDistributedIn_iff_forall_isPContinuitySet`: Theorem 2, characterization of uniform
  distribution in compact metric spaces via $P$-continuity sets.
- `isSetAlgebra_isPContinuitySet`: Point `\ref{pcontalgebra}` (Point 7), the $P$-continuity sets
  form an algebra of sets.
- `countable_not_isPContinuitySet_ball`, `exists_strictMono_tendsto_isPContinuitySet_ball`,
  `isTopologicalBasis_isPContinuitySet_ball`: Points `\ref{pcont}`–`\ref{openbase}` (Points 8–10),
  countable exceptional ball radii, monotone approximation by $P$-continuity balls, and the
  topological basis of $P$-continuity balls.

## Source correspondence

- `main.tex` (Section 2, lines 303–368):
  - Uniform distribution in compact metric spaces and `\ref{regularmeasure}`:
    `IsUniformlyDistributedIn`, `weaklyRegular_of_metric_probabilityMeasure`.
  - $P$-continuity sets, Theorem 2, and `\ref{pcontalgebra}`–`\ref{openbase}`:
    `IsPContinuitySet`, `isUniformlyDistributedIn_iff_forall_isPContinuitySet`,
    `isSetAlgebra_isPContinuitySet`, `countable_not_isPContinuitySet_ball`,
    `exists_strictMono_tendsto_isPContinuitySet_ball`,
    `isTopologicalBasis_isPContinuitySet_ball`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2205_15365

/-- A sequence `v : ℕ+ → M` is *uniformly distributed in `M`* with respect to a measure `P` if
`E_N(f(v)) → ∫ f dP` for every `f : C(M, ℝ)`. -/
def IsUniformlyDistributedIn {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (v : ℕ+ → M) (P : Measure M) : Prop :=
  ∀ f : C(M, ℝ), Tendsto (fun N ↦ cesaroAvg (fun n ↦ f (v n)) N) atTop (𝓝 (∫ x, f x ∂P))

/-- Point `\ref{regularmeasure}` (Point 6): Every Borel probability measure on a metric space is
weakly regular (outer regular, and inner regular with respect to closed sets on open sets). -/
theorem weaklyRegular_of_metric_probabilityMeasure {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P] : P.WeaklyRegular :=
  Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure P

/-- A Borel measurable subset `S` of `M` is a *set of $P$-continuity* if its topological boundary
carries zero measure: `P (frontier S) = 0`. -/
def IsPContinuitySet {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (P : Measure M) (S : Set M) : Prop :=
  MeasurableSet S ∧ P (frontier S) = 0

/-- Definitional unfolding of `IsPContinuitySet`. -/
lemma isPContinuitySet_def {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (P : Measure M) (S : Set M) :
    IsPContinuitySet P S ↔ MeasurableSet S ∧ P (frontier S) = 0 :=
  Iff.rfl

/-- Theorem 2: In a compact metric space `M` with Borel probability measure `P`, a sequence
`v : ℕ+ → M` is uniformly distributed in `(M, P)` if and only if for every $P$-continuity set
`S`, `v ⁻¹' S ∈ asymptoticDensitySystem` and `asymptoticDensity (v ⁻¹' S) = P.real S`. -/
theorem isUniformlyDistributedIn_iff_forall_isPContinuitySet {M : Type*} [MetricSpace M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
    (v : ℕ+ → M) :
    IsUniformlyDistributedIn v P ↔
      ∀ S, IsPContinuitySet P S →
        v ⁻¹' S ∈ asymptoticDensitySystem ∧ asymptoticDensity (v ⁻¹' S) = P.real S := by
  let Pprob : ProbabilityMeasure M := P.toProbabilityMeasure
  have h_emp_iff : IsUniformlyDistributedIn v P ↔ Tendsto (empProb v) atTop (𝓝 Pprob) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    constructor
    · intro h f
      have hf := h (f : C(M, ℝ))
      rw [tendsto_cesaroAvg_iff_succ] at hf
      have heq : ∀ n, ∫ x, (f : M → ℝ) x ∂(empProb v n : Measure M) =
          cesaroAvg (fun m ↦ f (v m)) (n + 1) := fun n ↦
        integral_empProb v n (f : C(M, ℝ))
      simp only [Pprob, Measure.coe_toProbabilityMeasure]
      simp_rw [heq]
      exact hf
    · intro h f
      have hf := h (ContinuousMap.equivBoundedOfCompact M ℝ f)
      simp only [Pprob, Measure.coe_toProbabilityMeasure] at hf
      have heq : ∀ n, ∫ x, (ContinuousMap.equivBoundedOfCompact M ℝ f) x
          ∂(empProb v n : Measure M) = cesaroAvg (fun m ↦ f (v m)) (n + 1) := fun n ↦
        integral_empProb v n f
      simp_rw [heq] at hf
      exact (tendsto_cesaroAvg_iff_succ _ _).mpr hf
  rw [h_emp_iff]
  constructor
  · intro hlim S ⟨hS_meas, hS_front⟩
    have hfront : Pprob (frontier S) = 0 := by
      change (P (frontier S)).toNNReal = 0; rw [hS_front, ENNReal.toNNReal_zero]
    have hprob := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hlim hfront
    have hreal : Tendsto (fun n ↦ (empProb v n : Measure M).real S) atTop (𝓝 (P.real S)) := by
      have ht := NNReal.tendsto_coe.mpr hprob
      have hL : (fun n ↦ ((empProb v n) S : ℝ)) =
          fun n ↦ (empProb v n : Measure M).real S := by
        ext n; exact (ProbabilityMeasure.measureReal_eq_coe_coeFn _ _).symm
      have hR : (Pprob S : ℝ) = P.real S :=
        (ProbabilityMeasure.measureReal_eq_coe_coeFn Pprob S).symm
      rwa [hL, hR] at ht
    simp_rw [empProb_apply_real v _ hS_meas] at hreal
    rw [← tendsto_cesaroAvg_iff_succ] at hreal
    exact mem_asymptoticDensitySystem_and_eq_of_tendsto hreal
  · intro h_pc
    let S : Set (Set M) := {A : Set M | IsPContinuitySet P A}
    have hS_pi : IsPiSystem S := by
      intro A hA B hB _
      refine ⟨hA.1.inter hB.1, ?_⟩
      refine measure_mono_null (frontier_inter_subset A B) ?_
      exact measure_union_null (measure_mono_null Set.inter_subset_left hA.2)
        (measure_mono_null Set.inter_subset_right hB.2)
    have hS_meas : ∀ A ∈ S, MeasurableSet A := fun _ hA ↦ hA.1
    have hS_nhds : ∀ (U : Set M), IsOpen U → ∀ x ∈ U, ∃ A ∈ S, A ∈ 𝓝 x ∧ A ⊆ U := by
      intro U hU x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      have hcount : ({r' ∈ Set.Icc 0 r | ¬ IsPContinuitySet P (Metric.ball x r')}).Countable := by
        have hmble : ∀ r' : ℝ, MeasurableSet (Metric.sphere x r') :=
          fun r' ↦ Metric.isClosed_sphere.measurableSet
        have hdisj :
            Pairwise fun r₁ r₂ : ℝ ↦ Disjoint (Metric.sphere x r₁) (Metric.sphere x r₂) := by
          intro r₁ r₂ hne
          rw [Set.disjoint_left]; intro y hy₁ hy₂
          exact hne (hy₁.symm.trans hy₂)
        have hc : {r' : ℝ | 0 < P (Metric.sphere x r')}.Countable :=
          Measure.countable_meas_pos_of_disjoint_iUnion hmble hdisj
        refine hc.mono fun r' ⟨_, hr'⟩ ↦ ?_
        have hpos : P (frontier (Metric.ball x r')) ≠ 0 :=
          fun hz ↦ hr' ⟨Metric.isOpen_ball.measurableSet, hz⟩
        exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos)
          (measure_mono Metric.frontier_ball_subset_sphere)
      have hdiff := measure_sdiff_null (s := Set.Ioo (0 : ℝ) r)
        (Set.Countable.measure_zero hcount volume)
      have hlen : 0 < volume (Set.Ioo (0 : ℝ) r) := by
        rw [Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_pos.mpr hr
      rw [← hdiff] at hlen
      obtain ⟨r', hr'_mem, hr'_not⟩ := nonempty_of_measure_ne_zero hlen.ne'
      have hr'_pc : IsPContinuitySet P (Metric.ball x r') := by
        by_contra hnot
        exact hr'_not ⟨⟨hr'_mem.1.le, hr'_mem.2.le⟩, hnot⟩
      exact ⟨Metric.ball x r', hr'_pc, Metric.ball_mem_nhds x hr'_mem.1,
        (Metric.ball_subset_ball hr'_mem.2.le).trans hball⟩
    refine IsPiSystem.tendsto_probabilityMeasure_of_tendsto_of_mem hS_pi hS_meas hS_nhds ?_
    intro A hA
    have ht := tendsto_cesaroAvg_of_mem_asymptoticDensitySystem (h_pc A hA).1
    rw [(h_pc A hA).2, tendsto_cesaroAvg_iff_succ] at ht
    have hPA : (Pprob A : ℝ) = P.real A :=
      (ProbabilityMeasure.measureReal_eq_coe_coeFn Pprob A).symm
    rw [← NNReal.tendsto_coe, hPA]
    refine ht.congr' (Eventually.of_forall fun n ↦ ?_)
    have he := empProb_apply_real v n hA.1
    change cesaroAvg ((v ⁻¹' A).indicator (fun _ ↦ (1 : ℝ))) (n + 1) = ((empProb v n) A : ℝ)
    have he' : ((empProb v n) A : ℝ) = (empProb v n : Measure M).real A :=
      (ProbabilityMeasure.measureReal_eq_coe_coeFn _ _).symm
    rw [he', he]

/-- Point `\ref{pcontalgebra}` (Point 7): The collection of all $P$-continuity sets forms an
algebra of sets. -/
theorem isSetAlgebra_isPContinuitySet {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (P : Measure M) : IsSetAlgebra {S : Set M | IsPContinuitySet P S} where
  empty_mem := ⟨MeasurableSet.empty, by simp [frontier_empty]⟩
  compl_mem := fun _ ⟨hS_meas, hS_front⟩ ↦ ⟨hS_meas.compl, by rwa [frontier_compl]⟩
  union_mem := fun _ _ ⟨h1_meas, h1_front⟩ ⟨h2_meas, h2_front⟩ ↦
    ⟨h1_meas.union h2_meas, measure_mono_null (frontier_union_subset _ _)
      (measure_union_null (measure_mono_null Set.inter_subset_left h1_front)
        (measure_mono_null Set.inter_subset_right h2_front))⟩

/-- Point `\ref{pcont}` (Point 8): For any `α : M` and `r > 0`, the set of radii
`r' ∈ [0, r]` for which `Metric.ball α r'` is not a $P$-continuity set is countable. -/
theorem countable_not_isPContinuitySet_ball {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P] (α : M) (r : ℝ) :
    ({r' ∈ Set.Icc 0 r | ¬ IsPContinuitySet P (Metric.ball α r')}).Countable := by
  have hmble : ∀ r' : ℝ, MeasurableSet (Metric.sphere α r') :=
    fun r' ↦ Metric.isClosed_sphere.measurableSet
  have hdisj : Pairwise fun r₁ r₂ : ℝ ↦ Disjoint (Metric.sphere α r₁) (Metric.sphere α r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]; intro x hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hcount : {r' : ℝ | 0 < P (Metric.sphere α r')}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion hmble hdisj
  refine hcount.mono fun r' ⟨_, hr'⟩ ↦ ?_
  have hopen : MeasurableSet (Metric.ball α r') := Metric.isOpen_ball.measurableSet
  have hpos : P (frontier (Metric.ball α r')) ≠ 0 := fun hz ↦ hr' ⟨hopen, hz⟩
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono Metric.frontier_ball_subset_sphere)

/-- Point `\ref{unionofpc}` (Point 9): For every `α : M` and `r > 0`, there is a strictly
increasing sequence `u n ∈ (0, r)` converging to `r` such that every `Metric.ball α (u n)` is
a $P$-continuity set. -/
theorem exists_strictMono_tendsto_isPContinuitySet_ball {M : Type*} [MetricSpace M]
    [MeasurableSpace M] [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P]
    (α : M) {r : ℝ} (hr : 0 < r) :
    ∃ u : ℕ → ℝ, StrictMono u ∧ (∀ n, 0 < u n ∧ u n < r) ∧ Tendsto u atTop (𝓝 r) ∧
      ∀ n, IsPContinuitySet P (Metric.ball α (u n)) := by
  have hexists : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ r →
      ∃ r' ∈ Set.Ioo a b, IsPContinuitySet P (Metric.ball α r') := by
    intro a b ha hab hbr
    have hcount := countable_not_isPContinuitySet_ball P α r
    have hdiff := measure_sdiff_null (s := Set.Ioo a b) (Set.Countable.measure_zero hcount volume)
    have hlen : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    rw [← hdiff] at hlen
    obtain ⟨r', hr'_mem, hr'_not⟩ := nonempty_of_measure_ne_zero hlen.ne'
    refine ⟨r', hr'_mem, ?_⟩
    by_contra hnot
    exact hr'_not ⟨⟨ha.trans hr'_mem.1.le, hr'_mem.2.le.trans hbr⟩, hnot⟩
  have hstep : ∀ (x : ℝ), 0 ≤ x → x < r → ∀ n : ℕ,
      ∃ y : ℝ, x < y ∧ y < r ∧ r - r / ((n : ℝ) + 2) < y ∧
        IsPContinuitySet P (Metric.ball α y) := by
    intro x hx hxr n
    let a := max x (r - r / ((n : ℝ) + 2))
    have ha0 : 0 ≤ a := le_max_of_le_left hx
    have har : a < r := max_lt hxr (sub_lt_self r (by positivity))
    obtain ⟨y, ⟨hay, hyr⟩, hy_pc⟩ := hexists ha0 har le_rfl
    exact ⟨y, (le_max_left _ _).trans_lt hay, hyr, (le_max_right _ _).trans_lt hay, hy_pc⟩
  let next : {x : ℝ // 0 < x ∧ x < r ∧ IsPContinuitySet P (Metric.ball α x)} → ℕ →
      {x : ℝ // 0 < x ∧ x < r ∧ IsPContinuitySet P (Metric.ball α x)} := fun p n ↦
    let w := hstep p.1 p.2.1.le p.2.2.1 n
    ⟨w.choose, p.2.1.trans w.choose_spec.1, w.choose_spec.2.1, w.choose_spec.2.2.2⟩
  obtain ⟨r₀, ⟨h0r₀, hr₀r⟩, hr₀_pc⟩ := hexists (le_refl 0) hr le_rfl
  let seq : ℕ → {x : ℝ // 0 < x ∧ x < r ∧ IsPContinuitySet P (Metric.ball α x)} :=
    Nat.rec ⟨r₀, h0r₀, hr₀r, hr₀_pc⟩ fun n p ↦ next p n
  refine ⟨fun n ↦ (seq n).1, ?_, fun n ↦ ⟨(seq n).2.1, (seq n).2.2.1⟩, ?_,
    fun n ↦ (seq n).2.2.2⟩
  · refine strictMono_nat_of_lt_succ fun n ↦ ?_
    exact ((hstep (seq n).1 (seq n).2.1.le (seq n).2.2.1 n).choose_spec).1
  · have hlow : ∀ n : ℕ, r - r / ((n : ℝ) + 1) ≤ (seq n).1 := by
      intro n
      cases n with
      | zero =>
        simp only [CharP.cast_eq_zero, zero_add, div_one, sub_self]
        exact (seq 0).2.1.le
      | succ n =>
        have hs := ((hstep (seq n).1 (seq n).2.1.le (seq n).2.2.1 n).choose_spec).2.2.1
        have heq : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
        rw [heq]
        exact hs.le
    have ht_low : Tendsto (fun n : ℕ ↦ r - r / ((n : ℝ) + 1)) atTop (𝓝 r) := by
      have hdiv : Tendsto (fun n : ℕ ↦ r / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht_low tendsto_const_nhds
      hlow (fun n ↦ (seq n).2.2.1.le)

/-- Point `\ref{openbase}` (Point 10): The open balls that are $P$-continuity sets form a
topological basis for `M`. -/
theorem isTopologicalBasis_isPContinuitySet_ball {M : Type*} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] (P : Measure M) [IsProbabilityMeasure P] :
    TopologicalSpace.IsTopologicalBasis
      {U : Set M | ∃ α : M, ∃ r > 0, U = Metric.ball α r ∧ IsPContinuitySet P U} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨α, r, _, rfl, _⟩; exact Metric.isOpen_ball
  · intro x U hxU hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨u, _, hu_bnd, _, hu_pc⟩ := exists_strictMono_tendsto_isPContinuitySet_ball P x hr
    refine ⟨Metric.ball x (u 0), ⟨x, u 0, (hu_bnd 0).1, rfl, hu_pc 0⟩,
      Metric.mem_ball_self (hu_bnd 0).1, ?_⟩
    exact (Metric.ball_subset_ball (hu_bnd 0).2.le).trans hball

end Papers.arxiv_2205_15365
