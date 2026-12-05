module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
   formalization) from: Parikshit Gopalan, Nina Narodytska, Omer Reingold,
   Vatsal Sharan, and Udi Wieder, "KL Divergence Estimation with Multi-group
   Attribution", arXiv:2202.13576 (v1), https://arxiv.org/abs/2202.13576.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Papers.arxiv_2202_13576.Attribution
public import Papers.arxiv_2202_13576.Examples
public import Papers.arxiv_2202_13576.Impossibility
public import Papers.arxiv_2202_13576.MultiaccuracyGap

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs concrete, non-degenerate finite-domain probability distributions,
overlapping sub-population families, and multi-cell partitions on `Bool × Bool`, `Fin 12`, and
`Fin 10` to verify that every attribution predicate, multicalibration predicate, and main
theorem hypothesis bundle in the formalization of *"KL Divergence Estimation with Multi-group
Attribution"* (`arXiv:2202.13576v1`) is jointly consistent and inhabited by nontrivial instances
with pairwise distinct distributions `P ≠ R`, `Q ≠ P`, and `Q ≠ R`:

1. **Ideal vs. exact multi-group attribution**: `nonVacuity_ideal_attribution`
   and `nonVacuity_exact_attribution` construct pairwise distinct probability
   measures `P, R, Q` on `Bool × Bool` satisfying `IsIdealMultiGroupAttribution`
   (`\label{def:id-attr}`) and `IsMultiGroupAttribution` (`\label{def:attr}`) together with the
   exact sandwiching inequality (`\eqref{eq:our-sandwich}`).
2. **Multicalibrated partitions, `(R, S)`-reweighting, and approximate attribution**:
   `nonVacuity_approx_attribution_and_sandwich` constructs a `2`-cell partition
   `S` on `Bool × Bool` and a `3`-set overlapping family `Cset` that is `(1/6)`-pointwise
   multicalibrated and `(1/8)`-approximately multicalibrated (`\label{def:mcab}`), and applies
   `isApproxMultiGroupAttribution_partitionReweighting` (`\label{thm:att-mcab}`) and
   `condLogWeightExpectation_sandwich` (`\label{cor:sandwich}`) to obtain nontrivial
   `(1/8, (1/4) * log (3/2))` multi-group attribution with `P ≠ R`, `Q ≠ P`, `Q ≠ R`.
3. **Primal–dual Gibbs minimizer, sample complexity bound, and disjoint mixtures**:
   `Papers.arxiv_2202_13576.nonVacuity_gibbs_duality_and_testing` instantiates
   `exists_gibbs_primal_dual_minimizer` (`\label{lem:equiv}`) on `Bool × Bool` with `a = 1/4`,
   `kl_testing_sample_lower_bound` (`\label{lem:impossibility}`) on `Fin 12` with `t = 3`, and
   `digitParityKL_eq_binaryKLReal` (`experiments.tex`, line 145) at bias `δ = 9/10`.

## Main declarations

* `Papers.arxiv_2202_13576.nonVacuity_ideal_attribution`
* `Papers.arxiv_2202_13576.nonVacuity_exact_attribution`
* `Papers.arxiv_2202_13576.nonVacuity_approx_attribution_and_sandwich`
* `Papers.arxiv_2202_13576.holder_outer_abs_counterexample`
* `Papers.arxiv_2202_13576.nonVacuity_gibbs_duality_and_testing`

## Source correspondence

* Consistency and non-degeneracy checks for `\label{def:id-attr}`, `\label{def:attr}`,
  `\label{def:ab-attr}`, `\label{def:mcab}`, `\label{thm:att-mcab}`, `\label{cor:sandwich}`,
  `\eqref{eq:our-sandwich}`, `\label{lem:equiv}`, `\label{lem:impossibility}`, and
  `experiments.tex` line 145 (`arXiv:2202.13576v1`), plus counterexample for
  `multicalibration.tex` line 65 (`\label{lem:pyth}`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Function InformationTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2202_13576

section NonVacuityWitnesses

/-- Uniform probability weights `(1/4, 1/4, 1/4, 1/4)` on `Bool × Bool`. -/
noncomputable def twoBitUniformDistWeight : Bool × Bool → ℝ
  | _ => 1 / 4

/-- Skewed target probability weights `(1/8, 1/8, 1/4, 1/2)` on `Bool × Bool`. -/
noncomputable def skewWeight : Bool × Bool → ℝ
  | (false, false) => 1 / 8
  | (false, true) => 1 / 8
  | (true, false) => 1 / 4
  | (true, true) => 1 / 2

/-- Swapped-conditional model weights `(1/8, 1/8, 1/2, 1/4)` on `Bool × Bool` for ideal
multi-group attribution (`Q ≠ R`, `Q ≠ P`, `Q|_C ≠ R|_C` on `{x | x.1 = true}`, yet
`KL(Q|_C ‖ P|_C) = KL(R|_C ‖ P|_C)`). -/
noncomputable def swappedSkewWeight : Bool × Bool → ℝ
  | (false, false) => 1 / 8
  | (false, true) => 1 / 8
  | (true, false) => 1 / 2
  | (true, true) => 1 / 4

/-- Partition-reweighted model weights `(1/8, 1/8, 3/8, 3/8)` on `Bool × Bool` for exact
multi-group attribution (`KL(R|_C ‖ Q|_C) + KL(Q|_C ‖ P|_C) = KL(R|_C ‖ P|_C)`). -/
noncomputable def reweightedSkewWeight : Bool × Bool → ℝ
  | (false, false) => 1 / 8
  | (false, true) => 1 / 8
  | (true, false) => 3 / 8
  | (true, true) => 3 / 8

/-- Uniform reference probability measure `P` on `Bool × Bool`. -/
noncomputable def twoBitUniformDist : Measure (Bool × Bool) :=
  weightedMeasure twoBitUniformDistWeight

/-- Skewed target probability measure `R` on `Bool × Bool`. -/
noncomputable def skewTarget : Measure (Bool × Bool) :=
  weightedMeasure skewWeight

/-- Ideal-attribution model probability measure `Q` on `Bool × Bool`. -/
noncomputable def swappedSkewModel : Measure (Bool × Bool) :=
  weightedMeasure swappedSkewWeight

/-- Exact-attribution model probability measure `Q` on `Bool × Bool`. -/
noncomputable def reweightedSkewModel : Measure (Bool × Bool) :=
  weightedMeasure reweightedSkewWeight

/-- First-coordinate two-cell partition of `Bool × Bool`. -/
noncomputable def firstBitPartition : Bool → Set (Bool × Bool)
  | false => {x | x.1 = false}
  | true => {x | x.1 = true}

private lemma twoBitUniformDistWeight_pos (x : Bool × Bool) : 0 < twoBitUniformDistWeight x := by
  fin_cases x <;> norm_num [twoBitUniformDistWeight]

private lemma skewWeight_pos (x : Bool × Bool) : 0 < skewWeight x := by
  fin_cases x <;> norm_num [skewWeight]

private lemma swappedSkewWeight_pos (x : Bool × Bool) : 0 < swappedSkewWeight x := by
  fin_cases x <;> norm_num [swappedSkewWeight]

private lemma reweightedSkewWeight_pos (x : Bool × Bool) : 0 < reweightedSkewWeight x := by
  fin_cases x <;> norm_num [reweightedSkewWeight]

/-- `twoBitUniformDist` is a probability measure. -/
instance isProbabilityMeasure_twoBitUniformDist : IsProbabilityMeasure twoBitUniformDist :=
  isProbabilityMeasure_weightedMeasure twoBitUniformDistWeight
    (fun x ↦ (twoBitUniformDistWeight_pos x).le) (by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num [twoBitUniformDistWeight])

/-- `skewTarget` is a probability measure. -/
instance isProbabilityMeasure_skewTarget : IsProbabilityMeasure skewTarget :=
  isProbabilityMeasure_weightedMeasure skewWeight (fun x ↦ (skewWeight_pos x).le) (by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [skewWeight])

/-- `swappedSkewModel` is a probability measure. -/
instance isProbabilityMeasure_swappedSkewModel : IsProbabilityMeasure swappedSkewModel :=
  isProbabilityMeasure_weightedMeasure swappedSkewWeight (fun x ↦ (swappedSkewWeight_pos x).le) (by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num [swappedSkewWeight])

/-- `reweightedSkewModel` is a probability measure. -/
instance isProbabilityMeasure_reweightedSkewModel :
    IsProbabilityMeasure reweightedSkewModel :=
  isProbabilityMeasure_weightedMeasure reweightedSkewWeight
    (fun x ↦ (reweightedSkewWeight_pos x).le) (by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num [reweightedSkewWeight])

private lemma twoBitUniformDist_real_singleton (x : Bool × Bool) :
    twoBitUniformDist.real {x} = 1 / 4 := by
  rw [twoBitUniformDist,
    weightedMeasure_real_singleton twoBitUniformDistWeight (twoBitUniformDistWeight_pos x).le]
  fin_cases x <;> norm_num [twoBitUniformDistWeight]

private lemma skewTarget_real_singleton (x : Bool × Bool) :
    skewTarget.real {x} = skewWeight x :=
  weightedMeasure_real_singleton skewWeight (skewWeight_pos x).le

private lemma swappedSkewModel_real_singleton (x : Bool × Bool) :
    swappedSkewModel.real {x} = swappedSkewWeight x :=
  weightedMeasure_real_singleton swappedSkewWeight (swappedSkewWeight_pos x).le

private lemma reweightedSkewModel_real_singleton (x : Bool × Bool) :
    reweightedSkewModel.real {x} = reweightedSkewWeight x :=
  weightedMeasure_real_singleton reweightedSkewWeight (reweightedSkewWeight_pos x).le

private lemma weightedMeasure_real_set_twoBit {w : Bool × Bool → ℝ} (hw : ∀ x, 0 ≤ w x)
    (s : Set (Bool × Bool)) :
    (weightedMeasure w).real s = ∑ x ∈ s.toFinite.toFinset, w x := by
  have hunion : (⋃ x ∈ s.toFinite.toFinset, ({x} : Set (Bool × Bool))) = s := by ext x; simp
  conv_lhs => rw [← hunion]
  rw [measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x)
    (fun x _ ↦ by rw [weightedMeasure_singleton]; exact ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun x _ ↦ weightedMeasure_real_singleton w (hw x)

private lemma measureReal_pair_union (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ]
    {a b : Bool × Bool} (hab : a ≠ b) :
    μ.real ({a} ∪ {b}) = μ.real {a} + μ.real {b} :=
  measureReal_union (Set.disjoint_singleton.mpr hab) (measurableSet_singleton b)
    (measure_ne_top μ {a}) (measure_ne_top μ {b})

private lemma cond_real_singleton_of_mem_twoBit (μ : Measure (Bool × Bool))
    {S : Set (Bool × Bool)} {x : Bool × Bool} (hx : x ∈ S) :
    (μ[|S]).real {x} = μ.real {x} / μ.real S := by
  simp only [Measure.real, cond_apply S.toFinite.measurableSet,
    Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hx), ENNReal.toReal_mul,
    ENNReal.toReal_inv, div_eq_inv_mul]

private lemma cond_real_singleton_of_notMem_twoBit (μ : Measure (Bool × Bool))
    {S : Set (Bool × Bool)} {x : Bool × Bool} (hx : x ∉ S) :
    (μ[|S]).real {x} = 0 := by
  have hinter : S ∩ {x} = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ hx (hy.2 ▸ hy.1)
  simp [Measure.real, cond_apply S.toFinite.measurableSet, hinter]

private lemma cond_real_self_eq_one {β : Type*} [MeasurableSpace β] (μ : Measure β)
    [IsFiniteMeasure μ] {S : Set β} (hSm : MeasurableSet S) (hS : μ S ≠ 0) :
    (μ[|S]).real S = 1 := by
  simp [Measure.real, cond_apply hSm, ENNReal.inv_mul_cancel hS (measure_ne_top μ S)]

private lemma measure_eq_of_singleton_real {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x : β, μ.real {x} = ν.real {x}) : μ = ν := by
  ext s _
  have hunion : (⋃ x ∈ s.toFinite.toFinset, ({x} : Set β)) = s := by ext x; simp
  rw [← hunion, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
    (fun x _ ↦ measurableSet_singleton x),
    measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hx := congrArg ENNReal.ofReal (h x)
  rwa [Measure.real, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ {x}),
    ENNReal.ofReal_toReal (measure_ne_top ν {x})] at hx

private lemma isPartition_firstBitPartition : IsPartition firstBitPartition := by
  rw [isPartition_iff]
  refine ⟨?_, ?_⟩
  · intro b₁ b₂ hne
    change Disjoint (firstBitPartition b₁) (firstBitPartition b₂)
    rw [Set.disjoint_left]
    intro x hx1 hx2
    cases b₁ <;> cases b₂
    · exact hne rfl
    · simp only [firstBitPartition, Set.mem_ofPred_eq] at hx1 hx2
      rw [hx1] at hx2
      exact absurd hx2 (by decide)
    · simp only [firstBitPartition, Set.mem_ofPred_eq] at hx1 hx2
      rw [hx1] at hx2
      exact absurd hx2 (by decide)
    · exact hne rfl
  · ext ⟨a, b⟩
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨a, by cases a <;> simp [firstBitPartition]⟩

private lemma reweightedSkewModel_eq_partitionReweighting :
    reweightedSkewModel =
      partitionReweighting firstBitPartition skewTarget twoBitUniformDist := by
  have hP_ne : ∀ x : Bool × Bool, twoBitUniformDist {x} ≠ 0 := fun x h0 ↦ by
    have hr := twoBitUniformDist_real_singleton x
    simp [Measure.real, h0] at hr
  have : IsProbabilityMeasure
      (partitionReweighting firstBitPartition skewTarget twoBitUniformDist) :=
    isProbabilityMeasure_partitionReweighting firstBitPartition isPartition_firstBitPartition
      skewTarget twoBitUniformDist hP_ne
  refine measure_eq_of_singleton_real _ _ fun x ↦ ?_
  have hS0 : skewTarget.real (firstBitPartition false) = 1 / 4 := by
    rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le)]
    have hset : (firstBitPartition false).toFinite.toFinset =
        {(false, false), (false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
    rw [hset, Finset.sum_pair (by decide)]
    norm_num [skewWeight]
  have hS1 : skewTarget.real (firstBitPartition true) = 3 / 4 := by
    rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le)]
    have hset : (firstBitPartition true).toFinite.toFinset =
        {(true, false), (true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
    rw [hset, Finset.sum_pair (by decide)]
    norm_num [skewWeight]
  have hP0 : twoBitUniformDist.real (firstBitPartition false) = 1 / 2 := by
    have hunion : firstBitPartition false =
        ({(false, false)} : Set (Bool × Bool)) ∪ {(false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
    rw [hunion, measureReal_pair_union _ (by decide),
      twoBitUniformDist_real_singleton, twoBitUniformDist_real_singleton]
    norm_num
  have hP1 : twoBitUniformDist.real (firstBitPartition true) = 1 / 2 := by
    have hunion : firstBitPartition true =
        ({(true, false)} : Set (Bool × Bool)) ∪ {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
    rw [hunion, measureReal_pair_union _ (by decide),
      twoBitUniformDist_real_singleton, twoBitUniformDist_real_singleton]
    norm_num
  rcases x with ⟨a, b⟩
  cases a
  · have hx : ((false, b) : Bool × Bool) ∈ firstBitPartition false := rfl
    rw [partitionReweighting_real_singleton firstBitPartition isPartition_firstBitPartition
        skewTarget twoBitUniformDist hx,
      hS0, hP0, twoBitUniformDist_real_singleton, reweightedSkewModel_real_singleton]
    cases b <;> norm_num [reweightedSkewWeight]
  · have hx : ((true, b) : Bool × Bool) ∈ firstBitPartition true := rfl
    rw [partitionReweighting_real_singleton firstBitPartition isPartition_firstBitPartition
        skewTarget twoBitUniformDist hx,
      hS1, hP1, twoBitUniformDist_real_singleton, reweightedSkewModel_real_singleton]
    cases b <;> norm_num [reweightedSkewWeight]

/-- **Non-vacuity of ideal multi-group attribution (`\label{def:id-attr}`)**:
on `Bool × Bool`, the probability measures `twoBitUniformDist`, `skewTarget`, and
`swappedSkewModel` are pairwise distinct and satisfy `IsIdealMultiGroupAttribution` for the
first-coordinate sub-population family `{{x | x.1 = false}, {x | x.1 = true}}`. -/
theorem nonVacuity_ideal_attribution :
    twoBitUniformDist ≠ skewTarget ∧
    skewTarget ≠ swappedSkewModel ∧
    swappedSkewModel ≠ twoBitUniformDist ∧
    IsIdealMultiGroupAttribution twoBitUniformDist skewTarget swappedSkewModel
      {{x : Bool × Bool | x.1 = false}, {x : Bool × Bool | x.1 = true}} := by
  have hne1 : twoBitUniformDist ≠ skewTarget := by
    intro h
    have h0 := congrArg (fun μ ↦ μ.real {(false, false)}) h
    rw [twoBitUniformDist_real_singleton, skewTarget_real_singleton] at h0
    norm_num [skewWeight] at h0
  have hne2 : skewTarget ≠ swappedSkewModel := by
    intro h
    have h0 := congrArg (fun μ ↦ μ.real {(true, false)}) h
    rw [skewTarget_real_singleton, swappedSkewModel_real_singleton] at h0
    norm_num [skewWeight, swappedSkewWeight] at h0
  have hne3 : swappedSkewModel ≠ twoBitUniformDist := by
    intro h
    have h0 := congrArg (fun μ ↦ μ.real {(false, false)}) h
    rw [swappedSkewModel_real_singleton, twoBitUniformDist_real_singleton] at h0
    norm_num [swappedSkewWeight] at h0
  refine ⟨hne1, hne2, hne3, ?_⟩
  rw [isIdealMultiGroupAttribution_iff]
  intro C hC
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC
  rcases hC with rfl | rfl
  · set C₀ : Set (Bool × Bool) := {x | x.1 = false}
    have hC₀_set : C₀.toFinite.toFinset = {(false, false), (false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [C₀]
    have hR : skewTarget.real C₀ = 1 / 4 := by
      rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le), hC₀_set,
        Finset.sum_pair (by decide)]
      norm_num [skewWeight]
    have hQ : swappedSkewModel.real C₀ = 1 / 4 := by
      rw [swappedSkewModel,
        weightedMeasure_real_set_twoBit (fun y ↦ (swappedSkewWeight_pos y).le),
        hC₀_set, Finset.sum_pair (by decide)]
      norm_num [swappedSkewWeight]
    have hR_ne : skewTarget C₀ ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hR; norm_num at hR
    have hQ_ne : swappedSkewModel C₀ ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hQ; norm_num at hQ
    have : IsProbabilityMeasure (skewTarget[|C₀]) := cond_isProbabilityMeasure hR_ne
    have : IsProbabilityMeasure (swappedSkewModel[|C₀]) := cond_isProbabilityMeasure hQ_ne
    have hQR_cond : swappedSkewModel[|C₀] = skewTarget[|C₀] := by
      refine measure_eq_of_singleton_real _ _ fun x ↦ ?_
      rcases x with ⟨a, b⟩
      cases a
      · have hx : ((false, b) : Bool × Bool) ∈ C₀ := rfl
        rw [cond_real_singleton_of_mem_twoBit _ hx, cond_real_singleton_of_mem_twoBit _ hx,
          hQ, hR, swappedSkewModel_real_singleton, skewTarget_real_singleton]
        cases b <;> simp [swappedSkewWeight, skewWeight]
      · have hx : ((true, b) : Bool × Bool) ∉ C₀ := by simp [C₀]
        rw [cond_real_singleton_of_notMem_twoBit _ hx,
          cond_real_singleton_of_notMem_twoBit _ hx]
    exact ⟨hQ.trans hR.symm, by rw [hQR_cond]⟩
  · set C₁ : Set (Bool × Bool) := {x | x.1 = true}
    have hC₁_set : C₁.toFinite.toFinset = {(true, false), (true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [C₁]
    have hR : skewTarget.real C₁ = 3 / 4 := by
      rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le), hC₁_set,
        Finset.sum_pair (by decide)]
      norm_num [skewWeight]
    have hQ : swappedSkewModel.real C₁ = 3 / 4 := by
      rw [swappedSkewModel,
        weightedMeasure_real_set_twoBit (fun y ↦ (swappedSkewWeight_pos y).le),
        hC₁_set, Finset.sum_pair (by decide)]
      norm_num [swappedSkewWeight]
    have hP : twoBitUniformDist.real C₁ = 1 / 2 := by
      have hunion : C₁ = ({(true, false)} : Set (Bool × Bool)) ∪ {(true, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [C₁]
      rw [hunion, measureReal_pair_union _ (by decide),
        twoBitUniformDist_real_singleton, twoBitUniformDist_real_singleton]
      norm_num
    have hR_ne : skewTarget C₁ ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hR; norm_num at hR
    have hQ_ne : swappedSkewModel C₁ ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hQ; norm_num at hQ
    have hP_ne : twoBitUniformDist C₁ ≠ 0 := fun h0 ↦ by
      rw [Measure.real, h0, ENNReal.toReal_zero] at hP; norm_num at hP
    have : IsProbabilityMeasure (skewTarget[|C₁]) := cond_isProbabilityMeasure hR_ne
    have : IsProbabilityMeasure (swappedSkewModel[|C₁]) := cond_isProbabilityMeasure hQ_ne
    have : IsProbabilityMeasure (twoBitUniformDist[|C₁]) := cond_isProbabilityMeasure hP_ne
    let flip : (Bool × Bool) ≃ᵐ (Bool × Bool) :=
      { toFun := fun p ↦ (p.1, !p.2)
        invFun := fun p ↦ (p.1, !p.2)
        left_inv := fun ⟨a, b⟩ ↦ by cases b <;> rfl
        right_inv := fun ⟨a, b⟩ ↦ by cases b <;> rfl
        measurable_toFun := measurable_of_finite _
        measurable_invFun := measurable_of_finite _ }
    have hmapQ : (swappedSkewModel[|C₁]).map flip = skewTarget[|C₁] := by
      refine measure_eq_of_singleton_real _ _ fun x ↦ ?_
      rw [Measure.real, Measure.map_apply flip.measurable (measurableSet_singleton x),
        ← Measure.real]
      have hpre : flip ⁻¹' {x} = {flip x} := by
        ext ⟨a, b⟩; rcases x with ⟨c, d⟩; cases b <;> cases d <;> simp [flip]
      rw [hpre]
      rcases x with ⟨c, d⟩
      cases c
      · have hx1 : flip (false, d) ∉ C₁ := by simp [C₁, flip]
        have hx2 : ((false, d) : Bool × Bool) ∉ C₁ := by simp [C₁]
        rw [cond_real_singleton_of_notMem_twoBit _ hx1,
          cond_real_singleton_of_notMem_twoBit _ hx2]
      · have hx1 : flip (true, d) ∈ C₁ := by simp [C₁, flip]
        have hx2 : ((true, d) : Bool × Bool) ∈ C₁ := rfl
        rw [cond_real_singleton_of_mem_twoBit _ hx1, cond_real_singleton_of_mem_twoBit _ hx2,
          hQ, hR, swappedSkewModel_real_singleton, skewTarget_real_singleton]
        cases d <;> simp [flip, swappedSkewWeight, skewWeight]
    have hmapP : (twoBitUniformDist[|C₁]).map flip = twoBitUniformDist[|C₁] := by
      refine measure_eq_of_singleton_real _ _ fun x ↦ ?_
      rw [Measure.real, Measure.map_apply flip.measurable (measurableSet_singleton x),
        ← Measure.real]
      have hpre : flip ⁻¹' {x} = {flip x} := by
        ext ⟨a, b⟩; rcases x with ⟨c, d⟩; cases b <;> cases d <;> simp [flip]
      rw [hpre]
      rcases x with ⟨c, d⟩
      cases c
      · have hx1 : flip (false, d) ∉ C₁ := by simp [C₁, flip]
        have hx2 : ((false, d) : Bool × Bool) ∉ C₁ := by simp [C₁]
        rw [cond_real_singleton_of_notMem_twoBit _ hx1,
          cond_real_singleton_of_notMem_twoBit _ hx2]
      · have hx1 : flip (true, d) ∈ C₁ := by simp [C₁, flip]
        have hx2 : ((true, d) : Bool × Bool) ∈ C₁ := rfl
        rw [cond_real_singleton_of_mem_twoBit _ hx1, cond_real_singleton_of_mem_twoBit _ hx2,
          hP, twoBitUniformDist_real_singleton, twoBitUniformDist_real_singleton]
    have hflip_invol : (flip : (Bool × Bool) → Bool × Bool) ∘ flip = id := by
      ext ⟨a, b⟩ <;> cases b <;> rfl
    have hle1 : klDiv (skewTarget[|C₁]) (twoBitUniformDist[|C₁]) ≤
        klDiv (swappedSkewModel[|C₁]) (twoBitUniformDist[|C₁]) := by
      have h := klDiv_map_le (swappedSkewModel[|C₁]) (twoBitUniformDist[|C₁]) flip.measurable
      rwa [hmapQ, hmapP] at h
    have hle2 : klDiv (swappedSkewModel[|C₁]) (twoBitUniformDist[|C₁]) ≤
        klDiv (skewTarget[|C₁]) (twoBitUniformDist[|C₁]) := by
      have hbackQ : (skewTarget[|C₁]).map flip = swappedSkewModel[|C₁] := by
        calc (skewTarget[|C₁]).map flip
            = ((swappedSkewModel[|C₁]).map flip).map flip := by rw [hmapQ]
          _ = (swappedSkewModel[|C₁]).map (flip ∘ flip) :=
              Measure.map_map flip.measurable flip.measurable
          _ = swappedSkewModel[|C₁] := by rw [hflip_invol, Measure.map_id]
      have h := klDiv_map_le (skewTarget[|C₁]) (twoBitUniformDist[|C₁]) flip.measurable
      rwa [hbackQ, hmapP] at h
    exact ⟨hQ.trans hR.symm, le_antisymm hle2 hle1⟩

/-- **Non-vacuity of exact multi-group attribution (`\label{def:attr}`) and exact sandwiching
(`\eqref{eq:our-sandwich}`)**: on `Bool × Bool`, `twoBitUniformDist`, `skewTarget`, and
`reweightedSkewModel` are pairwise distinct and satisfy `IsMultiGroupAttribution` and
`condLogWeightExpectation_exact_sandwich` for `{{x | x.1 = false}, {x | x.1 = true}}`. -/
theorem nonVacuity_exact_attribution :
    twoBitUniformDist ≠ skewTarget ∧
    skewTarget ≠ reweightedSkewModel ∧
    reweightedSkewModel ≠ twoBitUniformDist ∧
    IsMultiGroupAttribution twoBitUniformDist skewTarget reweightedSkewModel
      {{x : Bool × Bool | x.1 = false}, {x : Bool × Bool | x.1 = true}} ∧
    (let C₁ : Set (Bool × Bool) := {x | x.1 = true}
     Real.log (skewTarget.real C₁ / twoBitUniformDist.real C₁) ≤
       condLogWeightExpectation reweightedSkewModel twoBitUniformDist skewTarget C₁ ∧
     condLogWeightExpectation reweightedSkewModel twoBitUniformDist skewTarget C₁ ≤
       condLogWeightExpectation skewTarget twoBitUniformDist skewTarget C₁) := by
  have hne1 : twoBitUniformDist ≠ skewTarget := nonVacuity_ideal_attribution.1
  have hne2 : skewTarget ≠ reweightedSkewModel := by
    intro h
    have h0 := congrArg (fun μ ↦ μ.real {(true, false)}) h
    rw [skewTarget_real_singleton, reweightedSkewModel_real_singleton] at h0
    norm_num [skewWeight, reweightedSkewWeight] at h0
  have hne3 : reweightedSkewModel ≠ twoBitUniformDist := by
    intro h
    have h0 := congrArg (fun μ ↦ μ.real {(false, false)}) h
    rw [reweightedSkewModel_real_singleton, twoBitUniformDist_real_singleton] at h0
    norm_num [reweightedSkewWeight] at h0
  have hattr : IsMultiGroupAttribution twoBitUniformDist skewTarget reweightedSkewModel
      {{x : Bool × Bool | x.1 = false}, {x : Bool × Bool | x.1 = true}} := by
    rw [isMultiGroupAttribution_iff]
    intro C hC
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl
    · set C₀ : Set (Bool × Bool) := {x | x.1 = false}
      have hC₀_set : C₀.toFinite.toFinset = {(false, false), (false, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [C₀]
      have hR : skewTarget.real C₀ = 1 / 4 := by
        rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le), hC₀_set,
          Finset.sum_pair (by decide)]
        norm_num [skewWeight]
      have hQ : reweightedSkewModel.real C₀ = 1 / 4 := by
        rw [reweightedSkewModel,
          weightedMeasure_real_set_twoBit (fun y ↦ (reweightedSkewWeight_pos y).le),
          hC₀_set, Finset.sum_pair (by decide)]
        norm_num [reweightedSkewWeight]
      have hR_ne : skewTarget C₀ ≠ 0 := fun h0 ↦ by
        rw [Measure.real, h0, ENNReal.toReal_zero] at hR; norm_num at hR
      have hQ_ne : reweightedSkewModel C₀ ≠ 0 := fun h0 ↦ by
        rw [Measure.real, h0, ENNReal.toReal_zero] at hQ; norm_num at hQ
      have : IsProbabilityMeasure (skewTarget[|C₀]) := cond_isProbabilityMeasure hR_ne
      have : IsProbabilityMeasure (reweightedSkewModel[|C₀]) := cond_isProbabilityMeasure hQ_ne
      have hQR_cond : reweightedSkewModel[|C₀] = skewTarget[|C₀] := by
        refine measure_eq_of_singleton_real _ _ fun x ↦ ?_
        rcases x with ⟨a, b⟩
        cases a
        · have hx : ((false, b) : Bool × Bool) ∈ C₀ := rfl
          rw [cond_real_singleton_of_mem_twoBit _ hx, cond_real_singleton_of_mem_twoBit _ hx,
            hQ, hR, reweightedSkewModel_real_singleton, skewTarget_real_singleton]
          cases b <;> simp [reweightedSkewWeight, skewWeight]
        · have hx : ((true, b) : Bool × Bool) ∉ C₀ := by simp [C₀]
          rw [cond_real_singleton_of_notMem_twoBit _ hx,
            cond_real_singleton_of_notMem_twoBit _ hx]
      exact ⟨hQ.trans hR.symm, by rw [hQR_cond, klDiv_self, zero_add]⟩
    · set C₁ : Set (Bool × Bool) := {x | x.1 = true}
      have hC₁_set : C₁.toFinite.toFinset = {(true, false), (true, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [C₁]
      have hR : skewTarget.real C₁ = 3 / 4 := by
        rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le), hC₁_set,
          Finset.sum_pair (by decide)]
        norm_num [skewWeight]
      have hQ : reweightedSkewModel.real C₁ = 3 / 4 := by
        rw [reweightedSkewModel,
          weightedMeasure_real_set_twoBit (fun y ↦ (reweightedSkewWeight_pos y).le),
          hC₁_set, Finset.sum_pair (by decide)]
        norm_num [reweightedSkewWeight]
      have hP : twoBitUniformDist.real C₁ = 1 / 2 := by
        have hunion : C₁ = ({(true, false)} : Set (Bool × Bool)) ∪ {(true, true)} := by
          ext ⟨a, b⟩; cases a <;> cases b <;> simp [C₁]
        rw [hunion, measureReal_pair_union _ (by decide),
          twoBitUniformDist_real_singleton, twoBitUniformDist_real_singleton]
        norm_num
      have hR_ne : skewTarget C₁ ≠ 0 := fun h0 ↦ by
        rw [Measure.real, h0, ENNReal.toReal_zero] at hR; norm_num at hR
      have hQ_ne : reweightedSkewModel C₁ ≠ 0 := fun h0 ↦ by
        rw [Measure.real, h0, ENNReal.toReal_zero] at hQ; norm_num at hQ
      have hP_ne : twoBitUniformDist C₁ ≠ 0 := fun h0 ↦ by
        rw [Measure.real, h0, ENNReal.toReal_zero] at hP; norm_num at hP
      have : IsProbabilityMeasure (skewTarget[|C₁]) := cond_isProbabilityMeasure hR_ne
      have : IsProbabilityMeasure (reweightedSkewModel[|C₁]) := cond_isProbabilityMeasure hQ_ne
      have : IsProbabilityMeasure (twoBitUniformDist[|C₁]) := cond_isProbabilityMeasure hP_ne
      have hQP_cond : reweightedSkewModel[|C₁] = twoBitUniformDist[|C₁] := by
        refine measure_eq_of_singleton_real _ _ fun x ↦ ?_
        rcases x with ⟨a, b⟩
        cases a
        · have hx : ((false, b) : Bool × Bool) ∉ C₁ := by simp [C₁]
          rw [cond_real_singleton_of_notMem_twoBit _ hx,
            cond_real_singleton_of_notMem_twoBit _ hx]
        · have hx : ((true, b) : Bool × Bool) ∈ C₁ := rfl
          rw [cond_real_singleton_of_mem_twoBit _ hx, cond_real_singleton_of_mem_twoBit _ hx,
            hQ, hP, reweightedSkewModel_real_singleton, twoBitUniformDist_real_singleton]
          cases b <;> simp [reweightedSkewWeight] <;> norm_num
      exact ⟨hQ.trans hR.symm, by rw [hQP_cond, klDiv_self, add_zero]⟩
  refine ⟨hne1, hne2, hne3, hattr, ?_⟩
  intro C₁
  have hC₁_mem : C₁ ∈ ({{x : Bool × Bool | x.1 = false}, {x : Bool × Bool | x.1 = true}} :
      Set (Set (Bool × Bool))) := by simp [C₁]
  have hC₁_set : C₁.toFinite.toFinset = {(true, false), (true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp [C₁]
  have hRC₁ : 0 < skewTarget.real C₁ := by
    rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le), hC₁_set,
      Finset.sum_pair (by decide)]
    norm_num [skewWeight]
  exact condLogWeightExpectation_exact_sandwich hattr hC₁_mem hRC₁
    (fun x _ ↦ by rw [twoBitUniformDist_real_singleton]; norm_num)
    (fun x _ ↦ by rw [reweightedSkewModel_real_singleton]; exact reweightedSkewWeight_pos x)

/-- **Non-vacuity of multicalibrated partitions (`\label{def:mcab}`), main attribution theorem
(`\label{thm:att-mcab}`), and sandwiching corollary (`\label{cor:sandwich}`)**:
on `Bool × Bool`, `firstBitPartition` is `(1/6)`-pointwise multicalibrated and
`(1/8)`-approximately multicalibrated for `(twoBitUniformDist, skewTarget)` on the overlapping
3-set family `{{x | x.1 = false}, {x | x.1 = true}, {x | x.2 = true}}`, yielding a concrete
non-degenerate instantiation of `isApproxMultiGroupAttribution_partitionReweighting` and
`condLogWeightExpectation_sandwich`. -/
theorem nonVacuity_approx_attribution_and_sandwich :
    let Cset : Set (Set (Bool × Bool)) :=
      {{x | x.1 = false}, {x | x.1 = true}, {x | x.2 = true}}
    let w :=
      importanceWeight (partitionReweighting firstBitPartition skewTarget twoBitUniformDist)
        twoBitUniformDist
    IsMulticalibratedPartition (1 / 6) twoBitUniformDist skewTarget firstBitPartition Cset ∧
    IsApproxMulticalibratedPartition (1 / 8) twoBitUniformDist skewTarget firstBitPartition Cset ∧
    IsApproxMultiGroupAttribution (1 / 8) (2 * (1 / 8) * Real.log (symmSupNormReal w))
      twoBitUniformDist skewTarget
      (partitionReweighting firstBitPartition skewTarget twoBitUniformDist) Cset ∧
    (let C₂ : Set (Bool × Bool) := {x | x.2 = true}
     let Q := partitionReweighting firstBitPartition skewTarget twoBitUniformDist
     Real.log (skewTarget.real C₂ / twoBitUniformDist.real C₂) -
         (2 * (1 / 8) * Real.log (symmSupNormReal w)) / skewTarget.real C₂ -
         (1 / 8) / (skewTarget.real C₂ - 1 / 8) ≤
       condLogWeightExpectation Q twoBitUniformDist skewTarget C₂ ∧
     condLogWeightExpectation Q twoBitUniformDist skewTarget C₂ ≤
       condLogWeightExpectation skewTarget twoBitUniformDist skewTarget C₂ +
         (1 / 8) / skewTarget.real C₂) := by
  intro Cset w
  have hP_pos : ∀ x : Bool × Bool, 0 < twoBitUniformDist.real {x} := fun x ↦ by
    rw [twoBitUniformDist_real_singleton]; norm_num
  have hP_ne0 : ∀ x : Bool × Bool, twoBitUniformDist {x} ≠ 0 := fun x h0 ↦ by
    have hr := hP_pos x
    simp [Measure.real, h0] at hr
  have : IsProbabilityMeasure
      (partitionReweighting firstBitPartition skewTarget twoBitUniformDist) :=
    isProbabilityMeasure_partitionReweighting firstBitPartition isPartition_firstBitPartition
      skewTarget twoBitUniformDist hP_ne0
  have hS0_R : skewTarget.real (firstBitPartition false) = 1 / 4 := by
    rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le)]
    have hset : (firstBitPartition false).toFinite.toFinset =
        {(false, false), (false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
    rw [hset, Finset.sum_pair (by decide)]
    norm_num [skewWeight]
  have hS1_R : skewTarget.real (firstBitPartition true) = 3 / 4 := by
    rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le)]
    have hset : (firstBitPartition true).toFinite.toFinset =
        {(true, false), (true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
    rw [hset, Finset.sum_pair (by decide)]
    norm_num [skewWeight]
  have hS0_P : twoBitUniformDist.real (firstBitPartition false) = 1 / 2 := by
    have hunion : firstBitPartition false =
        ({(false, false)} : Set (Bool × Bool)) ∪ {(false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
    rw [hunion, measureReal_pair_union _ (by decide),
      twoBitUniformDist_real_singleton, twoBitUniformDist_real_singleton]
    norm_num
  have hS1_P : twoBitUniformDist.real (firstBitPartition true) = 1 / 2 := by
    have hunion : firstBitPartition true =
        ({(true, false)} : Set (Bool × Bool)) ∪ {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
    rw [hunion, measureReal_pair_union _ (by decide),
      twoBitUniformDist_real_singleton, twoBitUniformDist_real_singleton]
    norm_num
  have hS0_R_ne : skewTarget (firstBitPartition false) ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hS0_R; norm_num at hS0_R
  have hS1_R_ne : skewTarget (firstBitPartition true) ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hS1_R; norm_num at hS1_R
  have hS0_P_ne : twoBitUniformDist (firstBitPartition false) ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hS0_P; norm_num at hS0_P
  have hS1_P_ne : twoBitUniformDist (firstBitPartition true) ≠ 0 := fun h0 ↦ by
    rw [Measure.real, h0, ENNReal.toReal_zero] at hS1_P; norm_num at hS1_P
  have : IsProbabilityMeasure (skewTarget[|firstBitPartition false]) :=
    cond_isProbabilityMeasure hS0_R_ne
  have : IsProbabilityMeasure (skewTarget[|firstBitPartition true]) :=
    cond_isProbabilityMeasure hS1_R_ne
  have : IsProbabilityMeasure (twoBitUniformDist[|firstBitPartition false]) :=
    cond_isProbabilityMeasure hS0_P_ne
  have : IsProbabilityMeasure (twoBitUniformDist[|firstBitPartition true]) :=
    cond_isProbabilityMeasure hS1_P_ne
  have hcond_S0 :
      skewTarget[|firstBitPartition false] = twoBitUniformDist[|firstBitPartition false] := by
    refine measure_eq_of_singleton_real _ _ fun x ↦ ?_
    rcases x with ⟨a, b⟩
    cases a
    · have hx : ((false, b) : Bool × Bool) ∈ firstBitPartition false := rfl
      rw [cond_real_singleton_of_mem_twoBit _ hx, cond_real_singleton_of_mem_twoBit _ hx,
        hS0_R, hS0_P, skewTarget_real_singleton, twoBitUniformDist_real_singleton]
      cases b <;> simp [skewWeight] <;> norm_num
    · have hx : ((true, b) : Bool × Bool) ∉ firstBitPartition false := by simp [firstBitPartition]
      rw [cond_real_singleton_of_notMem_twoBit _ hx, cond_real_singleton_of_notMem_twoBit _ hx]
  have hS1_C2_R :
      (skewTarget[|firstBitPartition true]).real {x : Bool × Bool | x.2 = true} = 2 / 3 := by
    have hunion : ({x : Bool × Bool | x.2 = true} : Set (Bool × Bool)) =
        {(false, true)} ∪ {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    have hx_out : ((false, true) : Bool × Bool) ∉ firstBitPartition true := by
      simp [firstBitPartition]
    have hx_in : ((true, true) : Bool × Bool) ∈ firstBitPartition true := rfl
    rw [hunion, measureReal_pair_union _ (by decide),
      cond_real_singleton_of_notMem_twoBit _ hx_out,
      cond_real_singleton_of_mem_twoBit _ hx_in,
      hS1_R, skewTarget_real_singleton]
    norm_num [skewWeight]
  have hS1_C2_P :
      (twoBitUniformDist[|firstBitPartition true]).real {x : Bool × Bool | x.2 = true} =
        1 / 2 := by
    have hunion : ({x : Bool × Bool | x.2 = true} : Set (Bool × Bool)) =
        {(false, true)} ∪ {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp
    have hx_out : ((false, true) : Bool × Bool) ∉ firstBitPartition true := by
      simp [firstBitPartition]
    have hx_in : ((true, true) : Bool × Bool) ∈ firstBitPartition true := rfl
    rw [hunion, measureReal_pair_union _ (by decide),
      cond_real_singleton_of_notMem_twoBit _ hx_out,
      cond_real_singleton_of_mem_twoBit _ hx_in,
      hS1_P, twoBitUniformDist_real_singleton]
    norm_num
  have h0R :
      (skewTarget[|firstBitPartition true]).real {x : Bool × Bool | x.1 = false} = 0 := by
    have hunion : ({x : Bool × Bool | x.1 = false} : Set (Bool × Bool)) =
        {(false, false)} ∪ {(false, true)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [hunion, measureReal_pair_union _ (by decide),
      cond_real_singleton_of_notMem_twoBit _ (by simp [firstBitPartition]),
      cond_real_singleton_of_notMem_twoBit _ (by simp [firstBitPartition]),
      add_zero]
  have h0P :
      (twoBitUniformDist[|firstBitPartition true]).real {x : Bool × Bool | x.1 = false} = 0 := by
    have hunion : ({x : Bool × Bool | x.1 = false} : Set (Bool × Bool)) =
        {(false, false)} ∪ {(false, true)} := by ext ⟨a, b⟩; cases a <;> cases b <;> simp
    rw [hunion, measureReal_pair_union _ (by decide),
      cond_real_singleton_of_notMem_twoBit _ (by simp [firstBitPartition]),
      cond_real_singleton_of_notMem_twoBit _ (by simp [firstBitPartition]),
      add_zero]
  have h1R : (skewTarget[|firstBitPartition true]).real {x : Bool × Bool | x.1 = true} = 1 :=
    cond_real_self_eq_one skewTarget (firstBitPartition true).toFinite.measurableSet hS1_R_ne
  have h1P :
      (twoBitUniformDist[|firstBitPartition true]).real {x : Bool × Bool | x.1 = true} = 1 :=
    cond_real_self_eq_one twoBitUniformDist (firstBitPartition true).toFinite.measurableSet
      hS1_P_ne
  have hmcab_pt :
      IsMulticalibratedPartition (1 / 6) twoBitUniformDist skewTarget firstBitPartition Cset := by
    rw [isMulticalibratedPartition_iff]
    intro b _ C hC
    cases b
    · rw [hcond_S0, sub_self, abs_zero]
      norm_num
    · simp only [Cset, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
      rcases hC with rfl | rfl | rfl
      · rw [h0R, h0P, sub_self, abs_zero]; norm_num
      · rw [h1R, h1P, sub_self, abs_zero]; norm_num
      · rw [hS1_C2_R, hS1_C2_P]; norm_num
  have hmcab_avg :
      IsApproxMulticalibratedPartition (1 / 8) twoBitUniformDist skewTarget firstBitPartition
        Cset := by
    rw [isApproxMulticalibratedPartition_iff]
    intro C hC
    rw [Fintype.sum_bool, hcond_S0, sub_self, abs_zero, mul_zero, add_zero, hS1_R]
    simp only [Cset, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl | rfl
    · rw [h0R, h0P, sub_self, abs_zero, mul_zero]; norm_num
    · rw [h1R, h1P, sub_self, abs_zero, mul_zero]; norm_num
    · rw [hS1_C2_R, hS1_C2_P]; norm_num
  have hR_pos :
      ∀ b : Bool, (firstBitPartition b).Nonempty → 0 < skewTarget.real (firstBitPartition b) := by
    intro b _
    cases b
    · rw [hS0_R]; norm_num
    · rw [hS1_R]; norm_num
  have hattr := isApproxMultiGroupAttribution_partitionReweighting hP_pos
    isPartition_firstBitPartition hR_pos hmcab_avg
  refine ⟨hmcab_pt, hmcab_avg, hattr, ?_⟩
  intro C₂ Q
  have hC₂_mem : C₂ ∈ Cset := by simp [C₂, Cset]
  have hC₂_set : C₂.toFinite.toFinset = {(false, true), (true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp [C₂]
  have hRC₂ : 1 / 8 < skewTarget.real C₂ := by
    rw [skewTarget, weightedMeasure_real_set_twoBit (fun y ↦ (skewWeight_pos y).le), hC₂_set,
      Finset.sum_pair (by decide)]
    norm_num [skewWeight]
  have hQ_pos : ∀ x ∈ C₂, 0 < Q.real {x} := by
    intro x _
    dsimp only [Q]
    rw [← reweightedSkewModel_eq_partitionReweighting, reweightedSkewModel_real_singleton]
    exact reweightedSkewWeight_pos x
  exact condLogWeightExpectation_sandwich (Q := Q) (by norm_num : (0 : ℝ) ≤ 1 / 8) hattr hC₂_mem
    hRC₂ (fun x _ ↦ hP_pos x) hQ_pos

/-- **Counterexample to the literal outer-absolute-value Hölder step (`multicalibration.tex`,
line 65 in `\label{lem:pyth}`)**: on `Bool × Bool`, with full-support probability measures
`P = twoBitUniformDist`, `R = skewTarget`, the `(1/8)`-approximately multicalibrated partition
`S = firstBitPartition`, `Q = partitionReweighting S R P`, `w = importanceWeight Q P`, and
`C₂ = {x | x.2 = true}` (`R.real C₂ = 5 / 8 > 0`, `Q.real C₂ = 1 / 2 > 0`), the outer-abs sum
`|∑ b : Bool, ((R[|C₂]).real (S b) - (Q[|C₂]).real (S b))|` vanishes (`= 0`), whereas
`|condLogWeightExpectation Q P R C₂ - condLogWeightExpectation Q P Q C₂|` equals
`(1 / 20) * Real.log 3 > 0`. Consequently, the literal Hölder inequality on
`multicalibration.tex` line 65 fails. -/
theorem holder_outer_abs_counterexample :
    let P := twoBitUniformDist
    let R := skewTarget
    let S := firstBitPartition
    let Cset : Set (Set (Bool × Bool)) :=
      {{x | x.1 = false}, {x | x.1 = true}, {x | x.2 = true}}
    let Q := partitionReweighting S R P
    let w := importanceWeight Q P
    let C₂ : Set (Bool × Bool) := {x | x.2 = true}
    IsApproxMulticalibratedPartition (1 / 8) P R S Cset ∧
    0 < R.real C₂ ∧
    0 < Q.real C₂ ∧
    |∑ b : Bool, ((R[|C₂]).real (S b) - (Q[|C₂]).real (S b))| = 0 ∧
    |condLogWeightExpectation Q P R C₂ - condLogWeightExpectation Q P Q C₂| =
      (1 / 20) * Real.log 3 ∧
    ¬ (|condLogWeightExpectation Q P R C₂ - condLogWeightExpectation Q P Q C₂| ≤
      |∑ b : Bool, ((R[|C₂]).real (S b) - (Q[|C₂]).real (S b))| *
        max |Real.log (w (false, false))| |Real.log (w (true, false))|) := by
  intro P R S Cset Q w C₂
  have hmcab : IsApproxMulticalibratedPartition (1 / 8) P R S Cset :=
    nonVacuity_approx_attribution_and_sandwich.2.1
  dsimp only [P, R, S, Q, w, C₂]
  rw [← reweightedSkewModel_eq_partitionReweighting]
  have hC₂_union : ({x : Bool × Bool | x.2 = true} : Set (Bool × Bool)) =
      {(false, true)} ∪ {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp
  have hRC₂ : skewTarget.real {x : Bool × Bool | x.2 = true} = 5 / 8 := by
    rw [hC₂_union, measureReal_pair_union _ (by decide),
      skewTarget_real_singleton, skewTarget_real_singleton]
    norm_num [skewWeight]
  have hQC₂ : reweightedSkewModel.real {x : Bool × Bool | x.2 = true} = 1 / 2 := by
    rw [hC₂_union, measureReal_pair_union _ (by decide),
      reweightedSkewModel_real_singleton, reweightedSkewModel_real_singleton]
    norm_num [reweightedSkewWeight]
  have hcond_cell : ∀ (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ] (b : Bool),
      (μ[|{x : Bool × Bool | x.2 = true}]).real (firstBitPartition b) =
        μ.real ({x : Bool × Bool | x.2 = true} ∩ firstBitPartition b) /
          μ.real {x : Bool × Bool | x.2 = true} := by
    intro μ _ b
    rw [Measure.real, cond_apply ({x : Bool × Bool | x.2 = true}).toFinite.measurableSet,
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
    rfl
  have hinter_false : ({x : Bool × Bool | x.2 = true} : Set (Bool × Bool)) ∩
      firstBitPartition false = {(false, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
  have hinter_true : ({x : Bool × Bool | x.2 = true} : Set (Bool × Bool)) ∩
      firstBitPartition true = {(true, true)} := by
    ext ⟨a, b⟩; cases a <;> cases b <;> simp [firstBitPartition]
  have houter :
      |∑ b : Bool, ((skewTarget[|{x : Bool × Bool | x.2 = true}]).real (firstBitPartition b) -
        (reweightedSkewModel[|{x : Bool × Bool | x.2 = true}]).real (firstBitPartition b))| =
        0 := by
    rw [Fintype.sum_bool,
      hcond_cell skewTarget true, hcond_cell skewTarget false,
      hcond_cell reweightedSkewModel true, hcond_cell reweightedSkewModel false,
      hinter_true, hinter_false, hRC₂, hQC₂,
      skewTarget_real_singleton, skewTarget_real_singleton,
      reweightedSkewModel_real_singleton, reweightedSkewModel_real_singleton]
    norm_num [skewWeight, reweightedSkewWeight]
  have hexp : ∀ (μ : Measure (Bool × Bool)) [IsFiniteMeasure μ],
      condLogWeightExpectation reweightedSkewModel twoBitUniformDist μ
        {x : Bool × Bool | x.2 = true} =
        (μ.real {(false, true)} / μ.real {x : Bool × Bool | x.2 = true}) * Real.log (1 / 2) +
        (μ.real {(true, true)} / μ.real {x : Bool × Bool | x.2 = true}) * Real.log (3 / 2) := by
    intro μ _
    rw [condLogWeightExpectation_def,
      integral_fintype (f := fun x ↦ Real.log (importanceWeight reweightedSkewModel
        twoBitUniformDist x)) (μ := μ[|{x : Bool × Bool | x.2 = true}]) Integrable.of_finite]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul]
    have hff : ((false, false) : Bool × Bool) ∉ ({x : Bool × Bool | x.2 = true} :
        Set (Bool × Bool)) := by simp
    have htf : ((true, false) : Bool × Bool) ∉ ({x : Bool × Bool | x.2 = true} :
        Set (Bool × Bool)) := by simp
    have hft : ((false, true) : Bool × Bool) ∈ ({x : Bool × Bool | x.2 = true} :
        Set (Bool × Bool)) := rfl
    have htt : ((true, true) : Bool × Bool) ∈ ({x : Bool × Bool | x.2 = true} :
        Set (Bool × Bool)) := rfl
    have hw_ft : importanceWeight reweightedSkewModel twoBitUniformDist (false, true) =
        1 / 2 := by
      rw [importanceWeight_def, reweightedSkewModel_real_singleton,
        twoBitUniformDist_real_singleton]
      norm_num [reweightedSkewWeight, twoBitUniformDistWeight]
    have hw_tt : importanceWeight reweightedSkewModel twoBitUniformDist (true, true) =
        3 / 2 := by
      rw [importanceWeight_def, reweightedSkewModel_real_singleton,
        twoBitUniformDist_real_singleton]
      norm_num [reweightedSkewWeight, twoBitUniformDistWeight]
    rw [cond_real_singleton_of_notMem_twoBit _ hff,
      cond_real_singleton_of_notMem_twoBit _ htf,
      cond_real_singleton_of_mem_twoBit _ hft,
      cond_real_singleton_of_mem_twoBit _ htt,
      hw_ft, hw_tt]
    ring
  have hdiff :
      condLogWeightExpectation reweightedSkewModel twoBitUniformDist skewTarget
          {x : Bool × Bool | x.2 = true} -
        condLogWeightExpectation reweightedSkewModel twoBitUniformDist reweightedSkewModel
          {x : Bool × Bool | x.2 = true} = (1 / 20) * Real.log 3 := by
    rw [hexp skewTarget, hexp reweightedSkewModel, hRC₂, hQC₂,
      skewTarget_real_singleton, skewTarget_real_singleton,
      reweightedSkewModel_real_singleton, reweightedSkewModel_real_singleton]
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog32 : Real.log (3 / 2 : ℝ) = Real.log 3 - Real.log 2 :=
      Real.log_div (by norm_num) (by norm_num)
    rw [hlog12, hlog32]
    norm_num [skewWeight, reweightedSkewWeight]
    ring
  have hlog3_pos : 0 < (1 / 20 : ℝ) * Real.log 3 :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have habs_diff :
      |condLogWeightExpectation reweightedSkewModel twoBitUniformDist skewTarget
          {x : Bool × Bool | x.2 = true} -
        condLogWeightExpectation reweightedSkewModel twoBitUniformDist reweightedSkewModel
          {x : Bool × Bool | x.2 = true}| = (1 / 20) * Real.log 3 := by
    rw [hdiff, abs_of_pos hlog3_pos]
  refine ⟨hmcab, by linarith, by linarith, houter, habs_diff, ?_⟩
  rw [houter, habs_diff, zero_mul]
  linarith

/-- **Non-vacuity of Gibbs primal–dual existence (`\label{lem:equiv}`), sample complexity lower
bound (`\label{lem:impossibility}`), and disjoint parity mixture identity (`experiments.tex`)**:
1. On `Bool × Bool`, `exists_gibbs_primal_dual_minimizer` produces a concrete `1/4`-multiaccurate
   Gibbs minimizer for `(twoBitUniformDist, skewTarget, twoBitSubcubes)`.
2. On `Fin 12` (`Fintype.card = 12`) with likelihood-ratio bound `t = 3`, any valid KL tester
   requires `1 ≤ m` samples.
3. On `Fin 10` with MNIST parity bias `δ = 9 / 10`, `digitParityKL_eq_binaryKLReal` evaluates to
   `binaryKLReal (1 / 10) (9 / 10)`. -/
theorem nonVacuity_gibbs_duality_and_testing :
    (∃ lam : twoBitSubcubes → ℝ,
      (⟨gibbsTilt twoBitUniformDist twoBitSubcubes lam,
        isProbabilityMeasure_gibbsTilt twoBitUniformDist twoBitSubcubes lam⟩ :
        ProbabilityMeasure (Bool × Bool)) ∈
        multiaccuracyPolytope (1 / 4) skewTarget (twoBitSubcubes : Set (Set (Bool × Bool))) ∧
      (klDivReal skewTarget twoBitUniformDist =
        klDivReal skewTarget (gibbsTilt twoBitUniformDist twoBitSubcubes lam) +
          klDivReal (gibbsTilt twoBitUniformDist twoBitSubcubes lam) twoBitUniformDist +
          (1 / 4) * gibbsL1Norm lam)) ∧
    (∀ (m : ℕ) (alg : (Fin m → Fin 12) × (Fin m → Fin 12) → Bool),
      (∀ (P R : Measure (Fin 12)) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
        (∀ x : Fin 12, 0 < P.real {x}) → (∀ x : Fin 12, R.real {x} / P.real {x} ≤ 3) →
        klDivReal R P = 0 →
        (2 / 3 : ℝ) ≤ (sampleLaw m P R).real {s | alg s = false}) →
      (∀ (P R : Measure (Fin 12)) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
        (∀ x : Fin 12, 0 < P.real {x}) → (∀ x : Fin 12, R.real {x} / P.real {x} ≤ 3) →
        Real.log 3 / 10 ≤ klDivReal R P →
        (2 / 3 : ℝ) ≤ (sampleLaw m P R).real {s | alg s = true}) →
      1 ≤ m) ∧
    (let δ : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
     let μ_even : Measure (Fin 10) := weightedMeasure fun d ↦ if d.1 % 2 = 0 then 1 / 5 else 0
     let μ_odd : Measure (Fin 10) := weightedMeasure fun d ↦ if d.1 % 2 = 1 then 1 / 5 else 0
     klDivReal (disjointMixtureR μ_even μ_odd δ) (disjointMixtureP μ_even μ_odd δ) =
       binaryKLReal (unitInterval.symm δ) δ) := by
  refine ⟨?_, ?_, ?_⟩
  · have hP_pos : ∀ x : Bool × Bool, 0 < twoBitUniformDist.real {x} := fun x ↦ by
      rw [twoBitUniformDist_real_singleton]; norm_num
    obtain ⟨lam, hfeas, _, _, hpyth⟩ :=
      exists_gibbs_primal_dual_minimizer twoBitUniformDist skewTarget hP_pos twoBitSubcubes
        (a := 1 / 4) (by norm_num)
    exact ⟨lam, hfeas, hpyth⟩
  · intro m alg hnull halt
    have hn : 2 ≤ Fintype.card (Fin 12) := by simp
    have hsqrt := kl_testing_sample_lower_bound hn (by norm_num : (3 : ℝ) ≤ 3) m alg hnull halt
    simp only [Fintype.card_fin] at hsqrt
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by
      have hdiv : ((12 : ℕ) : ℝ) / 12 = 1 := by norm_num
      rw [hdiv, Real.sqrt_one] at hsqrt
      exact hsqrt
    exact_mod_cast h1
  · intro δ μ_even μ_odd
    exact digitParityKL_eq_binaryKLReal (δ := δ) (by norm_num) (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2202_13576
