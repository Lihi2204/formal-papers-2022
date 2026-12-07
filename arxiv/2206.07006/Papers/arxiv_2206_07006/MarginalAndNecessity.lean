module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Storm, Wouter Kager, Michel Mandjes,
   Sem Borst, "Stability of a Stochastic Ring Network", arXiv:2206.07006 (v2),
   https://arxiv.org/abs/2206.07006, DOI: https://doi.org/10.1016/j.peva.2023.102355. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07006.Model

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Probability.Ergodic.MarkovErgodic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Kernel.ClosedClass.Invariance
import TauCeti.Probability.Process.MarkovChain

/-!
# Marginal Stationary Distribution and Necessity of the Stability Condition

Formalization of Section 3 (`\label{Prop: marginal distribution}` and
`\label{Prop: necessity main theorem}`) of *Stability of a Stochastic Ring Network*
(`arXiv:2206.07006v2`, Pieter Jacob Storm, Wouter Kager, Michel Mandjes, Sem Borst).

## Main declarations

* `stationary_cell_prob_eq_b_mul_entryRate`: for any invariant probability measure
  `π` of `roundaboutKernel net`,
  `π.real {s | (s i).2 = j.succ} = b net i j * π.real {s | 0 < (s j).1 ∧ (s j).2 = 0}`.
* `stationary_entryRate_eq_arrivalProb`: for any invariant probability measure `π`
  of `roundaboutKernel net`, `π.real {s | 0 < (s j).1 ∧ (s j).2 = 0} = net.p j`.
* `marginal_stationary_distribution_of_invariant` and
  `marginal_stationary_distribution`: under stability (or for any invariant
  probability measure), the marginal stationary distribution of cell `i` is
  `marginalStationaryProb net i`.
* `necessity_of_stability_condition` and
  `necessity_of_stability_condition_eq`: stability implies
  `net.p i < marginalStationaryProb net i 0` (equivalently
  `net.p i < 1 - ∑ j : Fin L, b net i j * net.p j`) for every `i : Fin L`.

## Source correspondence

In `Stability1_9_sec3.tex`:
* `\label{Prop: marginal distribution}`: `stationary_cell_prob_eq_b_mul_entryRate`,
  `stationary_entryRate_eq_arrivalProb`, `marginal_stationary_distribution_of_invariant`,
  `marginal_stationary_distribution`.
* `\label{Prop: necessity main theorem}`: `necessity_of_stability_condition`,
  `necessity_of_stability_condition_eq`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology Fin.NatCast

namespace Papers.arxiv_2206_07006

section StepWeightsAndExpectation

variable {L : ℕ}

private lemma sum_stepNoiseWeight_arr_indicator (net : RingNetwork L) (j₀ : Fin L) :
    ∑ η : StepNoise L, (if η.1 j₀ then (1 : ℝ) else 0) * stepNoiseWeight net η = net.p j₀ := by
  simp_rw [stepNoiseWeight_def]
  rw [Fintype.sum_prod_type]
  have hfactor :
      (∑ x : Fin L → Bool, ∑ y : Fin L → Fin L → Bool,
        (if x j₀ then (1 : ℝ) else 0) *
          ((∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
            (∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j))) =
      (∑ x : Fin L → Bool,
        (if x j₀ then (1 : ℝ) else 0) *
          ∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
        (∑ y : Fin L → Fin L → Bool,
          ∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j) := by
    have hrow (x : Fin L → Bool) :
        (∑ y : Fin L → Fin L → Bool,
          (if x j₀ then (1 : ℝ) else 0) *
            ((∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
              (∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j))) =
        ((if x j₀ then (1 : ℝ) else 0) *
          ∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
          (∑ y : Fin L → Fin L → Bool,
            ∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j) := by
      simp_rw [← mul_assoc]
      exact (Finset.mul_sum Finset.univ _ _).symm
    simp_rw [hrow]
    exact (Finset.sum_mul Finset.univ _ _).symm
  rw [hfactor]
  have h1 :
      (∑ x : Fin L → Bool,
        (if x j₀ then (1 : ℝ) else 0) * ∏ i : Fin L, if x i then net.p i else 1 - net.p i) =
      net.p j₀ := by
    have hprod (x : Fin L → Bool) :
        (if x j₀ then (1 : ℝ) else 0) * (∏ i : Fin L, if x i then net.p i else 1 - net.p i) =
        ∏ i : Fin L, if i = j₀ then (if x i then net.p i else 0)
          else (if x i then net.p i else 1 - net.p i) := by
      by_cases hx : x j₀
      · simp only [hx, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        split_ifs with hi hxi <;> simp_all
      · simp only [hx, Bool.false_eq_true, ↓reduceIte, zero_mul]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hx])
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun i (b : Bool) ↦
      if i = j₀ then (if b then net.p i else 0) else (if b then net.p i else 1 - net.p i))]
    have hrow : ∀ i : Fin L,
        (∑ b : Bool, if i = j₀ then (if b then net.p i else 0)
          else (if b then net.p i else 1 - net.p i)) =
        if i = j₀ then net.p j₀ else 1 := fun i ↦ by
      by_cases hi : i = j₀
      · subst hi; simp
      · simp [hi]
    simp_rw [hrow]
    simp
  have h2 :
      (∑ y : Fin L → Fin L → Bool,
        ∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j) = 1 := by
    rw [← Fintype.prod_sum (fun i (di : Fin L → Bool) ↦
      ∏ j : Fin L, if di j then 1 - net.q i j else net.q i j)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← Fintype.prod_sum (fun j (b : Bool) ↦ if b then 1 - net.q i j else net.q i j)]
    exact Finset.prod_eq_one fun j _ ↦ by simp
  rw [h1, h2, mul_one]

private lemma sum_stepNoiseWeight_stay_indicator (net : RingNetwork L) (k₀ j₀ : Fin L) :
    ∑ η : StepNoise L, (if η.2 k₀ j₀ then (1 : ℝ) else 0) * stepNoiseWeight net η =
      1 - net.q k₀ j₀ := by
  simp_rw [stepNoiseWeight_def]
  rw [Fintype.sum_prod_type]
  have hfactor :
      (∑ x : Fin L → Bool, ∑ y : Fin L → Fin L → Bool,
        (if y k₀ j₀ then (1 : ℝ) else 0) *
          ((∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
            (∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j))) =
      (∑ x : Fin L → Bool, ∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
        (∑ y : Fin L → Fin L → Bool,
          (if y k₀ j₀ then (1 : ℝ) else 0) *
            ∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j) := by
    have hrow (x : Fin L → Bool) :
        (∑ y : Fin L → Fin L → Bool,
          (if y k₀ j₀ then (1 : ℝ) else 0) *
            ((∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
              (∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j))) =
        (∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
          (∑ y : Fin L → Fin L → Bool,
            (if y k₀ j₀ then (1 : ℝ) else 0) *
              ∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j) := by
      have hcomm (y : Fin L → Fin L → Bool) :
          (if y k₀ j₀ then (1 : ℝ) else 0) *
            ((∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
              (∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j)) =
          (∏ i : Fin L, if x i then net.p i else 1 - net.p i) *
            ((if y k₀ j₀ then (1 : ℝ) else 0) *
              (∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j)) := by ring
      simp_rw [hcomm]
      exact (Finset.mul_sum Finset.univ _ _).symm
    simp_rw [hrow]
    exact (Finset.sum_mul Finset.univ _ _).symm
  rw [hfactor]
  have h1 :
      (∑ x : Fin L → Bool, ∏ i : Fin L, if x i then net.p i else 1 - net.p i) = 1 := by
    rw [← Fintype.prod_sum (fun i (b : Bool) ↦ if b then net.p i else 1 - net.p i)]
    exact Finset.prod_eq_one fun i _ ↦ by simp
  have h2 :
      (∑ y : Fin L → Fin L → Bool,
        (if y k₀ j₀ then (1 : ℝ) else 0) *
          ∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j) =
      1 - net.q k₀ j₀ := by
    let w : Fin L → Fin L → Bool → ℝ := fun i j b ↦
      if i = k₀ ∧ j = j₀ then (if b then 1 - net.q i j else 0)
      else (if b then 1 - net.q i j else net.q i j)
    have hprod (y : Fin L → Fin L → Bool) :
        (if y k₀ j₀ then (1 : ℝ) else 0) *
          (∏ i : Fin L, ∏ j : Fin L, if y i j then 1 - net.q i j else net.q i j) =
        ∏ i : Fin L, ∏ j : Fin L, w i j (y i j) := by
      by_cases hy : y k₀ j₀
      · simp only [hy, ↓reduceIte, one_mul]
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [w]
        by_cases hik : i = k₀ <;> by_cases hjl : j = j₀
        · subst hik hjl; simp [hy]
        · simp [hjl]
        · simp [hik]
        · simp [hik]
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, zero_mul]
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [w, hy])
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun i (di : Fin L → Bool) ↦ ∏ j : Fin L, w i j (di j))]
    have hrow : ∀ i : Fin L,
        (∑ di : Fin L → Bool, ∏ j : Fin L, w i j (di j)) =
        if i = k₀ then 1 - net.q k₀ j₀ else 1 := fun i ↦ by
      rw [← Fintype.prod_sum (fun j (b : Bool) ↦ w i j b)]
      by_cases hi : i = k₀
      · subst hi
        have hcol : ∀ j : Fin L,
            (∑ b : Bool, w i j b) = if j = j₀ then 1 - net.q i j₀ else 1 := fun j ↦ by
          by_cases hj : j = j₀
          · subst hj; simp [w]
          · simp [w, hj]
        simp_rw [hcol]
        simp
      · simp only [hi, ↓reduceIte]
        refine Finset.prod_eq_one fun j _ ↦ ?_
        simp [w, hi]
    simp_rw [hrow]
    simp
  rw [h1, h2, one_mul]

variable [NeZero L]

private lemma roundaboutKernel_real_singleton (net : RingNetwork L) (s s' : RoundaboutState L) :
    (roundaboutKernel net s).real {s'} =
      innovationTransition roundaboutStep (stepNoiseWeight net) s s' := by
  rw [measureReal_def, roundaboutKernel_apply_singleton,
    ENNReal.toReal_ofReal (innovationTransition_nonneg (stepNoiseWeight_nonneg net) s s')]

private lemma ae_exists_roundaboutStep_of_kernel (net : RingNetwork L) (s : RoundaboutState L) :
    ∀ᵐ s' ∂(roundaboutKernel net s), ∃ η : StepNoise L, roundaboutStep s η = s' := by
  rw [ae_iff_of_countable]
  intro s' hs'
  rw [roundaboutKernel_apply_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le] at hs'
  obtain ⟨η, _, hη⟩ := exists_eq_of_innovationTransition_pos hs' (stepNoiseWeight_nonneg net)
  exact ⟨η, hη⟩

private lemma integrable_roundaboutKernel_of_bounded (net : RingNetwork L) (s : RoundaboutState L)
    {g : RoundaboutState L → ℝ} {C : ℝ}
    (hg : ∀ᵐ s' ∂(roundaboutKernel net s), |g s'| ≤ C) :
    Integrable g (roundaboutKernel net s) := by
  refine Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable C ?_
  filter_upwards [hg] with s' hs'
  simpa [Real.norm_eq_abs] using hs'

private lemma integral_roundaboutKernel_of_bounded (net : RingNetwork L) (s : RoundaboutState L)
    {g : RoundaboutState L → ℝ} {C : ℝ}
    (hg : ∀ᵐ s' ∂(roundaboutKernel net s), |g s'| ≤ C) :
    ∫ s', g s' ∂(roundaboutKernel net s) =
      ∑ η : StepNoise L, stepNoiseWeight net η * g (roundaboutStep s η) := by
  rw [integral_countable (integrable_roundaboutKernel_of_bounded net s hg)]
  simp_rw [smul_eq_mul, roundaboutKernel_real_singleton]
  exact tsum_innovationTransition_mul roundaboutStep (stepNoiseWeight net) g s

private lemma integral_eq_stepNoise_sum_of_invariant (net : RingNetwork L)
    {π : Measure (RoundaboutState L)} [IsProbabilityMeasure π]
    (hπ : (roundaboutKernel net).Invariant π) {g : RoundaboutState L → ℝ} {C : ℝ}
    (hg : ∀ s', |g s'| ≤ C) :
    ∫ s, g s ∂π =
      ∫ s, (∑ η : StepNoise L, stepNoiseWeight net η * g (roundaboutStep s η)) ∂π := by
  have hint : Integrable g ((roundaboutKernel net) ∘ₘ π) := by
    rw [hπ.def]
    exact Integrable.of_bound (measurable_of_countable g).aestronglyMeasurable C
      (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hg s)
  nth_rw 1 [← hπ.def]
  change ∫ s', g s' ∂(π.bind (roundaboutKernel net)) = _
  rw [Measure.integral_bind (roundaboutKernel net).aemeasurable hint]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  exact integral_roundaboutKernel_of_bounded net s (Eventually.of_forall hg)

private lemma cell_prob_recurrence (net : RingNetwork L)
    {π : Measure (RoundaboutState L)} [IsProbabilityMeasure π]
    (hπ : (roundaboutKernel net).Invariant π) (k j : Fin L) :
    π.real {s | (s (k + 1)).2 = j.succ} =
      (if k = j then π.real {s | 0 < (s j).1 ∧ (s j).2 = 0} else 0) +
        (1 - net.q k j) * π.real {s | (s k).2 = j.succ} := by
  let A₁ : Set (RoundaboutState L) := {s | (s (k + 1)).2 = j.succ}
  let A₀ : Set (RoundaboutState L) := {s | (s k).2 = j.succ}
  let E : Set (RoundaboutState L) := {s | 0 < (s j).1 ∧ (s j).2 = 0}
  let g : RoundaboutState L → ℝ := fun s ↦ if (s (k + 1)).2 = j.succ then 1 else 0
  have hg_bnd : ∀ s, |g s| ≤ 1 := fun s ↦ by dsimp [g]; split_ifs <;> norm_num
  have hA₁_meas : MeasurableSet A₁ := (Set.to_countable A₁).measurableSet
  have hA₀_meas : MeasurableSet A₀ := (Set.to_countable A₀).measurableSet
  have hE_meas : MeasurableSet E := (Set.to_countable E).measurableSet
  have hLHS : π.real A₁ = ∫ s, g s ∂π := by
    rw [← integral_indicator_one hA₁_meas]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : (s (k + 1)).2 = j.succ
    · have hsA : s ∈ A₁ := hs
      simp [g, hs, hsA]
    · have hsA : s ∉ A₁ := hs
      simp [g, hs, hsA]
  have hpt (s : RoundaboutState L) :
      (∑ η : StepNoise L, stepNoiseWeight net η * g (roundaboutStep s η)) =
        (if k = j then E.indicator (1 : RoundaboutState L → ℝ) s else 0) +
          (1 - net.q k j) * A₀.indicator (1 : RoundaboutState L → ℝ) s := by
    by_cases henter : 0 < (s k).1 ∧ (s k).2 = 0
    · have hcell (η : StepNoise L) : (roundaboutStep s η (k + 1)).2 = k.succ := by
        simp [roundaboutStep_snd_add_one, henter]
      have hg_eq (η : StepNoise L) :
          g (roundaboutStep s η) = if k = j then (1 : ℝ) else 0 := by
        simp [g, hcell η]
      have hsum :
          (∑ η : StepNoise L, stepNoiseWeight net η * g (roundaboutStep s η)) =
            if k = j then 1 else 0 := by
        simp_rw [hg_eq, ← Finset.sum_mul, sum_stepNoiseWeight_eq_one, one_mul]
      rw [hsum]
      have hs_notA₀ : s ∉ A₀ := by
        change (s k).2 ≠ j.succ
        rw [henter.2]
        exact (Fin.succ_ne_zero j).symm
      rw [indicator_of_notMem hs_notA₀, mul_zero, add_zero]
      by_cases hkj : k = j
      · subst hkj
        have hsE : s ∈ E := henter
        simp [hsE]
      · simp [hkj]
    · have hcell (η : StepNoise L) :
          (roundaboutStep s η (k + 1)).2 =
            Fin.cases 0 (fun j' ↦ if η.2 k j' then j'.succ else 0) (s k).2 := by
        simp [roundaboutStep_snd_add_one, henter]
      have hs_notE : k = j → s ∉ E := by
        rintro rfl hsE
        exact henter hsE
      have hfirst : (if k = j then E.indicator (1 : RoundaboutState L → ℝ) s else 0) = 0 := by
        split_ifs with hkj
        · exact indicator_of_notMem (hs_notE hkj) _
        · rfl
      rw [hfirst, zero_add]
      by_cases hsA₀ : s ∈ A₀
      · have hsk : (s k).2 = j.succ := hsA₀
        have hg_eq (η : StepNoise L) :
            g (roundaboutStep s η) = if η.2 k j then (1 : ℝ) else 0 := by
          dsimp [g]
          rw [hcell η, hsk, Fin.cases_succ]
          by_cases hη : η.2 k j
          · simp [hη]
          · simp [hη, (Fin.succ_ne_zero j).symm]
        simp_rw [hg_eq]
        have hcomm :
            (∑ η : StepNoise L, stepNoiseWeight net η * (if η.2 k j then (1 : ℝ) else 0)) =
              ∑ η : StepNoise L, (if η.2 k j then (1 : ℝ) else 0) * stepNoiseWeight net η :=
          Finset.sum_congr rfl fun η _ ↦ mul_comm _ _
        rw [hcomm, sum_stepNoiseWeight_stay_indicator, indicator_of_mem hsA₀, Pi.one_apply,
          mul_one]
      · have hsk : (s k).2 ≠ j.succ := hsA₀
        have hg_eq (η : StepNoise L) : g (roundaboutStep s η) = 0 := by
          dsimp [g]
          rw [hcell η]
          induction hsk_eq : (s k).2 using Fin.cases with
          | zero => simp [(Fin.succ_ne_zero j).symm]
          | succ j' =>
            have hj' : j' ≠ j := fun heq ↦ hsk (by rw [hsk_eq, heq])
            simp only [Fin.cases_succ]
            by_cases hη : η.2 k j'
            · simp [hη, hj']
            · simp [hη, (Fin.succ_ne_zero j).symm]
        simp_rw [hg_eq, mul_zero, Finset.sum_const_zero]
        rw [indicator_of_notMem hsA₀, mul_zero]
  have hint₁ : Integrable (fun s ↦ if k = j then E.indicator (1 : RoundaboutState L → ℝ) s else 0)
      π := by
    by_cases hkj : k = j
    · simp only [hkj, ↓reduceIte]
      exact (integrable_const (1 : ℝ)).indicator hE_meas
    · simp only [hkj, ↓reduceIte]
      exact integrable_zero _ _ π
  have hint₂ : Integrable (fun s ↦ (1 - net.q k j) * A₀.indicator (1 : RoundaboutState L → ℝ) s)
      π :=
    ((integrable_const (1 : ℝ)).indicator hA₀_meas).const_mul _
  rw [hLHS, integral_eq_stepNoise_sum_of_invariant net hπ hg_bnd]
  simp_rw [hpt]
  rw [integral_add hint₁ hint₂, integral_const_mul, integral_indicator_one hA₀_meas]
  congr 1
  by_cases hkj : k = j
  · simp only [hkj, ↓reduceIte]
    exact integral_indicator_one hE_meas
  · simp [hkj]

end StepWeightsAndExpectation

/-- For every invariant probability measure `π` of `roundaboutKernel net` and every pair of cells
`i, j : Fin L`, the stationary probability that cell `i` is occupied by a type-`j` vehicle equals
`b net i j` times the stationary entry rate `π.real {s | 0 < (s j).1 ∧ (s j).2 = 0}`. -/
theorem stationary_cell_prob_eq_b_mul_entryRate {L : ℕ} [NeZero L] (net : RingNetwork L)
    {π : Measure (RoundaboutState L)} [IsProbabilityMeasure π]
    (hπ : (roundaboutKernel net).Invariant π) (i j : Fin L) :
    π.real {s | (s i).2 = j.succ} = b net i j * π.real {s | 0 < (s j).1 ∧ (s j).2 = 0} := by
  let e : ℝ := π.real {s | 0 < (s j).1 ∧ (s j).2 = 0}
  let d : Fin L → ℝ := fun k ↦ π.real {s | (s k).2 = j.succ} - e * b net k j
  have hd_step (k : Fin L) : d (k + 1) = (1 - net.q k j) * d k := by
    dsimp only [d]
    rw [cell_prob_recurrence net hπ k j, b_ring_equation net k j]
    by_cases hkj : k = j <;> simp only [hkj, ↓reduceIte] <;> ring
  have hd_iter (m : ℕ) (k : Fin L) :
      d (k + (m : Fin L)) = (∏ t ∈ Finset.range m, (1 - net.q (k + (t : Fin L)) j)) * d k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hd_step, ih, Finset.prod_range_succ]
      ring
  have hring := hd_iter L i
  have hL0 : (L : Fin L) = 0 := by ext; simp
  have hprod :
      (∏ t ∈ Finset.range L, (1 - net.q (i + (t : Fin L)) j)) = ∏ l : Fin L, (1 - net.q l j) := by
    rw [← Fin.prod_univ_eq_prod_range (fun t : ℕ ↦ 1 - net.q (i + (t : Fin L)) j) L]
    have hcast :
        (∏ t : Fin L, (1 - net.q (i + ((t.val : ℕ) : Fin L)) j)) =
          ∏ t : Fin L, (1 - net.q (i + t) j) :=
      Finset.prod_congr rfl fun t _ ↦ by simp
    rw [hcast]
    exact Fintype.prod_equiv (Equiv.addLeft i)
      (fun t ↦ 1 - net.q (i + t) j) (fun l ↦ 1 - net.q l j) fun _ ↦ rfl
  rw [hL0, add_zero, hprod] at hring
  have hmul : (1 - ∏ l : Fin L, (1 - net.q l j)) * d i = 0 := by linarith
  have hdi : d i = 0 := (mul_eq_zero.mp hmul).resolve_left (net.one_sub_prod_pos j).ne'
  dsimp only [d] at hdi
  linarith [mul_comm e (b net i j)]

section EntryRateAndErgodicity

variable {L : ℕ} [NeZero L]

private lemma emptyRoundaboutState_pos_of_invariant (net : RingNetwork L)
    {π : Measure (RoundaboutState L)} [IsProbabilityMeasure π]
    (hπ : (roundaboutKernel net).Invariant π) :
    0 < π {emptyRoundaboutState L} := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : RoundaboutState L, π {s₀} ≠ 0 := by
    by_contra h
    have h0 : π = 0 := Measure.ext_iff_singleton.mpr fun s ↦ by simpa using not_exists.mp h s
    have hone : π Set.univ = 1 := measure_univ
    simp [h0] at hone
  obtain ⟨r, hr⟩ := (Kernel.reaches_def _ _).mp (roundaboutKernel_reaches_empty net s₀)
  have hle : ((roundaboutKernel net) ^ r) s₀ {emptyRoundaboutState L} * π {s₀} ≤
      π {emptyRoundaboutState L} := by
    nth_rw 2 [← hπ.pow_comp r]
    rw [Measure.bind_apply (measurableSet_singleton _) ((roundaboutKernel net) ^ r).aemeasurable,
      ← lintegral_singleton'
        (((roundaboutKernel net) ^ r).measurable_coe (measurableSet_singleton _))]
    exact setLIntegral_le_lintegral _ _
  exact (ENNReal.mul_pos hr.ne' hs₀).trans_le hle

private lemma emptyRoundaboutState_real_pos_of_invariant (net : RingNetwork L)
    {π : Measure (RoundaboutState L)} [IsProbabilityMeasure π]
    (hπ : (roundaboutKernel net).Invariant π) :
    0 < π.real {emptyRoundaboutState L} :=
  ENNReal.toReal_pos (emptyRoundaboutState_pos_of_invariant net hπ).ne'
    (measure_ne_top π {emptyRoundaboutState L})

private lemma reachableRoundaboutSet_compl_null_of_invariant (net : RingNetwork L)
    {π : Measure (RoundaboutState L)} [IsProbabilityMeasure π]
    (hπ : (roundaboutKernel net).Invariant π) :
    π (reachableRoundaboutSet net)ᶜ = 0 := by
  refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun s hs ↦ ?_
  have htrans : (roundaboutKernel net).IsTransient s := by
    rw [Kernel.isTransient_iff]
    intro hrec
    exact hs (hrec.reaches_of_reaches (roundaboutKernel_reaches_empty net s))
  exact Kernel.Invariant.apply_singleton_eq_zero_of_isTransient _ hπ htrans

private lemma queue_step_cast_sub (s : RoundaboutState L) (η : StepNoise L) (j : Fin L) :
    (((roundaboutStep s η j).1 : ℝ) - ((s j).1 : ℝ)) +
        (if 0 < (s j).1 ∧ (s j).2 = 0 then (1 : ℝ) else 0) =
      if η.1 j then (1 : ℝ) else 0 := by
  rw [roundaboutStep_fst]
  have hle : (if 0 < (s j).1 ∧ (s j).2 = 0 then 1 else 0) ≤ (s j).1 := by
    split_ifs with h
    · exact Nat.succ_le_of_lt h.1
    · exact Nat.zero_le _
  rw [Nat.cast_add, Nat.cast_sub hle]
  split_ifs <;> simp

private lemma tendsto_zero_of_eventually_eq_const_mul_inv (C : ℝ) (f : ℕ → ℝ)
    (hf : ∀ᶠ n in atTop, f n = (n : ℝ)⁻¹ * C) :
    Tendsto f atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * C) atTop (𝓝 (0 * C)) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C
  rw [zero_mul] at hlim
  exact hlim.congr' (hf.mono fun _ h ↦ h.symm)

end EntryRateAndErgodicity

/-- For every invariant probability measure `π` of `roundaboutKernel net` and every cell `j`,
the stationary entry rate into the roundabout at cell `j` equals the external arrival probability
`net.p j`. -/
theorem stationary_entryRate_eq_arrivalProb {L : ℕ} [NeZero L] (net : RingNetwork L)
    {π : Measure (RoundaboutState L)} [IsProbabilityMeasure π]
    (hπ : (roundaboutKernel net).Invariant π) (j : Fin L) :
    π.real {s | 0 < (s j).1 ∧ (s j).2 = 0} = net.p j := by
  let R := reachableRoundaboutSet net
  have hR : MeasurableSet R := measurableSet_reachableRoundaboutSet net
  have hclosed : (roundaboutKernel net).IsClosedSet R := isClosedSet_reachableRoundaboutSet net
  let K : Kernel R R := (roundaboutKernel net).subtype hR
  have hK_markov : IsMarkovKernel K := instIsMarkovKernelRoundaboutSubtype net
  have hK_irr : K.IsIrreducible Measure.count := isIrreducible_roundaboutSubtype net
  let πs : Measure R := π.comap Subtype.val
  have hnull_c : π Rᶜ = 0 := reachableRoundaboutSet_compl_null_of_invariant net hπ
  have hae_mem : ∀ᵐ x ∂π, x ∈ Set.range (Subtype.val : R → RoundaboutState L) := by
    simpa only [Subtype.range_coe] using (ae_iff.mpr hnull_c : ∀ᵐ x ∂π, x ∈ R)
  have hπs_prob : IsProbabilityMeasure πs :=
    (MeasurableEmbedding.subtype_coe hR).isProbabilityMeasure_comap hae_mem
  have hπs_inv : K.Invariant πs :=
    (Kernel.invariant_comap_subtype_iff (roundaboutKernel net) hR hclosed π hnull_c).mpr hπ
  have hπs_map : πs.map Subtype.val = π := by
    rw [map_comap_subtype_coe hR]
    exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hnull_c)
  let P : Measure (ℕ → R) := markovChainLaw πs K
  have herg : Ergodic (shift R) P := hπs_inv.ergodic_markovChainLaw_of_isIrreducible
  let entInd : RoundaboutState L → ℝ := fun s ↦ if 0 < (s j).1 ∧ (s j).2 = 0 then 1 else 0
  let emptyInd : RoundaboutState L → ℝ := fun s ↦ if s = emptyRoundaboutState L then 1 else 0
  let stepDiff : R × R → ℝ := fun p ↦
    (((p.2).1 j).1 : ℝ) - (((p.1).1 j).1 : ℝ) + entInd (p.1).1
  let F_arr : (ℕ → R) → ℝ := fun ω ↦ stepDiff (ω 0, ω 1)
  let F_ent : (ℕ → R) → ℝ := fun ω ↦ entInd (ω 0).1
  let F_empty : (ℕ → R) → ℝ := fun ω ↦ emptyInd (ω 0).1
  have hstepDiff_ae : ∀ᵐ p ∂(πs ⊗ₘ K), |stepDiff p| ≤ 1 := by
    rw [ae_iff]
    let B : Set (R × R) := {p | ¬ |stepDiff p| ≤ 1}
    have hB_meas : MeasurableSet B := (Set.to_countable B).measurableSet
    change (πs ⊗ₘ K) B = 0
    rw [Measure.compProd_apply hB_meas]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hB_meas)).mpr
      (Eventually.of_forall fun x ↦ ?_)
    refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun y hy ↦ ?_
    by_contra hK0
    have hpos : 0 < roundaboutKernel net x.1 {y.1} := by
      rw [← Kernel.subtype_apply_singleton (roundaboutKernel net) hR x y]
      exact pos_iff_ne_zero.mpr hK0
    rw [roundaboutKernel_apply_singleton, ENNReal.ofReal_pos] at hpos
    obtain ⟨η, _, hη⟩ := exists_eq_of_innovationTransition_pos hpos (stepNoiseWeight_nonneg net)
    have hval : stepDiff (x, y) = if η.1 j then (1 : ℝ) else 0 := by
      dsimp [stepDiff, entInd]
      rw [← hη]
      exact queue_step_cast_sub x.1 η j
    have hle1 : |stepDiff (x, y)| ≤ 1 := by
      rw [hval]
      split_ifs <;> norm_num
    exact hy hle1
  have hstepDiff_int : Integrable stepDiff (πs ⊗ₘ K) :=
    Integrable.of_bound (measurable_of_countable stepDiff).aestronglyMeasurable 1
      (hstepDiff_ae.mono fun p hp ↦ by simpa [Real.norm_eq_abs] using hp)
  have hpair_law : P.map (fun ω : ℕ → R ↦ (ω 0, ω 1)) = πs ⊗ₘ K := by
    rw [markovChainLaw_map_pair_succ πs K 0, markovChainLaw_map_eval_zero]
  have hpair_meas : Measurable (fun ω : ℕ → R ↦ (ω 0, ω 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hF_arr_int : Integrable F_arr P := by
    change Integrable (stepDiff ∘ fun ω : ℕ → R ↦ (ω 0, ω 1)) P
    exact (integrable_map_measure
      (hpair_law.symm ▸ (measurable_of_countable stepDiff).aestronglyMeasurable)
      hpair_meas.aemeasurable).mp (hpair_law.symm ▸ hstepDiff_int)
  have hF_arr_exp : ∫ ω, F_arr ω ∂P = net.p j := by
    calc ∫ ω, F_arr ω ∂P
        = ∫ p, stepDiff p ∂(πs ⊗ₘ K) := by
          rw [← hpair_law, integral_map hpair_meas.aemeasurable
            (measurable_of_countable stepDiff).aestronglyMeasurable]
      _ = ∫ x : R, (∫ y : R, stepDiff (x, y) ∂(K x)) ∂πs :=
          Measure.integral_compProd hstepDiff_int
      _ = ∫ x : R, net.p j ∂πs := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          let ψ : RoundaboutState L → ℝ := fun s' ↦
            ((s' j).1 : ℝ) - ((x.1 j).1 : ℝ) + entInd x.1
          have hKx_map : (K x).map Subtype.val = roundaboutKernel net x.1 := by
            have hmk := congrArg (fun η : Kernel R (RoundaboutState L) ↦ η x)
              (Kernel.map_subtype (roundaboutKernel net) hR hclosed)
            rw [Kernel.map_apply _ measurable_subtype_coe, Kernel.comap_apply] at hmk
            exact hmk
          have hψ_ae : ∀ᵐ s' ∂(roundaboutKernel net x.1), |ψ s'| ≤ 1 := by
            filter_upwards [ae_exists_roundaboutStep_of_kernel net x.1] with s' hs'
            obtain ⟨η, rfl⟩ := hs'
            rw [show ψ (roundaboutStep x.1 η) = if η.1 j then (1 : ℝ) else 0 by
              exact queue_step_cast_sub x.1 η j]
            split_ifs <;> norm_num
          calc ∫ y : R, stepDiff (x, y) ∂(K x)
              = ∫ s' : RoundaboutState L, ψ s' ∂((K x).map Subtype.val) :=
                (integral_map measurable_subtype_coe.aemeasurable
                  (measurable_of_countable ψ).aestronglyMeasurable).symm
            _ = ∫ s' : RoundaboutState L, ψ s' ∂(roundaboutKernel net x.1) := by
                rw [hKx_map]
            _ = ∑ η : StepNoise L, stepNoiseWeight net η * ψ (roundaboutStep x.1 η) :=
                integral_roundaboutKernel_of_bounded net x.1 hψ_ae
            _ = ∑ η : StepNoise L,
                  (if η.1 j then (1 : ℝ) else 0) * stepNoiseWeight net η := by
                refine Finset.sum_congr rfl fun η _ ↦ ?_
                rw [show ψ (roundaboutStep x.1 η) = if η.1 j then (1 : ℝ) else 0 by
                  exact queue_step_cast_sub x.1 η j, mul_comm]
            _ = net.p j := sum_stepNoiseWeight_arr_indicator net j
      _ = net.p j := by simp
  have hF_ent_meas : Measurable F_ent :=
    (measurable_of_countable fun x : R ↦ entInd x.1).comp (measurable_pi_apply 0)
  have hF_ent_int : Integrable F_ent P :=
    Integrable.of_bound hF_ent_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      dsimp [F_ent, entInd]; split_ifs <;> norm_num)
  have hF_ent_exp : ∫ ω, F_ent ω ∂P = π.real {s | 0 < (s j).1 ∧ (s j).2 = 0} := by
    have hmap0 : P.map (fun ω : ℕ → R ↦ ω 0) = πs := markovChainLaw_map_eval_zero πs K
    have h1 : ∫ ω, F_ent ω ∂P = ∫ x : R, entInd x.1 ∂πs := by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_countable (fun x : R ↦ entInd x.1)).aestronglyMeasurable]
    have h2 : ∫ x : R, entInd x.1 ∂πs = ∫ s : RoundaboutState L, entInd s ∂π := by
      rw [← hπs_map, integral_map measurable_subtype_coe.aemeasurable
        (measurable_of_countable entInd).aestronglyMeasurable]
    rw [h1, h2, ← integral_indicator_one (Set.to_countable _).measurableSet]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : 0 < (s j).1 ∧ (s j).2 = 0 <;> simp [entInd, hs]
  have hF_empty_meas : Measurable F_empty :=
    (measurable_of_countable fun x : R ↦ emptyInd x.1).comp (measurable_pi_apply 0)
  have hF_empty_int : Integrable F_empty P :=
    Integrable.of_bound hF_empty_meas.aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      dsimp [F_empty, emptyInd]; split_ifs <;> norm_num)
  have hF_empty_exp : ∫ ω, F_empty ω ∂P = π.real {emptyRoundaboutState L} := by
    have hmap0 : P.map (fun ω : ℕ → R ↦ ω 0) = πs := markovChainLaw_map_eval_zero πs K
    have h1 : ∫ ω, F_empty ω ∂P = ∫ x : R, emptyInd x.1 ∂πs := by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_of_countable (fun x : R ↦ emptyInd x.1)).aestronglyMeasurable]
    have h2 : ∫ x : R, emptyInd x.1 ∂πs = ∫ s : RoundaboutState L, emptyInd s ∂π := by
      rw [← hπs_map, integral_map measurable_subtype_coe.aemeasurable
        (measurable_of_countable emptyInd).aestronglyMeasurable]
    rw [h1, h2, ← integral_indicator_one (measurableSet_singleton _)]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s = emptyRoundaboutState L <;> simp [emptyInd, hs]
  have hae_all : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ birkhoffAverage ℝ (shift R) F_arr n ω) atTop (𝓝 (net.p j)) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ (shift R) F_ent n ω) atTop
        (𝓝 (π.real {s | 0 < (s j).1 ∧ (s j).2 = 0})) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ (shift R) F_empty n ω) atTop
        (𝓝 (π.real {emptyRoundaboutState L})) := by
    have h1 := herg.ae_tendsto_birkhoffAverage_integral hF_arr_int
    have h2 := herg.ae_tendsto_birkhoffAverage_integral hF_ent_int
    have h3 := herg.ae_tendsto_birkhoffAverage_integral hF_empty_int
    rw [hF_arr_exp] at h1
    rw [hF_ent_exp] at h2
    rw [hF_empty_exp] at h3
    filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3 using ⟨hω1, hω2, hω3⟩
  have hnonempty : ∃ ω : ℕ → R,
      Tendsto (fun n ↦ birkhoffAverage ℝ (shift R) F_arr n ω) atTop (𝓝 (net.p j)) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ (shift R) F_ent n ω) atTop
        (𝓝 (π.real {s | 0 < (s j).1 ∧ (s j).2 = 0})) ∧
      Tendsto (fun n ↦ birkhoffAverage ℝ (shift R) F_empty n ω) atTop
        (𝓝 (π.real {emptyRoundaboutState L})) := hae_all.exists
  obtain ⟨ω, hω_arr, hω_ent, hω_empty⟩ := hnonempty
  have htele (n : ℕ) :
      birkhoffSum (shift R) F_arr n ω =
        (((ω n).1 j).1 : ℝ) - (((ω 0).1 j).1 : ℝ) + birkhoffSum (shift R) F_ent n ω := by
    induction n with
    | zero => simp [birkhoffSum_zero_apply]
    | succ n ih =>
      rw [birkhoffSum_succ_apply, ih, birkhoffSum_succ_apply]
      have h0 : ((shift R)^[n] ω) 0 = ω n := by simp [shift_iterate_apply]
      have h1 : ((shift R)^[n] ω) 1 = ω (n + 1) := by simp [shift_iterate_apply, add_comm]
      have hF : F_arr ((shift R)^[n] ω) =
          (((ω (n + 1)).1 j).1 : ℝ) - (((ω n).1 j).1 : ℝ) + F_ent ((shift R)^[n] ω) := by
        dsimp only [F_arr, stepDiff, F_ent]
        rw [h0, h1]
      rw [hF]
      ring
  have hq_lim :
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (((ω n).1 j).1 : ℝ)) atTop
        (𝓝 (net.p j - π.real {s | 0 < (s j).1 ∧ (s j).2 = 0})) := by
    have hsub := hω_arr.sub hω_ent
    have hcongr :
        (fun n ↦ birkhoffAverage ℝ (shift R) F_arr n ω - birkhoffAverage ℝ (shift R) F_ent n ω) =
          fun n : ℕ ↦ (n : ℝ)⁻¹ * (((ω n).1 j).1 : ℝ) - (n : ℝ)⁻¹ * (((ω 0).1 j).1 : ℝ) := by
      ext n
      change (n : ℝ)⁻¹ * birkhoffSum (shift R) F_arr n ω -
          (n : ℝ)⁻¹ * birkhoffSum (shift R) F_ent n ω = _
      rw [htele n]
      ring
    rw [hcongr] at hsub
    have h0lim : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (((ω 0).1 j).1 : ℝ)) atTop (𝓝 0) :=
      tendsto_zero_of_eventually_eq_const_mul_inv (((ω 0).1 j).1 : ℝ) _
        (Eventually.of_forall fun _ ↦ rfl)
    simpa only [add_zero, sub_add_cancel] using hsub.add h0lim
  have hfreq_empty : ∀ N : ℕ, ∃ n ≥ N, (ω n).1 = emptyRoundaboutState L := by
    by_contra hno
    push Not at hno
    obtain ⟨N, hN⟩ := hno
    have hconst (n : ℕ) (hn : N ≤ n) :
        birkhoffSum (shift R) F_empty n ω = birkhoffSum (shift R) F_empty N ω := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction m with
      | zero => simp
      | succ m ih =>
        rw [← add_assoc, birkhoffSum_succ_apply, ih (Nat.le_add_right N m)]
        have hshift0 : ((shift R)^[N + m] ω) 0 = ω (N + m) := by simp [shift_iterate_apply]
        have hne : (ω (N + m)).1 ≠ emptyRoundaboutState L := hN (N + m) (Nat.le_add_right N m)
        have hF0 : F_empty ((shift R)^[N + m] ω) = 0 := by
          dsimp [F_empty, emptyInd]
          rw [hshift0]
          simp [hne]
        rw [hF0, add_zero]
    have havg0 : Tendsto (fun n ↦ birkhoffAverage ℝ (shift R) F_empty n ω) atTop (𝓝 0) := by
      refine tendsto_zero_of_eventually_eq_const_mul_inv (birkhoffSum (shift R) F_empty N ω) _ ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      change (n : ℝ)⁻¹ * birkhoffSum (shift R) F_empty n ω = _
      rw [hconst n hn]
    have heq0 : π.real {emptyRoundaboutState L} = 0 := tendsto_nhds_unique hω_empty havg0
    exact (emptyRoundaboutState_real_pos_of_invariant net hπ).ne' heq0
  have hdiff0 : net.p j - π.real {s | 0 < (s j).1 ∧ (s j).2 = 0} = 0 := by
    rw [Metric.tendsto_atTop] at hq_lim
    by_contra hne
    have hε : 0 < |net.p j - π.real {s | 0 < (s j).1 ∧ (s j).2 = 0}| := abs_pos.mpr hne
    obtain ⟨N, hN⟩ := hq_lim _ hε
    obtain ⟨n, hnN, hn_empty⟩ := hfreq_empty N
    have hdist := hN n hnN
    have hq0 : ((ω n).1 j).1 = 0 := by simp [hn_empty, emptyRoundaboutState_apply]
    rw [hq0, Nat.cast_zero, mul_zero, Real.dist_eq, zero_sub, abs_neg] at hdist
    exact lt_irrefl _ hdist
  linarith

section MainTheorems

/-- For every invariant probability measure `π` of `roundaboutKernel net`, the marginal probability
that cell `i` is in state `c` equals `marginalStationaryProb net i c`. -/
theorem marginal_stationary_distribution_of_invariant {L : ℕ} [NeZero L] (net : RingNetwork L)
    {π : Measure (RoundaboutState L)} [IsProbabilityMeasure π]
    (hπ : (roundaboutKernel net).Invariant π) (i : Fin L) (c : Fin (L + 1)) :
    π.real {s | (s i).2 = c} = marginalStationaryProb net i c := by
  induction c using Fin.cases with
  | zero =>
    let A : Fin (L + 1) → Set (RoundaboutState L) := fun c' ↦ {s | (s i).2 = c'}
    have hdisj : Set.Pairwise ((Finset.univ : Finset (Fin (L + 1))) : Set (Fin (L + 1)))
        (Disjoint on A) := by
      intro c₁ _ c₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro s hs₁ hs₂
      exact hne (hs₁.symm.trans hs₂)
    have hunion : (⋃ c' ∈ (Finset.univ : Finset (Fin (L + 1))), A c') = Set.univ := by
      ext s
      simp [A]
    have hsum1 : ∑ c' : Fin (L + 1), π.real (A c') = 1 := by
      rw [← measureReal_biUnion_finset hdisj fun c' _ ↦ (Set.to_countable _).measurableSet]
      simpa only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true] using
        (congrArg π.real hunion).trans probReal_univ
    rw [Fin.sum_univ_succ] at hsum1
    have hsucc (j : Fin L) : π.real (A j.succ) = b net i j * net.p j := by
      rw [stationary_cell_prob_eq_b_mul_entryRate net hπ i j,
        stationary_entryRate_eq_arrivalProb net hπ j]
    simp_rw [hsucc] at hsum1
    rw [marginalStationaryProb_zero]
    change π.real (A 0) = _
    linarith
  | succ j =>
    rw [marginalStationaryProb_succ, stationary_cell_prob_eq_b_mul_entryRate net hπ i j,
      stationary_entryRate_eq_arrivalProb net hπ j]

-- `\label{Prop: marginal distribution}` (`Stability1_9_sec3.tex:76-81`).
/-- If the stochastic ring network `net` is stable, then `roundaboutKernel net` admits a unique
invariant probability measure `π`, and for every cell `i : Fin L` and cell state `c : Fin (L + 1)`,
the marginal stationary probability `π.real {s | (s i).2 = c}` equals
`marginalStationaryProb net i c`. -/
theorem marginal_stationary_distribution {L : ℕ} [NeZero L] (net : RingNetwork L)
    (hstab : net.IsStable) :
    ∃! π : Measure (RoundaboutState L),
      IsProbabilityMeasure π ∧ (roundaboutKernel net).Invariant π ∧
        ∀ (i : Fin L) (c : Fin (L + 1)),
          π.real {s | (s i).2 = c} = marginalStationaryProb net i c := by
  obtain ⟨π, ⟨hπ_prob, hπ_inv⟩, huniq⟩ := ((tfae_isStable net).out 1 5).mp hstab
  refine ⟨π, ⟨hπ_prob, hπ_inv, fun i c ↦
    marginal_stationary_distribution_of_invariant net hπ_inv i c⟩, ?_⟩
  rintro π' ⟨hπ'_prob, hπ'_inv, _⟩
  exact huniq π' ⟨hπ'_prob, hπ'_inv⟩

-- `\label{Prop: necessity main theorem}` (`Stability1_9_sec3.tex:237-240`).
/-- If the stochastic ring network `net` is stable, then `net.p i < marginalStationaryProb net i 0`
for every cell `i : Fin L`. -/
theorem necessity_of_stability_condition {L : ℕ} [NeZero L] (net : RingNetwork L)
    (hstab : net.IsStable) :
    ∀ i : Fin L, net.p i < marginalStationaryProb net i 0 := by
  obtain ⟨π, hπ_prob, hπ_inv⟩ := ((tfae_isStable net).out 1 4).mp hstab
  intro i
  let E : Set (RoundaboutState L) := {s | 0 < (s i).1 ∧ (s i).2 = 0}
  let Z : Set (RoundaboutState L) := {s | (s i).1 = 0 ∧ (s i).2 = 0}
  let C : Set (RoundaboutState L) := {s | (s i).2 = 0}
  have hZ_meas : MeasurableSet Z := (Set.to_countable Z).measurableSet
  have hdisj : Disjoint E Z := by
    rw [Set.disjoint_left]
    intro s hsE hsZ
    have h0 : 0 < (s i).1 := hsE.1
    have h1 : (s i).1 = 0 := hsZ.1
    omega
  have hunion : C = E ∪ Z := by
    ext s
    simp only [C, E, Z, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hs
      rcases Nat.eq_zero_or_pos (s i).1 with h0 | hpos
      · exact Or.inr ⟨h0, hs⟩
      · exact Or.inl ⟨hpos, hs⟩
    · rintro (⟨_, hs⟩ | ⟨_, hs⟩) <;> exact hs
  have hsum_real : π.real C = π.real E + π.real Z := by
    rw [hunion, measureReal_union hdisj hZ_meas]
  have hC_eq : π.real C = marginalStationaryProb net i 0 :=
    marginal_stationary_distribution_of_invariant net hπ_inv i 0
  have hE_eq : π.real E = net.p i := stationary_entryRate_eq_arrivalProb net hπ_inv i
  have hZ_pos : 0 < π.real Z := by
    have hsub : {emptyRoundaboutState L} ⊆ Z := by
      intro s hs
      rw [Set.mem_singleton_iff] at hs
      subst hs
      simp [Z, emptyRoundaboutState_apply]
    exact (emptyRoundaboutState_real_pos_of_invariant net hπ_inv).trans_le
      (measureReal_mono hsub (measure_ne_top π Z))
  linarith

/-- Explicit offered-load form of the necessary stability condition: stability of `net` implies
`net.p i < 1 - ∑ j : Fin L, b net i j * net.p j` for every cell `i : Fin L`. -/
theorem necessity_of_stability_condition_eq {L : ℕ} [NeZero L] (net : RingNetwork L)
    (hstab : net.IsStable) :
    ∀ i : Fin L, net.p i < 1 - ∑ j : Fin L, b net i j * net.p j := by
  simpa only [marginalStationaryProb_zero] using necessity_of_stability_condition net hstab

end MainTheorems

end Papers.arxiv_2206_07006
