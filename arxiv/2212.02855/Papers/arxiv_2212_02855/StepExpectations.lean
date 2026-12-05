module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xilin Zhang and Wang Chi Cheung,
   "Online Resource Allocation for Reusable Resources", arXiv:2212.02855 (v1, iMWU_v7.tex),
   https://arxiv.org/abs/2212.02855.
   Original paper copyright (c) 2022 Xilin Zhang and Wang Chi Cheung, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2212_02855.PhaseCouplingBridges

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Step-Measure Integration and Conditional Expectations

This module proves the phase-`q` conditional expectation factorizations of coupled iMWU outcomes
given `historySigma (inst.phaseStart q)` for Zhang and Cheung (`arXiv:2212.02855v1`,
Section 4.2):

- `AllocationInstance.condExp_hatReward_ae_eq`: conditional expectation of `hatReward` given
  `historySigma (inst.phaseStart q)`.
- `AllocationInstance.condExp_hatActiveUsage_ae_eq`: conditional expectation of lagged active usage
  under `hatUsage`/`hatDuration` given `historySigma (inst.phaseStart q)`.

## Source correspondence

- `iMWU_v7.tex` (`arXiv:2212.02855v1`):
  - Section 4.2 (`lines 554–560`, `602–608`): conditional expectation of coupled reward and active
    resource usage given `\mathcal{H}(\tau^{(q-1)})`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2212_02855

namespace AllocationInstance

section ConditionalExpectations

variable {I_r I_c J K : Type*}

private lemma measurable_pi_custom {Ω ι : Type*} {α : ι → Type*} {mΩ : MeasurableSpace Ω}
    [∀ i, MeasurableSpace (α i)] {f : Ω → ∀ i, α i}
    (hf : ∀ i, Measurable[mΩ] (fun ω ↦ f ω i)) : Measurable[mΩ] f := by
  rw [measurable_iff_comap_le, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine iSup_le fun i ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact (hf i).comap_le

private lemma measurable_prod_of_finite_left {D α β : Type*} [Finite D] [MeasurableSpace D]
    [MeasurableSingletonClass D] [MeasurableSpace α] [MeasurableSpace β]
    {f : D × α → β} (hf : ∀ d, Measurable (fun a ↦ f (d, a))) : Measurable f := by
  intro S hS
  have heq : f ⁻¹' S = ⋃ d : D, ({d} : Set D) ×ˢ ((fun a ↦ f (d, a)) ⁻¹' S) := by
    ext ⟨d, a⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun d ↦ (MeasurableSet.singleton d).prod (hf d hS)

private lemma integral_unitUniform_stepVirtualIdx (N : ℕ) (hN : 1 ≤ N) (s : Fin N) :
    ∫ u : ℝ, (if min (Nat.floor (max u 0 * (N : ℝ))) (N - 1) = s.1 then (1 : ℝ) else 0)
      ∂unitUniformMeasure = 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let idx : ℝ → ℕ := fun u ↦ min (Nat.floor (max u 0 * (N : ℝ))) (N - 1)
  have h_ae : (fun u : ℝ ↦ if idx u = s.1 then (1 : ℝ) else 0) =ᵐ[unitUniformMeasure]
      (Set.Ico ((s.1 : ℝ) / N) ((s.1 + 1 : ℝ) / N)).indicator (1 : ℝ → ℝ) := by
    by_cases hs : s.1 + 1 < N
    · filter_upwards [ae_mem_Icc_unitUniformMeasure] with u hu
      have hiff : idx u = s.1 ↔
          (s.1 : ℝ) / N ≤ u ∧ u < ((s.1 + 1 : ℕ) : ℝ) / N := by
        dsimp only [idx]
        constructor
        · intro heq
          have hfl : Nat.floor (max u 0 * (N : ℝ)) = s.1 := by omega
          have h1 : (s.1 : ℝ) ≤ max u 0 * (N : ℝ) := by
            rw [← hfl]; exact Nat.floor_le (by positivity)
          have h2 : max u 0 * (N : ℝ) < (s.1 + 1 : ℕ) := by
            rw [← hfl]; exact Nat.lt_succ_floor _
          rw [max_eq_left hu.1] at h1 h2
          exact ⟨(div_le_iff₀ hNpos).mpr h1, (lt_div_iff₀ hNpos).mpr h2⟩
        · rintro ⟨h1, h2⟩
          have hfl1 : s.1 ≤ Nat.floor (max u 0 * (N : ℝ)) := by
            rw [Nat.le_floor_iff (by positivity), max_eq_left hu.1]
            exact (div_le_iff₀ hNpos).mp h1
          have hfl2 : Nat.floor (max u 0 * (N : ℝ)) < s.1 + 1 := by
            rw [Nat.floor_lt (by positivity), max_eq_left hu.1]
            exact (lt_div_iff₀ hNpos).mp h2
          have hfl : Nat.floor (max u 0 * (N : ℝ)) = s.1 := by omega
          rw [hfl]; exact min_eq_left (by omega)
      push_cast at hiff ⊢
      by_cases hmem : u ∈ Set.Ico ((s.1 : ℝ) / N) ((s.1 + 1 : ℝ) / N)
      · rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hmem) h]; rfl
      · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hmem]
    · have hs_eq : s.1 = N - 1 := by have := s.isLt; omega
      have hnot1 : ∀ᵐ u : ℝ ∂unitUniformMeasure, u ≠ 1 := by
        rw [ae_iff, unitUniformMeasure_def]
        have hnull : volume.restrict (Set.Icc (0 : ℝ) 1) {(1 : ℝ)} = 0 :=
          le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans_eq (by simp))
        exact measure_mono_null (fun x hx ↦ by simpa using hx) hnull
      have hs1_eq : ((s.1 : ℝ) + 1) / N = 1 := by
        rw [hs_eq, Nat.cast_sub hN, Nat.cast_one, sub_add_cancel, div_self hNpos.ne']
      filter_upwards [ae_mem_Icc_unitUniformMeasure, hnot1] with u hu hu1
      have hiff : idx u = s.1 ↔ (s.1 : ℝ) / N ≤ u := by
        dsimp only [idx]
        rw [hs_eq]
        constructor
        · intro heq
          have hge : N - 1 ≤ Nat.floor (max u 0 * (N : ℝ)) := by omega
          rw [Nat.le_floor_iff (by positivity), max_eq_left hu.1] at hge
          rw [div_le_iff₀ hNpos]; exact hge
        · intro hle
          have hge : N - 1 ≤ Nat.floor (max u 0 * (N : ℝ)) := by
            rw [Nat.le_floor_iff (by positivity), max_eq_left hu.1]
            exact (div_le_iff₀ hNpos).mp hle
          exact min_eq_right hge
      have hmem_Ico : u ∈ Set.Ico ((s.1 : ℝ) / N) ((s.1 + 1 : ℝ) / N) ↔ (s.1 : ℝ) / N ≤ u := by
        rw [hs1_eq]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_ne hu.2 hu1⟩⟩
      by_cases hmem : (s.1 : ℝ) / N ≤ u
      · rw [Set.indicator_of_mem (hmem_Ico.mpr hmem),
          ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hmem) h]; rfl
      · rw [Set.indicator_of_notMem (mt hmem_Ico.mp hmem),
          ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hmem]
  rw [integral_congr_ae h_ae, integral_indicator_one measurableSet_Ico, Measure.real,
    unitUniformMeasure_Ico (by positivity)
      (div_le_one_of_le₀ (by exact_mod_cast s.isLt) hNpos.le)]
  rw [ENNReal.toReal_ofReal (by
    rw [sub_nonneg]; exact div_le_div_of_nonneg_right (by linarith) hNpos.le)]
  ring

private lemma integral_unitUniform_le (pAcc : ℝ) (hp0 : 0 ≤ pAcc) (hp1 : pAcc ≤ 1) :
    ∫ u : ℝ, (if u ≤ pAcc then (1 : ℝ) else 0) ∂unitUniformMeasure = pAcc := by
  have heq : (fun u : ℝ ↦ if u ≤ pAcc then (1 : ℝ) else 0) =
      (Set.Iic pAcc).indicator (1 : ℝ → ℝ) := by
    ext u; by_cases h : u ≤ pAcc <;> simp [h]
  rw [heq, integral_indicator_one measurableSet_Iic, Measure.real, unitUniformMeasure_Iic hp1,
    ENNReal.toReal_ofReal hp0]

private lemma integrable_stepMeasure_term [Fintype J] [Fintype K]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular] (q : ℕ) (pAcc : ℝ)
    (w : Fin (inst.phaseHalf q) → PMF (I_r ⊕ I_c)) (κ : PMF (I_r ⊕ I_c) → J → K)
    {h : Outcome I_r I_c → ℝ} (hh_meas : Measurable h) {B : ℝ}
    (hh_bdd : ∀ j k, ∀ᵐ u ∂(inst.outcomeDist j k), |h u| ≤ B)
    (j : J) (s : Fin (inst.phaseHalf q)) :
    Integrable (fun y : StepSample I_r I_c J K ↦
      ({j} : Set J).indicator (fun _ ↦ (1 : ℝ)) y.1 *
        (h (y.2.1 (j, κ (w s) j)) *
          ((if min (Nat.floor (max y.2.2.1 0 * (inst.phaseHalf q : ℝ))) (inst.phaseHalf q - 1) =
              s.1 then (1 : ℝ) else 0) *
            (if y.2.2.2 ≤ pAcc then (1 : ℝ) else 0)))) inst.stepMeasure := by
  have hint_j : Integrable (({j} : Set J).indicator (fun _ ↦ (1 : ℝ)))
      inst.arrivalProb.toMeasure :=
    (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
  have hint_tbl : Integrable (fun tbl : J × K → Outcome I_r I_c ↦ h (tbl (j, κ (w s) j)))
      (Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2) := by
    classical
    change Integrable (h ∘ fun tbl : J × K → Outcome I_r I_c ↦ tbl (j, κ (w s) j)) _
    rw [← integrable_map_measure hh_meas.aestronglyMeasurable
      (measurable_pi_apply (j, κ (w s) j)).aemeasurable, Measure.pi_map_eval]
    simp only [measure_univ, Finset.prod_const_one, one_smul]
    refine Integrable.of_bound hh_meas.aestronglyMeasurable B ?_
    filter_upwards [hh_bdd j (κ (w s) j)] with u hu
    simpa [Real.norm_eq_abs] using hu
  have hint_u₁ : Integrable (fun u₁ : ℝ ↦
      if min (Nat.floor (max u₁ 0 * (inst.phaseHalf q : ℝ))) (inst.phaseHalf q - 1) = s.1
      then (1 : ℝ) else 0) unitUniformMeasure :=
    Integrable.of_bound (Measurable.ite ((Nat.measurable_floor.comp
      ((Measurable.max measurable_id measurable_const).mul measurable_const)).min
      measurable_const (MeasurableSet.singleton s.1))
      measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  have hint_u₂ : Integrable (fun u₂ : ℝ ↦ if u₂ ≤ pAcc then (1 : ℝ) else 0)
      unitUniformMeasure :=
    Integrable.of_bound (Measurable.ite (measurable_id measurableSet_Iic)
      measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)
  rw [stepMeasure_def]
  exact Integrable.mul_prod hint_j (Integrable.mul_prod hint_tbl
    (Integrable.mul_prod hint_u₁ hint_u₂))

private lemma integral_stepMeasure_accept_tilde [Fintype J] [Fintype K]
    [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (q : ℕ) (pAcc : ℝ) (hp0 : 0 ≤ pAcc) (hp1 : pAcc ≤ 1)
    (w : Fin (inst.phaseHalf q) → PMF (I_r ⊕ I_c)) (κ : PMF (I_r ⊕ I_c) → J → K)
    {h : Outcome I_r I_c → ℝ} (hh_meas : Measurable h) {B : ℝ}
    (hh_bdd : ∀ j k, ∀ᵐ u ∂(inst.outcomeDist j k), |h u| ≤ B) :
    ∫ y : StepSample I_r I_c J K,
      (if y.2.2.2 ≤ pAcc then (1 : ℝ) else 0) *
        h (y.2.1 (y.1, κ (w (inst.stepVirtualIdx q y)) y.1)) ∂inst.stepMeasure =
      pAcc * ((∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
        ∫ u : Outcome I_r I_c, h u ∂(inst.outcomeDist j (κ (w s) j))) /
          (inst.phaseHalf q : ℝ)) := by
  have hNpos : 1 ≤ inst.phaseHalf q := inst.one_le_phaseHalf q
  let T : J → Fin (inst.phaseHalf q) → StepSample I_r I_c J K → ℝ := fun j s y ↦
    ({j} : Set J).indicator (fun _ ↦ (1 : ℝ)) y.1 *
      (h (y.2.1 (j, κ (w s) j)) *
        ((if min (Nat.floor (max y.2.2.1 0 * (inst.phaseHalf q : ℝ))) (inst.phaseHalf q - 1) =
            s.1 then (1 : ℝ) else 0) *
          (if y.2.2.2 ≤ pAcc then (1 : ℝ) else 0)))
  have hsplit : (fun y : StepSample I_r I_c J K ↦
      (if y.2.2.2 ≤ pAcc then (1 : ℝ) else 0) *
        h (y.2.1 (y.1, κ (w (inst.stepVirtualIdx q y)) y.1))) =
      fun y ↦ ∑ j : J, ∑ s : Fin (inst.phaseHalf q), T j s y := by
    ext y
    rw [Finset.sum_eq_single y.1
      (fun j _ hj ↦ Finset.sum_eq_zero fun s _ ↦ by
        simp only [T, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hj.symm), zero_mul])
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single (inst.stepVirtualIdx q y)
      (fun s _ hs ↦ by
        have hne : min (Nat.floor (max y.2.2.1 0 * (inst.phaseHalf q : ℝ)))
            (inst.phaseHalf q - 1) ≠ (s : ℕ) :=
          fun heq ↦ hs (Fin.ext heq).symm
        simp only [T, ite_eq_right_iff.mpr fun heq ↦ absurd heq hne, zero_mul, mul_zero])
      (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)]
    dsimp only [T]
    simp [stepVirtualIdx_val, mul_comm]
  have hint_T : ∀ j s, Integrable (T j s) inst.stepMeasure :=
    fun j s ↦ integrable_stepMeasure_term inst q pAcc w κ hh_meas hh_bdd j s
  rw [hsplit, integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun s _ ↦ hint_T j s]
  have hcalc : ∀ j : J, (∫ y, ∑ s : Fin (inst.phaseHalf q), T j s y ∂inst.stepMeasure) =
      ∑ s : Fin (inst.phaseHalf q), (inst.arrivalProb j).toReal *
        ((∫ u, h u ∂(inst.outcomeDist j (κ (w s) j))) * ((1 / (inst.phaseHalf q : ℝ)) * pAcc)) :=
    fun j ↦ by
      rw [integral_finsetSum _ fun s _ ↦ hint_T j s]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hprod1 : (∫ y : StepSample I_r I_c J K, T j s y ∂inst.stepMeasure) =
          (∫ j' : J, ({j} : Set J).indicator (fun _ ↦ (1 : ℝ)) j' ∂inst.arrivalProb.toMeasure) *
            ∫ x : (J × K → Outcome I_r I_c) × ℝ × ℝ, h (x.1 (j, κ (w s) j)) *
              ((if min (Nat.floor (max x.2.1 0 * (inst.phaseHalf q : ℝ)))
                  (inst.phaseHalf q - 1) = s.1 then (1 : ℝ) else 0) *
                (if x.2.2 ≤ pAcc then (1 : ℝ) else 0))
              ∂((Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2).prod
                (unitUniformMeasure.prod unitUniformMeasure)) := by
        rw [stepMeasure_def]
        exact integral_prod_mul (μ := inst.arrivalProb.toMeasure)
          (ν := (Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2).prod
            (unitUniformMeasure.prod unitUniformMeasure))
          (fun j' : J ↦ ({j} : Set J).indicator (fun _ ↦ (1 : ℝ)) j')
          (fun x : (J × K → Outcome I_r I_c) × ℝ × ℝ ↦ h (x.1 (j, κ (w s) j)) *
            ((if min (Nat.floor (max x.2.1 0 * (inst.phaseHalf q : ℝ)))
                (inst.phaseHalf q - 1) = s.1 then (1 : ℝ) else 0) *
              (if x.2.2 ≤ pAcc then (1 : ℝ) else 0)))
      have hprod2 : (∫ x : (J × K → Outcome I_r I_c) × ℝ × ℝ, h (x.1 (j, κ (w s) j)) *
            ((if min (Nat.floor (max x.2.1 0 * (inst.phaseHalf q : ℝ)))
                (inst.phaseHalf q - 1) = s.1 then (1 : ℝ) else 0) *
              (if x.2.2 ≤ pAcc then (1 : ℝ) else 0))
            ∂((Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2).prod
              (unitUniformMeasure.prod unitUniformMeasure))) =
          (∫ tbl : J × K → Outcome I_r I_c, h (tbl (j, κ (w s) j))
            ∂(Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2)) *
          ∫ u : ℝ × ℝ,
            (if min (Nat.floor (max u.1 0 * (inst.phaseHalf q : ℝ)))
                (inst.phaseHalf q - 1) = s.1 then (1 : ℝ) else 0) *
              (if u.2 ≤ pAcc then (1 : ℝ) else 0)
            ∂(unitUniformMeasure.prod unitUniformMeasure) :=
        integral_prod_mul (μ := Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2)
          (ν := unitUniformMeasure.prod unitUniformMeasure)
          (fun tbl : J × K → Outcome I_r I_c ↦ h (tbl (j, κ (w s) j)))
          (fun u : ℝ × ℝ ↦ (if min (Nat.floor (max u.1 0 * (inst.phaseHalf q : ℝ)))
              (inst.phaseHalf q - 1) = s.1 then (1 : ℝ) else 0) *
            (if u.2 ≤ pAcc then (1 : ℝ) else 0))
      have hprod3 : (∫ u : ℝ × ℝ,
            (if min (Nat.floor (max u.1 0 * (inst.phaseHalf q : ℝ)))
                (inst.phaseHalf q - 1) = s.1 then (1 : ℝ) else 0) *
              (if u.2 ≤ pAcc then (1 : ℝ) else 0)
            ∂(unitUniformMeasure.prod unitUniformMeasure)) =
          (∫ u₁ : ℝ, if min (Nat.floor (max u₁ 0 * (inst.phaseHalf q : ℝ)))
              (inst.phaseHalf q - 1) = s.1 then (1 : ℝ) else 0 ∂unitUniformMeasure) *
          (∫ u₂ : ℝ, if u₂ ≤ pAcc then (1 : ℝ) else 0 ∂unitUniformMeasure) :=
        integral_prod_mul (μ := unitUniformMeasure) (ν := unitUniformMeasure)
          (fun u₁ : ℝ ↦ if min (Nat.floor (max u₁ 0 * (inst.phaseHalf q : ℝ)))
            (inst.phaseHalf q - 1) = s.1 then (1 : ℝ) else 0)
          (fun u₂ : ℝ ↦ if u₂ ≤ pAcc then (1 : ℝ) else 0)
      have hj_int : ∫ j' : J, ({j} : Set J).indicator (fun _ ↦ (1 : ℝ)) j'
          ∂inst.arrivalProb.toMeasure = (inst.arrivalProb j).toReal := by
        change ∫ j' : J, ({j} : Set J).indicator (1 : J → ℝ) j' ∂inst.arrivalProb.toMeasure = _
        rw [integral_indicator_one MeasurableSet.of_discrete, Measure.real,
          inst.arrivalProb.toMeasure_apply_singleton j MeasurableSet.of_discrete]
      have htbl_int : ∫ tbl : J × K → Outcome I_r I_c, h (tbl (j, κ (w s) j))
          ∂(Measure.pi fun p : J × K ↦ inst.outcomeDist p.1 p.2) =
          ∫ u : Outcome I_r I_c, h u ∂(inst.outcomeDist j (κ (w s) j)) := by
        classical
        change ∫ tbl : J × K → Outcome I_r I_c, h (tbl (j, κ (w s) j)) ∂_ = _
        rw [← integral_map (measurable_pi_apply (j, κ (w s) j)).aemeasurable
          hh_meas.aestronglyMeasurable, Measure.pi_map_eval]
        simp [measure_univ]
      rw [hprod1, hprod2, hprod3, hj_int, htbl_int,
        integral_unitUniform_stepVirtualIdx (inst.phaseHalf q) hNpos s,
        integral_unitUniform_le pAcc hp0 hp1]
  simp_rw [hcalc, div_eq_mul_inv, one_mul]
  rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma condExp_acceptCoin_mul_tildeOutcome_ae_eq [Fintype I_r] [Nonempty I_r] [Fintype I_c]
    [Nonempty I_c] [Fintype J] [Fintype K] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) (δ η : ℝ) {q τ : ℕ}
    (hδη : 0 ≤ inst.barEpsD δ q + η)
    (ht1 : inst.phaseStart q ≤ τ) (ht2 : τ < inst.phaseEnd q)
    {h : Outcome I_r I_c → ℝ} (hh_meas : Measurable h) {B : ℝ}
    (hh_bdd : ∀ j k, ∀ᵐ u ∂(inst.outcomeDist j k), |h u| ≤ B) :
    inst.pathMeasure[fun ω ↦
        (if inst.acceptCoinFlag δ η q τ ω then (1 : ℝ) else 0) *
          h (tildeOutcome inst κ δ τ ω) |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      =ᵐ[inst.pathMeasure] fun ω ↦ (1 / (1 + inst.barEpsD δ q + η)) *
        ((∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
          ∫ u : Outcome I_r I_c, h u ∂(inst.outcomeDist j (κ (inst.virtualWeight κ δ q ω s.1) j))) /
          (inst.phaseHalf q : ℝ)) := by
  classical
  set pAcc : ℝ := 1 / (1 + inst.barEpsD δ q + η)
  have hp0 : 0 ≤ pAcc := div_nonneg zero_le_one (by linarith)
  have hp1 : pAcc ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  let X : SamplePath I_r I_c J K → (Fin (inst.phaseStart q) → J) := inst.phasePrefixArr q
  have hX : Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K)
      (inst.phaseStart q)] X := measurable_pi_custom fun r ↦ by
    have hstep : Measurable[historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K)
        (inst.phaseStart q)] (fun ω : SamplePath I_r I_c J K ↦ ω r.1) := by
      rw [historySigma_def]
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := fun s (ω : SamplePath I_r I_c J K) ↦ ω s) (Set.mem_Iio.mpr r.isLt)
    exact measurable_fst.comp hstep
  let Y : SamplePath I_r I_c J K → StepSample I_r I_c J K := fun ω ↦ ω τ
  have hY : Measurable Y := measurable_pi_apply τ
  have hIndep : Indep (MeasurableSpace.comap Y inferInstance)
      (historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q))
      inst.pathMeasure := by
    have hdisj : Disjoint ({τ} : Set ℕ) (Set.Iio (inst.phaseStart q)) := by
      rw [Set.disjoint_singleton_left]; exact fun h ↦ absurd (Set.mem_Iio.mp h) (not_lt.mpr ht1)
    have hb := TauCeti.Probability.indep_blockSigma_of_disjoint
      inst.iIndepFun_stepEval measurable_pi_apply hdisj
    have hsing : TauCeti.Probability.blockSigma (fun s (ω : SamplePath I_r I_c J K) ↦ ω s)
        ({τ} : Set ℕ) = MeasurableSpace.comap (fun ω : SamplePath I_r I_c J K ↦ ω τ)
          inferInstance := by
      simp [TauCeti.Probability.blockSigma_def]
    rw [← historySigma_def, hsing] at hb
    exact hb
  let f : (Fin (inst.phaseStart q) → J) × StepSample I_r I_c J K → ℝ := fun p ↦
    (if p.2.2.2.2 ≤ pAcc then (1 : ℝ) else 0) * h (inst.tildeOutcomeStep κ δ q p.1 p.2)
  have hf_meas : Measurable f := by
    refine measurable_prod_of_finite_left fun arr ↦ ?_
    have hcoin : Measurable (fun y : StepSample I_r I_c J K ↦
        if y.2.2.2 ≤ pAcc then (1 : ℝ) else 0) :=
      Measurable.ite ((measurable_snd.comp (measurable_snd.comp measurable_snd)) measurableSet_Iic)
        measurable_const measurable_const
    let idx : StepSample I_r I_c J K → J × Fin (inst.phaseHalf q) :=
      fun y ↦ (y.1, inst.stepVirtualIdx q y)
    have hidx : Measurable idx := by
      refine measurable_fst.prodMk ?_
      have h1 : Measurable (fun y : StepSample I_r I_c J K ↦
          min (Nat.floor (max y.2.2.1 0 * (inst.phaseHalf q : ℝ))) (inst.phaseHalf q - 1)) :=
        (Nat.measurable_floor.comp ((Measurable.max
          (measurable_fst.comp (measurable_snd.comp measurable_snd)) measurable_const).mul
          measurable_const)).min measurable_const
      intro S _
      have heq : inst.stepVirtualIdx q ⁻¹' S =
          (fun y ↦ (inst.stepVirtualIdx q y).1) ⁻¹' (Fin.val '' S) := by
        ext y; exact Fin.val_injective.mem_set_image.symm
      rw [heq]; exact h1 MeasurableSet.of_discrete
    have htilde : Measurable (fun y : StepSample I_r I_c J K ↦
        h (inst.tildeOutcomeStep κ δ q arr y)) := by
      intro S hS
      have heq : (fun y : StepSample I_r I_c J K ↦
          h (inst.tildeOutcomeStep κ δ q arr y)) ⁻¹' S =
          ⋃ d : J × Fin (inst.phaseHalf q), (idx ⁻¹' {d}) ∩
            ((fun y : StepSample I_r I_c J K ↦ h (y.2.1 (d.1,
              κ (inst.virtualWeight κ δ q (inst.phasePrefixPad q arr) d.2.1) d.1))) ⁻¹' S) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
        refine ⟨fun hy ↦ ⟨idx y, rfl, ?_⟩, ?_⟩
        · dsimp only [idx] at hy ⊢
          rwa [tildeOutcomeStep_def] at hy
        · rintro ⟨d, hd, hy⟩
          have hd1 : y.1 = d.1 := congrArg Prod.fst hd
          have hd2 : inst.stepVirtualIdx q y = d.2 := congrArg Prod.snd hd
          rw [tildeOutcomeStep_def, hd1, hd2]
          exact hy
      rw [heq]
      exact MeasurableSet.iUnion fun d ↦
        (hidx (MeasurableSet.singleton d)).inter
          ((hh_meas.comp ((measurable_pi_apply (d.1, κ (inst.virtualWeight κ δ q
            (inst.phasePrefixPad q arr) d.2.1) d.1)).comp
            (measurable_fst.comp measurable_snd))) hS)
    exact hcoin.mul htilde
  have hf_int : Integrable (fun ω ↦ f (X ω, Y ω)) inst.pathMeasure := by
    have hmeas_ω : Measurable (fun ω ↦ f (X ω, Y ω)) :=
      hf_meas.comp ((hX.mono (historySigma_le _) le_rfl).prodMk hY)
    have h_ae_bdd : ∀ᵐ ω ∂inst.pathMeasure, |f (X ω, Y ω)| ≤ max B 0 := by
      have hstep_bdd : ∀ᵐ ω ∂inst.pathMeasure, ∀ j k, |h (outcomeRV τ j k ω)| ≤ B := by
        rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
        have hae := hh_bdd j k
        rw [← inst.map_outcomeRV τ j k] at hae
        exact ae_of_ae_map (measurable_outcomeRV τ j k).aemeasurable hae
      filter_upwards [hstep_bdd] with ω hω
      dsimp only [f, Y, X]
      rw [tildeOutcomeStep_def]
      split_ifs
      · rw [one_mul]
        have h1 := hω ((ω τ).1) (κ (inst.virtualWeight κ δ q
          (inst.phasePrefixPad q (inst.phasePrefixArr q ω))
          (inst.stepVirtualIdx q (ω τ)).1) (ω τ).1)
        rw [outcomeRV_def] at h1
        exact h1.trans (le_max_left _ _)
      · rw [zero_mul, abs_zero]; exact le_max_right _ _
    exact Integrable.of_mem_Icc (-(max B 0)) (max B 0) hmeas_ω.aemeasurable
      (h_ae_bdd.mono fun ω hω ↦ abs_le.mp hω)
  have heq_rv : (fun ω ↦ (if inst.acceptCoinFlag δ η q τ ω then (1 : ℝ) else 0) *
      h (tildeOutcome inst κ δ τ ω)) = fun ω ↦ f (X ω, Y ω) := by
    ext ω
    dsimp only [f, X, Y]
    rw [inst.tildeOutcomeStep_eq κ δ ht1 ht2 ω, ← inst.stepAcceptFlag_eq_acceptCoinFlag δ η q τ ω]
    have hiff : inst.stepAcceptFlag δ η q (ω τ) = true ↔ (ω τ).2.2.2 ≤ pAcc :=
      inst.stepAcceptFlag_eq_true_iff δ η q (ω τ)
    by_cases hle : (ω τ).2.2.2 ≤ pAcc
    · have ht := hiff.mpr hle
      simp [ht, ite_eq_left_iff.mpr fun h' ↦ absurd hle h']
    · have hfl : inst.stepAcceptFlag δ η q (ω τ) = false :=
        Bool.eq_false_iff.mpr fun h' ↦ hle (hiff.mp h')
      simp [hfl, ite_eq_right_iff.mpr fun h' ↦ absurd h' hle]
  rw [heq_rv]
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    (historySigma_le _) hX hY hIndep hf_meas.stronglyMeasurable hf_int
  refine hce.trans (ae_of_all _ fun ω ↦ ?_)
  rw [inst.map_stepEval τ]
  let w₁ : Fin (inst.phaseHalf q) → PMF (I_r ⊕ I_c) := fun s ↦
    inst.virtualWeight κ δ q (inst.phasePrefixPad q (X ω)) s.1
  have hint_step := inst.integral_stepMeasure_accept_tilde q pAcc hp0 hp1 w₁ κ hh_meas hh_bdd
  have hw : w₁ = fun s ↦ inst.virtualWeight κ δ q ω s.1 := funext fun s ↦
    (inst.virtualWeight_eq_phasePrefixPad κ δ q s.1 s.isLt.le ω).symm
  have hlhs : (∫ y : StepSample I_r I_c J K, f (X ω, y) ∂inst.stepMeasure) =
      ∫ y : StepSample I_r I_c J K, (if y.2.2.2 ≤ pAcc then (1 : ℝ) else 0) *
        h (y.2.1 (y.1, κ (w₁ (inst.stepVirtualIdx q y)) y.1)) ∂inst.stepMeasure := rfl
  dsimp only
  rw [hlhs, hint_step, hw]

theorem condExp_hatReward_ae_eq [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (hη : 0 ≤ η)
    {q t : ℕ} (ht1 : inst.phaseStart q ≤ t) (ht2 : t < inst.phaseEnd q) (i : I_r) :
    inst.pathMeasure[hatReward inst κ warmup δ η t i |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      =ᵐ[inst.pathMeasure] fun ω ↦
        (1 / (1 + inst.barEpsD δ q + η)) *
          ((∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
            inst.expectedReward i j (κ (inst.virtualWeight κ δ q ω s.1) j)) /
              (inst.phaseHalf q : ℝ)) := by
  have hδη : 0 ≤ inst.barEpsD δ q + η := add_nonneg (inst.barEpsD_nonneg δ q) hη
  have h_ae : hatReward inst κ warmup δ η t i =ᵐ[inst.pathMeasure] fun ω ↦
      (if inst.acceptCoinFlag δ η q t ω then (1 : ℝ) else 0) *
        (tildeOutcome inst κ δ t ω).1 i := by
    filter_upwards [ae_hatReward_eq_acceptCoin_mul_tildeReward inst κ warmup δ η ht1 ht2 i]
      with ω hω
    simpa [tildeOutcome_def, tildeReward_def, policyReward_def, policyOutcome_def] using hω
  have hce := condExp_acceptCoin_mul_tildeOutcome_ae_eq inst κ δ η hδη ht1 ht2
    (h := fun u : Outcome I_r I_c ↦ u.1 i) (measurable_outcome_reward i) (B := inst.wMax)
    (fun j k ↦ (AllocationInstance.IsRegular.reward_mem_Icc j k i).mono fun u hu ↦
      abs_le.mpr ⟨by linarith [hu.1, AllocationInstance.IsRegular.wMax_nonneg (inst := inst)],
        hu.2⟩)
  refine (condExp_congr_ae h_ae).trans ?_
  simpa only [expectedReward_def] using hce

theorem condExp_hatActiveUsage_ae_eq [Fintype I_r] [Nonempty I_r] [Fintype I_c] [Nonempty I_c]
    [Fintype J] [Fintype K] [MeasurableSpace J] [DiscreteMeasurableSpace J]
    (inst : AllocationInstance I_r I_c J K) [inst.IsRegular]
    (κ : PMF (I_r ⊕ I_c) → J → K) (warmup : K) (δ η : ℝ) (hη : 0 ≤ η)
    {q τ lag : ℕ} (ht1 : inst.phaseStart q ≤ τ) (ht2 : τ < inst.phaseEnd q)
    (hlag : 1 ≤ lag) (i : I_c) :
    inst.pathMeasure[fun ω ↦ hatUsage inst κ warmup δ η τ i ω *
        (if lag ≤ hatDuration inst κ warmup δ η τ i ω then (1 : ℝ) else 0) |
        historySigma (I_r := I_r) (I_c := I_c) (J := J) (K := K) (inst.phaseStart q)]
      =ᵐ[inst.pathMeasure] fun ω ↦
        (1 / (1 + inst.barEpsD δ q + η)) *
          ((∑ s : Fin (inst.phaseHalf q), ∑ j : J, (inst.arrivalProb j).toReal *
            inst.activeUsageProb i j (κ (inst.virtualWeight κ δ q ω s.1) j) lag) /
              (inst.phaseHalf q : ℝ)) := by
  have hδη : 0 ≤ inst.barEpsD δ q + η := add_nonneg (inst.barEpsD_nonneg δ q) hη
  have h_ae : (fun ω ↦ hatUsage inst κ warmup δ η τ i ω *
      (if lag ≤ hatDuration inst κ warmup δ η τ i ω then (1 : ℝ) else 0)) =ᵐ[inst.pathMeasure]
      fun ω ↦ (if inst.acceptCoinFlag δ η q τ ω then (1 : ℝ) else 0) *
        ((tildeOutcome inst κ δ τ ω).2.1 i *
          (if lag ≤ (tildeOutcome inst κ δ τ ω).2.2 i then (1 : ℝ) else 0)) := by
    filter_upwards [ae_hatUsage_eq_acceptCoin_mul_tildeUsage inst κ warmup δ η ht1 ht2 i,
      ae_hatDuration_eq_acceptCoin_mul_tildeDuration inst κ warmup δ η ht1 ht2 i] with ω hu hd
    rw [hu, hd]
    cases inst.acceptCoinFlag δ η q τ ω
    · simp [show ¬ lag ≤ 0 by omega]
    · simp only [tildeOutcome_def, tildeUsage_def, tildeDuration_def, policyUsage_def,
        policyDuration_def, policyOutcome_def, ↓reduceIte, one_mul]
      by_cases hlag' :
          lag ≤ (outcomeRV τ (arrivalRV τ ω) (tildeAction inst κ δ τ ω) ω).2.2 i <;>
        simp [hlag']
  have hmeas : Measurable (fun u : Outcome I_r I_c ↦
      u.2.1 i * (if lag ≤ u.2.2 i then (1 : ℝ) else 0)) :=
    (measurable_outcome_usage i).mul
      (Measurable.ite ((measurable_outcome_duration i)
        (MeasurableSet.of_discrete (s := Set.Ici lag))) measurable_const measurable_const)
  have hce := condExp_acceptCoin_mul_tildeOutcome_ae_eq inst κ δ η hδη ht1 ht2 hmeas
    (B := inst.aMax)
    (fun j k ↦ (AllocationInstance.IsRegular.usage_mem_Icc j k i).mono fun u hu ↦ by
      split_ifs
      · rw [mul_one]; exact abs_le.mpr ⟨by
          linarith [hu.1, AllocationInstance.IsRegular.aMax_nonneg (inst := inst)], hu.2⟩
      · rw [mul_zero, abs_zero]; exact AllocationInstance.IsRegular.aMax_nonneg)
  refine (condExp_congr_ae h_ae).trans ?_
  simpa only [activeUsageProb_def] using hce

end ConditionalExpectations

end AllocationInstance

end Papers.arxiv_2212_02855
