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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2202_13576.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Sample Complexity Lower Bound for KL Divergence Testing

This module formalizes the sample complexity lower bound for KL divergence testing in Appendix A
of Parikshit Gopalan, Nina Narodytska, Omer Reingold, Vatsal Sharan, and Udi Wieder, *"KL
Divergence Estimation with Multi-group Attribution"* (`arXiv:2202.13576v1`):

1. **Joint i.i.d. sample law** (`arxiv_app.tex`, line 28): `Papers.arxiv_2202_13576.sampleLaw`,
   representing the product distribution `P^{\otimes m} \otimes R^{\otimes m}` over `m` i.i.d.
   samples from `P` and `m` i.i.d. samples from `R`, together with its singleton mass formula
   `Papers.arxiv_2202_13576.sampleLaw_real_singleton`.
2. **Birthday-paradox sample complexity lower bound** (`\label{lem:impossibility}`,
   `arxiv_app.tex`, lines 24–35): for any finite domain `α` with `2 ≤ Fintype.card α` and any
   likelihood-ratio bound `t ≥ 3`, distinguishing `klDivReal R P = 0` from
   `klDivReal R P ≥ Real.log t / 10` with success probability at least `2 / 3` from `m` i.i.d.
   samples from `P` and `m` i.i.d. samples from `R` (under `0 < P(x)` and `R(x) / P(x) ≤ t`)
   requires `Real.sqrt (Fintype.card α / 12) ≤ m`
   (`Papers.arxiv_2202_13576.kl_testing_randomized_sample_lower_bound` and
   `Papers.arxiv_2202_13576.kl_testing_sample_lower_bound`).
3. **Sharpness counterexamples for `0 < t < 1` and `|X| = 1`**: explicit `0`-sample witnesses
   (`Papers.arxiv_2202_13576.kl_testing_counterexample_lt_one` and
   `Papers.arxiv_2202_13576.kl_testing_counterexample_card_one`) showing why `t > 1` (specifically
   `t ≥ 3` in the paper's `(2/t) U + (1 - 2/t) P` mixture construction) and `|X| ≥ 2` are
   necessary.

## Main declarations

* `Papers.arxiv_2202_13576.sampleLaw`, `Papers.arxiv_2202_13576.sampleLaw_real_singleton`
* `Papers.arxiv_2202_13576.kl_testing_randomized_sample_lower_bound`,
  `Papers.arxiv_2202_13576.kl_testing_sample_lower_bound`
* `Papers.arxiv_2202_13576.kl_testing_counterexample_lt_one`,
  `Papers.arxiv_2202_13576.kl_testing_counterexample_card_one`

## Source correspondence

* `arxiv_app.tex`: `\label{lem:impossibility}` (lines 24–35).
-/

public section

open MeasureTheory ProbabilityTheory Real Set Function InformationTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2202_13576

/-! ### Joint i.i.d. sample law `P^{\otimes m} \otimes R^{\otimes m}` -/

section SampleLaw

/-- Joint law `(P^{\otimes m}) \otimes (R^{\otimes m})` of `m` i.i.d. samples from `P` and `m`
i.i.d. samples from `R` (`arxiv_app.tex`, line 28). -/
noncomputable def sampleLaw {α : Type*} [MeasurableSpace α] (m : ℕ) (P R : Measure α) :
    Measure ((Fin m → α) × (Fin m → α)) :=
  (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ R)

/-- Definitional unfolding of `sampleLaw`. -/
theorem sampleLaw_def {α : Type*} [MeasurableSpace α] (m : ℕ) (P R : Measure α) :
    sampleLaw m P R = (Measure.pi fun _ : Fin m ↦ P).prod (Measure.pi fun _ : Fin m ↦ R) := by
  rfl

/-- `sampleLaw m P R` is a probability measure whenever `P` and `R` are probability measures. -/
instance isProbabilityMeasure_sampleLaw {α : Type*} [MeasurableSpace α] (m : ℕ) (P R : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] :
    IsProbabilityMeasure (sampleLaw m P R) := by
  rw [sampleLaw_def]
  infer_instance

private lemma toReal_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    (∏ i ∈ s, f i).toReal = ∏ i ∈ s, (f i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.toReal_mul, ih]

/-- Singleton probability of a sample pair `(x, y)` under `sampleLaw m P R`. -/
theorem sampleLaw_real_singleton {α : Type*} [MeasurableSpace α]
    (m : ℕ) (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (s : (Fin m → α) × (Fin m → α)) :
    (sampleLaw m P R).real {s} =
      (∏ j : Fin m, P.real {s.1 j}) * (∏ j : Fin m, R.real {s.2 j}) := by
  have hsing : ({s} : Set ((Fin m → α) × (Fin m → α))) =
      ({s.1} : Set (Fin m → α)) ×ˢ ({s.2} : Set (Fin m → α)) := by
    ext ⟨x, y⟩
    simp [Prod.ext_iff]
  rw [sampleLaw_def, Measure.real, hsing, Measure.prod_prod, Measure.pi_singleton,
    Measure.pi_singleton, ENNReal.toReal_mul, toReal_finset_prod, toReal_finset_prod]
  rfl

end SampleLaw

/-! ### Birthday-paradox lower bound (`\label{lem:impossibility}`) -/

section ImpossibilityLowerBound

private noncomputable def discreteMeasure {α : Type*} [MeasurableSpace α]
    (w : α → ℝ) : Measure α :=
  Measure.count.withDensity fun x ↦ ENNReal.ofReal (w x)

private lemma discreteMeasure_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (x : α) :
    discreteMeasure w {x} = ENNReal.ofReal (w x) := by
  rw [discreteMeasure, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton, Measure.count_singleton, mul_one]

private lemma discreteMeasure_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw : ∀ x, 0 ≤ w x) (x : α) :
    (discreteMeasure w).real {x} = w x := by
  simp [Measure.real, discreteMeasure_singleton, ENNReal.toReal_ofReal (hw x)]

private lemma isProbabilityMeasure_discreteMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (w : α → ℝ) (hw_nn : ∀ x, 0 ≤ w x)
    (hw_sum : ∑ x : α, w x = 1) :
    IsProbabilityMeasure (discreteMeasure w) where
  measure_univ := by
    rw [discreteMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      lintegral_fintype]
    simp only [Measure.count_singleton, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hw_nn x), hw_sum, ENNReal.ofReal_one]

private noncomputable def leftElem {α : Type*} [Fintype α] (i : Fin (Fintype.card α / 2)) : α :=
  (Fintype.equivFin α).symm ⟨2 * i.1, by omega⟩

private noncomputable def rightElem {α : Type*} [Fintype α] (i : Fin (Fintype.card α / 2)) : α :=
  (Fintype.equivFin α).symm ⟨2 * i.1 + 1, by omega⟩

private noncomputable def pairIdx {α : Type*} [Fintype α] (x : α) :
    Option (Fin (Fintype.card α / 2)) :=
  if h : (Fintype.equivFin α x).1 < 2 * (Fintype.card α / 2) then
    some ⟨(Fintype.equivFin α x).1 / 2, by omega⟩
  else
    none

private lemma pairIdx_leftElem {α : Type*} [Fintype α] (i : Fin (Fintype.card α / 2)) :
    pairIdx (leftElem i) = some i := by
  have hlt : 2 * i.1 < 2 * (Fintype.card α / 2) := by omega
  simp [pairIdx, leftElem, hlt]

private lemma pairIdx_rightElem {α : Type*} [Fintype α] (i : Fin (Fintype.card α / 2)) :
    pairIdx (rightElem i) = some i := by
  have hlt : 2 * i.1 + 1 < 2 * (Fintype.card α / 2) := by omega
  have hdiv : (2 * i.1 + 1) / 2 = i.1 := by omega
  simp [pairIdx, rightElem, hlt, hdiv]

private lemma leftElem_ne_rightElem {α : Type*} [Fintype α] (i : Fin (Fintype.card α / 2)) :
    leftElem i ≠ rightElem i := by
  intro h
  have h1 := congrArg (Fintype.equivFin α) h
  simp only [leftElem, rightElem, Equiv.apply_symm_apply, Fin.mk.injEq] at h1
  omega

private lemma eq_leftElem_or_rightElem_of_pairIdx_eq_some {α : Type*} [Fintype α]
    {x : α} {i : Fin (Fintype.card α / 2)} (hx : pairIdx x = some i) :
    x = leftElem i ∨ x = rightElem i := by
  unfold pairIdx at hx
  split_ifs at hx with hlt
  simp only [Option.some.injEq] at hx
  have hdiv : (Fintype.equivFin α x).1 / 2 = i.1 := congrArg Fin.val hx
  have hcases : (Fintype.equivFin α x).1 = 2 * i.1 ∨
      (Fintype.equivFin α x).1 = 2 * i.1 + 1 := by omega
  rcases hcases with heven | hodd
  · left
    apply (Fintype.equivFin α).injective
    simp [leftElem, Fin.ext_iff, heven]
  · right
    apply (Fintype.equivFin α).injective
    simp [rightElem, Fin.ext_iff, hodd]

private lemma sum_univ_pair_split {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ x : α, f x) =
      (∑ i : Fin (Fintype.card α / 2), (f (leftElem i) + f (rightElem i))) +
        (if h : 2 * (Fintype.card α / 2) < Fintype.card α then
          f ((Fintype.equivFin α).symm ⟨2 * (Fintype.card α / 2), h⟩)
        else 0) := by
  classical
  rw [← (Fintype.equivFin α).symm.sum_comp]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun m : Fin (Fintype.card α) ↦ m.1 < 2 * (Fintype.card α / 2))]
  congr 1
  · let g : Fin (Fintype.card α / 2) × Bool → Fin (Fintype.card α) := fun p ↦
      ⟨2 * p.1.1 + if p.2 then 0 else 1, by
        rcases p with ⟨i, b⟩
        have hi : i.1 < Fintype.card α / 2 := i.2
        cases b <;> simp <;> omega⟩
    have hbij : ∑ p : Fin (Fintype.card α / 2) × Bool, f ((Fintype.equivFin α).symm (g p)) =
        ∑ m ∈ Finset.univ.filter (fun m : Fin (Fintype.card α) ↦ m.1 < 2 * (Fintype.card α / 2)),
          f ((Fintype.equivFin α).symm m) := by
      refine Finset.sum_bij (fun p _ ↦ g p) ?_ ?_ ?_ ?_
      · rintro ⟨i, b⟩ _
        have hi : i.1 < Fintype.card α / 2 := i.2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
        cases b <;> simp
        omega
      · rintro ⟨i₁, b₁⟩ _ ⟨i₂, b₂⟩ _ hp
        simp only [g, Fin.mk.injEq] at hp
        cases b₁ <;> cases b₂
        · have h1 : i₁.1 = i₂.1 :=
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
              (Nat.add_right_cancel (hp : 2 * i₁.1 + 1 = 2 * i₂.1 + 1))
          exact Prod.ext (Fin.ext h1) rfl
        · have hmod := congrArg (· % 2) (hp : 2 * i₁.1 + 1 = 2 * i₂.1)
          simp at hmod
        · have hmod := congrArg (· % 2) (hp : 2 * i₁.1 = 2 * i₂.1 + 1)
          simp at hmod
        · have h1 : i₁.1 = i₂.1 :=
            Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hp : 2 * i₁.1 = 2 * i₂.1)
          exact Prod.ext (Fin.ext h1) rfl
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨(⟨m.1 / 2, by omega⟩, decide (m.1 % 2 = 0)), Finset.mem_univ _, ?_⟩
        ext
        simp only [g]
        by_cases hmod : m.1 % 2 = 0 <;> simp [hmod] <;> omega
      · intro _ _; rfl
    rw [← hbij, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    simp [g, leftElem, rightElem]
  · by_cases hodd : 2 * (Fintype.card α / 2) < Fintype.card α
    · simp only [hodd, ↓reduceDIte]
      have hfilt : Finset.univ.filter (fun m : Fin (Fintype.card α) ↦
          ¬ m.1 < 2 * (Fintype.card α / 2)) = {⟨2 * (Fintype.card α / 2), hodd⟩} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
    · simp only [hodd, ↓reduceDIte]
      have hfilt : Finset.univ.filter (fun m : Fin (Fintype.card α) ↦
          ¬ m.1 < 2 * (Fintype.card α / 2)) = ∅ := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Finset.notMem_empty,
          iff_false]
        omega
      rw [hfilt, Finset.sum_empty]

private noncomputable def hardUniformWeight {α : Type*} [Fintype α] : α → ℝ :=
  fun _ ↦ 1 / (Fintype.card α : ℝ)

private noncomputable def hardPWeight {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool) (x : α) : ℝ :=
  match pairIdx x with
  | none => 1 / (Fintype.card α : ℝ)
  | some i =>
      if decide (x = leftElem i) = σ i then
        (2 / (Fintype.card α : ℝ)) * (1 - 1 / t)
      else
        (2 / (Fintype.card α : ℝ)) * (1 / t)

private noncomputable def hardRWeight {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool) (x : α) : ℝ :=
  match pairIdx x with
  | none => 1 / (Fintype.card α : ℝ)
  | some i =>
      if decide (x = leftElem i) = σ i then
        (2 / (Fintype.card α : ℝ)) * (1 / t)
      else
        (2 / (Fintype.card α : ℝ)) * (1 - 1 / t)

private lemma hardUniformWeight_nonneg {α : Type*} [Fintype α] (x : α) :
    0 ≤ hardUniformWeight x := by
  unfold hardUniformWeight; positivity

private lemma hardPWeight_pos {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 2 ≤ Fintype.card α) {t : ℝ} (ht : 3 ≤ t)
    (σ : Fin (Fintype.card α / 2) → Bool) (x : α) :
    0 < hardPWeight t σ x := by
  have hn_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have ht_pos : 0 < t := by linarith
  have h1t : 0 < 1 - 1 / t := by
    have : 1 / t ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) ht
    linarith
  cases hidx : pairIdx x with
  | none =>
      simp only [hardPWeight, hidx]
      positivity
  | some i =>
      simp only [hardPWeight, hidx]
      split_ifs <;> positivity

private lemma hardRWeight_pos {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 2 ≤ Fintype.card α) {t : ℝ} (ht : 3 ≤ t)
    (σ : Fin (Fintype.card α / 2) → Bool) (x : α) :
    0 < hardRWeight t σ x := by
  have hn_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have ht_pos : 0 < t := by linarith
  have h1t : 0 < 1 - 1 / t := by
    have : 1 / t ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) ht
    linarith
  cases hidx : pairIdx x with
  | none =>
      simp only [hardRWeight, hidx]
      positivity
  | some i =>
      simp only [hardRWeight, hidx]
      split_ifs <;> positivity

private lemma hardPWeight_pair_sum {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool) (i : Fin (Fintype.card α / 2)) :
    hardPWeight t σ (leftElem i) + hardPWeight t σ (rightElem i) =
      2 / (Fintype.card α : ℝ) := by
  have hne : decide (rightElem i = leftElem i) = false :=
    decide_eq_false (leftElem_ne_rightElem i).symm
  simp only [hardPWeight, pairIdx_leftElem, pairIdx_rightElem, decide_true, hne]
  cases σ i <;> simp <;> ring

private lemma hardRWeight_pair_sum {α : Type*} [Fintype α] [DecidableEq α]
    (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool) (i : Fin (Fintype.card α / 2)) :
    hardRWeight t σ (leftElem i) + hardRWeight t σ (rightElem i) =
      2 / (Fintype.card α : ℝ) := by
  have hne : decide (rightElem i = leftElem i) = false :=
    decide_eq_false (leftElem_ne_rightElem i).symm
  simp only [hardRWeight, pairIdx_leftElem, pairIdx_rightElem, decide_true, hne]
  cases σ i <;> simp <;> ring

private lemma hardUniformWeight_sum {α : Type*} [Fintype α] (hn : 2 ≤ Fintype.card α) :
    ∑ x : α, hardUniformWeight x = 1 := by
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α ≠ 0)
  simp [hardUniformWeight, hn_ne]

private lemma hardPWeight_sum {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 2 ≤ Fintype.card α) (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool) :
    ∑ x : α, hardPWeight t σ x = 1 := by
  rw [sum_univ_pair_split]
  simp_rw [hardPWeight_pair_sum]
  have hodd : ∀ h : 2 * (Fintype.card α / 2) < Fintype.card α,
      hardPWeight t σ ((Fintype.equivFin α).symm ⟨2 * (Fintype.card α / 2), h⟩) =
        1 / (Fintype.card α : ℝ) := by
    intro h
    have hidx : pairIdx ((Fintype.equivFin α).symm ⟨2 * (Fintype.card α / 2), h⟩) = none := by
      simp [pairIdx]
    simp [hardPWeight, hidx]
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α ≠ 0)
  by_cases h : 2 * (Fintype.card α / 2) < Fintype.card α
  · simp only [h, ↓reduceDIte, hodd h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : 2 * (Fintype.card α / 2) + 1 = Fintype.card α := by omega
    have hcardR : (2 : ℝ) * (Fintype.card α / 2 : ℕ) + 1 = Fintype.card α := by exact_mod_cast hcard
    field_simp [hn_ne]
    linarith
  · simp only [h, ↓reduceDIte]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
    have hcard : 2 * (Fintype.card α / 2) = Fintype.card α := by omega
    have hcardR : (2 : ℝ) * (Fintype.card α / 2 : ℕ) = Fintype.card α := by exact_mod_cast hcard
    field_simp [hn_ne]
    linarith

private lemma hardRWeight_sum {α : Type*} [Fintype α] [DecidableEq α]
    (hn : 2 ≤ Fintype.card α) (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool) :
    ∑ x : α, hardRWeight t σ x = 1 := by
  rw [sum_univ_pair_split]
  simp_rw [hardRWeight_pair_sum]
  have hodd : ∀ h : 2 * (Fintype.card α / 2) < Fintype.card α,
      hardRWeight t σ ((Fintype.equivFin α).symm ⟨2 * (Fintype.card α / 2), h⟩) =
        1 / (Fintype.card α : ℝ) := by
    intro h
    have hidx : pairIdx ((Fintype.equivFin α).symm ⟨2 * (Fintype.card α / 2), h⟩) = none := by
      simp [pairIdx]
    simp [hardRWeight, hidx]
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α ≠ 0)
  by_cases h : 2 * (Fintype.card α / 2) < Fintype.card α
  · simp only [h, ↓reduceDIte, hodd h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcard : 2 * (Fintype.card α / 2) + 1 = Fintype.card α := by omega
    have hcardR : (2 : ℝ) * (Fintype.card α / 2 : ℕ) + 1 = Fintype.card α := by exact_mod_cast hcard
    field_simp [hn_ne]
    linarith
  · simp only [h, ↓reduceDIte]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
    have hcard : 2 * (Fintype.card α / 2) = Fintype.card α := by omega
    have hcardR : (2 : ℝ) * (Fintype.card α / 2 : ℕ) = Fintype.card α := by exact_mod_cast hcard
    field_simp [hn_ne]
    linarith

private noncomputable def hardUniform {α : Type*} [Fintype α] [MeasurableSpace α] :
    Measure α :=
  discreteMeasure hardUniformWeight

private noncomputable def hardP {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool) : Measure α :=
  discreteMeasure (hardPWeight t σ)

private noncomputable def hardR {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool) : Measure α :=
  discreteMeasure (hardRWeight t σ)

private lemma isProbabilityMeasure_hardUniform {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α) :
    IsProbabilityMeasure (hardUniform : Measure α) :=
  isProbabilityMeasure_discreteMeasure hardUniformWeight hardUniformWeight_nonneg
    (hardUniformWeight_sum hn)

private lemma isProbabilityMeasure_hardP {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α)
    {t : ℝ} (ht : 3 ≤ t) (σ : Fin (Fintype.card α / 2) → Bool) :
    IsProbabilityMeasure (hardP t σ) :=
  isProbabilityMeasure_discreteMeasure _ (fun x ↦ (hardPWeight_pos hn ht σ x).le)
    (hardPWeight_sum hn t σ)

private lemma isProbabilityMeasure_hardR {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α)
    {t : ℝ} (ht : 3 ≤ t) (σ : Fin (Fintype.card α / 2) → Bool) :
    IsProbabilityMeasure (hardR t σ) :=
  isProbabilityMeasure_discreteMeasure _ (fun x ↦ (hardRWeight_pos hn ht σ x).le)
    (hardRWeight_sum hn t σ)

private lemma hardR_div_hardP_le {α : Type*} [Fintype α] [DecidableEq α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α) {t : ℝ} (ht : 3 ≤ t)
    (σ : Fin (Fintype.card α / 2) → Bool) (x : α) :
    (hardR t σ).real {x} / (hardP t σ).real {x} ≤ t := by
  rw [hardR, hardP,
    discreteMeasure_real_singleton _ (fun y ↦ (hardRWeight_pos hn ht σ y).le),
    discreteMeasure_real_singleton _ (fun y ↦ (hardPWeight_pos hn ht σ y).le)]
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α ≠ 0)
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t - 1 := by linarith
  cases hidx : pairIdx x with
  | none =>
      simp only [hardRWeight, hardPWeight, hidx]
      have : (1 / (Fintype.card α : ℝ)) / (1 / (Fintype.card α : ℝ)) = 1 :=
        div_self (by positivity)
      linarith
  | some i =>
      simp only [hardRWeight, hardPWeight, hidx]
      by_cases hcond : decide (x = leftElem i) = σ i
      · simp only [hcond, ↓reduceIte]
        have hratio :
            ((2 / (Fintype.card α : ℝ)) * (1 / t)) /
              ((2 / (Fintype.card α : ℝ)) * (1 - 1 / t)) = 1 / (t - 1) := by
          field_simp [hn_ne, ht_pos.ne', ht1_pos.ne']
        rw [hratio]
        have : 1 / (t - 1) ≤ 1 := by
          rw [div_le_one ht1_pos]
          linarith
        linarith
      · simp only [hcond, ↓reduceIte]
        have hratio :
            ((2 / (Fintype.card α : ℝ)) * (1 - 1 / t)) /
              ((2 / (Fintype.card α : ℝ)) * (1 / t)) = t - 1 := by
          field_simp [hn_ne, ht_pos.ne', ht1_pos.ne']
        rw [hratio]
        linarith

private lemma log_le_twenty_log_sub_one {t : ℝ} (ht : 3 ≤ t) :
    9 * Real.log t ≤ 20 * Real.log (t - 1) := by
  have ht_pos : 0 < t := by linarith
  have hu_ge : 2 ≤ t - 1 := by linarith
  have hu_pos : 0 < t - 1 := by linarith
  have h1 : t ≤ (3 / 2) * (t - 1) := by linarith
  have h2 : t ^ 9 ≤ ((3 / 2) * (t - 1)) ^ 9 := pow_le_pow_left₀ ht_pos.le h1 9
  have h3 : ((3 / 2) * (t - 1)) ^ 9 = (19683 / 512) * (t - 1) ^ 9 := by ring
  have h4 : (2 : ℝ) ^ 11 ≤ (t - 1) ^ 11 := pow_le_pow_left₀ (by norm_num) hu_ge 11
  have hu9_nn : 0 ≤ (t - 1) ^ 9 := pow_nonneg hu_pos.le 9
  have h5 : (19683 / 512) * (t - 1) ^ 9 ≤ (t - 1) ^ 11 * (t - 1) ^ 9 := by
    nlinarith
  have h6 : (t - 1) ^ 11 * (t - 1) ^ 9 = (t - 1) ^ 20 := by ring
  have hpow : t ^ 9 ≤ (t - 1) ^ 20 := by linarith
  have hlog := Real.log_le_log (pow_pos ht_pos 9) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma klDivReal_hardR_hardP_ge {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α)
    {t : ℝ} (ht : 3 ≤ t) (σ : Fin (Fintype.card α / 2) → Bool) :
    Real.log t / 10 ≤ klDivReal (hardR t σ) (hardP t σ) := by
  have : IsProbabilityMeasure (hardP t σ) := isProbabilityMeasure_hardP hn ht σ
  have : IsProbabilityMeasure (hardR t σ) := isProbabilityMeasure_hardR hn ht σ
  have hP_ne : ∀ x : α, hardP t σ {x} ≠ 0 := fun x h0 ↦ by
    have hpos := hardPWeight_pos hn ht σ x
    have hreal : (hardP t σ).real {x} = 0 := by simp [Measure.real, h0]
    rw [hardP, discreteMeasure_real_singleton _ (fun y ↦ (hardPWeight_pos hn ht σ y).le)]
      at hreal
    linarith
  rw [klDivReal_eq_sum_log_singleton (hardR t σ) (hardP t σ) hP_ne]
  simp_rw [hardR, hardP,
    discreteMeasure_real_singleton _ (fun y ↦ (hardRWeight_pos hn ht σ y).le),
    discreteMeasure_real_singleton _ (fun y ↦ (hardPWeight_pos hn ht σ y).le)]
  rw [sum_univ_pair_split]
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α ≠ 0)
  have ht_pos : 0 < t := by linarith
  have ht1_pos : 0 < t - 1 := by linarith
  have hpair : ∀ i : Fin (Fintype.card α / 2),
      hardRWeight t σ (leftElem i) *
        Real.log (hardRWeight t σ (leftElem i) / hardPWeight t σ (leftElem i)) +
      hardRWeight t σ (rightElem i) *
        Real.log (hardRWeight t σ (rightElem i) / hardPWeight t σ (rightElem i)) =
      (2 / (Fintype.card α : ℝ)) * (1 - 2 / t) * Real.log (t - 1) := by
    intro i
    have hne : decide (rightElem i = leftElem i) = false :=
      decide_eq_false (leftElem_ne_rightElem i).symm
    simp only [hardRWeight, hardPWeight, pairIdx_leftElem, pairIdx_rightElem, decide_true, hne]
    have hr1 :
        ((2 / (Fintype.card α : ℝ)) * (1 / t)) /
          ((2 / (Fintype.card α : ℝ)) * (1 - 1 / t)) = (t - 1)⁻¹ := by
      field_simp [hn_ne, ht_pos.ne', ht1_pos.ne']
    have hr2 :
        ((2 / (Fintype.card α : ℝ)) * (1 - 1 / t)) /
          ((2 / (Fintype.card α : ℝ)) * (1 / t)) = t - 1 := by
      field_simp [hn_ne, ht_pos.ne', ht1_pos.ne']
    cases hσ : σ i
    · simp only [Bool.true_eq_false, ↓reduceIte]
      rw [hr2, hr1, Real.log_inv]
      ring
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hr1, hr2, Real.log_inv]
      ring
  simp_rw [hpair]
  have hodd : (if h : 2 * (Fintype.card α / 2) < Fintype.card α then
      hardRWeight t σ ((Fintype.equivFin α).symm ⟨2 * (Fintype.card α / 2), h⟩) *
        Real.log (hardRWeight t σ ((Fintype.equivFin α).symm ⟨2 * (Fintype.card α / 2), h⟩) /
          hardPWeight t σ ((Fintype.equivFin α).symm ⟨2 * (Fintype.card α / 2), h⟩))
      else 0) = 0 := by
    split_ifs with h
    · have hidx : pairIdx ((Fintype.equivFin α).symm ⟨2 * (Fintype.card α / 2), h⟩) = none := by
        simp [pairIdx]
      have h1 : (1 / (Fintype.card α : ℝ)) / (1 / (Fintype.card α : ℝ)) = 1 :=
        div_self (by positivity)
      simp only [hardRWeight, hardPWeight, hidx, h1, Real.log_one, mul_zero]
    · rfl
  rw [hodd, add_zero]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk_nat : 2 * Fintype.card α ≤ 6 * (Fintype.card α / 2) := by omega
  have hk_real : (2 : ℝ) * (Fintype.card α : ℝ) ≤ 6 * ((Fintype.card α / 2 : ℕ) : ℝ) := by
    exact_mod_cast hk_nat
  have hn_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  have hfrac_k : (2 / 3 : ℝ) ≤ ((Fintype.card α / 2 : ℕ) : ℝ) * (2 / (Fintype.card α : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ hn_pos]
    linarith
  have hfrac_t : (1 / 3 : ℝ) ≤ 1 - 2 / t := by
    have : 2 / t ≤ 2 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
    linarith
  have hlog_nn : 0 ≤ Real.log (t - 1) := Real.log_nonneg (by linarith)
  have hprod : (2 / 9 : ℝ) * Real.log (t - 1) ≤
      ((Fintype.card α / 2 : ℕ) : ℝ) * ((2 / (Fintype.card α : ℝ)) * (1 - 2 / t) *
        Real.log (t - 1)) := by
    have hmul : (2 / 3 : ℝ) * (1 / 3) ≤
        (((Fintype.card α / 2 : ℕ) : ℝ) * (2 / (Fintype.card α : ℝ))) * (1 - 2 / t) :=
      mul_le_mul hfrac_k hfrac_t (by norm_num) (by positivity)
    calc (2 / 9 : ℝ) * Real.log (t - 1)
        = ((2 / 3 : ℝ) * (1 / 3)) * Real.log (t - 1) := by ring
      _ ≤ ((((Fintype.card α / 2 : ℕ) : ℝ) * (2 / (Fintype.card α : ℝ))) * (1 - 2 / t)) *
            Real.log (t - 1) := mul_le_mul_of_nonneg_right hmul hlog_nn
      _ = ((Fintype.card α / 2 : ℕ) : ℝ) *
            ((2 / (Fintype.card α : ℝ)) * (1 - 2 / t) * Real.log (t - 1)) := by ring
  have hlog9 := log_le_twenty_log_sub_one ht
  linarith

private def combSample {α : Type*} {m : ℕ} (s : (Fin m → α) × (Fin m → α))
    (u : Fin (m + m)) : α :=
  if h : u.1 < m then s.1 ⟨u.1, h⟩ else s.2 ⟨u.1 - m, by omega⟩

private lemma combSample_castAdd {α : Type*} {m : ℕ} (s : (Fin m → α) × (Fin m → α))
    (j : Fin m) :
    combSample s (Fin.castAdd m j) = s.1 j := by
  simp [combSample, j.2]

private lemma combSample_natAdd {α : Type*} {m : ℕ} (s : (Fin m → α) × (Fin m → α))
    (j : Fin m) :
    combSample s (Fin.natAdd m j) = s.2 j := by
  simp [combSample]

private def PairCollisionFree {α : Type*} [Fintype α] {m : ℕ}
    (s : (Fin m → α) × (Fin m → α)) : Prop :=
  ∀ u v : Fin (m + m), u ≠ v → ∀ i : Fin (Fintype.card α / 2),
    pairIdx (combSample s u) = some i → pairIdx (combSample s v) = some i → False

private noncomputable def slotWeight {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool) (u : Fin (m + m)) (x : α) : ℝ :=
  if u.1 < m then hardPWeight t σ x else hardRWeight t σ x

private lemma sampleLaw_hard_real_singleton {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α) {m : ℕ}
    {t : ℝ} (ht : 3 ≤ t) (σ : Fin (Fintype.card α / 2) → Bool)
    (s : (Fin m → α) × (Fin m → α)) :
    (sampleLaw m (hardP t σ) (hardR t σ)).real {s} =
      ∏ u : Fin (m + m), slotWeight t σ u (combSample s u) := by
  have : IsProbabilityMeasure (hardP t σ) := isProbabilityMeasure_hardP hn ht σ
  have : IsProbabilityMeasure (hardR t σ) := isProbabilityMeasure_hardR hn ht σ
  rw [sampleLaw_real_singleton, Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hardP, discreteMeasure_real_singleton _ (fun x ↦ (hardPWeight_pos hn ht σ x).le),
      combSample_castAdd]
    simp [slotWeight, j.2]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hardR, discreteMeasure_real_singleton _ (fun x ↦ (hardRWeight_pos hn ht σ x).le),
      combSample_natAdd]
    simp [slotWeight]

private lemma sampleLaw_uniform_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α) {m : ℕ}
    (s : (Fin m → α) × (Fin m → α)) :
    (sampleLaw m (hardUniform : Measure α) (hardUniform : Measure α)).real {s} =
      ∏ _u : Fin (m + m), (1 / (Fintype.card α : ℝ)) := by
  have : IsProbabilityMeasure (hardUniform : Measure α) := isProbabilityMeasure_hardUniform hn
  rw [sampleLaw_real_singleton, Fin.prod_univ_add]
  congr 1 <;>
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hardUniform, discreteMeasure_real_singleton _ hardUniformWeight_nonneg]
    rfl

private noncomputable def singleSlotPairWeight {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (t : ℝ) (i : Fin (Fintype.card α / 2))
    (b : Bool) (u : Fin (m + m)) (x : α) : ℝ :=
  if u.1 < m then
    if decide (x = leftElem i) = b then
      (2 / (Fintype.card α : ℝ)) * (1 - 1 / t)
    else
      (2 / (Fintype.card α : ℝ)) * (1 / t)
  else
    if decide (x = leftElem i) = b then
      (2 / (Fintype.card α : ℝ)) * (1 / t)
    else
      (2 / (Fintype.card α : ℝ)) * (1 - 1 / t)

private lemma slotWeight_eq_singleSlotPairWeight {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (t : ℝ) (σ : Fin (Fintype.card α / 2) → Bool)
    (u : Fin (m + m)) {x : α} {i : Fin (Fintype.card α / 2)} (hx : pairIdx x = some i) :
    slotWeight t σ u x = singleSlotPairWeight t i (σ i) u x := by
  simp only [slotWeight, singleSlotPairWeight, hardPWeight, hardRWeight, hx]

private lemma singleSlotPairWeight_bool_sum {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (t : ℝ) (i : Fin (Fintype.card α / 2))
    (u : Fin (m + m)) (x : α) :
    singleSlotPairWeight t i true u x + singleSlotPairWeight t i false u x =
      2 / (Fintype.card α : ℝ) := by
  simp only [singleSlotPairWeight]
  by_cases hu : u.1 < m <;> by_cases hx : x = leftElem i
  · simp [hu, hx]; ring
  · simp [hu, decide_eq_false hx]; ring
  · simp [hu, hx]; ring
  · simp [hu, decide_eq_false hx]; ring

private lemma mixture_real_singleton_eq_uniform_of_collisionFree {α : Type*} [Fintype α]
    [DecidableEq α] [MeasurableSpace α] [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α)
    {m : ℕ} {t : ℝ} (ht : 3 ≤ t) {s : (Fin m → α) × (Fin m → α)}
    (hcf : PairCollisionFree s) :
    (1 / (2 ^ (Fintype.card α / 2) : ℝ)) *
        ∑ σ : Fin (Fintype.card α / 2) → Bool,
          (sampleLaw m (hardP t σ) (hardR t σ)).real {s} =
      (sampleLaw m (hardUniform : Measure α) (hardUniform : Measure α)).real {s} := by
  let k := Fintype.card α / 2
  let S_some : Finset (Fin (m + m)) :=
    Finset.univ.filter fun u : Fin (m + m) ↦ (pairIdx (combSample s u)).isSome
  let φ : Fin (m + m) → Fin k := fun u ↦ (pairIdx (combSample s u)).getD ⟨0, by omega⟩
  have hφ_some : ∀ u ∈ S_some, pairIdx (combSample s u) = some (φ u) := by
    intro u hu
    simp only [S_some, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hu
    obtain ⟨i, hi⟩ := hu
    simp [φ, hi]
  have hφ_inj : Set.InjOn φ (S_some : Set (Fin (m + m))) := by
    intro u hu v hv huv
    by_contra hne
    exact hcf u v hne (φ u) (hφ_some u hu) (huv ▸ hφ_some v hv)
  let I : Finset (Fin k) := S_some.image φ
  have hchoose_spec : ∀ i ∈ I, ∃ u ∈ S_some, φ u = i := by
    intro i hi
    simpa [I] using hi
  let uOf : ∀ i : Fin k, i ∈ I → Fin (m + m) := fun i hi ↦ Classical.choose (hchoose_spec i hi)
  have huOf_mem : ∀ (i : Fin k) (hi : i ∈ I), uOf i hi ∈ S_some :=
    fun i hi ↦ (Classical.choose_spec (hchoose_spec i hi)).1
  have huOf_φ : ∀ (i : Fin k) (hi : i ∈ I), φ (uOf i hi) = i :=
    fun i hi ↦ (Classical.choose_spec (hchoose_spec i hi)).2
  let oddProd : ℝ := ∏ u ∈ S_someᶜ, (1 / (Fintype.card α : ℝ))
  let pairFac : Fin k → Bool → ℝ := fun i b ↦
    if hi : i ∈ I then singleSlotPairWeight t i b (uOf i hi) (combSample s (uOf i hi)) else 1
  have hσ_prod : ∀ σ : Fin k → Bool,
      (sampleLaw m (hardP t σ) (hardR t σ)).real {s} =
        oddProd * ∏ i : Fin k, pairFac i (σ i) := by
    intro σ
    rw [sampleLaw_hard_real_singleton hn ht σ s,
      ← Finset.prod_compl_mul_prod S_some (fun u ↦ slotWeight t σ u (combSample s u))]
    congr 1
    · refine Finset.prod_congr rfl fun u hu ↦ ?_
      simp only [S_some, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Option.not_isSome_iff_eq_none] at hu
      simp [slotWeight, hardPWeight, hardRWeight, hu]
    · rw [← Finset.prod_subset (Finset.subset_univ I)]
      · rw [Finset.prod_image hφ_inj]
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        have hφu_mem : φ u ∈ I := Finset.mem_image_of_mem φ hu
        have hu_eq : uOf (φ u) hφu_mem = u :=
          hφ_inj (huOf_mem (φ u) hφu_mem) hu (huOf_φ (φ u) hφu_mem)
        have hidx : pairIdx (combSample s u) = some (φ u) := hφ_some u hu
        simp only [pairFac, hφu_mem, ↓reduceDIte, hu_eq]
        exact slotWeight_eq_singleSlotPairWeight t σ u hidx
      · intro i _ hi
        simp [pairFac, hi]
  simp_rw [hσ_prod]
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  have hpow : (1 / (2 ^ k : ℝ)) = ∏ _i : Fin k, (1 / 2 : ℝ) := by simp
  rw [← mul_assoc, mul_comm (1 / (2 ^ k : ℝ)) oddProd, mul_assoc, hpow,
    ← Finset.prod_mul_distrib]
  have hterm : ∀ i : Fin k,
      (1 / 2 : ℝ) * ∑ b : Bool, pairFac i b = if i ∈ I then (1 / (Fintype.card α : ℝ)) else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ I
    · simp only [pairFac, hi, ↓reduceDIte, ↓reduceIte, singleSlotPairWeight_bool_sum]
      ring
    · simp [pairFac, hi]
      norm_num
  simp_rw [hterm]
  have hprod_I : (∏ i : Fin k, if i ∈ I then (1 / (Fintype.card α : ℝ)) else 1) =
      ∏ _u ∈ S_some, (1 / (Fintype.card α : ℝ)) := by
    rw [← Finset.prod_subset (Finset.subset_univ I)]
    · rw [Finset.prod_image hφ_inj]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hmem : φ u ∈ I := Finset.mem_image_of_mem φ hu
      simp [hmem]
    · intro i _ hi
      simp [hi]
  rw [hprod_I, Finset.prod_compl_mul_prod S_some, sampleLaw_uniform_real_singleton hn s]

private lemma card_combSample_eq_fiber {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (u v : Fin (m + m)) (a b : α) :
    (Finset.univ.filter fun s : (Fin m → α) × (Fin m → α) ↦
        combSample s u = a ∧ combSample s v = b).card =
      (Finset.univ.filter fun z : Fin (m + m) → α ↦ z u = a ∧ z v = b).card := by
  let e : ((Fin m → α) × (Fin m → α)) ≃ (Fin (m + m) → α) :=
    { toFun := combSample
      invFun := fun z ↦ (fun j ↦ z (Fin.castAdd m j), fun j ↦ z (Fin.natAdd m j))
      left_inv := fun s ↦ by
        ext j
        · exact combSample_castAdd s j
        · exact combSample_natAdd s j
      right_inv := fun z ↦ by
        ext u
        by_cases hu : u.1 < m
        · have hu_eq : (⟨u.1, by omega⟩ : Fin (m + m)) = u := by ext; simp
          simp [combSample, hu, hu_eq]
        · have hu_eq : (⟨u.1 - m + m, by omega⟩ : Fin (m + m)) = u := by ext; simp; omega
          simp [combSample, hu, hu_eq] }
  refine Finset.card_bij (fun s _ ↦ e s) ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact hs
  · intro s₁ _ s₂ _ h
    exact e.injective h
  · intro z hz
    refine ⟨e.symm z, ?_, Equiv.apply_symm_apply e z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have h1 : combSample (e.symm z) u = z u := congrFun (e.apply_symm_apply z) u
    have h2 : combSample (e.symm z) v = z v := congrFun (e.apply_symm_apply z) v
    rwa [h1, h2]

private lemma card_pi_two_coords_eq {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    {u v : Fin (m + m)} (huv : u ≠ v) (a b a₀ b₀ : α) :
    (Finset.univ.filter fun z : Fin (m + m) → α ↦ z u = a ∧ z v = b).card =
      (Finset.univ.filter fun z : Fin (m + m) → α ↦ z u = a₀ ∧ z v = b₀).card := by
  let τ : (Fin (m + m) → α) → (Fin (m + m) → α) := fun z w ↦
    if w = u then Equiv.swap a₀ a (z u)
    else if w = v then Equiv.swap b₀ b (z v)
    else z w
  have hτ_inv : ∀ z : Fin (m + m) → α, τ (τ z) = z := by
    intro z
    ext w
    by_cases hwu : w = u
    · subst hwu
      simp [τ]
    · by_cases hwv : w = v
      · subst hwv
        simp [τ, huv.symm]
      · simp [τ, hwu, hwv]
  refine Finset.card_bij (fun z _ ↦ τ z) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    refine ⟨?_, ?_⟩
    · simp [τ, hz.1]
    · simp [τ, huv.symm, hz.2]
  · intro z₁ _ z₂ _ h
    have := congrArg τ h
    rwa [hτ_inv z₁, hτ_inv z₂] at this
  · intro z' hz'
    refine ⟨τ z', ?_, hτ_inv z'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz' ⊢
    refine ⟨?_, ?_⟩
    · simp [τ, hz'.1]
    · simp [τ, huv.symm, hz'.2]

private lemma uniform_two_coord_event_real {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α) {m : ℕ}
    {u v : Fin (m + m)} (huv : u ≠ v) (a b : α) :
    (sampleLaw m (hardUniform : Measure α) (hardUniform : Measure α)).real
        {s : (Fin m → α) × (Fin m → α) | combSample s u = a ∧ combSample s v = b} =
      1 / ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)) := by
  classical
  have : IsProbabilityMeasure (hardUniform : Measure α) := isProbabilityMeasure_hardUniform hn
  let E : Set ((Fin m → α) × (Fin m → α)) :=
    {s | combSample s u = a ∧ combSample s v = b}
  let Efin : Finset ((Fin m → α) × (Fin m → α)) :=
    Finset.univ.filter fun s ↦ combSample s u = a ∧ combSample s v = b
  have hunion : (⋃ s ∈ Efin, ({s} : Set ((Fin m → α) × (Fin m → α)))) = E := by
    ext s; simp [E, Efin]
  have hmeas : (sampleLaw m (hardUniform : Measure α) (hardUniform : Measure α)).real E =
      (Efin.card : ℝ) * (∏ _w : Fin (m + m), (1 / (Fintype.card α : ℝ))) := by
    conv_lhs => rw [← hunion]
    rw [measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x) (fun x _ ↦ measure_ne_top _ _)]
    simp_rw [sampleLaw_uniform_real_singleton hn]
    simp [Finset.sum_const, nsmul_eq_mul]
  let fiber : α × α → Finset (Fin (m + m) → α) := fun p ↦
    Finset.univ.filter fun z : Fin (m + m) → α ↦ z u = p.1 ∧ z v = p.2
  have hpart : ∑ p : α × α, (fiber p).card = (Finset.univ : Finset (Fin (m + m) → α)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext z
      simp [fiber]
    · intro p₁ _ p₂ _ hp
      simp only [Function.onFun, Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      exact hp (Prod.ext (hz₁.1.symm.trans hz₂.1) (hz₁.2.symm.trans hz₂.2))
  have hconst_fib : ∀ p : α × α, (fiber p).card = (fiber (a, b)).card :=
    fun p ↦ card_pi_two_coords_eq huv p.1 p.2 a b
  simp_rw [hconst_fib] at hpart
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_pi,
    Finset.prod_const, Fintype.card_fin, smul_eq_mul] at hpart
  have hcard_eq : Efin.card = (fiber (a, b)).card := card_combSample_eq_fiber u v a b
  have hpartR : ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)) * (Efin.card : ℝ) =
      (Fintype.card α : ℝ) ^ (m + m) := by
    rw [hcard_eq]
    exact_mod_cast hpart
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card α ≠ 0)
  have hcard_ne : (Efin.card : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hpartR
    exact pow_ne_zero (m + m) hn_ne hpartR.symm
  rw [hmeas]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : (1 / (Fintype.card α : ℝ)) ^ (m + m) = ((Fintype.card α : ℝ) ^ (m + m))⁻¹ := by
    rw [one_div, inv_pow]
  rw [hpow, ← hpartR]
  field_simp [hn_ne, hcard_ne]

private lemma collision_prob_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α) (m : ℕ) :
    (sampleLaw m (hardUniform : Measure α) (hardUniform : Measure α)).real
        {s : (Fin m → α) × (Fin m → α) | ¬ PairCollisionFree s} ≤
      4 * (m : ℝ) ^ 2 / (Fintype.card α : ℝ) := by
  classical
  have : IsProbabilityMeasure (hardUniform : Measure α) := isProbabilityMeasure_hardUniform hn
  let μU := sampleLaw m (hardUniform : Measure α) (hardUniform : Measure α)
  let k := Fintype.card α / 2
  let pairs : Finset (Fin (m + m) × Fin (m + m)) :=
    Finset.univ.filter fun p : Fin (m + m) × Fin (m + m) ↦ p.1 < p.2
  let badPair : Fin (m + m) × Fin (m + m) → Set ((Fin m → α) × (Fin m → α)) := fun p ↦
    {s | ∃ i : Fin k, pairIdx (combSample s p.1) = some i ∧ pairIdx (combSample s p.2) = some i}
  have hsub : {s : (Fin m → α) × (Fin m → α) | ¬ PairCollisionFree s} ⊆
      ⋃ p ∈ pairs, badPair p := by
    intro s hs
    dsimp only [PairCollisionFree] at hs
    push Not at hs
    obtain ⟨u, v, huv, i, hu, hv, -⟩ := hs
    simp only [Set.mem_iUnion, exists_prop]
    rcases lt_trichotomy u v with hlt | heq | hgt
    · exact ⟨(u, v), by simp [pairs, hlt], i, hu, hv⟩
    · exact absurd heq huv
    · exact ⟨(v, u), by simp [pairs, hgt], i, hv, hu⟩
  have hpair_le : ∀ p ∈ pairs, μU.real (badPair p) ≤ 2 / (Fintype.card α : ℝ) := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have huv : p.1 ≠ p.2 := ne_of_lt hp
    have hunion : badPair p = ⋃ i : Fin k,
        {s : (Fin m → α) × (Fin m → α) |
          pairIdx (combSample s p.1) = some i ∧ pairIdx (combSample s p.2) = some i} := by
      ext s; simp [badPair]
    rw [hunion]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have hi_le : ∀ i : Fin k,
        μU.real {s : (Fin m → α) × (Fin m → α) |
            pairIdx (combSample s p.1) = some i ∧ pairIdx (combSample s p.2) = some i} ≤
          4 * (1 / ((Fintype.card α : ℝ) * (Fintype.card α : ℝ))) := by
      intro i
      let E₁ : Set ((Fin m → α) × (Fin m → α)) :=
        {s | combSample s p.1 = leftElem i ∧ combSample s p.2 = leftElem i}
      let E₂ : Set ((Fin m → α) × (Fin m → α)) :=
        {s | combSample s p.1 = leftElem i ∧ combSample s p.2 = rightElem i}
      let E₃ : Set ((Fin m → α) × (Fin m → α)) :=
        {s | combSample s p.1 = rightElem i ∧ combSample s p.2 = leftElem i}
      let E₄ : Set ((Fin m → α) × (Fin m → α)) :=
        {s | combSample s p.1 = rightElem i ∧ combSample s p.2 = rightElem i}
      have hsub_i :
          {s : (Fin m → α) × (Fin m → α) |
              pairIdx (combSample s p.1) = some i ∧ pairIdx (combSample s p.2) = some i} ⊆
            E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := by
        intro s ⟨hs₁, hs₂⟩
        rcases eq_leftElem_or_rightElem_of_pairIdx_eq_some hs₁ with h1 | h1 <;>
        rcases eq_leftElem_or_rightElem_of_pairIdx_eq_some hs₂ with h2 | h2
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
      have hu1 := measureReal_union_le (μ := μU) E₁ (E₂ ∪ (E₃ ∪ E₄))
      have hu2 := measureReal_union_le (μ := μU) E₂ (E₃ ∪ E₄)
      have hu3 := measureReal_union_le (μ := μU) E₃ E₄
      have hm0 : μU.real {s | pairIdx (combSample s p.1) = some i ∧
          pairIdx (combSample s p.2) = some i} ≤ μU.real (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) :=
        measureReal_mono hsub_i (measure_ne_top μU _)
      have hsum4 : μU.real E₁ + μU.real E₂ + μU.real E₃ + μU.real E₄ =
          4 * (1 / ((Fintype.card α : ℝ) * (Fintype.card α : ℝ))) := by
        rw [uniform_two_coord_event_real hn huv, uniform_two_coord_event_real hn huv,
          uniform_two_coord_event_real hn huv, uniform_two_coord_event_real hn huv]
        ring
      linarith
    refine (Finset.sum_le_sum fun i _ ↦ hi_le i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hk2 : 2 * k ≤ Fintype.card α := by omega
    have hk2R : 2 * (k : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast hk2
    have hn_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
    rw [le_div_iff₀ hn_pos]
    calc (k : ℝ) * (4 * (1 / ((Fintype.card α : ℝ) * (Fintype.card α : ℝ)))) *
          (Fintype.card α : ℝ)
        = (2 * (k : ℝ)) * (2 / (Fintype.card α : ℝ)) := by
            field_simp [hn_pos.ne']
            ring
      _ ≤ (Fintype.card α : ℝ) * (2 / (Fintype.card α : ℝ)) :=
            mul_le_mul_of_nonneg_right hk2R (by positivity)
      _ = 2 := by field_simp [hn_pos.ne']
  have hpairs_card : pairs.card ≤ 2 * m ^ 2 := by
    let pairs' : Finset (Fin (m + m) × Fin (m + m)) :=
      Finset.univ.filter fun p : Fin (m + m) × Fin (m + m) ↦ p.2 < p.1
    have hdisj : Disjoint pairs pairs' := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [pairs, pairs', Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hcard_eq : pairs'.card = pairs.card := by
      refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [pairs', pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [pairs, pairs', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    have hunion_sub : pairs ∪ pairs' ⊆ Finset.univ := Finset.subset_univ _
    have hsum_card : pairs.card + pairs'.card ≤
        (Finset.univ : Finset (Fin (m + m) × Fin (m + m))).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion_sub
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum_card
    have : 2 * pairs.card ≤ (m + m) * (m + m) := by omega
    have : (m + m) * (m + m) = 4 * m ^ 2 := by ring
    omega
  calc μU.real {s | ¬ PairCollisionFree s}
      ≤ μU.real (⋃ p ∈ pairs, badPair p) := measureReal_mono hsub (measure_ne_top μU _)
    _ ≤ ∑ p ∈ pairs, μU.real (badPair p) := measureReal_biUnion_finset_le pairs badPair
    _ ≤ ∑ _p ∈ pairs, (2 / (Fintype.card α : ℝ)) := Finset.sum_le_sum hpair_le
    _ = (pairs.card : ℝ) * (2 / (Fintype.card α : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (m : ℝ) ^ 2) * (2 / (Fintype.card α : ℝ)) := by
          have hpairsR : (pairs.card : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by exact_mod_cast hpairs_card
          exact mul_le_mul_of_nonneg_right hpairsR (by positivity)
    _ = 4 * (m : ℝ) ^ 2 / (Fintype.card α : ℝ) := by ring

/-- **Sample complexity lower bound for randomized KL divergence testers**
(`\label{lem:impossibility}`, `arxiv_app.tex`, lines 24–35): for any finite domain `α` with
`2 ≤ Fintype.card α`, any likelihood-ratio bound `t ≥ 3`, and any randomized tester
`alg : (Fin m → α) × (Fin m → α) → ℝ` (`0 ≤ alg s ≤ 1`, representing the probability of
declaring `klDivReal R P ≥ Real.log t / 10`), if `alg` outputs `false` with expected probability
at least `2 / 3` whenever `klDivReal R P = 0` and outputs `true` with expected probability at
least `2 / 3` whenever `klDivReal R P ≥ Real.log t / 10` (for full-support `P` with
`R(x) / P(x) ≤ t`), then `Real.sqrt (Fintype.card α / 12) ≤ m`. -/
theorem kl_testing_randomized_sample_lower_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α) {t : ℝ} (ht : 3 ≤ t) (m : ℕ)
    (alg : (Fin m → α) × (Fin m → α) → ℝ) (halg : ∀ s, 0 ≤ alg s ∧ alg s ≤ 1)
    (h_null : ∀ (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      (∀ x : α, 0 < P.real {x}) → (∀ x : α, R.real {x} / P.real {x} ≤ t) →
      klDivReal R P = 0 →
      (2 / 3 : ℝ) ≤ ∫ s, (1 - alg s) ∂sampleLaw m P R)
    (h_alt : ∀ (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      (∀ x : α, 0 < P.real {x}) → (∀ x : α, R.real {x} / P.real {x} ≤ t) →
      Real.log t / 10 ≤ klDivReal R P →
      (2 / 3 : ℝ) ≤ ∫ s, alg s ∂sampleLaw m P R) :
    Real.sqrt ((Fintype.card α : ℝ) / 12) ≤ (m : ℝ) := by
  classical
  let k := Fintype.card α / 2
  have : IsProbabilityMeasure (hardUniform : Measure α) := isProbabilityMeasure_hardUniform hn
  let μU := sampleLaw m (hardUniform : Measure α) (hardUniform : Measure α)
  have hU_pos : ∀ x : α, 0 < (hardUniform : Measure α).real {x} := fun x ↦ by
    rw [hardUniform, discreteMeasure_real_singleton _ hardUniformWeight_nonneg]
    unfold hardUniformWeight
    exact div_pos zero_lt_one (by exact_mod_cast (by omega : 0 < Fintype.card α))
  have hU_ratio : ∀ x : α,
      (hardUniform : Measure α).real {x} / (hardUniform : Measure α).real {x} ≤ t := fun x ↦ by
    rw [div_self (hU_pos x).ne']
    linarith
  have hU_null := h_null hardUniform hardUniform hU_pos hU_ratio (klDivReal_self _)
  have hU_int1 : ∫ s, (1 - alg s) ∂μU = 1 - ∫ s, alg s ∂μU := by
    rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul]
  rw [hU_int1] at hU_null
  have hU_le : ∫ s, alg s ∂μU ≤ 1 / 3 := by linarith
  have hσ_ge : ∀ σ : Fin k → Bool,
      (2 / 3 : ℝ) ≤ ∫ s, alg s ∂sampleLaw m (hardP t σ) (hardR t σ) := by
    intro σ
    have : IsProbabilityMeasure (hardP t σ) := isProbabilityMeasure_hardP hn ht σ
    have : IsProbabilityMeasure (hardR t σ) := isProbabilityMeasure_hardR hn ht σ
    refine h_alt (hardP t σ) (hardR t σ) ?_ (hardR_div_hardP_le hn ht σ)
      (klDivReal_hardR_hardP_ge hn ht σ)
    intro x
    rw [hardP, discreteMeasure_real_singleton _ (fun y ↦ (hardPWeight_pos hn ht σ y).le)]
    exact hardPWeight_pos hn ht σ x
  have havg_ge : (2 / 3 : ℝ) ≤
      (1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
        ∫ s, alg s ∂sampleLaw m (hardP t σ) (hardR t σ) := by
    have hsum : (2 ^ k : ℝ) * (2 / 3) ≤
        ∑ σ : Fin k → Bool, ∫ s, alg s ∂sampleLaw m (hardP t σ) (hardR t σ) := by
      calc (2 ^ k : ℝ) * (2 / 3)
          = ∑ _σ : Fin k → Bool, (2 / 3 : ℝ) := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul]
        _ ≤ ∑ σ : Fin k → Bool, ∫ s, alg s ∂sampleLaw m (hardP t σ) (hardR t σ) :=
              Finset.sum_le_sum fun σ _ ↦ hσ_ge σ
    have h2pos : (0 : ℝ) < 2 ^ k := by positivity
    rw [one_div, inv_mul_eq_div, le_div_iff₀ h2pos]
    linarith
  have h_expand : ∀ (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      (∫ s, alg s ∂sampleLaw m P R) =
        ∑ s : (Fin m → α) × (Fin m → α), (sampleLaw m P R).real {s} * alg s := by
    intro P R _ _
    rw [integral_fintype (μ := sampleLaw m P R) Integrable.of_finite]
    rfl
  have havg_eq :
      (1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
        (∫ s, alg s ∂sampleLaw m (hardP t σ) (hardR t σ)) =
      ∑ s : (Fin m → α) × (Fin m → α),
        ((1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
          (sampleLaw m (hardP t σ) (hardR t σ)).real {s}) * alg s := by
    have hσ_exp : ∀ σ : Fin k → Bool,
        (∫ s, alg s ∂sampleLaw m (hardP t σ) (hardR t σ)) =
          ∑ s : (Fin m → α) × (Fin m → α),
            (sampleLaw m (hardP t σ) (hardR t σ)).real {s} * alg s := by
      intro σ
      have : IsProbabilityMeasure (hardP t σ) := isProbabilityMeasure_hardP hn ht σ
      have : IsProbabilityMeasure (hardR t σ) := isProbabilityMeasure_hardR hn ht σ
      exact h_expand (hardP t σ) (hardR t σ)
    simp_rw [hσ_exp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring
  have hU_eq : ∫ s, alg s ∂μU =
      ∑ s : (Fin m → α) × (Fin m → α), μU.real {s} * alg s := h_expand _ _
  have hdiff_le :
      ((1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
        (∫ s, alg s ∂sampleLaw m (hardP t σ) (hardR t σ))) - (∫ s, alg s ∂μU) ≤
      μU.real {s | ¬ PairCollisionFree s} := by
    rw [havg_eq, hU_eq, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ PairCollisionFree s)]
    have hcf_zero :
        ∑ s ∈ Finset.univ.filter (fun s ↦ PairCollisionFree s),
          (((1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
            (sampleLaw m (hardP t σ) (hardR t σ)).real {s}) * alg s -
            μU.real {s} * alg s) = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      rw [mixture_real_singleton_eq_uniform_of_collisionFree hn ht hs]
      ring
    rw [hcf_zero, zero_add]
    have hbad_le :
        ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ PairCollisionFree s),
          (((1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
            (sampleLaw m (hardP t σ) (hardR t σ)).real {s}) * alg s -
            μU.real {s} * alg s) ≤
        ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ PairCollisionFree s),
          ((1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
            (sampleLaw m (hardP t σ) (hardR t σ)).real {s}) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hmix_nn : 0 ≤ (1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
          (sampleLaw m (hardP t σ) (hardR t σ)).real {s} :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      have h1 : ((1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
            (sampleLaw m (hardP t σ) (hardR t σ)).real {s}) * alg s ≤
          (1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
            (sampleLaw m (hardP t σ) (hardR t σ)).real {s} :=
        mul_le_of_le_one_right hmix_nn (halg s).2
      have h2 : 0 ≤ μU.real {s} * alg s := mul_nonneg measureReal_nonneg (halg s).1
      linarith
    have hbad_mix_eq :
        ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ PairCollisionFree s),
          ((1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
            (sampleLaw m (hardP t σ) (hardR t σ)).real {s}) =
        μU.real {s | ¬ PairCollisionFree s} := by
      have htot_mix :
          ∑ s : (Fin m → α) × (Fin m → α),
            ((1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
              (sampleLaw m (hardP t σ) (hardR t σ)).real {s}) = 1 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        have h1 : ∀ σ : Fin k → Bool,
            ∑ s : (Fin m → α) × (Fin m → α),
              (sampleLaw m (hardP t σ) (hardR t σ)).real {s} = 1 := by
          intro σ
          have : IsProbabilityMeasure (hardP t σ) := isProbabilityMeasure_hardP hn ht σ
          have : IsProbabilityMeasure (hardR t σ) := isProbabilityMeasure_hardR hn ht σ
          rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
            (fun x _ ↦ measurableSet_singleton x) (fun x _ ↦ measure_ne_top _ _)]
          simp [Set.iUnion_of_singleton, probReal_univ]
        simp_rw [h1]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
          Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have h2pos : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [h2pos]
      have htot_U : ∑ s : (Fin m → α) × (Fin m → α), μU.real {s} = 1 := by
        rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun x _ ↦ measurableSet_singleton x) (fun x _ ↦ measure_ne_top _ _)]
        simp [Set.iUnion_of_singleton, probReal_univ]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ PairCollisionFree s)]
        at htot_mix htot_U
      have hcf_mix :
          ∑ s ∈ Finset.univ.filter (fun s ↦ PairCollisionFree s),
            ((1 / (2 ^ k : ℝ)) * ∑ σ : Fin k → Bool,
              (sampleLaw m (hardP t σ) (hardR t σ)).real {s}) =
          ∑ s ∈ Finset.univ.filter (fun s ↦ PairCollisionFree s), μU.real {s} := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact mixture_real_singleton_eq_uniform_of_collisionFree hn ht hs
      have hbad_U :
          ∑ s ∈ Finset.univ.filter (fun s ↦ ¬ PairCollisionFree s), μU.real {s} =
            μU.real {s | ¬ PairCollisionFree s} := by
        have hunion : (⋃ s ∈ Finset.univ.filter (fun s ↦ ¬ PairCollisionFree s),
            ({s} : Set ((Fin m → α) × (Fin m → α)))) = {s | ¬ PairCollisionFree s} := by
          ext s; simp
        conv_rhs => rw [← hunion]
        exact (measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun x _ ↦ measurableSet_singleton x) (fun x _ ↦ measure_ne_top _ _)).symm
      linarith
    exact hbad_le.trans_eq hbad_mix_eq
  have hcol := collision_prob_le hn m
  have h13 : (1 / 3 : ℝ) ≤ 4 * (m : ℝ) ^ 2 / (Fintype.card α : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast (by omega : 0 < Fintype.card α)
  rw [div_le_div_iff₀ (by norm_num) hn_pos] at h13
  have hdiv12 : (Fintype.card α : ℝ) / 12 ≤ (m : ℝ) ^ 2 := by linarith
  calc Real.sqrt ((Fintype.card α : ℝ) / 12)
      ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt hdiv12
    _ = (m : ℝ) := Real.sqrt_sq (Nat.cast_nonneg m)

/-- **Sample complexity lower bound for deterministic KL divergence testers**
(`\label{lem:impossibility}`, `arxiv_app.tex`, lines 24–35): for any finite domain `α` with
`2 ≤ Fintype.card α` and any `t ≥ 3`, any deterministic algorithm
`alg : (Fin m → α) × (Fin m → α) → Bool` distinguishing `klDivReal R P = 0` from
`klDivReal R P ≥ Real.log t / 10` with success probability at least `2 / 3` from `m` i.i.d.
samples from `P` and `R` (under `0 < P(x)` and `R(x) / P(x) ≤ t`) requires
`Real.sqrt (Fintype.card α / 12) ≤ m`. -/
theorem kl_testing_sample_lower_bound {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α) {t : ℝ} (ht : 3 ≤ t) (m : ℕ)
    (alg : (Fin m → α) × (Fin m → α) → Bool)
    (h_null : ∀ (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      (∀ x : α, 0 < P.real {x}) → (∀ x : α, R.real {x} / P.real {x} ≤ t) →
      klDivReal R P = 0 →
      (2 / 3 : ℝ) ≤ (sampleLaw m P R).real {s | alg s = false})
    (h_alt : ∀ (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      (∀ x : α, 0 < P.real {x}) → (∀ x : α, R.real {x} / P.real {x} ≤ t) →
      Real.log t / 10 ≤ klDivReal R P →
      (2 / 3 : ℝ) ≤ (sampleLaw m P R).real {s | alg s = true}) :
    Real.sqrt ((Fintype.card α : ℝ) / 12) ≤ (m : ℝ) := by
  classical
  let g : (Fin m → α) × (Fin m → α) → ℝ := fun s ↦ if alg s then 1 else 0
  have hg : ∀ s, 0 ≤ g s ∧ g s ≤ 1 := fun s ↦ by
    by_cases h : alg s <;> simp [g, h]
  have hint_true : ∀ (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      (∫ s, g s ∂sampleLaw m P R) = (sampleLaw m P R).real {s | alg s = true} := by
    intro P R _ _
    have hg_ind : g =
        ({s | alg s = true} : Set ((Fin m → α) × (Fin m → α))).indicator (fun _ ↦ 1) := by
      ext s; by_cases h : alg s <;> simp [g, h]
    rw [hg_ind, integral_indicator_const 1 ({s | alg s = true}.toFinite.measurableSet),
      smul_eq_mul, mul_one]
  have hint_false : ∀ (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      (∫ s, (1 - g s) ∂sampleLaw m P R) = (sampleLaw m P R).real {s | alg s = false} := by
    intro P R _ _
    have hg_ind : (fun s ↦ 1 - g s) =
        ({s | alg s = false} : Set ((Fin m → α) × (Fin m → α))).indicator (fun _ ↦ 1) := by
      ext s; by_cases h : alg s <;> simp [g, h]
    rw [hg_ind, integral_indicator_const 1 ({s | alg s = false}.toFinite.measurableSet),
      smul_eq_mul, mul_one]
  refine kl_testing_randomized_sample_lower_bound hn ht m g hg ?_ ?_
  · intro P R _ _ hP hPR h0
    rw [hint_false P R]
    exact h_null P R hP hPR h0
  · intro P R _ _ hP hPR hge
    rw [hint_true P R]
    exact h_alt P R hP hPR hge

/-- **Boundary counterexample for `0 < t < 1`** (`arxiv_app.tex`, line 27):
for any `t` with `0 < t < 1`, on `Bool` (`Fintype.card Bool = 2`), no pair of probability
distributions `(P, R)` with `R ≪ P` satisfies `∀ x, R.real {x} / P.real {x} ≤ t`, and
`Real.log t / 10 < 0 ≤ klDivReal R P` holds unconditionally for all `(P, R)`. Consequently,
the `0`-sample constant algorithm `fun _ ↦ true` satisfies both testing guarantees with
probability `1`. -/
theorem kl_testing_counterexample_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    let alg : (Fin 0 → Bool) × (Fin 0 → Bool) → Bool := fun _ ↦ true
    (∀ (P R : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      Real.log t / 10 < klDivReal R P) ∧
    (∀ (P R : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      R ≪ P → (∀ x : Bool, R.real {x} / P.real {x} ≤ t) →
      klDivReal R P = 0 →
      (sampleLaw 0 P R).real {s | alg s = false} = 1) ∧
    (∀ (P R : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      R ≪ P → (∀ x : Bool, R.real {x} / P.real {x} ≤ t) →
      Real.log t / 10 ≤ klDivReal R P →
      (sampleLaw 0 P R).real {s | alg s = true} = 1) := by
  intro alg
  have hno : ∀ (P R : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      R ≪ P → (∀ x : Bool, R.real {x} / P.real {x} ≤ t) → False := by
    intro P R _ _ hac hratio
    have hle : ∀ x : Bool, R.real {x} ≤ t * P.real {x} := by
      intro x
      by_cases hPx : P.real {x} = 0
      · have hP0 : P {x} = 0 := by
          rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hPx
          exact hPx.resolve_right (measure_ne_top P {x})
        have hR0 : R {x} = 0 := hac hP0
        simp [Measure.real, hP0, hR0]
      · have hPpos : 0 < P.real {x} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hPx)
        exact (div_le_iff₀ hPpos).mp (hratio x)
    have hsumR : R.real {false} + R.real {true} = 1 := by
      have huniv : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
      have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
      rw [← measureReal_union hdisj (measurableSet_singleton true), huniv, probReal_univ]
    have hsumP : P.real {false} + P.real {true} = 1 := by
      have huniv : ({false} : Set Bool) ∪ {true} = Set.univ := by ext b; cases b <;> simp
      have hdisj : Disjoint ({false} : Set Bool) {true} := by simp
      rw [← measureReal_union hdisj (measurableSet_singleton true), huniv, probReal_univ]
    have hsum_le : R.real {false} + R.real {true} ≤ t * (P.real {false} + P.real {true}) := by
      linarith [hle false, hle true]
    rw [hsumR, hsumP, mul_one] at hsum_le
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro P R _ _
    have hlog : Real.log t < 0 := Real.log_neg ht0 ht1
    linarith [klDivReal_nonneg R P]
  · intro P R _ _ hac hratio _
    exact absurd (hno P R hac hratio) False.elim
  · intro P R _ _ _ _ _
    have huniv : {s : (Fin 0 → Bool) × (Fin 0 → Bool) | alg s = true} = Set.univ := by
      ext s; simp [alg]
    rw [huniv, probReal_univ]

/-- **Boundary counterexample for `|X| = 1`** (`arxiv_app.tex`, line 27):
on `Unit` (`Fintype.card Unit = 1`), for any `t > 1`, every pair of probability measures `(P, R)`
satisfies `P = R` and `klDivReal R P = 0 < Real.log t / 10`. Hence the `0`-sample constant
algorithm `fun _ ↦ false` succeeds with probability `1`. -/
theorem kl_testing_counterexample_card_one {t : ℝ} (ht : 1 < t) :
    let alg : (Fin 0 → Unit) × (Fin 0 → Unit) → Bool := fun _ ↦ false
    (∀ (P R : Measure Unit) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      klDivReal R P = 0 ∧ ¬ (Real.log t / 10 ≤ klDivReal R P)) ∧
    (∀ (P R : Measure Unit) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      klDivReal R P = 0 →
      (sampleLaw 0 P R).real {s | alg s = false} = 1) ∧
    (∀ (P R : Measure Unit) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      Real.log t / 10 ≤ klDivReal R P →
      (sampleLaw 0 P R).real {s | alg s = true} = 1) := by
  intro alg
  have heq : ∀ (P R : Measure Unit) [IsProbabilityMeasure P] [IsProbabilityMeasure R], P = R := by
    intro P R _ _
    ext s _
    rcases Set.eq_empty_or_nonempty s with rfl | ⟨⟨⟩, hs⟩
    · simp
    · have huniv : s = Set.univ := Set.eq_univ_of_forall fun ⟨⟩ ↦ hs
      rw [huniv, measure_univ, measure_univ]
  have hlog : 0 < Real.log t / 10 := div_pos (Real.log_pos ht) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro P R _ _
    rw [heq P R, klDivReal_self]
    exact ⟨rfl, not_le.mpr hlog⟩
  · intro P R _ _ _
    have huniv : {s : (Fin 0 → Unit) × (Fin 0 → Unit) | alg s = false} = Set.univ := by
      ext s; simp [alg]
    rw [huniv, probReal_univ]
  · intro P R _ _ hge
    rw [heq P R, klDivReal_self] at hge
    linarith

end ImpossibilityLowerBound

end Papers.arxiv_2202_13576
