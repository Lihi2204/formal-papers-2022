/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Park, "Extension of Simple Algorithms
   to the Matroid Secretary Problem", arXiv:2211.02755, https://arxiv.org/abs/2211.02755.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02755.HatGraphGreedyCore

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2211_02755.ForbiddenSetsTheorem
import Papers.arxiv_2211_02755.ModifiedHatGraphProb
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Impossibility for Online Greedy Algorithms on the Hat Graph (Section 3.4, BBSW 2022)

This module proves unconditionally under standard Lean axioms the theorem cited in Section 3.4
(L381–383) of Simon Park, *Extension of Simple Algorithms to the Matroid Secretary Problem*
(`arXiv:2211.02755`) — originally due to Bahrani, Beyhaghi, Singla, and Weinberg (2022) —
showing that no online Greedy Algorithm for MSP achieves any constant utility or probability
competitive ratio on the Hat Graph.

## Main results

* `Papers.arxiv_2211_02755.thm_hatGraphGreedy_uniform_vanishing`:
  uniform vanishing of `Pr[e_∞ ∈ A]` over all online Greedy Algorithms on `hatMatroid n` as
  `n → ∞`.
* `Papers.arxiv_2211_02755.thm_hatGraphGreedy_no_const_comp_ratio`:
  for every `α > 0`, there is a Hat Graph `hatMatroid n` and weight function `v` on which no
  online Greedy Algorithm achieves utility competitive ratio `α` or probability competitive
  ratio `α`.
-/

public section

open Set Matroid MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2211_02755

section HatGraphGreedyMain

/-- Extend a permutation of a finset `R` to a permutation of the ambient type fixing `Rᶜ`. -/
private def extendPerm {α : Type*} [DecidableEq α] (R : Finset α) (σ : Equiv.Perm R) :
    Equiv.Perm α where
  toFun e := if h : e ∈ R then (σ ⟨e, h⟩).1 else e
  invFun e := if h : e ∈ R then (σ.symm ⟨e, h⟩).1 else e
  left_inv e := by
    by_cases h : e ∈ R
    · simp [h, (σ ⟨e, h⟩).2]
    · simp [h]
  right_inv e := by
    by_cases h : e ∈ R
    · simp [h, (σ.symm ⟨e, h⟩).2]
    · simp [h]

private theorem extendPerm_mem {α : Type*} [DecidableEq α] (R : Finset α) (σ : Equiv.Perm R)
    {e : α} (he : e ∈ R) : extendPerm R σ e = (σ ⟨e, he⟩).1 := by
  simp [extendPerm, he]

private theorem extendPerm_notMem {α : Type*} [DecidableEq α] (R : Finset α) (σ : Equiv.Perm R)
    {e : α} (he : e ∉ R) : extendPerm R σ e = e := by
  simp [extendPerm, he]

private theorem measurableSet_inj_Ioo {α : Type*} [Countable α] :
    MeasurableSet {t : α → ℝ | Function.Injective t ∧ ∀ e, t e ∈ Ioo (0 : ℝ) 1} := by
  have heq : {t : α → ℝ | Function.Injective t ∧ ∀ e, t e ∈ Ioo (0 : ℝ) 1} =
      (⋂ e₁ : α, ⋂ e₂ : α, ⋂ (_ : e₁ ≠ e₂), {t : α → ℝ | t e₁ ≠ t e₂}) ∩
      (⋂ e : α, (fun t : α → ℝ => t e) ⁻¹' Ioo (0 : ℝ) 1) := by
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    constructor
    · rintro ⟨hinj, hI⟩
      exact ⟨fun e₁ e₂ hne heq => hne (hinj heq), hI⟩
    · rintro ⟨hne, hI⟩
      exact ⟨fun e₁ e₂ heq => by_contra fun h => hne e₁ e₂ h heq, hI⟩
  rw [heq]
  exact (MeasurableSet.iInter fun e₁ => MeasurableSet.iInter fun e₂ =>
    MeasurableSet.iInter fun _ =>
      (measurableSet_eq_fun (measurable_pi_apply e₁) (measurable_pi_apply e₂)).compl).inter
    (MeasurableSet.iInter fun e => measurable_pi_apply e measurableSet_Ioo)

/-- Cell of arrival profiles with prescribed `P` and `Q` window sets. -/
private def hatCell (n k : ℕ) (p η δ : ℝ) (P Q : Finset (Fin n)) : Set (HatEdge n → ℝ) :=
  {t | (Function.Injective t ∧ ∀ e, t e ∈ Ioo (0 : ℝ) 1) ∧
    (∀ i : Fin n, i.1 < k ^ 8 →
      (i ∈ P ↔ t (.botEdge i) ∈ Ioo p (p + η) ∧ t (.topEdge i) ∈ Ioo (p + η) (p + δ))) ∧
    (∀ j : Fin n, j.1 < k ^ 2 →
      (j ∈ Q ↔ t (.topEdge j) ∈ Ioo 0 p ∧ t (.botEdge j) ∈ Ioo (p + η) (p + δ)))}

private def hatEearly (n k : ℕ) (p η : ℝ) : Set (HatEdge n → ℝ) :=
  {t | ∃ j : Fin n, j.1 < k ^ 2 ∧
    t (.topEdge j) ∈ Ioo 0 p ∧ t (.botEdge j) ∈ Ioo p (p + η)}

private def hatEsmall (n k : ℕ) (p η δ : ℝ) : Set (HatEdge n → ℝ) :=
  {t | ∃ i : Fin n, i.1 < k ^ 2 ∧
    t (.botEdge i) ∈ Ioo (p + η) (p + δ) ∧ t (.topEdge i) ∈ Ioo (p + η) (p + δ) ∧
    t (.botEdge i) < t (.topEdge i)}

private theorem hatCell_measurableSet (n k : ℕ) (p η δ : ℝ) (P Q : Finset (Fin n)) :
    MeasurableSet (hatCell n k p η δ P Q) := by
  have hP_m : MeasurableSet {t : HatEdge n → ℝ | ∀ i : Fin n, i.1 < k ^ 8 →
      (i ∈ P ↔ t (.botEdge i) ∈ Ioo p (p + η) ∧ t (.topEdge i) ∈ Ioo (p + η) (p + δ))} := by
    have : {t : HatEdge n → ℝ | ∀ i : Fin n, i.1 < k ^ 8 →
        (i ∈ P ↔ t (.botEdge i) ∈ Ioo p (p + η) ∧ t (.topEdge i) ∈ Ioo (p + η) (p + δ))} =
        ⋂ i : Fin n, ⋂ (_ : i.1 < k ^ 8),
          if i ∈ P then
            ((fun t : HatEdge n → ℝ => t (.botEdge i)) ⁻¹' Ioo p (p + η)) ∩
            ((fun t : HatEdge n → ℝ => t (.topEdge i)) ⁻¹' Ioo (p + η) (p + δ))
          else
            (((fun t : HatEdge n → ℝ => t (.botEdge i)) ⁻¹' Ioo p (p + η)) ∩
            ((fun t : HatEdge n → ℝ => t (.topEdge i)) ⁻¹' Ioo (p + η) (p + δ)))ᶜ := by
      ext t
      simp only [mem_ofPred_eq, mem_iInter]
      refine forall_congr' fun i => forall_congr' fun _ => ?_
      by_cases hi : i ∈ P
      · simp only [hi, ↓reduceIte, true_iff, mem_inter_iff, mem_preimage]
      · simp only [hi, ↓reduceIte, false_iff, mem_compl_iff, mem_inter_iff, mem_preimage]
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
    split_ifs
    · exact (measurable_pi_apply _ measurableSet_Ioo).inter
        (measurable_pi_apply _ measurableSet_Ioo)
    · exact ((measurable_pi_apply _ measurableSet_Ioo).inter
        (measurable_pi_apply _ measurableSet_Ioo)).compl
  have hQ_m : MeasurableSet {t : HatEdge n → ℝ | ∀ j : Fin n, j.1 < k ^ 2 →
      (j ∈ Q ↔ t (.topEdge j) ∈ Ioo 0 p ∧ t (.botEdge j) ∈ Ioo (p + η) (p + δ))} := by
    have : {t : HatEdge n → ℝ | ∀ j : Fin n, j.1 < k ^ 2 →
        (j ∈ Q ↔ t (.topEdge j) ∈ Ioo 0 p ∧ t (.botEdge j) ∈ Ioo (p + η) (p + δ))} =
        ⋂ j : Fin n, ⋂ (_ : j.1 < k ^ 2),
          if j ∈ Q then
            ((fun t : HatEdge n → ℝ => t (.topEdge j)) ⁻¹' Ioo 0 p) ∩
            ((fun t : HatEdge n → ℝ => t (.botEdge j)) ⁻¹' Ioo (p + η) (p + δ))
          else
            (((fun t : HatEdge n → ℝ => t (.topEdge j)) ⁻¹' Ioo 0 p) ∩
            ((fun t : HatEdge n → ℝ => t (.botEdge j)) ⁻¹' Ioo (p + η) (p + δ)))ᶜ := by
      ext t
      simp only [mem_ofPred_eq, mem_iInter]
      refine forall_congr' fun j => forall_congr' fun _ => ?_
      by_cases hj : j ∈ Q
      · simp only [hj, ↓reduceIte, true_iff, mem_inter_iff, mem_preimage]
      · simp only [hj, ↓reduceIte, false_iff, mem_compl_iff, mem_inter_iff, mem_preimage]
    rw [this]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    split_ifs
    · exact (measurable_pi_apply _ measurableSet_Ioo).inter
        (measurable_pi_apply _ measurableSet_Ioo)
    · exact ((measurable_pi_apply _ measurableSet_Ioo).inter
        (measurable_pi_apply _ measurableSet_Ioo)).compl
  have heq : hatCell n k p η δ P Q =
      {t : HatEdge n → ℝ | Function.Injective t ∧ ∀ e, t e ∈ Ioo (0 : ℝ) 1} ∩
      ({t | ∀ i : Fin n, i.1 < k ^ 8 →
        (i ∈ P ↔ t (.botEdge i) ∈ Ioo p (p + η) ∧ t (.topEdge i) ∈ Ioo (p + η) (p + δ))} ∩
       {t | ∀ j : Fin n, j.1 < k ^ 2 →
        (j ∈ Q ↔ t (.topEdge j) ∈ Ioo 0 p ∧ t (.botEdge j) ∈ Ioo (p + η) (p + δ))}) := rfl
  rw [heq]
  exact measurableSet_inj_Ioo.inter (hP_m.inter hQ_m)

private theorem hatEearly_measurableSet (n k : ℕ) (p η : ℝ) :
    MeasurableSet (hatEearly n k p η) := by
  have : hatEearly n k p η = ⋃ j : Fin n, ⋃ (_ : j.1 < k ^ 2),
      ((fun t : HatEdge n → ℝ => t (.topEdge j)) ⁻¹' Ioo 0 p) ∩
      ((fun t : HatEdge n → ℝ => t (.botEdge j)) ⁻¹' Ioo p (p + η)) := by
    ext t
    simp only [hatEearly, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, hj, h1, h2⟩
    · rintro ⟨j, hj, h1, h2⟩; exact ⟨j, hj, h1, h2⟩
  rw [this]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    (measurable_pi_apply _ measurableSet_Ioo).inter (measurable_pi_apply _ measurableSet_Ioo)

private theorem hatEsmall_measurableSet (n k : ℕ) (p η δ : ℝ) :
    MeasurableSet (hatEsmall n k p η δ) := by
  have : hatEsmall n k p η δ = ⋃ i : Fin n, ⋃ (_ : i.1 < k ^ 2),
      (((fun t : HatEdge n → ℝ => t (.botEdge i)) ⁻¹' Ioo (p + η) (p + δ)) ∩
       ((fun t : HatEdge n → ℝ => t (.topEdge i)) ⁻¹' Ioo (p + η) (p + δ))) ∩
      {t : HatEdge n → ℝ | t (.botEdge i) < t (.topEdge i)} := by
    ext t
    simp only [hatEsmall, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨i, hi, h1, h2, h3⟩; exact ⟨i, hi, ⟨h1, h2⟩, h3⟩
    · rintro ⟨i, hi, ⟨h1, h2⟩, h3⟩; exact ⟨i, hi, h1, h2, h3⟩
  rw [this]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ =>
    ((measurable_pi_apply _ measurableSet_Ioo).inter
      (measurable_pi_apply _ measurableSet_Ioo)).inter
      (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))

/-- Cell urn symmetry bound: for fixed disjoint `P` (`P.Nonempty`) and `Q`, the winning subset
`E_win` inside `hatCell` satisfies `|P ∪ Q| * μ(E_win) ≤ |Q| * μ(hatCell)`. -/
private theorem cell_urn_measure_bound {n k : ℕ} {v : HatEdge n → ℝ} (hv : IsHatWeight n v)
    {alg : OnlineMSPAlgo (hatMatroid n)} (G : IsOnlineGreedyAlgo (hatMatroid n) v alg)
    {η δ : ℝ} (hη0 : 0 < η)
    (P Q : Finset (Fin n)) (hPne : P.Nonempty) (hdisj : Disjoint P Q)
    (hPsub : ∀ i ∈ P, i.1 < k ^ 8) (hQsub : ∀ j ∈ Q, j.1 < k ^ 2) :
    let p := alg.p
    let Cell := hatCell n k p η δ P Q
    let E_win : Set (HatEdge n → ℝ) :=
      Cell ∩ {t | HatEdge.eInfty ∈ alg.accepted t} ∩ {t | p + δ < t .eInfty} ∩
        (hatEearly n k p η)ᶜ ∩ hatEsmall n k p η δ ∩
        {t | ∀ e, t e ≠ p ∧ t e ≠ p + η ∧ t e ≠ p + δ}
    ((P.card + Q.card : ℕ) : ℝ≥0∞) * arrivalMeasure (HatEdge n) E_win ≤
      (Q.card : ℝ≥0∞) * arrivalMeasure (HatEdge n) Cell := by
  classical
  intro p Cell E_win
  let R : Finset (HatEdge n) := P.image HatEdge.topEdge ∪ Q.image HatEdge.botEdge
  have hR_disj : Disjoint (P.image HatEdge.topEdge) (Q.image HatEdge.botEdge) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, h⟩
    cases h
  have hR_card : R.card = P.card + Q.card := by
    rw [Finset.card_union_of_disjoint hR_disj,
      Finset.card_image_of_injective _ (fun _ _ h => HatEdge.topEdge.inj h),
      Finset.card_image_of_injective _ (fun _ _ h => HatEdge.botEdge.inj h)]
  have hR_pos : 0 < R.card := by rw [hR_card]; exact Nat.add_pos_left hPne.card_pos _
  have hCell_meas : MeasurableSet Cell := hatCell_measurableSet n k p η δ P Q
  have hEwin_meas : MeasurableSet E_win := by
    have hne_m : MeasurableSet {t : HatEdge n → ℝ | ∀ e, t e ≠ p ∧ t e ≠ p + η ∧ t e ≠ p + δ} := by
      have : {t : HatEdge n → ℝ | ∀ e, t e ≠ p ∧ t e ≠ p + η ∧ t e ≠ p + δ} =
          ⋂ e : HatEdge n,
            ((fun t : HatEdge n → ℝ => t e) ⁻¹' {p})ᶜ ∩
            (((fun t : HatEdge n → ℝ => t e) ⁻¹' {p + η})ᶜ ∩
             ((fun t : HatEdge n → ℝ => t e) ⁻¹' {p + δ})ᶜ) := by
        ext t; simp
      rw [this]
      exact MeasurableSet.iInter fun e =>
        ((measurable_pi_apply e (measurableSet_singleton _)).compl).inter
          (((measurable_pi_apply e (measurableSet_singleton _)).compl).inter
           ((measurable_pi_apply e (measurableSet_singleton _)).compl))
    exact ((((hCell_meas.inter (alg.measurable_accepted .eInfty)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply .eInfty))).inter
      (hatEearly_measurableSet n k p η).compl).inter
      (hatEsmall_measurableSet n k p η δ)).inter hne_m
  -- Permutation invariance of `Cell`.
  have hCell_perm : ∀ (σ : Equiv.Perm R) (t : HatEdge n → ℝ),
      t ∈ Cell → t ∘ extendPerm R σ ∈ Cell := by
    intro σ t ⟨⟨hinj, hIoo⟩, hP, hQ⟩
    have hR_in : ∀ e ∈ R, t e ∈ Ioo (p + η) (p + δ) := fun e he => by
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨i, hiP, rfl⟩
        exact ((hP i (hPsub i hiP)).mp hiP).2
      · rcases Finset.mem_image.mp h2 with ⟨j, hjQ, rfl⟩
        exact ((hQ j (hQsub j hjQ)).mp hjQ).2
    refine ⟨⟨hinj.comp (extendPerm R σ).injective, fun e => hIoo _⟩, ?_, ?_⟩
    · intro i hi
      by_cases hiQ : i ∈ Q
      · have hiP : i ∉ P := Finset.disjoint_right.mp hdisj hiQ
        have ht_notR : HatEdge.topEdge i ∉ R := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨i', hi', heq⟩
            exact hiP (HatEdge.topEdge.inj heq ▸ hi')
          · rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩; cases heq
        have hti_lt : t (.topEdge i) < p := ((hQ i (hQsub i hiQ)).mp hiQ).1.2
        simp only [hiP, false_iff, Function.comp_apply, extendPerm_notMem R σ ht_notR, not_and]
        intro _ ht_hi; linarith [ht_hi.1]
      · have hb_notR : HatEdge.botEdge i ∉ R := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨i', _, heq⟩; cases heq
          · rcases Finset.mem_image.mp h2 with ⟨j, hj, heq⟩
            exact hiQ (HatEdge.botEdge.inj heq ▸ hj)
        by_cases hiP : i ∈ P
        · have ht_inR : HatEdge.topEdge i ∈ R :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiP)
          simp only [hiP, true_iff, Function.comp_apply, extendPerm_notMem R σ hb_notR,
            extendPerm_mem R σ ht_inR]
          exact ⟨((hP i hi).mp hiP).1, hR_in _ (σ ⟨.topEdge i, ht_inR⟩).2⟩
        · have ht_notR : HatEdge.topEdge i ∉ R := fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨i', hi', heq⟩
              exact hiP (HatEdge.topEdge.inj heq ▸ hi')
            · rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩; cases heq
          simp only [Function.comp_apply, extendPerm_notMem R σ hb_notR,
            extendPerm_notMem R σ ht_notR]
          exact hP i hi
    · intro j hj
      by_cases hjQ : j ∈ Q
      · have hjP : j ∉ P := Finset.disjoint_right.mp hdisj hjQ
        have ht_notR : HatEdge.topEdge j ∉ R := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨i', hi', heq⟩
            exact hjP (HatEdge.topEdge.inj heq ▸ hi')
          · rcases Finset.mem_image.mp h2 with ⟨j', _, heq⟩; cases heq
        have hb_inR : HatEdge.botEdge j ∈ R :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hjQ)
        simp only [hjQ, true_iff, Function.comp_apply, extendPerm_notMem R σ ht_notR,
          extendPerm_mem R σ hb_inR]
        exact ⟨((hQ j hj).mp hjQ).1, hR_in _ (σ ⟨.botEdge j, hb_inR⟩).2⟩
      · have hb_notR : HatEdge.botEdge j ∉ R := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨i', _, heq⟩; cases heq
          · rcases Finset.mem_image.mp h2 with ⟨j', hj', heq⟩
            exact hjQ (HatEdge.botEdge.inj heq ▸ hj')
        by_cases hjP : j ∈ P
        · have hbj_lo : t (.botEdge j) < p + η := ((hP j (hPsub j hjP)).mp hjP).1.2
          simp only [hjQ, false_iff, Function.comp_apply, extendPerm_notMem R σ hb_notR, not_and]
          intro _ hb_hi; linarith [hb_hi.1]
        · have ht_notR : HatEdge.topEdge j ∉ R := fun h => by
            rcases Finset.mem_union.mp h with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨i', hi', heq⟩
              exact hjP (HatEdge.topEdge.inj heq ▸ hi')
            · rcases Finset.mem_image.mp h2 with ⟨j', _, heq⟩; cases heq
          simp only [Function.comp_apply, extendPerm_notMem R σ ht_notR,
            extendPerm_notMem R σ hb_notR]
          exact hQ j hj
  -- Pointwise urn bound on every arrival profile `t`.
  have hpointwise : ∀ t : HatEdge n → ℝ,
      ∑ σ : Equiv.Perm R, E_win.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) (t ∘ extendPerm R σ) ≤
        ((Q.card * (R.card - 1).factorial : ℕ) : ℝ≥0∞) *
          Cell.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) t := by
    intro t
    by_cases htCell : t ∈ Cell
    · rw [Set.indicator_of_mem htCell, Pi.one_apply, mul_one]
      have hcard_im : (R.image t).card = R.card :=
        Finset.card_image_of_injOn (fun x _ y _ h => htCell.1.1 h)
      let u : Fin R.card ↪o ℝ := (R.image t).orderEmbOfFin hcard_im
      have hu_mem : ∀ s : Fin R.card, u s ∈ R.image t := fun s =>
        Finset.orderEmbOfFin_mem (R.image t) hcard_im s
      let π₀ : Fin R.card ≃ R :=
        Equiv.ofBijective (fun s =>
          let e := Classical.choose (Finset.mem_image.mp (hu_mem s))
          ⟨e, (Classical.choose_spec (Finset.mem_image.mp (hu_mem s))).1⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun s₁ s₂ heq => by
          have h1 := (Classical.choose_spec (Finset.mem_image.mp (hu_mem s₁))).2
          have h2 := (Classical.choose_spec (Finset.mem_image.mp (hu_mem s₂))).2
          have hv : Classical.choose (Finset.mem_image.mp (hu_mem s₁)) =
              Classical.choose (Finset.mem_image.mp (hu_mem s₂)) := congr_arg Subtype.val heq
          exact u.injective (h1.symm.trans ((congr_arg t hv).trans h2)),
          by simp [Fintype.card_coe]⟩)
      have hπ₀_t : ∀ s : Fin R.card, t (π₀ s).1 = u s := fun s =>
        (Classical.choose_spec (Finset.mem_image.mp (hu_mem s))).2
      let toPerm : (Fin R.card ≃ R) ≃ Equiv.Perm R :=
        { toFun := fun π => π.symm.trans π₀
          invFun := fun σ => π₀.trans σ.symm
          left_inv := fun π => by ext s; simp
          right_inv := fun σ => by ext x; simp }
      have ht_perm_val : ∀ (π : Fin R.card ≃ R) (s : Fin R.card),
          (t ∘ extendPerm R (toPerm π)) (π s).1 = u s := fun π s => by
        simp only [Function.comp_apply, extendPerm_mem R _ (π s).2, toPerm, Equiv.coe_fn_mk,
          Equiv.trans_apply, Subtype.coe_eta, Equiv.symm_apply_apply, hπ₀_t]
      have hu_ge_p : ∀ s : Fin R.card, p ≤ u s := fun s => by
        rw [← hπ₀_t s]
        rcases Finset.mem_union.mp (π₀ s).2 with h1 | h2
        · rcases Finset.mem_image.mp h1 with ⟨i, hiP, heq⟩
          rw [← heq]
          linarith [((htCell.2.1 i (hPsub i hiP)).mp hiP).2.1]
        · rcases Finset.mem_image.mp h2 with ⟨j, hjQ, heq⟩
          rw [← heq]
          linarith [((htCell.2.2 j (hQsub j hjQ)).mp hjQ).2.1]
      have hbl_prefix : ∀ (π₁ π₂ : Fin R.card ≃ R) (s : Fin R.card),
          urnPrefix π₁ s = urnPrefix π₂ s →
          (HasActiveBlocker G.toIsGreedyAlgo (t ∘ extendPerm R (toPerm π₁)) (u s) ↔
           HasActiveBlocker G.toIsGreedyAlgo (t ∘ extendPerm R (toPerm π₂)) (u s)) := by
        intro π₁ π₂ s hpre
        have hpre_at : ∀ j : Fin R.card, j < s → π₁ j = π₂ j := fun j hj => by
          have h1 := urnPrefix_getElem π₁ s hj
          have h2 := urnPrefix_getElem π₂ s hj
          rw [← h1, ← h2]
          simp [hpre]
        refine hasActiveBlocker_causal G
          (htCell.1.1.comp (extendPerm R _).injective)
          (htCell.1.1.comp (extendPerm R _).injective) (hu_ge_p s) ?_
        intro e he_lt
        by_cases heR : e ∈ R
        · set s₁ := π₁.symm ⟨e, heR⟩
          set s₂ := π₂.symm ⟨e, heR⟩
          have h1 : (t ∘ extendPerm R (toPerm π₁)) e = u s₁ := by
            have := ht_perm_val π₁ s₁; simpa [s₁] using this
          have h2 : (t ∘ extendPerm R (toPerm π₂)) e = u s₂ := by
            have := ht_perm_val π₂ s₂; simpa [s₂] using this
          rw [h1, h2] at he_lt ⊢
          rcases he_lt with hlt | hlt
          · have hs₁ : s₁ < s := u.lt_iff_lt.mp hlt
            have heq : π₁ s₁ = π₂ s₁ := hpre_at s₁ hs₁
            have hπ2 : π₂ s₁ = π₂ s₂ := heq.symm.trans (by simp [s₁, s₂])
            rw [π₂.injective hπ2]
          · have hs₂ : s₂ < s := u.lt_iff_lt.mp hlt
            have heq : π₁ s₂ = π₂ s₂ := hpre_at s₂ hs₂
            have hπ1 : π₁ s₁ = π₁ s₂ := (by simp [s₁, s₂] : π₁ s₁ = π₂ s₂).trans heq.symm
            rw [π₁.injective hπ1]
        · simp [Function.comp_apply, extendPerm_notMem R _ heR]
      let stop : List R → Bool := fun l =>
        if h : ∃ (π : Fin R.card ≃ R) (s : Fin R.card), urnPrefix π s = l then
          let π := Classical.choose h
          let s := Classical.choose (Classical.choose_spec h)
          decide (¬ HasActiveBlocker G.toIsGreedyAlgo (t ∘ extendPerm R (toPerm π)) (u s))
        else false
      have hstop_iff : ∀ (π : Fin R.card ≃ R) (s : Fin R.card),
          stop (urnPrefix π s) = true ↔
            ¬ HasActiveBlocker G.toIsGreedyAlgo (t ∘ extendPerm R (toPerm π)) (u s) := by
        intro π s
        have hex : ∃ (π' : Fin R.card ≃ R) (s' : Fin R.card), urnPrefix π' s' = urnPrefix π s :=
          ⟨π, s, rfl⟩
        dsimp only [stop]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        set π' := Classical.choose hex
        set s' := Classical.choose (Classical.choose_spec hex)
        have hpre' : urnPrefix π' s' = urnPrefix π s :=
          Classical.choose_spec (Classical.choose_spec hex)
        have hs_eq : s' = s := Fin.ext (by
          have := congr_arg List.length hpre'
          simpa only [urnPrefix_length] using this)
        simp only [decide_eq_true_eq]
        rw [hs_eq] at hpre' ⊢
        exact not_congr (hbl_prefix π' π s hpre')
      let Q_R : Finset R := Finset.univ.filter fun x => ∃ j ∈ Q, x.1 = .botEdge j
      have hQR_card : Q_R.card = Q.card := by
        refine Finset.card_bij (fun x hx => Classical.choose (Finset.mem_filter.mp hx).2)
          (fun x hx => (Classical.choose_spec (Finset.mem_filter.mp hx).2).1)
          (fun x₁ hx₁ x₂ hx₂ heq => Subtype.ext (by
            have h1 := (Classical.choose_spec (Finset.mem_filter.mp hx₁).2).2
            have h2 := (Classical.choose_spec (Finset.mem_filter.mp hx₂).2).2
            rw [h1, h2, heq]))
          (fun j hj => ⟨⟨.botEdge j, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, rfl⟩, by
            have := (Classical.choose_spec (show ∃ j' ∈ Q, HatEdge.botEdge j = .botEdge j' from
              ⟨j, hj, rfl⟩)).2
            exact (HatEdge.botEdge.inj this).symm⟩)
      have hwin_imp : ∀ π : Fin R.card ≃ R,
          t ∘ extendPerm R (toPerm π) ∈ E_win → urnHitsQ Q_R stop π := by
        intro π hwin
        set t' := t ∘ extendPerm R (toPerm π)
        rcases hwin with ⟨⟨⟨⟨⟨ht'Cell, he_acc⟩, he_hi⟩, hno_early⟩, hsmall⟩, hne_pts⟩
        have ht'_inj : Function.Injective t' := ht'Cell.1.1
        rcases hsmall with ⟨i₀, hi₀_lt, hb₀_Ioo, ht₀_Ioo, hbt₀⟩
        have hb₀_acc : HatEdge.botEdge i₀ ∈ alg.accepted t' :=
          greedy_accept_botEdge_of_lt G.toIsGreedyAlgo ht'_inj (by linarith [hb₀_Ioo.1]) hbt₀
        have hb₀_A : HatEdge.botEdge i₀ ∈ acceptedBefore alg t' (t' (.topEdge i₀)) :=
          mem_acceptedBefore.mpr ⟨hb₀_acc, hbt₀⟩
        obtain ⟨r, hri₀, _, htrS, hbrA⟩ := greedy_topEdge_rejected_exists_blocker hv
          G.toIsGreedyAlgo ht'_inj he_acc (by linarith [ht₀_Ioo.1]) (lt_trans ht₀_Ioo.2 he_hi) hb₀_A
        have hr_lt : r.1 < k ^ 2 := lt_trans hri₀ hi₀_lt
        have hbr_acc : HatEdge.botEdge r ∈ alg.accepted t' := (mem_acceptedBefore.mp hbrA).1
        have hbr_ge_p : p ≤ t' (.botEdge r) := by
          by_contra hlt
          exact alg.notMem_accepted_of_lt t' (.botEdge r) (not_le.mp hlt) hbr_acc
        have hbr_lt_hi : t' (.botEdge r) < p + δ :=
          lt_trans (mem_acceptedBefore.mp hbrA).2 ht₀_Ioo.2
        have htr_Ioo : t' (.topEdge r) ∈ Ioo 0 p := ⟨(ht'Cell.1.2 _).1, mem_sampleSet.mp htrS⟩
        have hbr_gt_eta : p + η < t' (.botEdge r) := by
          have hne_eta : t' (.botEdge r) ≠ p + η := (hne_pts _).2.1
          have hne_p : t' (.botEdge r) ≠ p := (hne_pts _).1
          rcases lt_or_gt_of_ne hne_eta with hlt | hgt
          · exfalso
            exact hno_early ⟨r, hr_lt, htr_Ioo, lt_of_le_of_ne hbr_ge_p hne_p.symm, hlt⟩
          · exact hgt
        have hrQ : r ∈ Q := (ht'Cell.2.2 r hr_lt).mpr ⟨htr_Ioo, hbr_gt_eta, hbr_lt_hi⟩
        have hbrR : HatEdge.botEdge r ∈ R :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrQ)
        have hnot_bl_r : ¬ HasActiveBlocker G.toIsGreedyAlgo t' (t' (.botEdge r)) :=
          greedy_not_hasActiveBlocker_of_sampled_top_botEdge_accepted hv G.toIsGreedyAlgo ht'_inj
            htrS hbr_ge_p hbr_acc
        let sr : Fin R.card := π.symm ⟨.botEdge r, hbrR⟩
        have hsr_stop : stop (urnPrefix π sr) = true := by
          rw [hstop_iff]
          have hval : u sr = t' (.botEdge r) := by
            have := ht_perm_val π sr
            simpa [sr, t'] using this.symm
          rwa [hval]
        let S_stop : Finset (Fin R.card) := Finset.univ.filter fun s => stop (urnPrefix π s) = true
        have hS_ne : S_stop.Nonempty := ⟨sr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsr_stop⟩⟩
        let smin := S_stop.min' hS_ne
        have hsmin_stop : stop (urnPrefix π smin) = true :=
          (Finset.mem_filter.mp (Finset.min'_mem S_stop hS_ne)).2
        have hsmin_prev : ∀ s' : Fin R.card, s' < smin → stop (urnPrefix π s') = false :=
          fun s' hs' => Bool.eq_false_iff.mpr fun htrue =>
            not_le.mpr hs'
              (Finset.min'_le S_stop s' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩))
        have hsmin_Q : π smin ∈ Q_R := by
          simp only [Q_R, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases Finset.mem_union.mp (π smin).2 with h1 | h2
          · exfalso
            rcases Finset.mem_image.mp h1 with ⟨i, hiP, heq⟩
            have hi_Ioo := (ht'Cell.2.1 i (hPsub i hiP)).mp hiP
            have hbi_acc : HatEdge.botEdge i ∈ alg.accepted t' :=
              greedy_accept_botEdge_of_lt G.toIsGreedyAlgo ht'_inj (le_of_lt hi_Ioo.1.1)
                (lt_trans hi_Ioo.1.2 hi_Ioo.2.1)
            have hbi_A : HatEdge.botEdge i ∈ acceptedBefore alg t' (t' (.topEdge i)) :=
              mem_acceptedBefore.mpr ⟨hbi_acc, lt_trans hi_Ioo.1.2 hi_Ioo.2.1⟩
            obtain ⟨r', _, htr'I, _, hbr'A⟩ := greedy_topEdge_rejected_exists_blocker hv
              G.toIsGreedyAlgo ht'_inj he_acc (by linarith [hi_Ioo.2.1])
              (lt_trans hi_Ioo.2.2 he_hi) hbi_A
            have hval : u smin = t' (.topEdge i) := by
              have := ht_perm_val π smin
              rw [← heq] at this
              exact this.symm
            exact ((hstop_iff π smin).mp hsmin_stop)
              (hval ▸ hasActiveBlocker_iff.mpr ⟨r', htr'I, hbr'A⟩)
          · rcases Finset.mem_image.mp h2 with ⟨j, hjQ, heq⟩
            exact ⟨j, hjQ, heq.symm⟩
        exact urnHitsQ_iff.mpr ⟨smin, hsmin_stop, hsmin_prev, hsmin_Q⟩
      have hsum_eq :
          ∑ σ : Equiv.Perm R, E_win.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) (t ∘ extendPerm R σ) =
            ((Finset.univ.filter (fun π : Fin R.card ≃ R =>
              t ∘ extendPerm R (toPerm π) ∈ E_win)).card : ℝ≥0∞) := by
        rw [← Equiv.sum_comp toPerm]
        have h1 : ∀ π : Fin R.card ≃ R,
            E_win.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) (t ∘ extendPerm R (toPerm π)) =
              if t ∘ extendPerm R (toPerm π) ∈ E_win then 1 else 0 := fun π => by
          by_cases h : t ∘ extendPerm R (toPerm π) ∈ E_win <;> simp [h]
        simp_rw [h1, Finset.sum_boole]
      rw [hsum_eq]
      have hcard_le : (Finset.univ.filter (fun π : Fin R.card ≃ R =>
            t ∘ extendPerm R (toPerm π) ∈ E_win)).card ≤ Q.card * (R.card - 1).factorial := by
        have hR_eq : Fintype.card R = (R.card - 1) + 1 := by
          rw [Fintype.card_coe]; omega
        have heq_nat : R.card = (R.card - 1) + 1 := by omega
        let eEquiv : (Fin R.card ≃ R) ≃ (Fin ((R.card - 1) + 1) ≃ R) :=
          Equiv.equivCongr (finCongr heq_nat) (Equiv.refl R)
        have hcard_sub : (Finset.univ.filter (fun π : Fin R.card ≃ R =>
              t ∘ extendPerm R (toPerm π) ∈ E_win)).card ≤
            (Finset.univ.filter (urnHitsQ (m := (R.card - 1) + 1) Q_R stop)).card := by
          refine Finset.card_le_card_of_injOn (fun π => eEquiv π) (fun π hπ => ?_)
            (fun _ _ _ _ h => eEquiv.injective h)
          have hhit := urnHitsQ_iff.mp (hwin_imp π (Finset.mem_filter.mp hπ).2)
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, urnHitsQ_iff.mpr ?_⟩
          rcases hhit with ⟨s, hs, hprev, hsQ⟩
          refine ⟨finCongr heq_nat s, ?_, ?_, ?_⟩
          · rw [urnPrefix_equivCongr_finCongr heq_nat π s]; exact hs
          · intro s' hs'
            have hs'_eq : s' = finCongr heq_nat ((finCongr heq_nat).symm s') :=
              ((finCongr heq_nat).apply_symm_apply s').symm
            rw [hs'_eq, urnPrefix_equivCongr_finCongr heq_nat π]
            exact hprev ((finCongr heq_nat).symm s') (Fin.lt_def.mpr (by
              change s'.1 < s.1; exact hs'))
          · simpa [eEquiv] using hsQ
        exact hcard_sub.trans
          (by rw [← hQR_card]; exact card_urn_win_le (R.card - 1) hR_eq Q_R stop)
      exact_mod_cast hcard_le
    · rw [Set.indicator_of_notMem htCell, mul_zero]
      have hzero : ∀ σ : Equiv.Perm R,
          E_win.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) (t ∘ extendPerm R σ) = 0 := fun σ => by
        refine Set.indicator_of_notMem (fun hwin => htCell ?_) _
        have hcomp := hCell_perm σ.symm (t ∘ extendPerm R σ) hwin.1.1.1.1.1
        have heq : (t ∘ extendPerm R σ) ∘ extendPerm R σ.symm = t := by
          ext e
          simp only [Function.comp_apply]
          by_cases he : e ∈ R
          · simp [extendPerm_mem R _ he, extendPerm_mem R _ (σ.symm ⟨e, he⟩).2]
          · simp [extendPerm_notMem R _ he]
        rwa [heq] at hcomp
      simp [hzero]
  -- Integrate the pointwise inequality over `t` with respect to `arrivalMeasure (HatEdge n)`.
  have hint_le :
      ∫⁻ t, (∑ σ : Equiv.Perm R,
          E_win.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) (t ∘ extendPerm R σ))
        ∂arrivalMeasure (HatEdge n) ≤
      ∫⁻ t, (((Q.card * (R.card - 1).factorial : ℕ) : ℝ≥0∞) *
          Cell.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) t)
        ∂arrivalMeasure (HatEdge n) :=
    lintegral_mono hpointwise
  have hmeas_term : ∀ σ : Equiv.Perm R,
      Measurable fun t : HatEdge n → ℝ =>
        E_win.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) (t ∘ extendPerm R σ) := fun σ => by
    have hcomp_m : Measurable (fun t : HatEdge n → ℝ => t ∘ extendPerm R σ) :=
      measurable_pi_iff.mpr fun e => measurable_pi_apply (extendPerm R σ e)
    exact (measurable_const.indicator hEwin_meas).comp hcomp_m
  have hterm_val : ∀ σ : Equiv.Perm R,
      ∫⁻ t, E_win.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) (t ∘ extendPerm R σ)
        ∂arrivalMeasure (HatEdge n) = arrivalMeasure (HatEdge n) E_win := fun σ => by
    let φ : (HatEdge n → ℝ) ≃ᵐ (HatEdge n → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : HatEdge n => ℝ) (extendPerm R σ).symm
    have hφ_eq : ∀ t : HatEdge n → ℝ, φ t = t ∘ extendPerm R σ := fun t => by
      ext e
      simp [φ, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    have hmp : MeasurePreserving φ (arrivalMeasure (HatEdge n)) (arrivalMeasure (HatEdge n)) := by
      rw [arrivalMeasure_eq_pi]
      exact measurePreserving_piCongrLeft
        (μ := fun _ : HatEdge n => TauCeti.Probability.uniformMeasure 0 1) (extendPerm R σ).symm
    have hind_eq : (fun t : HatEdge n → ℝ =>
        E_win.indicator (1 : (HatEdge n → ℝ) → ℝ≥0∞) (t ∘ extendPerm R σ)) =
        (φ ⁻¹' E_win).indicator 1 := by
      ext t
      rw [← hφ_eq t]
      by_cases h : φ t ∈ E_win <;> simp [h]
    rw [hind_eq, lintegral_indicator_one (φ.measurable hEwin_meas),
      hmp.measure_preimage hEwin_meas.nullMeasurableSet]
  rw [lintegral_finsetSum Finset.univ fun σ _ => hmeas_term σ,
    lintegral_const_mul _ (measurable_one.indicator hCell_meas),
    lintegral_indicator_one hCell_meas] at hint_le
  simp only [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_coe,
    nsmul_eq_mul] at hint_le
  have hfac_eq : (R.card.factorial : ℝ≥0∞) =
      (R.card : ℝ≥0∞) * ((R.card - 1).factorial : ℝ≥0∞) := by
    have hn : R.card.factorial = R.card * (R.card - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hR_pos)).symm
    exact_mod_cast hn
  have hrhs_eq : ((Q.card * (R.card - 1).factorial : ℕ) : ℝ≥0∞) =
      (Q.card : ℝ≥0∞) * ((R.card - 1).factorial : ℝ≥0∞) := by push_cast; rfl
  rw [hfac_eq, hrhs_eq, mul_assoc, mul_assoc] at hint_le
  have hfac_top : ((R.card - 1).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hcomm : ((R.card - 1).factorial : ℝ≥0∞) *
        ((R.card : ℝ≥0∞) * arrivalMeasure (HatEdge n) E_win) ≤
      ((R.card - 1).factorial : ℝ≥0∞) *
        ((Q.card : ℝ≥0∞) * arrivalMeasure (HatEdge n) Cell) := by
    calc _ = (R.card : ℝ≥0∞) * (((R.card - 1).factorial : ℝ≥0∞) *
              arrivalMeasure (HatEdge n) E_win) := by ring
      _ ≤ (Q.card : ℝ≥0∞) * (((R.card - 1).factorial : ℝ≥0∞) *
              arrivalMeasure (HatEdge n) Cell) := hint_le
      _ = _ := by ring
  have hL_top : (R.card : ℝ≥0∞) * arrivalMeasure (HatEdge n) E_win ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  have hR_top : (Q.card : ℝ≥0∞) * arrivalMeasure (HatEdge n) Cell ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)
  have hfac_pos : (0 : ℝ) < ((R.card - 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos _
  have hcancel : (R.card : ℝ≥0∞) * arrivalMeasure (HatEdge n) E_win ≤
      (Q.card : ℝ≥0∞) * arrivalMeasure (HatEdge n) Cell := by
    rw [← ENNReal.toReal_le_toReal hL_top hR_top, ENNReal.toReal_mul, ENNReal.toReal_mul]
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top hfac_top hR_top) hcomm
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast] at htr
    exact le_of_mul_le_mul_left htr hfac_pos
  rwa [← hR_card]

private theorem hatEearly_measure_le {n k : ℕ} {p η : ℝ}
    (hk2_le_n : k ^ 2 ≤ n) (hp0 : 0 ≤ p) (hη0 : 0 < η) (hpη_le1 : p + η ≤ 1) :
    (arrivalMeasure (HatEdge n) (hatEearly n k p η)).toReal ≤ (k ^ 2 : ℕ) * η := by
  have hsub_u : hatEearly n k p η ⊆
      ⋃ j ∈ (Finset.univ.filter fun j : Fin n => j.1 < k ^ 2),
        {t : HatEdge n → ℝ | t (.botEdge j) ∈ Ioo p (p + η)} := by
    rintro t ⟨j, hj, _, hb⟩
    exact mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) hb
  have hcard_f : (Finset.univ.filter fun j : Fin n => j.1 < k ^ 2).card = k ^ 2 := by
    calc (Finset.univ.filter fun j : Fin n => j.1 < k ^ 2).card
        = (Finset.univ : Finset (Fin (k ^ 2))).card :=
          Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin (k ^ 2)))
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hk2_le_n⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      _ = k ^ 2 := by simp
  have heach : ∀ j : Fin n,
      arrivalMeasure (HatEdge n) {t : HatEdge n → ℝ | t (.botEdge j) ∈ Ioo p (p + η)} =
        ENNReal.ofReal η := fun j => by
    have hmp := measurePreserving_eval
      (fun _ : HatEdge n => TauCeti.Probability.uniformMeasure 0 1) (HatEdge.botEdge j)
    have hpre : (fun t : HatEdge n → ℝ => t (.botEdge j)) ⁻¹' Ioo p (p + η) =
        {t | t (.botEdge j) ∈ Ioo p (p + η)} := rfl
    rw [← hpre, arrivalMeasure_eq_pi,
      hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet,
      uniformMeasure_zero_one_Ioo hp0 hpη_le1, add_sub_cancel_left]
  have hm_le : arrivalMeasure (HatEdge n) (hatEearly n k p η) ≤
      ENNReal.ofReal ((k ^ 2 : ℕ) * η) := by
    calc arrivalMeasure (HatEdge n) (hatEearly n k p η)
        ≤ arrivalMeasure (HatEdge n)
            (⋃ j ∈ (Finset.univ.filter fun j : Fin n => j.1 < k ^ 2),
              {t : HatEdge n → ℝ | t (.botEdge j) ∈ Ioo p (p + η)}) := measure_mono hsub_u
      _ ≤ ∑ j ∈ (Finset.univ.filter fun j : Fin n => j.1 < k ^ 2),
            arrivalMeasure (HatEdge n) {t | t (.botEdge j) ∈ Ioo p (p + η)} :=
          measure_biUnion_finset_le _ _
      _ = ((k ^ 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal η := by
          simp only [heach, Finset.sum_const, nsmul_eq_mul, hcard_f]
      _ = ENNReal.ofReal ((k ^ 2 : ℕ) * η) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hm_le

private theorem hatEsmall_compl_measure_le {n k : ℕ} {p η δ : ℝ}
    (hk2_le_n : k ^ 2 ≤ n) (hp0 : 0 ≤ p) (hη0 : 0 < η) (hηδ : η < δ)
    (hδη_ge : δ / 2 < δ - η) (hδ_le : δ ≤ 1 / 4) (hpδ_le1 : p + δ ≤ 1) :
    (arrivalMeasure (HatEdge n) (hatEsmall n k p η δ)ᶜ).toReal ≤
      (1 - (δ / 2) ^ 2 / 2) ^ (k ^ 2) := by
  let embS : ((_ : Fin (k ^ 2)) × Fin 2) ↪ HatEdge n :=
    ⟨fun ⟨i, c⟩ => match c with
      | ⟨0, _⟩ => .botEdge ⟨i.1, lt_of_lt_of_le i.2 hk2_le_n⟩
      | ⟨1, _⟩ => .topEdge ⟨i.1, lt_of_lt_of_le i.2 hk2_le_n⟩,
     by
      rintro ⟨i1, c1⟩ ⟨i2, c2⟩ h
      fin_cases c1 <;> fin_cases c2 <;> dsimp only at h <;>
        first
        | (injection h with hfin; have hnat := congr_arg Fin.val hfin; dsimp at hnat
           exact Sigma.ext (Fin.ext hnat) (heq_of_eq rfl))
        | cases h⟩
  let BS : Set (Fin 2 → ℝ) :=
    {y | (∀ c : Fin 2, y c ∈ Ioo (p + η) (p + δ)) ∧ StrictMono y}
  have hBS_meas : MeasurableSet BS := by
    have h1 : MeasurableSet {y : Fin 2 → ℝ | ∀ c : Fin 2, y c ∈ Ioo (p + η) (p + δ)} := by
      have : {y : Fin 2 → ℝ | ∀ c : Fin 2, y c ∈ Ioo (p + η) (p + δ)} =
          ⋂ c : Fin 2, (fun y : Fin 2 → ℝ => y c) ⁻¹' Ioo (p + η) (p + δ) := by ext y; simp
      rw [this]; exact MeasurableSet.iInter fun c => measurable_pi_apply c measurableSet_Ioo
    have h2 : MeasurableSet {y : Fin 2 → ℝ | StrictMono y} := by
      have : {y : Fin 2 → ℝ | StrictMono y} = {y : Fin 2 → ℝ | y 0 < y 1} := by
        ext y; simp only [mem_ofPred_eq]
        constructor
        · intro h; exact h (by decide : (0 : Fin 2) < 1)
        · intro h a b hab
          fin_cases a <;> fin_cases b
          · exact absurd hab (by decide)
          · exact h
          · exact absurd hab (by decide)
          · exact absurd hab (by decide)
      rw [this]; exact measurableSet_lt (measurable_pi_apply 0) (measurable_pi_apply 1)
    exact h1.inter h2
  have hBS_val : arrivalMeasure (Fin 2) BS = ENNReal.ofReal ((δ - η) ^ 2 / 2) := by
    have hs := simplex_measure_eq (ι := Fin 2) (finCongr (Fintype.card_fin 2))
      (a := p + η) (b := p + δ) (by linarith) (by linarith) hpδ_le1
    have heq : {x : Fin 2 → ℝ | (∀ c, x c ∈ Ioo (p + η) (p + δ)) ∧
        StrictMono (x ∘ finCongr (Fintype.card_fin 2))} = BS := by
      ext x; simp only [mem_ofPred_eq, BS, and_congr_right_iff]; intro _
      constructor
      · intro h a b hab
        have := h (show (finCongr (Fintype.card_fin 2)).symm a <
          (finCongr (Fintype.card_fin 2)).symm b from hab)
        simpa [Function.comp] using this
      · intro h a b hab
        exact h (show finCongr (Fintype.card_fin 2) a <
          finCongr (Fintype.card_fin 2) b from hab)
    rw [heq] at hs
    rw [hs]; congr 1; norm_num
  have hset_eq : (hatEsmall n k p η δ)ᶜ =
      {t : HatEdge n → ℝ | ∀ i : Fin (k ^ 2), (fun c : Fin 2 => t (embS ⟨i, c⟩)) ∈ BSᶜ} := by
    ext t
    simp only [mem_compl_iff, hatEsmall, mem_ofPred_eq, BS]
    constructor
    · intro hno i ⟨hI, hsm⟩
      exact hno ⟨⟨i.1, lt_of_lt_of_le i.2 hk2_le_n⟩, i.2, hI 0, hI 1,
        hsm (by decide : (0 : Fin 2) < 1)⟩
    · rintro hno ⟨i, hi, hb, ht, hbt⟩
      refine hno ⟨i.1, hi⟩ ⟨fun c => ?_, fun a b hab => ?_⟩
      · fin_cases c
        · exact hb
        · exact ht
      · fin_cases a <;> fin_cases b
        · exact absurd hab (by decide)
        · exact hbt
        · exact absurd hab (by decide)
        · exact absurd hab (by decide)
  have hqS_nn : 0 ≤ (δ - η) ^ 2 / 2 := by positivity
  have hqS_le1 : (δ - η) ^ 2 / 2 ≤ 1 := by
    have hle : δ - η ≤ 1 := by linarith
    have hnn : 0 ≤ δ - η := by linarith
    nlinarith
  have hsub_le : 1 - (δ - η) ^ 2 / 2 ≤ 1 - (δ / 2) ^ 2 / 2 := by
    have h1 : (δ / 2) ^ 2 ≤ (δ - η) ^ 2 := by
      have : 0 ≤ δ / 2 := by linarith
      nlinarith
    linarith
  rw [hset_eq, arrivalMeasure_iInter_blocks_eq embS (fun _ => BSᶜ) (fun _ => hBS_meas.compl),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    measure_compl hBS_meas (measure_ne_top _ _), measure_univ, hBS_val,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hqS_nn,
    ← ENNReal.ofReal_pow (by linarith), ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
  exact pow_le_pow_left₀ (by linarith) hsub_le _

/-- Uniform vanishing of `Pr[e_∞ ∈ A]` over all online Greedy Algorithms on the Hat Graph
`hatMatroid n` (and all Hat Graph weight functions `v`) as `n → ∞`. -/
theorem thm_hatGraphGreedy_uniform_vanishing {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (v : HatEdge n → ℝ), IsHatWeight n v →
      ∀ (alg : OnlineMSPAlgo (hatMatroid n)), IsOnlineGreedyAlgo (hatMatroid n) v alg →
        (arrivalMeasure (HatEdge n) {t | HatEdge.eInfty ∈ alg.accepted t}).toReal < ε := by
  let δ : ℝ := min (1 / 4 : ℝ) (ε / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 8 := min_le_right _ _
  have hq_small_pos : 0 < (δ / 2) ^ 2 / 2 := by positivity
  have hq_small_lt1 : (δ / 2) ^ 2 / 2 < 1 := by nlinarith
  have hlim_small : Tendsto (fun m : ℕ => (1 - (δ / 2) ^ 2 / 2) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨K0, hK0⟩ := (Metric.tendsto_atTop.mp hlim_small) (ε / 8) (by linarith)
  obtain ⟨K1, hK1⟩ := exists_nat_gt (max (max (2 / δ) (8 / ε)) (64 / (δ * ε)))
  let k : ℕ := max (max 2 K0) K1
  have hk2 : 2 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hkK0 : K0 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hkK1 : K1 ≤ k := le_max_right _ _
  have hkr_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkr_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hkr_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hkr_gt_K1 : max (max (2 / δ) (8 / ε)) (64 / (δ * ε)) < (k : ℝ) :=
    lt_of_lt_of_le hK1 (Nat.cast_le.mpr hkK1)
  have hkr_gt_2d : 2 / δ < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hkr_gt_K1
  have hkr_gt_8e : 8 / ε < (k : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hkr_gt_K1
  have hkr_gt_64 : 64 / (δ * ε) < (k : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hkr_gt_K1
  let η : ℝ := 1 / (k : ℝ) ^ 4
  have hη0 : 0 < η := by positivity
  have hk4_ge_k : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hkr_ge1 (by decide : 4 ≠ 0)
  have hk2_ge_k : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ hkr_ge1 (by decide : 2 ≠ 0)
  have hη_lt : η < δ / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 4)]
    have h1 : 2 < (k : ℝ) * δ := (div_lt_iff₀ hδ0).mp hkr_gt_2d
    nlinarith
  have hηδ : η < δ := by linarith
  have hδη_ge : δ / 2 < δ - η := by linarith
  have hk2_lt_eps : 1 / (k : ℝ) ^ 2 < ε / 8 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)]
    have h1 : 8 < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hkr_gt_8e
    nlinarith
  have hsmall_lt_eps : (1 - (δ / 2) ^ 2 / 2) ^ (k ^ 2) < ε / 8 := by
    have hk2_ge : K0 ≤ k ^ 2 := le_trans hkK0 (Nat.le_self_pow (by decide : 2 ≠ 0) k)
    have h := hK0 (k ^ 2) hk2_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) _)] at h
    exact h
  have h64_lt : 64 < (k : ℝ) * (δ * ε) := (div_lt_iff₀ (by positivity)).mp hkr_gt_64
  have hcheb_lt_eps : 8 / (δ * (k : ℝ) ^ 4) < ε / 8 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < δ * (k : ℝ) ^ 4)]
    have hmul : (k : ℝ) * (δ * ε) ≤ (k : ℝ) ^ 4 * (δ * ε) :=
      mul_le_mul_of_nonneg_right hk4_ge_k (by positivity)
    linarith
  have hurn_lt_eps : 4 / (δ * (k : ℝ)) < ε / 8 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < δ * (k : ℝ))]
    linarith
  have hmarkov_lt_eps : δ / (k : ℝ) < ε / 8 := by
    rw [div_lt_iff₀ hkr_pos]
    nlinarith
  refine ⟨k ^ 8, fun n hn v hv alg G => ?_⟩
  set p := alg.p
  have hp0 : 0 ≤ p := alg.hp_nonneg
  have hp1 : p ≤ 1 := alg.hp_le_one
  by_cases hp_hi : 1 - 2 * δ ≤ p
  · -- Case 1: `p ≥ 1 - 2δ`, so `Pr[e_∞ ∈ A] ≤ 1 - p ≤ 2δ ≤ ε / 4 < ε`.
    have hsub : {t : HatEdge n → ℝ | HatEdge.eInfty ∈ alg.accepted t} ⊆
        {t | p ≤ t .eInfty} := fun t ht => by
      by_contra hlt
      exact alg.notMem_accepted_of_lt t .eInfty (not_le.mp hlt) ht
    have hae : {t : HatEdge n → ℝ | p ≤ t .eInfty} =ᵐ[arrivalMeasure (HatEdge n)]
        (fun t : HatEdge n → ℝ => t .eInfty) ⁻¹' Ioo p 1 := by
      have hne_p : ∀ᵐ t ∂arrivalMeasure (HatEdge n), t .eInfty ≠ p := by
        rw [ae_iff]
        have hmp := measurePreserving_eval
          (fun _ : HatEdge n => TauCeti.Probability.uniformMeasure 0 1) (HatEdge.eInfty : HatEdge n)
        have hpre : (fun t : HatEdge n → ℝ => t .eInfty) ⁻¹' {p} = {t | ¬ t .eInfty ≠ p} := by
          ext t; simp
        rw [← hpre, arrivalMeasure_eq_pi,
          hmp.measure_preimage (measurableSet_singleton p).nullMeasurableSet,
          uniformMeasure_zero_one_singleton]
      filter_upwards [ae_injective_and_mem_Ioo (α := HatEdge n), hne_p] with t ht hnp
      exact ⟨fun hle => ⟨lt_of_le_of_ne hle hnp.symm, (ht.2 .eInfty).2⟩, fun h => le_of_lt h.1⟩
    have hmp := measurePreserving_eval
      (fun _ : HatEdge n => TauCeti.Probability.uniformMeasure 0 1) (HatEdge.eInfty : HatEdge n)
    have hmeas_hi : arrivalMeasure (HatEdge n) {t | p ≤ t .eInfty} = ENNReal.ofReal (1 - p) := by
      rw [measure_congr hae, arrivalMeasure_eq_pi,
        hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet,
        uniformMeasure_zero_one_Ioo hp0 le_rfl]
    have hle :
        (arrivalMeasure (HatEdge n) {t | HatEdge.eInfty ∈ alg.accepted t}).toReal ≤ 1 - p := by
      refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
      rw [← hmeas_hi]
      exact measure_mono hsub
    linarith
  · -- Case 2: `p < 1 - 2δ`, so `p + δ < 1 - δ < 1`.
    classical
    have hp_lt : p < 1 - 2 * δ := not_le.mp hp_hi
    have hpδ_le1 : p + δ ≤ 1 := by linarith
    have hpη_le1 : p + η ≤ 1 := by linarith
    have hk2_le_k8 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    have hk2_le_n : k ^ 2 ≤ n := le_trans hk2_le_k8 hn
    let E_e : Set (HatEdge n → ℝ) := {t | t .eInfty ∈ Ioo p (p + δ)}
    let P_win : (HatEdge n → ℝ) → Finset (Fin n) := fun t =>
      Finset.univ.filter fun i => i.1 < k ^ 8 ∧
        t (.botEdge i) ∈ Ioo p (p + η) ∧ t (.topEdge i) ∈ Ioo (p + η) (p + δ)
    let Q_win : (HatEdge n → ℝ) → Finset (Fin n) := fun t =>
      Finset.univ.filter fun j => j.1 < k ^ 2 ∧
        t (.topEdge j) ∈ Ioo 0 p ∧ t (.botEdge j) ∈ Ioo (p + η) (p + δ)
    let μP : ℝ := (k ^ 8 : ℕ) * (η * (δ - η))
    have hμP_eq : μP = (k : ℝ) ^ 4 * (δ - η) := by
      simp only [μP, η, Nat.cast_pow]; field_simp
    have hμP_gt : (δ / 2) * (k : ℝ) ^ 4 < μP := by
      rw [hμP_eq]
      have hk4p : (0 : ℝ) < (k : ℝ) ^ 4 := by positivity
      have := mul_lt_mul_of_pos_left hδη_ge hk4p
      linarith
    have hμP_pos : 0 < μP := lt_trans (by positivity) hμP_gt
    let E_lowP : Set (HatEdge n → ℝ) := {t | ((P_win t).card : ℝ) ≤ μP / 2}
    let E_highQ : Set (HatEdge n → ℝ) := {t | ((k ^ 3 : ℕ) : ℝ) ≤ ((Q_win t).card : ℝ)}
    -- 1. `Pr[E_e] ≤ δ`.
    have hEe_le : (arrivalMeasure (HatEdge n) E_e).toReal ≤ δ := by
      have hmp := measurePreserving_eval
        (fun _ : HatEdge n => TauCeti.Probability.uniformMeasure 0 1) (HatEdge.eInfty : HatEdge n)
      have hpre : (fun t : HatEdge n → ℝ => t .eInfty) ⁻¹' Ioo p (p + δ) = E_e := rfl
      rw [← hpre, arrivalMeasure_eq_pi,
        hmp.measure_preimage measurableSet_Ioo.nullMeasurableSet,
        uniformMeasure_zero_one_Ioo hp0 hpδ_le1, add_sub_cancel_left,
        ENNReal.toReal_ofReal (le_of_lt hδ0)]
    -- 2. `Pr[E_early] ≤ 1 / k^2`.
    have hEearly_le :
        (arrivalMeasure (HatEdge n) (hatEearly n k p η)).toReal ≤ 1 / (k : ℝ) ^ 2 := by
      have h1 := hatEearly_measure_le hk2_le_n hp0 hη0 hpη_le1
      have heq : ((k ^ 2 : ℕ) : ℝ) * η = 1 / (k : ℝ) ^ 2 := by
        simp only [η, Nat.cast_pow]; field_simp
      rwa [heq] at h1
    -- 3. `Pr[E_smallᶜ] ≤ (1 - (δ / 2)^2 / 2)^(k^2)`.
    have hEsmallc_le : (arrivalMeasure (HatEdge n) (hatEsmall n k p η δ)ᶜ).toReal ≤
        (1 - (δ / 2) ^ 2 / 2) ^ (k ^ 2) :=
      hatEsmall_compl_measure_le hk2_le_n hp0 hη0 hηδ hδη_ge hδ_le_quarter hpδ_le1
    -- 4. `Pr[E_lowP] ≤ 8 / (δ * k^4)`.
    have hElowP_le : (arrivalMeasure (HatEdge n) E_lowP).toReal ≤ 8 / (δ * (k : ℝ) ^ 4) := by
      let embP : ((_ : Fin (k ^ 8)) × Fin 2) ↪ HatEdge n :=
        ⟨fun ⟨i, c⟩ => match c with
          | ⟨0, _⟩ => .botEdge ⟨i.1, lt_of_lt_of_le i.2 hn⟩
          | ⟨1, _⟩ => .topEdge ⟨i.1, lt_of_lt_of_le i.2 hn⟩,
         by
          rintro ⟨i1, c1⟩ ⟨i2, c2⟩ h
          fin_cases c1 <;> fin_cases c2 <;> dsimp only at h <;>
            first
            | (injection h with hfin; have hnat := congr_arg Fin.val hfin; dsimp at hnat
               exact Sigma.ext (Fin.ext hnat) (heq_of_eq rfl))
            | cases h⟩
      let BP : Set (Fin 2 → ℝ) :=
        Set.univ.pi fun c => if c = 0 then Ioo p (p + η) else Ioo (p + η) (p + δ)
      have hBP_meas : MeasurableSet BP := MeasurableSet.univ_pi fun c => by
        split_ifs <;> exact measurableSet_Ioo
      have hBP_val : (arrivalMeasure (Fin 2) BP).toReal = η * (δ - η) := by
        rw [arrivalMeasure_eq_pi, Measure.pi_pi, Fin.prod_univ_two]
        simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          uniformMeasure_zero_one_Ioo hp0 hpη_le1,
          uniformMeasure_zero_one_Ioo (by linarith : 0 ≤ p + η) hpδ_le1,
          add_sub_cancel_left, show p + δ - (p + η) = δ - η by ring,
          ← ENNReal.ofReal_mul (le_of_lt hη0)]
        exact ENNReal.toReal_ofReal (mul_nonneg (le_of_lt hη0) (by linarith))
      have hcard_eq : ∀ t : HatEdge n → ℝ,
          ((P_win t).card : ℝ) = ∑ i : Fin (k ^ 8),
            ({t : HatEdge n → ℝ | (fun c : Fin 2 => t (embP ⟨i, c⟩)) ∈ BP}).indicator
              (1 : (HatEdge n → ℝ) → ℝ) t := fun t => by
        have h1 : (P_win t).card =
            (Finset.univ.filter fun i : Fin (k ^ 8) =>
              (fun c : Fin 2 => t (embP ⟨i, c⟩)) ∈ BP).card := by
          refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2.1⟩)
            (fun i hi => ?_) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun i hi => ⟨⟨i.1, lt_of_lt_of_le i.2 hn⟩, ?_, Fin.ext rfl⟩)
          · simp only [P_win, Finset.mem_filter, Finset.mem_univ, true_and, BP, Set.mem_pi,
              mem_univ, true_implies] at hi ⊢
            intro c; fin_cases c
            · exact hi.2.1
            · exact hi.2.2
          · simp only [P_win, Finset.mem_filter, Finset.mem_univ, true_and, BP, Set.mem_pi,
              mem_univ, true_implies] at hi ⊢
            exact ⟨i.2, hi 0, hi 1⟩
        rw [h1, ← Finset.sum_boole]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : (fun c : Fin 2 => t (embP ⟨i, c⟩)) ∈ BP <;> simp [h]
      have hset_eq : E_lowP = {t : HatEdge n → ℝ |
          ∑ i : Fin (k ^ 8), ({t : HatEdge n → ℝ | (fun c => t (embP ⟨i, c⟩)) ∈ BP}).indicator
            (1 : (HatEdge n → ℝ) → ℝ) t ≤
            ((k ^ 8 : ℕ) : ℝ) * (arrivalMeasure (Fin 2) BP).toReal / 2} := by
        ext t; simp only [E_lowP, mem_ofPred_eq, hcard_eq t, hBP_val, μP]
      rw [hset_eq]
      have hcheb := chebyshev_lower_bernoulli_blocks embP hBP_meas (by rw [hBP_val]; exact hμP_pos)
      rw [hBP_val] at hcheb ⊢
      calc _ ≤ 4 / ((k ^ 8 : ℕ) * (η * (δ - η))) := hcheb
        _ = 4 / μP := rfl
        _ ≤ 8 / (δ * (k : ℝ) ^ 4) := by
            rw [div_le_div_iff₀ hμP_pos (by positivity)]
            linarith
    -- 5. `Pr[E_highQ] ≤ δ / k`.
    have hEhighQ_le : (arrivalMeasure (HatEdge n) E_highQ).toReal ≤ δ / (k : ℝ) := by
      let embQ : ((_ : Fin (k ^ 2)) × Fin 2) ↪ HatEdge n :=
        ⟨fun ⟨j, c⟩ => match c with
          | ⟨0, _⟩ => .topEdge ⟨j.1, lt_of_lt_of_le j.2 hk2_le_n⟩
          | ⟨1, _⟩ => .botEdge ⟨j.1, lt_of_lt_of_le j.2 hk2_le_n⟩,
         by
          rintro ⟨j1, c1⟩ ⟨j2, c2⟩ h
          fin_cases c1 <;> fin_cases c2 <;> dsimp only at h <;>
            first
            | (injection h with hfin; have hnat := congr_arg Fin.val hfin; dsimp at hnat
               exact Sigma.ext (Fin.ext hnat) (heq_of_eq rfl))
            | cases h⟩
      let BQ : Set (Fin 2 → ℝ) :=
        Set.univ.pi fun c => if c = 0 then Ioo 0 p else Ioo (p + η) (p + δ)
      have hBQ_meas : MeasurableSet BQ := MeasurableSet.univ_pi fun c => by
        split_ifs <;> exact measurableSet_Ioo
      have hBQ_val : (arrivalMeasure (Fin 2) BQ).toReal = p * (δ - η) := by
        rw [arrivalMeasure_eq_pi, Measure.pi_pi, Fin.prod_univ_two]
        simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          uniformMeasure_zero_one_Ioo le_rfl hp1,
          uniformMeasure_zero_one_Ioo (by linarith : 0 ≤ p + η) hpδ_le1,
          sub_zero, show p + δ - (p + η) = δ - η by ring,
          ← ENNReal.ofReal_mul hp0]
        exact ENNReal.toReal_ofReal (mul_nonneg hp0 (by linarith))
      have hcard_eq : ∀ t : HatEdge n → ℝ,
          ((Q_win t).card : ℝ) = ∑ j : Fin (k ^ 2),
            ({t : HatEdge n → ℝ | (fun c : Fin 2 => t (embQ ⟨j, c⟩)) ∈ BQ}).indicator
              (1 : (HatEdge n → ℝ) → ℝ) t := fun t => by
        have h1 : (Q_win t).card =
            (Finset.univ.filter fun j : Fin (k ^ 2) =>
              (fun c : Fin 2 => t (embQ ⟨j, c⟩)) ∈ BQ).card := by
          refine Finset.card_bij (fun j hj => ⟨j.1, (Finset.mem_filter.mp hj).2.1⟩)
            (fun j hj => ?_) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun j hj => ⟨⟨j.1, lt_of_lt_of_le j.2 hk2_le_n⟩, ?_, Fin.ext rfl⟩)
          · simp only [Q_win, Finset.mem_filter, Finset.mem_univ, true_and, BQ, Set.mem_pi,
              mem_univ, true_implies] at hj ⊢
            intro c; fin_cases c
            · exact hj.2.1
            · exact hj.2.2
          · simp only [Q_win, Finset.mem_filter, Finset.mem_univ, true_and, BQ, Set.mem_pi,
              mem_univ, true_implies] at hj ⊢
            exact ⟨j.2, hj 0, hj 1⟩
        rw [h1, ← Finset.sum_boole]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : (fun c : Fin 2 => t (embQ ⟨j, c⟩)) ∈ BQ <;> simp [h]
      have hset_eq : E_highQ = {t : HatEdge n → ℝ |
          ((k ^ 3 : ℕ) : ℝ) ≤ ∑ j : Fin (k ^ 2),
            ({t : HatEdge n → ℝ | (fun c => t (embQ ⟨j, c⟩)) ∈ BQ}).indicator
              (1 : (HatEdge n → ℝ) → ℝ) t} := by
        ext t; simp only [E_highQ, mem_ofPred_eq, hcard_eq t]
      rw [hset_eq]
      have hmk := markov_bernoulli_blocks embQ hBQ_meas (C := ((k ^ 3 : ℕ) : ℝ)) (by positivity)
      rw [hBQ_val] at hmk
      have hp_dem : p * (δ - η) ≤ δ := by
        have h1 : δ - η ≤ δ := by linarith
        have h2 : 0 ≤ δ - η := by linarith
        calc p * (δ - η) ≤ 1 * (δ - η) := mul_le_mul_of_nonneg_right hp1 h2
          _ = δ - η := one_mul _
          _ ≤ δ := h1
      calc _ ≤ ((k ^ 2 : ℕ) : ℝ) * (p * (δ - η)) / ((k ^ 3 : ℕ) : ℝ) := hmk
        _ ≤ ((k ^ 2 : ℕ) : ℝ) * δ / ((k ^ 3 : ℕ) : ℝ) := by gcongr
        _ = δ / (k : ℝ) := by simp only [Nat.cast_pow]; field_simp
    -- 6. Good-cells union bound via `cell_urn_measure_bound`.
    let E_win : Finset (Fin n) × Finset (Fin n) → Set (HatEdge n → ℝ) := fun PQ =>
      hatCell n k p η δ PQ.1 PQ.2 ∩ {t | HatEdge.eInfty ∈ alg.accepted t} ∩
        {t | p + δ < t .eInfty} ∩ (hatEearly n k p η)ᶜ ∩ hatEsmall n k p η δ ∩
        {t | ∀ e, t e ≠ p ∧ t e ≠ p + η ∧ t e ≠ p + δ}
    let GoodPairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
      Finset.univ.filter fun PQ =>
        Disjoint PQ.1 PQ.2 ∧
        (∀ i ∈ PQ.1, i.1 < k ^ 8) ∧ (∀ j ∈ PQ.2, j.1 < k ^ 2) ∧
        μP / 2 < (PQ.1.card : ℝ) ∧ ((PQ.2.card : ℝ) < (k ^ 3 : ℕ))
    have hGood_disj : Set.PairwiseDisjoint (GoodPairs : Set (Finset (Fin n) × Finset (Fin n)))
        (fun PQ => hatCell n k p η δ PQ.1 PQ.2) := by
      intro PQ₁ h1 PQ₂ h2 hne
      rw [Function.onFun, Set.disjoint_left]
      intro t ht1 ht2
      apply hne
      ext1
      · ext i
        by_cases hi : i.1 < k ^ 8
        · exact (ht1.2.1 i hi).trans (ht2.2.1 i hi).symm
        · have h1' := (Finset.mem_filter.mp h1).2.2.1
          have h2' := (Finset.mem_filter.mp h2).2.2.1
          exact ⟨fun h => absurd (h1' i h) hi, fun h => absurd (h2' i h) hi⟩
      · ext j
        by_cases hj : j.1 < k ^ 2
        · exact (ht1.2.2 j hj).trans (ht2.2.2 j hj).symm
        · have h1' := (Finset.mem_filter.mp h1).2.2.2.1
          have h2' := (Finset.mem_filter.mp h2).2.2.2.1
          exact ⟨fun h => absurd (h1' j h) hj, fun h => absurd (h2' j h) hj⟩
    have hGood_le :
        (arrivalMeasure (HatEdge n) (⋃ PQ ∈ GoodPairs, E_win PQ)).toReal ≤ 4 / (δ * (k : ℝ)) := by
      have hsum_urn : ∑ PQ ∈ GoodPairs, (arrivalMeasure (HatEdge n) (E_win PQ)).toReal ≤
          (4 / (δ * (k : ℝ))) *
            ∑ PQ ∈ GoodPairs,
              (arrivalMeasure (HatEdge n) (hatCell n k p η δ PQ.1 PQ.2)).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun PQ hPQ => ?_
        rcases (Finset.mem_filter.mp hPQ).2 with ⟨hdisj, hPsub, hQsub, hPbig, hQsmall⟩
        have hPne : PQ.1.Nonempty := Finset.card_pos.mp (by
          have : (0 : ℝ) < (PQ.1.card : ℝ) := lt_trans (by positivity) hPbig
          exact_mod_cast this)
        have hurn := cell_urn_measure_bound (δ := δ) hv G hη0 PQ.1 PQ.2 hPne hdisj hPsub hQsub
        have hurn_r : ((PQ.1.card + PQ.2.card : ℕ) : ℝ) *
            (arrivalMeasure (HatEdge n) (E_win PQ)).toReal ≤
            (PQ.2.card : ℝ) *
              (arrivalMeasure (HatEdge n) (hatCell n k p η δ PQ.1 PQ.2)).toReal := by
          have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
            (measure_ne_top _ _)) hurn
          simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h1
        have hP_pos : (0 : ℝ) < (PQ.1.card : ℝ) := lt_trans (by positivity) hPbig
        have hP_le : (PQ.1.card : ℝ) * (arrivalMeasure (HatEdge n) (E_win PQ)).toReal ≤
            (PQ.2.card : ℝ) *
              (arrivalMeasure (HatEdge n) (hatCell n k p η δ PQ.1 PQ.2)).toReal := by
          have hle1 : (PQ.1.card : ℝ) ≤ ((PQ.1.card + PQ.2.card : ℕ) : ℝ) := by
            push_cast; linarith
          have hnn : 0 ≤ (arrivalMeasure (HatEdge n) (E_win PQ)).toReal := ENNReal.toReal_nonneg
          exact (mul_le_mul_of_nonneg_right hle1 hnn).trans hurn_r
        have hratio : (PQ.2.card : ℝ) / (PQ.1.card : ℝ) ≤ 4 / (δ * (k : ℝ)) := by
          rw [div_le_div_iff₀ hP_pos (by positivity)]
          have h1 : (PQ.2.card : ℝ) ≤ (k : ℝ) ^ 3 := by
            have hlt : (PQ.2.card : ℝ) < (k : ℝ) ^ 3 := by simpa only [Nat.cast_pow] using hQsmall
            exact le_of_lt hlt
          have h2 : (δ / 4) * (k : ℝ) ^ 4 < (PQ.1.card : ℝ) := by linarith
          have h3 : (PQ.2.card : ℝ) * (δ * (k : ℝ)) ≤ (k : ℝ) ^ 3 * (δ * (k : ℝ)) := by gcongr
          have h4 : (k : ℝ) ^ 3 * (δ * (k : ℝ)) = 4 * ((δ / 4) * (k : ℝ) ^ 4) := by ring
          linarith
        have hdiv : (arrivalMeasure (HatEdge n) (E_win PQ)).toReal ≤
            ((PQ.2.card : ℝ) / (PQ.1.card : ℝ)) *
              (arrivalMeasure (HatEdge n) (hatCell n k p η δ PQ.1 PQ.2)).toReal := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hP_pos]; linarith
        exact hdiv.trans (mul_le_mul_of_nonneg_right hratio ENNReal.toReal_nonneg)
      have hsum_cells : ∑ PQ ∈ GoodPairs,
          (arrivalMeasure (HatEdge n) (hatCell n k p η δ PQ.1 PQ.2)).toReal ≤ 1 := by
        rw [← ENNReal.toReal_sum (fun PQ _ => measure_ne_top _ _),
          ← measure_biUnion_finset hGood_disj
            (fun PQ _ => hatCell_measurableSet n k p η δ PQ.1 PQ.2)]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
          simpa using (measure_mono (subset_univ _)).trans (by rw [measure_univ]))
      have hbi : (arrivalMeasure (HatEdge n) (⋃ PQ ∈ GoodPairs, E_win PQ)).toReal ≤
          ∑ PQ ∈ GoodPairs, (arrivalMeasure (HatEdge n) (E_win PQ)).toReal := by
        rw [← ENNReal.toReal_sum (fun PQ _ => measure_ne_top _ _)]
        exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _)
          (measure_biUnion_finset_le _ _)
      calc _ ≤ ∑ PQ ∈ GoodPairs, (arrivalMeasure (HatEdge n) (E_win PQ)).toReal := hbi
        _ ≤ (4 / (δ * (k : ℝ))) * ∑ PQ ∈ GoodPairs,
              (arrivalMeasure (HatEdge n) (hatCell n k p η δ PQ.1 PQ.2)).toReal := hsum_urn
        _ ≤ (4 / (δ * (k : ℝ))) * 1 := mul_le_mul_of_nonneg_left hsum_cells (by positivity)
        _ = 4 / (δ * (k : ℝ)) := mul_one _
    -- Combine all 6 pieces on the full-measure event avoiding `{p, p + η, p + δ}`.
    have hae_good : ∀ᵐ t ∂arrivalMeasure (HatEdge n),
        (Function.Injective t ∧ ∀ e, t e ∈ Ioo (0 : ℝ) 1) ∧
        (∀ e, t e ≠ p ∧ t e ≠ p + η ∧ t e ≠ p + δ) := by
      have hmiss : ∀ (c : ℝ) (e : HatEdge n), ∀ᵐ t ∂arrivalMeasure (HatEdge n), t e ≠ c := by
        intro c e
        rw [ae_iff]
        have hmp := measurePreserving_eval
          (fun _ : HatEdge n => TauCeti.Probability.uniformMeasure 0 1) e
        have hpre : (fun t : HatEdge n → ℝ => t e) ⁻¹' {c} = {t | ¬ t e ≠ c} := by ext t; simp
        rw [← hpre, arrivalMeasure_eq_pi,
          hmp.measure_preimage (measurableSet_singleton c).nullMeasurableSet,
          uniformMeasure_zero_one_singleton]
      have hall_miss : ∀ᵐ t ∂arrivalMeasure (HatEdge n),
          ∀ e, t e ≠ p ∧ t e ≠ p + η ∧ t e ≠ p + δ :=
        ae_all_iff.mpr fun e => by
          filter_upwards [hmiss p e, hmiss (p + η) e, hmiss (p + δ) e] with t h1 h2 h3
          exact ⟨h1, h2, h3⟩
      filter_upwards [ae_injective_and_mem_Ioo (α := HatEdge n), hall_miss] with t h1 h2
      exact ⟨h1, h2⟩
    let GoodFull : Set (HatEdge n → ℝ) :=
      {t | (Function.Injective t ∧ ∀ e, t e ∈ Ioo (0 : ℝ) 1) ∧
        (∀ e, t e ≠ p ∧ t e ≠ p + η ∧ t e ≠ p + δ)}
    have hcover : {t | HatEdge.eInfty ∈ alg.accepted t} ∩ GoodFull ⊆
        E_e ∪ hatEearly n k p η ∪ (hatEsmall n k p η δ)ᶜ ∪ E_lowP ∪ E_highQ ∪
          (⋃ PQ ∈ GoodPairs, E_win PQ) := by
      intro t ⟨hacc, hIoo, hne_pts⟩
      by_cases h1 : t ∈ E_e
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      by_cases h2 : t ∈ hatEearly n k p η
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      by_cases h3 : t ∈ (hatEsmall n k p η δ)ᶜ
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      by_cases h4 : t ∈ E_lowP
      · exact Or.inl (Or.inl (Or.inr h4))
      by_cases h5 : t ∈ E_highQ
      · exact Or.inl (Or.inr h5)
      right
      refine mem_biUnion (x := (P_win t, Q_win t)) ?_ ?_
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.disjoint_left.mpr fun i hiP hiQ => ?_,
          fun i hi => (Finset.mem_filter.mp hi).2.1,
          fun j hj => (Finset.mem_filter.mp hj).2.1,
          not_le.mp h4, not_le.mp h5⟩
        have hP := (Finset.mem_filter.mp hiP).2.2.2.1
        have hQ := (Finset.mem_filter.mp hiQ).2.2.1.2
        linarith
      · have he_ge_p : p ≤ t .eInfty := by
          by_contra hlt
          exact alg.notMem_accepted_of_lt t .eInfty (not_le.mp hlt) hacc
        have he_hi : p + δ < t .eInfty := by
          rcases lt_or_gt_of_ne (hne_pts .eInfty).2.2 with hlt | hgt
          · exact absurd ⟨lt_of_le_of_ne he_ge_p (hne_pts .eInfty).1.symm, hlt⟩ h1
          · exact hgt
        refine ⟨⟨⟨⟨⟨⟨hIoo, fun i hi => by simp [P_win, hi], fun j hj => by simp [Q_win, hj]⟩,
          hacc⟩, he_hi⟩, h2⟩, not_not.mp h3⟩, hne_pts⟩
    have hae_acc : {t | HatEdge.eInfty ∈ alg.accepted t} =ᵐ[arrivalMeasure (HatEdge n)]
        ({t | HatEdge.eInfty ∈ alg.accepted t} ∩ GoodFull) := by
      filter_upwards [hae_good] with t ht
      exact ⟨fun h => ⟨h, ht⟩, fun h => h.1⟩
    have htotal : (arrivalMeasure (HatEdge n) {t | HatEdge.eInfty ∈ alg.accepted t}).toReal ≤
        (arrivalMeasure (HatEdge n) E_e).toReal +
        (arrivalMeasure (HatEdge n) (hatEearly n k p η)).toReal +
        (arrivalMeasure (HatEdge n) (hatEsmall n k p η δ)ᶜ).toReal +
        (arrivalMeasure (HatEdge n) E_lowP).toReal +
        (arrivalMeasure (HatEdge n) E_highQ).toReal +
        (arrivalMeasure (HatEdge n) (⋃ PQ ∈ GoodPairs, E_win PQ)).toReal := by
      have hm : arrivalMeasure (HatEdge n) {t | HatEdge.eInfty ∈ alg.accepted t} ≤
          arrivalMeasure (HatEdge n) E_e + arrivalMeasure (HatEdge n) (hatEearly n k p η) +
          arrivalMeasure (HatEdge n) (hatEsmall n k p η δ)ᶜ + arrivalMeasure (HatEdge n) E_lowP +
          arrivalMeasure (HatEdge n) E_highQ +
          arrivalMeasure (HatEdge n) (⋃ PQ ∈ GoodPairs, E_win PQ) := by
        rw [measure_congr hae_acc]
        calc arrivalMeasure (HatEdge n) ({t | HatEdge.eInfty ∈ alg.accepted t} ∩ GoodFull)
            ≤ arrivalMeasure (HatEdge n)
                (E_e ∪ hatEearly n k p η ∪ (hatEsmall n k p η δ)ᶜ ∪ E_lowP ∪ E_highQ ∪
                  (⋃ PQ ∈ GoodPairs, E_win PQ)) := measure_mono hcover
          _ ≤ _ := by
              refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
              refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
              refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
              refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
              exact measure_union_le _ _
      have hm1 : arrivalMeasure (HatEdge n) E_e ≠ ⊤ := measure_ne_top _ _
      have hm2 : arrivalMeasure (HatEdge n) (hatEearly n k p η) ≠ ⊤ := measure_ne_top _ _
      have hm3 : arrivalMeasure (HatEdge n) (hatEsmall n k p η δ)ᶜ ≠ ⊤ := measure_ne_top _ _
      have hm4 : arrivalMeasure (HatEdge n) E_lowP ≠ ⊤ := measure_ne_top _ _
      have hm5 : arrivalMeasure (HatEdge n) E_highQ ≠ ⊤ := measure_ne_top _ _
      have hm6 : arrivalMeasure (HatEdge n) (⋃ PQ ∈ GoodPairs, E_win PQ) ≠ ⊤ := measure_ne_top _ _
      have hs12 : arrivalMeasure (HatEdge n) E_e +
          arrivalMeasure (HatEdge n) (hatEearly n k p η) ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hm1, hm2⟩
      have hs123 := ENNReal.add_ne_top.mpr ⟨hs12, hm3⟩
      have hs1234 := ENNReal.add_ne_top.mpr ⟨hs123, hm4⟩
      have hs12345 := ENNReal.add_ne_top.mpr ⟨hs1234, hm5⟩
      have hs123456 := ENNReal.add_ne_top.mpr ⟨hs12345, hm6⟩
      have hto := ENNReal.toReal_mono hs123456 hm
      rw [ENNReal.toReal_add hs12345 hm6, ENNReal.toReal_add hs1234 hm5,
        ENNReal.toReal_add hs123 hm4, ENNReal.toReal_add hs12 hm3,
        ENNReal.toReal_add hm1 hm2] at hto
      exact hto
    linarith

/-- Section 3.4 Theorem (BBSW 2022, L381–383): for every constant `α > 0`, there is a Hat Graph
`hatMatroid n` with weight function `v` (`IsHatWeight n v`) on which NO online Greedy Algorithm
achieves utility competitive ratio `α` or probability competitive ratio `α`. -/
theorem thm_hatGraphGreedy_no_const_comp_ratio {α : ℝ} (hα : 0 < α) :
    ∃ (n : ℕ) (v : HatEdge n → ℝ), IsHatWeight n v ∧
      ∀ (alg : OnlineMSPAlgo (hatMatroid n)), IsOnlineGreedyAlgo (hatMatroid n) v alg →
        ¬ HasUtilityCompRatio (hatMatroid n) v alg α ∧
        ¬ HasProbCompRatio (hatMatroid n) v alg α := by
  obtain ⟨n, hn⟩ := thm_hatGraphGreedy_uniform_vanishing (ε := α / 2) (by linarith)
  let R : ℝ := (2 * n + 1 : ℝ) * (2 * n : ℝ) + 1
  have hRpos : 0 < R := by positivity
  let M : ℝ := max (2 * (n : ℝ) + 1) (2 * R / α + 1)
  have hMgt : (2 * n : ℝ) < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hMpos : 0 < M := lt_of_le_of_lt (by positivity) hMgt
  have hv : IsHatWeight n (hatWeight n M) := isHatWeight_hatWeight hMgt
  have he_mwb : HatEdge.eInfty ∈ mwb (hatMatroid n) (hatWeight n M) := by
    rw [← mwbOn_ground, hatMatroid_ground, mem_mwbOn_hatMatroid_eInfty hv]
    exact mem_univ _
  refine ⟨n, hatWeight n M, hv, fun alg G => ?_⟩
  have hprob_lt := hn n le_rfl (hatWeight n M) hv alg G
  constructor
  · intro hcomp
    rw [hasUtilityCompRatio_iff, expectedWeight_eq_sum] at hcomp
    have hmwb_ge : M ≤ mwbWeight (hatMatroid n) (hatWeight n M) := by
      classical
      rw [mwbWeight_eq_sum]
      have hsingle := Finset.single_le_sum
        (f := fun e : HatEdge n =>
          if e ∈ mwb (hatMatroid n) (hatWeight n M) then hatWeight n M e else 0)
        (fun e _ => by
          split_ifs
          · exact hv.nonneg e
          · exact le_rfl)
        (Finset.mem_univ (HatEdge.eInfty : HatEdge n))
      simpa [he_mwb, hatWeight_eInfty] using hsingle
    have hsum_other : ∑ e ∈ Finset.univ.erase (HatEdge.eInfty : HatEdge n),
        hatWeight n M e *
          (arrivalMeasure (HatEdge n) {t | e ∈ alg.accepted t}).toReal ≤ R := by
      have hle1 : ∀ e : HatEdge n,
          (arrivalMeasure (HatEdge n) {t | e ∈ alg.accepted t}).toReal ≤ 1 := fun e => by
        have hm : arrivalMeasure (HatEdge n) {t | e ∈ alg.accepted t} ≤ 1 :=
          (measure_mono (subset_univ _)).trans (by rw [measure_univ])
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hm)
      calc ∑ e ∈ Finset.univ.erase (HatEdge.eInfty : HatEdge n),
            hatWeight n M e *
              (arrivalMeasure (HatEdge n) {t | e ∈ alg.accepted t}).toReal
        _ ≤ ∑ _e ∈ Finset.univ.erase (HatEdge.eInfty : HatEdge n), (2 * n : ℝ) := by
            refine Finset.sum_le_sum fun e he => ?_
            calc hatWeight n M e *
                  (arrivalMeasure (HatEdge n) {t | e ∈ alg.accepted t}).toReal
                ≤ hatWeight n M e * 1 := mul_le_mul_of_nonneg_left (hle1 e) (hv.nonneg e)
              _ = hatWeight n M e := mul_one _
              _ ≤ (2 * n : ℝ) := hatWeight_le_two_mul_of_ne_eInfty M (Finset.mem_erase.mp he).1
        _ = ((Finset.univ.erase (HatEdge.eInfty : HatEdge n)).card : ℝ) * (2 * n : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * n + 1 : ℝ) * (2 * n : ℝ) := by
            have hc : (Finset.univ.erase (HatEdge.eInfty : HatEdge n)).card ≤ 2 * n + 1 := by
              calc (Finset.univ.erase _).card ≤ (Finset.univ : Finset (HatEdge n)).card :=
                    Finset.card_le_card (Finset.erase_subset _ _)
                _ = 2 * n + 1 := by rw [Finset.card_univ, card_hatEdge]
            have hcr : ((Finset.univ.erase (HatEdge.eInfty : HatEdge n)).card : ℝ) ≤
                (2 * n + 1 : ℝ) := by exact_mod_cast hc
            have : (0 : ℝ) ≤ (2 * n : ℝ) := by positivity
            gcongr
        _ ≤ R := by simp [R]
    have hsplit_sum := Finset.add_sum_erase Finset.univ
      (fun e : HatEdge n => hatWeight n M e *
        (arrivalMeasure (HatEdge n) {t | e ∈ alg.accepted t}).toReal)
      (Finset.mem_univ (HatEdge.eInfty : HatEdge n))
    have hexp_lt : ∑ e : HatEdge n, hatWeight n M e *
        (arrivalMeasure (HatEdge n) {t | e ∈ alg.accepted t}).toReal < α * M := by
      rw [← hsplit_sum]
      have h1 : hatWeight n M .eInfty *
          (arrivalMeasure (HatEdge n) {t | HatEdge.eInfty ∈ alg.accepted t}).toReal <
          M * (α / 2) := by
        rw [hatWeight_eInfty]
        exact mul_lt_mul_of_pos_left hprob_lt hMpos
      have h2 : R < M * (α / 2) := by
        have hM2 : 2 * R / α < M := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        have hmul := mul_lt_mul_of_pos_right hM2 (show 0 < α / 2 by linarith)
        have heq : 2 * R / α * (α / 2) = R := by field_simp
        linarith
      linarith
    have hcomp_M : α * M ≤ ∑ e : HatEdge n, hatWeight n M e *
        (arrivalMeasure (HatEdge n) {t | e ∈ alg.accepted t}).toReal :=
      le_trans (mul_le_mul_of_nonneg_left hmwb_ge (le_of_lt hα)) hcomp
    linarith
  · intro hprob
    have hge := (hasProbCompRatio_iff.mp hprob) .eInfty he_mwb
    linarith

end HatGraphGreedyMain

end Papers.arxiv_2211_02755
