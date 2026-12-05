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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_02755.Framework

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Forbidden Sets Competitive-Ratio Theorem (STV 2021)

This module proves Theorem `\label{thm:ForbiddenSetsConstant}` (Soto–Turkieltaub–Verdugo 2021)
from Section 3.3 of Simon Park, *Extension of Simple Algorithms to the Matroid Secretary Problem*
(`arXiv:2211.02755`), unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2211_02755.simplex_measure_eq`: exact probability `(b - a)^m / m!` of an
  ordered arrival simplex inside `(a, b) ⊆ [0, 1]`.
* `Papers.arxiv_2211_02755.forbiddenSets_prob_lower_bound`: for any `k`, `p ∈ (0, 1]`, and
  `u ∈ MWB(U)`, `∫ t in p..1, (p / t) ^ k ≤ Pr[u ∈ A]`.
* `Papers.arxiv_2211_02755.thm_forbiddenSetsConstant_one`,
  `Papers.arxiv_2211_02755.thm_forbiddenSetsConstant_ge_two`:
  `\label{thm:ForbiddenSetsConstant}` (`k = 1` gives `1 / e` at `p = 1 / e`; `k ≥ 2` gives
  `k ^ (-k / (k - 1))` at `p = k ^ (-1 / (k - 1))`).
-/

public section

open Set Function MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2211_02755

section ForbiddenSetsProof

variable {α : Type*} [Fintype α]

/-- Exact probability `(b - a)^m / m!` that `m` i.i.d. `Uniform(0, 1]` arrivals fall in `(a, b)`
in a prescribed strict order `π : Fin m ≃ ι`. -/
theorem simplex_measure_eq {ι : Type*} [Fintype ι] (π : Fin (Fintype.card ι) ≃ ι)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    arrivalMeasure ι {x : ι → ℝ | (∀ i, x i ∈ Ioo a b) ∧ StrictMono (x ∘ π)} =
      ENNReal.ofReal ((b - a) ^ Fintype.card ι / (Fintype.card ι).factorial) := by
  classical
  let m := Fintype.card ι
  let cell : (Fin m ≃ ι) → Set (ι → ℝ) := fun σ =>
    {x : ι → ℝ | (∀ i, x i ∈ Ioo a b) ∧ StrictMono (x ∘ σ)}
  have hcell_meas : ∀ σ : Fin m ≃ ι, MeasurableSet (cell σ) := by
    intro σ
    have h1 : MeasurableSet {x : ι → ℝ | ∀ i, x i ∈ Ioo a b} := by
      have : {x : ι → ℝ | ∀ i, x i ∈ Ioo a b} = ⋂ i : ι, (fun x : ι → ℝ => x i) ⁻¹' Ioo a b := by
        ext x; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioo
    have h2 : MeasurableSet {x : ι → ℝ | StrictMono (x ∘ σ)} := by
      have : {x : ι → ℝ | StrictMono (x ∘ σ)} =
          ⋂ j₁ : Fin m, ⋂ j₂ : Fin m, ⋂ (_ : j₁ < j₂),
            {x : ι → ℝ | x (σ j₁) < x (σ j₂)} := by
        ext x
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h j₁ j₂ hj => h hj, fun h j₁ j₂ hj => h j₁ j₂ hj⟩
      rw [this]
      exact MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
        MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply (σ j₁)) (measurable_pi_apply (σ j₂))
    exact h1.inter h2
  have hcell_eq : ∀ σ : Fin m ≃ ι, arrivalMeasure ι (cell σ) = arrivalMeasure ι (cell π) := by
    intro σ
    let e : ι ≃ ι := π.symm.trans σ
    have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e)
        (arrivalMeasure ι) (arrivalMeasure ι) := by
      rw [arrivalMeasure_eq_pi]
      exact measurePreserving_piCongrLeft (fun _ : ι => TauCeti.Probability.uniformMeasure 0 1) e
    have hval : ∀ (x : ι → ℝ) (i : ι),
        MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e x i = x (e.symm i) := fun x i => by
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) ⁻¹' cell σ = cell π := by
      ext x
      simp only [mem_preimage, cell, mem_ofPred_eq]
      constructor
      · rintro ⟨hI, hsm⟩
        refine ⟨fun i => by simpa [hval, e] using hI (e i), fun j₁ j₂ hj => ?_⟩
        have h := hsm hj
        simp only [Function.comp, hval] at h
        simpa [Function.comp, e] using h
      · rintro ⟨hI, hsm⟩
        refine ⟨fun i => by simpa [hval] using hI (e.symm i), fun j₁ j₂ hj => ?_⟩
        simp only [Function.comp, hval]
        simpa [Function.comp, e] using hsm hj
    rw [← hpre, hmp.measure_preimage (hcell_meas σ).nullMeasurableSet]
  have hdisj : Pairwise (Disjoint on cell) := by
    intro σ₁ σ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    apply hne
    ext j
    have hcard : ∀ (σ : Fin m ≃ ι), StrictMono (x ∘ σ) →
        (Finset.univ.filter fun i : ι => x i < x (σ j)).card = j.1 := by
      intro σ hsm
      have himg : Finset.univ.filter (fun i : ι => x i < x (σ j)) =
          (Finset.univ.filter fun j' : Fin m => j' < j).image σ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt
          refine ⟨σ.symm i, ?_, by simp⟩
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
          · have : x i = x (σ j) := by rw [heq, σ.apply_symm_apply]
            linarith
          · exact not_lt.mpr (le_of_lt (hsm hgt)) (by simpa using hlt)
        · rintro ⟨j', hj', rfl⟩
          exact hsm hj'
      rw [himg, Finset.card_image_of_injective _ σ.injective]
      have hIio : (Finset.univ.filter fun j' : Fin m => j' < j) = Finset.Iio j := by
        ext j'; simp
      rw [hIio, Fin.card_Iio]
    have hc1 := hcard σ₁ hx1.2
    have hc2 := hcard σ₂ hx2.2
    rcases lt_trichotomy (x (σ₁ j)) (x (σ₂ j)) with hlt | heq | hgt
    · have hsub : Finset.univ.filter (fun i : ι => x i < x (σ₁ j)) ⊂
          Finset.univ.filter (fun i : ι => x i < x (σ₂ j)) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_trans hi hlt
        · have hmem : σ₁ j ∈ Finset.univ.filter (fun i : ι => x i < x (σ₂ j)) := by simp [hlt]
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      have := Finset.card_lt_card hsub; omega
    · have hxinj : Function.Injective x := fun a b hab => by
        have := hx1.2.injective
          (show (x ∘ σ₁) (σ₁.symm a) = (x ∘ σ₁) (σ₁.symm b) by simpa using hab)
        exact σ₁.symm.injective this
      exact hxinj heq
    · have hsub : Finset.univ.filter (fun i : ι => x i < x (σ₂ j)) ⊂
          Finset.univ.filter (fun i : ι => x i < x (σ₁ j)) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          exact lt_trans hi hgt
        · have hmem : σ₂ j ∈ Finset.univ.filter (fun i : ι => x i < x (σ₁ j)) := by simp [hgt]
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      have := Finset.card_lt_card hsub; omega
  have hunion : (⋃ σ : Fin m ≃ ι, cell σ) =
      {x : ι → ℝ | (∀ i, x i ∈ Ioo a b) ∧ Function.Injective x} := by
    ext x
    simp only [mem_iUnion, cell, mem_ofPred_eq]
    constructor
    · rintro ⟨σ, hI, hsm⟩
      refine ⟨hI, fun i₁ i₂ h => ?_⟩
      have := hsm.injective (show (x ∘ σ) (σ.symm i₁) = (x ∘ σ) (σ.symm i₂) by simpa using h)
      exact σ.symm.injective this
    · rintro ⟨hI, hinj⟩
      have hbij : Function.Bijective (fun i : ι =>
          (⟨arrivalRank x i, arrivalRank_lt_card x i⟩ : Fin m)) := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h => ?_, by simp [m]⟩
        exact arrivalRank_inj hinj (congr_arg Fin.val h)
      let σ : Fin m ≃ ι := (Equiv.ofBijective _ hbij).symm
      refine ⟨σ, hI, fun j₁ j₂ hj => ?_⟩
      have hr : ∀ j : Fin m, arrivalRank x (σ j) = j.1 := fun j =>
        congr_arg Fin.val (Equiv.ofBijective_apply_symm_apply _ hbij j)
      exact (arrivalRank_lt_iff (t := x)).mp (by rw [hr, hr]; exact hj)
  have hbox : arrivalMeasure ι {x : ι → ℝ | (∀ i, x i ∈ Ioo a b) ∧ Function.Injective x} =
      ENNReal.ofReal ((b - a) ^ m) := by
    have hae_eq : ({x : ι → ℝ | (∀ i, x i ∈ Ioo a b) ∧ Function.Injective x} : Set (ι → ℝ)) =ᵐ[
        arrivalMeasure ι] Set.univ.pi (fun _ : ι => Ioo a b) := by
      filter_upwards [ae_injective_and_mem_Ioo (α := ι)] with x hx
      exact ⟨fun h i _ => h.1 i, fun h => ⟨fun i => h i (mem_univ i), hx.1⟩⟩
    rw [measure_congr hae_eq, arrivalMeasure_eq_pi, Measure.pi_pi]
    simp only [uniformMeasure_zero_one_Ioo ha hb, Finset.prod_const, Finset.card_univ]
    rw [← ENNReal.ofReal_pow (sub_nonneg.mpr hab)]
  have hsum : arrivalMeasure ι (⋃ σ : Fin m ≃ ι, cell σ) =
      (m.factorial : ℝ≥0∞) * arrivalMeasure ι (cell π) := by
    rw [measure_iUnion hdisj hcell_meas, tsum_fintype]
    simp only [hcell_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_eq : Fintype.card (Fin m ≃ ι) = m.factorial := by
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin m)) (Fintype.equivFin ι)),
        Fintype.card_perm, Fintype.card_fin]
    rw [hcard_eq]
  rw [hunion, hbox] at hsum
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfact_ne0 : (m.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have hfact_neTop : (m.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul : (m.factorial : ℝ≥0∞) *
      ENNReal.ofReal ((b - a) ^ m / (m.factorial : ℝ)) = ENNReal.ofReal ((b - a) ^ m) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (le_of_lt hfact_pos),
      mul_div_cancel₀ _ (ne_of_gt hfact_pos)]
  have hres := (ENNReal.mul_right_inj hfact_ne0 hfact_neTop).mp (hsum.symm.trans hmul.symm)
  exact hres

private theorem simplex_measure_fin_eq (n : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Measure.pi (fun _ : Fin n => TauCeti.Probability.uniformMeasure 0 1)
      {x : Fin n → ℝ | (∀ i, x i ∈ Ioo a b) ∧ StrictMono x} =
      ENNReal.ofReal ((b - a) ^ n / n.factorial) := by
  have hs := simplex_measure_eq (ι := Fin n) (finCongr (Fintype.card_fin n)) ha hab hb
  rw [arrivalMeasure_eq_pi] at hs
  have hset : {x : Fin n → ℝ | (∀ i, x i ∈ Ioo a b) ∧
      StrictMono (x ∘ finCongr (Fintype.card_fin n))} =
      {x : Fin n → ℝ | (∀ i, x i ∈ Ioo a b) ∧ StrictMono x} := by
    ext x
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro _
    constructor
    · intro h i₁ i₂ hij
      have h' := h (show (finCongr (Fintype.card_fin n)).symm i₁ <
        (finCongr (Fintype.card_fin n)).symm i₂ from hij)
      simpa [Function.comp] using h'
    · intro h i₁ i₂ hij
      exact h (show finCongr (Fintype.card_fin n) i₁ <
        finCongr (Fintype.card_fin n) i₂ from hij)
  rw [hset, Fintype.card_fin] at hs
  exact hs

private lemma card_fin_equiv_finset {γ : Type*} [DecidableEq γ] (Z : Finset γ) :
    Fintype.card (Fin Z.card ≃ Z) = Z.card.factorial := by
  have e1 : Z ≃ Fin Z.card := (Fintype.equivFin Z).trans (finCongr (Fintype.card_coe Z))
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin Z.card)) e1),
    Fintype.card_perm, Fintype.card_fin]

private theorem card_good_perms_ge {γ : Type*} {Z : Finset γ} {k : ℕ}
    (F : Set γ → Set γ) (hF : ∀ X ⊆ (Z : Set γ), (F X).Finite ∧ (F X).ncard ≤ k) :
    ∀ r ≤ Z.card - k,
      (Z.card - k).descFactorial r * (Z.card - r).factorial ≤
        Nat.card {π : Fin Z.card ≃ Z //
          ∀ j : Fin Z.card, Z.card - r ≤ j.1 →
            (π j).1 ∉ F {x | ∃ i : Fin Z.card, i.1 ≤ j.1 ∧ (π i).1 = x}} := by
  classical
  intro r
  induction r generalizing Z with
  | zero =>
    intro _
    simp only [Nat.descFactorial_zero, one_mul, Nat.sub_zero, Nat.card_eq_fintype_card]
    have hall : ∀ π : Fin Z.card ≃ Z,
        ∀ j : Fin Z.card, Z.card ≤ j.1 →
          (π j).1 ∉ F {x | ∃ i : Fin Z.card, i.1 ≤ j.1 ∧ (π i).1 = x} :=
      fun _ j hj => absurd j.2 (not_lt.mpr hj)
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv hall), card_fin_equiv_finset Z]
  | succ r ih =>
    intro hr
    have hpos : 0 < Z.card := by omega
    let m := Z.card
    rw [Nat.card_eq_fintype_card]
    let goodLast : Finset Z := Finset.univ.filter fun z : Z => z.1 ∉ F (Z : Set γ)
    have hgoodLast_card : m - k ≤ goodLast.card := by
      have hbad : (Finset.univ.filter fun z : Z => z.1 ∈ F (Z : Set γ)).card ≤ k := by
        have himg : ((Finset.univ.filter fun z : Z => z.1 ∈ F (Z : Set γ)).image Subtype.val :
            Set γ) ⊆ F (Z : Set γ) := by
          intro x hx
          simp only [Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_filter,
            Finset.mem_univ, true_and] at hx
          rcases hx with ⟨z, hz, rfl⟩
          exact hz
        calc (Finset.univ.filter fun z : Z => z.1 ∈ F (Z : Set γ)).card
          _ = ((Finset.univ.filter fun z : Z => z.1 ∈ F (Z : Set γ)).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ = (((Finset.univ.filter fun z : Z => z.1 ∈ F (Z : Set γ)).image Subtype.val :
              Finset γ) : Set γ).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ (F (Z : Set γ)).ncard := Set.ncard_le_ncard himg (hF (Z : Set γ) Subset.rfl).1
          _ ≤ k := (hF (Z : Set γ) Subset.rfl).2
      have hcompl := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Z))
        (fun z : Z => z.1 ∈ F (Z : Set γ))
      simp only [Finset.card_univ, Fintype.card_coe] at hcompl
      change _ + goodLast.card = m at hcompl
      omega
    let P_all : Finset (Fin m ≃ Z) := Finset.univ.filter fun π : Fin m ≃ Z =>
      ∀ j : Fin m, m - (r + 1) ≤ j.1 →
        (π j).1 ∉ F {x | ∃ i : Fin m, i.1 ≤ j.1 ∧ (π i).1 = x}
    have hP_card : Fintype.card {π : Fin m ≃ Z //
        ∀ j : Fin m, m - (r + 1) ≤ j.1 →
          (π j).1 ∉ F {x | ∃ i : Fin m, i.1 ≤ j.1 ∧ (π i).1 = x}} = P_all.card :=
      Fintype.card_subtype _
    rw [hP_card]
    have hsplit : ∑ z ∈ goodLast,
        (P_all.filter fun π => π ⟨m - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ = z).card ≤
        P_all.card := by
      have hdisj : Set.PairwiseDisjoint (goodLast : Set Z)
          (fun z => P_all.filter fun π => π ⟨m - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ = z) := by
        intro z₁ _ z₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro π h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_le_card ?_
      intro π hπ
      rw [Finset.mem_biUnion] at hπ
      rcases hπ with ⟨_, _, hmem⟩
      exact (Finset.mem_filter.mp hmem).1
    have hfiber : ∀ z ∈ goodLast,
        (m - 1 - k).descFactorial r * (m - 1 - r).factorial ≤
          (P_all.filter fun π => π ⟨m - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ = z).card := by
      intro z hz
      have hznot : z.1 ∉ F (Z : Set γ) := (Finset.mem_filter.mp hz).2
      let Z' : Finset γ := Z.erase z.1
      have hZ'_card : Z'.card = m - 1 := Finset.card_erase_of_mem z.2
      have hF' : ∀ X ⊆ (Z' : Set γ), (F X).Finite ∧ (F X).ncard ≤ k := fun X hX =>
        hF X (hX.trans (Finset.coe_subset.mpr (Finset.erase_subset z.1 Z)))
      have hih := ih (Z := Z') hF' (by omega)
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hih
      let P' : Finset (Fin Z'.card ≃ Z') := Finset.univ.filter fun π' : Fin Z'.card ≃ Z' =>
        ∀ j : Fin Z'.card, Z'.card - r ≤ j.1 →
          (π' j).1 ∉ F {x | ∃ i : Fin Z'.card, i.1 ≤ j.1 ∧ (π' i).1 = x}
      let lift : (Fin Z'.card ≃ Z') → (Fin m ≃ Z) := fun π' =>
        { toFun := fun j =>
            if hj : j.1 < Z'.card then
              ⟨(π' ⟨j.1, hj⟩).1, Finset.mem_of_mem_erase (π' ⟨j.1, hj⟩).2⟩
            else z
          invFun := fun y =>
            if hy : y.1 = z.1 then ⟨m - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
            else
              let j' := π'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩
              ⟨j'.1, by omega⟩
          left_inv := fun j => by
            dsimp only
            by_cases hj : j.1 < Z'.card
            · simp only [hj, ↓reduceDIte]
              have hne : (π' ⟨j.1, hj⟩).1 ≠ z.1 := (Finset.mem_erase.mp (π' ⟨j.1, hj⟩).2).1
              simp only [hne, ↓reduceDIte]
              ext
              have hsub : (⟨(π' ⟨j.1, hj⟩).1,
                  Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (π' ⟨j.1, hj⟩).2⟩⟩ : Z') =
                  π' ⟨j.1, hj⟩ := Subtype.ext rfl
              change (π'.symm ⟨(π' ⟨j.1, hj⟩).1, _⟩).1 = j.1
              rw [hsub, Equiv.symm_apply_apply]
            · simp only [hj, ↓reduceDIte]
              ext
              change m - 1 = j.1
              have hjlt := j.2
              omega
          right_inv := fun y => by
            dsimp only
            by_cases hy : y.1 = z.1
            · simp only [hy, ↓reduceDIte]
              have hnot : ¬ (m - 1 < Z'.card) := by omega
              simp only [hnot, ↓reduceDIte]
              exact Subtype.ext hy.symm
            · simp only [hy, ↓reduceDIte]
              have hlt : (π'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1 < Z'.card :=
                (π'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2
              simp only [hlt, ↓reduceDIte]
              ext
              have hsub : (⟨(π'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1, hlt⟩ :
                  Fin Z'.card) = π'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := Fin.ext rfl
              change (π' ⟨(π'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1, hlt⟩).1 = y.1
              rw [hsub, Equiv.apply_symm_apply] }
      have hlift_inj : Function.Injective lift := by
        intro π₁ π₂ heq
        ext j
        have h := congr_arg (fun f : Fin m ≃ Z => (f ⟨j.1, by omega⟩).1) heq
        simpa [lift, j.2] using h
      have hlift_mem : ∀ π' ∈ P', lift π' ∈
          P_all.filter fun π => π ⟨m - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ = z := by
        intro π' hπ'
        have hgood' := (Finset.mem_filter.mp hπ').2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩, ?_⟩
        · by_cases hlt : j.1 < Z'.card
          · have hpref : {x | ∃ i : Fin m, i.1 ≤ j.1 ∧ (lift π' i).1 = x} =
                {x | ∃ i : Fin Z'.card, i.1 ≤ j.1 ∧ (π' i).1 = x} := by
              ext x
              simp only [mem_ofPred_eq]
              constructor
              · rintro ⟨i, hij, rfl⟩
                have hi' : i.1 < Z'.card := lt_of_le_of_lt hij hlt
                exact ⟨⟨i.1, hi'⟩, hij, by simp [lift, hi']⟩
              · rintro ⟨i, hij, rfl⟩
                exact ⟨⟨i.1, by omega⟩, hij, by simp [lift, i.2]⟩
            rw [hpref]
            have hge' : Z'.card - r ≤ (⟨j.1, hlt⟩ : Fin Z'.card).1 := by
              change Z'.card - r ≤ j.1
              omega
            simpa [lift, hlt] using hgood' ⟨j.1, hlt⟩ hge'
          · have hpref : {x | ∃ i : Fin m, i.1 ≤ j.1 ∧ (lift π' i).1 = x} = (Z : Set γ) := by
              ext x
              simp only [mem_ofPred_eq, Finset.mem_coe]
              constructor
              · rintro ⟨i, _, rfl⟩
                exact (lift π' i).2
              · intro hx
                refine ⟨(lift π').symm ⟨x, hx⟩, ?_, by simp⟩
                have := ((lift π').symm ⟨x, hx⟩).2
                omega
            rw [hpref]
            simpa [lift, hlt] using hznot
        · have hnot : ¬ (m - 1 < Z'.card) := by omega
          simp [lift, hnot]
      have hih' : (m - 1 - k).descFactorial r * (m - 1 - r).factorial ≤ P'.card := by
        simpa [P', hZ'_card] using hih
      calc (m - 1 - k).descFactorial r * (m - 1 - r).factorial
        _ ≤ P'.card := hih'
        _ = (P'.image lift).card := (Finset.card_image_of_injective P' hlift_inj).symm
        _ ≤ (P_all.filter fun π => π ⟨m - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ = z).card :=
            Finset.card_le_card fun π hπ => by
              rcases Finset.mem_image.mp hπ with ⟨π', hπ', rfl⟩
              exact hlift_mem π' hπ'
    have hcomb : (m - k).descFactorial (r + 1) * (m - (r + 1)).factorial =
        (m - k) * ((m - 1 - k).descFactorial r * (m - 1 - r).factorial) := by
      have h1 : m - 1 - k = m - k - 1 := by omega
      have h2 : m - 1 - r = m - (r + 1) := by omega
      rw [h1, h2, ← mul_assoc]
      congr 1
      have hmk : 1 ≤ m - k := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hmk
      rw [hd]
      have hsub : d + 1 - 1 = d := by omega
      rw [hsub, Nat.succ_descFactorial_succ]
    calc (m - k).descFactorial (r + 1) * (m - (r + 1)).factorial
      _ = (m - k) * ((m - 1 - k).descFactorial r * (m - 1 - r).factorial) := hcomb
      _ ≤ goodLast.card * ((m - 1 - k).descFactorial r * (m - 1 - r).factorial) :=
          Nat.mul_le_mul_right _ hgoodLast_card
      _ = ∑ _z ∈ goodLast, ((m - 1 - k).descFactorial r * (m - 1 - r).factorial) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ goodLast,
            (P_all.filter fun π => π ⟨m - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ = z).card :=
          Finset.sum_le_sum hfiber
      _ ≤ P_all.card := hsplit

private def cellZ {β : Type*} (p t : ℝ) (Z : Finset β) (r : ℕ) (π : Fin Z.card ≃ Z) :
    Set (β → ℝ) :=
  {x : β → ℝ |
    (∀ b : β, b ∉ Z → x b ∈ Ioo t 1) ∧
    (∀ j : Fin Z.card, j.1 < Z.card - r → x (π j).1 ∈ Ioo 0 p) ∧
    (∀ j : Fin Z.card, Z.card - r ≤ j.1 → x (π j).1 ∈ Ioo p t) ∧
    StrictMono (fun j : Fin Z.card => x (π j).1)}

private theorem cellZ_measurableSet {β : Type*} [Countable β] (p t : ℝ)
    (Z : Finset β) (r : ℕ) (π : Fin Z.card ≃ Z) :
    MeasurableSet (cellZ p t Z r π) := by
  have h1 : MeasurableSet {x : β → ℝ | ∀ b : β, b ∉ Z → x b ∈ Ioo t 1} := by
    have : {x : β → ℝ | ∀ b : β, b ∉ Z → x b ∈ Ioo t 1} =
        ⋂ b : β, ⋂ (_ : b ∉ Z), (fun x : β → ℝ => x b) ⁻¹' Ioo t 1 := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun _ =>
      measurable_pi_apply b measurableSet_Ioo
  have h2 : MeasurableSet {x : β → ℝ | ∀ j : Fin Z.card, j.1 < Z.card - r →
      x (π j).1 ∈ Ioo 0 p} := by
    have : {x : β → ℝ | ∀ j : Fin Z.card, j.1 < Z.card - r → x (π j).1 ∈ Ioo 0 p} =
        ⋂ j : Fin Z.card, ⋂ (_ : j.1 < Z.card - r),
          (fun x : β → ℝ => x (π j).1) ⁻¹' Ioo 0 p := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurable_pi_apply (π j).1 measurableSet_Ioo
  have h3 : MeasurableSet {x : β → ℝ | ∀ j : Fin Z.card, Z.card - r ≤ j.1 →
      x (π j).1 ∈ Ioo p t} := by
    have : {x : β → ℝ | ∀ j : Fin Z.card, Z.card - r ≤ j.1 → x (π j).1 ∈ Ioo p t} =
        ⋂ j : Fin Z.card, ⋂ (_ : Z.card - r ≤ j.1),
          (fun x : β → ℝ => x (π j).1) ⁻¹' Ioo p t := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurable_pi_apply (π j).1 measurableSet_Ioo
  have h4 : MeasurableSet {x : β → ℝ | StrictMono (fun j : Fin Z.card => x (π j).1)} := by
    have : {x : β → ℝ | StrictMono (fun j : Fin Z.card => x (π j).1)} =
        ⋂ j₁ : Fin Z.card, ⋂ j₂ : Fin Z.card, ⋂ (_ : j₁ < j₂),
          {x : β → ℝ | x (π j₁).1 < x (π j₂).1} := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h j₁ j₂ hj => h hj, fun h j₁ j₂ hj => h j₁ j₂ hj⟩
    rw [this]
    exact MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
      MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply (π j₁).1) (measurable_pi_apply (π j₂).1)
  have heq : cellZ p t Z r π =
      ({x : β → ℝ | ∀ b : β, b ∉ Z → x b ∈ Ioo t 1} ∩
       {x : β → ℝ | ∀ j : Fin Z.card, j.1 < Z.card - r → x (π j).1 ∈ Ioo 0 p}) ∩
      ({x : β → ℝ | ∀ j : Fin Z.card, Z.card - r ≤ j.1 → x (π j).1 ∈ Ioo p t} ∩
       {x : β → ℝ | StrictMono (fun j : Fin Z.card => x (π j).1)}) := by
    ext x; simp [cellZ, and_assoc]
  rw [heq]
  exact (h1.inter h2).inter (h3.inter h4)

private theorem cellZ_measure {β : Type*} [Fintype β] {p t : ℝ}
    (hp0 : 0 < p) (hpt : p < t) (ht1 : t < 1)
    (Z : Finset β) (r : ℕ) (hr : r ≤ Z.card) (π : Fin Z.card ≃ Z) :
    arrivalMeasure β (cellZ p t Z r π) =
      ENNReal.ofReal ((p ^ (Z.card - r) / (Z.card - r).factorial) *
        ((t - p) ^ r / r.factorial) * (1 - t) ^ (Fintype.card β - Z.card)) := by
  classical
  have ht0 : 0 < t := lt_trans hp0 hpt
  have hp1 : p ≤ 1 := le_of_lt (lt_trans hpt ht1)
  have hmp1 := measurePreserving_piEquivPiSubtypeProd
    (fun _ : β => TauCeti.Probability.uniformMeasure 0 1) (fun b : β => b ∈ Z)
  let A_in : Set (Z → ℝ) :=
    {y : Z → ℝ |
      (∀ j : Fin Z.card, j.1 < Z.card - r → y (π j) ∈ Ioo 0 p) ∧
      (∀ j : Fin Z.card, Z.card - r ≤ j.1 → y (π j) ∈ Ioo p t) ∧
      StrictMono (fun j : Fin Z.card => y (π j))}
  let A_out : Set ({b : β // b ∉ Z} → ℝ) := Set.univ.pi (fun _ => Ioo t 1)
  have hpre1 : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : β => ℝ) (fun b => b ∈ Z)) ⁻¹'
      (A_in ×ˢ A_out) = cellZ p t Z r π := by
    ext x
    simp only [mem_preimage, mem_prod, A_in, A_out, cellZ, mem_ofPred_eq, Set.mem_pi,
      mem_univ, true_implies, Subtype.forall]
    tauto
  have hAout_meas : MeasurableSet A_out :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hAin_meas : MeasurableSet A_in := by
    have h1 : MeasurableSet {y : Z → ℝ | ∀ j : Fin Z.card, j.1 < Z.card - r →
        y (π j) ∈ Ioo 0 p} := by
      have : {y : Z → ℝ | ∀ j : Fin Z.card, j.1 < Z.card - r → y (π j) ∈ Ioo 0 p} =
          ⋂ j : Fin Z.card, ⋂ (_ : j.1 < Z.card - r),
            (fun y : Z → ℝ => y (π j)) ⁻¹' Ioo 0 p := by ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurable_pi_apply (π j) measurableSet_Ioo
    have h2 : MeasurableSet {y : Z → ℝ | ∀ j : Fin Z.card, Z.card - r ≤ j.1 →
        y (π j) ∈ Ioo p t} := by
      have : {y : Z → ℝ | ∀ j : Fin Z.card, Z.card - r ≤ j.1 → y (π j) ∈ Ioo p t} =
          ⋂ j : Fin Z.card, ⋂ (_ : Z.card - r ≤ j.1),
            (fun y : Z → ℝ => y (π j)) ⁻¹' Ioo p t := by ext y; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurable_pi_apply (π j) measurableSet_Ioo
    have h3 : MeasurableSet {y : Z → ℝ | StrictMono (fun j : Fin Z.card => y (π j))} := by
      have : {y : Z → ℝ | StrictMono (fun j : Fin Z.card => y (π j))} =
          ⋂ j₁ : Fin Z.card, ⋂ j₂ : Fin Z.card, ⋂ (_ : j₁ < j₂),
            {y : Z → ℝ | y (π j₁) < y (π j₂)} := by
        ext y
        simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h j₁ j₂ hj => h hj, fun h j₁ j₂ hj => h j₁ j₂ hj⟩
      rw [this]
      exact MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
        MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply (π j₁)) (measurable_pi_apply (π j₂))
    exact h1.inter (h2.inter h3)
  rw [← hpre1, arrivalMeasure_eq_pi,
    hmp1.measure_preimage (hAin_meas.prod hAout_meas).nullMeasurableSet, Measure.prod_prod]
  have hout_val : Measure.pi (fun _ : {b : β // b ∉ Z} =>
      TauCeti.Probability.uniformMeasure 0 1) A_out =
      ENNReal.ofReal ((1 - t) ^ (Fintype.card β - Z.card)) := by
    rw [Measure.pi_pi]
    simp only [uniformMeasure_zero_one_Ioo (le_of_lt ht0) le_rfl,
      Finset.prod_const, Finset.card_univ]
    have hcard_out : Fintype.card {b : β // b ∉ Z} = Fintype.card β - Z.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hcard_out, ← ENNReal.ofReal_pow (sub_nonneg.mpr (le_of_lt ht1))]
  let eSplit : Fin (Z.card - r) ⊕ Fin r ≃ Z :=
    { toFun := fun s => match s with
        | Sum.inl i => π ⟨i.1, by omega⟩
        | Sum.inr j => π ⟨Z.card - r + j.1, by omega⟩
      invFun := fun z =>
        let idx := π.symm z
        if h : idx.1 < Z.card - r then Sum.inl ⟨idx.1, h⟩
        else Sum.inr ⟨idx.1 - (Z.card - r), by omega⟩
      left_inv := fun s => by
        cases s with
        | inl i => simp [i.2]
        | inr j =>
          have hnot : ¬ (Z.card - r + j.1 < Z.card - r) := by omega
          simp [hnot]
      right_inv := fun z => by
        dsimp only
        split_ifs with h
        · simp
        · have hsum_eq : Z.card - r + ((π.symm z).1 - (Z.card - r)) = (π.symm z).1 := by
            have := (π.symm z).2; omega
          have heq : (⟨Z.card - r + ((π.symm z).1 - (Z.card - r)), by omega⟩ : Fin Z.card) =
              π.symm z := Fin.ext hsum_eq
          change π ⟨Z.card - r + ((π.symm z).1 - (Z.card - r)), _⟩ = z
          rw [heq, Equiv.apply_symm_apply] }
  have hmp2 := measurePreserving_piCongrLeft
    (fun _ : Z => TauCeti.Probability.uniformMeasure 0 1) eSplit
  have hmp3 := measurePreserving_sumPiEquivProdPi
    (fun _ : Fin (Z.card - r) ⊕ Fin r => TauCeti.Probability.uniformMeasure 0 1)
  have hpiCongr_val : ∀ (w : Fin (Z.card - r) ⊕ Fin r → ℝ) (z : Z),
      MeasurableEquiv.piCongrLeft (fun _ : Z => ℝ) eSplit w z = w (eSplit.symm z) :=
    fun w z => by simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]
  let B_low : Set (Fin (Z.card - r) → ℝ) :=
    {w | (∀ i, w i ∈ Ioo 0 p) ∧ StrictMono w}
  let B_high : Set (Fin r → ℝ) :=
    {w | (∀ j, w j ∈ Ioo p t) ∧ StrictMono w}
  have hBlow_meas : MeasurableSet B_low := by
    have h1 : MeasurableSet {w : Fin (Z.card - r) → ℝ | ∀ i, w i ∈ Ioo 0 p} := by
      have : {w : Fin (Z.card - r) → ℝ | ∀ i, w i ∈ Ioo 0 p} =
          ⋂ i, (fun w : Fin (Z.card - r) → ℝ => w i) ⁻¹' Ioo 0 p := by ext w; simp
      rw [this]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioo
    have h2 : MeasurableSet {w : Fin (Z.card - r) → ℝ | StrictMono w} := by
      have : {w : Fin (Z.card - r) → ℝ | StrictMono w} =
          ⋂ i₁, ⋂ i₂, ⋂ (_ : i₁ < i₂), {w : Fin (Z.card - r) → ℝ | w i₁ < w i₂} := by
        ext w; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h a b hab => h hab, fun h a b hab => h a b hab⟩
      rw [this]
      exact MeasurableSet.iInter fun i₁ => MeasurableSet.iInter fun i₂ =>
        MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply i₁) (measurable_pi_apply i₂)
    exact h1.inter h2
  have hBhigh_meas : MeasurableSet B_high := by
    have h1 : MeasurableSet {w : Fin r → ℝ | ∀ j, w j ∈ Ioo p t} := by
      have : {w : Fin r → ℝ | ∀ j, w j ∈ Ioo p t} =
          ⋂ j, (fun w : Fin r → ℝ => w j) ⁻¹' Ioo p t := by ext w; simp
      rw [this]
      exact MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo
    have h2 : MeasurableSet {w : Fin r → ℝ | StrictMono w} := by
      have : {w : Fin r → ℝ | StrictMono w} =
          ⋂ j₁, ⋂ j₂, ⋂ (_ : j₁ < j₂), {w : Fin r → ℝ | w j₁ < w j₂} := by
        ext w; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun h a b hab => h hab, fun h a b hab => h a b hab⟩
      rw [this]
      exact MeasurableSet.iInter fun j₁ => MeasurableSet.iInter fun j₂ =>
        MeasurableSet.iInter fun _ =>
          measurableSet_lt (measurable_pi_apply j₁) (measurable_pi_apply j₂)
    exact h1.inter h2
  have hpre23 : (MeasurableEquiv.piCongrLeft (fun _ : Z => ℝ) eSplit) ⁻¹' A_in =
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (Z.card - r) ⊕ Fin r => ℝ)) ⁻¹'
        (B_low ×ˢ B_high) := by
    ext w
    simp only [mem_preimage, mem_prod, A_in, B_low, B_high, mem_ofPred_eq, hpiCongr_val,
      MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply]
    constructor
    · rintro ⟨hlo, hhi, hsm⟩
      refine ⟨⟨fun i => ?_, fun i₁ i₂ hi => ?_⟩, ⟨fun j => ?_, fun j₁ j₂ hj => ?_⟩⟩
      · have h := hlo ⟨i.1, by omega⟩ i.2
        have heq : eSplit.symm (π ⟨i.1, by omega⟩) = Sum.inl i :=
          eSplit.symm_apply_apply (Sum.inl i)
        simpa [heq] using h
      · have h := hsm (show (⟨i₁.1, by omega⟩ : Fin Z.card) < ⟨i₂.1, by omega⟩ from hi)
        have heq1 : eSplit.symm (π ⟨i₁.1, by omega⟩) = Sum.inl i₁ :=
          eSplit.symm_apply_apply (Sum.inl i₁)
        have heq2 : eSplit.symm (π ⟨i₂.1, by omega⟩) = Sum.inl i₂ :=
          eSplit.symm_apply_apply (Sum.inl i₂)
        simpa [heq1, heq2] using h
      · have h := hhi ⟨Z.card - r + j.1, by omega⟩ (Nat.le_add_right _ _)
        have heq : eSplit.symm (π ⟨Z.card - r + j.1, by omega⟩) = Sum.inr j :=
          eSplit.symm_apply_apply (Sum.inr j)
        simpa [heq] using h
      · have h := hsm (show (⟨Z.card - r + j₁.1, by omega⟩ : Fin Z.card) <
            ⟨Z.card - r + j₂.1, by omega⟩ from Nat.add_lt_add_left hj _)
        have heq1 : eSplit.symm (π ⟨Z.card - r + j₁.1, by omega⟩) = Sum.inr j₁ :=
          eSplit.symm_apply_apply (Sum.inr j₁)
        have heq2 : eSplit.symm (π ⟨Z.card - r + j₂.1, by omega⟩) = Sum.inr j₂ :=
          eSplit.symm_apply_apply (Sum.inr j₂)
        simpa [heq1, heq2] using h
    · rintro ⟨⟨hlo, hsm_lo⟩, ⟨hhi, hsm_hi⟩⟩
      have heq_inl : ∀ (j : Fin Z.card) (hj : j.1 < Z.card - r),
          eSplit.symm (π j) = Sum.inl ⟨j.1, hj⟩ := fun j hj => by
        apply eSplit.symm_apply_eq.mpr; simp [eSplit]
      have heq_inr : ∀ (j : Fin Z.card) (hj : Z.card - r ≤ j.1),
          eSplit.symm (π j) = Sum.inr ⟨j.1 - (Z.card - r), by omega⟩ := fun j hj => by
        apply eSplit.symm_apply_eq.mpr
        simp only [eSplit, Equiv.coe_fn_mk]
        congr 1
        refine Fin.ext ?_
        change j.1 = Z.card - r + (j.1 - (Z.card - r))
        omega
      refine ⟨fun j hj => by rw [heq_inl j hj]; exact hlo ⟨j.1, hj⟩,
        fun j hj => by rw [heq_inr j hj]; exact hhi ⟨j.1 - (Z.card - r), by omega⟩,
        fun j₁ j₂ hlt => ?_⟩
      dsimp only
      by_cases h1 : j₁.1 < Z.card - r <;> by_cases h2 : j₂.1 < Z.card - r
      · rw [heq_inl j₁ h1, heq_inl j₂ h2]; exact hsm_lo hlt
      · rw [heq_inl j₁ h1, heq_inr j₂ (not_lt.mp h2)]
        exact lt_trans (hlo ⟨j₁.1, h1⟩).2 (hhi ⟨j₂.1 - (Z.card - r), by omega⟩).1
      · exfalso; have := Fin.lt_def.mp hlt; omega
      · rw [heq_inr j₁ (not_lt.mp h1), heq_inr j₂ (not_lt.mp h2)]
        exact hsm_hi (Nat.sub_lt_sub_right (not_lt.mp h1) hlt)
  have hin_val : Measure.pi (fun _ : Z => TauCeti.Probability.uniformMeasure 0 1) A_in =
      ENNReal.ofReal ((p ^ (Z.card - r) / (Z.card - r).factorial) *
        ((t - p) ^ r / r.factorial)) := by
    rw [← hmp2.measure_preimage hAin_meas.nullMeasurableSet, hpre23,
      hmp3.measure_preimage (hBlow_meas.prod hBhigh_meas).nullMeasurableSet, Measure.prod_prod]
    have h1 : Measure.pi (fun _ : Fin (Z.card - r) => TauCeti.Probability.uniformMeasure 0 1)
        B_low = ENNReal.ofReal (p ^ (Z.card - r) / (Z.card - r).factorial) := by
      simpa [B_low, sub_zero] using
        simplex_measure_fin_eq (Z.card - r) le_rfl (le_of_lt hp0) hp1
    have h2 : Measure.pi (fun _ : Fin r => TauCeti.Probability.uniformMeasure 0 1)
        B_high = ENNReal.ofReal ((t - p) ^ r / r.factorial) :=
      simplex_measure_fin_eq r (le_of_lt hp0) (le_of_lt hpt) (le_of_lt ht1)
    rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
  have hprod_eq : Measure.pi (fun _ : Z => TauCeti.Probability.uniformMeasure 0 1) A_in *
      Measure.pi (fun _ : {b : β // b ∉ Z} => TauCeti.Probability.uniformMeasure 0 1) A_out =
      ENNReal.ofReal ((p ^ (Z.card - r) / (Z.card - r).factorial) *
        ((t - p) ^ r / r.factorial) * (1 - t) ^ (Fintype.card β - Z.card)) := by
    rw [hin_val, hout_val, ← ENNReal.ofReal_mul (by positivity)]
  convert hprod_eq

private theorem cellZ_pairwise_disjoint {β : Type*} {p t : ℝ} (hpt : p < t)
    (P : (Z : Finset β) → ℕ → (Fin Z.card ≃ Z) → Prop) :
    Pairwise (Disjoint on
      fun idx : Σ Z : Finset β, Σ r : Fin (Z.card + 1), {π : Fin Z.card ≃ Z // P Z r.1 π} =>
        cellZ p t idx.1 idx.2.1.1 idx.2.2.1) := by
  classical
  intro idx₁ idx₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hx1 hx2
  apply hne
  have hZeq : idx₁.1 = idx₂.1 := by
    ext b
    have hlt_iff : ∀ (Z : Finset β) (r : ℕ) (π : Fin Z.card ≃ Z),
        x ∈ cellZ p t Z r π → (b ∈ Z ↔ x b < t) := by
      intro Z r π ⟨hout, hlo, hhi, _⟩
      constructor
      · intro hb
        let j := π.symm ⟨b, hb⟩
        have hbj : (π j).1 = b := by simp [j]
        by_cases hj : j.1 < Z.card - r
        · have h := hlo j hj; rw [hbj] at h; exact lt_trans h.2 hpt
        · have h := hhi j (not_lt.mp hj); rw [hbj] at h; exact h.2
      · intro hlt
        by_contra hbnot
        have h := hout b hbnot; linarith [h.1]
    rw [hlt_iff _ _ _ hx1, hlt_iff _ _ _ hx2]
  rcases idx₁ with ⟨Z₁, r₁, π₁, hgood₁⟩
  rcases idx₂ with ⟨Z₂, r₂, π₂, hgood₂⟩
  dsimp only at hZeq
  subst hZeq
  have hreq : r₁ = r₂ := by
    have hcard_hi : ∀ (r : Fin (Z₁.card + 1)) (π : Fin Z₁.card ≃ Z₁),
        x ∈ cellZ p t Z₁ r.1 π → (Z₁.filter fun b => p < x b).card = r.1 := by
      intro r π ⟨_, hlo, hhi, _⟩
      have himg : Z₁.filter (fun b => p < x b) =
          (Finset.univ.filter fun j : Fin Z₁.card => Z₁.card - r.1 ≤ j.1).image
            (fun j => (π j).1) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hbZ, hgt⟩
          refine ⟨π.symm ⟨b, hbZ⟩, ?_, by simp⟩
          by_contra hlt
          have h := hlo (π.symm ⟨b, hbZ⟩) (not_le.mp hlt)
          simp at h
          linarith [h.2]
        · rintro ⟨j, hj, rfl⟩
          exact ⟨(π j).2, (hhi j hj).1⟩
      rw [himg, Finset.card_image_of_injective _ (fun a b h => π.injective (Subtype.ext h))]
      have hcompl := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin Z₁.card)))
        (fun j : Fin Z₁.card => j.1 < Z₁.card - r.1)
      have hlt_card : (Finset.univ.filter fun j : Fin Z₁.card => j.1 < Z₁.card - r.1).card =
          Z₁.card - r.1 := by
        let f : Fin (Z₁.card - r.1) ↪ Fin Z₁.card :=
          ⟨fun i => ⟨i.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
        have heq : Finset.univ.filter (fun j : Fin Z₁.card => j.1 < Z₁.card - r.1) =
            Finset.univ.map f := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, f]
          exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.2⟩
        rw [heq, Finset.card_map, Finset.card_fin]
      simp only [not_lt, Finset.card_univ, Fintype.card_fin] at hcompl
      have hrle : r.1 ≤ Z₁.card := Nat.lt_succ_iff.mp r.2
      omega
    exact Fin.ext ((hcard_hi r₁ π₁ hx1).symm.trans (hcard_hi r₂ π₂ hx2))
  subst hreq
  have hπeq : π₁ = π₂ := by
    ext j
    have hsm1 := hx1.2.2.2
    have hsm2 := hx2.2.2.2
    have hrank_eq : ∀ (π : Fin Z₁.card ≃ Z₁), StrictMono (fun i => x (π i).1) →
        (Z₁.filter fun b => x b < x (π j).1).card = j.1 := by
      intro π hsm
      have himg : Z₁.filter (fun b => x b < x (π j).1) =
          (Finset.univ.filter fun i : Fin Z₁.card => i < j).image (fun i => (π i).1) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hbZ, hlt⟩
          refine ⟨π.symm ⟨b, hbZ⟩, ?_, by simp⟩
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
          · have : x b = x (π j).1 := by
              have := congr_arg (fun i => x (π i).1) heq
              simpa using this.symm
            linarith
          · have := hsm hgt
            simp at this
            linarith
        · rintro ⟨i, hi, rfl⟩
          exact ⟨(π i).2, hsm hi⟩
      rw [himg, Finset.card_image_of_injective _ (fun a b h => π.injective (Subtype.ext h))]
      have hIio : (Finset.univ.filter fun i : Fin Z₁.card => i < j) = Finset.Iio j := by
        ext i; simp
      rw [hIio, Fin.card_Iio]
    have hc1 := hrank_eq π₁ hsm1
    have hc2 := hrank_eq π₂ hsm2
    rcases lt_trichotomy (x (π₁ j).1) (x (π₂ j).1) with hlt | heq | hgt
    · have hsub : Z₁.filter (fun b => x b < x (π₁ j).1) ⊂
          Z₁.filter (fun b => x b < x (π₂ j).1) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, lt_trans hb.2 hlt⟩
        · have hmem : (π₁ j).1 ∈ Z₁.filter (fun b => x b < x (π₂ j).1) :=
            Finset.mem_filter.mpr ⟨(π₁ j).2, hlt⟩
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      have := Finset.card_lt_card hsub; omega
    · have hxZinj : Function.Injective (fun z : Z₁ => x z.1) := fun z₁ z₂ h => by
        have := hsm1.injective
          (show x (π₁ (π₁.symm z₁)).1 = x (π₁ (π₁.symm z₂)).1 by simpa using h)
        exact π₁.symm.injective this
      exact congr_arg Subtype.val (hxZinj heq)
    · have hsub : Z₁.filter (fun b => x b < x (π₂ j).1) ⊂
          Z₁.filter (fun b => x b < x (π₁ j).1) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun b hb => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter] at hb ⊢; exact ⟨hb.1, lt_trans hb.2 hgt⟩
        · have hmem : (π₂ j).1 ∈ Z₁.filter (fun b => x b < x (π₁ j).1) :=
            Finset.mem_filter.mpr ⟨(π₂ j).2, hgt⟩
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      have := Finset.card_lt_card hsub; omega
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext hπeq))))

private theorem cellZ_sum_ge {β : Type*} [Fintype β] {p t : ℝ} {k : ℕ}
    (hp0 : 0 < p) (hpt : p < t) (ht1 : t < 1) (Z : Finset β)
    (G : Set β → Set β) (hG : ∀ X ⊆ (Z : Set β), (G X).Finite ∧ (G X).ncard ≤ k) :
    ENNReal.ofReal ((p / t) ^ k * t ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card)) ≤
      ∑ r : Fin (Z.card + 1),
        ∑' π : {π : Fin Z.card ≃ Z //
          ∀ j : Fin Z.card, Z.card - r.1 ≤ j.1 →
            (π j).1 ∉ G {x | ∃ i : Fin Z.card, i.1 ≤ j.1 ∧ (π i).1 = x}},
          arrivalMeasure β (cellZ p t Z r.1 π.1) := by
  classical
  have ht0 : 0 < t := lt_trans hp0 hpt
  let isGood : ℕ → (Fin Z.card ≃ Z) → Prop := fun r π =>
    ∀ j : Fin Z.card, Z.card - r ≤ j.1 →
      (π j).1 ∉ G {x | ∃ i : Fin Z.card, i.1 ≤ j.1 ∧ (π i).1 = x}
  have htsum_eq : ∀ r : Fin (Z.card + 1),
      ∑' π : {π : Fin Z.card ≃ Z // isGood r.1 π}, arrivalMeasure β (cellZ p t Z r.1 π.1) =
        (Nat.card {π : Fin Z.card ≃ Z // isGood r.1 π} : ℝ≥0∞) *
          ENNReal.ofReal ((p ^ (Z.card - r.1) / (Z.card - r.1).factorial) *
            ((t - p) ^ r.1 / r.1.factorial) * (1 - t) ^ (Fintype.card β - Z.card)) := by
    intro r
    have hterm : ∀ π : {π : Fin Z.card ≃ Z // isGood r.1 π},
        arrivalMeasure β (cellZ p t Z r.1 π.1) =
          ENNReal.ofReal ((p ^ (Z.card - r.1) / (Z.card - r.1).factorial) *
            ((t - p) ^ r.1 / r.1.factorial) * (1 - t) ^ (Fintype.card β - Z.card)) :=
      fun π => cellZ_measure hp0 hpt ht1 Z r.1 (Nat.lt_succ_iff.mp r.2) π.1
    simp_rw [hterm]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  change ENNReal.ofReal _ ≤ ∑ r : Fin (Z.card + 1),
    ∑' π : {π : Fin Z.card ≃ Z // isGood r.1 π}, arrivalMeasure β (cellZ p t Z r.1 π.1)
  simp_rw [htsum_eq]
  let term : Fin (Z.card + 1) → ℝ≥0∞ := fun r =>
    (Nat.card {π : Fin Z.card ≃ Z // isGood r.1 π} : ℝ≥0∞) *
      ENNReal.ofReal ((p ^ (Z.card - r.1) / (Z.card - r.1).factorial) *
        ((t - p) ^ r.1 / r.1.factorial) * (1 - t) ^ (Fintype.card β - Z.card))
  change ENNReal.ofReal _ ≤ ∑ r : Fin (Z.card + 1), term r
  by_cases hmk : Z.card < k
  · have hle0 : term ⟨0, Nat.zero_lt_succ _⟩ ≤ ∑ r : Fin (Z.card + 1), term r :=
      Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ (⟨0, Nat.zero_lt_succ _⟩ : Fin (Z.card + 1)))
    refine le_trans ?_ hle0
    dsimp only [term]
    have hgood0 : ∀ π : Fin Z.card ≃ Z, isGood 0 π := fun _ j hj =>
      absurd j.2 (not_lt.mpr (by omega))
    have hcard0 : Nat.card {π : Fin Z.card ≃ Z // isGood 0 π} = Z.card.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.subtypeUnivEquiv hgood0),
        card_fin_equiv_finset Z]
    rw [hcard0, Nat.sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hfact_ne : (Z.card.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcancel : (Z.card.factorial : ℝ) *
        (p ^ Z.card / (Z.card.factorial : ℝ) * (1 - t) ^ (Fintype.card β - Z.card)) =
        p ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card) := by field_simp
    rw [hcancel]
    have hpt_le : p / t ≤ 1 := (div_le_one ht0).mpr (le_of_lt hpt)
    have hpt_pow : (p / t) ^ k ≤ (p / t) ^ Z.card :=
      pow_le_pow_of_le_one (by positivity) hpt_le (le_of_lt hmk)
    have hpt_eq : (p / t) ^ Z.card * t ^ Z.card = p ^ Z.card := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (ne_of_gt ht0))]
    calc (p / t) ^ k * t ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card)
      _ ≤ (p / t) ^ Z.card * t ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card) := by
          have : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht1)
          gcongr
      _ = p ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card) := by rw [hpt_eq]
  · have hkm : k ≤ Z.card := not_lt.mp hmk
    let emb : Fin (Z.card - k + 1) ↪ Fin (Z.card + 1) :=
      ⟨fun r => ⟨r.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
    have hsub_sum : ∑ r : Fin (Z.card - k + 1),
        ENNReal.ofReal (((Z.card - k).choose r.1 : ℝ) *
          p ^ (Z.card - r.1) * (t - p) ^ r.1 * (1 - t) ^ (Fintype.card β - Z.card)) ≤
        ∑ r : Fin (Z.card + 1), term r := by
      calc ∑ r : Fin (Z.card - k + 1),
            ENNReal.ofReal (((Z.card - k).choose r.1 : ℝ) *
              p ^ (Z.card - r.1) * (t - p) ^ r.1 * (1 - t) ^ (Fintype.card β - Z.card))
        _ ≤ ∑ r : Fin (Z.card - k + 1), term (emb r) := by
            refine Finset.sum_le_sum fun r _ => ?_
            dsimp only [term]
            have hrle : (emb r).1 ≤ Z.card - k := Nat.lt_succ_iff.mp r.2
            have hcb := card_good_perms_ge G hG (emb r).1 hrle
            have hle_cast : (((Z.card - k).descFactorial r.1 *
                (Z.card - r.1).factorial : ℕ) : ℝ≥0∞) ≤
                (Nat.card {π : Fin Z.card ≃ Z // isGood (emb r).1 π} : ℝ≥0∞) :=
              Nat.cast_le.mpr hcb
            refine le_trans ?_ (mul_le_mul_left hle_cast _)
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            have hdesc : ((Z.card - k).choose r.1 : ℝ) * (r.1.factorial : ℝ) =
                ((Z.card - k).descFactorial r.1 : ℝ) := by
              rw [Nat.descFactorial_eq_factorial_mul_choose]
              push_cast
              ring
            have hf1 : ((Z.card - r.1).factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hf2 : (r.1.factorial : ℝ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            push_cast
            rw [← hdesc]
            have hemb : (emb r).1 = r.1 := rfl
            rw [hemb]
            exact le_of_eq (by field_simp)
        _ = ∑ r ∈ Finset.univ.map emb, term r := by
            rw [Finset.sum_map]
        _ ≤ ∑ r : Fin (Z.card + 1), term r :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le
    refine le_trans ?_ hsub_sum
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => by
      have : 0 ≤ t - p := sub_nonneg.mpr (le_of_lt hpt)
      have : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht1)
      positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hbinom : ∑ r : Fin (Z.card - k + 1),
        ((Z.card - k).choose r.1 : ℝ) * p ^ (Z.card - r.1) * (t - p) ^ r.1 *
          (1 - t) ^ (Fintype.card β - Z.card) =
        (p / t) ^ k * t ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card) := by
      rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun r =>
        ((Z.card - k).choose r : ℝ) * p ^ (Z.card - r) * (t - p) ^ r)]
      have hpow_split : ∀ r ∈ Finset.range (Z.card - k + 1),
          ((Z.card - k).choose r : ℝ) * p ^ (Z.card - r) * (t - p) ^ r =
            p ^ k * (((t - p) ^ r * p ^ ((Z.card - k) - r)) * ((Z.card - k).choose r : ℝ)) := by
        intro r hr
        have hrle : r ≤ Z.card - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hexp : Z.card - r = k + ((Z.card - k) - r) := by omega
        rw [hexp, pow_add]
        ring
      rw [Finset.sum_congr rfl hpow_split, ← Finset.mul_sum, ← add_pow (t - p) p (Z.card - k),
        sub_add_cancel]
      have hpt' : (p / t) ^ k * t ^ Z.card = p ^ k * t ^ (Z.card - k) := by
        have hz : Z.card = k + (Z.card - k) := by omega
        conv_lhs => rw [hz, pow_add, div_pow]
        have htne : t ^ k ≠ 0 := pow_ne_zero k (ne_of_gt ht0)
        field_simp
      rw [hpt']
    rw [hbinom]

/-- Master integral lower bound for Forbidden Sets (Soto–Turkieltaub–Verdugo 2021):
if `alg` has Forbidden Sets of size `k` on `M` (with `M.E = Set.univ`), `0 < alg.p`,
and `u ∈ MWB(M)`, then `∫ t in alg.p..1, (alg.p / t) ^ k ≤ Pr[u ∈ A]`. -/
theorem forbiddenSets_prob_lower_bound {M : Matroid α} {v : α → ℝ} {alg : OnlineMSPAlgo M}
    {k : ℕ} (hE : M.E = Set.univ) (hFS : HasForbiddenSets M v alg k)
    (hp0 : 0 < alg.p) {u : α} (hu : u ∈ mwb M v) :
    ∫ t in alg.p..1, (alg.p / t) ^ k ≤
      (arrivalMeasure α {t | u ∈ alg.accepted t}).toReal := by
  classical
  obtain ⟨F, hFcard, hFacc⟩ := hasForbiddenSets_iff.mp hFS
  set p := alg.p
  have hp1 : p ≤ 1 := alg.hp_le_one
  let β := {x : α // x ≠ u}
  let splitEquiv : (α → ℝ) ≃ ℝ × (β → ℝ) := Equiv.piSplitAt u (fun _ => ℝ)
  have hsplit_symm : ∀ (t : ℝ) (x : β → ℝ) (a : α),
      splitEquiv.symm (t, x) a = if h : a = u then t else x ⟨a, h⟩ := by
    intro t x a
    change (if h : a = u then h.symm.rec t else x ⟨a, h⟩) = if h : a = u then t else x ⟨a, h⟩
    by_cases h : a = u
    · subst h; rfl
    · rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h)]
  have hsplit_symm_meas : Measurable splitEquiv.symm := by
    refine measurable_pi_iff.mpr fun a => ?_
    have heq : (fun q : ℝ × (β → ℝ) => splitEquiv.symm q a) =
        fun q => if h : a = u then q.1 else q.2 ⟨a, h⟩ := by
      ext ⟨t, x⟩; exact hsplit_symm t x a
    rw [heq]
    by_cases h : a = u
    · have h1 : (fun q : ℝ × (β → ℝ) => if h' : a = u then q.1 else q.2 ⟨a, h'⟩) =
          fun q => q.1 := by ext q; exact dite_eq_left_iff.mpr (fun h' => absurd h h')
      rw [h1]; exact measurable_fst
    · have h2 : (fun q : ℝ × (β → ℝ) => if h' : a = u then q.1 else q.2 ⟨a, h'⟩) =
          fun q => q.2 ⟨a, h⟩ := by ext q; exact dite_eq_right_of_eq_false (eq_false h)
      rw [h2]; exact (measurable_pi_apply (⟨a, h⟩ : β)).comp measurable_snd
  have hmp_split : MeasurePreserving splitEquiv (arrivalMeasure α)
      ((TauCeti.Probability.uniformMeasure 0 1).prod (arrivalMeasure β)) := by
    rw [arrivalMeasure_eq_pi, arrivalMeasure_eq_pi]
    exact TauCeti.measurePreserving_piSplitAt
      (fun _ : α => TauCeti.Probability.uniformMeasure 0 1) u
  let S_acc : Set (α → ℝ) := {t | u ∈ alg.accepted t}
  have hS_meas : MeasurableSet S_acc := alg.measurable_accepted u
  have hslice : ∀ t ∈ Ioo p 1,
      ENNReal.ofReal ((p / t) ^ k) ≤
        arrivalMeasure β {x : β → ℝ | splitEquiv.symm (t, x) ∈ S_acc} := by
    intro t ht
    have ht0 : 0 < t := lt_trans hp0 ht.1
    have ht1 : t < 1 := ht.2
    let YOf : Finset β → Set α := fun Z => insert u (Subtype.val '' (Z : Set β))
    let GOf : Finset β → Set β → Set β := fun Z X =>
      Subtype.val ⁻¹' F (Subtype.val '' X) (YOf Z) u
    let isGood : (Z : Finset β) → ℕ → (Fin Z.card ≃ Z) → Prop := fun Z r π =>
      ∀ j : Fin Z.card, Z.card - r ≤ j.1 →
        (π j).1 ∉ GOf Z {b | ∃ i : Fin Z.card, i.1 ≤ j.1 ∧ (π i).1 = b}
    have hcell_sub : ∀ (Z : Finset β) (r : ℕ) (π : Fin Z.card ≃ Z),
        isGood Z r π →
        cellZ p t Z r π ∩ {x : β → ℝ | Function.Injective x} ⊆
          {x : β → ℝ | splitEquiv.symm (t, x) ∈ S_acc} := by
      intro Z r π hgood x ⟨⟨hout, hlow, hhigh, hsm⟩, hxinj⟩
      let full : α → ℝ := splitEquiv.symm (t, x)
      have hfull_u : full u = t := by simp [full, hsplit_symm]
      have hfull_ne : ∀ b : β, full b.1 = x b := fun b => by
        simp [full, hsplit_symm, b.2]
      have hfull_Ioo : ∀ a : α, full a ∈ Ioo (0 : ℝ) 1 := by
        intro a
        by_cases ha : a = u
        · subst ha; rw [hfull_u]; exact ⟨ht0, ht1⟩
        · let b : β := ⟨a, ha⟩
          rw [show a = b.1 from rfl, hfull_ne b]
          by_cases hbZ : b ∈ Z
          · let j := π.symm ⟨b, hbZ⟩
            have hbj : (π j).1 = b := by simp [j]
            by_cases hj : j.1 < Z.card - r
            · have h := hlow j hj; rw [hbj] at h
              exact ⟨h.1, lt_trans h.2 (lt_trans ht.1 ht1)⟩
            · have h := hhigh j (not_lt.mp hj); rw [hbj] at h
              exact ⟨lt_trans hp0 h.1, lt_trans h.2 ht1⟩
          · have h := hout b hbZ
            exact ⟨lt_trans ht0 h.1, h.2⟩
      have hfull_Icc : ∀ a : α, full a ∈ Icc (0 : ℝ) 1 := fun a =>
        Ioo_subset_Icc_self (hfull_Ioo a)
      have hfull_inj : Function.Injective full := by
        intro a₁ a₂ heq
        by_cases h1 : a₁ = u <;> by_cases h2 : a₂ = u
        · exact h1.trans h2.symm
        · subst h1
          let b₂ : β := ⟨a₂, h2⟩
          rw [hfull_u, show a₂ = b₂.1 from rfl, hfull_ne b₂] at heq
          by_cases hb₂ : b₂ ∈ Z
          · let j := π.symm ⟨b₂, hb₂⟩
            have hbj : (π j).1 = b₂ := by simp [j]
            by_cases hj : j.1 < Z.card - r
            · have h := hlow j hj; rw [hbj] at h; linarith [h.2, ht.1]
            · have h := hhigh j (not_lt.mp hj); rw [hbj] at h; linarith [h.2]
          · have h := hout b₂ hb₂; linarith [h.1]
        · subst h2
          let b₁ : β := ⟨a₁, h1⟩
          rw [hfull_u, show a₁ = b₁.1 from rfl, hfull_ne b₁] at heq
          by_cases hb₁ : b₁ ∈ Z
          · let j := π.symm ⟨b₁, hb₁⟩
            have hbj : (π j).1 = b₁ := by simp [j]
            by_cases hj : j.1 < Z.card - r
            · have h := hlow j hj; rw [hbj] at h; linarith [h.2, ht.1]
            · have h := hhigh j (not_lt.mp hj); rw [hbj] at h; linarith [h.2]
          · have h := hout b₁ hb₁; linarith [h.1]
        · let b₁ : β := ⟨a₁, h1⟩
          let b₂ : β := ⟨a₂, h2⟩
          rw [show a₁ = b₁.1 from rfl, show a₂ = b₂.1 from rfl, hfull_ne b₁, hfull_ne b₂] at heq
          exact congr_arg Subtype.val (hxinj heq)
      have hV_eq : arrivedBefore full (full u) = Subtype.val '' (Z : Set β) := by
        ext a
        simp only [mem_arrivedBefore, hfull_u, mem_image, Finset.mem_coe]
        constructor
        · intro hlt
          have hne : a ≠ u := fun h => by rw [h, hfull_u] at hlt; exact lt_irrefl t hlt
          let b : β := ⟨a, hne⟩
          have hxb : x b < t := by rwa [show a = b.1 from rfl, hfull_ne b] at hlt
          refine ⟨b, ?_, rfl⟩
          by_contra hbZ
          have h := hout b hbZ
          linarith [h.1]
        · rintro ⟨b, hbZ, rfl⟩
          rw [hfull_ne b]
          let j := π.symm ⟨b, hbZ⟩
          have hbj : (π j).1 = b := by simp [j]
          by_cases hj : j.1 < Z.card - r
          · have h := hlow j hj; rw [hbj] at h; exact lt_trans h.2 ht.1
          · have h := hhigh j (not_lt.mp hj); rw [hbj] at h; exact h.2
      have hY_eq : insert u (arrivedBefore full (full u)) = YOf Z := by rw [hV_eq]
      have hu_mwbY : u ∈ mwbOn M v (insert u (arrivedBefore full (full u))) := by
        have hsub_all : insert u (arrivedBefore full (full u)) ⊆ M.E := by
          rw [hE]; exact subset_univ _
        have hu_on : u ∈ mwbOn M v M.E := by rwa [mwbOn_ground]
        exact lemma_mwbInSubset hsub_all Subset.rfl ⟨hu_on, mem_insert u _⟩
      refine hFacc full hfull_inj hfull_Icc u (le_of_lt (hfull_u.symm ▸ ht.1)) hu_mwbY ?_
      intro u' ⟨hu'V, hu'S⟩
      rw [hY_eq]
      rw [hV_eq] at hu'V
      obtain ⟨b', hb'Z, rfl⟩ := hu'V
      let j := π.symm ⟨b', hb'Z⟩
      have hbj : (π j).1 = b' := by simp [j]
      have hj_ge : Z.card - r ≤ j.1 := by
        by_contra hlt
        have h := hlow j (not_le.mp hlt)
        rw [hbj] at h
        exact hu'S (by rw [mem_sampleSet, hfull_ne b']; exact h.2)
      have hpref_eq : insert b'.1 (arrivedBefore full (full b'.1)) =
          Subtype.val '' {b : β | ∃ i : Fin Z.card, i.1 ≤ j.1 ∧ (π i).1 = b} := by
        ext a
        simp only [mem_insert_iff, mem_arrivedBefore, mem_image]
        constructor
        · rintro (rfl | hlt)
          · exact ⟨b', ⟨j, le_rfl, hbj⟩, rfl⟩
          · have hne : a ≠ u := fun h => by
              rw [h, hfull_u, hfull_ne b'] at hlt
              have hb_lt := hhigh j hj_ge
              rw [hbj] at hb_lt
              linarith [hb_lt.2]
            let b : β := ⟨a, hne⟩
            have hxb : x b < x b' := by
              rwa [show a = b.1 from rfl, hfull_ne b, hfull_ne b'] at hlt
            have hbZ : b ∈ Z := by
              by_contra hbnot
              have h1 := hout b hbnot
              have h2 := hhigh j hj_ge
              rw [hbj] at h2
              linarith [h1.1, h2.2]
            refine ⟨b, ⟨π.symm ⟨b, hbZ⟩, ?_, by simp⟩, rfl⟩
            by_contra hgt
            have hlt' := hsm (not_le.mp hgt)
            have h1 : x (π j).1 = x b' := by rw [hbj]
            have h2 : x (π (π.symm ⟨b, hbZ⟩)).1 = x b := by simp
            linarith
        · rintro ⟨b, ⟨i, hij, rfl⟩, rfl⟩
          rcases eq_or_lt_of_le hij with heq | hlt
          · left
            have hij' : i = j := Fin.ext heq
            rw [hij', hbj]
          · right
            rw [hfull_ne (π i).1, hfull_ne b', ← hbj]
            exact hsm hlt
      rw [hpref_eq, ← hbj]
      exact hgood j hj_ge
    let GoodIdx := Σ Z : Finset β, Σ r : Fin (Z.card + 1),
      {π : Fin Z.card ≃ Z // isGood Z r.1 π}
    let cellIdx : GoodIdx → Set (β → ℝ) := fun idx => cellZ p t idx.1 idx.2.1.1 idx.2.2.1
    have hdisj_idx : Pairwise (Disjoint on cellIdx) := cellZ_pairwise_disjoint ht.1 isGood
    have hunion_le : arrivalMeasure β (⋃ idx : GoodIdx, cellIdx idx) ≤
        arrivalMeasure β {x : β → ℝ | splitEquiv.symm (t, x) ∈ S_acc} := by
      have hae : (⋃ idx : GoodIdx, cellIdx idx) =ᵐ[arrivalMeasure β]
          ((⋃ idx : GoodIdx, cellIdx idx) ∩ {x : β → ℝ | Function.Injective x}) := by
        filter_upwards [ae_injective_and_mem_Ioo (α := β)] with x hx
        exact ⟨fun h => ⟨h, hx.1⟩, fun h => h.1⟩
      rw [measure_congr hae]
      refine measure_mono fun x ⟨hxU, hxinj⟩ => ?_
      rcases mem_iUnion.mp hxU with ⟨⟨Z, r, π, hgood⟩, hxcell⟩
      exact hcell_sub Z r π hgood ⟨hxcell, hxinj⟩
    have hsum_all : ENNReal.ofReal ((p / t) ^ k) ≤
        arrivalMeasure β (⋃ idx : GoodIdx, cellIdx idx) := by
      rw [measure_iUnion hdisj_idx (fun idx => cellZ_measurableSet p t idx.1 idx.2.1.1 idx.2.2.1),
        tsum_sigma', tsum_fintype]
      have hrewrite : ∑ Z : Finset β,
          ∑' p' : (r : Fin (Z.card + 1)) × {π : Fin Z.card ≃ Z // isGood Z r.1 π},
            arrivalMeasure β (cellIdx ⟨Z, p'⟩) =
          ∑ Z : Finset β, ∑ r : Fin (Z.card + 1),
            ∑' π : {π : Fin Z.card ≃ Z // isGood Z r.1 π},
              arrivalMeasure β (cellZ p t Z r.1 π.1) := by
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [tsum_sigma', tsum_fintype]
      rw [hrewrite]
      have hle_Z : ∑ Z : Finset β,
          ENNReal.ofReal ((p / t) ^ k * t ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card)) ≤
          ∑ Z : Finset β, ∑ r : Fin (Z.card + 1),
            ∑' π : {π : Fin Z.card ≃ Z // isGood Z r.1 π},
              arrivalMeasure β (cellZ p t Z r.1 π.1) := by
        refine Finset.sum_le_sum fun Z _ => ?_
        have hu_mwbY : u ∈ mwbOn M v (YOf Z) := by
          have hsub : YOf Z ⊆ M.E := by rw [hE]; exact subset_univ _
          have hu_on : u ∈ mwbOn M v M.E := by rwa [mwbOn_ground]
          exact lemma_mwbInSubset hsub Subset.rfl ⟨hu_on, mem_insert u _⟩
        have hGbound : ∀ X ⊆ (Z : Set β), (GOf Z X).Finite ∧ (GOf Z X).ncard ≤ k := by
          intro X hX
          have hXsub : Subtype.val '' X ⊆ YOf Z \ {u} := by
            rintro a ⟨b, hbX, rfl⟩
            exact ⟨Or.inr ⟨b, hX hbX, rfl⟩, b.2⟩
          have hF_le := (hFcard (Subtype.val '' X) (YOf Z) u hu_mwbY hXsub).2
          refine ⟨Set.toFinite _, ?_⟩
          calc (GOf Z X).ncard
            _ = (Subtype.val '' GOf Z X).ncard :=
                (Set.ncard_image_of_injective _ Subtype.val_injective).symm
            _ ≤ (F (Subtype.val '' X) (YOf Z) u).ncard :=
                Set.ncard_le_ncard (image_preimage_subset _ _) (Set.toFinite _)
            _ ≤ k := hF_le
        exact cellZ_sum_ge hp0 ht.1 ht1 Z (GOf Z) hGbound
      refine le_trans ?_ hle_Z
      rw [← ENNReal.ofReal_sum_of_nonneg (fun Z _ => by
        have : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht1)
        positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hfactor : ∑ Z : Finset β,
          (p / t) ^ k * t ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card) =
          (p / t) ^ k * ∑ Z : Finset β, t ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Z _ => by ring
      rw [hfactor]
      have hsum_one : ∑ Z : Finset β, t ^ Z.card * (1 - t) ^ (Fintype.card β - Z.card) = 1 := by
        have hprod : ∏ _b : β, (t + (1 - t)) =
            ∑ Z : Finset β, (∏ _b ∈ Z, t) * (∏ _b ∈ Finset.univ \ Z, (1 - t)) := by
          rw [Finset.prod_add, Finset.powerset_univ]
        simp only [add_sub_cancel, Finset.prod_const_one, Finset.prod_const,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ] at hprod
        exact hprod.symm
      rw [hsum_one, mul_one]
    exact le_trans hsum_all hunion_le
  have hlint : ∫⁻ t in Ioo p 1, ENNReal.ofReal ((p / t) ^ k)
      ∂TauCeti.Probability.uniformMeasure 0 1 ≤ arrivalMeasure α S_acc := by
    have hmeas_pre : MeasurableSet (splitEquiv.symm ⁻¹' S_acc) := hsplit_symm_meas hS_meas
    have hpre_eq : arrivalMeasure α S_acc =
        ((TauCeti.Probability.uniformMeasure 0 1).prod (arrivalMeasure β))
          (splitEquiv.symm ⁻¹' S_acc) := by
      have hpre : splitEquiv ⁻¹' (splitEquiv.symm ⁻¹' S_acc) = S_acc := by
        ext t'; simp
      conv_lhs => rw [← hpre]
      exact hmp_split.measure_preimage hmeas_pre.nullMeasurableSet
    rw [hpre_eq, Measure.prod_apply hmeas_pre]
    refine le_trans ?_ (setLIntegral_le_lintegral (Ioo p 1) _)
    exact setLIntegral_mono' measurableSet_Ioo fun t ht => hslice t ht
  have hcont : ContinuousOn (fun t : ℝ => (p / t) ^ k) (uIcc p 1) := by
    rw [Set.uIcc_of_le hp1]
    refine ContinuousOn.pow (ContinuousOn.div continuousOn_const continuousOn_id fun t ht => ?_) k
    exact ne_of_gt (lt_of_lt_of_le hp0 ht.1)
  have hint_Ioc : IntervalIntegrable (fun t : ℝ => (p / t) ^ k) volume p 1 :=
    hcont.intervalIntegrable
  have hnonneg : ∀ t ∈ Ioc p 1, 0 ≤ (p / t) ^ k := fun t ht => by
    have ht0 : 0 < t := lt_trans hp0 ht.1
    positivity
  have hlint_eq : ∫⁻ t in Ioo p 1, ENNReal.ofReal ((p / t) ^ k)
      ∂TauCeti.Probability.uniformMeasure 0 1 =
      ENNReal.ofReal (∫ t in p..1, (p / t) ^ k) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul, Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Ioo p 1 ∩ Ioc (0 : ℝ) 1 = Ioo p 1 :=
      inter_eq_left.mpr fun t ht => ⟨lt_trans hp0 ht.1, le_of_lt ht.2⟩
    rw [hinter, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← ofReal_integral_eq_lintegral_ofReal
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hp1 |>.mp hint_Ioc)
        (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg),
      intervalIntegral.integral_of_le hp1]
  rw [hlint_eq] at hlint
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hlint

/-- `\label{thm:ForbiddenSetsConstant}` (Soto–Turkieltaub–Verdugo 2021), case `k = 1`:
an algorithm with Forbidden Sets of size `1` and sampling probability `p = e⁻¹` achieves
probability competitive ratio `e⁻¹`. -/
theorem thm_forbiddenSetsConstant_one {M : Matroid α} {v : α → ℝ} {alg : OnlineMSPAlgo M}
    (hE : M.E = Set.univ) (hFS : HasForbiddenSets M v alg 1) (hp : alg.p = Real.exp (-1)) :
    HasProbCompRatio M v alg (Real.exp (-1)) := by
  rw [hasProbCompRatio_iff]
  intro u hu
  have hp0 : 0 < alg.p := hp ▸ Real.exp_pos (-1)
  have hlb := forbiddenSets_prob_lower_bound hE hFS hp0 hu
  rw [hp] at hlb
  have heval : ∫ t in Real.exp (-1)..1, (Real.exp (-1) / t) ^ 1 = Real.exp (-1) := by
    simp only [pow_one, div_eq_mul_inv, intervalIntegral.integral_const_mul]
    rw [integral_inv_of_pos (Real.exp_pos (-1)) zero_lt_one, one_div, Real.log_inv, Real.log_exp]
    ring
  rwa [heval] at hlb

/-- `\label{thm:ForbiddenSetsConstant}` (Soto–Turkieltaub–Verdugo 2021), case `k ≥ 2`:
an algorithm with Forbidden Sets of size `k ≥ 2` and sampling probability `p = k ^ (-1 / (k - 1))`
achieves probability competitive ratio `k ^ (-k / (k - 1))`. -/
theorem thm_forbiddenSetsConstant_ge_two {M : Matroid α} {v : α → ℝ} {alg : OnlineMSPAlgo M}
    {k : ℕ} (hk : 2 ≤ k) (hE : M.E = Set.univ) (hFS : HasForbiddenSets M v alg k)
    (hp : alg.p = (k : ℝ) ^ (-(1 : ℝ) / ((k : ℝ) - 1))) :
    HasProbCompRatio M v alg ((k : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) := by
  rw [hasProbCompRatio_iff]
  intro u hu
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := ne_of_gt hk1_pos
  have hp0 : 0 < alg.p := hp ▸ Real.rpow_pos_of_pos hk_pos _
  have hlb := forbiddenSets_prob_lower_bound hE hFS hp0 hu
  set p := alg.p
  have heval : ∫ t in p..1, (p / t) ^ k = (k : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1)) := by
    have hfun : ∀ t : ℝ, (p / t) ^ k = p ^ k * t ^ (-(k : ℤ)) := fun t => by
      rw [div_pow, zpow_neg, zpow_natCast, div_eq_mul_inv]
    simp_rw [hfun, intervalIntegral.integral_const_mul]
    have h0_notMem : (0 : ℝ) ∉ uIcc p 1 := by
      rw [Set.uIcc_of_le alg.hp_le_one]
      intro h0
      linarith [h0.1]
    have hne_neg1 : (-(k : ℤ)) ≠ -1 := by omega
    rw [integral_zpow (Or.inr ⟨hne_neg1, h0_notMem⟩), one_zpow]
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have hpow_alg : p ^ k * ((1 - p ^ (-(k : ℤ) + 1)) / ((-(k : ℤ) : ℝ) + 1)) =
        (p - p ^ k) / ((k : ℝ) - 1) := by
      have hexp : p ^ k * p ^ (-(k : ℤ) + 1) = p := by
        rw [← zpow_natCast p k, ← zpow_add₀ hp_ne]
        have : (k : ℤ) + (-(k : ℤ) + 1) = 1 := by ring
        rw [this, zpow_one]
      have hden : ((-(k : ℤ) : ℝ) + 1) = -((k : ℝ) - 1) := by push_cast; ring
      rw [hden]
      have hnum : p ^ k * (1 - p ^ (-(k : ℤ) + 1)) = p ^ k - p := by rw [mul_sub, mul_one, hexp]
      rw [mul_div_assoc', hnum]
      field_simp
      ring
    have hpow_alg' : p ^ k * ((1 - p ^ (-(k : ℤ) + 1)) / (((-(k : ℤ) : ℤ) : ℝ) + 1)) =
        (p - p ^ k) / ((k : ℝ) - 1) := by
      simpa using hpow_alg
    rw [hpow_alg']
    have hpk_sub : p ^ (k - 1) = (k : ℝ)⁻¹ := by
      rw [hp, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hk_pos)]
      have hnat : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hnat, div_mul_cancel₀ _ hk1_ne, Real.rpow_neg_one]
    have hpk : p ^ k = p * (k : ℝ)⁻¹ := by
      have hk_eq : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk_eq, pow_add, pow_one, hpk_sub, mul_comm]
    have hrhs : (p - p ^ k) / ((k : ℝ) - 1) = p * (k : ℝ)⁻¹ := by
      rw [hpk]
      field_simp
    rw [hrhs, hp, ← Real.rpow_neg_one (k : ℝ), ← Real.rpow_add hk_pos]
    congr 1
    field_simp
    ring
  rwa [heval] at hlb

end ForbiddenSetsProof

end Papers.arxiv_2211_02755
