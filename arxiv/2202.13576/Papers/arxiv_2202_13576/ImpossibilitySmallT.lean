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

public import Papers.arxiv_2202_13576.Defs
public import Papers.arxiv_2202_13576.ImpossibilityBase

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Prod

/-!
# Sample Complexity Lower Bound in the Regime `1 < t < 3`

This module proves the `1 < t < 3` regime of Lemma A.1 (`arxiv_app.tex`, lines 24–35)
for `kl_testing_randomized_sample_lower_bound`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Function
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2202_13576

section SmallTLowerBound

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

private lemma log_two_mul_div_add_one_ge_tenth {t : ℝ} (ht1 : 1 < t) (ht3 : t < 3) :
    Real.log t / 10 ≤ Real.log (2 * t / (t + 1)) := by
  have ht0 : 0 < t := by linarith
  have htp1 : 0 < t + 1 := by linarith
  have h1 : 1 + (t - 1) / 4 ≤ 2 * t / (t + 1) := by
    rw [le_div_iff₀ htp1]
    nlinarith
  have hbern : 1 + 10 * ((t - 1) / 4) ≤ (1 + (t - 1) / 4) ^ 10 := by
    simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (t - 1) / 4) 10
  have hpow : t ≤ (2 * t / (t + 1)) ^ 10 := by
    calc t ≤ 1 + 10 * ((t - 1) / 4) := by linarith
      _ ≤ (1 + (t - 1) / 4) ^ 10 := hbern
      _ ≤ (2 * t / (t + 1)) ^ 10 := pow_le_pow_left₀ (by linarith) h1 10
  have hlog := Real.log_le_log ht0 hpow
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma sampleLaw_second_eq_prob_le {α : Type*} [Fintype α] [DecidableEq α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {m : ℕ} (wP wR : α → ℝ)
    (hwP_nn : ∀ x, 0 ≤ wP x) (hwP_sum : ∑ x, wP x = 1)
    (hwR_nn : ∀ x, 0 ≤ wR x) (hwR_sum : ∑ x, wR x = 1)
    {j₁ j₂ : Fin m} (hj : j₁ ≠ j₂) :
    ∑ s : (Fin m → α) × (Fin m → α),
      (if s.2 j₁ = s.2 j₂ then
        (sampleLaw m (discreteMeasure wP) (discreteMeasure wR)).real {s} else 0) =
      ∑ a : α, wR a * wR a := by
  classical
  have : IsProbabilityMeasure (discreteMeasure wP) :=
    isProbabilityMeasure_discreteMeasure wP hwP_nn hwP_sum
  have : IsProbabilityMeasure (discreteMeasure wR) :=
    isProbabilityMeasure_discreteMeasure wR hwR_nn hwR_sum
  have hsing : ∀ s : (Fin m → α) × (Fin m → α),
      (sampleLaw m (discreteMeasure wP) (discreteMeasure wR)).real {s} =
        (∏ j : Fin m, wP (s.1 j)) * (∏ j : Fin m, wR (s.2 j)) := fun s ↦ by
    rw [sampleLaw_real_singleton]
    simp_rw [discreteMeasure_real_singleton _ hwP_nn, discreteMeasure_real_singleton _ hwR_nn]
  simp_rw [hsing]
  have hsplit : (∑ s : (Fin m → α) × (Fin m → α),
      if s.2 j₁ = s.2 j₂ then (∏ j, wP (s.1 j)) * (∏ j, wR (s.2 j)) else 0) =
      (∑ x : Fin m → α, ∏ j, wP (x j)) *
        (∑ y : Fin m → α, if y j₁ = y j₂ then ∏ j, wR (y j) else 0) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs <;> simp
  have hP1 : (∑ x : Fin m → α, ∏ j : Fin m, wP (x j)) = 1 := by
    rw [← Fintype.prod_sum (fun j x ↦ wP x)]
    simp [hwP_sum]
  rw [hsplit, hP1, one_mul]
  let g : α → Fin m → α → ℝ := fun a j x ↦
    if j = j₁ ∨ j = j₂ then (if x = a then wR x else 0) else wR x
  have hite : ∀ y : Fin m → α,
      (if y j₁ = y j₂ then ∏ j : Fin m, wR (y j) else 0) =
        ∑ a : α, ∏ j : Fin m, g a j (y j) := fun y ↦ by
    by_cases hy : y j₁ = y j₂
    · simp only [hy, ↓reduceIte]
      rw [Finset.sum_eq_single (y j₂)]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases h1 : j = j₁
        · subst h1; simp [g, hy]
        · by_cases h2 : j = j₂
          · subst h2; simp [g]
          · simp [g, h1, h2]
      · intro a _ ha
        refine Finset.prod_eq_zero (Finset.mem_univ j₂) ?_
        simp [g, Ne.symm ha]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp only [hy, ↓reduceIte]
      refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      by_cases ha : y j₁ = a
      · refine Finset.prod_eq_zero (Finset.mem_univ j₂) ?_
        have ha2 : y j₂ ≠ a := fun h ↦ hy (ha.trans h.symm)
        simp [g, ha2]
      · refine Finset.prod_eq_zero (Finset.mem_univ j₁) ?_
        simp [g, ha]
  simp_rw [hite]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Fintype.prod_sum (fun j x ↦ g a j x)]
  have hfac : ∀ j : Fin m, (∑ x : α, g a j x) = if j = j₁ ∨ j = j₂ then wR a else 1 := fun j ↦ by
    by_cases h : j = j₁ ∨ j = j₂
    · simp only [g, h, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [g, h, ↓reduceIte, hwR_sum]
  simp_rw [hfac]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  have hfilt : Finset.univ.filter (fun j : Fin m ↦ j = j₁ ∨ j = j₂) = {j₁, j₂} := by
    ext j; simp
  rw [hfilt, Finset.prod_pair hj]

private lemma avg_sum_eq_const_mul {ι κ : Type*} (ℱ : Finset ι) (D : Finset κ)
    (w : ι → κ → ℝ) (u a : κ → ℝ) (c : ℝ)
    (havg : ∀ s ∈ D, (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, w S s = c * u s) :
    (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, ∑ s ∈ D, w S s * a s = c * ∑ s ∈ D, u s * a s := by
  calc (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, ∑ s ∈ D, w S s * a s
      = (1 / (ℱ.card : ℝ)) * ∑ s ∈ D, ∑ S ∈ ℱ, w S s * a s := by rw [Finset.sum_comm]
    _ = ∑ s ∈ D, ((1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, w S s) * a s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← Finset.sum_mul, ← mul_assoc]
    _ = ∑ s ∈ D, (c * u s) * a s :=
          Finset.sum_congr rfl fun s hs ↦ by rw [havg s hs]
    _ = c * ∑ s ∈ D, u s * a s := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ mul_assoc c (u s) (a s)

/-- **Sample complexity lower bound in the regime `1 < t < 3`** (Lemma A.1):
companion to the `3 ≤ t` case for `kl_testing_randomized_sample_lower_bound`. -/
theorem kl_testing_randomized_sample_lower_bound_lt_three {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (hn : 2 ≤ Fintype.card α)
    {t : ℝ} (ht1 : 1 < t) (ht3 : t < 3) (m : ℕ)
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
  by_contra! hm_lt
  have hmsq : (m : ℝ) ^ 2 < (Fintype.card α : ℝ) / 12 := by
    have := (Real.lt_sqrt (Nat.cast_nonneg m)).mp hm_lt
    linarith
  set n : ℝ := (Fintype.card α : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  have hlog_ge : Real.log t / 10 ≤ Real.log (2 * t / (t + 1)) :=
    log_two_mul_div_add_one_ge_tenth ht1 ht3
  have hexpand : ∀ (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
      (f : (Fin m → α) × (Fin m → α) → ℝ),
      (∫ s, f s ∂sampleLaw m P R) =
        ∑ s : (Fin m → α) × (Fin m → α), (sampleLaw m P R).real {s} * f s := fun P R _ _ f ↦ by
    rw [integral_fintype (μ := sampleLaw m P R) Integrable.of_finite]
    rfl
  have hnull_le : ∀ (P R : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure R],
      (∀ x : α, 0 < P.real {x}) → (∀ x : α, R.real {x} / P.real {x} ≤ t) →
      klDivReal R P = 0 → ∫ s, alg s ∂sampleLaw m P R ≤ 1 / 3 := fun P R _ _ hP hPR h0 ↦ by
    have h1 := h_null P R hP hPR h0
    have hint : ∫ s, (1 - alg s) ∂sampleLaw m P R = 1 - ∫ s, alg s ∂sampleLaw m P R := by
      rw [integral_sub (integrable_const _) Integrable.of_finite, integral_const,
        probReal_univ, one_smul]
    linarith
  let x₀ : α := (Fintype.equivFin α).symm ⟨0, by omega⟩
  have hcard_compl : (Finset.univ.erase x₀ : Finset α).card = Fintype.card α - 1 := by
    simp [Finset.card_erase_of_mem (Finset.mem_univ x₀)]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · let wP : α → ℝ := fun x ↦ if x = x₀ then 1 / t else (1 - 1 / t) / (n - 1)
    let wR : α → ℝ := fun x ↦ if x = x₀ then 1 else 0
    have hwP_pos : ∀ x, 0 < wP x := fun x ↦ by
      by_cases hx : x = x₀
      · simp only [wP, hx, ↓reduceIte]; exact div_pos one_pos (by linarith)
      · simp only [wP, hx, ↓reduceIte]
        exact div_pos (by rw [sub_pos, div_lt_one (by linarith)]; exact ht1) (by linarith)
    have hwP_sum : ∑ x : α, wP x = 1 := by
      rw [← Finset.add_sum_erase Finset.univ wP (Finset.mem_univ x₀)]
      have hrest : ∑ x ∈ Finset.univ.erase x₀, wP x = (n - 1) * ((1 - 1 / t) / (n - 1)) := by
        calc ∑ x ∈ Finset.univ.erase x₀, wP x
            = ∑ _x ∈ Finset.univ.erase x₀, ((1 - 1 / t) / (n - 1)) :=
                Finset.sum_congr rfl fun x hx ↦ by
                  simp only [wP, (Finset.mem_erase.mp hx).1, ↓reduceIte]
          _ = (n - 1) * ((1 - 1 / t) / (n - 1)) := by
                rw [Finset.sum_const, hcard_compl, nsmul_eq_mul]
                have : ((Fintype.card α - 1 : ℕ) : ℝ) = n - 1 := by
                  dsimp [n]; rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]; norm_num
                rw [this]
      rw [hrest]
      simp only [wP, ↓reduceIte]
      field_simp [show n - 1 ≠ 0 by linarith]
      ring
    have hwR_nn : ∀ x, 0 ≤ wR x := fun x ↦ by by_cases hx : x = x₀ <;> simp [wR, hx]
    have hwR_sum : ∑ x : α, wR x = 1 := by simp [wR]
    let P := discreteMeasure wP
    let R := discreteMeasure wR
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_discreteMeasure wP (fun x ↦ (hwP_pos x).le) hwP_sum
    have : IsProbabilityMeasure R := isProbabilityMeasure_discreteMeasure wR hwR_nn hwR_sum
    have hP_sing : ∀ x, P.real {x} = wP x := fun x ↦
      discreteMeasure_real_singleton wP (fun y ↦ (hwP_pos y).le) x
    have hR_sing : ∀ x, R.real {x} = wR x := fun x ↦
      discreteMeasure_real_singleton wR hwR_nn x
    have hP_pos : ∀ x, 0 < P.real {x} := fun x ↦ by rw [hP_sing x]; exact hwP_pos x
    have hP_ne : ∀ x, P {x} ≠ 0 := fun x h0 ↦ by
      have := hP_pos x; simp [Measure.real, h0] at this
    have hPR_le : ∀ x, R.real {x} / P.real {x} ≤ t := fun x ↦ by
      rw [hR_sing x, hP_sing x]
      by_cases hx : x = x₀
      · simp [wR, wP, hx]
      · simp [wR, hx]; linarith
    have hkl : Real.log t / 10 ≤ klDivReal R P := by
      rw [klDivReal_eq_sum_log_singleton R P hP_ne]
      simp_rw [hR_sing, hP_sing]
      rw [Finset.sum_eq_single x₀]
      · simp only [wR, wP, ↓reduceIte, one_div, div_inv_eq_mul, one_mul]
        linarith [Real.log_pos ht1]
      · intro x _ hx; simp [wR, hx]
      · intro hx; exact (hx (Finset.mem_univ x₀)).elim
    have hPP := hnull_le P P hP_pos (fun x ↦ by rw [div_self (hP_pos x).ne']; linarith)
      (klDivReal_self P)
    have hPR := h_alt P R hP_pos hPR_le hkl
    have hint_const : ∀ (μ : Measure ((Fin 0 → α) × (Fin 0 → α))) [IsProbabilityMeasure μ],
        ∫ s, alg s ∂μ = alg (Fin.elim0, Fin.elim0) := fun μ _ ↦ by
      have hconst : alg = fun _ ↦ alg (Fin.elim0, Fin.elim0) := by
        ext s; congr 1; exact Subsingleton.elim s _
      rw [hconst, integral_const, probReal_univ, one_smul]
    rw [hint_const] at hPP hPR
    linarith
  have hm_real_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
  have hm_le_sq : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hm_lt_n12 : (m : ℝ) < n / 12 := by linarith
  have hm12_nat : 12 * m < Fintype.card α := by
    have : (12 * m : ℝ) < (Fintype.card α : ℝ) := by dsimp [n] at hm_lt_n12; linarith
    exact_mod_cast this
  by_cases hnt : n * (t - 1) ≤ 8
  · let p₀ : ℝ := (t - 1) / (2 * t)
    have hp₀_pos : 0 < p₀ := div_pos (by linarith) (by linarith)
    have hp₀_lt1 : p₀ < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    let wP : α → ℝ := fun x ↦ if x = x₀ then p₀ else (1 - p₀) / (n - 1)
    let wR : α → ℝ := fun x ↦ if x = x₀ then 0 else 1 / (n - 1)
    have hwP_pos : ∀ x, 0 < wP x := fun x ↦ by
      by_cases hx : x = x₀
      · simp [wP, hx, hp₀_pos]
      · simp only [wP, hx, ↓reduceIte]
        exact div_pos (by linarith) (by linarith)
    have hwP_sum : ∑ x : α, wP x = 1 := by
      rw [← Finset.add_sum_erase Finset.univ wP (Finset.mem_univ x₀)]
      have hrest : ∑ x ∈ Finset.univ.erase x₀, wP x = (n - 1) * ((1 - p₀) / (n - 1)) := by
        calc ∑ x ∈ Finset.univ.erase x₀, wP x
            = ∑ _x ∈ Finset.univ.erase x₀, ((1 - p₀) / (n - 1)) :=
                Finset.sum_congr rfl fun x hx ↦ by
                  simp only [wP, (Finset.mem_erase.mp hx).1, ↓reduceIte]
          _ = (n - 1) * ((1 - p₀) / (n - 1)) := by
                rw [Finset.sum_const, hcard_compl, nsmul_eq_mul]
                have : ((Fintype.card α - 1 : ℕ) : ℝ) = n - 1 := by
                  dsimp [n]; rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]; norm_num
                rw [this]
      rw [hrest]
      simp only [wP, ↓reduceIte]
      field_simp [show n - 1 ≠ 0 by linarith]
      ring
    have hwR_nn : ∀ x, 0 ≤ wR x := fun x ↦ by
      by_cases hx : x = x₀
      · simp [wR, hx]
      · simp only [wR, hx, ↓reduceIte]
        exact div_nonneg zero_le_one (by linarith)
    have hwR_sum : ∑ x : α, wR x = 1 := by
      rw [← Finset.add_sum_erase Finset.univ wR (Finset.mem_univ x₀)]
      have hrest : ∑ x ∈ Finset.univ.erase x₀, wR x = (n - 1) * (1 / (n - 1)) := by
        calc ∑ x ∈ Finset.univ.erase x₀, wR x
            = ∑ _x ∈ Finset.univ.erase x₀, (1 / (n - 1)) :=
                Finset.sum_congr rfl fun x hx ↦ by
                  simp only [wR, (Finset.mem_erase.mp hx).1, ↓reduceIte]
          _ = (n - 1) * (1 / (n - 1)) := by
                rw [Finset.sum_const, hcard_compl, nsmul_eq_mul]
                have : ((Fintype.card α - 1 : ℕ) : ℝ) = n - 1 := by
                  dsimp [n]; rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]; norm_num
                rw [this]
      rw [hrest]
      simp only [wR, ↓reduceIte, zero_add]
      field_simp [show n - 1 ≠ 0 by linarith]
    let P := discreteMeasure wP
    let R := discreteMeasure wR
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_discreteMeasure wP (fun x ↦ (hwP_pos x).le) hwP_sum
    have : IsProbabilityMeasure R := isProbabilityMeasure_discreteMeasure wR hwR_nn hwR_sum
    have hP_sing : ∀ x, P.real {x} = wP x := fun x ↦
      discreteMeasure_real_singleton wP (fun y ↦ (hwP_pos y).le) x
    have hR_sing : ∀ x, R.real {x} = wR x := fun x ↦
      discreteMeasure_real_singleton wR hwR_nn x
    have hP_pos : ∀ x, 0 < P.real {x} := fun x ↦ by rw [hP_sing x]; exact hwP_pos x
    have hP_ne : ∀ x, P {x} ≠ 0 := fun x h0 ↦ by
      have := hP_pos x; simp [Measure.real, h0] at this
    have h1mp₀ : 1 - p₀ = (t + 1) / (2 * t) := by
      dsimp [p₀]; field_simp [show t ≠ 0 by linarith]; ring
    have hPR_le : ∀ x, R.real {x} / P.real {x} ≤ t := fun x ↦ by
      rw [hR_sing x, hP_sing x]
      by_cases hx : x = x₀
      · simp [wR, hx]; linarith
      · have hr : wR x / wP x = 2 * t / (t + 1) := by
          simp only [wR, wP, hx, ↓reduceIte, h1mp₀]
          field_simp [show n - 1 ≠ 0 by linarith, show t ≠ 0 by linarith,
            show t + 1 ≠ 0 by linarith]
        rw [hr, div_le_iff₀ (by linarith)]
        nlinarith
    have hkl : Real.log t / 10 ≤ klDivReal R P := by
      rw [klDivReal_eq_sum_log_singleton R P hP_ne]
      simp_rw [hR_sing, hP_sing]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
      have h0 : wR x₀ * Real.log (wR x₀ / wP x₀) = 0 := by simp [wR]
      rw [h0, zero_add]
      have hterm : ∀ x ∈ Finset.univ.erase x₀,
          wR x * Real.log (wR x / wP x) = (1 / (n - 1)) * Real.log (2 * t / (t + 1)) := by
        intro x hx
        have hne := (Finset.mem_erase.mp hx).1
        simp only [wR, wP, hne, ↓reduceIte, h1mp₀]
        congr 2
        field_simp [show n - 1 ≠ 0 by linarith, show t ≠ 0 by linarith,
          show t + 1 ≠ 0 by linarith]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_compl, nsmul_eq_mul]
      have hcardR : ((Fintype.card α - 1 : ℕ) : ℝ) = n - 1 := by
        dsimp [n]; rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card α)]; norm_num
      rw [hcardR]
      have hcancel : (n - 1) * ((1 / (n - 1)) * Real.log (2 * t / (t + 1))) =
          Real.log (2 * t / (t + 1)) := by
        field_simp [show n - 1 ≠ 0 by linarith]
      linarith [hcancel]
    have hPP := hnull_le P P hP_pos (fun x ↦ by rw [div_self (hP_pos x).ne']; linarith)
      (klDivReal_self P)
    have hPR := h_alt P R hP_pos hPR_le hkl
    have hpt_le : ∀ s : (Fin m → α) × (Fin m → α),
        (1 - p₀) ^ m * (sampleLaw m P R).real {s} ≤ (sampleLaw m P P).real {s} := fun s ↦ by
      rw [sampleLaw_real_singleton, sampleLaw_real_singleton]
      simp_rw [hP_sing, hR_sing]
      by_cases hmem : ∀ j : Fin m, s.2 j ≠ x₀
      · have hprod : (∏ j : Fin m, wP (s.2 j)) = (1 - p₀) ^ m * ∏ j : Fin m, wR (s.2 j) := by
          have hfac : ∀ j : Fin m, wP (s.2 j) = (1 - p₀) * wR (s.2 j) := fun j ↦ by
            simp only [wP, wR, hmem j, ↓reduceIte]; ring
          simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        rw [hprod]
        exact le_of_eq (by ring)
      · push Not at hmem
        obtain ⟨j₀, hj₀⟩ := hmem
        have hzero : ∏ j : Fin m, wR (s.2 j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [wR, hj₀])
        rw [hzero, mul_zero, mul_zero]
        exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hwP_pos _).le)
          (Finset.prod_nonneg fun j _ ↦ (hwP_pos _).le)
    have hint_le : (1 - p₀) ^ m * ∫ s, alg s ∂sampleLaw m P R ≤ ∫ s, alg s ∂sampleLaw m P P := by
      rw [hexpand, hexpand, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hpt_le s) (halg s).1
    have hbern : 1 - (m : ℝ) * p₀ ≤ (1 - p₀) ^ m := by
      simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p₀) m
    have hmp₀ : (m : ℝ) * p₀ < 1 / 3 := by
      have h1 : (m : ℝ) * (t - 1) < (n / 12) * (t - 1) :=
        mul_lt_mul_of_pos_right hm_lt_n12 (by linarith)
      have h2 : (n / 12) * (t - 1) ≤ 8 / 12 := by linarith
      have h3 : (m : ℝ) * (t - 1) < 2 / 3 := by linarith
      have h4 : (2 : ℝ) < 2 * t := by linarith
      dsimp [p₀]
      rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
      linarith
    have hpow_gt : (2 / 3 : ℝ) < (1 - p₀) ^ m := by linarith
    have h49 : (4 / 9 : ℝ) ≤ (1 - p₀) ^ m * ∫ s, alg s ∂sampleLaw m P R := by
      calc (4 / 9 : ℝ) = (2 / 3) * (2 / 3) := by norm_num
        _ ≤ (1 - p₀) ^ m * (2 / 3) := by nlinarith
        _ ≤ (1 - p₀) ^ m * ∫ s, alg s ∂sampleLaw m P R :=
              mul_le_mul_of_nonneg_left hPR (pow_nonneg (by linarith) m)
    linarith
  · push Not at hnt
    let k : ℕ := Nat.ceil (n / t)
    have hk_ge : n / t ≤ (k : ℝ) := Nat.le_ceil (n / t)
    have hk_lt_add : (k : ℝ) < n / t + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk_le_hi : (k : ℝ) ≤ n * (t + 1) / (2 * t) := by
      have : n / t + 1 ≤ n * (t + 1) / (2 * t) := by
        rw [div_add_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      linarith
    have hk_lt_n : k < Fintype.card α := by
      have hkn : (k : ℝ) < n := by
        calc (k : ℝ) ≤ n * (t + 1) / (2 * t) := hk_le_hi
          _ < n := by rw [div_lt_iff₀ (by linarith)]; nlinarith
      exact_mod_cast (show (k : ℝ) < (Fintype.card α : ℝ) from hkn)
    have hk_gt_n3 : n / 3 < (k : ℝ) := by
      calc n / 3 < n / t := div_lt_div_of_pos_left hn_pos (by linarith) ht3
        _ ≤ (k : ℝ) := hk_ge
    have hk_pos : 0 < k := by
      have : (0 : ℝ) < k := by linarith [div_pos hn_pos (by linarith : (0 : ℝ) < 3)]
      exact_mod_cast this
    have hm_le_k : m ≤ k := by
      have : (m : ℝ) < k := by linarith
      exact Nat.le_of_lt (by exact_mod_cast this)
    let ℱ : Finset (Finset α) := Finset.univ.powersetCard k
    have hℱ_card : 0 < ℱ.card := by
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact Nat.choose_pos hk_lt_n.le
    let wU : α → ℝ := fun _ ↦ 1 / n
    have hwU_pos : ∀ x, 0 < wU x := fun x ↦ by dsimp [wU]; positivity
    have hwU_sum : ∑ x : α, wU x = 1 := by
      simp only [wU, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_div]
      dsimp [n]
      exact mul_inv_cancel₀ (by exact_mod_cast (by omega : Fintype.card α ≠ 0))
    let U : Measure α := discreteMeasure wU
    have : IsProbabilityMeasure U :=
      isProbabilityMeasure_discreteMeasure wU (fun x ↦ (hwU_pos x).le) hwU_sum
    have hU_sing : ∀ x, U.real {x} = wU x := fun x ↦
      discreteMeasure_real_singleton wU (fun y ↦ (hwU_pos y).le) x
    let μU := sampleLaw m U U
    have hU_le : ∫ s, alg s ∂μU ≤ 1 / 3 :=
      hnull_le U U (fun x ↦ by rw [hU_sing x]; exact hwU_pos x)
        (fun x ↦ by
          have hx := hwU_pos x
          rw [hU_sing x, div_self hx.ne']
          linarith) (klDivReal_self _)
    let wS : Finset α → α → ℝ := fun S x ↦ if x ∈ S then 1 / (k : ℝ) else 0
    have hwS_nn : ∀ S ∈ ℱ, ∀ x, 0 ≤ wS S x := fun S _ x ↦ by
      by_cases hx : x ∈ S <;> simp [wS, hx]
    have hwS_sum : ∀ S ∈ ℱ, ∑ x : α, wS S x = 1 := fun S hS ↦ by
      have hcardS : S.card = k := (Finset.mem_powersetCard.mp hS).2
      simp only [wS, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcardS, nsmul_eq_mul]
      field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk_pos.ne']
    let RS : Finset α → Measure α := fun S ↦ discreteMeasure (wS S)
    have hS_prob : ∀ S ∈ ℱ, IsProbabilityMeasure (RS S) := fun S hS ↦
      isProbabilityMeasure_discreteMeasure (wS S) (hwS_nn S hS) (hwS_sum S hS)
    have hRS_sing : ∀ S ∈ ℱ, ∀ x, (RS S).real {x} = wS S x := fun S hS x ↦
      discreteMeasure_real_singleton (wS S) (hwS_nn S hS) x
    have hS_alt : ∀ S ∈ ℱ, (2 / 3 : ℝ) ≤ ∫ s, alg s ∂sampleLaw m U (RS S) :=
      fun S hS ↦ by
        have := hS_prob S hS
        refine h_alt U (RS S) (fun x ↦ by rw [hU_sing x]; exact hwU_pos x) (fun x ↦ ?_) ?_
        · rw [hRS_sing S hS x, hU_sing x]
          by_cases hx : x ∈ S
          · simp only [wS, wU, hx, ↓reduceIte]
            have hr : (1 / (k : ℝ)) / (1 / n) = n / (k : ℝ) := by
              field_simp [hn_pos.ne', show (k : ℝ) ≠ 0 by exact_mod_cast hk_pos.ne']
            rw [hr, div_le_iff₀ (by positivity), mul_comm t]
            rwa [div_le_iff₀ (by linarith)] at hk_ge
          · simp [wS, hx]; linarith
        · have hU_ne : ∀ x : α, U {x} ≠ 0 := fun x h0 ↦ by
            have := hwU_pos x
            have hr : U.real {x} = 0 := by simp [Measure.real, h0]
            rw [hU_sing x] at hr
            linarith
          rw [klDivReal_eq_sum_log_singleton (RS S) U hU_ne]
          simp_rw [hRS_sing S hS, hU_sing]
          have hterm : ∀ x : α, wS S x * Real.log (wS S x / wU x) =
              if x ∈ S then (1 / (k : ℝ)) * Real.log (n / (k : ℝ)) else 0 := fun x ↦ by
            by_cases hx : x ∈ S
            · simp only [wS, wU, hx, ↓reduceIte]
              congr 2
              field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk_pos.ne', hn_pos.ne']
            · simp [wS, hx]
          simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
            (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
          have hcancel : (k : ℝ) * ((1 / (k : ℝ)) * Real.log (n / (k : ℝ))) =
              Real.log (n / (k : ℝ)) := by
            field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk_pos.ne']
          have hnk_ge : 2 * t / (t + 1) ≤ n / (k : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            calc 2 * t / (t + 1) * (k : ℝ)
                ≤ 2 * t / (t + 1) * (n * (t + 1) / (2 * t)) :=
                  mul_le_mul_of_nonneg_left hk_le_hi (by positivity)
              _ = n := by field_simp [show t ≠ 0 by linarith, show t + 1 ≠ 0 by linarith]
          have hlog_mono := Real.log_le_log (by positivity) hnk_ge
          linarith
    let D : Finset ((Fin m → α) × (Fin m → α)) :=
      Finset.univ.filter fun s ↦ Function.Injective s.2
    have hD_compl_U : ∑ s ∈ Dᶜ, μU.real {s} ≤ 1 / 12 := by
      let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
      have hsub : ∀ s ∈ Dᶜ, ∃ p ∈ pairs, s.2 p.1 = s.2 p.2 := fun s hs ↦ by
        rw [Finset.mem_compl] at hs
        dsimp only [D] at hs
        rw [Finset.mem_filter] at hs
        have hninj : ¬ Function.Injective s.2 := fun h ↦ hs ⟨Finset.mem_univ _, h⟩
        unfold Function.Injective at hninj
        push Not at hninj
        obtain ⟨j₁, j₂, heq, hne⟩ := hninj
        exact ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, heq⟩
      have hle_sum : ∑ s ∈ Dᶜ, μU.real {s} ≤
          ∑ p ∈ pairs, ∑ s : (Fin m → α) × (Fin m → α),
            (if s.2 p.1 = s.2 p.2 then μU.real {s} else 0) := by
        calc ∑ s ∈ Dᶜ, μU.real {s}
            ≤ ∑ s ∈ Dᶜ, ∑ p ∈ pairs, (if s.2 p.1 = s.2 p.2 then μU.real {s} else 0) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              obtain ⟨p, hp, heq⟩ := hsub s hs
              calc μU.real {s} = if s.2 p.1 = s.2 p.2 then μU.real {s} else 0 := by simp [heq]
                _ ≤ ∑ p ∈ pairs, (if s.2 p.1 = s.2 p.2 then μU.real {s} else 0) :=
                    Finset.single_le_sum (f := fun p : Fin m × Fin m ↦
                      if s.2 p.1 = s.2 p.2 then μU.real {s} else 0)
                      (fun q _ ↦ by
                        by_cases hq : s.2 q.1 = s.2 q.2 <;> simp [hq, measureReal_nonneg]) hp
          _ = ∑ p ∈ pairs, ∑ s ∈ Dᶜ, (if s.2 p.1 = s.2 p.2 then μU.real {s} else 0) :=
              Finset.sum_comm
          _ ≤ ∑ p ∈ pairs, ∑ s : (Fin m → α) × (Fin m → α),
                (if s.2 p.1 = s.2 p.2 then μU.real {s} else 0) :=
              Finset.sum_le_sum fun p _ ↦ Finset.sum_le_univ_sum_of_nonneg fun s ↦ by
                by_cases hs2 : s.2 p.1 = s.2 p.2 <;> simp [hs2, measureReal_nonneg]
      have hp_eq : ∀ p ∈ pairs, (∑ s : (Fin m → α) × (Fin m → α),
          if s.2 p.1 = s.2 p.2 then μU.real {s} else 0) = 1 / n := fun p hp ↦ by
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        rw [show μU = sampleLaw m (discreteMeasure wU) (discreteMeasure wU) from rfl]
        rw [sampleLaw_second_eq_prob_le wU wU (fun x ↦ (hwU_pos x).le) hwU_sum
          (fun x ↦ (hwU_pos x).le) hwU_sum hne]
        simp only [wU, one_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp [n]
        field_simp [show (Fintype.card α : ℝ) ≠ 0 by
          exact_mod_cast (by omega : Fintype.card α ≠ 0)]
      have hpc : (pairs.card : ℝ) ≤ (m : ℝ) ^ 2 := by
        have h1 : pairs.card ≤ (Finset.univ : Finset (Fin m × Fin m)).card :=
          Finset.card_le_univ _
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
        have : (pairs.card : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this; linarith
      calc ∑ s ∈ Dᶜ, μU.real {s}
          ≤ ∑ _p ∈ pairs, (1 / n) := hle_sum.trans_eq (Finset.sum_congr rfl hp_eq)
        _ = (pairs.card : ℝ) * (1 / n) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) ^ 2 * (1 / n) := mul_le_mul_of_nonneg_right hpc (by positivity)
        _ ≤ (n / 12) * (1 / n) := mul_le_mul_of_nonneg_right hmsq.le (by positivity)
        _ = 1 / 12 := by field_simp [hn_pos.ne']
    have hD_compl_S : ∀ S ∈ ℱ, ∑ s ∈ Dᶜ, (sampleLaw m U (RS S)).real {s} ≤ 1 / 4 := by
      intro S hS
      have := hS_prob S hS
      let pairs : Finset (Fin m × Fin m) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
      have hsub : ∀ s ∈ Dᶜ, ∃ p ∈ pairs, s.2 p.1 = s.2 p.2 := fun s hs ↦ by
        rw [Finset.mem_compl] at hs
        dsimp only [D] at hs
        rw [Finset.mem_filter] at hs
        have hninj : ¬ Function.Injective s.2 := fun h ↦ hs ⟨Finset.mem_univ _, h⟩
        unfold Function.Injective at hninj
        push Not at hninj
        obtain ⟨j₁, j₂, heq, hne⟩ := hninj
        exact ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, heq⟩
      have hle_sum : ∑ s ∈ Dᶜ, (sampleLaw m U (RS S)).real {s} ≤
          ∑ p ∈ pairs, ∑ s : (Fin m → α) × (Fin m → α),
            (if s.2 p.1 = s.2 p.2 then (sampleLaw m U (RS S)).real {s} else 0) := by
        calc ∑ s ∈ Dᶜ, (sampleLaw m U (RS S)).real {s}
            ≤ ∑ s ∈ Dᶜ, ∑ p ∈ pairs,
                (if s.2 p.1 = s.2 p.2 then (sampleLaw m U (RS S)).real {s} else 0) := by
              refine Finset.sum_le_sum fun s hs ↦ ?_
              obtain ⟨p, hp, heq⟩ := hsub s hs
              calc (sampleLaw m U (RS S)).real {s}
                  = if s.2 p.1 = s.2 p.2 then (sampleLaw m U (RS S)).real {s} else 0 := by
                      simp [heq]
                _ ≤ ∑ p ∈ pairs,
                      (if s.2 p.1 = s.2 p.2 then (sampleLaw m U (RS S)).real {s} else 0) :=
                    Finset.single_le_sum (f := fun p : Fin m × Fin m ↦
                      if s.2 p.1 = s.2 p.2 then (sampleLaw m U (RS S)).real {s} else 0)
                      (fun q _ ↦ by
                        by_cases hq : s.2 q.1 = s.2 q.2 <;> simp [hq, measureReal_nonneg]) hp
          _ = ∑ p ∈ pairs, ∑ s ∈ Dᶜ,
                (if s.2 p.1 = s.2 p.2 then (sampleLaw m U (RS S)).real {s} else 0) :=
              Finset.sum_comm
          _ ≤ ∑ p ∈ pairs, ∑ s : (Fin m → α) × (Fin m → α),
                (if s.2 p.1 = s.2 p.2 then (sampleLaw m U (RS S)).real {s} else 0) :=
              Finset.sum_le_sum fun p _ ↦ Finset.sum_le_univ_sum_of_nonneg fun s ↦ by
                by_cases hs2 : s.2 p.1 = s.2 p.2 <;> simp [hs2, measureReal_nonneg]
      have hp_eq : ∀ p ∈ pairs, (∑ s : (Fin m → α) × (Fin m → α),
          if s.2 p.1 = s.2 p.2 then (sampleLaw m U (RS S)).real {s} else 0) =
          1 / (k : ℝ) := fun p hp ↦ by
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        rw [show U = discreteMeasure wU from rfl, show RS S = discreteMeasure (wS S) from rfl]
        rw [sampleLaw_second_eq_prob_le wU (wS S) (fun x ↦ (hwU_pos x).le) hwU_sum
          (hwS_nn S hS) (hwS_sum S hS) hne]
        have hterm : ∀ a : α, wS S a * wS S a = if a ∈ S then 1 / ((k : ℝ) * k) else 0 := fun a ↦ by
          by_cases ha : a ∈ S <;> simp [wS, ha]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
        field_simp [show (k : ℝ) ≠ 0 by exact_mod_cast hk_pos.ne']
      have hpc : (pairs.card : ℝ) ≤ (m : ℝ) ^ 2 := by
        have h1 : pairs.card ≤ (Finset.univ : Finset (Fin m × Fin m)).card :=
          Finset.card_le_univ _
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
        have : (pairs.card : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast h1
        push_cast at this; linarith
      calc ∑ s ∈ Dᶜ, (sampleLaw m U (RS S)).real {s}
          ≤ ∑ _p ∈ pairs, (1 / (k : ℝ)) := hle_sum.trans_eq (Finset.sum_congr rfl hp_eq)
        _ = (pairs.card : ℝ) * (1 / (k : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) ^ 2 * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_right hpc (by positivity)
        _ ≤ (n / 12) * (1 / (n / 3)) := by
              refine mul_le_mul hmsq.le ?_ (by positivity) (by positivity)
              exact one_div_le_one_div_of_le (by positivity) hk_gt_n3.le
        _ = 1 / 4 := by field_simp [hn_pos.ne']; norm_num
    let c : ℝ := (n / (k : ℝ)) ^ m *
      ((Nat.choose (Fintype.card α - m) (k - m) : ℝ) / (ℱ.card : ℝ))
    have hc_pos : 0 < c := by
      have hch : 0 < Nat.choose (Fintype.card α - m) (k - m) :=
        Nat.choose_pos (by omega)
      positivity
    have hD_avg : ∀ s ∈ D,
        (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, (sampleLaw m U (RS S)).real {s} =
          c * μU.real {s} := by
      intro s hs
      have hinj : Function.Injective s.2 := (Finset.mem_filter.mp hs).2
      let A : Finset α := Finset.univ.image s.2
      have hA_card : A.card = m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hS_sing : ∀ S ∈ ℱ, (sampleLaw m U (RS S)).real {s} =
          if A ⊆ S then (∏ _j : Fin m, (1 / n)) * (1 / (k : ℝ)) ^ m else 0 := fun S hS ↦ by
        have := hS_prob S hS
        rw [sampleLaw_real_singleton]
        simp_rw [hU_sing, hRS_sing S hS]
        by_cases hAS : A ⊆ S
        · simp only [hAS, ↓reduceIte]
          congr 1
          have hmem : ∀ j : Fin m, wS S (s.2 j) = 1 / (k : ℝ) := fun j ↦ by
            have : s.2 j ∈ A := Finset.mem_image_of_mem s.2 (Finset.mem_univ j)
            simp [wS, hAS this]
          simp_rw [hmem, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        · simp only [hAS, ↓reduceIte]
          obtain ⟨a, haA, haS⟩ := Finset.not_subset.mp hAS
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp haA
          have h0 : ∏ i : Fin m, wS S (s.2 i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [wS, haS])
          rw [h0, mul_zero]
      have hfilt_card : (ℱ.filter (fun S ↦ A ⊆ S)).card =
          Nat.choose (Fintype.card α - m) (k - m) := by
        have hbij : (ℱ.filter (fun S ↦ A ⊆ S)).card =
            ((Finset.univ \ A).powersetCard (k - m)).card := by
          refine Finset.card_bij (fun S _ ↦ S \ A) ?_ ?_ ?_
          · intro S hS
            rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
            rw [Finset.mem_powersetCard]
            refine ⟨fun x hx ↦ ?_, ?_⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩
            · rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, hA_card]
          · intro S₁ hS₁ S₂ hS₂ hdiff
            rw [Finset.mem_filter] at hS₁ hS₂
            have h1 : S₁ = (S₁ \ A) ∪ A := (Finset.sdiff_union_of_subset hS₁.2).symm
            have h2 : S₂ = (S₂ \ A) ∪ A := (Finset.sdiff_union_of_subset hS₂.2).symm
            rw [h1, h2, hdiff]
          · intro T hT
            rw [Finset.mem_powersetCard] at hT
            have hdisj : Disjoint T A := by
              rw [Finset.disjoint_left]
              intro x hxT hxA
              exact (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxA
            refine ⟨T ∪ A, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
              rw [Finset.card_union_of_disjoint hdisj, hT.2, hA_card]
              omega
            · rw [Finset.union_sdiff_cancel_right hdisj]
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ A),
          Finset.card_univ, hA_card]
      have hU_sing_prod : μU.real {s} = (∏ _j : Fin m, (1 / n)) * (1 / n) ^ m := by
        rw [show μU = sampleLaw m U U from rfl, sampleLaw_real_singleton]
        simp_rw [hU_sing]
        congr 1
        simp [wU]
      rw [Finset.sum_congr rfl hS_sing, ← Finset.sum_filter, Finset.sum_const, hfilt_card,
        nsmul_eq_mul, hU_sing_prod]
      have hpow_nk : (1 / (k : ℝ)) ^ m = (n / (k : ℝ)) ^ m * (1 / n) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp [hn_pos.ne']
      rw [hpow_nk]
      dsimp [c]
      ring
    have hD_U_ge : (11 / 12 : ℝ) ≤ ∑ s ∈ D, μU.real {s} := by
      have htot : ∑ s : (Fin m → α) × (Fin m → α), μU.real {s} = 1 := by
        rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
          (fun x _ ↦ measurableSet_singleton x) (fun x _ ↦ measure_ne_top _ _)]
        simp [Set.iUnion_of_singleton, probReal_univ]
      rw [← Finset.sum_add_sum_compl D (fun s ↦ μU.real {s})] at htot
      linarith
    have hc_le : c ≤ 12 / 11 := by
      have hsum_eq : c * ∑ s ∈ D, μU.real {s} =
          (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, ∑ s ∈ D, (sampleLaw m U (RS S)).real {s} := by
        rw [Finset.mul_sum]
        rw [← Finset.sum_congr rfl hD_avg, ← Finset.mul_sum, Finset.sum_comm]
      have hsum_le1 :
          (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, ∑ s ∈ D, (sampleLaw m U (RS S)).real {s} ≤ 1 := by
        have hS_le1 : ∀ S ∈ ℱ, ∑ s ∈ D, (sampleLaw m U (RS S)).real {s} ≤ 1 := by
          intro S hS
          have := hS_prob S hS
          calc ∑ s ∈ D, (sampleLaw m U (RS S)).real {s}
              ≤ ∑ s : (Fin m → α) × (Fin m → α), (sampleLaw m U (RS S)).real {s} :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
            _ = 1 := by
                rw [← measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
                  (fun x _ ↦ measurableSet_singleton x) (fun x _ ↦ measure_ne_top _ _)]
                simp [Set.iUnion_of_singleton, probReal_univ]
        calc (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, ∑ s ∈ D, (sampleLaw m U (RS S)).real {s}
            ≤ (1 / (ℱ.card : ℝ)) * ∑ _S ∈ ℱ, (1 : ℝ) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS_le1) (by positivity)
          _ = 1 := by
              simp only [one_div, Finset.sum_const, nsmul_eq_mul, mul_one]
              exact inv_mul_cancel₀ (by exact_mod_cast hℱ_card.ne')
      have hc_mul : c * (11 / 12 : ℝ) ≤ c * ∑ s ∈ D, μU.real {s} :=
        mul_le_mul_of_nonneg_left hD_U_ge hc_pos.le
      linarith
    have hD_alg_ge : (5 / 12 : ℝ) ≤
        (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, ∑ s ∈ D,
          (sampleLaw m U (RS S)).real {s} * alg s := by
      have hS_good : ∀ S ∈ ℱ, (5 / 12 : ℝ) ≤
          ∑ s ∈ D, (sampleLaw m U (RS S)).real {s} * alg s := by
        intro S hS
        have := hS_prob S hS
        have h1 : (2 / 3 : ℝ) ≤
            ∑ s ∈ D, (sampleLaw m U (RS S)).real {s} * alg s +
              ∑ s ∈ Dᶜ, (sampleLaw m U (RS S)).real {s} * alg s := by
          rw [Finset.sum_add_sum_compl, ← hexpand]
          exact hS_alt S hS
        have h2 : ∑ s ∈ Dᶜ, (sampleLaw m U (RS S)).real {s} * alg s ≤ 1 / 4 := by
          calc ∑ s ∈ Dᶜ, (sampleLaw m U (RS S)).real {s} * alg s
              ≤ ∑ s ∈ Dᶜ, (sampleLaw m U (RS S)).real {s} :=
                Finset.sum_le_sum fun s _ ↦ mul_le_of_le_one_right measureReal_nonneg (halg s).2
            _ ≤ 1 / 4 := hD_compl_S S hS
        linarith
      have hℱ_ne : (ℱ.card : ℝ) ≠ 0 := by exact_mod_cast hℱ_card.ne'
      have hℱ_nn : (0 : ℝ) ≤ 1 / (ℱ.card : ℝ) := div_nonneg zero_le_one (Nat.cast_nonneg _)
      have hsum_good : ∑ _S ∈ ℱ, (5 / 12 : ℝ) ≤
          ∑ S ∈ ℱ, ∑ s ∈ D, (sampleLaw m U (RS S)).real {s} * alg s :=
        Finset.sum_le_sum hS_good
      calc (5 / 12 : ℝ) = (1 / (ℱ.card : ℝ)) * ∑ _S ∈ ℱ, (5 / 12 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, one_div, inv_mul_cancel₀ hℱ_ne,
              one_mul]
        _ ≤ (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, ∑ s ∈ D,
              (sampleLaw m U (RS S)).real {s} * alg s :=
            mul_le_mul_of_nonneg_left hsum_good hℱ_nn
    have hD_alg_eq :
        (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, ∑ s ∈ D,
          (sampleLaw m U (RS S)).real {s} * alg s =
        c * ∑ s ∈ D, μU.real {s} * alg s :=
      avg_sum_eq_const_mul ℱ D (fun S s ↦ (sampleLaw m U (RS S)).real {s})
        (fun s ↦ μU.real {s}) alg c hD_avg
    have hU_D_le : ∑ s ∈ D, μU.real {s} * alg s ≤ 1 / 3 := by
      calc ∑ s ∈ D, μU.real {s} * alg s
          ≤ ∑ s : (Fin m → α) × (Fin m → α), μU.real {s} * alg s :=
            Finset.sum_le_univ_sum_of_nonneg fun s ↦ mul_nonneg measureReal_nonneg (halg s).1
        _ = ∫ s, alg s ∂μU := (hexpand U U alg).symm
        _ ≤ 1 / 3 := hU_le
    have hcontra : (5 / 12 : ℝ) ≤ c * (1 / 3) := by
      calc (5 / 12 : ℝ)
          ≤ (1 / (ℱ.card : ℝ)) * ∑ S ∈ ℱ, ∑ s ∈ D,
              (sampleLaw m U (RS S)).real {s} * alg s := hD_alg_ge
        _ = c * ∑ s ∈ D, μU.real {s} * alg s := hD_alg_eq
        _ ≤ c * (1 / 3) := mul_le_mul_of_nonneg_left hU_D_le hc_pos.le
    have hcontra2 : (5 / 12 : ℝ) ≤ (12 / 11 : ℝ) * (1 / 3) :=
      hcontra.trans (mul_le_mul_of_nonneg_right hc_le (by norm_num))
    norm_num at hcontra2

end SmallTLowerBound

end Papers.arxiv_2202_13576
