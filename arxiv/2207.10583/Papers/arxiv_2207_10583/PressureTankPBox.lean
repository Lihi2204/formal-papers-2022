module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, "Correlated Boolean Operators for Uncertainty Logic",
   arXiv:2207.10583, https://arxiv.org/abs/2207.10583, DOI:
   https://doi.org/10.1007/978-3-031-08971-8_64. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_10583.TankPBoxWitnesses

import Mathlib.Tactic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Pressure Tank P-Box Scenario (Section 5.2, Table 6)

Formalizes Section 5.2 and Table 6 of Miralles-Dolz, Gray, Patelli, and Ferson
(arXiv:2207.10583), verifying the failure-threshold bounds on `P(E₁ ≤ 10⁻⁴)` across all three
Table 4 dependence cases:
* **Independence** (`pboxScenario_indep_table6`): `0.969 ≤ P(E₁ ≤ 10⁻⁴) ≤ 1` for all
  `IsTankPBoxModel P` (in fact `≤ (knCBox 3 100000).upper (10⁻⁴) ≤ 1`), with an upper-level
  independent witness attaining `≥ 0.995`.
* **Mixed Dependence** (`pboxScenario_mixed_table6`): `0.88 ≤ P(E₁ ≤ 10⁻⁴) ≤ 1` for all
  upper-level independent `IsTankIndepPBoxModel P` via piecewise-disjoint Abel summation over 22
  certified knots, `0.70 ≤ P(E₁ ≤ 10⁻⁴) ≤ 1` unconditionally for arbitrary upper-level dependence
  `IsTankPBoxModel P`, plus an independent witness attaining `≥ 0.995`.
* **Unknown Dependence** (`pboxScenario_unknown_table6`): `0 ≤ P(E₁ ≤ 10⁻⁴) ≤ 1` for all
  `IsTankPBoxModel P`, with an antithetic quantile coupling attaining `= 0` and an upper-bound
  witness attaining `≥ 0.995`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_10583

noncomputable section

/-- **P-Box Scenario: Independence (Table 6)** (`samplepaper.tex:484-505`):
for every tank p-box model `P` (under arbitrary upper-level dependence),
`0.969 ≤ P(E₁ ≤ 10⁻⁴) ≤ (knCBox 3 100000).upper (10⁻⁴) ≤ 1`, and an upper-level independent
witness realizes `0.995 ≤ P(E₁ ≤ 10⁻⁴)`. -/
theorem pboxScenario_indep_table6 :
    (∀ P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), IsTankPBoxModel P →
      P.real {p | tankE1 0 0 0 0 0 p ≤ 1 / 10000} ∈ Set.Icc (969 / 1000 : ℝ) 1 ∧
      P.real {p | tankE1 0 0 0 0 0 p ≤ 1 / 10000} ≤ (knCBox 3 100000).upper (1 / 10000)) ∧
    (∃ P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), IsTankIndepPBoxModel P ∧
      (995 / 1000 : ℝ) ≤ P.real {p | tankE1 0 0 0 0 0 p ≤ 1 / 10000}) := by
  refine ⟨fun P hP ↦ ?_, ⟨upperWitnessP, isTankIndepPBoxModel_upperWitnessP, ?_⟩⟩
  · rcases (isTankPBoxModel_def P).mp hP with ⟨hP_prob, _, hK2, _, hK1, hR, _⟩
    have : IsProbabilityMeasure P := hP_prob
    have mR : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have mK1 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have mK2 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1 :=
      measurable_fst.comp measurable_snd
    have hqR : (knCBox 1 10000).lower (2 / 1000 : ℝ) ≤
        P.real {p | p.2.2.2.2.1 ≤ 2 / 1000} := by
      rw [real_preimage_Iic_eq_cdf mR]; exact (hR _).1
    have hqK1 : (knCBox 3 100000).lower (2 / 1000 : ℝ) ≤
        P.real {p | p.2.2.2.1 ≤ 2 / 1000} := by
      rw [real_preimage_Iic_eq_cdf mK1]; exact (hK1 _).1
    have hqK2 : (knCBox 3 100000).lower (914 / 10000000 : ℝ) ≤
        P.real {p | p.2.1 ≤ 914 / 10000000} := by
      rw [real_preimage_Iic_eq_cdf mK2]; exact (hK2 _).1
    have hinter : (969 / 1000 : ℝ) ≤
        P.real ({p | p.2.2.2.2.1 ≤ 2 / 1000} ∩ {p | p.2.2.2.1 ≤ 2 / 1000} ∩
          {p | p.2.1 ≤ 914 / 10000000}) := by
      have h3 := probReal_inter3_ge P
        (A := {p | p.2.2.2.2.1 ≤ 2 / 1000})
        (B := {p | p.2.2.2.1 ≤ 2 / 1000})
        (C := {p | p.2.1 ≤ 914 / 10000000})
        (measurableSet_le mR measurable_const)
        (measurableSet_le mK1 measurable_const)
        (measurableSet_le mK2 measurable_const)
      linarith [indep_knCBox_lower_969]
    have hmono := probReal_mono_ae_of_tank hP
      (S := {p | p.2.2.2.2.1 ≤ 2 / 1000} ∩ {p | p.2.2.2.1 ≤ 2 / 1000} ∩
        {p | p.2.1 ≤ 914 / 10000000})
      (T := {p | tankE1 0 0 0 0 0 p ≤ 1 / 10000})
      fun p hp1 hp2 hp3 hp4 hp5 hp6 hpS ↦ by
        rcases hpS with ⟨⟨hr, hk₁⟩, hk₂⟩
        have hT : p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [tankTLo_def] at hp1; linarith [hp1.1],
          by rw [tankTHi_def] at hp1; linarith [hp1.2]⟩
        have hS : p.2.2.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [tankSLo_def] at hp3; linarith [hp3.1],
          by rw [tankSHi_def] at hp3; linarith [hp3.2]⟩
        have hS1 : p.2.2.2.2.2 ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by rw [tankS1Lo_def] at hp6; linarith [hp6.1],
           by rw [tankS1Hi_def] at hp6; linarith [hp6.2]⟩
        have hle1 : tankE1 0 0 0 0 0 p ≤ faultTreeE1 0 0 0 0 0
            tankTHi (914 / 10000000) tankSHi (2 / 1000) (2 / 1000) tankS1Hi := by
          rw [tankE1_def]
          exact faultTreeE1_mono_anti le_rfl le_rfl le_rfl le_rfl le_rfl
            hT (by rw [tankTHi_def]; constructor <;> norm_num) hp1.2
            hp2 (by constructor <;> norm_num) hk₂
            hS (by rw [tankSHi_def]; constructor <;> norm_num) hp3.2
            hp5 (by constructor <;> norm_num) hr
            hp4 (by constructor <;> norm_num) hk₁
            hS1 (by rw [tankS1Hi_def]; constructor <;> norm_num) hp6.2
        have hle2 : faultTreeE1 0 0 0 0 0
            tankTHi (914 / 10000000) tankSHi (2 / 1000) (2 / 1000) tankS1Hi ≤ 1 / 10000 := by
          rw [faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def, faultTreeE5_def]
          have hm : ∀ {a b : ℝ}, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → corrOr 0 a b ≤ a + b := by
            intro a b ha hb
            rw [corrOr_eq_add_sub_corrAnd 0 ha hb, corrAnd_zero ha hb]
            nlinarith [ha.1, hb.1]
          have h2 : (2 / 1000 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
          have h9 : (914 / 10000000 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
          have hS' : tankSHi ∈ Set.Icc (0 : ℝ) 1 := by rw [tankSHi_def]; constructor <;> norm_num
          have hT' : tankTHi ∈ Set.Icc (0 : ℝ) 1 := by rw [tankTHi_def]; constructor <;> norm_num
          have hS1' : tankS1Hi ∈ Set.Icc (0 : ℝ) 1 := by rw [tankS1Hi_def]; constructor <;> norm_num
          have he5 := faultTreeE5_mem_Icc 0 h2 h2
          have he4 := faultTreeE4_mem_Icc 0 0 h2 h2 hS1'
          have he3 := faultTreeE3_mem_Icc 0 0 0 hS' h2 h2 hS1'
          have he2 := faultTreeE2_mem_Icc 0 0 0 0 h9 hS' h2 h2 hS1'
          rw [faultTreeE2_def] at he2; rw [faultTreeE3_def] at he3 he2
          rw [faultTreeE4_def] at he4 he3 he2; rw [faultTreeE5_def] at he5 he4 he3 he2
          have u5 : corrOr 0 (2 / 1000) (2 / 1000) ≤ 4 / 1000 :=
            (hm h2 h2).trans (by norm_num)
          have u4 : corrOr 0 (corrOr 0 (2 / 1000) (2 / 1000)) tankS1Hi ≤ 4 / 1000 + tankS1Hi :=
            (hm he5 hS1').trans (add_le_add u5 le_rfl)
          have u3 : corrAnd 0 (corrOr 0 (corrOr 0 (2 / 1000) (2 / 1000)) tankS1Hi) tankSHi ≤
              (4 / 1000 + tankS1Hi) * tankSHi := by
            rw [corrAnd_zero he4 hS']; exact mul_le_mul_of_nonneg_right u4 hS'.1
          have u2 : corrOr 0 (914 / 10000000) (corrAnd 0 (corrOr 0 (corrOr 0 (2 / 1000)
              (2 / 1000)) tankS1Hi) tankSHi) ≤
              914 / 10000000 + (4 / 1000 + tankS1Hi) * tankSHi :=
            (hm h9 he3).trans (add_le_add le_rfl u3)
          have u1 := (hm he2 hT').trans (add_le_add u2 le_rfl)
          rw [tankSHi_def, tankTHi_def, tankS1Hi_def] at u1 ⊢
          linarith
        exact hle1.trans hle2
    exact ⟨⟨hinter.trans hmono, prob_real_le_one⟩, k2_upper_bound hP 0 0 0 0 0⟩
  · refine upperWitnessP_995_of_eval
      fun k₂ r k₁ hk20 hk2 hr0 hr hk10 hk1 hr' hk1' hk2' hS' hT' hS1' ↦ ?_
    have hm : ∀ {a b : ℝ}, a ∈ Set.Icc 0 1 → b ∈ Set.Icc 0 1 → corrOr 0 a b ≤ a + b := by
      intro a b ha hb; rw [corrOr_eq_add_sub_corrAnd 0 ha hb, corrAnd_zero ha hb]
      nlinarith [ha.1, hb.1]
    rw [faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def, faultTreeE5_def]
    have he5 := faultTreeE5_mem_Icc 0 hr' hk1'
    have he4 := faultTreeE4_mem_Icc 0 0 hr' hk1' hS1'
    have he3 := faultTreeE3_mem_Icc 0 0 0 hS' hr' hk1' hS1'
    have he2 := faultTreeE2_mem_Icc 0 0 0 0 hk2' hS' hr' hk1' hS1'
    rw [faultTreeE2_def] at he2; rw [faultTreeE3_def] at he3 he2
    rw [faultTreeE4_def] at he4 he3 he2; rw [faultTreeE5_def] at he5 he4 he3 he2
    have u5 : corrOr 0 r k₁ ≤ 4 / 1000 := (hm hr' hk1').trans (by linarith)
    have u4 : corrOr 0 (corrOr 0 r k₁) tankS1Lo ≤ 4 / 1000 + tankS1Lo :=
      (hm he5 hS1').trans (add_le_add u5 le_rfl)
    have u3 : corrAnd 0 (corrOr 0 (corrOr 0 r k₁) tankS1Lo) tankSLo ≤
        (4 / 1000 + tankS1Lo) * tankSLo := by
      rw [corrAnd_zero he4 hS']; exact mul_le_mul_of_nonneg_right u4 hS'.1
    have u2 : corrOr 0 k₂ (corrAnd 0 (corrOr 0 (corrOr 0 r k₁) tankS1Lo) tankSLo) ≤
        94 / 1000000 + (4 / 1000 + tankS1Lo) * tankSLo :=
      (hm hk2' he3).trans (add_le_add hk2 u3)
    have u1 := (hm he2 hT').trans (add_le_add u2 le_rfl)
    rw [tankSLo_def, tankTLo_def, tankS1Lo_def] at u1 ⊢
    linarith

/-- **P-Box Scenario: Mixed Dependence (Table 6)** (`samplepaper.tex:484-505`):
1. Under upper-level independence of `(R, K₁, K₂)` (`IsTankIndepPBoxModel`),
   `0.88 ≤ P(E₁ ≤ 10⁻⁴) ≤ (knCBox 3 100000).upper (10⁻⁴) ≤ 1`.
2. Without upper-level independence (`IsTankPBoxModel`), `0.70 ≤ P(E₁ ≤ 10⁻⁴) ≤ 1`.
3. An upper-level independent witness under Table 4 Mixed correlations attains
   `0.995 ≤ P(E₁ ≤ 10⁻⁴)`. -/
theorem pboxScenario_mixed_table6 :
    (∀ P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), IsTankIndepPBoxModel P →
      ∀ ⦃ρ₂ ρ₄ : ℝ⦄, ρ₂ ∈ Set.Icc (-1 : ℝ) 1 → ρ₄ ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5) →
      P.real {p | tankE1 0 ρ₂ (3 / 20) ρ₄ 1 p ≤ 1 / 10000} ∈ Set.Icc (88 / 100 : ℝ) 1 ∧
      P.real {p | tankE1 0 ρ₂ (3 / 20) ρ₄ 1 p ≤ 1 / 10000} ≤
        (knCBox 3 100000).upper (1 / 10000)) ∧
    (∀ P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), IsTankPBoxModel P →
      ∀ ⦃ρ₂ ρ₄ : ℝ⦄, ρ₂ ∈ Set.Icc (-1 : ℝ) 1 → ρ₄ ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5) →
      P.real {p | tankE1 0 ρ₂ (3 / 20) ρ₄ 1 p ≤ 1 / 10000} ∈ Set.Icc (70 / 100 : ℝ) 1) ∧
    (∃ P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), IsTankIndepPBoxModel P ∧
      ∃ ρ₂ ∈ Set.Icc (-1 : ℝ) 1, ∃ ρ₄ ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5),
        (995 / 1000 : ℝ) ≤ P.real {p | tankE1 0 ρ₂ (3 / 20) ρ₄ 1 p ≤ 1 / 10000}) := by
  obtain ⟨u, k, fu, fk, r2, hu_mono, hk_anti, hk21, hknots, habel_88⟩ := mixed_knots_certified
  refine ⟨fun P hP ρ₂ ρ₄ hρ₂ hρ₄ ↦ ?_, fun P hP ρ₂ ρ₄ hρ₂ hρ₄ ↦ ?_,
    ⟨upperWitnessP, isTankIndepPBoxModel_upperWitnessP, 1, ⟨by norm_num, le_rfl⟩,
      1 / 5, ⟨by norm_num, le_rfl⟩, ?_⟩⟩
  · rcases (isTankIndepPBoxModel_def P).mp hP with ⟨hPbox, hprod_map⟩
    rcases (isTankPBoxModel_def P).mp hPbox with ⟨hP_prob, _, hK2, _, hK1, hR, _⟩
    have : IsProbabilityMeasure P := hP_prob
    set μR := P.map fun p ↦ p.2.2.2.2.1
    set μK1 := P.map fun p ↦ p.2.2.2.1
    set μK2 := P.map fun p ↦ p.2.1
    have mR : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have mK1 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have mK2 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1 :=
      measurable_fst.comp measurable_snd
    have mTrip : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ (p.2.2.2.2.1, p.2.2.2.1, p.2.1) :=
      mR.prodMk (mK1.prodMk mK2)
    have : IsProbabilityMeasure μR :=
      (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure μK1 :=
      (Measure.isProbabilityMeasure_map_iff mK1.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure μK2 :=
      (Measure.isProbabilityMeasure_map_iff mK2.aemeasurable).mpr inferInstance
    let rect : ℝ → ℝ → Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
      fun u₀ k₀ ↦ {p | p.2.2.2.2.1 ≤ u₀ ∧ p.2.2.2.1 ≤ u₀ ∧ p.2.1 ≤ k₀}
    have hrect_meas : ∀ u₀ k₀, MeasurableSet (rect u₀ k₀) := fun u₀ k₀ ↦
      (measurableSet_le mR measurable_const).inter
        ((measurableSet_le mK1 measurable_const).inter (measurableSet_le mK2 measurable_const))
    have hrect_prob : ∀ u₀ k₀ : ℝ, P.real (rect u₀ k₀) = cdf μR u₀ * cdf μK1 u₀ * cdf μK2 k₀ := by
      intro u₀ k₀
      have heq : rect u₀ k₀ = (fun p ↦ (p.2.2.2.2.1, p.2.2.2.1, p.2.1)) ⁻¹'
          (Set.Iic u₀ ×ˢ (Set.Iic u₀ ×ˢ Set.Iic k₀)) := rfl
      rw [heq, ← map_measureReal_apply mTrip
          (measurableSet_Iic.prod (measurableSet_Iic.prod measurableSet_Iic)),
        hprod_map, measureReal_def]
      simp only [Measure.prod_prod, ENNReal.toReal_mul]
      rw [← measureReal_def, ← measureReal_def, ← measureReal_def,
        ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real]
      ring
    let B : ℕ → Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := fun i ↦
      if i = 0 then rect (u 0) (k 0) else rect (u i) (k i) \ rect (u (i - 1)) (k i)
    have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ by
      by_cases hi : i = 0
      · simp [B, hi, hrect_meas]
      · simp [B, hi, (hrect_meas _ _).diff (hrect_meas _ _)]
    have hB_disj : Set.PairwiseDisjoint (Finset.range 22 : Set ℕ) B := by
      have hlt_disj : ∀ a b, a < b → a < 22 → b < 22 → Disjoint (B a) (B b) := by
        intro a b hab _ hb22
        rw [Set.disjoint_left]
        intro p hpa hpb
        have hb0 : b ≠ 0 := by omega
        have hle_ua : p.2.2.2.2.1 ≤ u a ∧ p.2.2.2.1 ≤ u a := by
          by_cases ha0 : a = 0
          · subst ha0
            simp only [B, ↓reduceIte, rect, Set.mem_ofPred_eq] at hpa
            exact ⟨hpa.1, hpa.2.1⟩
          · simp only [B, ha0, ↓reduceIte, rect, Set.mem_sdiff, Set.mem_ofPred_eq] at hpa
            exact ⟨hpa.1.1, hpa.1.2.1⟩
        simp only [B, hb0, ↓reduceIte, rect, Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_le]
          at hpb
        have hu_ab := hu_mono a (b - 1) (by omega) (by omega)
        exact (hpb.2 (hle_ua.1.trans hu_ab) (hle_ua.2.trans hu_ab)).not_ge hpb.1.2.2
      intro i hi j hj hij
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hlt_disj i j hlt (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
      · exact (hij rfl).elim
      · exact (hlt_disj j i hgt (Finset.mem_range.mp hj) (Finset.mem_range.mp hi)).symm
    let f : ℕ → ℝ := fun i ↦ cdf μR (u i) * cdf μK1 (u i)
    let g : ℕ → ℝ := fun i ↦ cdf μK2 (k i)
    have hB_prob : ∀ i ∈ Finset.range 22,
        P.real (B i) = (if i = 0 then f 0 else f i - f (i - 1)) * g i := by
      intro i hi
      have hi22 : i < 22 := Finset.mem_range.mp hi
      by_cases hi0 : i = 0
      · subst hi0; simp only [B, ↓reduceIte, hrect_prob, f, g]
      · simp only [B, hi0, ↓reduceIte]
        have hu_sub : u (i - 1) ≤ u i := hu_mono (i - 1) i (by omega) hi22
        have hsub : rect (u (i - 1)) (k i) ⊆ rect (u i) (k i) :=
          fun p ⟨h1, h2, h3⟩ ↦ ⟨h1.trans hu_sub, h2.trans hu_sub, h3⟩
        have hdiff := measureReal_inter_add_sdiff (μ := P)
          (s := rect (u i) (k i)) (hrect_meas (u (i - 1)) (k i))
        rw [Set.inter_eq_right.mpr hsub] at hdiff
        have hsub_eq : P.real (rect (u i) (k i) \ rect (u (i - 1)) (k i)) =
            P.real (rect (u i) (k i)) - P.real (rect (u (i - 1)) (k i)) := by linarith
        rw [hsub_eq, hrect_prob, hrect_prob]
        dsimp [f, g]; ring
    have hsum_B : ∑ i ∈ Finset.range 22, P.real (B i) =
        f 0 * g 0 + ∑ i ∈ Finset.Ico 1 22, (f i - f (i - 1)) * g i := by
      have hsplit : Finset.range 22 = insert 0 (Finset.Ico 1 22) := by decide
      rw [Finset.sum_congr rfl hB_prob, hsplit, Finset.sum_insert (by decide),
        ite_eq_left (rfl : 0 = 0)]
      congr 1
    have hfg_lo : ∀ i < 22, fu i ≤ f i ∧ fk i ≤ g i := by
      intro i hi
      obtain ⟨_, _, _, _, _, _, _, hR0, hK10, hfu_le, hfk_le⟩ := hknots i hi
      exact ⟨hfu_le.trans (mul_le_mul (hR _).1 (hK1 _).1 hK10 (cdf_nonneg μR _)),
        hfk_le.trans (hK2 _).1⟩
    have habel := abel_sum_ge (N := 22) (by decide) fu f fk
      (fun i hi ↦ (hfg_lo i hi).1) hk_anti hk21
    have hstep2 : f 0 * fk 0 + ∑ i ∈ Finset.Ico 1 22, (f i - f (i - 1)) * fk i ≤
        f 0 * g 0 + ∑ i ∈ Finset.Ico 1 22, (f i - f (i - 1)) * g i := by
      refine add_le_add
        (mul_le_mul_of_nonneg_left (hfg_lo 0 (by decide)).2
          (mul_nonneg (cdf_nonneg μR _) (cdf_nonneg μK1 _)))
        (Finset.sum_le_sum fun i hi ↦ ?_)
      have hi' := Finset.mem_Ico.mp hi
      have hui : u (i - 1) ≤ u i := hu_mono (i - 1) i (by omega) hi'.2
      have hfd : 0 ≤ f i - f (i - 1) := sub_nonneg.mpr
        (mul_le_mul ((monotone_cdf μR) hui) ((monotone_cdf μK1) hui)
          (cdf_nonneg μK1 _) (cdf_nonneg μR _))
      exact mul_le_mul_of_nonneg_left (hfg_lo i hi'.2).2 hfd
    have hunion : P.real (⋃ i ∈ Finset.range 22, B i) ≤
        P.real {p | tankE1 0 ρ₂ (3 / 20) ρ₄ 1 p ≤ 1 / 10000} := by
      refine probReal_mono_ae_of_tank hPbox
        (S := ⋃ i ∈ Finset.range 22, B i)
        (T := {p | tankE1 0 ρ₂ (3 / 20) ρ₄ 1 p ≤ 1 / 10000})
        fun p hp1 hp2 hp3 hp4 hp5 hp6 hpU ↦ ?_
      simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hpU
      rcases hpU with ⟨i, hi, hpB⟩
      have hrect_mem : p.2.2.2.2.1 ≤ u i ∧ p.2.2.2.1 ≤ u i ∧ p.2.1 ≤ k i := by
        by_cases hi0 : i = 0
        · subst hi0; simp only [B, ↓reduceIte, rect, Set.mem_ofPred_eq] at hpB; exact hpB
        · simp only [B, hi0, ↓reduceIte, rect, Set.mem_sdiff, Set.mem_ofPred_eq] at hpB
          exact hpB.1
      obtain ⟨hu0, hu_bnd, hk0, hk_bnd, hr20, hrad, hsum, _, _, _, _⟩ := hknots i hi
      have hle_eval := mixed_upper_eval_le hu0 hu_bnd hp2.1 hp2.2 hr20 hrad
        hp1 hp3 hp6 hp5.1 hrect_mem.1 hp4.1 hrect_mem.2.1 hρ₂ hρ₄
      rw [Set.mem_ofPred_eq, tankE1_def]
      linarith [hrect_mem.2.2, hsum]
    have hprob_sum : ∑ i ∈ Finset.range 22, P.real (B i) = P.real (⋃ i ∈ Finset.range 22, B i) :=
      (measureReal_biUnion_finset hB_disj (fun i _ ↦ hB_meas i)
        (fun i _ ↦ measure_ne_top P _)).symm
    have hlow_88 : (88 / 100 : ℝ) ≤ P.real {p | tankE1 0 ρ₂ (3 / 20) ρ₄ 1 p ≤ 1 / 10000} :=
      habel_88.trans (habel.trans (hstep2.trans (hsum_B ▸ (hprob_sum ▸ hunion))))
    exact ⟨⟨hlow_88, prob_real_le_one⟩, k2_upper_bound hPbox 0 ρ₂ (3 / 20) ρ₄ 1⟩
  · rcases (isTankPBoxModel_def P).mp hP with ⟨hP_prob, _, hK2, _, hK1, hR, _⟩
    have : IsProbabilityMeasure P := hP_prob
    have mR : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
    have mK1 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have mK2 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1 :=
      measurable_fst.comp measurable_snd
    have hqR : (knCBox 1 10000).lower (5 / 10000 : ℝ) ≤
        P.real {p | p.2.2.2.2.1 ≤ 5 / 10000} := by
      rw [real_preimage_Iic_eq_cdf mR]; exact (hR _).1
    have hqK1 : (knCBox 3 100000).lower (5 / 10000 : ℝ) ≤
        P.real {p | p.2.2.2.1 ≤ 5 / 10000} := by
      rw [real_preimage_Iic_eq_cdf mK1]; exact (hK1 _).1
    have hqK2 : (knCBox 3 100000).lower (51 / 1000000 : ℝ) ≤
        P.real {p | p.2.1 ≤ 51 / 1000000} := by
      rw [real_preimage_Iic_eq_cdf mK2]; exact (hK2 _).1
    have hrad : ((5 / 10000 : ℝ) + tankS1Hi) * (1 - ((5 / 10000 : ℝ) + tankS1Hi)) *
        tankSHi * (1 - tankSHi) ≤ ((177 / 625000 : ℚ) : ℝ) ^ 2 := by
      rw [tankS1Hi_def, tankSHi_def]; norm_num
    have hsum : (51 / 1000000 : ℝ) + ((5 / 10000 : ℝ) + tankS1Hi) * tankSHi +
        (3 / 20 : ℝ) * ((177 / 625000 : ℚ) : ℝ) + tankTHi ≤ 1 / 10000 := by
      rw [tankS1Hi_def, tankSHi_def, tankTHi_def]; norm_num
    have hinter : (70 / 100 : ℝ) ≤
        P.real ({p | p.2.2.2.2.1 ≤ 5 / 10000} ∩ {p | p.2.2.2.1 ≤ 5 / 10000} ∩
          {p | p.2.1 ≤ 51 / 1000000}) := by
      have h3 := probReal_inter3_ge P
        (A := {p | p.2.2.2.2.1 ≤ 5 / 10000})
        (B := {p | p.2.2.2.1 ≤ 5 / 10000})
        (C := {p | p.2.1 ≤ 51 / 1000000})
        (measurableSet_le mR measurable_const)
        (measurableSet_le mK1 measurable_const)
        (measurableSet_le mK2 measurable_const)
      linarith [mixed_dep_knCBox_lower_70]
    have hmono := probReal_mono_ae_of_tank hP
      (S := {p | p.2.2.2.2.1 ≤ 5 / 10000} ∩ {p | p.2.2.2.1 ≤ 5 / 10000} ∩
        {p | p.2.1 ≤ 51 / 1000000})
      (T := {p | tankE1 0 ρ₂ (3 / 20) ρ₄ 1 p ≤ 1 / 10000})
      fun p hp1 hp2 hp3 hp4 hp5 hp6 hpS ↦ by
        rcases hpS with ⟨⟨hr, hk₁⟩, hk₂⟩
        have hle' := mixed_upper_eval_le (u := 5 / 10000) (k := p.2.1)
          (r2 := 177 / 625000) (by norm_num) (by norm_num) hp2.1 hp2.2
          (by norm_num) hrad hp1 hp3 hp6 hp5.1 hr hp4.1 hk₁ hρ₂ hρ₄
        rw [Set.mem_ofPred_eq, tankE1_def]
        rw [Set.mem_ofPred_eq] at hk₂
        linarith
    exact ⟨hinter.trans hmono, prob_real_le_one⟩
  · refine upperWitnessP_995_of_eval
      fun k₂ r k₁ hk20 hk2 hr0 hr hk10 hk1 hr' hk1' hk2' hS' hT' hS1' ↦ ?_
    rw [faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def, faultTreeE5_def]
    have he5_eq : corrOr 1 r k₁ = max r k₁ :=
      (corrOr_bounds_and_extremes hr' hk1' 1).2.2.2.2
    have he5_mem : max r k₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_of_le_left hr0, max_le hr'.2 hk1'.2⟩
    have he4_ub : corrOr (1 / 5) (max r k₁) tankS1Lo ≤ 2 / 1000 + tankS1Lo := by
      have h1 := (corrOr_bounds_and_extremes he5_mem hS1' (1 / 5)).1.2.trans (min_le_left _ 1)
      linarith [max_le hr hk1]
    have he4_mem := (corrOr_bounds_and_extremes he5_mem hS1' (1 / 5)).2.1
    have he4_81 : corrOr (1 / 5) (max r k₁) tankS1Lo ≤ 81 / 40000 := by
      rw [tankS1Lo_def] at he4_ub ⊢; linarith
    have he4_sq : corrOr (1 / 5) (max r k₁) tankS1Lo *
        (1 - corrOr (1 / 5) (max r k₁) tankS1Lo) ≤ 81 / 40000 :=
      (mul_le_mul he4_81 (sub_le_self 1 he4_mem.1) (sub_nonneg.mpr he4_mem.2)
        (by norm_num)).trans (by norm_num)
    have hsqrt : √(corrOr (1 / 5) (max r k₁) tankS1Lo *
        (1 - corrOr (1 / 5) (max r k₁) tankS1Lo) * tankSLo * (1 - tankSLo)) ≤
        32 / 100000 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hS_le : tankSLo * (1 - tankSLo) ≤ 5 / 100000 := by rw [tankSLo_def]; norm_num
      have hS_nn : 0 ≤ tankSLo * (1 - tankSLo) := by rw [tankSLo_def]; norm_num
      calc corrOr (1 / 5) (max r k₁) tankS1Lo *
            (1 - corrOr (1 / 5) (max r k₁) tankS1Lo) * tankSLo * (1 - tankSLo)
          = (corrOr (1 / 5) (max r k₁) tankS1Lo *
              (1 - corrOr (1 / 5) (max r k₁) tankS1Lo)) * (tankSLo * (1 - tankSLo)) := by ring
        _ ≤ (81 / 40000) * (5 / 100000) := mul_le_mul he4_sq hS_le hS_nn (by norm_num)
        _ ≤ (32 / 100000) ^ 2 := by norm_num
    have he3_ub : corrAnd (3 / 20) (corrOr (1 / 5) (max r k₁) tankS1Lo) tankSLo ≤
        (81 / 40000) * tankSLo + (3 / 20) * (32 / 100000) := by
      rw [corrAnd_def]
      refine max_le (by rw [frechetW_def, tankSLo_def]
                        exact max_le (by linarith [he4_81]) (by norm_num)) ?_
      refine (min_le_right _ _).trans ?_
      rw [lucasModel_def]
      have hm : corrOr (1 / 5) (max r k₁) tankS1Lo * tankSLo ≤ (81 / 40000) * tankSLo :=
        mul_le_mul_of_nonneg_right he4_81 hS'.1
      linarith
    have he3_mem := corrAnd_mem_Icc (3 / 20) he4_mem hS'
    have he3_le94 : corrAnd (3 / 20) (corrOr (1 / 5) (max r k₁) tankS1Lo) tankSLo ≤
        94 / 1000000 := by
      rw [tankSLo_def] at he3_ub ⊢; linarith
    have he2_eq : corrOr 1 k₂ (corrAnd (3 / 20) (corrOr (1 / 5) (max r k₁) tankS1Lo) tankSLo) =
        max k₂ (corrAnd (3 / 20) (corrOr (1 / 5) (max r k₁) tankS1Lo) tankSLo) :=
      (corrOr_bounds_and_extremes hk2' he3_mem 1).2.2.2.2
    have he2_mem : max k₂ (corrAnd (3 / 20) (corrOr (1 / 5) (max r k₁) tankS1Lo) tankSLo) ∈
        Set.Icc (0 : ℝ) 1 := ⟨le_max_of_le_left hk20, max_le hk2'.2 he3_mem.2⟩
    have he2_le94 : max k₂ (corrAnd (3 / 20) (corrOr (1 / 5) (max r k₁) tankS1Lo) tankSLo) ≤
        94 / 1000000 := max_le hk2 he3_le94
    have he1_ub : corrOr 0
        (max k₂ (corrAnd (3 / 20) (corrOr (1 / 5) (max r k₁) tankS1Lo) tankSLo)) tankTLo ≤
        94 / 1000000 + tankTLo := by
      rw [corrOr_eq_add_sub_corrAnd 0 he2_mem hT', corrAnd_zero he2_mem hT']
      nlinarith [he2_mem.1, hT'.1]
    rw [he5_eq, he2_eq]
    rw [tankTLo_def] at he1_ub ⊢
    linarith

/-- **P-Box Scenario: Unknown Dependence (Table 6)** (`samplepaper.tex:484-505`):
1. For every tank p-box model `P` and `ρ₁..ρ₅ ∈ [-1, 1]`,
   `0 ≤ P(E₁ ≤ 10⁻⁴) ≤ (knCBox 3 100000).upper (10⁻⁴) ≤ 1`.
2. An antithetic quantile coupling attains `P(E₁ ≤ 10⁻⁴) = 0` at `ρ = (-1, -1, 1, -1, -1)`.
3. An upper-level independent witness attains `0.995 ≤ P(E₁ ≤ 10⁻⁴)` at `ρ = (1, 1, -1, 1, 1)`. -/
theorem pboxScenario_unknown_table6 :
    (∀ P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), IsTankPBoxModel P →
      ∀ ⦃ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ⦄,
        ρ₁ ∈ Set.Icc (-1 : ℝ) 1 → ρ₂ ∈ Set.Icc (-1 : ℝ) 1 → ρ₃ ∈ Set.Icc (-1 : ℝ) 1 →
        ρ₄ ∈ Set.Icc (-1 : ℝ) 1 → ρ₅ ∈ Set.Icc (-1 : ℝ) 1 →
        P.real {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000} ∈ Set.Icc (0 : ℝ) 1 ∧
        P.real {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000} ≤ (knCBox 3 100000).upper (1 / 10000)) ∧
    (∃ P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), IsTankPBoxModel P ∧
      ∃ ρ₁ ∈ Set.Icc (-1 : ℝ) 1, ∃ ρ₂ ∈ Set.Icc (-1 : ℝ) 1, ∃ ρ₃ ∈ Set.Icc (-1 : ℝ) 1,
      ∃ ρ₄ ∈ Set.Icc (-1 : ℝ) 1, ∃ ρ₅ ∈ Set.Icc (-1 : ℝ) 1,
        P.real {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000} = 0) ∧
    (∃ P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ), IsTankIndepPBoxModel P ∧
      ∃ ρ₁ ∈ Set.Icc (-1 : ℝ) 1, ∃ ρ₂ ∈ Set.Icc (-1 : ℝ) 1, ∃ ρ₃ ∈ Set.Icc (-1 : ℝ) 1,
      ∃ ρ₄ ∈ Set.Icc (-1 : ℝ) 1, ∃ ρ₅ ∈ Set.Icc (-1 : ℝ) 1,
        (995 / 1000 : ℝ) ≤ P.real {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000}) := by
  refine ⟨fun P hP ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ _ _ _ _ _ ↦ ?_,
    ⟨antitheticWitnessP, isTankPBoxModel_antitheticWitnessP,
      -1, ⟨le_rfl, by norm_num⟩, -1, ⟨le_rfl, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩,
      -1, ⟨le_rfl, by norm_num⟩, -1, ⟨le_rfl, by norm_num⟩, antitheticWitnessP_prob_zero⟩,
    ⟨upperWitnessP, isTankIndepPBoxModel_upperWitnessP,
      1, ⟨by norm_num, le_rfl⟩, 1, ⟨by norm_num, le_rfl⟩, -1, ⟨le_rfl, by norm_num⟩,
      1, ⟨by norm_num, le_rfl⟩, 1, ⟨by norm_num, le_rfl⟩, ?_⟩⟩
  · have : IsProbabilityMeasure P := ((isTankPBoxModel_def P).mp hP).1
    exact ⟨⟨measureReal_nonneg, prob_real_le_one⟩, k2_upper_bound hP ρ₁ ρ₂ ρ₃ ρ₄ ρ₅⟩
  · refine upperWitnessP_995_of_eval
      fun k₂ r k₁ hk20 hk2 hr0 hr hk10 hk1 hr' hk1' hk2' hS' hT' hS1' ↦ ?_
    rw [faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def, faultTreeE5_def]
    have he5_eq : corrOr 1 r k₁ = max r k₁ :=
      (corrOr_bounds_and_extremes hr' hk1' 1).2.2.2.2
    have he5_mem : max r k₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_of_le_left hr0, max_le hr'.2 hk1'.2⟩
    have he4_eq : corrOr 1 (max r k₁) tankS1Lo = max (max r k₁) tankS1Lo :=
      (corrOr_bounds_and_extremes he5_mem hS1' 1).2.2.2.2
    have he4_mem : max (max r k₁) tankS1Lo ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_max_of_le_left he5_mem.1, max_le he5_mem.2 hS1'.2⟩
    have he3_eq : corrAnd (-1) (max (max r k₁) tankS1Lo) tankSLo = 0 := by
      rw [corrAnd_neg_one he4_mem hS', frechetW_def, max_eq_right]
      rw [tankS1Lo_def, tankSLo_def]
      have : max (max r k₁) (25 / 1000000 : ℝ) ≤ 2 / 1000 := max_le (max_le hr hk1) (by norm_num)
      linarith
    have he2_eq : corrOr 1 k₂ 0 = k₂ := by
      rw [(corrOr_bounds_and_extremes hk2' ⟨le_rfl, zero_le_one⟩ 1).2.2.2.2, max_eq_left hk20]
    have he1_eq : corrOr 1 k₂ tankTLo = max k₂ tankTLo :=
      (corrOr_bounds_and_extremes hk2' hT' 1).2.2.2.2
    rw [he5_eq, he4_eq, he3_eq, he2_eq, he1_eq, tankTLo_def]
    exact max_le (hk2.trans (by norm_num)) (by norm_num)

end

end Papers.arxiv_2207_10583
