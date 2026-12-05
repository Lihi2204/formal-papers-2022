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

public import Papers.arxiv_2207_10583.TankRationalCerts

import Mathlib.Tactic
import TauCeti.MeasureTheory.Measure.Real

/-!
# Tank P-Box Measurability, Upper Bounds, and Witnesses (Section 5.2)

Provides measurability, marginal support enclosure, upper-bound dominance (`k2_upper_bound`),
analytic mixed-dependence cell bounds (`mixed_upper_eval_le`), and explicit independent and
antithetic realizing measures (`upperWitnessP`, `antitheticWitnessP`) for Section 5.2 (Table 6).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2207_10583

noncomputable section

/-! ### 1. Top Fault-Tree Event, Measurability, and Support Bounds -/

/-- Fault-tree failure probability evaluated on a 6-tuple `(T, K₂, S, K₁, R, S₁)`. -/
def tankE1 (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.2

/-- Definitional unfolding of `tankE1`. -/
theorem tankE1_def (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ) (p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :
    tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p =
      faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p.1 p.2.1 p.2.2.1 p.2.2.2.2.1 p.2.2.2.1 p.2.2.2.2.2 := by
  rfl

private lemma measurable_corrAnd_eval (ρ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ corrAnd ρ p.1 p.2 :=
  (continuous_corrAnd ρ).measurable

private lemma measurable_corrOr_eval (ρ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ corrOr ρ p.1 p.2 := by
  have h : (fun p : ℝ × ℝ ↦ corrOr ρ p.1 p.2) =
      fun p ↦ 1 - corrAnd ρ (1 - p.1) (1 - p.2) := by
    ext p; rw [corrOr_def]
  rw [h]
  exact measurable_const.sub ((measurable_corrAnd_eval ρ).comp
    ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd)))

/-- Measurability of `tankE1` in the 6-dimensional component probability vector. -/
theorem measurable_tankE1 (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ) :
    Measurable (tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅) := by
  have mT : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.1 := measurable_fst
  have mK2 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  have mS : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have mK1 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have mR : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have mS1 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.2 :=
    measurable_snd.comp (measurable_snd.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))
  have heq : tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ = fun p ↦ corrOr ρ₁ (corrOr ρ₂ p.2.1
      (corrAnd ρ₃ (corrOr ρ₄ (corrOr ρ₅ p.2.2.2.2.1 p.2.2.2.1) p.2.2.2.2.2) p.2.2.1)) p.1 := by
    funext p
    simp only [tankE1_def, faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def,
      faultTreeE5_def]
  rw [heq]
  have mE5 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      corrOr ρ₅ p.2.2.2.2.1 p.2.2.2.1 :=
    (measurable_corrOr_eval ρ₅).comp (mR.prodMk mK1)
  have mE4 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      corrOr ρ₄ (corrOr ρ₅ p.2.2.2.2.1 p.2.2.2.1) p.2.2.2.2.2 :=
    (measurable_corrOr_eval ρ₄).comp (mE5.prodMk mS1)
  have mE3 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      corrAnd ρ₃ (corrOr ρ₄ (corrOr ρ₅ p.2.2.2.2.1 p.2.2.2.1) p.2.2.2.2.2) p.2.2.1 :=
    (measurable_corrAnd_eval ρ₃).comp (mE4.prodMk mS)
  have mE2 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦
      corrOr ρ₂ p.2.1
        (corrAnd ρ₃ (corrOr ρ₄ (corrOr ρ₅ p.2.2.2.2.1 p.2.2.2.1) p.2.2.2.2.2) p.2.2.1) :=
    (measurable_corrOr_eval ρ₂).comp (mK2.prodMk mE3)
  exact (measurable_corrOr_eval ρ₁).comp (mE2.prodMk mT)

private lemma measureReal_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s t : Set α} (h : ∀ᵐ x ∂μ, x ∈ s → x ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae h)

/-- Any event under a probability measure has real measure at most `1`. -/
theorem prob_real_le_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma ae_coord_mem_Icc_of_interval {P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)}
    [IsProbabilityMeasure P] {f : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ} (hf : Measurable f)
    {a b : ℝ} (h : ∀ x, (intervalProbBox a b).lower x ≤ cdf (P.map f) x ∧
      cdf (P.map f) x ≤ (intervalProbBox a b).upper x) :
    ∀ᵐ p ∂P, f p ∈ Set.Icc a b := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact (ae_map_iff hf.aemeasurable measurableSet_Icc).mp (ae_mem_Icc_of_intervalProbBox h)

private lemma ae_coord_mem_Icc_of_kn {P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)}
    [IsProbabilityMeasure P] {f : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ} (hf : Measurable f)
    {k n : ℕ} (hkn : k ≤ n) (h : ∀ x, (knCBox k n).lower x ≤ cdf (P.map f) x ∧
      cdf (P.map f) x ≤ (knCBox k n).upper x) :
    ∀ᵐ p ∂P, f p ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  exact (ae_map_iff hf.aemeasurable measurableSet_Icc).mp
    (ae_mem_Icc_of_probBox (isUnitProbBox_knCBox hkn) h)

private lemma ae_tank_bounds {P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)} (hP : IsTankPBoxModel P) :
    ∀ᵐ p ∂P,
      p.1 ∈ Set.Icc tankTLo tankTHi ∧ p.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      p.2.2.1 ∈ Set.Icc tankSLo tankSHi ∧ p.2.2.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
      p.2.2.2.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2.2.2.2.2 ∈ Set.Icc tankS1Lo tankS1Hi := by
  rcases (isTankPBoxModel_def P).mp hP with ⟨_, hT, hK2, hS, hK1, hR, hS1⟩
  have aT := ae_coord_mem_Icc_of_interval measurable_fst hT
  have aK2 := ae_coord_mem_Icc_of_kn (measurable_fst.comp measurable_snd) (by decide) hK2
  have aS := ae_coord_mem_Icc_of_interval
    (measurable_fst.comp (measurable_snd.comp measurable_snd)) hS
  have aK1 := ae_coord_mem_Icc_of_kn
    (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))) (by decide) hK1
  have aR := ae_coord_mem_Icc_of_kn (measurable_fst.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))) (by decide) hR
  have aS1 := ae_coord_mem_Icc_of_interval (measurable_snd.comp (measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp measurable_snd)))) hS1
  filter_upwards [aT, aK2, aS, aK1, aR, aS1] with p hp1 hp2 hp3 hp4 hp5 hp6
  exact ⟨hp1, hp2, hp3, hp4, hp5, hp6⟩

/-- Real probability of `{p | f p ≤ x}` equals the pushforward CDF at `x`. -/
theorem real_preimage_Iic_eq_cdf {P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)}
    [IsProbabilityMeasure P] {f : (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) → ℝ} (hf : Measurable f) (x : ℝ) :
    P.real {p | f p ≤ x} = cdf (P.map f) x := by
  have : IsProbabilityMeasure (P.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, show {p | f p ≤ x} = f ⁻¹' Set.Iic x from rfl,
    ← map_measureReal_apply hf measurableSet_Iic]

/-- Fréchet three-event lower bound `P(A) + P(B) + P(C) - 2 ≤ P(A ∩ B ∩ C)`. -/
theorem probReal_inter3_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A B C : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    P.real A + P.real B + P.real C - 2 ≤ P.real (A ∩ B ∩ C) := by
  have hcomp : P.real (A ∩ B ∩ C)ᶜ ≤ P.real Aᶜ + P.real Bᶜ + P.real Cᶜ := by
    rw [Set.compl_inter, Set.compl_inter]
    exact (measureReal_union_le (μ := P) (Aᶜ ∪ Bᶜ) Cᶜ).trans
      (add_le_add (measureReal_union_le (μ := P) Aᶜ Bᶜ) le_rfl)
  rw [probReal_compl_eq_one_sub ((hA.inter hB).inter hC), probReal_compl_eq_one_sub hA,
    probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hC] at hcomp
  linarith

/-- Almost-sure monotonicity on tank-supported component coordinates under `IsTankPBoxModel`. -/
theorem probReal_mono_ae_of_tank {P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hP : IsTankPBoxModel P) {S T : Set (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)}
    (hsub : ∀ p, p.1 ∈ Set.Icc tankTLo tankTHi → p.2.1 ∈ Set.Icc (0 : ℝ) 1 →
      p.2.2.1 ∈ Set.Icc tankSLo tankSHi → p.2.2.2.1 ∈ Set.Icc (0 : ℝ) 1 →
      p.2.2.2.2.1 ∈ Set.Icc (0 : ℝ) 1 → p.2.2.2.2.2 ∈ Set.Icc tankS1Lo tankS1Hi →
      p ∈ S → p ∈ T) :
    P.real S ≤ P.real T := by
  have : IsProbabilityMeasure P := ((isTankPBoxModel_def P).mp hP).1
  have hae : S ≤ᵐ[P] T := by
    filter_upwards [ae_tank_bounds hP] with p hp hpS
    exact hsub p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hpS
  exact measureReal_mono_ae hae

/-- Universal upper bound `P(E₁ ≤ 10⁻⁴) ≤ (knCBox 3 100000).upper (10⁻⁴)` for all tank p-box
models `P` and correlations `ρ₁..ρ₅`. -/
theorem k2_upper_bound {P : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)} (hP : IsTankPBoxModel P)
    (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ) :
    P.real {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000} ≤ (knCBox 3 100000).upper (1 / 10000) := by
  have : IsProbabilityMeasure P := ((isTankPBoxModel_def P).mp hP).1
  have mK2 : Measurable fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  have hle := probReal_mono_ae_of_tank hP
    (S := {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000}) (T := {p | p.2.1 ≤ 1 / 10000})
    fun p hp1 hp2 hp3 hp4 hp5 hp6 hE ↦ by
      have hT : p.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [tankTLo_def] at hp1; linarith [hp1.1],
        by rw [tankTHi_def] at hp1; linarith [hp1.2]⟩
      have hS : p.2.2.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [tankSLo_def] at hp3; linarith [hp3.1],
        by rw [tankSHi_def] at hp3; linarith [hp3.2]⟩
      have hS1 : p.2.2.2.2.2 ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by rw [tankS1Lo_def] at hp6; linarith [hp6.1],
         by rw [tankS1Hi_def] at hp6; linarith [hp6.2]⟩
      rw [Set.mem_ofPred_eq, tankE1_def] at hE
      exact (k₂_le_faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ hT hp2 hS hp5 hp4 hS1).trans hE
  rw [real_preimage_Iic_eq_cdf mK2] at hle
  exact hle.trans (((isTankPBoxModel_def P).mp hP).2.2.1 (1 / 10000)).2

/-! ### 2. Upper-Level Independent Witness (`upperWitnessP`) -/

private def tankWitnessOfTriplet (t₀ s₀ s₁ : ℝ) (μ : Measure (ℝ × ℝ × ℝ)) :
    Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  μ.map fun q ↦ (t₀, q.2.2, s₀, q.2.1, q.1, s₁)

private lemma isTankIndepPBoxModel_witness {t₀ s₀ s₁ : ℝ}
    (ht : t₀ ∈ Set.Icc tankTLo tankTHi) (hs : s₀ ∈ Set.Icc tankSLo tankSHi)
    (hs₁ : s₁ ∈ Set.Icc tankS1Lo tankS1Hi)
    {μR μK1 μK2 : Measure ℝ} [IsProbabilityMeasure μR] [IsProbabilityMeasure μK1]
    [IsProbabilityMeasure μK2]
    (hR : ∀ x, (knCBox 1 10000).lower x ≤ cdf μR x ∧ cdf μR x ≤ (knCBox 1 10000).upper x)
    (hK1 : ∀ x, (knCBox 3 100000).lower x ≤ cdf μK1 x ∧ cdf μK1 x ≤ (knCBox 3 100000).upper x)
    (hK2 : ∀ x, (knCBox 3 100000).lower x ≤ cdf μK2 x ∧ cdf μK2 x ≤ (knCBox 3 100000).upper x) :
    IsTankIndepPBoxModel (tankWitnessOfTriplet t₀ s₀ s₁ (μR.prod (μK1.prod μK2))) := by
  set μ := μR.prod (μK1.prod μK2)
  let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := fun q ↦ (t₀, q.2.2, s₀, q.2.1, q.1, s₁)
  have hg : Measurable g := measurable_const.prodMk (measurable_snd.snd.prodMk
    (measurable_const.prodMk (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_const))))
  have : IsProbabilityMeasure (tankWitnessOfTriplet t₀ s₀ s₁ μ) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have map_r : (tankWitnessOfTriplet t₀ s₀ s₁ μ).map (fun p ↦ p.2.2.2.2.1) = μR := by
    rw [tankWitnessOfTriplet, Measure.map_map (by fun_prop) hg]
    exact Measure.fst_prod
  have map_k1 : (tankWitnessOfTriplet t₀ s₀ s₁ μ).map (fun p ↦ p.2.2.2.1) = μK1 := by
    rw [tankWitnessOfTriplet, Measure.map_map (by fun_prop) hg]
    change (μR.prod (μK1.prod μK2)).map (Prod.fst ∘ Prod.snd) = μK1
    rw [← Measure.map_map measurable_fst measurable_snd]
    change ((μR.prod (μK1.prod μK2)).snd).fst = μK1
    rw [Measure.snd_prod, Measure.fst_prod]
  have map_k2 : (tankWitnessOfTriplet t₀ s₀ s₁ μ).map (fun p ↦ p.2.1) = μK2 := by
    rw [tankWitnessOfTriplet, Measure.map_map (by fun_prop) hg]
    change (μR.prod (μK1.prod μK2)).map (Prod.snd ∘ Prod.snd) = μK2
    rw [← Measure.map_map measurable_snd measurable_snd]
    change ((μR.prod (μK1.prod μK2)).snd).snd = μK2
    rw [Measure.snd_prod, Measure.snd_prod]
  have map_t : (tankWitnessOfTriplet t₀ s₀ s₁ μ).map (fun p ↦ p.1) = Measure.dirac t₀ := by
    rw [tankWitnessOfTriplet, Measure.map_map (by fun_prop) hg]
    change μ.map (fun _ ↦ t₀) = Measure.dirac t₀
    rw [Measure.map_const, measure_univ, one_smul]
  have map_s : (tankWitnessOfTriplet t₀ s₀ s₁ μ).map (fun p ↦ p.2.2.1) = Measure.dirac s₀ := by
    rw [tankWitnessOfTriplet, Measure.map_map (by fun_prop) hg]
    change μ.map (fun _ ↦ s₀) = Measure.dirac s₀
    rw [Measure.map_const, measure_univ, one_smul]
  have map_s1 :
      (tankWitnessOfTriplet t₀ s₀ s₁ μ).map (fun p ↦ p.2.2.2.2.2) = Measure.dirac s₁ := by
    rw [tankWitnessOfTriplet, Measure.map_map (by fun_prop) hg]
    change μ.map (fun _ ↦ s₁) = Measure.dirac s₁
    rw [Measure.map_const, measure_univ, one_smul]
  have map_trip : (tankWitnessOfTriplet t₀ s₀ s₁ μ).map
      (fun p ↦ (p.2.2.2.2.1, p.2.2.2.1, p.2.1)) = μ := by
    rw [tankWitnessOfTriplet, Measure.map_map (by fun_prop) hg]; exact Measure.map_id
  rw [isTankIndepPBoxModel_def, isTankPBoxModel_def]
  refine ⟨⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [map_t]
    exact encloses_intervalProbBox_of_ae_mem_Icc (ae_dirac_iff measurableSet_Icc |>.mpr ht)
  · rw [map_k2]; exact hK2
  · rw [map_s]
    exact encloses_intervalProbBox_of_ae_mem_Icc (ae_dirac_iff measurableSet_Icc |>.mpr hs)
  · rw [map_k1]; exact hK1
  · rw [map_r]; exact hR
  · rw [map_s1]
    exact encloses_intervalProbBox_of_ae_mem_Icc (ae_dirac_iff measurableSet_Icc |>.mpr hs₁)
  · rw [map_trip, map_r, map_k1, map_k2]

/-- Canonical upper-level independent witness placing `(T, S, S₁)` at their lower endpoints and
`(R, K₁, K₂)` independently on the upper CDFs of their binomial c-boxes. -/
def upperWitnessP : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  tankWitnessOfTriplet tankTLo tankSLo tankS1Lo
    ((measureOfUnitCdf (knCBox 1 10000).upper).prod
      ((measureOfUnitCdf (knCBox 3 100000).upper).prod
        (measureOfUnitCdf (knCBox 3 100000).upper)))

/-- `upperWitnessP` satisfies `IsTankIndepPBoxModel`. -/
theorem isTankIndepPBoxModel_upperWitnessP : IsTankIndepPBoxModel upperWitnessP := by
  have hb1 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 1) (n := 10000) (by decide))
  have hb3 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 3) (n := 100000) (by decide))
  have : IsProbabilityMeasure (measureOfUnitCdf (knCBox 1 10000).upper) :=
    isProbabilityMeasure_measureOfUnitCdf hb1.2.2
  have : IsProbabilityMeasure (measureOfUnitCdf (knCBox 3 100000).upper) :=
    isProbabilityMeasure_measureOfUnitCdf hb3.2.2
  exact isTankIndepPBoxModel_witness
    ⟨le_rfl, by rw [tankTLo_def, tankTHi_def]; norm_num⟩
    ⟨le_rfl, by rw [tankSLo_def, tankSHi_def]; norm_num⟩
    ⟨le_rfl, by rw [tankS1Lo_def, tankS1Hi_def]; norm_num⟩
    (fun x ↦ by rw [cdf_measureOfUnitCdf hb1.2.2]; exact ⟨hb1.1.lower_le_upper x, le_rfl⟩)
    (fun x ↦ by rw [cdf_measureOfUnitCdf hb3.2.2]; exact ⟨hb3.1.lower_le_upper x, le_rfl⟩)
    (fun x ↦ by rw [cdf_measureOfUnitCdf hb3.2.2]; exact ⟨hb3.1.lower_le_upper x, le_rfl⟩)

/-- Certifies `(995 / 1000 : ℝ) ≤ upperWitnessP.real {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 10⁻⁴}`
from a deterministic evaluation bound on the witness box. -/
theorem upperWitnessP_995_of_eval {ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ}
    (heval : ∀ ⦃k₂ r k₁ : ℝ⦄,
      0 ≤ k₂ → k₂ ≤ 94 / 1000000 → 0 ≤ r → r ≤ 2 / 1000 → 0 ≤ k₁ → k₁ ≤ 2 / 1000 →
      r ∈ Set.Icc (0 : ℝ) 1 → k₁ ∈ Set.Icc (0 : ℝ) 1 → k₂ ∈ Set.Icc (0 : ℝ) 1 →
      tankSLo ∈ Set.Icc (0 : ℝ) 1 → tankTLo ∈ Set.Icc (0 : ℝ) 1 →
      tankS1Lo ∈ Set.Icc (0 : ℝ) 1 →
      faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ tankTLo k₂ tankSLo r k₁ tankS1Lo ≤ 1 / 10000) :
    (995 / 1000 : ℝ) ≤ upperWitnessP.real {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000} := by
  have hb1 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 1) (n := 10000) (by decide))
  have hb3 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 3) (n := 100000) (by decide))
  have : IsProbabilityMeasure (measureOfUnitCdf (knCBox 1 10000).upper) :=
    isProbabilityMeasure_measureOfUnitCdf hb1.2.2
  have : IsProbabilityMeasure (measureOfUnitCdf (knCBox 3 100000).upper) :=
    isProbabilityMeasure_measureOfUnitCdf hb3.2.2
  set μ := (measureOfUnitCdf (knCBox 1 10000).upper).prod
    ((measureOfUnitCdf (knCBox 3 100000).upper).prod
      (measureOfUnitCdf (knCBox 3 100000).upper))
  let g : (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
    fun q ↦ (tankTLo, q.2.2, tankSLo, q.2.1, q.1, tankS1Lo)
  have hg : Measurable g := measurable_const.prodMk (measurable_snd.snd.prodMk
    (measurable_const.prodMk (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_const))))
  have hsub : Set.Icc (0 : ℝ) (2 / 1000) ×ˢ
      (Set.Icc (0 : ℝ) (2 / 1000) ×ˢ Set.Icc (0 : ℝ) (94 / 1000000)) ⊆
      g ⁻¹' {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000} := by
    rintro ⟨r, k₁, k₂⟩ ⟨hr, hk₁, hk₂⟩
    exact heval hk₂.1 hk₂.2 hr.1 hr.2 hk₁.1 hk₁.2
      ⟨hr.1, hr.2.trans (by norm_num)⟩ ⟨hk₁.1, hk₁.2.trans (by norm_num)⟩
      ⟨hk₂.1, hk₂.2.trans (by norm_num)⟩
      (by rw [tankSLo_def]; constructor <;> norm_num)
      (by rw [tankTLo_def]; constructor <;> norm_num)
      (by rw [tankS1Lo_def]; constructor <;> norm_num)
  have hpre : MeasurableSet {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000} :=
    measurableSet_le (measurable_tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅) measurable_const
  have hP_ge : μ.real (Set.Icc (0 : ℝ) (2 / 1000) ×ˢ
      (Set.Icc (0 : ℝ) (2 / 1000) ×ˢ Set.Icc (0 : ℝ) (94 / 1000000))) ≤
      upperWitnessP.real {p | tankE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ p ≤ 1 / 10000} := by
    rw [show upperWitnessP = μ.map g from rfl, map_measureReal_apply hg hpre]
    exact measureReal_mono hsub
  have hprod : μ.real (Set.Icc (0 : ℝ) (2 / 1000) ×ˢ
      (Set.Icc (0 : ℝ) (2 / 1000) ×ˢ Set.Icc (0 : ℝ) (94 / 1000000))) =
      (measureOfUnitCdf (knCBox 1 10000).upper).real (Set.Icc 0 (2 / 1000)) *
        ((measureOfUnitCdf (knCBox 3 100000).upper).real (Set.Icc 0 (2 / 1000)) *
          (measureOfUnitCdf (knCBox 3 100000).upper).real (Set.Icc 0 (94 / 1000000))) := by
    simp only [μ, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  have hIcc_eq : ∀ {F : ℝ → ℝ} (hF : IsUnitCdf F) (x : ℝ),
      (measureOfUnitCdf F).real (Set.Icc 0 x) = F x := by
    intro F hF x
    have : IsProbabilityMeasure (measureOfUnitCdf F) := isProbabilityMeasure_measureOfUnitCdf hF
    have hae : Set.Icc (0 : ℝ) x =ᵐ[measureOfUnitCdf F] Set.Iic x := by
      filter_upwards [ae_mem_Icc_measureOfUnitCdf hF] with y hy
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hy.1, h⟩⟩
    rw [measureReal_congr hae, ← cdf_eq_real, cdf_measureOfUnitCdf hF]
  rw [hprod, hIcc_eq hb1.2.2 (2 / 1000), hIcc_eq hb3.2.2 (2 / 1000),
    hIcc_eq hb3.2.2 (94 / 1000000)] at hP_ge
  exact witness_knCBox_upper_995.trans hP_ge

/-! ### 3. Antithetic Quantile Witness (`antitheticWitnessP`) and Mixed Analytic Cell Bound -/

/-- Antithetic quantile coupling on `[0, 1]` realizing `P(E₁ ≤ 10⁻⁴) = 0` under unknown
dependence. -/
def antitheticWitnessP : Measure (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
  unitUniformMeasure.map fun t ↦
    (tankTHi,
     unitQuantile (knCBox 3 100000).lower t,
     tankSHi,
     unitQuantile (knCBox 3 100000).lower (1 - t),
     unitQuantile (knCBox 1 10000).lower (1 - t),
     tankS1Hi)

/-- `antitheticWitnessP` satisfies `IsTankPBoxModel`. -/
theorem isTankPBoxModel_antitheticWitnessP : IsTankPBoxModel antitheticWitnessP := by
  have hb1 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 1) (n := 10000) (by decide))
  have hb3 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 3) (n := 100000) (by decide))
  let qK := unitQuantile (knCBox 3 100000).lower
  let qR := unitQuantile (knCBox 1 10000).lower
  have mqK : Measurable qK :=
    (measurable_unitQuantile_uncurry (fun _ : Unit ↦ hb3.2.1) (fun _ ↦ measurable_const)).comp
      ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk measurable_id)
  have mqR : Measurable qR :=
    (measurable_unitQuantile_uncurry (fun _ : Unit ↦ hb1.2.1) (fun _ ↦ measurable_const)).comp
      ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk measurable_id)
  let g : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun t ↦
    (tankTHi, qK t, tankSHi, qK (1 - t), qR (1 - t), tankS1Hi)
  have hg : Measurable g := measurable_const.prodMk (mqK.prodMk (measurable_const.prodMk
    ((mqK.comp (measurable_const.sub measurable_id)).prodMk
      ((mqR.comp (measurable_const.sub measurable_id)).prodMk measurable_const))))
  have : IsProbabilityMeasure antitheticWitnessP :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance
  have hmap_sub : unitUniformMeasure.map (fun t : ℝ ↦ 1 - t) = unitUniformMeasure := by
    have h := Copula.frechetLower.snd_measure
    rw [Measure.snd, Copula.measure_frechetLower,
      Measure.map_map measurable_snd (by fun_prop)] at h
    exact h
  have hmap_t : antitheticWitnessP.map (fun p ↦ p.1) = Measure.dirac tankTHi := by
    rw [antitheticWitnessP, Measure.map_map (by fun_prop) hg]
    change unitUniformMeasure.map (fun _ ↦ tankTHi) = Measure.dirac tankTHi
    rw [Measure.map_const, measure_univ, one_smul]
  have hmap_s : antitheticWitnessP.map (fun p ↦ p.2.2.1) = Measure.dirac tankSHi := by
    rw [antitheticWitnessP, Measure.map_map (by fun_prop) hg]
    change unitUniformMeasure.map (fun _ ↦ tankSHi) = Measure.dirac tankSHi
    rw [Measure.map_const, measure_univ, one_smul]
  have hmap_s1 : antitheticWitnessP.map (fun p ↦ p.2.2.2.2.2) = Measure.dirac tankS1Hi := by
    rw [antitheticWitnessP, Measure.map_map (by fun_prop) hg]
    change unitUniformMeasure.map (fun _ ↦ tankS1Hi) = Measure.dirac tankS1Hi
    rw [Measure.map_const, measure_univ, one_smul]
  have hmap_k2 : antitheticWitnessP.map (fun p ↦ p.2.1) =
      measureOfUnitCdf (knCBox 3 100000).lower := by
    rw [antitheticWitnessP, Measure.map_map (by fun_prop) hg, measureOfUnitCdf_def]; rfl
  have hmap_k1 : antitheticWitnessP.map (fun p ↦ p.2.2.2.1) =
      measureOfUnitCdf (knCBox 3 100000).lower := by
    have hc : (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.1) ∘ g = qK ∘ (fun t : ℝ ↦ 1 - t) := rfl
    rw [antitheticWitnessP, Measure.map_map (by fun_prop) hg, hc,
      ← Measure.map_map mqK (by fun_prop), hmap_sub, measureOfUnitCdf_def]
  have hmap_r : antitheticWitnessP.map (fun p ↦ p.2.2.2.2.1) =
      measureOfUnitCdf (knCBox 1 10000).lower := by
    have hc : (fun p : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2.2.1) ∘ g = qR ∘ (fun t : ℝ ↦ 1 - t) :=
      rfl
    rw [antitheticWitnessP, Measure.map_map (by fun_prop) hg, hc,
      ← Measure.map_map mqR (by fun_prop), hmap_sub, measureOfUnitCdf_def]
  rw [isTankPBoxModel_def]
  refine ⟨inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmap_t]
    exact encloses_intervalProbBox_of_ae_mem_Icc
      (ae_dirac_iff measurableSet_Icc |>.mpr ⟨by rw [tankTLo_def, tankTHi_def]; norm_num, le_rfl⟩)
  · rw [hmap_k2]
    simp_rw [cdf_measureOfUnitCdf hb3.2.1]
    exact fun x ↦ ⟨le_rfl, hb3.1.lower_le_upper x⟩
  · rw [hmap_s]
    exact encloses_intervalProbBox_of_ae_mem_Icc
      (ae_dirac_iff measurableSet_Icc |>.mpr ⟨by rw [tankSLo_def, tankSHi_def]; norm_num, le_rfl⟩)
  · rw [hmap_k1]
    simp_rw [cdf_measureOfUnitCdf hb3.2.1]
    exact fun x ↦ ⟨le_rfl, hb3.1.lower_le_upper x⟩
  · rw [hmap_r]
    simp_rw [cdf_measureOfUnitCdf hb1.2.1]
    exact fun x ↦ ⟨le_rfl, hb1.1.lower_le_upper x⟩
  · rw [hmap_s1]
    exact encloses_intervalProbBox_of_ae_mem_Icc
      (ae_dirac_iff measurableSet_Icc |>.mpr ⟨by rw [tankS1Lo_def, tankS1Hi_def]; norm_num, le_rfl⟩)

/-- `antitheticWitnessP` achieves exact `0` probability on `{p | tankE1 (-1) (-1) 1 (-1) (-1) p ≤
10⁻⁴}`. -/
theorem antitheticWitnessP_prob_zero :
    antitheticWitnessP.real {p | tankE1 (-1) (-1) 1 (-1) (-1) p ≤ 1 / 10000} = 0 := by
  have hb1 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 1) (n := 10000) (by decide))
  have hb3 := (isUnitProbBox_def _).mp (isUnitProbBox_knCBox (k := 3) (n := 100000) (by decide))
  obtain ⟨hK2_lt, hR_lt, hK1_lt⟩ := antithetic_knCBox_lower_certs
  let qK := unitQuantile (knCBox 3 100000).lower
  let qR := unitQuantile (knCBox 1 10000).lower
  have mqK : Measurable qK :=
    (measurable_unitQuantile_uncurry (fun _ : Unit ↦ hb3.2.1) (fun _ ↦ measurable_const)).comp
      ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk measurable_id)
  have mqR : Measurable qR :=
    (measurable_unitQuantile_uncurry (fun _ : Unit ↦ hb1.2.1) (fun _ ↦ measurable_const)).comp
      ((measurable_const : Measurable fun _ : ℝ ↦ ()).prodMk measurable_id)
  let g : ℝ → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun t ↦
    (tankTHi, qK t, tankSHi, qK (1 - t), qR (1 - t), tankS1Hi)
  have hg : Measurable g := measurable_const.prodMk (mqK.prodMk (measurable_const.prodMk
    ((mqK.comp (measurable_const.sub measurable_id)).prodMk
      ((mqR.comp (measurable_const.sub measurable_id)).prodMk measurable_const))))
  have hs : MeasurableSet {p | tankE1 (-1) (-1) 1 (-1) (-1) p ≤ 1 / 10000} :=
    measurableSet_le (measurable_tankE1 (-1) (-1) 1 (-1) (-1)) measurable_const
  rw [antitheticWitnessP, map_measureReal_apply hg hs]
  have hae_empty :
      g ⁻¹' {p | tankE1 (-1) (-1) 1 (-1) (-1) p ≤ 1 / 10000} =ᵐ[unitUniformMeasure] ∅ := by
    filter_upwards [ae_mem_Ioo_unitUniformMeasure] with t ht
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hk2m := unitQuantile_mem_Icc hb3.2.1 t
    have hk1m := unitQuantile_mem_Icc hb3.2.1 (1 - t)
    have hrm := unitQuantile_mem_Icc hb1.2.1 (1 - t)
    have hSm : tankSHi ∈ Set.Icc (0 : ℝ) 1 := by rw [tankSHi_def]; constructor <;> norm_num
    have hTm : tankTHi ∈ Set.Icc (0 : ℝ) 1 := by rw [tankTHi_def]; constructor <;> norm_num
    have hS1m : tankS1Hi ∈ Set.Icc (0 : ℝ) 1 := by rw [tankS1Hi_def]; constructor <;> norm_num
    rw [tankE1_def, faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def,
      faultTreeE5_def]
    have he5_eq : corrOr (-1) (qR (1 - t)) (qK (1 - t)) = min (qR (1 - t) + qK (1 - t)) 1 :=
      (corrOr_bounds_and_extremes hrm hk1m (-1)).2.2.1
    have he5_mem : min (qR (1 - t) + qK (1 - t)) 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (add_nonneg hrm.1 hk1m.1) zero_le_one, min_le_right _ 1⟩
    have he4_eq : corrOr (-1) (min (qR (1 - t) + qK (1 - t)) 1) tankS1Hi =
        min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1 :=
      (corrOr_bounds_and_extremes he5_mem hS1m (-1)).2.2.1
    have he4_mem : min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1 ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min (add_nonneg he5_mem.1 hS1m.1) zero_le_one, min_le_right _ 1⟩
    have he3_eq : corrAnd 1 (min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1) tankSHi =
        min (min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1) tankSHi := by
      rw [corrAnd_one he4_mem hSm, frechetM_def]
    have he3_mem : min (min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1) tankSHi ∈
        Set.Icc (0 : ℝ) 1 := ⟨le_min he4_mem.1 hSm.1, (min_le_right _ _).trans hSm.2⟩
    have he2_eq : corrOr (-1) (qK t)
        (min (min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1) tankSHi) =
        min (qK t + min (min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1) tankSHi) 1 :=
      (corrOr_bounds_and_extremes hk2m he3_mem (-1)).2.2.1
    have he2_mem : min (qK t +
        min (min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1) tankSHi) 1 ∈
        Set.Icc (0 : ℝ) 1 := ⟨le_min (add_nonneg hk2m.1 he3_mem.1) zero_le_one, min_le_right _ 1⟩
    have he1_eq : corrOr (-1)
        (min (qK t + min (min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1) tankSHi) 1)
        tankTHi =
        min (min (qK t + min (min (min (qR (1 - t) + qK (1 - t)) 1 + tankS1Hi) 1) tankSHi) 1 +
          tankTHi) 1 := (corrOr_bounds_and_extremes he2_mem hTm (-1)).2.2.1
    rw [he5_eq, he4_eq, he3_eq, he2_eq, he1_eq]
    rw [tankSHi_def, tankTHi_def, tankS1Hi_def] at *
    by_cases ht_hi : (89 / 100 : ℝ) ≤ t
    · have hqK_gt : (6 / 100000 : ℝ) < qK t := by
        by_contra hle
        rw [not_lt] at hle
        have h1 := (unitQuantile_le_iff hb3.2.1 ht.2.le
          (⟨by norm_num, by norm_num⟩ : (6 / 100000 : ℝ) ∈ Set.Icc 0 1)).mp hle
        linarith
      have hge : (35 / 1000000 : ℝ) ≤
          min (min (min (qR (1 - t) + qK (1 - t)) 1 + 35 / 1000000) 1) (15 / 100000) := by
        refine le_min (le_min ?_ (by norm_num)) (by norm_num)
        have hnn := he5_mem.1
        linarith
      have hlt_min : (95 / 1000000 : ℝ) <
          min (qK t + min (min (min (qR (1 - t) + qK (1 - t)) 1 + 35 / 1000000) 1)
            (15 / 100000)) 1 :=
        lt_min (by linarith) (by norm_num)
      exact lt_min (by linarith) (by norm_num)
    · have ht_lo : (11 / 100 : ℝ) < 1 - t := by linarith
      have hqR_gt : (44 / 1000000 : ℝ) < qR (1 - t) := by
        by_contra hle
        rw [not_lt] at hle
        have h1 := (unitQuantile_le_iff hb1.2.1 (by linarith [ht.1])
          (⟨by norm_num, by norm_num⟩ : (44 / 1000000 : ℝ) ∈ Set.Icc 0 1)).mp hle
        linarith
      have hqK1_gt : (16 / 1000000 : ℝ) < qK (1 - t) := by
        by_contra hle
        rw [not_lt] at hle
        have h1 := (unitQuantile_le_iff hb3.2.1 (by linarith [ht.1])
          (⟨by norm_num, by norm_num⟩ : (16 / 1000000 : ℝ) ∈ Set.Icc 0 1)).mp hle
        linarith
      refine lt_min ?_ ?_
      · have hsum_gt : (95 / 1000000 : ℝ) <
            min (min (min (qR (1 - t) + qK (1 - t)) 1 + 35 / 1000000) 1) (15 / 100000) := by
          refine lt_min (lt_min ?_ (by norm_num)) (by norm_num)
          have hlt1 : (60 / 1000000 : ℝ) < min (qR (1 - t) + qK (1 - t)) 1 :=
            lt_min (by linarith) (by norm_num)
          linarith
        have hge2 : (95 / 1000000 : ℝ) <
            min (qK t + min (min (min (qR (1 - t) + qK (1 - t)) 1 + 35 / 1000000) 1)
              (15 / 100000)) 1 :=
          lt_min (by linarith [hk2m.1]) (by norm_num)
        linarith
      · norm_num
  rw [measureReal_congr hae_empty, measureReal_empty]

/-- Analytic upper bound on `faultTreeE1` in a mixed-dependence box `r, k₁ ≤ u`. -/
theorem mixed_upper_eval_le {u k : ℝ} {r2 : ℚ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1 / 500) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hr20 : 0 ≤ (r2 : ℝ))
    (hrad : (u + tankS1Hi) * (1 - (u + tankS1Hi)) * tankSHi * (1 - tankSHi) ≤ (r2 : ℝ) ^ 2)
    {t s s₁ r k₁ : ℝ} (ht : t ∈ Set.Icc tankTLo tankTHi) (hs : s ∈ Set.Icc tankSLo tankSHi)
    (hs₁ : s₁ ∈ Set.Icc tankS1Lo tankS1Hi) (hr0 : 0 ≤ r) (hru : r ≤ u)
    (hk₁0 : 0 ≤ k₁) (hk₁u : k₁ ≤ u)
    {ρ₂ ρ₄ : ℝ} (hρ₂ : ρ₂ ∈ Set.Icc (-1 : ℝ) 1) (hρ₄ : ρ₄ ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5)) :
    faultTreeE1 0 ρ₂ (3 / 20) ρ₄ 1 t k s r k₁ s₁ ≤
      k + (u + tankS1Hi) * tankSHi + (3 / 20) * (r2 : ℝ) + tankTHi := by
  have hT_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [tankTLo_def] at ht; linarith [ht.1],
    by rw [tankTHi_def] at ht; linarith [ht.2]⟩
  have hTHi_mem : tankTHi ∈ Set.Icc (0 : ℝ) 1 := by rw [tankTHi_def]; constructor <;> norm_num
  have hk_mem : k ∈ Set.Icc (0 : ℝ) 1 := ⟨hk0, hk1⟩
  have hS_mem : s ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [tankSLo_def] at hs; linarith [hs.1],
    by rw [tankSHi_def] at hs; linarith [hs.2]⟩
  have hSHi_mem : tankSHi ∈ Set.Icc (0 : ℝ) 1 := by rw [tankSHi_def]; constructor <;> norm_num
  have hr_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0, hru.trans (hu.trans (by norm_num))⟩
  have hk₁_mem : k₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨hk₁0, hk₁u.trans (hu.trans (by norm_num))⟩
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0, hu.trans (by norm_num)⟩
  have hS1_mem : s₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨by rw [tankS1Lo_def] at hs₁; linarith [hs₁.1],
    by rw [tankS1Hi_def] at hs₁; linarith [hs₁.2]⟩
  have hS1Hi_mem : tankS1Hi ∈ Set.Icc (0 : ℝ) 1 := by rw [tankS1Hi_def]; constructor <;> norm_num
  have hmono : faultTreeE1 0 ρ₂ (3 / 20) ρ₄ 1 t k s r k₁ s₁ ≤
      faultTreeE1 0 (-1) (3 / 20) (-1 / 5) 1 tankTHi k tankSHi u u tankS1Hi :=
    faultTreeE1_mono_anti le_rfl hρ₂.1 le_rfl hρ₄.1 le_rfl
      hT_mem hTHi_mem ht.2 hk_mem hk_mem le_rfl hS_mem hSHi_mem hs.2
      hr_mem hu_mem hru hk₁_mem hu_mem hk₁u hS1_mem hS1Hi_mem hs₁.2
  refine hmono.trans ?_
  rw [faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def, faultTreeE5_def]
  have he5 : corrOr 1 u u = u := by
    rw [(corrOr_bounds_and_extremes hu_mem hu_mem 1).2.2.2.2, max_self]
  have he4_ub : corrOr (-1 / 5) u tankS1Hi ≤ u + tankS1Hi :=
    (corrOr_bounds_and_extremes hu_mem hS1Hi_mem (-1 / 5)).1.2.trans (min_le_left _ 1)
  have he4_mem : corrOr (-1 / 5) u tankS1Hi ∈ Set.Icc (0 : ℝ) 1 :=
    (corrOr_bounds_and_extremes hu_mem hS1Hi_mem (-1 / 5)).2.1
  have he4_le_half : u + tankS1Hi ≤ 1 / 2 := by rw [tankS1Hi_def]; linarith
  have he4_sq : corrOr (-1 / 5) u tankS1Hi * (1 - corrOr (-1 / 5) u tankS1Hi) ≤
      (u + tankS1Hi) * (1 - (u + tankS1Hi)) := by
    have hd : (u + tankS1Hi) * (1 - (u + tankS1Hi)) -
        corrOr (-1 / 5) u tankS1Hi * (1 - corrOr (-1 / 5) u tankS1Hi) =
        (u + tankS1Hi - corrOr (-1 / 5) u tankS1Hi) *
          (1 - (u + tankS1Hi) - corrOr (-1 / 5) u tankS1Hi) := by ring
    have hnn : 0 ≤ (u + tankS1Hi - corrOr (-1 / 5) u tankS1Hi) *
        (1 - (u + tankS1Hi) - corrOr (-1 / 5) u tankS1Hi) :=
      mul_nonneg (sub_nonneg.mpr he4_ub) (by linarith)
    linarith
  have hsqrt : √(corrOr (-1 / 5) u tankS1Hi * (1 - corrOr (-1 / 5) u tankS1Hi) *
      tankSHi * (1 - tankSHi)) ≤ (r2 : ℝ) := by
    refine Real.sqrt_le_iff.mpr ⟨hr20, ?_⟩
    have hs_nn : 0 ≤ tankSHi * (1 - tankSHi) := mul_nonneg hSHi_mem.1 (sub_nonneg.mpr hSHi_mem.2)
    calc corrOr (-1 / 5) u tankS1Hi * (1 - corrOr (-1 / 5) u tankS1Hi) * tankSHi * (1 - tankSHi)
        = (corrOr (-1 / 5) u tankS1Hi * (1 - corrOr (-1 / 5) u tankS1Hi)) *
            (tankSHi * (1 - tankSHi)) := by ring
      _ ≤ ((u + tankS1Hi) * (1 - (u + tankS1Hi))) * (tankSHi * (1 - tankSHi)) :=
          mul_le_mul_of_nonneg_right he4_sq hs_nn
      _ = (u + tankS1Hi) * (1 - (u + tankS1Hi)) * tankSHi * (1 - tankSHi) := by ring
      _ ≤ (r2 : ℝ) ^ 2 := hrad
  have he3_ub : corrAnd (3 / 20) (corrOr (-1 / 5) u tankS1Hi) tankSHi ≤
      (u + tankS1Hi) * tankSHi + (3 / 20) * (r2 : ℝ) := by
    rw [corrAnd_def]
    refine max_le ?_ ((min_le_right _ _).trans ?_)
    · rw [frechetW_def]
      have hnn : 0 ≤ (u + tankS1Hi) * tankSHi + (3 / 20) * (r2 : ℝ) := by
        have hpos : 0 ≤ u + tankS1Hi := add_nonneg hu0 hS1Hi_mem.1
        have hs0 : 0 ≤ tankSHi := hSHi_mem.1
        positivity
      refine max_le ?_ hnn
      rw [tankS1Hi_def] at he4_ub
      rw [tankS1Hi_def, tankSHi_def] at hnn ⊢
      linarith [he4_ub, hnn]
    · rw [lucasModel_def]
      have hm1 : corrOr (-1 / 5) u tankS1Hi * tankSHi ≤ (u + tankS1Hi) * tankSHi :=
        mul_le_mul_of_nonneg_right he4_ub hSHi_mem.1
      linarith
  have he3_mem := corrAnd_mem_Icc (3 / 20) he4_mem hSHi_mem
  have he2_ub : corrOr (-1) k (corrAnd (3 / 20) (corrOr (-1 / 5) u tankS1Hi) tankSHi) ≤
      k + (u + tankS1Hi) * tankSHi + (3 / 20) * (r2 : ℝ) :=
    ((corrOr_bounds_and_extremes hk_mem he3_mem (-1)).1.2.trans (min_le_left _ 1)).trans
      (by linarith)
  have he2_mem : corrOr (-1) k (corrAnd (3 / 20) (corrOr (-1 / 5) u tankS1Hi) tankSHi) ∈
      Set.Icc (0 : ℝ) 1 := (corrOr_bounds_and_extremes hk_mem he3_mem (-1)).2.1
  have he1_ub : corrOr 0 (corrOr (-1) k (corrAnd (3 / 20) (corrOr (-1 / 5) u tankS1Hi) tankSHi))
      tankTHi ≤ corrOr (-1) k (corrAnd (3 / 20) (corrOr (-1 / 5) u tankS1Hi) tankSHi) +
      tankTHi := by
    rw [corrOr_eq_add_sub_corrAnd 0 he2_mem hTHi_mem, corrAnd_zero he2_mem hTHi_mem]
    nlinarith [he2_mem.1, hTHi_mem.1]
  rw [he5]
  linarith

end

end Papers.arxiv_2207_10583
