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

public import Papers.arxiv_2207_10583.UnknownDependence

import Mathlib.Tactic

/-!
# Pressure Tank Fault Tree and Interval Scenario (Section 5.1, Figure 4, Tables 3–5)

Formalizes Section 5 (Figure 4, Tables 3–5, and Section 5.1) of Miralles-Dolz, Gray, Patelli, and
Ferson (arXiv:2207.10583):
* Fault tree events `E₅` through `E₁` (`faultTreeE5`–`faultTreeE1`), unit-interval closure,
  monotonicity/antitonicity (`faultTreeE1_mono_anti`), and lower dominance by `K₂`.
* Component failure rate specifications (Table 3) and correlation assignments (Table 4).
* Interval scenario verification (Section 5.1, Table 5): Independence (`indepInterval_table5`),
  Mixed Dependence (`mixedInterval_table5`), Unknown Dependence (`unknownInterval_table5`), and
  strict interval nesting `Indep ⊂ Mixed ⊂ Unknown`.
-/

public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2207_10583

/-! ### 1. Fault Tree Topology (Figure 4) -/

/-- `E₅ = R ∨_{ρ₅} K₁` (Figure 4, Section 5). -/
def faultTreeE5 (ρ₅ r k₁ : ℝ) : ℝ := corrOr ρ₅ r k₁

/-- `E₄ = E₅ ∨_{ρ₄} S₁` (Figure 4, Section 5). -/
def faultTreeE4 (ρ₄ ρ₅ r k₁ s₁ : ℝ) : ℝ := corrOr ρ₄ (faultTreeE5 ρ₅ r k₁) s₁

/-- `E₃ = E₄ ∧_{ρ₃} S` (Figure 4, Section 5). -/
def faultTreeE3 (ρ₃ ρ₄ ρ₅ s r k₁ s₁ : ℝ) : ℝ := corrAnd ρ₃ (faultTreeE4 ρ₄ ρ₅ r k₁ s₁) s

/-- `E₂ = K₂ ∨_{ρ₂} E₃` (Figure 4, Section 5). -/
def faultTreeE2 (ρ₂ ρ₃ ρ₄ ρ₅ k₂ s r k₁ s₁ : ℝ) : ℝ :=
  corrOr ρ₂ k₂ (faultTreeE3 ρ₃ ρ₄ ρ₅ s r k₁ s₁)

/-- Top system failure event `E₁ = E₂ ∨_{ρ₁} T` (Figure 4, Section 5). -/
def faultTreeE1 (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ : ℝ) : ℝ :=
  corrOr ρ₁ (faultTreeE2 ρ₂ ρ₃ ρ₄ ρ₅ k₂ s r k₁ s₁) t

theorem faultTreeE5_def (ρ₅ r k₁ : ℝ) : faultTreeE5 ρ₅ r k₁ = corrOr ρ₅ r k₁ := by rfl

theorem faultTreeE4_def (ρ₄ ρ₅ r k₁ s₁ : ℝ) :
    faultTreeE4 ρ₄ ρ₅ r k₁ s₁ = corrOr ρ₄ (faultTreeE5 ρ₅ r k₁) s₁ := by rfl

theorem faultTreeE3_def (ρ₃ ρ₄ ρ₅ s r k₁ s₁ : ℝ) :
    faultTreeE3 ρ₃ ρ₄ ρ₅ s r k₁ s₁ = corrAnd ρ₃ (faultTreeE4 ρ₄ ρ₅ r k₁ s₁) s := by rfl

theorem faultTreeE2_def (ρ₂ ρ₃ ρ₄ ρ₅ k₂ s r k₁ s₁ : ℝ) :
    faultTreeE2 ρ₂ ρ₃ ρ₄ ρ₅ k₂ s r k₁ s₁ = corrOr ρ₂ k₂ (faultTreeE3 ρ₃ ρ₄ ρ₅ s r k₁ s₁) := by
  rfl

theorem faultTreeE1_def (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ : ℝ) :
    faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ =
      corrOr ρ₁ (faultTreeE2 ρ₂ ρ₃ ρ₄ ρ₅ k₂ s r k₁ s₁) t := by rfl

private lemma corrOr_mem_Icc' {ρ u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) : corrOr ρ u v ∈ Set.Icc (0 : ℝ) 1 :=
  (corrOr_bounds_and_extremes hu hv ρ).2.1

/-- Fault-tree gate `E₅` preserves `[0, 1]`. -/
theorem faultTreeE5_mem_Icc (ρ₅ : ℝ) {r k₁ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hk₁ : k₁ ∈ Set.Icc (0 : ℝ) 1) : faultTreeE5 ρ₅ r k₁ ∈ Set.Icc (0 : ℝ) 1 :=
  corrOr_mem_Icc' hr hk₁

/-- Fault-tree gate `E₄` preserves `[0, 1]`. -/
theorem faultTreeE4_mem_Icc (ρ₄ ρ₅ : ℝ) {r k₁ s₁ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hk₁ : k₁ ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) :
    faultTreeE4 ρ₄ ρ₅ r k₁ s₁ ∈ Set.Icc (0 : ℝ) 1 :=
  corrOr_mem_Icc' (faultTreeE5_mem_Icc ρ₅ hr hk₁) hs₁

/-- Fault-tree gate `E₃` preserves `[0, 1]`. -/
theorem faultTreeE3_mem_Icc (ρ₃ ρ₄ ρ₅ : ℝ) {s r k₁ s₁ : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hk₁ : k₁ ∈ Set.Icc (0 : ℝ) 1)
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) :
    faultTreeE3 ρ₃ ρ₄ ρ₅ s r k₁ s₁ ∈ Set.Icc (0 : ℝ) 1 :=
  corrAnd_mem_Icc ρ₃ (faultTreeE4_mem_Icc ρ₄ ρ₅ hr hk₁ hs₁) hs

/-- Fault-tree gate `E₂` preserves `[0, 1]`. -/
theorem faultTreeE2_mem_Icc (ρ₂ ρ₃ ρ₄ ρ₅ : ℝ) {k₂ s r k₁ s₁ : ℝ}
    (hk₂ : k₂ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hk₁ : k₁ ∈ Set.Icc (0 : ℝ) 1)
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) :
    faultTreeE2 ρ₂ ρ₃ ρ₄ ρ₅ k₂ s r k₁ s₁ ∈ Set.Icc (0 : ℝ) 1 :=
  corrOr_mem_Icc' hk₂ (faultTreeE3_mem_Icc ρ₃ ρ₄ ρ₅ hs hr hk₁ hs₁)

/-- Top fault-tree event `E₁` preserves `[0, 1]`. -/
theorem faultTreeE1_mem_Icc (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ) {t k₂ s r k₁ s₁ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hk₂ : k₂ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hk₁ : k₁ ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) :
    faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ ∈ Set.Icc (0 : ℝ) 1 :=
  corrOr_mem_Icc' (faultTreeE2_mem_Icc ρ₂ ρ₃ ρ₄ ρ₅ hk₂ hs hr hk₁ hs₁) ht

/-- Monotonicity of `faultTreeE1` in all six component probabilities and `ρ₃`, and antitonicity
in the four disjunction correlations `ρ₁, ρ₂, ρ₄, ρ₅`. -/
theorem faultTreeE1_mono_anti {ρ₁ ρ₁' ρ₂ ρ₂' ρ₃ ρ₃' ρ₄ ρ₄' ρ₅ ρ₅' : ℝ}
    (hρ₁ : ρ₁ ≤ ρ₁') (hρ₂ : ρ₂ ≤ ρ₂') (hρ₃ : ρ₃ ≤ ρ₃') (hρ₄ : ρ₄ ≤ ρ₄') (hρ₅ : ρ₅ ≤ ρ₅')
    {t t' k₂ k₂' s s' r r' k₁ k₁' s₁ s₁' : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht' : t' ∈ Set.Icc (0 : ℝ) 1) (htt' : t ≤ t')
    (hk₂ : k₂ ∈ Set.Icc (0 : ℝ) 1) (hk₂' : k₂' ∈ Set.Icc (0 : ℝ) 1) (hk₂k₂' : k₂ ≤ k₂')
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hs' : s' ∈ Set.Icc (0 : ℝ) 1) (hss' : s ≤ s')
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hr' : r' ∈ Set.Icc (0 : ℝ) 1) (hrr' : r ≤ r')
    (hk₁ : k₁ ∈ Set.Icc (0 : ℝ) 1) (hk₁' : k₁' ∈ Set.Icc (0 : ℝ) 1) (hk₁k₁' : k₁ ≤ k₁')
    (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (hs₁' : s₁' ∈ Set.Icc (0 : ℝ) 1) (hs₁s₁' : s₁ ≤ s₁') :
    faultTreeE1 ρ₁' ρ₂' ρ₃ ρ₄' ρ₅' t k₂ s r k₁ s₁ ≤
      faultTreeE1 ρ₁ ρ₂ ρ₃' ρ₄ ρ₅ t' k₂' s' r' k₁' s₁' := by
  have he5 : faultTreeE5 ρ₅' r k₁ ≤ faultTreeE5 ρ₅ r' k₁' :=
    corrOr_mono_anti hρ₅ hr hr' hrr' hk₁ hk₁' hk₁k₁'
  have he4 : faultTreeE4 ρ₄' ρ₅' r k₁ s₁ ≤ faultTreeE4 ρ₄ ρ₅ r' k₁' s₁' :=
    corrOr_mono_anti hρ₄ (faultTreeE5_mem_Icc ρ₅' hr hk₁)
      (faultTreeE5_mem_Icc ρ₅ hr' hk₁') he5 hs₁ hs₁' hs₁s₁'
  have he3 : faultTreeE3 ρ₃ ρ₄' ρ₅' s r k₁ s₁ ≤ faultTreeE3 ρ₃' ρ₄ ρ₅ s' r' k₁' s₁' :=
    corrAnd_mono_all hρ₃ (faultTreeE4_mem_Icc ρ₄' ρ₅' hr hk₁ hs₁)
      (faultTreeE4_mem_Icc ρ₄ ρ₅ hr' hk₁' hs₁') he4 hs hs' hss'
  have he2 : faultTreeE2 ρ₂' ρ₃ ρ₄' ρ₅' k₂ s r k₁ s₁ ≤
      faultTreeE2 ρ₂ ρ₃' ρ₄ ρ₅ k₂' s' r' k₁' s₁' :=
    corrOr_mono_anti hρ₂ hk₂ hk₂' hk₂k₂'
      (faultTreeE3_mem_Icc ρ₃ ρ₄' ρ₅' hs hr hk₁ hs₁)
      (faultTreeE3_mem_Icc ρ₃' ρ₄ ρ₅ hs' hr' hk₁' hs₁') he3
  exact corrOr_mono_anti hρ₁
    (faultTreeE2_mem_Icc ρ₂' ρ₃ ρ₄' ρ₅' hk₂ hs hr hk₁ hs₁)
    (faultTreeE2_mem_Icc ρ₂ ρ₃' ρ₄ ρ₅ hk₂' hs' hr' hk₁' hs₁') he2 ht ht' htt'

/-- Component `K₂` failure rate always lower-bounds the top fault-tree probability `E₁`. -/
theorem k₂_le_faultTreeE1 (ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ) {t k₂ s r k₁ s₁ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hk₂ : k₂ ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hk₁ : k₁ ∈ Set.Icc (0 : ℝ) 1) (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) :
    k₂ ≤ faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ := by
  have he3 := faultTreeE3_mem_Icc ρ₃ ρ₄ ρ₅ hs hr hk₁ hs₁
  have he2_ge : k₂ ≤ faultTreeE2 ρ₂ ρ₃ ρ₄ ρ₅ k₂ s r k₁ s₁ :=
    (le_max_left k₂ _).trans (corrOr_bounds_and_extremes hk₂ he3 ρ₂).1.1
  have he2 := faultTreeE2_mem_Icc ρ₂ ρ₃ ρ₄ ρ₅ hk₂ hs hr hk₁ hs₁
  have he1_ge : faultTreeE2 ρ₂ ρ₃ ρ₄ ρ₅ k₂ s r k₁ s₁ ≤
      faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ :=
    (le_max_left _ t).trans (corrOr_bounds_and_extremes he2 ht ρ₁).1.1
  exact he2_ge.trans he1_ge

/-! ### 2. Table 3 Specifications and Interval Scenario (Section 5.1, Table 5) -/

/-- Lower Table 3 failure probability for tank component `T`. -/
def tankTLo : ℝ := 45 / 10000000
/-- Upper Table 3 failure probability for tank component `T`. -/
def tankTHi : ℝ := 55 / 10000000
/-- Lower Table 3 failure probability for tank component `K₂`. -/
def tankK2Lo : ℝ := 25 / 1000000
/-- Upper Table 3 failure probability for tank component `K₂`. -/
def tankK2Hi : ℝ := 35 / 1000000
/-- Lower Table 3 failure probability for tank component `S`. -/
def tankSLo : ℝ := 5 / 100000
/-- Upper Table 3 failure probability for tank component `S`. -/
def tankSHi : ℝ := 15 / 100000
/-- Lower Table 3 failure probability for tank component `K₁`. -/
def tankK1Lo : ℝ := 25 / 1000000
/-- Upper Table 3 failure probability for tank component `K₁`. -/
def tankK1Hi : ℝ := 35 / 1000000
/-- Lower Table 3 failure probability for tank component `R`. -/
def tankRLo : ℝ := 5 / 100000
/-- Upper Table 3 failure probability for tank component `R`. -/
def tankRHi : ℝ := 15 / 100000
/-- Lower Table 3 failure probability for tank component `S₁`. -/
def tankS1Lo : ℝ := 25 / 1000000
/-- Upper Table 3 failure probability for tank component `S₁`. -/
def tankS1Hi : ℝ := 35 / 1000000

theorem tankTLo_def : tankTLo = 45 / 10000000 := by rfl
theorem tankTHi_def : tankTHi = 55 / 10000000 := by rfl
theorem tankK2Lo_def : tankK2Lo = 25 / 1000000 := by rfl
theorem tankK2Hi_def : tankK2Hi = 35 / 1000000 := by rfl
theorem tankSLo_def : tankSLo = 5 / 100000 := by rfl
theorem tankSHi_def : tankSHi = 15 / 100000 := by rfl
theorem tankK1Lo_def : tankK1Lo = 25 / 1000000 := by rfl
theorem tankK1Hi_def : tankK1Hi = 35 / 1000000 := by rfl
theorem tankRLo_def : tankRLo = 5 / 100000 := by rfl
theorem tankRHi_def : tankRHi = 15 / 100000 := by rfl
theorem tankS1Lo_def : tankS1Lo = 25 / 1000000 := by rfl
theorem tankS1Hi_def : tankS1Hi = 35 / 1000000 := by rfl

/-- Membership in the Table 3 interval component failure rate specifications. -/
def IsTankIntervalInputs (t k₂ s r k₁ s₁ : ℝ) : Prop :=
  t ∈ Set.Icc tankTLo tankTHi ∧ k₂ ∈ Set.Icc tankK2Lo tankK2Hi ∧
  s ∈ Set.Icc tankSLo tankSHi ∧ r ∈ Set.Icc tankRLo tankRHi ∧
  k₁ ∈ Set.Icc tankK1Lo tankK1Hi ∧ s₁ ∈ Set.Icc tankS1Lo tankS1Hi

theorem isTankIntervalInputs_def (t k₂ s r k₁ s₁ : ℝ) :
    IsTankIntervalInputs t k₂ s r k₁ s₁ ↔
      t ∈ Set.Icc tankTLo tankTHi ∧ k₂ ∈ Set.Icc tankK2Lo tankK2Hi ∧
      s ∈ Set.Icc tankSLo tankSHi ∧ r ∈ Set.Icc tankRLo tankRHi ∧
      k₁ ∈ Set.Icc tankK1Lo tankK1Hi ∧ s₁ ∈ Set.Icc tankS1Lo tankS1Hi := by rfl

private lemma tankTLo_mem : tankTLo ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankTLo_def]; constructor <;> norm_num
private lemma tankTHi_mem : tankTHi ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankTHi_def]; constructor <;> norm_num
private lemma tankK2Lo_mem : tankK2Lo ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankK2Lo_def]; constructor <;> norm_num
private lemma tankK2Hi_mem : tankK2Hi ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankK2Hi_def]; constructor <;> norm_num
private lemma tankSLo_mem : tankSLo ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankSLo_def]; constructor <;> norm_num
private lemma tankSHi_mem : tankSHi ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankSHi_def]; constructor <;> norm_num
private lemma tankK1Lo_mem : tankK1Lo ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankK1Lo_def]; constructor <;> norm_num
private lemma tankK1Hi_mem : tankK1Hi ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankK1Hi_def]; constructor <;> norm_num
private lemma tankRLo_mem : tankRLo ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankRLo_def]; constructor <;> norm_num
private lemma tankRHi_mem : tankRHi ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankRHi_def]; constructor <;> norm_num
private lemma tankS1Lo_mem : tankS1Lo ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankS1Lo_def]; constructor <;> norm_num
private lemma tankS1Hi_mem : tankS1Hi ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tankS1Hi_def]; constructor <;> norm_num

private lemma tankInputs_mem_Icc {t k₂ s r k₁ s₁ : ℝ}
    (h : IsTankIntervalInputs t k₂ s r k₁ s₁) :
    t ∈ Set.Icc (0 : ℝ) 1 ∧ k₂ ∈ Set.Icc (0 : ℝ) 1 ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
    r ∈ Set.Icc (0 : ℝ) 1 ∧ k₁ ∈ Set.Icc (0 : ℝ) 1 ∧ s₁ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [isTankIntervalInputs_def] at h
  exact ⟨⟨tankTLo_mem.1.trans h.1.1, h.1.2.trans tankTHi_mem.2⟩,
    ⟨tankK2Lo_mem.1.trans h.2.1.1, h.2.1.2.trans tankK2Hi_mem.2⟩,
    ⟨tankSLo_mem.1.trans h.2.2.1.1, h.2.2.1.2.trans tankSHi_mem.2⟩,
    ⟨tankRLo_mem.1.trans h.2.2.2.1.1, h.2.2.2.1.2.trans tankRHi_mem.2⟩,
    ⟨tankK1Lo_mem.1.trans h.2.2.2.2.1.1, h.2.2.2.2.1.2.trans tankK1Hi_mem.2⟩,
    ⟨tankS1Lo_mem.1.trans h.2.2.2.2.2.1, h.2.2.2.2.2.2.trans tankS1Hi_mem.2⟩⟩

private lemma tankLo_inputs :
    IsTankIntervalInputs tankTLo tankK2Lo tankSLo tankRLo tankK1Lo tankS1Lo :=
  ⟨⟨le_rfl, by norm_num [tankTLo_def, tankTHi_def]⟩,
   ⟨le_rfl, by norm_num [tankK2Lo_def, tankK2Hi_def]⟩,
   ⟨le_rfl, by norm_num [tankSLo_def, tankSHi_def]⟩,
   ⟨le_rfl, by norm_num [tankRLo_def, tankRHi_def]⟩,
   ⟨le_rfl, by norm_num [tankK1Lo_def, tankK1Hi_def]⟩,
   ⟨le_rfl, by norm_num [tankS1Lo_def, tankS1Hi_def]⟩⟩

private lemma tankHi_inputs :
    IsTankIntervalInputs tankTHi tankK2Hi tankSHi tankRHi tankK1Hi tankS1Hi :=
  ⟨⟨by norm_num [tankTLo_def, tankTHi_def], le_rfl⟩,
   ⟨by norm_num [tankK2Lo_def, tankK2Hi_def], le_rfl⟩,
   ⟨by norm_num [tankSLo_def, tankSHi_def], le_rfl⟩,
   ⟨by norm_num [tankRLo_def, tankRHi_def], le_rfl⟩,
   ⟨by norm_num [tankK1Lo_def, tankK1Hi_def], le_rfl⟩,
   ⟨by norm_num [tankS1Lo_def, tankS1Hi_def], le_rfl⟩⟩

/-- Lower endpoint of the Table 5 Independence interval failure probability. -/
def indepIntervalLo : ℝ :=
  faultTreeE1 0 0 0 0 0 tankTLo tankK2Lo tankSLo tankRLo tankK1Lo tankS1Lo
/-- Upper endpoint of the Table 5 Independence interval failure probability. -/
def indepIntervalHi : ℝ :=
  faultTreeE1 0 0 0 0 0 tankTHi tankK2Hi tankSHi tankRHi tankK1Hi tankS1Hi
/-- Lower endpoint of the Table 5 Mixed-dependence interval failure probability. -/
def mixedIntervalLo : ℝ :=
  faultTreeE1 0 1 (3 / 20) (1 / 5) 1 tankTLo tankK2Lo tankSLo tankRLo tankK1Lo tankS1Lo
/-- Upper endpoint of the Table 5 Mixed-dependence interval failure probability. -/
def mixedIntervalHi : ℝ :=
  faultTreeE1 0 (-1) (3 / 20) (-1 / 5) 1 tankTHi tankK2Hi tankSHi tankRHi tankK1Hi tankS1Hi
/-- Lower endpoint of the Table 5 Unknown-dependence interval failure probability. -/
def unknownIntervalLo : ℝ :=
  faultTreeE1 1 1 (-1) 1 1 tankTLo tankK2Lo tankSLo tankRLo tankK1Lo tankS1Lo
/-- Upper endpoint of the Table 5 Unknown-dependence interval failure probability. -/
def unknownIntervalHi : ℝ :=
  faultTreeE1 (-1) (-1) 1 (-1) (-1) tankTHi tankK2Hi tankSHi tankRHi tankK1Hi tankS1Hi

theorem indepIntervalLo_def : indepIntervalLo =
    faultTreeE1 0 0 0 0 0 tankTLo tankK2Lo tankSLo tankRLo tankK1Lo tankS1Lo := by rfl
theorem indepIntervalHi_def : indepIntervalHi =
    faultTreeE1 0 0 0 0 0 tankTHi tankK2Hi tankSHi tankRHi tankK1Hi tankS1Hi := by rfl
theorem mixedIntervalLo_def : mixedIntervalLo =
    faultTreeE1 0 1 (3 / 20) (1 / 5) 1 tankTLo tankK2Lo tankSLo tankRLo tankK1Lo tankS1Lo := by rfl
theorem mixedIntervalHi_def : mixedIntervalHi =
    faultTreeE1 0 (-1) (3 / 20) (-1 / 5) 1 tankTHi tankK2Hi tankSHi tankRHi tankK1Hi tankS1Hi := by
  rfl
theorem unknownIntervalLo_def : unknownIntervalLo =
    faultTreeE1 1 1 (-1) 1 1 tankTLo tankK2Lo tankSLo tankRLo tankK1Lo tankS1Lo := by rfl
theorem unknownIntervalHi_def : unknownIntervalHi =
    faultTreeE1 (-1) (-1) 1 (-1) (-1) tankTHi tankK2Hi tankSHi tankRHi tankK1Hi tankS1Hi := by
  rfl

private lemma corrOr_zero {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    corrOr 0 u v = u + v - u * v := by
  rw [corrOr_eq_add_sub_corrAnd 0 hu hv, corrAnd_zero hu hv]

/-- **Interval Scenario: Independence (Table 5)** (`samplepaper.tex:466-482`):
exact interval bounds `[2.95048872e-5, 4.05328044e-5]` lying in `[2.950e-5, 2.9505e-5)` and
`[4.053e-5, 4.0533e-5)`, attained at the endpoints. -/
theorem indepInterval_table5 :
    (∀ ⦃t k₂ s r k₁ s₁ : ℝ⦄, IsTankIntervalInputs t k₂ s r k₁ s₁ →
      faultTreeE1 0 0 0 0 0 t k₂ s r k₁ s₁ ∈ Set.Icc indepIntervalLo indepIntervalHi) ∧
    (∃ t k₂ s r k₁ s₁ : ℝ, IsTankIntervalInputs t k₂ s r k₁ s₁ ∧
      faultTreeE1 0 0 0 0 0 t k₂ s r k₁ s₁ = indepIntervalLo) ∧
    (∃ t k₂ s r k₁ s₁ : ℝ, IsTankIntervalInputs t k₂ s r k₁ s₁ ∧
      faultTreeE1 0 0 0 0 0 t k₂ s r k₁ s₁ = indepIntervalHi) ∧
    indepIntervalLo ∈ Set.Ico (2950 / 100000000 : ℝ) (29505 / 1000000000) ∧
    indepIntervalHi ∈ Set.Ico (4053 / 100000000 : ℝ) (40533 / 1000000000) := by
  have hlo_eq : indepIntervalLo =
      (25 / 1000000 + (((5 / 100000 + 25 / 1000000 - (5 / 100000) * (25 / 1000000)) +
        25 / 1000000 - (5 / 100000 + 25 / 1000000 - (5 / 100000) * (25 / 1000000)) *
        (25 / 1000000)) * (5 / 100000)) - (25 / 1000000) * (((5 / 100000 + 25 / 1000000 -
        (5 / 100000) * (25 / 1000000)) + 25 / 1000000 - (5 / 100000 + 25 / 1000000 -
        (5 / 100000) * (25 / 1000000)) * (25 / 1000000)) * (5 / 100000))) +
        45 / 10000000 - (25 / 1000000 + (((5 / 100000 + 25 / 1000000 - (5 / 100000) *
        (25 / 1000000)) + 25 / 1000000 - (5 / 100000 + 25 / 1000000 - (5 / 100000) *
        (25 / 1000000)) * (25 / 1000000)) * (5 / 100000)) - (25 / 1000000) *
        (((5 / 100000 + 25 / 1000000 - (5 / 100000) * (25 / 1000000)) + 25 / 1000000 -
        (5 / 100000 + 25 / 1000000 - (5 / 100000) * (25 / 1000000)) * (25 / 1000000)) *
        (5 / 100000))) * (45 / 10000000) := by
    rw [indepIntervalLo_def, faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def,
      faultTreeE5_def]
    have he5 := faultTreeE5_mem_Icc 0 tankRLo_mem tankK1Lo_mem
    have he4 := faultTreeE4_mem_Icc 0 0 tankRLo_mem tankK1Lo_mem tankS1Lo_mem
    have he3 := faultTreeE3_mem_Icc 0 0 0 tankSLo_mem tankRLo_mem tankK1Lo_mem tankS1Lo_mem
    have he2 := faultTreeE2_mem_Icc 0 0 0 0 tankK2Lo_mem tankSLo_mem tankRLo_mem tankK1Lo_mem
      tankS1Lo_mem
    rw [faultTreeE5_def] at he5
    rw [faultTreeE4_def, faultTreeE5_def] at he4
    rw [faultTreeE3_def, faultTreeE4_def, faultTreeE5_def] at he3
    rw [faultTreeE2_def, faultTreeE3_def, faultTreeE4_def, faultTreeE5_def] at he2
    rw [corrOr_zero he2 tankTLo_mem, corrOr_zero tankK2Lo_mem he3, corrAnd_zero he4 tankSLo_mem,
      corrOr_zero he5 tankS1Lo_mem, corrOr_zero tankRLo_mem tankK1Lo_mem,
      tankTLo_def, tankK2Lo_def, tankSLo_def, tankRLo_def, tankK1Lo_def, tankS1Lo_def]
  have hhi_eq : indepIntervalHi =
      (35 / 1000000 + (((15 / 100000 + 35 / 1000000 - (15 / 100000) * (35 / 1000000)) +
        35 / 1000000 - (15 / 100000 + 35 / 1000000 - (15 / 100000) * (35 / 1000000)) *
        (35 / 1000000)) * (15 / 100000)) - (35 / 1000000) * (((15 / 100000 + 35 / 1000000 -
        (15 / 100000) * (35 / 1000000)) + 35 / 1000000 - (15 / 100000 + 35 / 1000000 -
        (15 / 100000) * (35 / 1000000)) * (35 / 1000000)) * (15 / 100000))) +
        55 / 10000000 - (35 / 1000000 + (((15 / 100000 + 35 / 1000000 - (15 / 100000) *
        (35 / 1000000)) + 35 / 1000000 - (15 / 100000 + 35 / 1000000 - (15 / 100000) *
        (35 / 1000000)) * (35 / 1000000)) * (15 / 100000)) - (35 / 1000000) *
        (((15 / 100000 + 35 / 1000000 - (15 / 100000) * (35 / 1000000)) + 35 / 1000000 -
        (15 / 100000 + 35 / 1000000 - (15 / 100000) * (35 / 1000000)) * (35 / 1000000)) *
        (15 / 100000))) * (55 / 10000000) := by
    rw [indepIntervalHi_def, faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def,
      faultTreeE5_def]
    have he5 := faultTreeE5_mem_Icc 0 tankRHi_mem tankK1Hi_mem
    have he4 := faultTreeE4_mem_Icc 0 0 tankRHi_mem tankK1Hi_mem tankS1Hi_mem
    have he3 := faultTreeE3_mem_Icc 0 0 0 tankSHi_mem tankRHi_mem tankK1Hi_mem tankS1Hi_mem
    have he2 := faultTreeE2_mem_Icc 0 0 0 0 tankK2Hi_mem tankSHi_mem tankRHi_mem tankK1Hi_mem
      tankS1Hi_mem
    rw [faultTreeE5_def] at he5
    rw [faultTreeE4_def, faultTreeE5_def] at he4
    rw [faultTreeE3_def, faultTreeE4_def, faultTreeE5_def] at he3
    rw [faultTreeE2_def, faultTreeE3_def, faultTreeE4_def, faultTreeE5_def] at he2
    rw [corrOr_zero he2 tankTHi_mem, corrOr_zero tankK2Hi_mem he3, corrAnd_zero he4 tankSHi_mem,
      corrOr_zero he5 tankS1Hi_mem, corrOr_zero tankRHi_mem tankK1Hi_mem,
      tankTHi_def, tankK2Hi_def, tankSHi_def, tankRHi_def, tankK1Hi_def, tankS1Hi_def]
  refine ⟨fun t k₂ s r k₁ s₁ h ↦ ?_,
    ⟨tankTLo, tankK2Lo, tankSLo, tankRLo, tankK1Lo, tankS1Lo, tankLo_inputs, rfl⟩,
    ⟨tankTHi, tankK2Hi, tankSHi, tankRHi, tankK1Hi, tankS1Hi, tankHi_inputs, rfl⟩,
    ⟨by rw [hlo_eq]; norm_num, by rw [hlo_eq]; norm_num⟩,
    ⟨by rw [hhi_eq]; norm_num, by rw [hhi_eq]; norm_num⟩⟩
  · have hi := tankInputs_mem_Icc h
    rw [isTankIntervalInputs_def] at h
    exact ⟨faultTreeE1_mono_anti le_rfl le_rfl le_rfl le_rfl le_rfl
        tankTLo_mem hi.1 h.1.1 tankK2Lo_mem hi.2.1 h.2.1.1 tankSLo_mem hi.2.2.1 h.2.2.1.1
        tankRLo_mem hi.2.2.2.1 h.2.2.2.1.1 tankK1Lo_mem hi.2.2.2.2.1 h.2.2.2.2.1.1
        tankS1Lo_mem hi.2.2.2.2.2 h.2.2.2.2.2.1,
      faultTreeE1_mono_anti le_rfl le_rfl le_rfl le_rfl le_rfl
        hi.1 tankTHi_mem h.1.2 hi.2.1 tankK2Hi_mem h.2.1.2 hi.2.2.1 tankSHi_mem h.2.2.1.2
        hi.2.2.2.1 tankRHi_mem h.2.2.2.1.2 hi.2.2.2.2.1 tankK1Hi_mem h.2.2.2.2.1.2
        hi.2.2.2.2.2 tankS1Hi_mem h.2.2.2.2.2.2⟩

/-- **Interval Scenario: Mixed Dependence (Table 5)** (`samplepaper.tex:466-482`):
exact lower bound `294998875 / 10^13 ∈ [2.949e-5, 2.950e-5)` and upper bound
`∈ [6.551e-5, 6.5511e-5)`, attained at the endpoints. -/
theorem mixedInterval_table5 :
    (∀ ⦃ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ : ℝ⦄,
      ρ₁ = 0 → ρ₂ ∈ Set.Icc (-1 : ℝ) 1 → ρ₃ = 3 / 20 → ρ₄ ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5) →
      ρ₅ = 1 → IsTankIntervalInputs t k₂ s r k₁ s₁ →
      faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ ∈ Set.Icc mixedIntervalLo mixedIntervalHi) ∧
    (∃ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ : ℝ,
      ρ₁ = 0 ∧ ρ₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₃ = 3 / 20 ∧ ρ₄ ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5) ∧
      ρ₅ = 1 ∧ IsTankIntervalInputs t k₂ s r k₁ s₁ ∧
      faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ = mixedIntervalLo) ∧
    (∃ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ : ℝ,
      ρ₁ = 0 ∧ ρ₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₃ = 3 / 20 ∧ ρ₄ ∈ Set.Icc (-1 / 5 : ℝ) (1 / 5) ∧
      ρ₅ = 1 ∧ IsTankIntervalInputs t k₂ s r k₁ s₁ ∧
      faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ = mixedIntervalHi) ∧
    mixedIntervalLo = 294998875 / 10000000000000 ∧
    mixedIntervalLo ∈ Set.Ico (2949 / 100000000 : ℝ) (2950 / 100000000) ∧
    mixedIntervalHi ∈ Set.Ico (6551 / 100000000 : ℝ) (65511 / 1000000000) := by
  have hmlo_eq : mixedIntervalLo = 294998875 / 10000000000000 := by
    rw [mixedIntervalLo_def, faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def,
      faultTreeE5_def]
    have he5 : corrOr 1 tankRLo tankK1Lo = tankRLo := by
      rw [(corrOr_bounds_and_extremes tankRLo_mem tankK1Lo_mem 1).2.2.2.2,
        tankRLo_def, tankK1Lo_def]
      norm_num
    have he4_ub : corrOr (1 / 5) tankRLo tankS1Lo ≤ 75 / 1000000 := by
      have hle := (corrOr_bounds_and_extremes tankRLo_mem tankS1Lo_mem (1 / 5)).1.2
      rw [tankRLo_def, tankS1Lo_def] at hle
      exact hle.trans (min_le_left _ 1 |>.trans (by norm_num))
    have he4_mem := corrOr_mem_Icc' tankRLo_mem tankS1Lo_mem (ρ := (1 / 5 : ℝ))
    have hsqrt_le : √((corrOr (1 / 5) tankRLo tankS1Lo) * (1 - corrOr (1 / 5) tankRLo tankS1Lo) *
        tankSLo * (1 - tankSLo)) ≤ 62 / 1000000 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have hA : corrOr (1 / 5) tankRLo tankS1Lo * (1 - corrOr (1 / 5) tankRLo tankS1Lo) ≤
          75 / 1000000 :=
        (mul_le_mul he4_ub (sub_le_self 1 he4_mem.1) (sub_nonneg.mpr he4_mem.2)
          (by norm_num)).trans (by norm_num)
      have hs : tankSLo * (1 - tankSLo) ≤ 5 / 100000 := by rw [tankSLo_def]; norm_num
      have hs0 : 0 ≤ tankSLo * (1 - tankSLo) := by rw [tankSLo_def]; norm_num
      calc corrOr (1 / 5) tankRLo tankS1Lo * (1 - corrOr (1 / 5) tankRLo tankS1Lo) *
            tankSLo * (1 - tankSLo)
          = (corrOr (1 / 5) tankRLo tankS1Lo * (1 - corrOr (1 / 5) tankRLo tankS1Lo)) *
            (tankSLo * (1 - tankSLo)) := by ring
        _ ≤ (75 / 1000000) * (5 / 100000) := mul_le_mul hA hs hs0 (by norm_num)
        _ ≤ (62 / 1000000) ^ 2 := by norm_num
    have he3_le : corrAnd (3 / 20) (corrOr (1 / 5) tankRLo tankS1Lo) tankSLo ≤ tankK2Lo := by
      rw [corrAnd_def]
      refine max_le (by rw [frechetW_def]; refine max_le ?_ (by rw [tankK2Lo_def]; norm_num)
                        have hle1 : corrOr (1 / 5) tankRLo tankS1Lo ≤ 1 := he4_mem.2
                        rw [tankSLo_def, tankK2Lo_def]; linarith) ?_
      refine (min_le_right _ _).trans ?_
      rw [lucasModel_def, tankSLo_def, tankK2Lo_def]
      rw [tankSLo_def] at hsqrt_le
      nlinarith
    have he3_mem := corrAnd_mem_Icc (3 / 20) he4_mem tankSLo_mem
    rw [he5, (corrOr_bounds_and_extremes tankK2Lo_mem he3_mem 1).2.2.2.2, max_eq_left he3_le,
      corrOr_eq_add_sub_corrAnd 0 tankK2Lo_mem tankTLo_mem, corrAnd_zero tankK2Lo_mem tankTLo_mem,
      tankK2Lo_def, tankTLo_def]
    norm_num
  have hmhi_bound : mixedIntervalHi ∈ Set.Ico (6551 / 100000000 : ℝ) (65511 / 1000000000) := by
    rw [mixedIntervalHi_def, faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def,
      faultTreeE5_def]
    have he5 : corrOr 1 tankRHi tankK1Hi = tankRHi := by
      rw [(corrOr_bounds_and_extremes tankRHi_mem tankK1Hi_mem 1).2.2.2.2,
        tankRHi_def, tankK1Hi_def]
      norm_num
    have he4_eq : corrOr (-1 / 5) tankRHi tankS1Hi = 37 / 200000 := by
      rw [corrOr_def, corrAnd_def, tankRHi_def, tankS1Hi_def]
      have hsq : (5 * (15 / 100000 : ℝ) * (35 / 1000000)) ^ 2 ≤
          (1 - 15 / 100000) * (1 - (1 - 15 / 100000)) *
            (1 - 35 / 1000000) * (1 - (1 - 35 / 1000000)) := by norm_num
      have hrt := Real.le_sqrt_of_sq_le hsq
      have hluc : lucasModel (1 - 15 / 100000) (1 - 35 / 1000000) (-1 / 5) ≤
          frechetW (1 - 15 / 100000) (1 - 35 / 1000000) := by
        rw [lucasModel_def, frechetW_def]
        exact le_trans (by linarith) (le_max_left _ 0)
      have hWM : frechetW (1 - 15 / 100000 : ℝ) (1 - 35 / 1000000) ≤
          frechetM (1 - 15 / 100000) (1 - 35 / 1000000) := by
        rw [frechetW_def, frechetM_def]; norm_num
      rw [min_eq_right (hluc.trans hWM), max_eq_left hluc, frechetW_def, max_eq_left (by norm_num)]
      norm_num
    have hsqrt_lo : (166555 / 1000000000 : ℝ) ≤
        √((37 / 200000 : ℝ) * (1 - 37 / 200000) * (15 / 100000) * (1 - 15 / 100000)) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsqrt_hi : √((37 / 200000 : ℝ) * (1 - 37 / 200000) * (15 / 100000) * (1 - 15 / 100000)) ≤
        166556 / 1000000000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have he3_eq : corrAnd (3 / 20) (37 / 200000) tankSHi =
        lucasModel (37 / 200000) tankSHi (3 / 20) := by
      rw [corrAnd_def, min_eq_right, max_eq_right]
      · rw [frechetW_def, lucasModel_def, tankSHi_def]
        exact max_le (by linarith) (by linarith)
      · rw [frechetM_def, lucasModel_def, tankSHi_def]
        exact le_min (by linarith) (by linarith)
    have he3_lo : 25011 / 1000000000 ≤ corrAnd (3 / 20) (37 / 200000) tankSHi := by
      rw [he3_eq, lucasModel_def, tankSHi_def]; linarith
    have he3_hi : corrAnd (3 / 20) (37 / 200000) tankSHi ≤ 500223 / 20000000000 := by
      rw [he3_eq, lucasModel_def, tankSHi_def]; linarith
    have he4_mem : (37 / 200000 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
    have he3_mem := corrAnd_mem_Icc (3 / 20) he4_mem tankSHi_mem
    have he2_eq : corrOr (-1) tankK2Hi (corrAnd (3 / 20) (37 / 200000) tankSHi) =
        tankK2Hi + corrAnd (3 / 20) (37 / 200000) tankSHi := by
      rw [(corrOr_bounds_and_extremes tankK2Hi_mem he3_mem (-1)).2.2.1, min_eq_left]
      rw [tankK2Hi_def]; linarith
    have he2_mem : tankK2Hi + corrAnd (3 / 20) (37 / 200000) tankSHi ∈ Set.Icc 0 1 := by
      rw [← he2_eq]; exact corrOr_mem_Icc' tankK2Hi_mem he3_mem
    rw [he5, he4_eq, he2_eq, corrOr_eq_add_sub_corrAnd 0 he2_mem tankTHi_mem,
      corrAnd_zero he2_mem tankTHi_mem, tankTHi_def, tankK2Hi_def]
    constructor <;> linarith
  refine ⟨fun ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ h1 h2 h3 h4 h5 hinp ↦ ?_,
    ⟨0, 1, 3 / 20, 1 / 5, 1, tankTLo, tankK2Lo, tankSLo, tankRLo, tankK1Lo, tankS1Lo,
      rfl, ⟨by norm_num, le_rfl⟩, rfl, ⟨by norm_num, le_rfl⟩, rfl, tankLo_inputs, rfl⟩,
    ⟨0, -1, 3 / 20, -1 / 5, 1, tankTHi, tankK2Hi, tankSHi, tankRHi, tankK1Hi, tankS1Hi,
      rfl, ⟨le_rfl, by norm_num⟩, rfl, ⟨le_rfl, by norm_num⟩, rfl, tankHi_inputs, rfl⟩,
    hmlo_eq, ⟨by rw [hmlo_eq]; norm_num, by rw [hmlo_eq]; norm_num⟩, hmhi_bound⟩
  · have hi := tankInputs_mem_Icc hinp
    rw [isTankIntervalInputs_def] at hinp
    subst h1 h3 h5
    exact ⟨faultTreeE1_mono_anti le_rfl h2.2 le_rfl h4.2 le_rfl
        tankTLo_mem hi.1 hinp.1.1 tankK2Lo_mem hi.2.1 hinp.2.1.1
        tankSLo_mem hi.2.2.1 hinp.2.2.1.1 tankRLo_mem hi.2.2.2.1 hinp.2.2.2.1.1
        tankK1Lo_mem hi.2.2.2.2.1 hinp.2.2.2.2.1.1 tankS1Lo_mem hi.2.2.2.2.2 hinp.2.2.2.2.2.1,
      faultTreeE1_mono_anti le_rfl h2.1 le_rfl h4.1 le_rfl
        hi.1 tankTHi_mem hinp.1.2 hi.2.1 tankK2Hi_mem hinp.2.1.2
        hi.2.2.1 tankSHi_mem hinp.2.2.1.2 hi.2.2.2.1 tankRHi_mem hinp.2.2.2.1.2
        hi.2.2.2.2.1 tankK1Hi_mem hinp.2.2.2.2.1.2 hi.2.2.2.2.2 tankS1Hi_mem hinp.2.2.2.2.2.2⟩

/-- **Interval Scenario: Unknown Dependence (Table 5)** (`samplepaper.tex:466-482`):
exact bounds `2.5e-5 ∈ [2.499e-5, 2.5001e-5)` and `1.905e-4` exact, with strict nesting
`Indep ⊂ Mixed ⊂ Unknown`. -/
theorem unknownInterval_table5 :
    (∀ ⦃ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ : ℝ⦄,
      ρ₁ ∈ Set.Icc (-1 : ℝ) 1 → ρ₂ ∈ Set.Icc (-1 : ℝ) 1 → ρ₃ ∈ Set.Icc (-1 : ℝ) 1 →
      ρ₄ ∈ Set.Icc (-1 : ℝ) 1 → ρ₅ ∈ Set.Icc (-1 : ℝ) 1 → IsTankIntervalInputs t k₂ s r k₁ s₁ →
      faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ ∈ Set.Icc unknownIntervalLo unknownIntervalHi) ∧
    (∃ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ : ℝ,
      ρ₁ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ρ₄ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₅ ∈ Set.Icc (-1 : ℝ) 1 ∧ IsTankIntervalInputs t k₂ s r k₁ s₁ ∧
      faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ = unknownIntervalLo) ∧
    (∃ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ : ℝ,
      ρ₁ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₂ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₃ ∈ Set.Icc (-1 : ℝ) 1 ∧
      ρ₄ ∈ Set.Icc (-1 : ℝ) 1 ∧ ρ₅ ∈ Set.Icc (-1 : ℝ) 1 ∧ IsTankIntervalInputs t k₂ s r k₁ s₁ ∧
      faultTreeE1 ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ = unknownIntervalHi) ∧
    unknownIntervalLo = 1 / 40000 ∧
    unknownIntervalHi = 381 / 2000000 ∧
    unknownIntervalLo ∈ Set.Ico (2499 / 100000000 : ℝ) (25001 / 1000000000) ∧
    unknownIntervalLo < mixedIntervalLo ∧ mixedIntervalLo < indepIntervalLo ∧
    indepIntervalHi < mixedIntervalHi ∧ mixedIntervalHi < unknownIntervalHi := by
  have hulo_eq : unknownIntervalLo = 1 / 40000 := by
    rw [unknownIntervalLo_def, faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def,
      faultTreeE5_def]
    have he5 : corrOr 1 tankRLo tankK1Lo = tankRLo := by
      rw [(corrOr_bounds_and_extremes tankRLo_mem tankK1Lo_mem 1).2.2.2.2,
        tankRLo_def, tankK1Lo_def]
      norm_num
    have he4 : corrOr 1 tankRLo tankS1Lo = tankRLo := by
      rw [(corrOr_bounds_and_extremes tankRLo_mem tankS1Lo_mem 1).2.2.2.2,
        tankRLo_def, tankS1Lo_def]
      norm_num
    have he3 : corrAnd (-1) tankRLo tankSLo = 0 := by
      rw [corrAnd_neg_one tankRLo_mem tankSLo_mem, frechetW_def, tankRLo_def, tankSLo_def]
      norm_num
    have he2 : corrOr 1 tankK2Lo (0 : ℝ) = tankK2Lo := by
      rw [(corrOr_bounds_and_extremes tankK2Lo_mem ⟨le_rfl, zero_le_one⟩ 1).2.2.2.2, tankK2Lo_def]
      norm_num
    rw [he5, he4, he3, he2, (corrOr_bounds_and_extremes tankK2Lo_mem tankTLo_mem 1).2.2.2.2,
      tankK2Lo_def, tankTLo_def]
    norm_num
  have huhi_eq : unknownIntervalHi = 381 / 2000000 := by
    rw [unknownIntervalHi_def, faultTreeE1_def, faultTreeE2_def, faultTreeE3_def, faultTreeE4_def,
      faultTreeE5_def]
    have he5 : corrOr (-1) tankRHi tankK1Hi = tankRHi + tankK1Hi := by
      rw [(corrOr_bounds_and_extremes tankRHi_mem tankK1Hi_mem (-1)).2.2.1,
        min_eq_left (by rw [tankRHi_def, tankK1Hi_def]; norm_num)]
    have he5m : tankRHi + tankK1Hi ∈ Set.Icc (0 : ℝ) 1 := by
      rw [tankRHi_def, tankK1Hi_def]; constructor <;> norm_num
    have he4 : corrOr (-1) (tankRHi + tankK1Hi) tankS1Hi = tankRHi + tankK1Hi + tankS1Hi := by
      rw [(corrOr_bounds_and_extremes he5m tankS1Hi_mem (-1)).2.2.1,
        min_eq_left (by rw [tankRHi_def, tankK1Hi_def, tankS1Hi_def]; norm_num)]
    have he4m : tankRHi + tankK1Hi + tankS1Hi ∈ Set.Icc (0 : ℝ) 1 := by
      rw [tankRHi_def, tankK1Hi_def, tankS1Hi_def]; constructor <;> norm_num
    have he3 : corrAnd 1 (tankRHi + tankK1Hi + tankS1Hi) tankSHi = tankSHi := by
      rw [corrAnd_one he4m tankSHi_mem, frechetM_def, min_eq_right
        (by rw [tankRHi_def, tankK1Hi_def, tankS1Hi_def, tankSHi_def]; norm_num)]
    have he2 : corrOr (-1) tankK2Hi tankSHi = tankK2Hi + tankSHi := by
      rw [(corrOr_bounds_and_extremes tankK2Hi_mem tankSHi_mem (-1)).2.2.1,
        min_eq_left (by rw [tankK2Hi_def, tankSHi_def]; norm_num)]
    have he2m : tankK2Hi + tankSHi ∈ Set.Icc (0 : ℝ) 1 := by
      rw [tankK2Hi_def, tankSHi_def]; constructor <;> norm_num
    rw [he5, he4, he3, he2, (corrOr_bounds_and_extremes he2m tankTHi_mem (-1)).2.2.1,
      min_eq_left (by rw [tankK2Hi_def, tankSHi_def, tankTHi_def]; norm_num),
      tankK2Hi_def, tankSHi_def, tankTHi_def]
    norm_num
  have hind := indepInterval_table5
  have hmix := mixedInterval_table5
  refine ⟨fun ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ t k₂ s r k₁ s₁ h1 h2 h3 h4 h5 hinp ↦ ?_,
    ⟨1, 1, -1, 1, 1, tankTLo, tankK2Lo, tankSLo, tankRLo, tankK1Lo, tankS1Lo,
      ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, ⟨le_rfl, by norm_num⟩,
      ⟨by norm_num, le_rfl⟩, ⟨by norm_num, le_rfl⟩, tankLo_inputs, rfl⟩,
    ⟨-1, -1, 1, -1, -1, tankTHi, tankK2Hi, tankSHi, tankRHi, tankK1Hi, tankS1Hi,
      ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, ⟨by norm_num, le_rfl⟩,
      ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩, tankHi_inputs, rfl⟩,
    hulo_eq, huhi_eq, ⟨by rw [hulo_eq]; norm_num, by rw [hulo_eq]; norm_num⟩,
    by linarith [hulo_eq, hmix.2.2.2.1],
    by linarith [hmix.2.2.2.1, hind.2.2.2.1.1],
    by linarith [hind.2.2.2.2.2, hmix.2.2.2.2.2.1],
    by linarith [hmix.2.2.2.2.2.2, huhi_eq]⟩
  · have hi := tankInputs_mem_Icc hinp
    rw [isTankIntervalInputs_def] at hinp
    exact ⟨faultTreeE1_mono_anti h1.2 h2.2 h3.1 h4.2 h5.2
        tankTLo_mem hi.1 hinp.1.1 tankK2Lo_mem hi.2.1 hinp.2.1.1
        tankSLo_mem hi.2.2.1 hinp.2.2.1.1 tankRLo_mem hi.2.2.2.1 hinp.2.2.2.1.1
        tankK1Lo_mem hi.2.2.2.2.1 hinp.2.2.2.2.1.1 tankS1Lo_mem hi.2.2.2.2.2 hinp.2.2.2.2.2.1,
      faultTreeE1_mono_anti h1.1 h2.1 h3.2 h4.1 h5.1
        hi.1 tankTHi_mem hinp.1.2 hi.2.1 tankK2Hi_mem hinp.2.1.2
        hi.2.2.1 tankSHi_mem hinp.2.2.1.2 hi.2.2.2.1 tankRHi_mem hinp.2.2.2.1.2
        hi.2.2.2.2.1 tankK1Hi_mem hinp.2.2.2.2.1.2 hi.2.2.2.2.2 tankS1Hi_mem hinp.2.2.2.2.2.2⟩

end Papers.arxiv_2207_10583
