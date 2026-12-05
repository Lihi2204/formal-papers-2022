module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Prajakta Bedekar, Nora
   Pisanic, Yukari C. Manabe, David L. Thomas, Christopher D. Heaney, Anthony J. Kearsley,
   "Optimal Decision Theory for Diagnostic Testing: Minimizing Indeterminate Classes with
   Applications to Saliva-Based SARS-CoV-2 Antibody Assays", arXiv:2202.00494 (v1),
   https://arxiv.org/abs/2202.00494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00494.Defs
public import Papers.arxiv_2202_00494.BinaryOptimality
public import Papers.arxiv_2202_00494.BathtubOptimality
public import Mathlib.MeasureTheory.Integral.Average

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bisection Threshold Algorithm and Point-Swap / Class-Swap Derivatives

Formalizes Section 3 (line 232), Section 5 (`\eqref{eq:setderivative}`–`\eqref{eq:minswap}`),
and Appendix C (`\eqref{eq:swapdef}`–`\eqref{eq:class_swap}`) of
`antibody_holdout_4_01.tex` (`arXiv:2202.00494v1`).

## Main declarations

- `bisectIterate`, `bisectIterate_mem_Icc`, `bisectIterate_bound`, `bisectIterate_bound_unique`,
  `bisectIterate_bound_coarse`, `thresholdNumerator_sign_of_threshold`,
  `thresholdBalance_sign_of_threshold`, `thresholdBalance_eq_avgAccuracy_sub`,
  `avgAccuracy_sub_abs_le_of_thresholdBalance`, `thresholdBalance_gap_separation`: bisection
  iterates, stopping bounds, and spectral-gap non-vanishing separation.
- `pointSwapDerivative`, `optPointSwapDerivative`, `setPartialDerivative`,
  `swap_accuracy_balance_eq`, `swap_mass_ratio_eq`, `setAverage_ball_tendsto_of_continuousOn`,
  `swap_ball_ratio_tendsto`, `setPartialDerivative_ge_one_of_bathtub`,
  `setPartialDerivative_gt_one_of_bathtub`, `log_setPartialDerivative_nonneg_of_bathtub`,
  `log_setPartialDerivative_pos_of_bathtub`, `class_swap_identity`, `class_swap_identity_add`,
  `class_swap_identity_sub`, `class_swap_add_grows_holdout`,
  `class_swap_sub_impossible_of_half_lt`: finite and small-ball point-swap identities,
  set-partial derivative bounds, and class-swap invariance/monotonicity.

## Formalization notes

See `README.md#formalization-notes` for the normalized vs. unnormalized bisection residual
distinction and the $2^{-(j+2)}$ vs. $2^{-j+3}$ step-bound notation in Section 3.
-/

public section

open InformationTheory MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2202_00494

section BisectionAlgorithm

/-- Bisection sequence $\zeta_j$ of Section 3 (line 232), starting at $3/4$. -/
noncomputable def bisectIterate (F : ℝ → ℝ) : ℕ → ℝ
  | 0 => 3 / 4
  | j + 1 => if 0 < F (bisectIterate F j) then bisectIterate F j - (2 : ℝ) ^ (-((j : ℤ) + 3))
    else if F (bisectIterate F j) < 0 then bisectIterate F j + (2 : ℝ) ^ (-((j : ℤ) + 3))
    else bisectIterate F j

@[simp] lemma bisectIterate_zero (F : ℝ → ℝ) : bisectIterate F 0 = 3 / 4 := (rfl)

lemma bisectIterate_succ (F : ℝ → ℝ) (j : ℕ) : bisectIterate F (j + 1) =
    if 0 < F (bisectIterate F j) then bisectIterate F j - (2 : ℝ) ^ (-((j : ℤ) + 3))
    else if F (bisectIterate F j) < 0 then bisectIterate F j + (2 : ℝ) ^ (-((j : ℤ) + 3))
    else bisectIterate F j := (rfl)

private lemma two_zpow_succ_halves (j : ℕ) :
    (2 : ℝ) ^ (-((j : ℤ) + 2)) = (2 : ℝ) ^ (-((j : ℤ) + 3)) + (2 : ℝ) ^ (-((j : ℤ) + 3)) := by
  rw [show -((j : ℤ) + 2) = -((j : ℤ) + 3) + 1 by omega, zpow_add₀ (by norm_num), zpow_one]; ring

/-- Every bisection iterate remains in $[1/2, 1]$ regardless of $F$. -/
theorem bisectIterate_mem_Icc (F : ℝ → ℝ) (j : ℕ) : bisectIterate F j ∈ Icc (1 / 2) 1 := by
  have h : 1 / 2 + (2 : ℝ) ^ (-((j : ℤ) + 2)) ≤ bisectIterate F j ∧
      bisectIterate F j ≤ 1 - (2 : ℝ) ^ (-((j : ℤ) + 2)) := by
    induction j with
    | zero => rw [bisectIterate_zero]; norm_num
    | succ j ih =>
      rw [bisectIterate_succ]; have h2 := two_zpow_succ_halves j
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-((j : ℤ) + 3)) := zpow_pos (by norm_num) _
      rw [show -(((j + 1 : ℕ) : ℤ) + 2) = -((j : ℤ) + 3) by omega]
      split_ifs <;> constructor <;> linarith
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-((j : ℤ) + 2)) := zpow_nonneg (by norm_num) _
  exact ⟨by linarith, by linarith⟩

/-- Bisection error bound: $F(\zeta_j) = 0$ or $|\zeta_j - z_0| \le 2^{-(j+2)}$. -/
theorem bisectIterate_bound {F : ℝ → ℝ} {z0 : ℝ} (hz0 : z0 ∈ Icc (1 / 2) 1)
    (hsign : ∀ ζ, (0 < F ζ → z0 ≤ ζ) ∧ (F ζ < 0 → ζ ≤ z0)) (j : ℕ) :
    F (bisectIterate F j) = 0 ∨ |bisectIterate F j - z0| ≤ (2 : ℝ) ^ (-((j : ℤ) + 2)) := by
  induction j with
  | zero =>
    right; rw [bisectIterate_zero]; norm_num
    exact abs_le.mpr ⟨by linarith [hz0.1, hz0.2], by linarith [hz0.1, hz0.2]⟩
  | succ j ih =>
    rw [bisectIterate_succ]
    rcases ih with h0 | hbd
    · left; simp [h0]
    · have h2 := two_zpow_succ_halves j; have hab := abs_le.mp hbd
      have hexp : -(((j + 1 : ℕ) : ℤ) + 2) = -((j : ℤ) + 3) := by omega
      split_ifs with hpos hneg
      · right; rw [hexp]; have hz := (hsign _).1 hpos; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · right; rw [hexp]; have hz := (hsign _).2 hneg; exact abs_le.mpr ⟨by linarith, by linarith⟩
      · left; exact le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)

/-- Unconditional bisection error bound $|\zeta_j - z_0| \le 2^{-(j+2)}$ for a unique root. -/
theorem bisectIterate_bound_unique {F : ℝ → ℝ} {z0 : ℝ} (hz0 : z0 ∈ Icc (1 / 2) 1)
    (hsign : ∀ ζ, (0 < F ζ → z0 ≤ ζ) ∧ (F ζ < 0 → ζ ≤ z0))
    (huniq : ∀ ζ, F ζ = 0 → ζ = z0) (j : ℕ) :
    |bisectIterate F j - z0| ≤ (2 : ℝ) ^ (-((j : ℤ) + 2)) :=
  (bisectIterate_bound hz0 hsign j).elim
    (fun h0 ↦ by rw [huniq _ h0, sub_self, abs_zero]; exact zpow_nonneg (by norm_num) _) id

/-- Coarse bound matching the $2^{-j+3}$ estimate stated in Section 3 (line 232). -/
theorem bisectIterate_bound_coarse {F : ℝ → ℝ} {z0 : ℝ} (hz0 : z0 ∈ Icc (1 / 2) 1)
    (hsign : ∀ ζ, (0 < F ζ → z0 ≤ ζ) ∧ (F ζ < 0 → ζ ≤ z0))
    (huniq : ∀ ζ, F ζ = 0 → ζ = z0) (j : ℕ) :
    |bisectIterate F j - z0| ≤ (2 : ℝ) ^ (-(j : ℤ) + 3) :=
  (bisectIterate_bound_unique hz0 hsign huniq j).trans (zpow_le_zpow_right₀ one_le_two (by omega))

end BisectionAlgorithm

section SetAndSwapDefs

variable {Ω : Type*}

private lemma compl_bathtubHoldout_eq_diff (P N : Ω → ℝ) (p z0 : ℝ) (C : Set Ω) :
    (bathtubHoldout P N p z0 C)ᶜ = {r | z0 ≤ optLocalAccuracy P N p r} \ C := by
  ext r; simp [mem_bathtubHoldout_iff, not_or]

private lemma class_swap_union_eq (DP DN B : Set Ω) :
    ((DP \ B) ∪ (B ∩ DN)) ∪ ((DN \ B) ∪ (B ∩ DP)) = DP ∪ DN := by
  ext r; simp only [mem_union, Set.mem_sdiff, mem_inter_iff]; by_cases hrB : r ∈ B <;> tauto

private lemma class_swap_inter_eq (DP DN B : Set Ω) :
    ((DP \ B) ∪ (B ∩ DN)) ∩ ((DN \ B) ∪ (B ∩ DP)) = DP ∩ DN := by
  ext r; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]; tauto

private lemma localAccuracy_nonneg_of_densities {P N : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (DP DN : Set Ω) {r : Ω} (hPr : 0 ≤ P r) (hNr : 0 ≤ N r) :
    0 ≤ localAccuracy P N p DP DN r := by
  have hQ : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  by_cases hrP : r ∈ DP
  · rw [localAccuracy_apply_pos hrP]; exact div_nonneg (mul_nonneg hp0 hPr) hQ
  · by_cases hrN : r ∈ DN
    · rw [localAccuracy_apply_neg hrP hrN]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hNr) hQ
    · rw [localAccuracy_apply_else hrP hrN]

private lemma localAccuracy_le_optLocalAccuracy_at {P N : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (DP DN : Set Ω) {r : Ω} (hPr : 0 ≤ P r) (hNr : 0 ≤ N r) :
    localAccuracy P N p DP DN r ≤ optLocalAccuracy P N p r := by
  have hQ : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  rw [optLocalAccuracy_apply]
  by_cases hrP : r ∈ DP
  · rw [localAccuracy_apply_pos hrP]; exact div_le_div_of_nonneg_right (le_max_left _ _) hQ
  · by_cases hrN : r ∈ DN
    · rw [localAccuracy_apply_neg hrP hrN]; exact div_le_div_of_nonneg_right (le_max_right _ _) hQ
    · rw [localAccuracy_apply_else hrP hrN]
      exact div_nonneg (le_max_of_le_left (mul_nonneg hp0 hPr)) hQ

private lemma localAccuracy_eq_of_iff {P N : Ω → ℝ} {p : ℝ} {DP₁ DN₁ DP₂ DN₂ : Set Ω} {r : Ω}
    (hP : r ∈ DP₁ ↔ r ∈ DP₂) (hN : r ∈ DN₁ ↔ r ∈ DN₂) :
    localAccuracy P N p DP₁ DN₁ r = localAccuracy P N p DP₂ DN₂ r := by
  by_cases h1 : r ∈ DP₁
  · rw [localAccuracy_apply_pos h1, localAccuracy_apply_pos (hP.mp h1)]
  · by_cases h2 : r ∈ DN₁
    · rw [localAccuracy_apply_neg h1 h2, localAccuracy_apply_neg (mt hP.mpr h1) (hN.mp h2)]
    · rw [localAccuracy_apply_else h1 h2, localAccuracy_apply_else (mt hP.mpr h1) (mt hN.mpr h2)]

private lemma class_swap_pointwise_mul {P N : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN B : Set Ω} {r : Ω} (hPr : 0 ≤ P r) (hNr : 0 ≤ N r)
    (hr_mem : r ∈ DP ∪ DN) (hr_inter : r ∉ DP ∩ DN) :
    (localAccuracy P N p ((DP \ B) ∪ (B ∩ DN)) ((DN \ B) ∪ (B ∩ DP)) r -
        localAccuracy P N p DP DN r) * mixtureDensity P N p r = B.indicator
      (fun x ↦ -(2 * localAccuracy P N p DP DN x - 1) * mixtureDensity P N p x) r := by
  let DPs := (DP \ B) ∪ (B ∩ DN); let DNs := (DN \ B) ∪ (B ∩ DP)
  have hQ_nn : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  by_cases hrB : r ∈ B
  · rw [indicator_of_mem hrB]
    rcases eq_or_lt_of_le hQ_nn with h0 | hpos
    · rw [← h0]; ring
    · rcases hr_mem with hrP | hrN
      · have hrN : r ∉ DN := fun h ↦ hr_inter ⟨hrP, h⟩
        have hrPs : r ∉ DPs := fun h ↦ h.elim (fun ⟨_, hn⟩ ↦ hn hrB) (fun ⟨_, h⟩ ↦ hrN h)
        rw [localAccuracy_apply_pos hrP, localAccuracy_apply_neg hrPs (Or.inr ⟨hrB, hrP⟩)]
        field_simp [hpos.ne']; rw [mixtureDensity_apply]; ring
      · have hrP : r ∉ DP := fun h ↦ hr_inter ⟨h, hrN⟩
        rw [localAccuracy_apply_neg hrP hrN, localAccuracy_apply_pos (Or.inr ⟨hrB, hrN⟩)]
        field_simp [hpos.ne']; rw [mixtureDensity_apply]; ring
  · rw [indicator_of_notMem hrB, localAccuracy_eq_of_iff (DP₁ := DPs) (DN₁ := DNs)
      (by simp only [DPs, mem_union, Set.mem_sdiff, mem_inter_iff]; tauto)
      (by simp only [DNs, mem_union, Set.mem_sdiff, mem_inter_iff]; tauto), sub_self, zero_mul]

/-- Point-swap derivative $(Z(\mathbf{r}) - X) / (Z(\mathbf{r}') - X)$ of Eq.
`\eqref{eq:setderivative}`. -/
noncomputable def pointSwapDerivative (P N : Ω → ℝ) (p X : ℝ) (DP DN : Set Ω) (r r' : Ω) : ℝ :=
  (localAccuracy P N p DP DN r - X) / (localAccuracy P N p DP DN r' - X)

lemma pointSwapDerivative_def (P N : Ω → ℝ) (p X : ℝ) (DP DN : Set Ω) :
    pointSwapDerivative P N p X DP DN = fun r r' ↦
      (localAccuracy P N p DP DN r - X) / (localAccuracy P N p DP DN r' - X) := (rfl)

lemma pointSwapDerivative_apply (P N : Ω → ℝ) (p X : ℝ) (DP DN : Set Ω) (r r' : Ω) :
    pointSwapDerivative P N p X DP DN r r' =
      (localAccuracy P N p DP DN r - X) / (localAccuracy P N p DP DN r' - X) := (rfl)

/-- Optimal point-swap derivative $(Z^\star(\mathbf{r}) - X) / (Z^\star(\mathbf{r}') - X)$. -/
noncomputable def optPointSwapDerivative (P N : Ω → ℝ) (p X : ℝ) (r r' : Ω) : ℝ :=
  (optLocalAccuracy P N p r - X) / (optLocalAccuracy P N p r' - X)

lemma optPointSwapDerivative_def (P N : Ω → ℝ) (p X : ℝ) : optPointSwapDerivative P N p X =
    fun r r' ↦ (optLocalAccuracy P N p r - X) / (optLocalAccuracy P N p r' - X) := (rfl)

lemma optPointSwapDerivative_apply (P N : Ω → ℝ) (p X : ℝ) (r r' : Ω) :
    optPointSwapDerivative P N p X r r' =
      (optLocalAccuracy P N p r - X) / (optLocalAccuracy P N p r' - X) := (rfl)

/-- Set-partial derivative $\frac{\delta \H[\D_h]}{\delta \mathbf{r}}$ of Eq.
`\eqref{eq:minswap}`. -/
noncomputable def setPartialDerivative (P N : Ω → ℝ) (p X : ℝ) (D : Set Ω) (r : Ω) : ℝ :=
  sInf {v | ∃ r' ∈ D, optLocalAccuracy P N p r' < X ∧ v = optPointSwapDerivative P N p X r r'}

lemma setPartialDerivative_def (P N : Ω → ℝ) (p X : ℝ) (D : Set Ω) :
    setPartialDerivative P N p X D = fun r ↦ sInf {v | ∃ r' ∈ D,
      optLocalAccuracy P N p r' < X ∧ v = optPointSwapDerivative P N p X r r'} := (rfl)

lemma setPartialDerivative_apply (P N : Ω → ℝ) (p X : ℝ) (D : Set Ω) (r : Ω) :
    setPartialDerivative P N p X D r = sInf {v | ∃ r' ∈ D,
      optLocalAccuracy P N p r' < X ∧ v = optPointSwapDerivative P N p X r r'} := (rfl)

end SetAndSwapDefs

section BisectionThresholdBalance

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_sub_mul_mixtureDensity {μ : Measure Ω} {P N g : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hg_m : AEMeasurable g μ) (hg0 : ∀ᵐ r ∂μ, 0 ≤ g r) (hg1 : ∀ᵐ r ∂μ, g r ≤ 1) (X : ℝ) :
    Integrable (fun r ↦ (g r - X) * mixtureDensity P N p r) μ := by
  refine integrableOn_univ.mp <| setIntegral_mul_mixtureDensity hP hN hp0 hp1
    (hg_m.sub aemeasurable_const) ⟨1 + |X|, ?_⟩ univ
  filter_upwards [hg0, hg1] with r h0 h1
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h0]; linarith)

private lemma integrable_optAccuracy_sub {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : ℝ) :
    Integrable (fun r ↦ (optLocalAccuracy P N p r - X) * mixtureDensity P N p r) μ :=
  integrable_sub_mul_mixtureDensity hP hN hp0 hp1
    (aemeasurable_optLocalAccuracy hP.aemeasurable hN.aemeasurable p)
    (optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1)
    (optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1) X

private lemma integrable_localAccuracy_sub {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) (X : ℝ) :
    Integrable (fun r ↦ (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r) μ := by
  refine integrableOn_univ.mp <| setIntegral_mul_mixtureDensity hP hN hp0 hp1
    ((aemeasurable_localAccuracy hP.aemeasurable hN.aemeasurable p hDP hDN).sub
      aemeasurable_const) ⟨1 + |X|, ?_⟩ univ
  filter_upwards [hP.ae_nonneg, hN.ae_nonneg,
    optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r hrP hrN h1
  have hnn := localAccuracy_nonneg_of_densities hp0 hp1 DP DN hrP hrN
  have hle := (localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN hrP hrN).trans h1
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hnn]; linarith)

private lemma setIntegral_localAccuracy_sub_eq {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0) (X : ℝ) :
    (∫ r in DP ∪ DN, (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r ∂μ) =
      p * (∫ r in DP, P r ∂μ) + (1 - p) * (∫ r in DN, N r ∂μ) -
        X * ∫ r in DP ∪ DN, mixtureDensity P N p r ∂μ := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have h1 := integrable_localAccuracy_sub hP hN hp0 hp1 hDP hDN 0; simp only [sub_zero] at h1
  rw [← integral_localAccuracy_mul_mixtureDensity hP hN hp0 hp1 hDP hDN h_inter,
    ← integral_const_mul, ← integral_sub h1.integrableOn (hQ.integrable.const_mul X).integrableOn]
  exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)

private lemma accuracy_sub_eq_zero {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (htarget : MeetsAccuracyTarget μ P N p X DP DN) :
    (∫ r in DP ∪ DN, (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r ∂μ) = 0 := by
  rw [setIntegral_localAccuracy_sub_eq hP hN hp0 hp1 hDP hDN h_inter X,
    meetsAccuracyTarget_iff.mp htarget, sub_self]

private lemma setIntegral_mul_mixtureDensity_pos {μ : Measure Ω} {P N g : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Set Ω} (hS : MeasurableSet S) (hS_pos : 0 < mixtureMeasure μ P N p S)
    (hg_int : IntegrableOn (fun r ↦ g r * mixtureDensity P N p r) S μ)
    (hg_pos : ∀ r ∈ S, 0 < g r) : 0 < ∫ r in S, g r * mixtureDensity P N p r ∂μ := by
  have := isProbabilityMeasure_mixtureMeasure hP hN hp0 hp1
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hS_mass : 0 < ∫ r in S, mixtureDensity P N p r ∂μ := by
    rw [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 hS, measureReal_def]
    exact ENNReal.toReal_pos hS_pos.ne' (measure_ne_top _ _)
  have hnn : 0 ≤ᵐ[μ.restrict S] fun r ↦ g r * mixtureDensity P N p r := by
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
    exact mul_nonneg (hg_pos r hr).le hQr
  by_contra hle
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn hg_int).mp
    (le_antisymm (not_lt.mp hle) (integral_nonneg_of_ae hnn))
  have hQ0 : ∀ᵐ r ∂μ.restrict S, mixtureDensity P N p r = 0 := by
    filter_upwards [hae, ae_restrict_mem hS] with r hr hrS
    simp only [Pi.zero_apply] at hr; exact (mul_eq_zero.mp hr).resolve_left (hg_pos r hrS).ne'
  linarith [integral_eq_zero_of_ae hQ0]

private lemma bathtub_accuracy_sub_integral_eq {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) (z0 : ℝ) {C : Set Ω}
    (hC : MeasurableSet C) (X : ℝ) :
    p * (∫ r in bathtubPos P N p Zp z0 C, P r ∂μ) +
        (1 - p) * (∫ r in bathtubNeg P N p Zn z0 C, N r ∂μ) -
        X * (∫ r in bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C,
          mixtureDensity P N p r ∂μ) =
      ∫ r in (bathtubHoldout P N p z0 C)ᶜ,
        (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ := by
  have hdom := isClassificationDomains_bathtub hP hN hPm hNm hsplit z0 hC
  rw [← setIntegral_localAccuracy_sub_eq hP hN hp0 hp1 hdom.measurable_pos hdom.measurable_neg
      (hdom.mixtureMeasure_inter_pos_neg hP.aemeasurable hN.aemeasurable hP.ae_nonneg
        hN.ae_nonneg hp0 hp1) X,
    bathtub_classified_union_eq z0 C hsplit]
  refine setIntegral_congr_fun hdom.measurable_holdout.compl fun r hr ↦ ?_
  rw [← localAccuracy_optBinary_eq hsplit r, localAccuracy_eq_of_iff
    ⟨fun h ↦ (mem_bathtubPos_iff.mp h).1, fun h ↦ mem_bathtubPos_iff.mpr ⟨h, hr⟩⟩
    ⟨fun h ↦ (mem_bathtubNeg_iff.mp h).1, fun h ↦ mem_bathtubNeg_iff.mpr ⟨h, hr⟩⟩]

private lemma setIntegral_optSub_antimono {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {A B : Set Ω} (hB : MeasurableSet B) (hA : MeasurableSet A) (hAB : A ⊆ B)
    (hle : ∀ r ∈ B \ A, optLocalAccuracy P N p r ≤ X) :
    (∫ r in B, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) ≤
      ∫ r in A, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hint := integrable_optAccuracy_sub hP hN hp0 hp1 X
  have h_add := setIntegral_union disjoint_sdiff_self_right (hB.diff hA) hint.integrableOn
    hint.integrableOn
  rw [union_sdiff_cancel hAB] at h_add
  have h_np : (∫ r in B \ A, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem (hB.diff hA), ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle r hr)) hQr
  linarith

/-- Sign separation of `thresholdNumerator` relative to any bathtub threshold $(Z_0, \mathcal{C})$
with $Z_0 < X$. -/
theorem thresholdNumerator_sign_of_threshold {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X z0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn C : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) (hz0 : z0 < X)
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (htarget : MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C)
      (bathtubNeg P N p Zn z0 C)) (ζ : ℝ) :
    (0 < thresholdNumerator μ P N p X ζ → z0 ≤ ζ) ∧
      (thresholdNumerator μ P N p X ζ < 0 → ζ ≤ z0) := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hZ := measurable_optLocalAccuracy hPm hNm p
  have hDm := (measurableSet_bathtubHoldout hPm hNm p z0 hC_meas).compl
  have hD_eq : (∫ r in (bathtubHoldout P N p z0 C)ᶜ,
      (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) = 0 := by
    rw [← bathtub_accuracy_sub_integral_eq hP hN hPm hNm hp0 hp1 hsplit z0 hC_meas X,
      meetsAccuracyTarget_iff.mp htarget, sub_self]
  have hz0_np : thresholdNumerator μ P N p X z0 ≤ 0 := by
    rw [thresholdNumerator_def, ← hD_eq]
    refine setIntegral_optSub_antimono hP hN hp0 hp1 (measurableSet_le measurable_const hZ) hDm
      (fun r hr ↦ (compl_bathtubHoldout_eq_diff P N p z0 C ▸ hr).1) fun r hr ↦ ?_
    have hrC : r ∈ C := by
      by_contra hn; exact hr.2 ((compl_bathtubHoldout_eq_diff P N p z0 C).symm ▸ ⟨hr.1, hn⟩)
    exact (mem_thresholdLevelSet_iff.mp (hC_sub hrC)).le.trans hz0.le
  refine ⟨fun hpos ↦ by_contra fun hlt ↦ ?_, fun hneg ↦ by_contra fun hlt ↦ ?_⟩
  · have hm := setIntegral_optSub_antimono hP hN hp0 hp1 (measurableSet_le measurable_const hZ)
      (measurableSet_le measurable_const hZ) (fun r hr ↦ (not_le.mp hlt).le.trans hr)
      fun r hr ↦ (not_le.mp fun h ↦ hr.2 (mem_ofPred.mpr h)).le.trans hz0.le
    rw [thresholdNumerator_def] at hpos hz0_np; linarith
  · have hS : MeasurableSet {r | ζ ≤ optLocalAccuracy P N p r} :=
      measurableSet_le measurable_const hZ
    by_cases hX : X ≤ ζ
    · have hnn : 0 ≤ thresholdNumerator μ P N p X ζ := by
        rw [thresholdNumerator_def]
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
        exact mul_nonneg (sub_nonneg.mpr (hX.trans (mem_ofPred.mp hr))) hQr
      linarith
    · have hsub : {r | ζ ≤ optLocalAccuracy P N p r} ⊆ (bathtubHoldout P N p z0 C)ᶜ := fun r hr ↦
        (compl_bathtubHoldout_eq_diff P N p z0 C).symm ▸ ⟨(not_le.mp hlt).le.trans
          (mem_ofPred.mp hr), fun hrC ↦ by
            linarith [not_le.mp hlt, mem_ofPred.mp hr, mem_thresholdLevelSet_iff.mp (hC_sub hrC)]⟩
      have hm := setIntegral_optSub_antimono hP hN hp0 hp1 hDm hS hsub fun r hr ↦
        (not_le.mp fun h ↦ hr.2 (mem_ofPred.mpr h)).le.trans (not_le.mp hX).le
      rw [thresholdNumerator_def] at hneg; linarith

/-- Sign separation of $I(\zeta)$ relative to any bathtub threshold $(Z_0, \mathcal{C})$ with
$Z_0 < X$. -/
theorem thresholdBalance_sign_of_threshold {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X z0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn C : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) (hz0 : z0 < X)
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (htarget : MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C)
      (bathtubNeg P N p Zn z0 C)) (ζ : ℝ) :
    (0 < thresholdBalance μ P N p X ζ → z0 ≤ ζ) ∧
      (thresholdBalance μ P N p X ζ < 0 → ζ ≤ z0) := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hden_nn : 0 ≤ ∫ r in {r | ζ ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ :=
    integral_nonneg_of_ae (ae_restrict_of_ae hQ.ae_nonneg)
  have hs :=
    thresholdNumerator_sign_of_threshold hP hN hPm hNm hp0 hp1 hsplit hz0 hC_sub hC_meas htarget ζ
  rw [thresholdBalance_def]
  exact ⟨fun hpos ↦ hs.1 (by_contra fun hle ↦
      (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hden_nn).not_gt hpos),
    fun hneg ↦ hs.2 (by_contra fun hle ↦ (div_nonneg (not_lt.mp hle) hden_nn).not_gt hneg)⟩

/-- Exact identification $I(\zeta) = \mathcal{L}[\D_P(\zeta), \D_N(\zeta)] - X$ when
$\mu_Q(\{Z^\star \ge \zeta\}) > 0$. -/
theorem thresholdBalance_eq_avgAccuracy_sub {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X ζ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn)
    (hpos : 0 < ∫ r in {r | ζ ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ) :
    thresholdBalance μ P N p X ζ =
      avgAccuracy μ P N p (bathtubPos P N p Zp ζ ∅) (bathtubNeg P N p Zn ζ ∅) - X := by
  have hdom := isClassificationDomains_bathtub hP hN hPm hNm hsplit ζ MeasurableSet.empty
  have h_compl : (bathtubHoldout P N p ζ ∅)ᶜ = {r | ζ ≤ optLocalAccuracy P N p r} := by
    rw [compl_bathtubHoldout_eq_diff, sdiff_empty]
  have h_u : bathtubPos P N p Zp ζ ∅ ∪ bathtubNeg P N p Zn ζ ∅ =
      {r | ζ ≤ optLocalAccuracy P N p r} := by
    rw [bathtub_classified_union_eq ζ ∅ hsplit, h_compl]
  have h_bal :=
    bathtub_accuracy_sub_integral_eq hP hN hPm hNm hp0 hp1 hsplit ζ MeasurableSet.empty X
  rw [h_u, h_compl] at h_bal
  rw [avgAccuracy_eq_div hP hN hp0 hp1 hdom.measurable_pos hdom.measurable_neg
      (hdom.mixtureMeasure_inter_pos_neg hP.aemeasurable hN.aemeasurable hP.ae_nonneg
        hN.ae_nonneg hp0 hp1)
      (h_u ▸ hpos), h_u, thresholdBalance_def, thresholdNumerator_def, ← h_bal, sub_div,
    mul_div_cancel_right₀ _ hpos.ne']

/-- Stopping criterion (line 232): $|I(\zeta)| \le \epsilon_X \implies |\mathcal{L} - X| \le
\epsilon_X$. -/
theorem avgAccuracy_sub_abs_le_of_thresholdBalance {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X ζ ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn)
    (hpos : 0 < ∫ r in {r | ζ ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ)
    (hbal : |thresholdBalance μ P N p X ζ| ≤ ε) :
    |avgAccuracy μ P N p (bathtubPos P N p Zp ζ ∅) (bathtubNeg P N p Zn ζ ∅) - X| ≤ ε := by
  rwa [← thresholdBalance_eq_avgAccuracy_sub hP hN hPm hNm hp0 hp1 hsplit hpos]

/-- Section 3 (line 232): when `thresholdNumerator` jumps from strictly negative at $z_0$ to
strictly positive right-limit at $z_0^+$, `thresholdBalance` stays bounded away from zero on both
sides of $z_0$ (below $z_0$ and on $(z_0, X]$). -/
theorem thresholdBalance_gap_separation {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X z0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hz0_le : z0 ≤ X) (hneg : thresholdNumerator μ P N p X z0 < 0)
    (hpos : 0 < thresholdNumeratorRight μ P N p X z0) {ζ : ℝ} (hζ_le : ζ ≤ X) :
    (ζ ≤ z0 → thresholdBalance μ P N p X ζ ≤ thresholdNumerator μ P N p X z0) ∧
      (z0 < ζ → thresholdNumeratorRight μ P N p X z0 ≤ thresholdBalance μ P N p X ζ) := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hZ := measurable_optLocalAccuracy hPm hNm p
  have hmass_le : ∀ η : ℝ,
      (∫ r in {r | η ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ) ≤ 1 := fun η ↦ by
    rw [← hQ.integral_eq_one]
    exact setIntegral_le_integral hQ.integrable hQ.ae_nonneg
  have hmass_pos_of_ne : ∀ η : ℝ, thresholdNumerator μ P N p X η ≠ 0 →
      0 < ∫ r in {r | η ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ := fun η hne ↦ by
    have hnn : 0 ≤ ∫ r in {r | η ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ :=
      integral_nonneg_of_ae (ae_restrict_of_ae hQ.ae_nonneg)
    refine lt_of_le_of_ne hnn fun h0 ↦ hne ?_
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hQ.ae_nonneg)
      hQ.integrable.integrableOn).mp h0.symm
    rw [thresholdNumerator_def]
    exact integral_eq_zero_of_ae (hae.mono fun r hr ↦ by dsimp at hr ⊢; rw [hr, mul_zero])
  refine ⟨fun hle ↦ ?_, fun hgt ↦ ?_⟩
  · have hnum : thresholdNumerator μ P N p X ζ ≤ thresholdNumerator μ P N p X z0 :=
      thresholdNumerator_mono hP hN hPm hNm hp0 hp1 hle hz0_le
    have hnum_neg : thresholdNumerator μ P N p X ζ < 0 := hnum.trans_lt hneg
    have hm_pos := hmass_pos_of_ne ζ hnum_neg.ne
    have hm_le := hmass_le ζ
    rw [thresholdBalance_def, div_le_iff₀ hm_pos]
    calc thresholdNumerator μ P N p X ζ
        ≤ thresholdNumerator μ P N p X z0 := hnum
      _ ≤ thresholdNumerator μ P N p X z0 *
          ∫ r in {r | ζ ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ := by
        nlinarith
  · have hnum_ge : thresholdNumeratorRight μ P N p X z0 ≤ thresholdNumerator μ P N p X ζ := by
      let B : Set Ω := {r | z0 < optLocalAccuracy P N p r ∧ optLocalAccuracy P N p r < ζ}
      have hB_m : MeasurableSet B :=
        (measurableSet_lt measurable_const hZ).inter (measurableSet_lt hZ measurable_const)
      have h_eq : {r | z0 < optLocalAccuracy P N p r} =
          {r | ζ ≤ optLocalAccuracy P N p r} ∪ B := by
        ext r; simp only [B, mem_union, mem_ofPred_eq]
        exact ⟨fun h ↦ (le_or_gt ζ _).imp id fun h2 ↦ ⟨h, h2⟩, fun h ↦ h.elim hgt.trans_le And.left⟩
      have h_disj : Disjoint {r | ζ ≤ optLocalAccuracy P N p r} B :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h2.2 h1
      have hint := integrable_optAccuracy_sub hP hN hp0 hp1 X
      have h_split := setIntegral_union h_disj hB_m hint.integrableOn hint.integrableOn
      have h_np : (∫ r in B, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) ≤ 0 := by
        refine integral_nonpos_of_ae ?_
        filter_upwards [ae_restrict_mem hB_m, ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr.2.le.trans hζ_le)) hQr
      rw [thresholdNumeratorRight_def, h_eq, h_split, ← thresholdNumerator_def]
      linarith
    have hnum_pos : 0 < thresholdNumerator μ P N p X ζ := hpos.trans_le hnum_ge
    have hm_pos := hmass_pos_of_ne ζ hnum_pos.ne'
    have hm_le := hmass_le ζ
    rw [thresholdBalance_def, le_div_iff₀ hm_pos]
    calc thresholdNumeratorRight μ P N p X z0 *
          ∫ r in {r | ζ ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r ∂μ
        ≤ thresholdNumerator μ P N p X ζ * 1 := by
          exact mul_le_mul hnum_ge hm_le hm_pos.le hnum_pos.le
      _ = thresholdNumerator μ P N p X ζ := mul_one _

end BisectionThresholdBalance

section SwapAndClassSwap

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Finite-set accuracy balance Eq. (563) interchanging $\mathcal{B} \subseteq \D^c$ and
$\mathcal{B}' \subseteq \D$. -/
theorem swap_accuracy_balance_eq {μ : Measure Ω} {Z Q : Ω → ℝ} {X : ℝ} {D B B' : Set Ω}
    (hB : MeasurableSet B) (hB' : MeasurableSet B') (hB_sub : B ⊆ Dᶜ) (hB'_sub : B' ⊆ D)
    (hint : IntegrableOn (fun r ↦ (Z r - X) * Q r) (D ∪ B) μ)
    (hD_bal : (∫ r in D, (Z r - X) * Q r ∂μ) = 0)
    (hD'_bal : (∫ r in (D ∪ B) \ B', (Z r - X) * Q r ∂μ) = 0) :
    (∫ r in B, (Z r - X) * Q r ∂μ) - (∫ r in B', (Z r - X) * Q r ∂μ) = 0 := by
  have h1 := setIntegral_union (subset_compl_iff_disjoint_left.mp hB_sub) hB
    (hint.mono_set subset_union_left) (hint.mono_set subset_union_right)
  have h_dec : (D ∪ B) \ B' ∪ B' = D ∪ B :=
    sdiff_union_of_subset (hB'_sub.trans subset_union_left)
  have h2 := setIntegral_union disjoint_sdiff_self_left hB'
    (hint.mono_set (h_dec ▸ subset_union_left)) (hint.mono_set (h_dec ▸ subset_union_right))
  rw [h_dec] at h2; linarith

/-- Finite mass-exchange ratio Eq. `\eqref{eq:swapdef}`. -/
theorem swap_mass_ratio_eq {μ : Measure Ω} {Z Q : Ω → ℝ} {X : ℝ} {B B' : Set Ω}
    (h_eq : (∫ r in B, (Z r - X) * Q r ∂μ) = ∫ r in B', (Z r - X) * Q r ∂μ)
    (h_num' : (∫ r in B', (Z r - X) * Q r ∂μ) ≠ 0)
    (hB_mass : (∫ r in B, Q r ∂μ) ≠ 0) (hB'_mass : (∫ r in B', Q r ∂μ) ≠ 0) :
    (∫ r in B', Q r ∂μ) / (∫ r in B, Q r ∂μ) =
      ((∫ r in B, (Z r - X) * Q r ∂μ) / (∫ r in B, Q r ∂μ)) /
        ((∫ r in B', (Z r - X) * Q r ∂μ) / (∫ r in B', Q r ∂μ)) := by
  rw [h_eq]; field_simp

/-- Local ball average converges to the pointwise value at any point in an open neighborhood where
$f$ is continuous. -/
theorem setAverage_ball_tendsto_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContinuousOn f U) {r : E} (hr : r ∈ U) :
    Tendsto (fun ε ↦ ⨍ x in Metric.ball r ε, f x ∂μ) (𝓝[>] 0) (𝓝 (f r)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨η₀, hη₀, hsub⟩ := Metric.isOpen_iff.mp hU r hr
  obtain ⟨η₁, hη₁, hball⟩ :=
    (Metric.continuousAt_iff.mp (hf.continuousAt (hU.mem_nhds hr))) (δ / 2) (half_pos hδ)
  refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun ε hε hεη ↦ ?_⟩
  rw [mem_Ioi] at hε
  rw [Real.dist_eq, abs_lt] at hεη
  have hε_lt : ε < min η₀ η₁ := by linarith
  have hpos : μ (Metric.ball r ε) ≠ 0 := (Metric.measure_ball_pos μ r hε).ne'
  have hfin : μ (Metric.ball r ε) ≠ ∞ := measure_ball_lt_top.ne
  have h_closed_sub : Metric.closedBall r ε ⊆ U :=
    (Metric.closedBall_subset_ball (hε_lt.trans_le (min_le_left _ _))).trans hsub
  have hf_int : IntegrableOn f (Metric.ball r ε) μ :=
    ((hf.mono h_closed_sub).integrableOn_compact (isCompact_closedBall r ε)).mono_set
      Metric.ball_subset_closedBall
  have h_sub_eq : (⨍ x in Metric.ball r ε, f x ∂μ) - f r =
      ⨍ x in Metric.ball r ε, (fun x ↦ f x - f r) x ∂μ := by
    nth_rw 1 [← setAverage_const (μ := μ) hpos hfin (f r)]
    exact (setAverage_sub hf_int (integrableOn_const hfin)).symm
  rw [Real.dist_eq, h_sub_eq, setAverage_eq, smul_eq_mul]
  have hreal_pos : 0 < μ.real (Metric.ball r ε) := ENNReal.toReal_pos hpos hfin
  have h_abs_le : |∫ x in Metric.ball r ε, (f x - f r) ∂μ| ≤
      (δ / 2) * μ.real (Metric.ball r ε) := by
    refine abs_integral_le_integral_abs.trans ?_
    have hint_abs : IntegrableOn (fun x ↦ |f x - f r|) (Metric.ball r ε) μ :=
      (hf_int.sub (integrableOn_const hfin)).norm
    have h_const : ∫ _ in Metric.ball r ε, (δ / 2) ∂μ = (δ / 2) * μ.real (Metric.ball r ε) := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← h_const]
    refine setIntegral_mono_on hint_abs (integrableOn_const hfin) measurableSet_ball fun x hx ↦ ?_
    exact (Real.dist_eq (f x) (f r) ▸
      hball ((Metric.mem_ball.mp hx).trans (hε_lt.trans_le (min_le_right _ _)))).le
  calc |(μ.real (Metric.ball r ε))⁻¹ * ∫ x in Metric.ball r ε, (f x - f r) ∂μ|
      = (μ.real (Metric.ball r ε))⁻¹ * |∫ x in Metric.ball r ε, (f x - f r) ∂μ| := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hreal_pos.le)]
    _ ≤ (μ.real (Metric.ball r ε))⁻¹ * ((δ / 2) * μ.real (Metric.ball r ε)) := by gcongr
    _ = δ / 2 := by field_simp [hreal_pos.ne']
    _ < δ := half_lt_self hδ

/-- Appendix C (Eq. `\eqref{eq:swapdef}`, lines 565–573): as ball radii $\epsilon, \epsilon' \to
0^+$ preserving the accuracy balance, the exchanged probability mass ratio converges to the
point-swap derivative $(Z(\mathbf{r}) - X) / (Z(\mathbf{r}') - X)$. -/
theorem swap_ball_ratio_tendsto {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsOpenPosMeasure] [IsLocallyFiniteMeasure μ]
    {U U' : Set E} (hU : IsOpen U) (hU' : IsOpen U') {Z Q : E → ℝ} {X : ℝ}
    (hZU : ContinuousOn Z U) (hQU : ContinuousOn Q U)
    (hZU' : ContinuousOn Z U') (hQU' : ContinuousOn Q U')
    {r r' : E} (hr : r ∈ U) (hr' : r' ∈ U') (hQr : Q r ≠ 0) (hQr' : Q r' ≠ 0)
    (hZr' : Z r' ≠ X) {ε ε' : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝[>] 0)) (hε' : Tendsto ε' atTop (𝓝[>] 0))
    (h_bal : ∀ n, (∫ x in Metric.ball r (ε n), (Z x - X) * Q x ∂μ) =
      ∫ x in Metric.ball r' (ε' n), (Z x - X) * Q x ∂μ) :
    Tendsto (fun n ↦ (∫ x in Metric.ball r' (ε' n), Q x ∂μ) /
        (∫ x in Metric.ball r (ε n), Q x ∂μ))
      atTop (𝓝 ((Z r - X) / (Z r' - X))) := by
  have hZQX : ContinuousOn (fun x ↦ (Z x - X) * Q x) U := (hZU.sub continuousOn_const).mul hQU
  have hZQX' : ContinuousOn (fun x ↦ (Z x - X) * Q x) U' := (hZU'.sub continuousOn_const).mul hQU'
  have ht_num : Tendsto (fun n ↦ ⨍ x in Metric.ball r (ε n), (Z x - X) * Q x ∂μ)
      atTop (𝓝 ((Z r - X) * Q r)) :=
    (setAverage_ball_tendsto_of_continuousOn hU hZQX hr).comp hε
  have ht_den : Tendsto (fun n ↦ ⨍ x in Metric.ball r (ε n), Q x ∂μ) atTop (𝓝 (Q r)) :=
    (setAverage_ball_tendsto_of_continuousOn hU hQU hr).comp hε
  have ht_num' : Tendsto (fun n ↦ ⨍ x in Metric.ball r' (ε' n), (Z x - X) * Q x ∂μ)
      atTop (𝓝 ((Z r' - X) * Q r')) :=
    (setAverage_ball_tendsto_of_continuousOn hU' hZQX' hr').comp hε'
  have ht_den' : Tendsto (fun n ↦ ⨍ x in Metric.ball r' (ε' n), Q x ∂μ) atTop (𝓝 (Q r')) :=
    (setAverage_ball_tendsto_of_continuousOn hU' hQU' hr').comp hε'
  have ht_lhs : Tendsto (fun n ↦
      ((⨍ x in Metric.ball r (ε n), (Z x - X) * Q x ∂μ) /
          (⨍ x in Metric.ball r (ε n), Q x ∂μ)) /
        ((⨍ x in Metric.ball r' (ε' n), (Z x - X) * Q x ∂μ) /
          (⨍ x in Metric.ball r' (ε' n), Q x ∂μ)))
      atTop (𝓝 (((Z r - X) * Q r / Q r) / ((Z r' - X) * Q r' / Q r'))) :=
    (ht_num.div ht_den hQr).div (ht_num'.div ht_den' hQr')
      (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr hZr') hQr') hQr')
  rw [mul_div_cancel_right₀ _ hQr, mul_div_cancel_right₀ _ hQr'] at ht_lhs
  refine ht_lhs.congr' ?_
  filter_upwards [hε self_mem_nhdsWithin, hε' self_mem_nhdsWithin,
    ht_den.eventually_ne hQr, ht_den'.eventually_ne hQr',
    ht_num'.eventually_ne (mul_ne_zero (sub_ne_zero.mpr hZr') hQr')] with
    n hε_pos hε'_pos hQ_ne hQ'_ne hZQ'_ne
  have hm_pos : μ.real (Metric.ball r (ε n)) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos μ r hε_pos).ne' measure_ball_lt_top.ne).ne'
  have hm'_pos : μ.real (Metric.ball r' (ε' n)) ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos μ r' hε'_pos).ne' measure_ball_lt_top.ne).ne'
  have h1 := swap_mass_ratio_eq (h_bal n) ?_ ?_ ?_
  · simp only [setAverage_eq, smul_eq_mul, inv_mul_eq_div] at hQ_ne hQ'_ne hZQ'_ne ⊢
    rw [div_div_div_cancel_right₀ hm_pos, div_div_div_cancel_right₀ hm'_pos]
    exact h1.symm
  · intro h0; apply hZQ'_ne; rw [setAverage_eq, smul_eq_mul, h0, mul_zero]
  · intro h0; apply hQ_ne; rw [setAverage_eq, smul_eq_mul, h0, mul_zero]
  · intro h0; apply hQ'_ne; rw [setAverage_eq, smul_eq_mul, h0, mul_zero]

/-- Existence of sub-target points in $(\D_h^\star)^c$ when $\mu_Q(\{Z^\star > X\}) > 0$
and $Z_0 < X$. -/
theorem exists_below_target_in_bathtub {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X z0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn C : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) (hz0 : z0 < X)
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (h_above : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r})
    (htarget : MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C)
      (bathtubNeg P N p Zn z0 C)) :
    {r' ∈ (bathtubHoldout P N p z0 C)ᶜ | optLocalAccuracy P N p r' < X}.Nonempty := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hZ := measurable_optLocalAccuracy hPm hNm p
  have hA_m : MeasurableSet {r | X < optLocalAccuracy P N p r} :=
    measurableSet_lt measurable_const hZ
  have hD_m := (measurableSet_bathtubHoldout hPm hNm p z0 hC_meas).compl
  have hAD : {r | X < optLocalAccuracy P N p r} ⊆ (bathtubHoldout P N p z0 C)ᶜ := fun r hr ↦
    (compl_bathtubHoldout_eq_diff P N p z0 C).symm ▸ ⟨hz0.le.trans (le_of_lt (mem_ofPred.mp hr)),
      fun hrC ↦ by linarith [mem_ofPred.mp hr, mem_thresholdLevelSet_iff.mp (hC_sub hrC)]⟩
  have hint := integrable_optAccuracy_sub hP hN hp0 hp1 X
  have hA_pos := setIntegral_mul_mixtureDensity_pos hP hN hp0 hp1 hA_m h_above
    hint.integrableOn fun r hr ↦ sub_pos.mpr (mem_ofPred.mp hr)
  have hD_eq : (∫ r in (bathtubHoldout P N p z0 C)ᶜ,
      (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) = 0 := by
    rw [← bathtub_accuracy_sub_integral_eq hP hN hPm hNm hp0 hp1 hsplit z0 hC_meas X,
      meetsAccuracyTarget_iff.mp htarget, sub_self]
  by_contra h_empty; rw [not_nonempty_iff_eq_empty] at h_empty
  have h_nn : 0 ≤ ∫ r in (bathtubHoldout P N p z0 C)ᶜ \ {r | X < optLocalAccuracy P N p r},
      (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (hD_m.diff hA_m), ae_restrict_of_ae hQ.ae_nonneg]
      with r hr hQr
    exact mul_nonneg (sub_nonneg.mpr
      (not_lt.mp fun hlt ↦ eq_empty_iff_forall_notMem.mp h_empty r ⟨hr.1, hlt⟩)) hQr
  have h_add := setIntegral_union disjoint_sdiff_self_right (hD_m.diff hA_m)
    hint.integrableOn hint.integrableOn
  rw [union_sdiff_cancel hAD] at h_add; linarith

/-- Section 5 validation (Fig. `fig:swapderiv`): $\delta \H / \delta \mathbf{r} \ge 1$ on
$\D_h^\star$ (and $> 1$ when $Z^\star < Z_0$). -/
theorem setPartialDerivative_ge_one_of_bathtub {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X z0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn C : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) (hz0 : z0 < X)
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (h_above : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r})
    (htarget : MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C)
      (bathtubNeg P N p Zn z0 C)) {r : Ω} (hr : r ∈ bathtubHoldout P N p z0 C) :
    1 ≤ setPartialDerivative P N p X (bathtubHoldout P N p z0 C)ᶜ r ∧
      (optLocalAccuracy P N p r < z0 →
        1 < setPartialDerivative P N p X (bathtubHoldout P N p z0 C)ᶜ r) := by
  have hr_le : optLocalAccuracy P N p r ≤ z0 := (mem_bathtubHoldout_iff.mp hr).elim le_of_lt
    fun hC ↦ (mem_thresholdLevelSet_iff.mp (hC_sub hC)).le
  obtain ⟨r0, hr0_D, hr0_lt⟩ := exists_below_target_in_bathtub hP hN hPm hNm hp0 hp1
    hsplit hz0 hC_sub hC_meas h_above htarget
  have hratio : (X - optLocalAccuracy P N p r) / (X - z0) ≤
      setPartialDerivative P N p X (bathtubHoldout P N p z0 C)ᶜ r := by
    rw [setPartialDerivative_apply]
    refine le_csInf ⟨optPointSwapDerivative P N p X r r0, r0, hr0_D, hr0_lt, rfl⟩ ?_
    rintro v ⟨r', hr'_D, hr'_lt, rfl⟩
    rw [optPointSwapDerivative_apply]; rw [compl_bathtubHoldout_eq_diff] at hr'_D
    rw [show (optLocalAccuracy P N p r - X) / (optLocalAccuracy P N p r' - X) =
      (X - optLocalAccuracy P N p r) / (X - optLocalAccuracy P N p r') by
        rw [← neg_div_neg_eq]; ring_nf]
    exact div_le_div_of_nonneg_left (by linarith) (sub_pos.mpr hr'_lt)
      (by linarith [mem_ofPred.mp hr'_D.1])
  exact ⟨((one_le_div (sub_pos.mpr hz0)).mpr (by linarith)).trans hratio,
    fun hlt ↦ ((one_lt_div (sub_pos.mpr hz0)).mpr (by linarith)).trans_le hratio⟩

/-- Strict Section 5 validation: $\delta \H / \delta \mathbf{r} > 1$ when $Z^\star < Z_0$. -/
theorem setPartialDerivative_gt_one_of_bathtub {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X z0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn C : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) (hz0 : z0 < X)
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (h_above : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r})
    (htarget : MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C)
      (bathtubNeg P N p Zn z0 C)) {r : Ω} (hr_lt : optLocalAccuracy P N p r < z0) :
    1 < setPartialDerivative P N p X (bathtubHoldout P N p z0 C)ᶜ r :=
  (setPartialDerivative_ge_one_of_bathtub hP hN hPm hNm hp0 hp1 hsplit hz0 hC_sub hC_meas
    h_above htarget (mem_bathtubHoldout_iff.mpr (Or.inl hr_lt))).2 hr_lt

/-- Section 5 validation (Fig. `fig:swapderiv`): $\log(\delta \H / \delta \mathbf{r}) \ge 0$
on $\D_h^\star$ (and $> 0$ when $Z^\star < Z_0$). -/
theorem log_setPartialDerivative_nonneg_of_bathtub {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X z0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn C : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) (hz0 : z0 < X)
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (h_above : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r})
    (htarget : MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C)
      (bathtubNeg P N p Zn z0 C)) {r : Ω} (hr : r ∈ bathtubHoldout P N p z0 C) :
    0 ≤ Real.log (setPartialDerivative P N p X (bathtubHoldout P N p z0 C)ᶜ r) ∧
      (optLocalAccuracy P N p r < z0 →
        0 < Real.log (setPartialDerivative P N p X (bathtubHoldout P N p z0 C)ᶜ r)) :=
  have h := setPartialDerivative_ge_one_of_bathtub hP hN hPm hNm hp0 hp1 hsplit hz0 hC_sub hC_meas
    h_above htarget hr
  ⟨Real.log_nonneg h.1, fun hlt ↦ Real.log_pos (h.2 hlt)⟩

/-- Strict Section 5 validation: $0 < \log(\delta \H / \delta \mathbf{r})$ when
$Z^\star < Z_0$. -/
theorem log_setPartialDerivative_pos_of_bathtub {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X z0 : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn C : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) (hz0 : z0 < X)
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (h_above : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r})
    (htarget : MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C)
      (bathtubNeg P N p Zn z0 C)) {r : Ω} (hr_lt : optLocalAccuracy P N p r < z0) :
    0 < Real.log (setPartialDerivative P N p X (bathtubHoldout P N p z0 C)ᶜ r) :=
  Real.log_pos (setPartialDerivative_gt_one_of_bathtub hP hN hPm hNm hp0 hp1 hsplit hz0 hC_sub
    hC_meas h_above htarget hr_lt)

private lemma ae_mixtureDensity_zero_on_null {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Set Ω} (hS : MeasurableSet S) (h0 : mixtureMeasure μ P N p S = 0) :
    ∀ᵐ r ∂μ, r ∈ S → mixtureDensity P N p r = 0 := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  exact (ae_restrict_iff' hS).mp ((integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_ae hQ.ae_nonneg) hQ.integrable.integrableOn).mp
      (by rw [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 hS, measureReal_def, h0,
        ENNReal.toReal_zero]))

private lemma setIntegral_localAccuracy_sub_congr {μ : Measure Ω} {P N : Ω → ℝ} {p X : ℝ}
    {DP₁ DN₁ DP₂ DN₂ S : Set Ω} (hS : MeasurableSet S)
    (h_agree : ∀ r ∈ S, (r ∈ DP₁ ↔ r ∈ DP₂) ∧ (r ∈ DN₁ ↔ r ∈ DN₂)) :
    (∫ r in S, (localAccuracy P N p DP₁ DN₁ r - X) * mixtureDensity P N p r ∂μ) =
      ∫ r in S, (localAccuracy P N p DP₂ DN₂ r - X) * mixtureDensity P N p r ∂μ :=
  setIntegral_congr_fun hS fun r hr ↦ by
    rw [localAccuracy_eq_of_iff (h_agree r hr).1 (h_agree r hr).2]

/-- Appendix C (Eq. `\eqref{eq:class_swap}`): swapping $B \subseteq \D_P \cup \D_N$ shifts the
accuracy integral by $-\int_B (2 Z - 1) Q\,d\mu$. -/
theorem class_swap_identity {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN B : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) (hB : MeasurableSet B)
    (hB_sub : B ⊆ DP ∪ DN) (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0) :
    (∫ r in ((DP \ B) ∪ (B ∩ DN)) ∪ ((DN \ B) ∪ (B ∩ DP)),
        (localAccuracy P N p ((DP \ B) ∪ (B ∩ DN)) ((DN \ B) ∪ (B ∩ DP)) r - X) *
          mixtureDensity P N p r ∂μ) -
      (∫ r in DP ∪ DN, (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r ∂μ) =
      -∫ r in B, (2 * localAccuracy P N p DP DN r - 1) * mixtureDensity P N p r ∂μ := by
  let DPs := (DP \ B) ∪ (B ∩ DN); let DNs := (DN \ B) ∪ (B ∩ DP)
  have h1 := integrable_localAccuracy_sub hP hN hp0 hp1
    ((hDP.diff hB).union (hB.inter hDN)) ((hDN.diff hB).union (hB.inter hDP)) X
  have h2 := integrable_localAccuracy_sub hP hN hp0 hp1 hDP hDN X
  rw [class_swap_union_eq, ← integral_sub h1.integrableOn h2.integrableOn]
  have hae_Q0 := ae_restrict_of_ae (μ := μ) (s := DP ∪ DN)
    (ae_mixtureDensity_zero_on_null hP hN hp0 hp1 (hDP.inter hDN) h_inter)
  have h_ae : ∀ᵐ r ∂μ.restrict (DP ∪ DN),
      ((localAccuracy P N p DPs DNs r - X) * mixtureDensity P N p r -
        (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r) = B.indicator
      (fun x ↦ -(2 * localAccuracy P N p DP DN x - 1) * mixtureDensity P N p x) r := by
    filter_upwards [ae_restrict_mem (hDP.union hDN), hae_Q0,
      ae_restrict_of_ae hP.ae_nonneg, ae_restrict_of_ae hN.ae_nonneg] with r hm hn hrP hrN
    by_cases hi : r ∈ DP ∩ DN
    · by_cases hrB : r ∈ B <;> [rw [indicator_of_mem hrB, hn hi];
        rw [indicator_of_notMem hrB, hn hi]] <;> ring
    · rw [show (localAccuracy P N p DPs DNs r - X) * mixtureDensity P N p r -
          (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r =
          (localAccuracy P N p DPs DNs r - localAccuracy P N p DP DN r) *
            mixtureDensity P N p r by ring,
        class_swap_pointwise_mul hp0 hp1 hrP hrN hm hi]
  rw [integral_congr_ae h_ae, setIntegral_indicator hB, inter_eq_self_of_subset_right hB_sub,
    ← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun r ↦ by ring)

/-- Appendix C (Eq. `\eqref{eq:class_swap}`, `+` branch): moving $B' \subseteq (\D_P \cup \D_N)
\setminus B$ into hold-out gives $\int_B (2Z - 1)Q + \int_{B'} (Z - X)Q = 0$. -/
theorem class_swap_identity_add {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN B B' : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) (hB : MeasurableSet B)
    (hB' : MeasurableSet B') (hB_sub : B ⊆ DP ∪ DN) (hB'_sub : B' ⊆ (DP ∪ DN) \ B)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (htarget : MeetsAccuracyTarget μ P N p X DP DN)
    (htarget' : MeetsAccuracyTarget μ P N p X (((DP \ B) ∪ (B ∩ DN)) \ B')
      (((DN \ B) ∪ (B ∩ DP)) \ B')) :
    (∫ r in B, (2 * localAccuracy P N p DP DN r - 1) * mixtureDensity P N p r ∂μ) +
      (∫ r in B', (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r ∂μ) = 0 := by
  let DPs := (DP \ B) ∪ (B ∩ DN); let DNs := (DN \ B) ∪ (B ∩ DP)
  have hDPs := (hDP.diff hB).union (hB.inter hDN); have hDNs := (hDN.diff hB).union (hB.inter hDP)
  have h_sw := class_swap_identity hP hN hp0 hp1 hDP hDN hB hB_sub h_inter (X := X)
  rw [class_swap_union_eq, accuracy_sub_eq_zero hP hN hp0 hp1 hDP hDN h_inter htarget, sub_zero]
    at h_sw
  have h0' := accuracy_sub_eq_zero hP hN hp0 hp1 (hDPs.diff hB') (hDNs.diff hB')
    (measure_mono_null (inter_subset_inter sdiff_subset sdiff_subset)
      (by rwa [class_swap_inter_eq])) htarget'
  rw [← union_sdiff_distrib, class_swap_union_eq] at h0'
  have h_ag := setIntegral_localAccuracy_sub_congr (μ := μ) (P := P) (N := N) (p := p) (X := X)
    ((hDP.union hDN).diff hB') (DP₁ := DPs \ B') (DN₁ := DNs \ B') (DP₂ := DPs) (DN₂ := DNs)
    fun r hr ↦ ⟨⟨fun h ↦ h.1, fun h ↦ ⟨h, hr.2⟩⟩, ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr.2⟩⟩⟩
  have hint := integrable_localAccuracy_sub hP hN hp0 hp1 hDPs hDNs X
  have h_sp := setIntegral_union (s := (DP ∪ DN) \ B') (t := B') disjoint_sdiff_self_left hB'
    hint.integrableOn hint.integrableOn
  rw [sdiff_union_of_subset (hB'_sub.trans sdiff_subset), ← h_ag, h0', zero_add] at h_sp
  have h_B' := setIntegral_localAccuracy_sub_congr (μ := μ) (P := P) (N := N) (p := p) (X := X)
    hB' (DP₁ := DPs) (DN₁ := DNs) (DP₂ := DP) (DN₂ := DN) fun r hr ↦ by
      have := (hB'_sub hr).2; simp only [DPs, DNs, mem_union, Set.mem_sdiff, mem_inter_iff]; tauto
  linarith

/-- Appendix C (Eq. `\eqref{eq:class_swap}`, `-` branch): moving $B' = B'_P \cup B'_N \subseteq
(\D_P \cup \D_N)^c$ from hold-out gives $\int_B (2Z - 1)Q - \int_{B'} (Z' - X)Q = 0$. -/
theorem class_swap_identity_sub {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN B B' BP' BN' : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) (hB : MeasurableSet B)
    (hBP' : MeasurableSet BP') (hBN' : MeasurableSet BN') (hB_sub : B ⊆ DP ∪ DN)
    (h_part : BP' ∪ BN' = B') (hB'_sub : B' ⊆ (DP ∪ DN)ᶜ)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (h_inter_B' : mixtureMeasure μ P N p (BP' ∩ BN') = 0)
    (htarget : MeetsAccuracyTarget μ P N p X DP DN)
    (htarget' : MeetsAccuracyTarget μ P N p X (((DP \ B) ∪ (B ∩ DN)) ∪ BP')
      (((DN \ B) ∪ (B ∩ DP)) ∪ BN')) :
    (∫ r in B, (2 * localAccuracy P N p DP DN r - 1) * mixtureDensity P N p r ∂μ) -
      (∫ r in B', (localAccuracy P N p (((DP \ B) ∪ (B ∩ DN)) ∪ BP')
        (((DN \ B) ∪ (B ∩ DP)) ∪ BN') r - X) * mixtureDensity P N p r ∂μ) = 0 := by
  let DPs := (DP \ B) ∪ (B ∩ DN); let DNs := (DN \ B) ∪ (B ∩ DP)
  have hDPs := (hDP.diff hB).union (hB.inter hDN); have hDNs := (hDN.diff hB).union (hB.inter hDP)
  have h_disj : Disjoint (DPs ∪ DNs) B' :=
    class_swap_union_eq DP DN B ▸ subset_compl_iff_disjoint_left.mp hB'_sub
  have h_inter' : mixtureMeasure μ P N p ((DPs ∪ BP') ∩ (DNs ∪ BN')) = 0 := by
    refine measure_mono_null (fun r ⟨h1, h2⟩ ↦ ?_) (class_swap_inter_eq DP DN B ▸
      measure_union_null h_inter h_inter_B')
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl ⟨h1, h2⟩
    · exact (h_disj.le_bot ⟨Or.inl h1, h_part ▸ Or.inr h2⟩).elim
    · exact (h_disj.le_bot ⟨Or.inr h2, h_part ▸ Or.inl h1⟩).elim
    · exact Or.inr ⟨h1, h2⟩
  have h_sw := class_swap_identity hP hN hp0 hp1 hDP hDN hB hB_sub h_inter (X := X)
  rw [accuracy_sub_eq_zero hP hN hp0 hp1 hDP hDN h_inter htarget, sub_zero] at h_sw
  have h0' := accuracy_sub_eq_zero hP hN hp0 hp1 (hDPs.union hBP') (hDNs.union hBN')
    h_inter' htarget'
  have h_u : (DPs ∪ BP') ∪ (DNs ∪ BN') = (DPs ∪ DNs) ∪ B' := by
    rw [← h_part]; ext r; simp only [mem_union]; tauto
  have hint' := integrable_localAccuracy_sub hP hN hp0 hp1 (hDPs.union hBP') (hDNs.union hBN') X
  have h_sp := setIntegral_union h_disj (h_part ▸ hBP'.union hBN')
    hint'.integrableOn hint'.integrableOn
  rw [← h_u, h0'] at h_sp
  have h_ag := setIntegral_localAccuracy_sub_congr (μ := μ) (P := P) (N := N) (p := p) (X := X)
    (hDPs.union hDNs) (DP₁ := DPs ∪ BP') (DN₁ := DNs ∪ BN') (DP₂ := DPs) (DN₂ := DNs)
    fun r hr ↦
      have hn : r ∉ B' := fun h ↦ h_disj.le_bot ⟨hr, h⟩
      ⟨⟨fun h ↦ h.elim id fun h1 ↦ (hn (h_part ▸ Or.inl h1)).elim, Or.inl⟩,
        ⟨fun h ↦ h.elim id fun h1 ↦ (hn (h_part ▸ Or.inr h1)).elim, Or.inl⟩⟩
  linarith

/-- Whenever $1/2 < Z(\mathbf{r})$ on $B$ and $\mu_Q(B) > 0$, $\int_B (2Z - 1)Q\,d\mu > 0$. -/
theorem class_swap_pos_of_half_lt {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN B : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) (hB : MeasurableSet B)
    (h_gt : ∀ r ∈ B, 1 / 2 < localAccuracy P N p DP DN r)
    (hB_pos : 0 < mixtureMeasure μ P N p B) :
    0 < ∫ r in B, (2 * localAccuracy P N p DP DN r - 1) * mixtureDensity P N p r ∂μ := by
  refine setIntegral_mul_mixtureDensity_pos hP hN hp0 hp1 hB hB_pos ?_
    fun r hr ↦ by linarith [h_gt r hr]
  refine setIntegral_mul_mixtureDensity hP hN hp0 hp1
    (((aemeasurable_localAccuracy hP.aemeasurable hN.aemeasurable p hDP hDN).const_mul 2).sub
      aemeasurable_const) ⟨3, ?_⟩ B
  filter_upwards [hP.ae_nonneg, hN.ae_nonneg,
    optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r hrP hrN h_opt
  have h1 := localAccuracy_nonneg_of_densities hp0 hp1 DP DN hrP hrN
  have h2 := (localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN hrP hrN).trans h_opt
  simp only [Pi.sub_apply]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Under $1/2 < Z$ on $B$ with $\mu_Q(B) > 0$, preserving target accuracy in the `+` branch
forces strictly positive hold-out growth $\mu_Q(B') > 0$. -/
theorem class_swap_add_grows_holdout {μ : Measure Ω} {P N : Ω → ℝ} (hP : IsProbDensity μ P)
    (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {DP DN B B' : Set Ω}
    (hDP : MeasurableSet DP) (hDN : MeasurableSet DN) (hB : MeasurableSet B)
    (hB' : MeasurableSet B') (hB_sub : B ⊆ DP ∪ DN) (hB'_sub : B' ⊆ (DP ∪ DN) \ B)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (htarget : MeetsAccuracyTarget μ P N p X DP DN)
    (htarget' : MeetsAccuracyTarget μ P N p X (((DP \ B) ∪ (B ∩ DN)) \ B')
      (((DN \ B) ∪ (B ∩ DP)) \ B')) (h_gt : ∀ r ∈ B, 1 / 2 < localAccuracy P N p DP DN r)
    (hB_pos : 0 < mixtureMeasure μ P N p B) : 0 < (mixtureMeasure μ P N p).real B' := by
  have h_pos := class_swap_pos_of_half_lt hP hN hp0 hp1 hDP hDN hB h_gt hB_pos
  have h_id := class_swap_identity_add hP hN hp0 hp1 hDP hDN hB hB' hB_sub hB'_sub h_inter
    htarget htarget'
  by_contra hle
  have h0 : (mixtureMeasure μ P N p).real B' = 0 := le_antisymm (not_lt.mp hle) measureReal_nonneg
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hQ.ae_nonneg)
    hQ.integrable.integrableOn).mp
    (by rwa [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 hB'])
  have hint0 : (∫ r in B', (localAccuracy P N p DP DN r - X) * mixtureDensity P N p r ∂μ) = 0 :=
    integral_eq_zero_of_ae (hae.mono fun r hr ↦ by dsimp at hr ⊢; rw [hr, mul_zero])
  linarith

/-- Under $1/2 < Z$ on $B$ with $\mu_Q(B) > 0$, removing hold-out $B'$ with $Z' < X$ (`-` branch)
cannot preserve target accuracy. -/
theorem class_swap_sub_impossible_of_half_lt {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {DP DN B B' BP' BN' : Set Ω} (hDP : MeasurableSet DP) (hDN : MeasurableSet DN)
    (hB : MeasurableSet B) (hBP' : MeasurableSet BP') (hBN' : MeasurableSet BN')
    (hB_sub : B ⊆ DP ∪ DN) (h_part : BP' ∪ BN' = B') (hB'_sub : B' ⊆ (DP ∪ DN)ᶜ)
    (h_inter : mixtureMeasure μ P N p (DP ∩ DN) = 0)
    (h_inter_B' : mixtureMeasure μ P N p (BP' ∩ BN') = 0)
    (htarget : MeetsAccuracyTarget μ P N p X DP DN)
    (htarget' : MeetsAccuracyTarget μ P N p X (((DP \ B) ∪ (B ∩ DN)) ∪ BP')
      (((DN \ B) ∪ (B ∩ DP)) ∪ BN')) (h_gt : ∀ r ∈ B, 1 / 2 < localAccuracy P N p DP DN r)
    (hB_pos : 0 < mixtureMeasure μ P N p B)
    (hB'_lt : ∀ r ∈ B', localAccuracy P N p (((DP \ B) ∪ (B ∩ DN)) ∪ BP')
      (((DN \ B) ∪ (B ∩ DP)) ∪ BN') r < X) : False := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have h_pos := class_swap_pos_of_half_lt hP hN hp0 hp1 hDP hDN hB h_gt hB_pos
  have h_id := class_swap_identity_sub hP hN hp0 hp1 hDP hDN hB hBP' hBN' hB_sub h_part hB'_sub
    h_inter h_inter_B' htarget htarget'
  have h_np : (∫ r in B', (localAccuracy P N p (((DP \ B) ∪ (B ∩ DN)) ∪ BP')
      (((DN \ B) ∪ (B ∩ DP)) ∪ BN') r - X) * mixtureDensity P N p r ∂μ) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem (h_part ▸ hBP'.union hBN'),
      ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hB'_lt r hr]) hQr
  linarith

end SwapAndClassSwap

end Papers.arxiv_2202_00494
