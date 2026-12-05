module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Wang, Zheng Chen, Han Wang, Jun Li,
   "Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target",
   arXiv:2201.02021v1, https://arxiv.org/abs/2201.02021, DOI: https://doi.org/10.2514/1.G006666.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02021.ParameterizedSystem

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pendulum Half-Period Symmetry, Sign Properties, `(1, π/6)`, and Figure-8 Loops

This module analyzes the pendulum dynamics `(ξ, η, ψ)` of the parameterized system
Eq. and Eq. for `α > 0` and `β ∈ (0, π)`,
establishes half-period `s₁` symmetry, `2 s₁` periodicity, strict positivity `paramD > 0` on
`(0, s₁ / 2]`, and proves the two analytical obstruction families to `Lemma \ref{LE:r_sigma_in_F}`:

* At `(1, π / 6)`, `paramXi 1 (π / 6) s₁ < 0`, `paramD 1 (π / 6) s₁ < 0`, and there exists
  `t* ∈ (0, s₁)` with `paramCosSigma 1 (π / 6) t* = -1` before any `cos Σ = 1`.
* By quantitative Grönwall continuity of `β ↦ paramXi 1 β (halfPeriod 1 β)` on `[π / 6, π / 2]`
  and `paramXi 1 (π / 2) s₁ > 0`, there exists a figure-8 parameter `β* ∈ (π / 6, π / 2)` with
  `paramXi 1 β* s₁ = 0`, `paramR 1 β* (k * s₁) = 0`, `0 < paramR 1 β* t → |cos Σ| < 1`, and
  `cos Σ(t, 1, β*) ≠ 1` wherever `0 < paramR 1 β* t`.

## Main declarations

* `Papers.arxiv_2201_02021.halfMidTime`, `Papers.arxiv_2201_02021.halfPeriod`:
  first hitting time `s_m` of `ψ = -π` and half-period `s₁ = 2 s_m`.
* `Papers.arxiv_2201_02021.paramD_pos_on_Ioc_halfMidTime`,
  `Papers.arxiv_2201_02021.paramCosSigma_ne_one_on_Ioc_halfPeriod`,
  `Papers.arxiv_2201_02021.paramCosSigma_ne_one_on_Ioo_halfPeriod`:
  positivity of `D` on `(0, s₁ / 2]`, `cos Σ ≠ 1` on `(0, s₁]` where `R > 0`, and on `(0, s₁)`.
* `Papers.arxiv_2201_02021.paramXi_one_pi_div_six_halfPeriod_neg`,
  `Papers.arxiv_2201_02021.exists_paramCosSigma_eq_neg_one_one_pi_div_six`:
  look-angle reversal `cos Σ = -1` along `(1, π / 6)` on `(0, s₁)`.
* `Papers.arxiv_2201_02021.continuousAt_halfMidTime`,
  `Papers.arxiv_2201_02021.continuousAt_paramXi_halfPeriod`:
  continuity of `halfMidTime` and `ξ(s₁)` with respect to `β`.
* `Papers.arxiv_2201_02021.exists_figure8_beta`:
  existence and global loop properties of the figure-8 parameter `β* ∈ (π / 6, π / 2)`.

## Source correspondence

* `main.tex` (, ,
  , Appendix ):
  `halfMidTime`, `halfPeriod`, `paramD_pos_on_Ioc_halfMidTime`,
  `exists_paramCosSigma_eq_neg_one_one_pi_div_six`, `exists_figure8_beta`.

## Formalization notes

None in this module; the implications for `Lemma \ref{LE:r_sigma_in_F}` and `T(α, β)` are
recorded in downstream modules and `Papers/arxiv_2201_02021/README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_02021

private lemma icc_sub_ici {a b : ℝ} (ha : 0 ≤ a) : Icc a b ⊆ Ici 0 :=
  fun _ h ↦ ha.trans h.1

private lemma hasDerivAt_const_add_comp {f : ℝ → ℝ} {f' c s : ℝ}
    (hf : HasDerivAt f f' (c + s)) : HasDerivAt (fun x ↦ f (c + x)) f' s :=
  ((hf.comp s ((hasDerivAt_id s).const_add c)).congr_deriv (mul_one f')).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_const_sub_comp {f : ℝ → ℝ} {f' c s : ℝ}
    (hf : HasDerivAt f f' (c - s)) : HasDerivAt (fun x ↦ f (c - x)) (-f') s :=
  ((hf.comp s ((hasDerivAt_id s).const_sub c)).congr_deriv (by ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

/-! ### Half-Mid-Time, Half-Period, and Pendulum Monotonicity -/

/-- First positive time at which `paramPsi α β t = -π`. -/
noncomputable def halfMidTime (α β : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ paramPsi α β t = -Real.pi}

/-- Half-period `s₁(α, β) = 2 * halfMidTime α β`. -/
noncomputable def halfPeriod (α β : ℝ) : ℝ :=
  2 * halfMidTime α β

lemma halfMidTime_def (α β : ℝ) :
    halfMidTime α β = sInf {t : ℝ | 0 ≤ t ∧ paramPsi α β t = -Real.pi} := by rfl

lemma halfPeriod_def (α β : ℝ) : halfPeriod α β = 2 * halfMidTime α β := by rfl

theorem paramPsi_lt_zero {α β t : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) (ht : 0 ≤ t) :
    paramPsi α β t < 0 := by
  by_contra! hge
  have h0_mem : (0 : ℝ) ∈ Icc (paramPsi α β 0) (paramPsi α β t) := by
    rw [paramPsi_zero]; exact ⟨by linarith [hβ.1], hge⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht
    ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self) h0_mem
  have heta := paramEta_sq_eq (β := β) hα.ne' hs.1
  rw [hs0, Real.cos_zero] at heta
  have hcos : Real.cos β < 1 := by
    simpa [Real.cos_zero] using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hβ.1.le, hβ.2.le⟩ hβ.1
  have hsq : 0 ≤ paramEta α β s ^ 2 := sq_nonneg _
  rw [heta] at hsq
  have hnum : 2 * (Real.cos β - 1) / α < 0 := div_neg_of_neg_of_pos (by linarith) hα
  linarith

theorem paramPsi_le_neg_beta {α β t : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (ht : 0 ≤ t) :
    paramPsi α β t ≤ -β := by
  have hlt0 := paramPsi_lt_zero hα hβ ht
  by_contra! hgt
  have hneg : -paramPsi α β t ∈ Ioo 0 β := ⟨by linarith, by linarith⟩
  have hcos : Real.cos β < Real.cos (-paramPsi α β t) :=
    Real.strictAntiOn_cos ⟨hneg.1.le, hneg.2.le.trans hβ.2.le⟩ ⟨hβ.1.le, hβ.2.le⟩ hneg.2
  rw [Real.cos_neg] at hcos
  have heta := paramEta_sq_eq (β := β) hα.ne' ht
  have hsq : 0 ≤ paramEta α β t ^ 2 := sq_nonneg _
  rw [heta] at hsq
  have hnum : 2 * (Real.cos β - Real.cos (paramPsi α β t)) / α < 0 :=
    div_neg_of_neg_of_pos (by linarith) hα
  linarith

private lemma neg_sin_paramPsi_pos_of_Ioo {ψ : ℝ} (hψ : ψ ∈ Ioo (-Real.pi) 0) :
    0 < -Real.sin ψ := by
  have hneg : -ψ ∈ Ioo 0 Real.pi := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
  simpa [Real.sin_neg] using Real.sin_pos_of_pos_of_lt_pi hneg.1 hneg.2

theorem exists_paramPsi_eq_neg_pi {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    ∃ t > 0, paramPsi α β t = -Real.pi := by
  by_contra! hne
  have hgt_neg_pi : ∀ t ≥ 0, -Real.pi < paramPsi α β t := by
    intro t ht
    by_contra! hle
    have hmem : -Real.pi ∈ Icc (paramPsi α β t) (paramPsi α β 0) := by
      rw [paramPsi_zero]; exact ⟨hle, by linarith [hβ.2]⟩
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' ht
      ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self) hmem
    have hs_pos : 0 < s := by
      rcases eq_or_lt_of_le hs.1 with rfl | hpos
      · rw [paramPsi_zero] at hs_eq; linarith [hβ.2]
      · exact hpos
    exact hne s hs_pos hs_eq
  have hpsi_rng : ∀ t ≥ 0, paramPsi α β t ∈ Ioo (-Real.pi) 0 := fun t ht ↦
    ⟨hgt_neg_pi t ht, paramPsi_lt_zero hα hβ ht⟩
  have heta_pos_1 : 0 < paramEta α β 1 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((continuousOn_paramEta α β).mono Icc_subset_Ici_self)
      (fun s hs ↦ paramEta_hasDerivAt α β hs.1)
      ((Real.continuous_sin.comp_continuousOn
        ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self)).neg.intervalIntegrable_of_Icc
        zero_le_one)
    rw [paramEta_zero, sub_zero] at hftc
    rw [← hftc]
    exact intervalIntegral.integral_pos zero_lt_one
      (Real.continuous_sin.comp_continuousOn
        ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self)).neg
      (fun s hs ↦ (neg_sin_paramPsi_pos_of_Ioo (hpsi_rng s hs.1.le)).le)
      ⟨0, ⟨le_rfl, zero_le_one⟩, neg_sin_paramPsi_pos_of_Ioo (hpsi_rng 0 le_rfl)⟩
  have heta_ge : ∀ t ≥ 1, paramEta α β 1 ≤ paramEta α β t := by
    intro t ht
    have hpsi_c : ContinuousOn (fun s ↦ -Real.sin (paramPsi α β s)) (Icc 1 t) :=
      (Real.continuous_sin.comp_continuousOn
        ((continuousOn_paramPsi α β).mono (icc_sub_ici zero_le_one))).neg
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      ((continuousOn_paramEta α β).mono (icc_sub_ici zero_le_one))
      (fun s hs ↦ paramEta_hasDerivAt α β (by linarith [hs.1]))
      (hpsi_c.intervalIntegrable_of_Icc ht)
    have hint_nn : 0 ≤ ∫ s in (1 : ℝ)..t, -Real.sin (paramPsi α β s) :=
      intervalIntegral.integral_nonneg ht fun s hs ↦
        (neg_sin_paramPsi_pos_of_Ioo (hpsi_rng s (by linarith [hs.1]))).le
    linarith
  let T : ℝ := 1 + (paramPsi α β 1 + Real.pi + 1) / (α * paramEta α β 1)
  have h1_lt_T : 1 < T := by
    have hnum : 0 < paramPsi α β 1 + Real.pi + 1 := by linarith [hgt_neg_pi 1 zero_le_one]
    have hden : 0 < α * paramEta α β 1 := mul_pos hα heta_pos_1
    have hdiv : 0 < (paramPsi α β 1 + Real.pi + 1) / (α * paramEta α β 1) := div_pos hnum hden
    linarith
  have heta_int : IntervalIntegrable (fun s ↦ -α * paramEta α β s) volume 1 T :=
    (continuousOn_const.mul
      ((continuousOn_paramEta α β).mono (icc_sub_ici zero_le_one))).intervalIntegrable_of_Icc
      h1_lt_T.le
  have hftc_psi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1_lt_T.le
    ((continuousOn_paramPsi α β).mono (icc_sub_ici zero_le_one))
    (fun s hs ↦ paramPsi_hasDerivAt α β (by linarith [hs.1])) heta_int
  have hle_int : (∫ s in (1 : ℝ)..T, -α * paramEta α β s) ≤
      ∫ _ in (1 : ℝ)..T, (-α * paramEta α β 1) :=
    intervalIntegral.integral_mono_on h1_lt_T.le heta_int intervalIntegrable_const
      fun s hs ↦ by nlinarith [heta_ge s hs.1]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
  have hprod : (T - 1) * (-α * paramEta α β 1) = -(paramPsi α β 1 + Real.pi + 1) := by
    dsimp only [T]
    have hden : α * paramEta α β 1 ≠ 0 := (mul_pos hα heta_pos_1).ne'
    field_simp [hden]; ring
  have hT_lt : paramPsi α β T < -Real.pi := by linarith
  have hT_gt := hgt_neg_pi T (by linarith)
  linarith

private lemma halfSet_closed (α β : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ paramPsi α β t = -Real.pi} := by
  have hset : {t : ℝ | 0 ≤ t ∧ paramPsi α β t = -Real.pi} =
      Ici 0 ∩ paramPsi α β ⁻¹' {-Real.pi} := by ext t; simp
  rw [hset]
  exact (continuousOn_paramPsi α β).preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton

private lemma halfMidTime_mem {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    0 ≤ halfMidTime α β ∧ paramPsi α β (halfMidTime α β) = -Real.pi := by
  obtain ⟨t, ht_pos, ht_eq⟩ := exists_paramPsi_eq_neg_pi hα hβ
  exact (halfSet_closed α β).csInf_mem ⟨t, ht_pos.le, ht_eq⟩ ⟨0, fun _ h ↦ h.1⟩

theorem paramPsi_halfMidTime {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    paramPsi α β (halfMidTime α β) = -Real.pi :=
  (halfMidTime_mem hα hβ).2

theorem halfMidTime_pos {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    0 < halfMidTime α β := by
  obtain ⟨hnn, heq⟩ := halfMidTime_mem hα hβ
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · rw [← h0, paramPsi_zero] at heq; linarith [hβ.2]
  · exact hpos

theorem halfPeriod_pos {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    0 < halfPeriod α β := by
  rw [halfPeriod_def]; exact mul_pos two_pos (halfMidTime_pos hα hβ)

theorem halfMidTime_le_of_paramPsi_eq {α β t : ℝ} (ht : 0 ≤ t)
    (hpsi : paramPsi α β t = -Real.pi) : halfMidTime α β ≤ t :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨ht, hpsi⟩

theorem neg_pi_lt_paramPsi_on_Ico_halfMidTime {α β t : ℝ} (hβ : β ∈ Ioo 0 Real.pi)
    (ht : t ∈ Ico 0 (halfMidTime α β)) : -Real.pi < paramPsi α β t := by
  by_contra! hle
  have hmem : -Real.pi ∈ Icc (paramPsi α β t) (paramPsi α β 0) := by
    rw [paramPsi_zero]; exact ⟨hle, by linarith [hβ.2]⟩
  obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' ht.1
    ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self) hmem
  have hle_s := halfMidTime_le_of_paramPsi_eq hs.1 hs_eq
  linarith [ht.2, hs.2]

theorem paramEta_pos_on_Ioc_halfMidTime {α β t : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (ht : t ∈ Ioc 0 (halfMidTime α β)) : 0 < paramEta α β t := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    ((continuousOn_paramEta α β).mono Icc_subset_Ici_self)
    (fun s hs ↦ paramEta_hasDerivAt α β hs.1)
    ((Real.continuous_sin.comp_continuousOn
      ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self)).neg.intervalIntegrable_of_Icc
      ht.1.le)
  rw [paramEta_zero, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_pos ht.1
    (Real.continuous_sin.comp_continuousOn
      ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self)).neg
    (fun s hs ↦ ?_) ⟨0, ⟨le_rfl, ht.1.le⟩, ?_⟩
  · have hs_le : -Real.pi ≤ paramPsi α β s := by
      rcases eq_or_lt_of_le (hs.2.trans ht.2) with h_eq | h_lt
      · rw [h_eq, paramPsi_halfMidTime hα hβ]
      · exact (neg_pi_lt_paramPsi_on_Ico_halfMidTime hβ ⟨hs.1.le, h_lt⟩).le
    have hs_lt0 := paramPsi_lt_zero hα hβ hs.1.le
    have hneg : -paramPsi α β s ∈ Ioc 0 Real.pi := ⟨by linarith, by linarith⟩
    simpa [Real.sin_neg] using Real.sin_nonneg_of_nonneg_of_le_pi hneg.1.le hneg.2
  · rw [paramPsi_zero, Real.sin_neg, neg_neg]
    exact Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2

theorem paramEta_halfMidTime {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    paramEta α β (halfMidTime α β) = Real.sqrt (2 * (Real.cos β + 1) / α) := by
  have hpos := paramEta_pos_on_Ioc_halfMidTime hα hβ ⟨halfMidTime_pos hα hβ, le_rfl⟩
  have heq := paramEta_sq_eq (β := β) hα.ne' (halfMidTime_pos hα hβ).le
  rw [paramPsi_halfMidTime hα hβ, Real.cos_neg, Real.cos_pi] at heq
  rw [← Real.sqrt_sq hpos.le, heq]
  ring_nf

theorem paramPsi_strictAntiOn_halfMidTime {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    StrictAntiOn (paramPsi α β) (Icc 0 (halfMidTime α β)) := by
  intro x hx y hy hxy
  have hη_int : IntervalIntegrable (fun s ↦ -α * paramEta α β s) volume x y :=
    (continuousOn_const.mul
      ((continuousOn_paramEta α β).mono (icc_sub_ici hx.1))).intervalIntegrable_of_Icc hxy.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy.le
    ((continuousOn_paramPsi α β).mono (icc_sub_ici hx.1))
    (fun s hs ↦ paramPsi_hasDerivAt α β (by linarith [hx.1, hs.1])) hη_int
  have hpos : 0 < ∫ s in x..y, α * paramEta α β s := by
    refine intervalIntegral.integral_pos hxy
      (continuousOn_const.mul ((continuousOn_paramEta α β).mono (icc_sub_ici hx.1)))
      (fun s hs ↦ ?_) ⟨(x + y) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · have hs_mem : s ∈ Ioc 0 (halfMidTime α β) :=
        ⟨by linarith [hx.1, hs.1], hs.2.trans hy.2⟩
      exact mul_nonneg hα.le (paramEta_pos_on_Ioc_halfMidTime hα hβ hs_mem).le
    · have hm_mem : (x + y) / 2 ∈ Ioc 0 (halfMidTime α β) :=
        ⟨by linarith [hx.1], by linarith [hy.2]⟩
      exact mul_pos hα (paramEta_pos_on_Ioc_halfMidTime hα hβ hm_mem)
  have hneg : (∫ s in x..y, -α * paramEta α β s) = -(∫ s in x..y, α * paramEta α β s) := by
    have hrew : (fun s ↦ -α * paramEta α β s) = fun s ↦ -(α * paramEta α β s) := by
      ext s; ring
    rw [hrew, intervalIntegral.integral_neg]
  linarith

/-! ### Half-Period Reflection Symmetry, Sign Positivity of `D`, and `cos Σ ≠ 1` -/

private lemma sin_neg_two_pi_sub (x : ℝ) : Real.sin (-2 * Real.pi - x) = -Real.sin x := by
  rw [show -2 * Real.pi - x = -(x + 2 * Real.pi) by ring, Real.sin_neg, Real.sin_add_two_pi]

private lemma cos_neg_two_pi_sub (x : ℝ) : Real.cos (-2 * Real.pi - x) = Real.cos x := by
  rw [show -2 * Real.pi - x = -(x + 2 * Real.pi) by ring, Real.cos_neg, Real.cos_add_two_pi]

private lemma halfPeriod_symm_on_second_half {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    ∀ s ∈ Icc (halfMidTime α β) (halfPeriod α β),
      paramPsi α β s = -2 * Real.pi - paramPsi α β (halfPeriod α β - s) ∧
      paramEta α β s = paramEta α β (halfPeriod α β - s) := by
  let s_m := halfMidTime α β
  let s₁ := halfPeriod α β
  have hs₁ : s₁ = 2 * s_m := halfPeriod_def α β
  have hs_le : s_m ≤ s₁ := by linarith [halfMidTime_pos hα hβ]
  let ψ₂ : ℝ → ℝ := fun s ↦ -2 * Real.pi - paramPsi α β (s₁ - s)
  let η₂ : ℝ → ℝ := fun s ↦ paramEta α β (s₁ - s)
  have hsub_mem : ∀ s ∈ Icc s_m s₁, s₁ - s ∈ Icc 0 s_m := fun s hs ↦
    ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
  have hcont_sub : ContinuousOn (fun s ↦ s₁ - s) (Icc s_m s₁) :=
    (continuous_const.sub continuous_id).continuousOn
  have hψ₂_cont : ContinuousOn ψ₂ (Icc s_m s₁) :=
    continuousOn_const.sub ((continuousOn_paramPsi α β).comp hcont_sub
      (fun s hs ↦ (hsub_mem s hs).1))
  have hη₂_cont : ContinuousOn η₂ (Icc s_m s₁) :=
    (continuousOn_paramEta α β).comp hcont_sub (fun s hs ↦ (hsub_mem s hs).1)
  exact pendulum_eqOn_of_eq hs_le
    ((continuousOn_paramPsi α β).mono (icc_sub_ici (halfMidTime_pos hα hβ).le))
    ((continuousOn_paramEta α β).mono (icc_sub_ici (halfMidTime_pos hα hβ).le))
    hψ₂_cont hη₂_cont
    (by rw [halfPeriod_def, show 2 * halfMidTime α β - s_m = s_m by dsimp only [s_m]; ring,
      paramPsi_halfMidTime hα hβ]; ring)
    (by rw [halfPeriod_def, show 2 * halfMidTime α β - s_m = s_m by dsimp only [s_m]; ring])
    (fun s hs ↦ paramPsi_hasDerivAt α β (lt_of_lt_of_le (halfMidTime_pos hα hβ) hs.1.le))
    (fun s hs ↦ paramEta_hasDerivAt α β (lt_of_lt_of_le (halfMidTime_pos hα hβ) hs.1.le))
    (fun s hs ↦ ((hasDerivAt_const_sub_comp (c := s₁) (s := s)
      (paramPsi_hasDerivAt α β (sub_pos.mpr hs.2))).const_sub (-2 * Real.pi)).congr_deriv
      (by ring))
    (fun s hs ↦ by
      have hd := hasDerivAt_const_sub_comp (c := s₁) (s := s)
        (paramEta_hasDerivAt α β (sub_pos.mpr hs.2))
      refine hd.congr_deriv ?_
      rw [sin_neg_two_pi_sub])

theorem paramPsi_halfPeriod_sub {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : s ∈ Icc 0 (halfPeriod α β)) :
    paramPsi α β (halfPeriod α β - s) = -2 * Real.pi - paramPsi α β s := by
  let s_m := halfMidTime α β
  let s₁ := halfPeriod α β
  have hs₁ : s₁ = 2 * s_m := halfPeriod_def α β
  rcases le_total s s_m with hle | hge
  · have hmem : s₁ - s ∈ Icc s_m s₁ := ⟨by linarith, sub_le_self s₁ hs.1⟩
    have heq := (halfPeriod_symm_on_second_half hα hβ (s₁ - s) hmem).1
    have hsub : s₁ - (s₁ - s) = s := sub_sub_cancel s₁ s
    dsimp only [s₁] at heq hsub
    rw [hsub] at heq
    exact heq
  · have heq := (halfPeriod_symm_on_second_half hα hβ s ⟨hge, hs.2⟩).1
    linarith

theorem paramEta_halfPeriod_sub {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : s ∈ Icc 0 (halfPeriod α β)) :
    paramEta α β (halfPeriod α β - s) = paramEta α β s := by
  let s_m := halfMidTime α β
  let s₁ := halfPeriod α β
  have hs₁ : s₁ = 2 * s_m := halfPeriod_def α β
  rcases le_total s s_m with hle | hge
  · have hmem : s₁ - s ∈ Icc s_m s₁ := ⟨by linarith, sub_le_self s₁ hs.1⟩
    have heq := (halfPeriod_symm_on_second_half hα hβ (s₁ - s) hmem).2
    have hsub : s₁ - (s₁ - s) = s := sub_sub_cancel s₁ s
    dsimp only [s₁] at heq hsub
    rw [hsub] at heq
    exact heq
  · exact (halfPeriod_symm_on_second_half hα hβ s ⟨hge, hs.2⟩).2.symm

theorem paramXi_halfPeriod_sub {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : s ∈ Icc 0 (halfPeriod α β)) :
    paramXi α β (halfPeriod α β - s) = paramXi α β (halfPeriod α β) - paramXi α β s := by
  let s₁ := halfPeriod α β
  let f : ℝ → ℝ := fun τ ↦ paramXi α β (s₁ - τ) + paramXi α β τ
  have hf_cont : ContinuousOn f (Icc 0 s₁) :=
    ((continuousOn_paramXi α β).comp (continuous_const.sub continuous_id).continuousOn
      (fun τ (hτ : τ ∈ Icc 0 s₁) ↦ sub_nonneg.mpr hτ.2)).add
      ((continuousOn_paramXi α β).mono Icc_subset_Ici_self)
  have hf_deriv : ∀ τ ∈ Ioo 0 s₁, HasDerivAt f 0 τ := fun τ hτ ↦ by
    have h1 := hasDerivAt_const_sub_comp (paramXi_hasDerivAt α β (sub_pos.mpr hτ.2))
    have h2 := paramXi_hasDerivAt α β hτ.1
    refine (h1.add h2).congr_deriv ?_
    rw [paramPsi_halfPeriod_sub hα hβ (Ioo_subset_Icc_self hτ), cos_neg_two_pi_sub]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    (hf_cont.mono (Icc_subset_Icc_right hs.2))
    (fun τ hτ ↦ hf_deriv τ ⟨hτ.1, hτ.2.trans_le hs.2⟩)
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hf0 : f 0 = paramXi α β s₁ := by simp [f, paramXi_zero]
  dsimp only [f] at hftc hf0
  linarith

theorem paramXi_halfPeriod_eq_two_mul {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    paramXi α β (halfPeriod α β) = 2 * paramXi α β (halfMidTime α β) := by
  have hm : halfMidTime α β ∈ Icc 0 (halfPeriod α β) := by
    rw [halfPeriod_def]; exact ⟨(halfMidTime_pos hα hβ).le, by linarith [halfMidTime_pos hα hβ]⟩
  have h := paramXi_halfPeriod_sub hα hβ hm
  rw [show halfPeriod α β - halfMidTime α β = halfMidTime α β by rw [halfPeriod_def]; ring] at h
  linarith

theorem paramPsi_halfPeriod {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    paramPsi α β (halfPeriod α β) = β - 2 * Real.pi := by
  have h := paramPsi_halfPeriod_sub hα hβ ⟨le_rfl, (halfPeriod_pos hα hβ).le⟩
  rw [sub_zero, paramPsi_zero] at h
  linarith

theorem paramEta_halfPeriod {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    paramEta α β (halfPeriod α β) = 0 := by
  have h := paramEta_halfPeriod_sub hα hβ ⟨le_rfl, (halfPeriod_pos hα hβ).le⟩
  simpa [paramEta_zero] using h

theorem paramEta_pos_on_Ioo_halfPeriod {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : s ∈ Ioo 0 (halfPeriod α β)) : 0 < paramEta α β s := by
  rcases le_total s (halfMidTime α β) with hle | hge
  · exact paramEta_pos_on_Ioc_halfMidTime hα hβ ⟨hs.1, hle⟩
  · have hmem : halfPeriod α β - s ∈ Ioc 0 (halfMidTime α β) := by
      rw [halfPeriod_def] at hs ⊢
      exact ⟨sub_pos.mpr hs.2, by linarith⟩
    rw [← paramEta_halfPeriod_sub hα hβ (Ioo_subset_Icc_self hs)]
    exact paramEta_pos_on_Ioc_halfMidTime hα hβ hmem

theorem paramU_pos_on_Ioo_halfPeriod {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : s ∈ Ioo 0 (halfPeriod α β)) : 0 < paramU α β s := by
  rw [paramU_eq_mul_paramEta]
  exact mul_pos hα (paramEta_pos_on_Ioo_halfPeriod hα hβ hs)

theorem paramR_pos_on_Ioo_halfPeriod {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : s ∈ Ioo 0 (halfPeriod α β)) : 0 < paramR α β s := by
  rw [paramR_eq_sqrt_xi_eta]
  exact Real.sqrt_pos.mpr (by nlinarith [paramEta_pos_on_Ioo_halfPeriod hα hβ hs])

theorem paramPsi_strictAntiOn_halfPeriod {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) :
    StrictAntiOn (paramPsi α β) (Icc 0 (halfPeriod α β)) := by
  intro x hx y hy hxy
  have hη_int : IntervalIntegrable (fun s ↦ -α * paramEta α β s) volume x y :=
    (continuousOn_const.mul
      ((continuousOn_paramEta α β).mono (icc_sub_ici hx.1))).intervalIntegrable_of_Icc hxy.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy.le
    ((continuousOn_paramPsi α β).mono (icc_sub_ici hx.1))
    (fun s hs ↦ paramPsi_hasDerivAt α β (by linarith [hx.1, hs.1])) hη_int
  have heta_nn : ∀ s ∈ Icc 0 (halfPeriod α β), 0 ≤ paramEta α β s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · rw [paramEta_zero]
    · rcases eq_or_lt_of_le hs.2 with rfl | h2
      · rw [paramEta_halfPeriod hα hβ]
      · exact (paramEta_pos_on_Ioo_halfPeriod hα hβ ⟨h1, h2⟩).le
  have hpos : 0 < ∫ s in x..y, α * paramEta α β s :=
    intervalIntegral.integral_pos hxy
      (continuousOn_const.mul ((continuousOn_paramEta α β).mono (icc_sub_ici hx.1)))
      (fun s hs ↦ mul_nonneg hα.le (heta_nn s ⟨by linarith [hx.1, hs.1], hs.2.trans hy.2⟩))
      ⟨(x + y) / 2, ⟨by linarith, by linarith⟩,
        mul_pos hα (paramEta_pos_on_Ioo_halfPeriod hα hβ ⟨by linarith [hx.1], by linarith [hy.2]⟩)⟩
  have hneg : (∫ s in x..y, -α * paramEta α β s) = -(∫ s in x..y, α * paramEta α β s) := by
    have hrew : (fun s ↦ -α * paramEta α β s) = fun s ↦ -(α * paramEta α β s) := by
      ext s; ring
    rw [hrew, intervalIntegral.integral_neg]
  linarith

theorem paramD_pos_on_Ioc_halfMidTime {α β t : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (ht : t ∈ Ioc 0 (halfPeriod α β / 2)) : 0 < paramD α β t := by
  have ht_hm : t ∈ Ioc 0 (halfMidTime α β) := by
    rw [halfPeriod_def] at ht; simpa using ht
  rw [paramD_eq_integral α β ht.1.le]
  have hcont : ContinuousOn (fun s ↦ Real.sin (paramPsi α β s - paramPsi α β t)) (Icc 0 t) :=
    Real.continuous_sin.comp_continuousOn
      (((continuousOn_paramPsi α β).mono Icc_subset_Ici_self).sub continuousOn_const)
  have hstrict := paramPsi_strictAntiOn_halfMidTime hα hβ
  have hangle : ∀ s ∈ Ico 0 t, paramPsi α β s - paramPsi α β t ∈ Ioo 0 Real.pi := fun s hs ↦ by
    have hs_mem : s ∈ Icc 0 (halfMidTime α β) := ⟨hs.1, hs.2.le.trans ht_hm.2⟩
    have ht_mem : t ∈ Icc 0 (halfMidTime α β) := ⟨ht.1.le, ht_hm.2⟩
    have h0_mem : (0 : ℝ) ∈ Icc 0 (halfMidTime α β) := ⟨le_rfl, (halfMidTime_pos hα hβ).le⟩
    have hlt := hstrict hs_mem ht_mem hs.2
    have hle0 : paramPsi α β s ≤ paramPsi α β 0 := by
      rcases eq_or_lt_of_le hs.1 with rfl | h0s
      · exact le_rfl
      · exact (hstrict h0_mem hs_mem h0s).le
    have hle_hm : paramPsi α β (halfMidTime α β) ≤ paramPsi α β t := by
      rcases eq_or_lt_of_le ht_hm.2 with rfl | hlt_hm
      · exact le_rfl
      · exact (hstrict ht_mem ⟨(halfMidTime_pos hα hβ).le, le_rfl⟩ hlt_hm).le
    rw [paramPsi_zero] at hle0
    rw [paramPsi_halfMidTime hα hβ] at hle_hm
    exact ⟨by linarith, by linarith [hβ.1]⟩
  refine intervalIntegral.integral_pos ht.1 hcont (fun s hs ↦ ?_) ⟨0, ⟨le_rfl, ht.1.le⟩, ?_⟩
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · simp
    · exact (Real.sin_pos_of_pos_of_lt_pi (hangle s ⟨hs.1.le, hlt⟩).1
        (hangle s ⟨hs.1.le, hlt⟩).2).le
  · have ha0 := hangle 0 ⟨le_rfl, ht.1⟩
    exact Real.sin_pos_of_pos_of_lt_pi ha0.1 ha0.2

theorem paramCosSigma_ne_one_on_Ioc_halfPeriod {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hs : s ∈ Ioc 0 (halfPeriod α β)) (hR : 0 < paramR α β s) :
    paramCosSigma α β s ≠ 1 := by
  let s_m := halfMidTime α β
  let s₁ := halfPeriod α β
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · have hxi_ne : paramXi α β s₁ ≠ 0 := by
      intro hxi0
      have hR0 : paramR α β s₁ = 0 := by
        rw [paramR_eq_sqrt_xi_eta, hxi0, paramEta_halfPeriod hα hβ]; simp
      exact hR.ne' hR0
    have hD_ne : paramD α β s₁ ≠ 0 := by
      rw [paramD_def, paramPsi_halfPeriod hα hβ, paramEta_halfPeriod hα hβ,
        Real.sin_sub_two_pi, zero_mul, sub_zero]
      exact mul_ne_zero hxi_ne (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2).ne'
    intro h1
    exact hD_ne ((paramCosSigma_eq_one_iff hR).mp h1).1
  · rcases le_or_gt s s_m with hle | hgt
    · have hD_pos := paramD_pos_on_Ioc_halfMidTime hα hβ
        ⟨hs.1, by rw [halfPeriod_def]; linarith⟩
      intro h1
      exact hD_pos.ne' ((paramCosSigma_eq_one_iff hR).mp h1).1
    · intro h1
      obtain ⟨hD0, hN_pos⟩ := (paramCosSigma_eq_one_iff hR).mp h1
      have heta_eq := paramEta_eq_neg_paramN_sin_sub_paramD_cos α β s
      rw [hD0, zero_mul, sub_zero] at heta_eq
      have hstrict := paramPsi_strictAntiOn_halfPeriod hα hβ
      have hpsi_lt : paramPsi α β s < -Real.pi := by
        rw [← paramPsi_halfMidTime hα hβ]
        exact hstrict
          ⟨(halfMidTime_pos hα hβ).le, by rw [halfPeriod_def]; linarith [halfMidTime_pos hα hβ]⟩
          ⟨hs.1.le, hs_lt.le⟩ hgt
      have hpsi_gt : β - 2 * Real.pi < paramPsi α β s := by
        rw [← paramPsi_halfPeriod hα hβ]
        exact hstrict ⟨hs.1.le, hs_lt.le⟩ (right_mem_Icc.mpr (halfPeriod_pos hα hβ).le) hs_lt
      have hsin_pos : 0 < Real.sin (paramPsi α β s) := by
        rw [← Real.sin_add_two_pi (paramPsi α β s)]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.1]) (by linarith)
      have heta_pos := paramEta_pos_on_Ioo_halfPeriod hα hβ ⟨hs.1, hs_lt⟩
      nlinarith

theorem paramCosSigma_ne_one_on_Ioo_halfPeriod {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hs : s ∈ Ioo 0 (halfPeriod α β)) :
    paramCosSigma α β s ≠ 1 :=
  paramCosSigma_ne_one_on_Ioc_halfPeriod hα hβ (Ioo_subset_Ioc_self hs)
    (paramR_pos_on_Ioo_halfPeriod hα hβ hs)

/-! ### `s₁` and `2 s₁` Periodicity -/

private lemma halfPeriod_add_symm {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ s ∈ Icc 0 T,
      paramPsi α β (halfPeriod α β + s) = -2 * Real.pi - paramPsi α β s ∧
      paramEta α β (halfPeriod α β + s) = -paramEta α β s := by
  let s₁ := halfPeriod α β
  have hs₁_pos := halfPeriod_pos hα hβ
  have hadd_cont : ContinuousOn (fun s ↦ s₁ + s) (Icc 0 T) :=
    (continuous_const.add continuous_id).continuousOn
  have hadd_nn : ∀ s ∈ Icc 0 T, s₁ + s ∈ Ici 0 := fun s hs ↦ add_nonneg hs₁_pos.le hs.1
  refine pendulum_eqOn_of_eq hT
    ((continuousOn_paramPsi α β).comp hadd_cont hadd_nn)
    ((continuousOn_paramEta α β).comp hadd_cont hadd_nn)
    (continuousOn_const.sub ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self))
    ((continuousOn_paramEta α β).mono Icc_subset_Ici_self).neg
    (by simp [paramPsi_halfPeriod hα hβ, paramPsi_zero]; ring)
    (by simp [paramEta_halfPeriod hα hβ, paramEta_zero])
    (fun s hs ↦ hasDerivAt_const_add_comp (c := s₁) (s := s)
      (paramPsi_hasDerivAt α β (add_pos hs₁_pos hs.1)))
    (fun s hs ↦ hasDerivAt_const_add_comp (c := s₁) (s := s)
      (paramEta_hasDerivAt α β (add_pos hs₁_pos hs.1)))
    (fun s hs ↦ ((paramPsi_hasDerivAt α β hs.1).const_sub (-2 * Real.pi)).congr_deriv (by ring))
    (fun s hs ↦ by
      have hd := (paramEta_hasDerivAt α β hs.1).neg
      refine hd.congr_deriv ?_
      rw [sin_neg_two_pi_sub])

theorem paramPsi_halfPeriod_add {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : 0 ≤ s) : paramPsi α β (halfPeriod α β + s) = -2 * Real.pi - paramPsi α β s :=
  (halfPeriod_add_symm hα hβ hs s ⟨hs, le_rfl⟩).1

theorem paramEta_halfPeriod_add {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : 0 ≤ s) : paramEta α β (halfPeriod α β + s) = -paramEta α β s :=
  (halfPeriod_add_symm hα hβ hs s ⟨hs, le_rfl⟩).2

theorem paramXi_halfPeriod_add {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : 0 ≤ s) :
    paramXi α β (halfPeriod α β + s) = paramXi α β (halfPeriod α β) + paramXi α β s := by
  let s₁ := halfPeriod α β
  have hs₁_pos := halfPeriod_pos hα hβ
  let f : ℝ → ℝ := fun τ ↦ paramXi α β (s₁ + τ) - paramXi α β τ
  have hf_cont : ContinuousOn f (Icc 0 s) :=
    ((continuousOn_paramXi α β).comp (continuous_const.add continuous_id).continuousOn
      (fun τ (hτ : τ ∈ Icc 0 s) ↦ add_nonneg hs₁_pos.le hτ.1)).sub
      ((continuousOn_paramXi α β).mono Icc_subset_Ici_self)
  have hf_deriv : ∀ τ ∈ Ioo 0 s, HasDerivAt f 0 τ := fun τ hτ ↦ by
    have h1 := hasDerivAt_const_add_comp (c := s₁) (s := τ)
      (paramXi_hasDerivAt α β (add_pos hs₁_pos hτ.1))
    have h2 := paramXi_hasDerivAt α β hτ.1
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [s₁]
    rw [paramPsi_halfPeriod_add hα hβ hτ.1.le, cos_neg_two_pi_sub]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs hf_cont hf_deriv
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hf0 : f 0 = paramXi α β s₁ := by simp [f, paramXi_zero]
  dsimp only [f] at hftc hf0
  linarith

theorem paramPsi_two_mul_halfPeriod_add {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : 0 ≤ s) : paramPsi α β (2 * halfPeriod α β + s) = paramPsi α β s := by
  have hs₁_pos := halfPeriod_pos hα hβ
  rw [show 2 * halfPeriod α β + s = halfPeriod α β + (halfPeriod α β + s) by ring,
    paramPsi_halfPeriod_add hα hβ (by linarith), paramPsi_halfPeriod_add hα hβ hs]
  ring

theorem paramEta_two_mul_halfPeriod_add {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : 0 ≤ s) : paramEta α β (2 * halfPeriod α β + s) = paramEta α β s := by
  have hs₁_pos := halfPeriod_pos hα hβ
  rw [show 2 * halfPeriod α β + s = halfPeriod α β + (halfPeriod α β + s) by ring,
    paramEta_halfPeriod_add hα hβ (by linarith), paramEta_halfPeriod_add hα hβ hs, neg_neg]

theorem paramXi_two_mul_halfPeriod_add {α β s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hs : 0 ≤ s) :
    paramXi α β (2 * halfPeriod α β + s) = 2 * paramXi α β (halfPeriod α β) + paramXi α β s := by
  have hs₁_pos := halfPeriod_pos hα hβ
  rw [show 2 * halfPeriod α β + s = halfPeriod α β + (halfPeriod α β + s) by ring,
    paramXi_halfPeriod_add hα hβ (by linarith), paramXi_halfPeriod_add hα hβ hs]
  ring

theorem paramEta_nat_mul_halfPeriod {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) (k : ℕ) :
    paramEta α β ((k : ℝ) * halfPeriod α β) = 0 := by
  induction k with
  | zero => simp [paramEta_zero]
  | succ k ih =>
    have hnn : 0 ≤ (k : ℝ) * halfPeriod α β := mul_nonneg (Nat.cast_nonneg k)
      (halfPeriod_pos hα hβ).le
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, paramEta_halfPeriod_add hα hβ hnn, ih, neg_zero]

theorem paramXi_nat_mul_halfPeriod {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi) (k : ℕ) :
    paramXi α β ((k : ℝ) * halfPeriod α β) = (k : ℝ) * paramXi α β (halfPeriod α β) := by
  induction k with
  | zero => simp [paramXi_zero]
  | succ k ih =>
    have hnn : 0 ≤ (k : ℝ) * halfPeriod α β := mul_nonneg (Nat.cast_nonneg k)
      (halfPeriod_pos hα hβ).le
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℝ) * halfPeriod α β),
      paramXi_halfPeriod_add hα hβ hnn, ih]
    ring

/-! ### Counterexample Foundations at `(1, π / 6)` and `(1, π / 2)` -/

private lemma exists_paramPsi_eq_of_Icc {α β : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    {c : ℝ} (hc : c ∈ Icc (-Real.pi) (-β)) :
    ∃ t ∈ Icc 0 (halfMidTime α β), paramPsi α β t = c := by
  have hmem : c ∈ Icc (paramPsi α β (halfMidTime α β)) (paramPsi α β 0) := by
    rw [paramPsi_halfMidTime hα hβ, paramPsi_zero]; exact hc
  exact intermediate_value_Icc' (halfMidTime_pos hα hβ).le
    ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self) hmem

private lemma lt_of_strictAntiOn_paramPsi {α β t₁ t₂ : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (ht₁ : t₁ ∈ Icc 0 (halfMidTime α β)) (ht₂ : t₂ ∈ Icc 0 (halfMidTime α β))
    (hgt : paramPsi α β t₂ < paramPsi α β t₁) : t₁ < t₂ := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact lt_irrefl _ hgt
  · have := paramPsi_strictAntiOn_halfMidTime hα hβ ht₂ ht₁ hlt
    linarith

private lemma paramPsi_mem_Icc_of_sub {α β u v s : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (hu : u ∈ Icc 0 (halfMidTime α β)) (hv : v ∈ Icc 0 (halfMidTime α β))
    (hs : s ∈ Icc u v) : paramPsi α β s ∈ Icc (paramPsi α β v) (paramPsi α β u) := by
  have hstrict := paramPsi_strictAntiOn_halfMidTime hα hβ
  have hs_mem : s ∈ Icc 0 (halfMidTime α β) := ⟨hu.1.trans hs.1, hs.2.trans hv.2⟩
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact le_rfl
    · exact (hstrict hs_mem hv hlt).le
  · rcases eq_or_lt_of_le hs.1 with rfl | hlt
    · exact le_rfl
    · exact (hstrict hu hs_mem hlt).le

private lemma sqrt_three_bounds : (1.732 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1.733 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sqrt_two_bounds : (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

private lemma sin_paramPsi_upper_bound {β tc td : ℝ}
    (htc : 0 ≤ tc) (htd : tc ≤ td) {C rhs : ℝ} (hC : 0 < C)
    (hpt : ∀ s ∈ Icc tc td,
      C * (-Real.cos (paramPsi 1 β s)) ≤ Real.cos (paramPsi 1 β s) * (-1 * paramEta 1 β s))
    (hrhs : Real.sin (paramPsi 1 β td) - Real.sin (paramPsi 1 β tc) ≤ rhs) :
    paramXi 1 β td - paramXi 1 β tc ≤ rhs / C := by
  have hc_int1 : IntervalIntegrable (fun s ↦ C * (-Real.cos (paramPsi 1 β s))) volume tc td :=
    (continuousOn_const.mul (Real.continuous_cos.comp_continuousOn
      ((continuousOn_paramPsi 1 β).mono (icc_sub_ici htc))).neg).intervalIntegrable_of_Icc htd
  have hc_int2 : IntervalIntegrable (fun s ↦ Real.cos (paramPsi 1 β s) * (-1 * paramEta 1 β s))
      volume tc td :=
    ((Real.continuous_cos.comp_continuousOn
      ((continuousOn_paramPsi 1 β).mono (icc_sub_ici htc))).mul
      (continuousOn_const.mul
        ((continuousOn_paramEta 1 β).mono (icc_sub_ici htc)))).intervalIntegrable_of_Icc htd
  have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htd
    (continuousOn_const.mul ((continuousOn_paramXi 1 β).mono (icc_sub_ici htc)))
    (fun s hs ↦ (paramXi_hasDerivAt 1 β (by linarith [htc, hs.1])).const_mul C) hc_int1
  have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htd
    (Real.continuous_sin.comp_continuousOn ((continuousOn_paramPsi 1 β).mono (icc_sub_ici htc)))
    (fun s hs ↦ (paramPsi_hasDerivAt 1 β (by linarith [htc, hs.1])).sin) hc_int2
  have hmono := intervalIntegral.integral_mono_on htd hc_int1 hc_int2 hpt
  dsimp only [Pi.mul_apply, Function.comp_def] at hint1 hint2
  exact (le_div_iff₀ hC).mpr (by linarith)

theorem paramXi_one_pi_div_six_halfPeriod_neg :
    paramXi 1 (Real.pi / 6) (halfPeriod 1 (Real.pi / 6)) < 0 := by
  have hβ : Real.pi / 6 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  let s_m := halfMidTime 1 (Real.pi / 6)
  have hs_m_pos := halfMidTime_pos one_pos hβ
  have hstrict := paramPsi_strictAntiOn_halfMidTime one_pos hβ
  obtain ⟨ta, hta, hψa⟩ := exists_paramPsi_eq_of_Icc one_pos hβ (c := -(Real.pi / 4))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨tb, htb, hψb⟩ := exists_paramPsi_eq_of_Icc one_pos hβ (c := -(Real.pi / 3))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨tc, htc, hψc⟩ := exists_paramPsi_eq_of_Icc one_pos hβ (c := -(Real.pi / 2))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨td, htd, hψd⟩ := exists_paramPsi_eq_of_Icc one_pos hβ (c := -(2 * Real.pi / 3))
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h0_ta : 0 < ta := lt_of_strictAntiOn_paramPsi one_pos hβ ⟨le_rfl, hs_m_pos.le⟩ hta
    (by rw [paramPsi_zero, hψa]; linarith [Real.pi_pos])
  have hta_tb : ta < tb := lt_of_strictAntiOn_paramPsi one_pos hβ hta htb
    (by rw [hψa, hψb]; linarith [Real.pi_pos])
  have htb_tc : tb < tc := lt_of_strictAntiOn_paramPsi one_pos hβ htb htc
    (by rw [hψb, hψc]; linarith [Real.pi_pos])
  have htc_td : tc < td := lt_of_strictAntiOn_paramPsi one_pos hβ htc htd
    (by rw [hψc, hψd]; linarith [Real.pi_pos])
  have htd_sm : td < s_m := lt_of_strictAntiOn_paramPsi one_pos hβ htd ⟨hs_m_pos.le, le_rfl⟩
    (by rw [paramPsi_halfMidTime one_pos hβ, hψd]; linarith [Real.pi_pos])
  have heta_a : paramEta 1 (Real.pi / 6) ta = Real.sqrt (Real.sqrt 3 - Real.sqrt 2) := by
    have hp := paramEta_pos_on_Ioc_halfMidTime one_pos hβ ⟨h0_ta, hta.2⟩
    have hsq := paramEta_sq_eq (β := Real.pi / 6) one_ne_zero hta.1
    rw [hψa, Real.cos_neg, Real.cos_pi_div_four, Real.cos_pi_div_six] at hsq
    rw [← Real.sqrt_sq hp.le, hsq]; ring_nf
  have heta_b : paramEta 1 (Real.pi / 6) tb = Real.sqrt (Real.sqrt 3 - 1) := by
    have hp := paramEta_pos_on_Ioc_halfMidTime one_pos hβ ⟨lt_trans h0_ta hta_tb, htb.2⟩
    have hsq := paramEta_sq_eq (β := Real.pi / 6) one_ne_zero htb.1
    rw [hψb, Real.cos_neg, Real.cos_pi_div_three, Real.cos_pi_div_six] at hsq
    rw [← Real.sqrt_sq hp.le, hsq]; ring_nf
  have heta_c : paramEta 1 (Real.pi / 6) tc = Real.sqrt (Real.sqrt 3) := by
    have hp := paramEta_pos_on_Ioc_halfMidTime one_pos hβ
      ⟨lt_trans (lt_trans h0_ta hta_tb) htb_tc, htc.2⟩
    have hsq := paramEta_sq_eq (β := Real.pi / 6) one_ne_zero htc.1
    rw [hψc, Real.cos_neg, Real.cos_pi_div_two, Real.cos_pi_div_six] at hsq
    rw [← Real.sqrt_sq hp.le, hsq]; ring_nf
  have heta_d : paramEta 1 (Real.pi / 6) td = Real.sqrt (Real.sqrt 3 + 1) := by
    have hp := paramEta_pos_on_Ioc_halfMidTime one_pos hβ
      ⟨lt_trans (lt_trans (lt_trans h0_ta hta_tb) htb_tc) htc_td, htd.2⟩
    have hsq := paramEta_sq_eq (β := Real.pi / 6) one_ne_zero htd.1
    have hcos_23 : Real.cos (-(2 * Real.pi / 3)) = -(1 / 2) := by
      rw [Real.cos_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [hψd, hcos_23, Real.cos_pi_div_six] at hsq
    rw [← Real.sqrt_sq hp.le, hsq]; ring_nf
  have hpiece1 : Real.sqrt (Real.sqrt 3 - Real.sqrt 2) ≤ -paramXi 1 (Real.pi / 6) ta := by
    have hf : ∀ s ∈ Icc 0 ta, -Real.sin (paramPsi 1 (Real.pi / 6) s) ≤
        Real.cos (paramPsi 1 (Real.pi / 6) s) := fun s hs ↦ by
      have hmem := paramPsi_mem_Icc_of_sub one_pos hβ ⟨le_rfl, hs_m_pos.le⟩ hta hs
      rw [paramPsi_zero, hψa] at hmem
      have hu : -paramPsi 1 (Real.pi / 6) s ∈ Icc (Real.pi / 6) (Real.pi / 4) :=
        ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have hsin_le : Real.sin (-paramPsi 1 (Real.pi / 6) s) ≤ Real.sqrt 2 / 2 := by
        simpa [Real.sin_pi_div_four] using Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos, hu.1], by linarith [Real.pi_pos, hu.2]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu.2
      have hcos_ge : Real.sqrt 2 / 2 ≤ Real.cos (-paramPsi 1 (Real.pi / 6) s) := by
        simpa [Real.cos_pi_div_four] using Real.cos_le_cos_of_nonneg_of_le_pi
          (by linarith [Real.pi_pos, hu.1]) (by linarith [Real.pi_pos, hu.2]) hu.2
      rw [Real.sin_neg] at hsin_le
      rw [Real.cos_neg] at hcos_ge
      linarith
    have hc1 : IntervalIntegrable (fun s ↦ -Real.sin (paramPsi 1 (Real.pi / 6) s)) volume 0 ta :=
      (Real.continuous_sin.comp_continuousOn
        ((continuousOn_paramPsi 1 (Real.pi / 6)).mono
          Icc_subset_Ici_self)).neg.intervalIntegrable_of_Icc h0_ta.le
    have hc2 : IntervalIntegrable (fun s ↦ Real.cos (paramPsi 1 (Real.pi / 6) s)) volume 0 ta :=
      (Real.continuous_cos.comp_continuousOn
        ((continuousOn_paramPsi 1 (Real.pi / 6)).mono
          Icc_subset_Ici_self)).intervalIntegrable_of_Icc h0_ta.le
    have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0_ta.le
      ((continuousOn_paramEta 1 (Real.pi / 6)).mono Icc_subset_Ici_self)
      (fun s hs ↦ paramEta_hasDerivAt 1 (Real.pi / 6) hs.1) hc1
    have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0_ta.le
      ((continuousOn_paramXi 1 (Real.pi / 6)).mono Icc_subset_Ici_self).neg
      (fun s hs ↦ (paramXi_hasDerivAt 1 (Real.pi / 6) hs.1).neg.congr_deriv (neg_neg _)) hc2
    have hmono := intervalIntegral.integral_mono_on h0_ta.le hc1 hc2 hf
    dsimp only [Pi.neg_apply] at hint2
    rw [paramEta_zero, sub_zero] at hint1
    rw [paramXi_zero, neg_zero, sub_zero] at hint2
    linarith [heta_a]
  have hpiece2 :
      (Real.sqrt (Real.sqrt 3 - 1) - Real.sqrt (Real.sqrt 3 - Real.sqrt 2)) / Real.sqrt 3 ≤
        paramXi 1 (Real.pi / 6) ta - paramXi 1 (Real.pi / 6) tb := by
    have hf : ∀ s ∈ Icc ta tb, (1 / Real.sqrt 3) * (-Real.sin (paramPsi 1 (Real.pi / 6) s)) ≤
        Real.cos (paramPsi 1 (Real.pi / 6) s) := fun s hs ↦ by
      have hmem := paramPsi_mem_Icc_of_sub one_pos hβ hta htb hs
      rw [hψa, hψb] at hmem
      have hu : -paramPsi 1 (Real.pi / 6) s ∈ Icc (Real.pi / 4) (Real.pi / 3) :=
        ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have hsin_le : Real.sin (-paramPsi 1 (Real.pi / 6) s) ≤ Real.sqrt 3 / 2 := by
        simpa [Real.sin_pi_div_three] using Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [Real.pi_pos, hu.1], by linarith [Real.pi_pos, hu.2]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu.2
      have hcos_ge : 1 / 2 ≤ Real.cos (-paramPsi 1 (Real.pi / 6) s) := by
        simpa [Real.cos_pi_div_three] using Real.cos_le_cos_of_nonneg_of_le_pi
          (by linarith [Real.pi_pos, hu.1]) (by linarith [Real.pi_pos, hu.2]) hu.2
      rw [Real.sin_neg] at hsin_le
      rw [Real.cos_neg] at hcos_ge
      have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      calc (1 / Real.sqrt 3) * (-Real.sin (paramPsi 1 (Real.pi / 6) s))
        _ ≤ (1 / Real.sqrt 3) * (Real.sqrt 3 / 2) :=
            mul_le_mul_of_nonneg_left hsin_le (by positivity)
        _ = 1 / 2 := by field_simp [hsq3.ne']
        _ ≤ Real.cos (paramPsi 1 (Real.pi / 6) s) := hcos_ge
    have hc1 : IntervalIntegrable
        (fun s ↦ (1 / Real.sqrt 3) * (-Real.sin (paramPsi 1 (Real.pi / 6) s))) volume ta tb :=
      (continuousOn_const.mul (Real.continuous_sin.comp_continuousOn
        ((continuousOn_paramPsi 1 (Real.pi / 6)).mono
          (icc_sub_ici hta.1))).neg).intervalIntegrable_of_Icc hta_tb.le
    have hc2 : IntervalIntegrable (fun s ↦ Real.cos (paramPsi 1 (Real.pi / 6) s)) volume ta tb :=
      (Real.continuous_cos.comp_continuousOn
        ((continuousOn_paramPsi 1 (Real.pi / 6)).mono
          (icc_sub_ici hta.1))).intervalIntegrable_of_Icc hta_tb.le
    have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hta_tb.le
      (continuousOn_const.mul ((continuousOn_paramEta 1 (Real.pi / 6)).mono (icc_sub_ici hta.1)))
      (fun s hs ↦ (paramEta_hasDerivAt 1 (Real.pi / 6) (by linarith [hta.1, hs.1])).const_mul
        (1 / Real.sqrt 3)) hc1
    have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hta_tb.le
      ((continuousOn_paramXi 1 (Real.pi / 6)).mono (icc_sub_ici hta.1)).neg
      (fun s hs ↦ (paramXi_hasDerivAt 1 (Real.pi / 6)
        (by linarith [hta.1, hs.1])).neg.congr_deriv (neg_neg _)) hc2
    have hmono := intervalIntegral.integral_mono_on hta_tb.le hc1 hc2 hf
    dsimp only [Pi.mul_apply] at hint1
    dsimp only [Pi.neg_apply] at hint2
    rw [heta_a, heta_b] at hint1
    have hsub : (1 / Real.sqrt 3) * Real.sqrt (Real.sqrt 3 - 1) -
          (1 / Real.sqrt 3) * Real.sqrt (Real.sqrt 3 - Real.sqrt 2) =
        (Real.sqrt (Real.sqrt 3 - 1) - Real.sqrt (Real.sqrt 3 - Real.sqrt 2)) / Real.sqrt 3 := by
      ring
    linarith
  have hpiece3 : paramXi 1 (Real.pi / 6) tc ≤ paramXi 1 (Real.pi / 6) tb := by
    have hf : ∀ s ∈ Icc tb tc, -Real.cos (paramPsi 1 (Real.pi / 6) s) ≤ 0 := fun s hs ↦ by
      have hmem := paramPsi_mem_Icc_of_sub one_pos hβ htb htc hs
      rw [hψb, hψc] at hmem
      have hu : -paramPsi 1 (Real.pi / 6) s ∈ Icc (Real.pi / 3) (Real.pi / 2) :=
        ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
      have hcos_nn : 0 ≤ Real.cos (-paramPsi 1 (Real.pi / 6) s) := by
        simpa [Real.cos_pi_div_two] using Real.cos_le_cos_of_nonneg_of_le_pi
          (by linarith [Real.pi_pos, hu.1]) (by linarith [Real.pi_pos]) hu.2
      rw [Real.cos_neg] at hcos_nn
      linarith
    have hc_int : IntervalIntegrable (fun s ↦ -Real.cos (paramPsi 1 (Real.pi / 6) s))
        volume tb tc :=
      (Real.continuous_cos.comp_continuousOn
        ((continuousOn_paramPsi 1 (Real.pi / 6)).mono
          (icc_sub_ici htb.1))).neg.intervalIntegrable_of_Icc htb_tc.le
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htb_tc.le
      ((continuousOn_paramXi 1 (Real.pi / 6)).mono (icc_sub_ici htb.1))
      (fun s hs ↦ paramXi_hasDerivAt 1 (Real.pi / 6) (by linarith [htb.1, hs.1])) hc_int
    have hnonpos := intervalIntegral.integral_mono_on htb_tc.le hc_int intervalIntegrable_const hf
    rw [intervalIntegral.integral_zero] at hnonpos
    linarith
  have heta_mono : ∀ {u v : ℝ}, u ∈ Icc 0 s_m → v ∈ Icc 0 s_m → u ≤ v →
      paramEta 1 (Real.pi / 6) u ≤ paramEta 1 (Real.pi / 6) v := fun {u v} hu hv huv ↦ by
    have hf_nn : ∀ s ∈ Icc u v, 0 ≤ -Real.sin (paramPsi 1 (Real.pi / 6) s) := fun s hs ↦ by
      have hs0 : 0 ≤ s := hu.1.trans hs.1
      have h_lt : -Real.pi ≤ paramPsi 1 (Real.pi / 6) s := by
        rw [← paramPsi_halfMidTime one_pos hβ]
        rcases eq_or_lt_of_le (hs.2.trans hv.2) with rfl | hlt
        · exact le_rfl
        · exact (hstrict ⟨hs0, hs.2.trans hv.2⟩ ⟨hs_m_pos.le, le_rfl⟩ hlt).le
      have h_neg0 : paramPsi 1 (Real.pi / 6) s < 0 := paramPsi_lt_zero one_pos hβ hs0
      have hneg : -paramPsi 1 (Real.pi / 6) s ∈ Ioc 0 Real.pi := ⟨by linarith, by linarith⟩
      simpa [Real.sin_neg] using Real.sin_nonneg_of_nonneg_of_le_pi hneg.1.le hneg.2
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv
      ((continuousOn_paramEta 1 (Real.pi / 6)).mono (icc_sub_ici hu.1))
      (fun s hs ↦ paramEta_hasDerivAt 1 (Real.pi / 6) (by linarith [hu.1, hs.1]))
      ((Real.continuous_sin.comp_continuousOn
        ((continuousOn_paramPsi 1 (Real.pi / 6)).mono
          (icc_sub_ici hu.1))).neg.intervalIntegrable_of_Icc huv)
    have hnn : 0 ≤ ∫ s in u..v, -Real.sin (paramPsi 1 (Real.pi / 6) s) :=
      intervalIntegral.integral_nonneg huv hf_nn
    linarith
  have hpiece4a : paramXi 1 (Real.pi / 6) td - paramXi 1 (Real.pi / 6) tc ≤
      (1 - Real.sqrt 3 / 2) / Real.sqrt (Real.sqrt 3) := by
    refine sin_paramPsi_upper_bound htc.1 htc_td.le
      (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num))) (fun s hs ↦ ?_) ?_
    · have hmem := paramPsi_mem_Icc_of_sub one_pos hβ htc htd hs
      rw [hψc, hψd] at hmem
      have hu : paramPsi 1 (Real.pi / 6) s + Real.pi ∈ Icc (Real.pi / 3) (Real.pi / 2) :=
        ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hcos_neg : 0 ≤ -Real.cos (paramPsi 1 (Real.pi / 6) s) := by
        rw [show paramPsi 1 (Real.pi / 6) s = (paramPsi 1 (Real.pi / 6) s + Real.pi) - Real.pi by
          ring, Real.cos_sub_pi, neg_neg]
        simpa [Real.cos_pi_div_two] using Real.cos_le_cos_of_nonneg_of_le_pi
          (by linarith [Real.pi_pos, hu.1]) (by linarith [Real.pi_pos]) hu.2
      have heta_ge : Real.sqrt (Real.sqrt 3) ≤ paramEta 1 (Real.pi / 6) s := by
        rw [← heta_c]; exact heta_mono htc ⟨htc.1.trans hs.1, hs.2.trans htd.2⟩ hs.1
      nlinarith
    · rw [hψd, hψc, Real.sin_neg, Real.sin_neg, Real.sin_pi_div_two,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
      linarith
  have hpiece4b : paramXi 1 (Real.pi / 6) s_m - paramXi 1 (Real.pi / 6) td ≤
      (Real.sqrt 3 / 2) / Real.sqrt (Real.sqrt 3 + 1) := by
    refine sin_paramPsi_upper_bound htd.1 htd_sm.le
      (Real.sqrt_pos.mpr (by positivity)) (fun s hs ↦ ?_) ?_
    · have hmem := paramPsi_mem_Icc_of_sub one_pos hβ htd ⟨hs_m_pos.le, le_rfl⟩ hs
      rw [hψd, paramPsi_halfMidTime one_pos hβ] at hmem
      have hu : paramPsi 1 (Real.pi / 6) s + Real.pi ∈ Icc 0 (Real.pi / 3) :=
        ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hcos_neg : 0 ≤ -Real.cos (paramPsi 1 (Real.pi / 6) s) := by
        rw [show paramPsi 1 (Real.pi / 6) s = (paramPsi 1 (Real.pi / 6) s + Real.pi) - Real.pi by
          ring, Real.cos_sub_pi, neg_neg]
        have hle_pi2 : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
        simpa [Real.cos_pi_div_two] using Real.cos_le_cos_of_nonneg_of_le_pi (y := Real.pi / 2)
          hu.1 (by linarith [Real.pi_pos]) (hu.2.trans hle_pi2)
      have heta_ge : Real.sqrt (Real.sqrt 3 + 1) ≤ paramEta 1 (Real.pi / 6) s := by
        rw [← heta_d]; exact heta_mono htd ⟨htd.1.trans hs.1, hs.2⟩ hs.1
      nlinarith
    · rw [paramPsi_halfMidTime one_pos hβ, hψd, Real.sin_neg, Real.sin_neg, Real.sin_pi,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
      linarith
  obtain ⟨hs3_lo, hs3_hi⟩ := sqrt_three_bounds
  obtain ⟨hs2_lo, hs2_hi⟩ := sqrt_two_bounds
  have hL_a : (0.56 : ℝ) < Real.sqrt (Real.sqrt 3 - Real.sqrt 2) :=
    Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have hL_b : (0.85 : ℝ) < Real.sqrt (Real.sqrt 3 - 1) :=
    Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have hU_c : (1.31 : ℝ) < Real.sqrt (Real.sqrt 3) :=
    Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have hU_d : (1.65 : ℝ) < Real.sqrt (Real.sqrt 3 + 1) :=
    Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have h_inv_s3 : (1 / 1.733 : ℝ) < 1 / Real.sqrt 3 :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr (by norm_num)) hs3_hi
  have h_one_sub : (1 - 1 / 1.732 : ℝ) < 1 - 1 / Real.sqrt 3 := by
    have h1 : 1 / Real.sqrt 3 < 1 / 1.732 := one_div_lt_one_div_of_lt (by norm_num) hs3_lo
    linarith
  have hL_num : (0.72 : ℝ) <
      Real.sqrt (Real.sqrt 3 - Real.sqrt 2) +
        (Real.sqrt (Real.sqrt 3 - 1) - Real.sqrt (Real.sqrt 3 - Real.sqrt 2)) / Real.sqrt 3 := by
    have hrew : Real.sqrt (Real.sqrt 3 - Real.sqrt 2) +
          (Real.sqrt (Real.sqrt 3 - 1) - Real.sqrt (Real.sqrt 3 - Real.sqrt 2)) / Real.sqrt 3 =
        (1 - 1 / Real.sqrt 3) * Real.sqrt (Real.sqrt 3 - Real.sqrt 2) +
          (1 / Real.sqrt 3) * Real.sqrt (Real.sqrt 3 - 1) := by ring
    rw [hrew]
    have ht1 : (1 - 1 / 1.732 : ℝ) * 0.56 <
        (1 - 1 / Real.sqrt 3) * Real.sqrt (Real.sqrt 3 - Real.sqrt 2) :=
      mul_lt_mul'' h_one_sub hL_a (by norm_num) (by norm_num)
    have ht2 : (1 / 1.733 : ℝ) * 0.85 < (1 / Real.sqrt 3) * Real.sqrt (Real.sqrt 3 - 1) :=
      mul_lt_mul'' h_inv_s3 hL_b (by norm_num) (by norm_num)
    linarith
  have hU_num :
      (1 - Real.sqrt 3 / 2) / Real.sqrt (Real.sqrt 3) +
        (Real.sqrt 3 / 2) / Real.sqrt (Real.sqrt 3 + 1) < (0.63 : ℝ) := by
    have h1' : (1 - Real.sqrt 3 / 2) / Real.sqrt (Real.sqrt 3) < 0.103 :=
      (div_lt_iff₀ (by linarith : 0 < Real.sqrt (Real.sqrt 3))).mpr (by nlinarith)
    have h2' : (Real.sqrt 3 / 2) / Real.sqrt (Real.sqrt 3 + 1) < 0.526 :=
      (div_lt_iff₀ (by linarith : 0 < Real.sqrt (Real.sqrt 3 + 1))).mpr (by nlinarith)
    linarith
  have hxi_sm_neg : paramXi 1 (Real.pi / 6) s_m < 0 := by linarith
  rw [paramXi_halfPeriod_eq_two_mul one_pos hβ]
  linarith

theorem paramD_one_pi_div_six_halfPeriod_neg :
    paramD 1 (Real.pi / 6) (halfPeriod 1 (Real.pi / 6)) < 0 := by
  have hβ : Real.pi / 6 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  rw [paramD_def, paramPsi_halfPeriod one_pos hβ, paramEta_halfPeriod one_pos hβ,
    Real.sin_sub_two_pi, Real.sin_pi_div_six, zero_mul, sub_zero]
  linarith [paramXi_one_pi_div_six_halfPeriod_neg]

theorem exists_paramCosSigma_eq_neg_one_one_pi_div_six :
    ∃ tStar ∈ Ioo 0 (halfPeriod 1 (Real.pi / 6)),
      paramCosSigma 1 (Real.pi / 6) tStar = -1 ∧
      ∀ s ∈ Ioc 0 (halfPeriod 1 (Real.pi / 6)), paramCosSigma 1 (Real.pi / 6) s ≠ 1 := by
  have hβ : Real.pi / 6 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  let s_m := halfMidTime 1 (Real.pi / 6)
  let s₁ := halfPeriod 1 (Real.pi / 6)
  have hs_m_pos := halfMidTime_pos one_pos hβ
  have hD_pos : 0 < paramD 1 (Real.pi / 6) s_m :=
    paramD_pos_on_Ioc_halfMidTime one_pos hβ ⟨hs_m_pos, by rw [halfPeriod_def]; linarith⟩
  have hD_neg : paramD 1 (Real.pi / 6) s₁ < 0 := paramD_one_pi_div_six_halfPeriod_neg
  have h0_mem : (0 : ℝ) ∈ Icc (paramD 1 (Real.pi / 6) s₁) (paramD 1 (Real.pi / 6) s_m) :=
    ⟨hD_neg.le, hD_pos.le⟩
  obtain ⟨tStar, htStar_mem, hD0⟩ := intermediate_value_Icc'
    (by dsimp only [s₁]; rw [halfPeriod_def]; linarith)
    ((continuousOn_paramD 1 (Real.pi / 6)).mono (icc_sub_ici hs_m_pos.le)) h0_mem
  have htStar_gt : s_m < tStar := by
    rcases eq_or_lt_of_le htStar_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  have htStar_lt : tStar < s₁ := by
    rcases eq_or_lt_of_le htStar_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have htStar_Ioo : tStar ∈ Ioo 0 s₁ := ⟨lt_trans hs_m_pos htStar_gt, htStar_lt⟩
  have hR_pos := paramR_pos_on_Ioo_halfPeriod one_pos hβ htStar_Ioo
  have hN_ne : paramN 1 (Real.pi / 6) tStar ≠ 0 := by
    have hsq := paramN_sq_add_paramD_sq 1 (Real.pi / 6) tStar
    rw [hD0] at hsq
    intro hN0; rw [hN0] at hsq; nlinarith
  have hne_one : ∀ s ∈ Ioc 0 s₁, paramCosSigma 1 (Real.pi / 6) s ≠ 1 := by
    intro s hs
    refine paramCosSigma_ne_one_on_Ioc_halfPeriod one_pos hβ hs ?_
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · have hxi_ne : paramXi 1 (Real.pi / 6) s₁ ≠ 0 :=
        paramXi_one_pi_div_six_halfPeriod_neg.ne
      rw [paramR_eq_sqrt_xi_eta]
      exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hxi_ne])
    · exact paramR_pos_on_Ioo_halfPeriod one_pos hβ ⟨hs.1, hs_lt⟩
  have hN_neg : paramN 1 (Real.pi / 6) tStar < 0 := by
    rcases lt_or_gt_of_ne hN_ne with hlt | hgt
    · exact hlt
    · exfalso
      exact hne_one tStar (Ioo_subset_Ioc_self htStar_Ioo)
        ((paramCosSigma_eq_one_iff hR_pos).mpr ⟨hD0, hgt⟩)
  exact ⟨tStar, htStar_Ioo, (paramCosSigma_eq_neg_one_iff hR_pos).mpr ⟨hD0, hN_neg⟩, hne_one⟩

theorem paramXi_one_pi_div_two_halfPeriod_pos :
    0 < paramXi 1 (Real.pi / 2) (halfPeriod 1 (Real.pi / 2)) := by
  have hβ : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  let s_m := halfMidTime 1 (Real.pi / 2)
  have hs_m_pos := halfMidTime_pos one_pos hβ
  have hstrict := paramPsi_strictAntiOn_halfMidTime one_pos hβ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_m_pos.le
    ((continuousOn_paramXi 1 (Real.pi / 2)).mono Icc_subset_Ici_self)
    (fun s hs ↦ paramXi_hasDerivAt 1 (Real.pi / 2) hs.1)
    ((Real.continuous_cos.comp_continuousOn
      ((continuousOn_paramPsi 1 (Real.pi / 2)).mono
        Icc_subset_Ici_self)).neg.intervalIntegrable_of_Icc hs_m_pos.le)
  rw [paramXi_zero, sub_zero] at hftc
  have hpos_int : 0 < ∫ s in (0 : ℝ)..s_m, -Real.cos (paramPsi 1 (Real.pi / 2) s) := by
    refine intervalIntegral.integral_pos hs_m_pos
      (Real.continuous_cos.comp_continuousOn
        ((continuousOn_paramPsi 1 (Real.pi / 2)).mono Icc_subset_Ici_self)).neg
      (fun s hs ↦ ?_) ⟨s_m / 2, ⟨by linarith, by linarith⟩, ?_⟩
    · have hmem : s ∈ Icc 0 s_m := ⟨hs.1.le, hs.2⟩
      have h1 : paramPsi 1 (Real.pi / 2) s ≤ -Real.pi / 2 := by
        rcases eq_or_lt_of_le hs.1.le with rfl | h0s
        · rw [paramPsi_zero]; linarith
        · have := hstrict ⟨le_rfl, hs_m_pos.le⟩ hmem h0s
          rw [paramPsi_zero] at this; linarith
      have h2 : -Real.pi ≤ paramPsi 1 (Real.pi / 2) s := by
        rcases eq_or_lt_of_le hs.2 with rfl | hsm
        · rw [paramPsi_halfMidTime one_pos hβ]
        · have := hstrict hmem ⟨hs_m_pos.le, le_rfl⟩ hsm
          rw [paramPsi_halfMidTime one_pos hβ] at this; exact this.le
      have hu : paramPsi 1 (Real.pi / 2) s + Real.pi ∈ Icc 0 (Real.pi / 2) :=
        ⟨by linarith, by linarith⟩
      rw [show paramPsi 1 (Real.pi / 2) s = (paramPsi 1 (Real.pi / 2) s + Real.pi) - Real.pi by
        ring, Real.cos_sub_pi, neg_neg]
      simpa [Real.cos_pi_div_two] using Real.cos_le_cos_of_nonneg_of_le_pi hu.1
        (by linarith [Real.pi_pos, hu.2]) hu.2
    · have hm_mem : s_m / 2 ∈ Ioo 0 s_m := ⟨by linarith, by linarith⟩
      have h1 := hstrict ⟨le_rfl, hs_m_pos.le⟩ (Ioo_subset_Icc_self hm_mem) hm_mem.1
      have h2 := hstrict (Ioo_subset_Icc_self hm_mem) ⟨hs_m_pos.le, le_rfl⟩ hm_mem.2
      rw [paramPsi_zero] at h1
      rw [paramPsi_halfMidTime one_pos hβ] at h2
      have hu : paramPsi 1 (Real.pi / 2) (s_m / 2) + Real.pi ∈ Ioo 0 (Real.pi / 2) :=
        ⟨by linarith, by linarith⟩
      rw [show paramPsi 1 (Real.pi / 2) (s_m / 2) =
        (paramPsi 1 (Real.pi / 2) (s_m / 2) + Real.pi) - Real.pi by ring,
        Real.cos_sub_pi, neg_neg]
      simpa [Real.cos_pi_div_two] using Real.strictAntiOn_cos
        ⟨hu.1.le, by linarith [Real.pi_pos, hu.2]⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ hu.2
  rw [paramXi_halfPeriod_eq_two_mul one_pos hβ]
  linarith

/-! ### Continuity in `β` and Figure-8 `(1, β*)` Existence & Global Properties -/

theorem continuousAt_halfMidTime {α β₀ : ℝ} (hα : 0 < α) (hβ₀ : β₀ ∈ Ioo 0 Real.pi) :
    ContinuousAt (halfMidTime α) β₀ := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hβ₀)
  let s₀ := halfMidTime α β₀
  have hs₀_pos := halfMidTime_pos hα hβ₀
  let δt := min (ε / 2) (s₀ / 2)
  have hδt_pos : 0 < δt := lt_min (half_pos hε) (half_pos hs₀_pos)
  let t₁ := s₀ - δt
  let t₂ := s₀ + δt
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁, δt]; linarith [min_le_right (ε / 2) (s₀ / 2)]
  have ht₂_lt : t₂ < halfPeriod α β₀ := by
    rw [halfPeriod_def]; dsimp only [t₂, δt]; linarith [min_le_right (ε / 2) (s₀ / 2)]
  have hstrict := paramPsi_strictAntiOn_halfPeriod hα hβ₀
  have hm₁ : 0 < paramPsi α β₀ t₁ + Real.pi := by
    have hlt := hstrict ⟨ht₁_pos.le, ht₂_lt.le.trans' (by linarith)⟩
      ⟨hs₀_pos.le, by rw [halfPeriod_def]; linarith⟩ (by dsimp only [t₁]; linarith)
    rw [paramPsi_halfMidTime hα hβ₀] at hlt; linarith
  have hm₂ : 0 < -Real.pi - paramPsi α β₀ t₂ := by
    have hlt := hstrict ⟨hs₀_pos.le, by rw [halfPeriod_def]; linarith⟩
      ⟨by linarith, ht₂_lt.le⟩ (by dsimp only [t₂]; linarith)
    rw [paramPsi_halfMidTime hα hβ₀] at hlt; linarith
  let m := min (paramPsi α β₀ t₁ + Real.pi) (-Real.pi - paramPsi α β₀ t₂)
  have hm_pos : 0 < m := lt_min hm₁ hm₂
  let C : ℝ := (2 * |α| * t₂ ^ 2) * Real.exp (max 1 (2 * |α|) * t₂)
  have hC_nn : 0 ≤ C := by positivity
  let δ := min δ₀ (m / (C + 2))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hm_pos (by linarith))
  refine ⟨δ, hδ_pos, fun {β} hdist ↦ ?_⟩
  have hβ : β ∈ Ioo 0 Real.pi := hball (lt_of_lt_of_le hdist (min_le_left _ _))
  have hsub_lt : |β - β₀| < m / (C + 2) := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
  have hpsi_close : ∀ s ∈ Icc 0 t₂, |paramPsi α β s - paramPsi α β₀ s| < m := fun s hs ↦ by
    have hgr := norm_paramTriple_sub_le (α := α) (β₁ := β) (β₂ := β₀) (by linarith) s hs
    have h3 : |(paramTriple α β s).2.2 - (paramTriple α β₀ s).2.2| ≤
        ‖paramTriple α β s - paramTriple α β₀ s‖ := by
      simp [Real.norm_eq_abs, Prod.norm_def]
    have hpsi_sub : |paramPsi α β s - paramPsi α β₀ s| ≤
        |(paramTriple α β s).2.2 - (paramTriple α β₀ s).2.2| + |β - β₀| := by
      rw [paramPsi_def, paramPsi_def, paramTheta_def, paramTheta_def]
      have heq : ((paramTriple α β s).2.2 - β) - ((paramTriple α β₀ s).2.2 - β₀) =
          ((paramTriple α β s).2.2 - (paramTriple α β₀ s).2.2) - (β - β₀) := by ring
      rw [heq]
      exact abs_sub _ _
    have hmul : (C + 1) * |β - β₀| < (C + 2) * (m / (C + 2)) := by
      rcases eq_or_lt_of_le (abs_nonneg (β - β₀)) with hab0 | hab_pos
      · rw [← hab0, mul_zero]; positivity
      · exact mul_lt_mul'' (by linarith) hsub_lt (by linarith) (by positivity)
    have hdiv : (C + 2) * (m / (C + 2)) = m := by field_simp [(by linarith : C + 2 ≠ 0)]
    have hgr' : ‖paramTriple α β s - paramTriple α β₀ s‖ ≤ C * |β - β₀| := by
      calc ‖paramTriple α β s - paramTriple α β₀ s‖
        _ ≤ (2 * |α| * t₂ ^ 2 * |β - β₀|) * Real.exp (max 1 (2 * |α|) * t₂) := hgr
        _ = C * |β - β₀| := by dsimp only [C]; ring
    linarith
  have hgt_neg_pi : ∀ s ∈ Icc 0 t₁, -Real.pi < paramPsi α β s := fun s hs ↦ by
    have hs_s0 : s ∈ Icc 0 s₀ := ⟨hs.1, hs.2.trans (by dsimp only [t₁]; linarith)⟩
    have ht1_s0 : t₁ ∈ Icc 0 s₀ := ⟨ht₁_pos.le, by dsimp only [t₁]; linarith⟩
    have hle_t1 : paramPsi α β₀ t₁ ≤ paramPsi α β₀ s := by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact le_rfl
      · exact (paramPsi_strictAntiOn_halfMidTime hα hβ₀ hs_s0 ht1_s0 hlt).le
    have hc := abs_lt.mp (hpsi_close s ⟨hs.1, hs.2.trans (by dsimp only [t₁, t₂]; linarith)⟩)
    linarith [min_le_left (paramPsi α β₀ t₁ + Real.pi) (-Real.pi - paramPsi α β₀ t₂)]
  have hm_gt : t₁ < halfMidTime α β := by
    by_contra! hle
    have heq := paramPsi_halfMidTime hα hβ
    have hgt := hgt_neg_pi (halfMidTime α β) ⟨(halfMidTime_pos hα hβ).le, hle⟩
    linarith
  have hm_le : halfMidTime α β ≤ t₂ := by
    have hc := abs_lt.mp (hpsi_close t₂ ⟨by linarith, le_rfl⟩)
    have hlt : paramPsi α β t₂ < -Real.pi := by
      linarith [min_le_right (paramPsi α β₀ t₁ + Real.pi) (-Real.pi - paramPsi α β₀ t₂)]
    have hmem : -Real.pi ∈ Icc (paramPsi α β t₂) (paramPsi α β 0) := by
      rw [paramPsi_zero]; exact ⟨hlt.le, by linarith [hβ.2]⟩
    obtain ⟨s, hs, hs_eq⟩ := intermediate_value_Icc' (by linarith)
      ((continuousOn_paramPsi α β).mono Icc_subset_Ici_self) hmem
    exact (halfMidTime_le_of_paramPsi_eq hs.1 hs_eq).trans hs.2
  rw [Real.dist_eq, abs_lt]
  refine ⟨by linarith [min_le_left (ε / 2) (s₀ / 2)], ?_⟩
  linarith [min_le_left (ε / 2) (s₀ / 2)]

theorem continuousAt_halfPeriod {α β₀ : ℝ} (hα : 0 < α) (hβ₀ : β₀ ∈ Ioo 0 Real.pi) :
    ContinuousAt (halfPeriod α) β₀ := by
  have hfun : halfPeriod α = fun β ↦ 2 * halfMidTime α β := by
    ext β; exact halfPeriod_def α β
  rw [hfun]
  exact continuousAt_const.mul (continuousAt_halfMidTime hα hβ₀)

theorem continuousAt_paramXi_halfPeriod {α β₀ : ℝ} (hα : 0 < α) (hβ₀ : β₀ ∈ Ioo 0 Real.pi) :
    ContinuousAt (fun β ↦ paramXi α β (halfPeriod α β)) β₀ := by
  have htriple : ContinuousAt (fun β ↦ paramTriple α β (halfPeriod α β)) β₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let s₀ := halfPeriod α β₀
    have hs₀_pos := halfPeriod_pos hα hβ₀
    let T := s₀ + 1
    have hT_pos : 0 < T := by positivity
    have hc_at : ContinuousAt (paramTriple α β₀) s₀ :=
      ((continuousOn_paramTriple α β₀).continuousWithinAt hs₀_pos.le).continuousAt
        (Ici_mem_nhds hs₀_pos)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hc_at (ε / 2) (half_pos hε)
    let δt := min δ₁ (min 1 (s₀ / 2))
    have hδt_pos : 0 < δt := lt_min hδ₁_pos (lt_min zero_lt_one (half_pos hs₀_pos))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp
      (continuousAt_halfPeriod hα hβ₀) δt hδt_pos
    let C : ℝ := (2 * |α| * T ^ 2) * Real.exp (max 1 (2 * |α|) * T)
    have hC_nn : 0 ≤ C := by positivity
    let δ₃ := (ε / 2) / (C + 1)
    have hδ₃_pos : 0 < δ₃ := div_pos (half_pos hε) (by linarith)
    refine ⟨min δ₂ δ₃, lt_min hδ₂_pos hδ₃_pos, fun {β} hdist ↦ ?_⟩
    have hs_dist : dist (halfPeriod α β) s₀ < δt :=
      hδ₂ (lt_of_lt_of_le hdist (min_le_left _ _))
    have hs_mem : halfPeriod α β ∈ Icc 0 T := by
      rw [Real.dist_eq, abs_lt] at hs_dist
      refine ⟨?_, ?_⟩
      · linarith [min_le_right δ₁ (min 1 (s₀ / 2)), min_le_right (1 : ℝ) (s₀ / 2)]
      · linarith [min_le_right δ₁ (min 1 (s₀ / 2)), min_le_left (1 : ℝ) (s₀ / 2)]
    have ht1 : dist (paramTriple α β (halfPeriod α β)) (paramTriple α β₀ (halfPeriod α β)) <
        ε / 2 := by
      rw [dist_eq_norm]
      have hgr := norm_paramTriple_sub_le (α := α) (β₁ := β) (β₂ := β₀) hT_pos.le
        (halfPeriod α β) hs_mem
      have hbd : |β - β₀| < δ₃ := by
        rw [← Real.dist_eq]; exact lt_of_lt_of_le hdist (min_le_right _ _)
      have hmul : C * |β - β₀| < (C + 1) * δ₃ := by
        rcases eq_or_lt_of_le (abs_nonneg (β - β₀)) with h0 | hpos
        · rw [← h0, mul_zero]; exact mul_pos (by linarith) hδ₃_pos
        · exact mul_lt_mul'' (by linarith) hbd (by linarith) hpos.le
      have hdiv : (C + 1) * δ₃ = ε / 2 := by dsimp only [δ₃]; field_simp [(by linarith : C + 1 ≠ 0)]
      have hgr' : ‖paramTriple α β (halfPeriod α β) - paramTriple α β₀ (halfPeriod α β)‖ ≤
          C * |β - β₀| := by
        calc ‖paramTriple α β (halfPeriod α β) - paramTriple α β₀ (halfPeriod α β)‖
          _ ≤ (2 * |α| * T ^ 2 * |β - β₀|) * Real.exp (max 1 (2 * |α|) * T) := hgr
          _ = C * |β - β₀| := by dsimp only [C]; ring
      linarith
    have ht2 : dist (paramTriple α β₀ (halfPeriod α β)) (paramTriple α β₀ s₀) < ε / 2 :=
      hδ₁ (lt_of_lt_of_le hs_dist (min_le_left _ _))
    exact (dist_triangle _ (paramTriple α β₀ (halfPeriod α β)) _).trans_lt (by linarith)
  have hfun : (fun β ↦ paramXi α β (halfPeriod α β)) =
      fun β ↦ (paramTriple α β (halfPeriod α β)).1 * Real.cos β +
        (paramTriple α β (halfPeriod α β)).2.1 * Real.sin β := by
    ext β; rw [paramXi_def, paramX_def, paramY_def]
  rw [hfun]
  exact ((continuousAt_fst.comp htriple).mul Real.continuous_cos.continuousAt).add
    (((continuousAt_fst.comp continuousAt_snd).comp htriple).mul Real.continuous_sin.continuousAt)

theorem paramD_halfPeriod_sub_of_paramXi_eq_zero {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0)
    (hs : s ∈ Icc 0 (halfPeriod α β)) :
    paramD α β (halfPeriod α β - s) = paramD α β s := by
  rw [paramD_def, paramD_def, paramXi_halfPeriod_sub hα hβ hs, hxi, zero_sub,
    paramEta_halfPeriod_sub hα hβ hs, paramPsi_halfPeriod_sub hα hβ hs,
    sin_neg_two_pi_sub, cos_neg_two_pi_sub]
  ring

theorem paramD_pos_on_Ioo_halfPeriod_of_paramXi_eq_zero {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0)
    (hs : s ∈ Ioo 0 (halfPeriod α β)) : 0 < paramD α β s := by
  rcases le_or_gt s (halfPeriod α β / 2) with hle | hgt
  · exact paramD_pos_on_Ioc_halfMidTime hα hβ ⟨hs.1, hle⟩
  · rw [← paramD_halfPeriod_sub_of_paramXi_eq_zero hα hβ hxi (Ioo_subset_Icc_self hs)]
    exact paramD_pos_on_Ioc_halfMidTime hα hβ ⟨sub_pos.mpr hs.2, by linarith⟩

theorem paramR_halfPeriod_add_of_paramXi_eq_zero {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (hs : 0 ≤ s) :
    paramR α β (halfPeriod α β + s) = paramR α β s := by
  rw [paramR_eq_sqrt_xi_eta, paramR_eq_sqrt_xi_eta, paramXi_halfPeriod_add hα hβ hs, hxi,
    zero_add, paramEta_halfPeriod_add hα hβ hs, neg_sq]

theorem paramD_halfPeriod_add_of_paramXi_eq_zero {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (hs : 0 ≤ s) :
    paramD α β (halfPeriod α β + s) = -paramD α β s := by
  rw [paramD_def, paramD_def, paramXi_halfPeriod_add hα hβ hs, hxi, zero_add,
    paramEta_halfPeriod_add hα hβ hs, paramPsi_halfPeriod_add hα hβ hs,
    sin_neg_two_pi_sub, cos_neg_two_pi_sub]
  ring

theorem paramCosSigma_halfPeriod_add_of_paramXi_eq_zero {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (hs : 0 ≤ s) :
    paramCosSigma α β (halfPeriod α β + s) = paramCosSigma α β s := by
  rw [paramCosSigma_eq_paramN_div, paramCosSigma_eq_paramN_div,
    paramR_halfPeriod_add_of_paramXi_eq_zero hα hβ hxi hs]
  congr 1
  rw [paramN_def, paramN_def, paramXi_halfPeriod_add hα hβ hs, hxi, zero_add,
    paramEta_halfPeriod_add hα hβ hs, paramPsi_halfPeriod_add hα hβ hs,
    sin_neg_two_pi_sub, cos_neg_two_pi_sub]
  ring

private lemma nat_mul_halfPeriod_add_rec {f : ℝ → ℝ} {s₁ c : ℝ} (hs₁ : 0 ≤ s₁)
    (hstep : ∀ t, 0 ≤ t → f (s₁ + t) = c * f t) (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    f ((k : ℝ) * s₁ + s) = c ^ k * f s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnn : 0 ≤ (k : ℝ) * s₁ + s := add_nonneg (mul_nonneg (Nat.cast_nonneg k) hs₁) hs
    rw [Nat.cast_succ, add_mul, one_mul,
      show (k : ℝ) * s₁ + s₁ + s = s₁ + ((k : ℝ) * s₁ + s) by ring,
      hstep _ hnn, ih, pow_succ]
    ring

theorem paramR_nat_mul_halfPeriod_add_of_paramXi_eq_zero {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (k : ℕ) (hs : 0 ≤ s) :
    paramR α β ((k : ℝ) * halfPeriod α β + s) = paramR α β s := by
  simpa using nat_mul_halfPeriod_add_rec (c := 1) (halfPeriod_pos hα hβ).le
    (fun t ht ↦ by simpa using paramR_halfPeriod_add_of_paramXi_eq_zero hα hβ hxi ht) k hs

theorem paramCosSigma_nat_mul_halfPeriod_add_of_paramXi_eq_zero {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (k : ℕ) (hs : 0 ≤ s) :
    paramCosSigma α β ((k : ℝ) * halfPeriod α β + s) = paramCosSigma α β s := by
  simpa using nat_mul_halfPeriod_add_rec (c := 1) (halfPeriod_pos hα hβ).le
    (fun t ht ↦ by simpa using paramCosSigma_halfPeriod_add_of_paramXi_eq_zero hα hβ hxi ht) k hs

theorem paramD_nat_mul_halfPeriod_add_of_paramXi_eq_zero {α β s : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (k : ℕ) (hs : 0 ≤ s) :
    paramD α β ((k : ℝ) * halfPeriod α β + s) = (-1 : ℝ) ^ k * paramD α β s :=
  nat_mul_halfPeriod_add_rec (c := -1) (halfPeriod_pos hα hβ).le
    (fun t ht ↦ by rw [paramD_halfPeriod_add_of_paramXi_eq_zero hα hβ hxi ht]; ring) k hs

theorem paramR_nat_mul_halfPeriod_eq_zero_of_paramXi_eq_zero {α β : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (k : ℕ) :
    paramR α β ((k : ℝ) * halfPeriod α β) = 0 := by
  rw [paramR_eq_sqrt_xi_eta, paramXi_nat_mul_halfPeriod hα hβ k, hxi, mul_zero,
    paramEta_nat_mul_halfPeriod hα hβ k]
  simp

private lemma nat_floor_decomp {s₁ t : ℝ} (hs₁ : 0 < s₁) (ht : 0 ≤ t) :
    ∃ k : ℕ, ∃ s ∈ Ico 0 s₁, t = (k : ℝ) * s₁ + s := by
  let k : ℕ := Nat.floor (t / s₁)
  let s : ℝ := t - (k : ℝ) * s₁
  have h1 : (k : ℝ) * s₁ ≤ t := by
    have hle := Nat.floor_le (div_nonneg ht hs₁.le)
    exact (le_div_iff₀ hs₁).mp hle
  have h2 : t < ((k : ℝ) + 1) * s₁ := by
    have hlt := Nat.lt_floor_add_one (t / s₁)
    exact (div_lt_iff₀ hs₁).mp hlt
  exact ⟨k, s, ⟨sub_nonneg.mpr h1, by linarith⟩, by dsimp only [s]; ring⟩

theorem paramR_pos_of_ne_nat_mul_halfPeriod_of_paramXi_eq_zero {α β t : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (ht : 0 < t)
    (hne : ∀ k : ℕ, t ≠ (k : ℝ) * halfPeriod α β) : 0 < paramR α β t := by
  obtain ⟨k, s, hs, rfl⟩ := nat_floor_decomp (halfPeriod_pos hα hβ) ht.le
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · exact absurd (by ring) (hne k)
    · exact hpos
  rw [paramR_nat_mul_halfPeriod_add_of_paramXi_eq_zero hα hβ hxi k hs.1]
  exact paramR_pos_on_Ioo_halfPeriod hα hβ ⟨hs_pos, hs.2⟩

theorem abs_paramCosSigma_lt_one_of_paramR_pos_of_paramXi_eq_zero {α β t : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (ht : 0 < t)
    (hR : 0 < paramR α β t) : |paramCosSigma α β t| < 1 := by
  obtain ⟨k, s, hs, rfl⟩ := nat_floor_decomp (halfPeriod_pos hα hβ) ht.le
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hs.1 with rfl | hpos
    · rw [add_zero, paramR_nat_mul_halfPeriod_eq_zero_of_paramXi_eq_zero hα hβ hxi k] at hR
      exact absurd hR (lt_irrefl 0)
    · exact hpos
  rw [abs_paramCosSigma_lt_one_iff hR,
    paramD_nat_mul_halfPeriod_add_of_paramXi_eq_zero hα hβ hxi k hs.1]
  exact mul_ne_zero (pow_ne_zero k (by norm_num))
    (paramD_pos_on_Ioo_halfPeriod_of_paramXi_eq_zero hα hβ hxi ⟨hs_pos, hs.2⟩).ne'

theorem paramCosSigma_ne_one_of_paramXi_eq_zero {α β t : ℝ} (hα : 0 < α)
    (hβ : β ∈ Ioo 0 Real.pi) (hxi : paramXi α β (halfPeriod α β) = 0) (ht : 0 < t)
    (hR : 0 < paramR α β t) : paramCosSigma α β t ≠ 1 :=
  (abs_lt.mp (abs_paramCosSigma_lt_one_of_paramR_pos_of_paramXi_eq_zero hα hβ hxi ht hR)).2.ne

/-- Existence of a figure-8 parameter `β* ∈ (π / 6, π / 2)` for `α = 1`, whose trajectory
repeatedly hits the origin at `k * s₁` while satisfying `|cos Σ| < 1` and `cos Σ ≠ 1`
wherever `R > 0`. -/
theorem exists_figure8_beta :
    ∃ βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2),
      paramXi 1 βStar (halfPeriod 1 βStar) = 0 ∧
      (∀ k : ℕ, paramR 1 βStar ((k : ℝ) * halfPeriod 1 βStar) = 0) ∧
      (∀ t > 0, (∀ k : ℕ, t ≠ (k : ℝ) * halfPeriod 1 βStar) → 0 < paramR 1 βStar t) ∧
      (∀ t > 0, 0 < paramR 1 βStar t → |paramCosSigma 1 βStar t| < 1) ∧
      (∀ t > 0, 0 < paramR 1 βStar t → paramCosSigma 1 βStar t ≠ 1) := by
  let f : ℝ → ℝ := fun β ↦ paramXi 1 β (halfPeriod 1 β)
  have hsub : Icc (Real.pi / 6) (Real.pi / 2) ⊆ Ioo 0 Real.pi := fun β hβ ↦
    ⟨by linarith [Real.pi_pos, hβ.1], by linarith [Real.pi_pos, hβ.2]⟩
  have hf_cont : ContinuousOn f (Icc (Real.pi / 6) (Real.pi / 2)) := fun β hβ ↦
    (continuousAt_paramXi_halfPeriod one_pos (hsub hβ)).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (f (Real.pi / 6)) (f (Real.pi / 2)) :=
    ⟨paramXi_one_pi_div_six_halfPeriod_neg.le, paramXi_one_pi_div_two_halfPeriod_pos.le⟩
  obtain ⟨βStar, hβ_mem, hf0⟩ := intermediate_value_Icc
    (by linarith [Real.pi_pos] : Real.pi / 6 ≤ Real.pi / 2) hf_cont h0_mem
  have hβ_Ioo : βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2) := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hβ_mem.1 with rfl | hlt
      · exact absurd hf0 paramXi_one_pi_div_six_halfPeriod_neg.ne
      · exact hlt
    · rcases eq_or_lt_of_le hβ_mem.2 with rfl | hlt
      · exact absurd hf0 paramXi_one_pi_div_two_halfPeriod_pos.ne'
      · exact hlt
  have hβ_pi : βStar ∈ Ioo 0 Real.pi := hsub (Ioo_subset_Icc_self hβ_Ioo)
  exact ⟨βStar, hβ_Ioo, hf0,
    fun k ↦ paramR_nat_mul_halfPeriod_eq_zero_of_paramXi_eq_zero one_pos hβ_pi hf0 k,
    fun t ht hne ↦ paramR_pos_of_ne_nat_mul_halfPeriod_of_paramXi_eq_zero one_pos hβ_pi hf0 ht hne,
    fun t ht hR ↦ abs_paramCosSigma_lt_one_of_paramR_pos_of_paramXi_eq_zero one_pos hβ_pi hf0 ht hR,
    fun t ht hR ↦ paramCosSigma_ne_one_of_paramXi_eq_zero one_pos hβ_pi hf0 ht hR⟩

end Papers.arxiv_2201_02021
