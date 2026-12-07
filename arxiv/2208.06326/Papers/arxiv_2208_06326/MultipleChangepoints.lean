module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.SlicedEstimators

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Multiple-Changepoint Consistency and Localization Rate (Corollary 7)

This module formalizes Corollary 7 (`\label{Cor:Multiple}`, `cpreg.tex:531-537, 1170-1180`) of
Gao and Wang (`arXiv:2208.06326v2`): under Conditions 1 and 3 (`IsMultipleChangepointRegime`) with
`α < 1 / 6`, `Δτ > 3 * (1 - η)`, `k log p / n → 0`, sparsity `‖θ^{(i)}‖_0 ≤ k`, bounded jump
norm `‖θ^{(i)}‖_2 ≤ 1`, and SNR `c' √k log p / √n ≤ ‖θ^{(i)}‖_2`, `narrowestOverThreshold` using
the continuous unit-triangle interval coupling returns strictly increasing estimates of exact count
`ν` within rate `C' λ √k log p / (√n ‖θ^{(i)}‖_2)` for all sufficiently large `p` with
probability at least `1 - ν exp(-Δτ ^ 2 M / 36)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

private theorem cor_multiple_null_slice_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p ν : ℕ} {z : Fin (ν + 2) → ℕ} {β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)}
    {α Δτ lam T : ℝ}
    (hp2 : 2 ≤ p) (hα0 : 0 < α) (hα_half : α < 1 / 2) (hΔτ0 : 0 < Δτ)
    (hhz : IsChangepointGrid n z) (hlog_ap : Real.log (p : ℝ) ≤ α * (p : ℝ)) (hT_pos : 0 < T)
    (hlam_ge : (24 * √2 / √(α * (1 - α))) * Real.log (p : ℝ) ≤ lam)
    {X X_aux : Ω → Matrix (Fin n) (Fin p) ℝ} {ε ε_aux : Ω → EuclideanSpace ℝ (Fin n)}
    (hXp : IsGaussianDesign X μ) (hεp : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ)
    (hindp : IndepFun X ε μ) (se : ℕ × ℕ) :
    μ.real (
      (fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
        {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
            (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
          (IsNullTrimmedInterval n z (Δτ / 6) se ∧ se.2 ≤ n) ∧
          sliceSingleTest q.1.1 (regressionResponse q.1.1 z β q.1.2) α lam T (Δτ / 6) se ≠ 0}) ≤
      3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  by_cases hcond : IsNullTrimmedInterval n z (Δτ / 6) se ∧ se.2 ≤ n
  · rcases hcond with ⟨hnull, hse_le⟩
    set ab := trimmedEndpoints n (Δτ / 6) se.1 se.2
    have hab_le : ab.2 ≤ n := trimmedEndpoints_snd_le hse_le (div_nonneg hΔτ0.le (by norm_num))
    by_cases hp_sub : p < ab.2 - ab.1
    · have hab_lt : ab.1 < ab.2 := by omega
      have hno := isNullTrimmedInterval_no_interior hnull rfl hab_lt
      obtain ⟨r₀, hr₀⟩ := sliceResponse_regressionResponse_null β hhz hab_lt hab_le hno
      have hlog_an' : Real.log (p : ℝ) ≤ α * ((ab.2 - ab.1 : ℕ) : ℝ) :=
        hlog_ap.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hp_sub.le) hα0.le)
      have hnull_meas := measureReal_singleChangeTestPrime_null_ne_zero_le hp2 hp_sub hα0
        hα_half hlog_an' hT_pos hlam_ge 0 (β r₀)
        (hasLaw_sliceDesign hab_le (isGaussianDesign_iff.mp hXp))
        (hasLaw_sliceResponse hab_le hεp)
        (hindp.comp (measurable_sliceDesign ab.1 ab.2 hab_le)
          (measurable_sliceResponse ab.1 ab.2 hab_le))
      have hpre_eq : (fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
          {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
              (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
            (IsNullTrimmedInterval n z (Δτ / 6) se ∧ se.2 ≤ n) ∧
            sliceSingleTest q.1.1 (regressionResponse q.1.1 z β q.1.2) α lam T (Δτ / 6) se ≠ 0} =
          {ω | singleChangeTestPrime (sliceDesign (X ω) ab.1 ab.2 hab_le)
            (singleRegressionResponse (sliceDesign (X ω) ab.1 ab.2 hab_le) 0
              (β r₀) (β r₀) (sliceResponse (ε ω) ab.1 ab.2 hab_le))
            α lam T ≠ 0} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, hnull, hse_le, and_self, true_and]
        rw [sliceSingleTest_def, dite_eq_left hab_le, hr₀ (X ω) (ε ω)]
      rw [hpre_eq]
      refine hnull_meas.trans ?_
      have hn'_le : ((ab.2 - ab.1 : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : ab.2 - ab.1 ≤ n)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'_le (by positivity))
        (Real.rpow_nonneg (Nat.cast_nonneg p) _)
    · have hempty : (fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
          {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
              (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
            (IsNullTrimmedInterval n z (Δτ / 6) se ∧ se.2 ≤ n) ∧
            sliceSingleTest q.1.1 (regressionResponse q.1.1 z β q.1.2) α lam T (Δτ / 6) se ≠ 0} =
          ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_not]
        intro _
        rw [sliceSingleTest_def, dite_eq_left hab_le, singleChangeTestPrime_def,
          ite_eq_right hp_sub]
      rw [hempty, measureReal_empty]
      positivity
  · have hempty : (fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
        {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
            (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
          (IsNullTrimmedInterval n z (Δτ / 6) se ∧ se.2 ≤ n) ∧
          sliceSingleTest q.1.1 (regressionResponse q.1.1 z β q.1.2) α lam T (Δτ / 6) se ≠ 0} =
        ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h ↦ absurd h hcond
    rw [hempty, measureReal_empty]
    positivity

private theorem cor_multiple_seeded_slice_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p ν k : ℕ} {z : Fin (ν + 2) → ℕ} {β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)}
    {α η Δτ τ₀ η₀ lam T C_sig c_exp₁ c_exp : ℝ}
    (hp2 : 2 ≤ p) (hα0 : 0 < α) (hα_half : α < 1 / 2) (hΔτ0 : 0 < Δτ) (hη1 : η < 1)
    (hη₀ : η₀ = (Δτ - 3 * (1 - η)) / (2 * Δτ)) (hη₀_pos : 0 < η₀)
    (hτ₀_pos : 0 < τ₀) (hτ₀_le : τ₀ ≤ 1 / 6)
    (hhz : IsChangepointGrid n z)
    (hsp : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ < (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (hn24p : 24 ≤ (n : ℝ) * Δτ) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hp_n_le : (p : ℝ) / (n : ℝ) ≤ (1 - η) + min (Δτ / 6) (η₀ * Δτ / 6))
    (h1_n_le : (1 : ℝ) / (n : ℝ) ≤ min (Δτ / 6) (η₀ * Δτ / 6))
    (hlog_ap : Real.log (p : ℝ) ≤ α * (p : ℝ)) (hp8a : 8 / (1 - 2 * α) ≤ (p : ℝ))
    (i : Fin ν)
    (hsigp : (C_sig / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) ≤
      η₀ * τ₀ * √Δτ / 2)
    (hθk' : l0Norm (singleChangeDiff (β i.castSucc) (β i.succ)) ≤ k)
    (hlam_nn : 0 ≤ lam)
    (hT_sep_base : T + √(k : ℝ) * lam +
        (24 / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) ≤
      η₀ * τ₀ * (√Δτ / 2 * √(n : ℝ)) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)
    (hc_exp₁_ge : c_exp ≤ c_exp₁)
    (halt : ∀ {n' p' z' k' : ℕ} {α' lam' T' : ℝ},
      0 < α' → α' < 1 / 2 → 2 ≤ p' → p' < n' →
      Real.log (p' : ℝ) ≤ α' * (n' : ℝ) → 8 / (1 - 2 * α') ≤ (n' : ℝ) →
      η₀ ≤ ((n' : ℝ) - (p' : ℝ)) / (n' : ℝ) →
      τ₀ * (n' : ℝ) ≤ (z' : ℝ) → (z' : ℝ) ≤ (1 - τ₀) * (n' : ℝ) →
      (C_sig / √(α' * (1 - α'))) * √((k' : ℝ) * Real.log (p' : ℝ)) ≤ η₀ * τ₀ * √(n' : ℝ) →
      ∀ {β₁ β₂ : EuclideanSpace ℝ (Fin p')},
        l0Norm (singleChangeDiff β₁ β₂) ≤ k' → 0 ≤ lam' →
        T' + √(k' : ℝ) * lam' + (24 / √(α' * (1 - α'))) * √((k' : ℝ) * Real.log (p' : ℝ)) ≤
          η₀ * τ₀ * √(n' : ℝ) * ‖singleChangeDiff β₁ β₂‖ →
        ∀ {X' : Ω → Matrix (Fin n') (Fin p') ℝ} {ε' : Ω → EuclideanSpace ℝ (Fin n')},
          HasLaw X' (stdGaussianMatrix n' p') μ →
          HasLaw ε' (stdGaussian (EuclideanSpace ℝ (Fin n'))) μ →
          IndepFun X' ε' μ →
          μ.real {ω | singleChangeTestPrime (X' ω)
              (singleRegressionResponse (X' ω) z' β₁ β₂ (ε' ω)) α' lam' T' ≠ 1} ≤
            10 * Real.exp (-c_exp₁ * (p' : ℝ)) + 40 * (n' : ℝ) * (p' : ℝ) ^ (-6 : ℝ) +
              3 * (n' : ℝ) * (p' : ℝ) ^ (-4 : ℝ))
    {X X_aux : Ω → Matrix (Fin n) (Fin p) ℝ} {ε ε_aux : Ω → EuclideanSpace ℝ (Fin n)}
    (hXp : IsGaussianDesign X μ) (hεp : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ)
    (hindp : IndepFun X ε μ) (se : ℕ × ℕ) :
    μ.real (
      (fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
        {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
            (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
          (IsSeededInterval n z Δτ i se ∧ se.2 ≤ n) ∧
          sliceSingleTest q.1.1 (regressionResponse q.1.1 z β q.1.2) α lam T (Δτ / 6) se ≠ 1}) ≤
      10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
        3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  by_cases hcond : IsSeededInterval n z Δτ i se ∧ se.2 ≤ n
  · rcases hcond with ⟨hseed, hse_le⟩
    obtain ⟨hab_lt, hab_le, hn'_ge3, hn'_ge4, ha_lo, ha_hi, hb_lo, hb_hi, hz_lo', hz_hi'⟩ :=
      seeded_trimmed_bounds hhz hsp hΔτ0 hn24p rfl hτ₀_le hseed hse_le
    set ab := trimmedEndpoints n (Δτ / 6) se.1 se.2
    set n' := ab.2 - ab.1
    set z' := z i.castSucc.succ - ab.1
    obtain ⟨hp_n', hη_n'⟩ :=
      eta_slice_margin hη₀ hη₀_pos hη1 hΔτ0 hn_pos hp_n_le h1_n_le hn'_ge3
    have hlog_an' : Real.log (p : ℝ) ≤ α * (n' : ℝ) :=
      hlog_ap.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hp_n'.le) hα0.le)
    have hn8' : 8 / (1 - 2 * α) ≤ (n' : ℝ) :=
      hp8a.trans (by exact_mod_cast hp_n'.le)
    have hrn'_ge : √Δτ / 2 * √(n : ℝ) ≤ √(n' : ℝ) := by
      have h1 : (n : ℝ) * Δτ / 4 = (√Δτ / 2 * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hΔτ0.le, Real.sq_sqrt hn_pos.le]; ring
      calc √Δτ / 2 * √(n : ℝ)
          = √((√Δτ / 2 * √(n : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = √((n : ℝ) * Δτ / 4) := by rw [h1]
        _ ≤ √(n' : ℝ) := Real.sqrt_le_sqrt hn'_ge4
    have hk_sig' : (C_sig / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) ≤
        η₀ * τ₀ * √(n' : ℝ) := by
      have h1 : (C_sig / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) =
          ((C_sig / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))) * √(n : ℝ) := by
        rw [Real.sqrt_div (by positivity)]
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
      rw [h1]
      calc ((C_sig / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))) * √(n : ℝ)
          ≤ (η₀ * τ₀ * √Δτ / 2) * √(n : ℝ) := mul_le_mul_of_nonneg_right hsigp (Real.sqrt_nonneg _)
        _ = η₀ * τ₀ * (√Δτ / 2 * √(n : ℝ)) := by ring
        _ ≤ η₀ * τ₀ * √(n' : ℝ) := mul_le_mul_of_nonneg_left hrn'_ge (by positivity)
    have hT_sep' : T + √(k : ℝ) * lam +
        (24 / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) ≤
        η₀ * τ₀ * √(n' : ℝ) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖ :=
      hT_sep_base.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hrn'_ge (by positivity)) (norm_nonneg _))
    have halt_meas := halt hα0 hα_half hp2 hp_n' hlog_an' hn8' hη_n' hz_lo' hz_hi' hk_sig'
      hθk' hlam_nn hT_sep'
      (hasLaw_sliceDesign hab_le (isGaussianDesign_iff.mp hXp))
      (hasLaw_sliceResponse hab_le hεp)
      (hindp.comp (measurable_sliceDesign ab.1 ab.2 hab_le)
        (measurable_sliceResponse ab.1 ab.2 hab_le))
    have hpre_eq : (fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
        {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
            (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
          (IsSeededInterval n z Δτ i se ∧ se.2 ≤ n) ∧
          sliceSingleTest q.1.1 (regressionResponse q.1.1 z β q.1.2) α lam T (Δτ / 6) se ≠ 1} =
        {ω | singleChangeTestPrime (sliceDesign (X ω) ab.1 ab.2 hab_le)
          (singleRegressionResponse (sliceDesign (X ω) ab.1 ab.2 hab_le) z'
            (β i.castSucc) (β i.succ) (sliceResponse (ε ω) ab.1 ab.2 hab_le))
          α lam T ≠ 1} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hseed, hse_le, and_self, true_and]
      rw [sliceSingleTest_def, dite_eq_left hab_le,
        sliceResponse_regressionResponse_single hhz hab_le i ha_lo ha_hi hb_lo hb_hi]
    rw [hpre_eq]
    have hn'_le : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n' ≤ n)
    have hexp_le : Real.exp (-c_exp₁ * (p : ℝ)) ≤ Real.exp (-c_exp * (p : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc_exp₁_ge) (Nat.cast_nonneg p))
    have hp6_nn : 0 ≤ (p : ℝ) ^ (-6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hp4_nn : 0 ≤ (p : ℝ) ^ (-4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    refine halt_meas.trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'_le (by positivity)) hp6_nn
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'_le (by positivity)) hp4_nn
  · have hempty : (fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
        {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
            (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
          (IsSeededInterval n z Δτ i se ∧ se.2 ≤ n) ∧
          sliceSingleTest q.1.1 (regressionResponse q.1.1 z β q.1.2) α lam T (Δτ / 6) se ≠ 1} =
        ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h ↦ absurd h hcond
    rw [hempty, measureReal_empty]
    positivity

private theorem cor_multiple_localizable_slice_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ]
    {n p ν k : ℕ} {z : Fin (ν + 2) → ℕ} {β : Fin (ν + 1) → EuclideanSpace ℝ (Fin p)}
    {α α₀ η Δτ τ₀ η₀ lam c_lam c_sig C_rate c_exp₂ c_exp : ℝ}
    (hp2 : 2 ≤ p) (hα₀0 : 0 < α₀) (hΔτ0 : 0 < Δτ) (hη1 : η < 1)
    (hη₀ : η₀ = (Δτ - 3 * (1 - η)) / (2 * Δτ)) (hη₀_pos : 0 < η₀)
    (hτ₀_le : τ₀ ≤ 1 / 6)
    (hhz : IsChangepointGrid n z)
    (hsp : ∀ r : Fin (ν + 1), (n : ℝ) * Δτ < (z r.succ : ℝ) - (z r.castSucc : ℝ))
    (hn_pos : (0 : ℝ) < (n : ℝ)) (hlog_nn : 0 ≤ Real.log (p : ℝ))
    (hp_n_le : (p : ℝ) / (n : ℝ) ≤ (1 - η) + min (Δτ / 6) (η₀ * Δτ / 6))
    (h1_n_le : (1 : ℝ) / (n : ℝ) ≤ min (Δτ / 6) (η₀ * Δτ / 6))
    (hlog_a0p : Real.log (p : ℝ) ≤ α₀ * (p : ℝ))
    (hlog_rtp : C_rate * Real.log (p : ℝ) ≤ √(p : ℝ))
    (hp8a : 8 / (1 - 2 * α) ≤ (p : ℝ)) (hp8a0 : 8 / (1 - 2 * α₀) ≤ (p : ℝ))
    (hlocknp : C_rate * √(3 / Δτ * ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ))) ≤ 1)
    (hk1 : 1 ≤ k) (hC_rate : 0 ≤ C_rate) (hc_lam : 0 < c_lam) (hc_sig : 0 < c_sig)
    (hc_exp₂_ge : c_exp ≤ c_exp₂)
    (i : Fin ν)
    (hθk' : l0Norm (singleChangeDiff (β i.castSucc) (β i.succ)) ≤ k)
    (hθ1' : ‖singleChangeDiff (β i.castSucc) (β i.succ)‖ ≤ 1)
    (hlam_ge : c_lam * Real.log (p : ℝ) ≤ lam)
    (hsnr_base : c_sig * √(k : ℝ) * lam / (√Δτ / √3 * √(n : ℝ)) ≤
      ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)
    (φ_i : ℝ)
    (hφ_def : φ_i = C_rate * √Δτ * (√((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
      √(Real.log (p : ℝ)) / (√(n : ℝ) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)))
    (hloc : ∀ {n' p' z' k' : ℕ},
      2 ≤ p' → p' < n' → 1 ≤ k' →
      Real.log (p' : ℝ) ≤ α₀ * (n' : ℝ) →
      8 / (1 - 2 * α) ≤ (n' : ℝ) → 8 / (1 - 2 * α₀) ≤ (n' : ℝ) →
      η₀ ≤ ((n' : ℝ) - (p' : ℝ)) / (n' : ℝ) →
      τ₀ * (n' : ℝ) ≤ (z' : ℝ) → (z' : ℝ) ≤ (1 - τ₀) * (n' : ℝ) →
      C_rate * Real.log (p' : ℝ) ≤ √(n' : ℝ) →
      C_rate * √((k' : ℝ) * Real.log (p' : ℝ) / (n' : ℝ)) ≤ 1 →
      ∀ {β₁ β₂ : EuclideanSpace ℝ (Fin p')} {lam' : ℝ},
        l0Norm (singleChangeDiff β₁ β₂) ≤ k' → ‖singleChangeDiff β₁ β₂‖ ≤ 1 →
        c_lam * Real.log (p' : ℝ) ≤ lam' →
        c_sig * √(k' : ℝ) * lam' / √(n' : ℝ) ≤ ‖singleChangeDiff β₁ β₂‖ →
        ∀ {X' X_aux' : Ω → Matrix (Fin n') (Fin p') ℝ}
          {ε' ε_aux' : Ω → EuclideanSpace ℝ (Fin n')},
          HasLaw X' (stdGaussianMatrix n' p') μ →
          HasLaw ε' (stdGaussian (EuclideanSpace ℝ (Fin n'))) μ →
          IndepFun X' ε' μ →
          HasLaw X_aux' (stdGaussianMatrix n' p') μ →
          HasLaw ε_aux' (stdGaussian (EuclideanSpace ℝ (Fin n'))) μ →
          IndepFun X_aux' ε_aux' μ →
          IndepFun (fun ω ↦ (X_aux' ω, ε_aux' ω)) (fun ω ↦ (X' ω, ε' ω)) μ →
          μ.real {ω | C_rate * (√((k' : ℝ) * Real.log (p' : ℝ) / (n' : ℝ)) +
              √(Real.log (p' : ℝ)) / (√(n' : ℝ) * ‖singleChangeDiff β₁ β₂‖)) <
            |(sampleSplitEstimator (X' ω) (X_aux' ω)
                (singleRegressionResponse (X' ω) z' β₁ β₂ (ε' ω))
                (singleRegressionResponse (X_aux' ω) z' β₁ β₂ (ε_aux' ω))
                lam' α : ℝ) - (z' : ℝ)| / (n' : ℝ)} ≤
            20 * Real.exp (-c_exp₂ * (p' : ℝ)) + 6 * (n' : ℝ) * Real.exp (-c_exp₂ * (p' : ℝ)) +
              80 * (n' : ℝ) * (p' : ℝ) ^ (-6 : ℝ) + 11 * (n' : ℝ) * (p' : ℝ) ^ (-4 : ℝ))
    {X X_aux : Ω → Matrix (Fin n) (Fin p) ℝ} {ε ε_aux : Ω → EuclideanSpace ℝ (Fin n)}
    (hXp : IsGaussianDesign X μ) (hεp : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ)
    (hindp : IndepFun X ε μ)
    (hXap : IsGaussianDesign X_aux μ)
    (hεap : HasLaw ε_aux (stdGaussian (EuclideanSpace ℝ (Fin n))) μ)
    (hindap : IndepFun X_aux ε_aux μ)
    (hcopyp : IndepFun (fun ω ↦ (X_aux ω, ε_aux ω)) (fun ω ↦ (X ω, ε ω)) μ)
    (se : ℕ × ℕ) :
    μ.real (
      (fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
        {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
            (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
          (IsLocalizableInterval n z Δτ i se ∧ se.2 ≤ n) ∧
          (n : ℝ) * φ_i <
            |(sliceSampleSplit q.1.1 q.2.1
                (regressionResponse q.1.1 z β q.1.2)
                (regressionResponse q.2.1 z β q.2.2) α lam se : ℝ) -
              ((z i.castSucc.succ : ℝ) - (se.1 : ℝ))|}) ≤
      20 * Real.exp (-c_exp * (p : ℝ)) + 6 * (n : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
        80 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) + 11 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  by_cases hcond : IsLocalizableInterval n z Δτ i se ∧ se.2 ≤ n
  · rcases hcond with ⟨hloc_int, hse_le⟩
    obtain ⟨hn'_ge3, hn'_le, hs_lo, hs_lt, hz_lt, he_hi, hz_lo', hz_hi'⟩ :=
      localizable_slice_bounds hhz hsp hΔτ0 hn_pos hτ₀_le hloc_int
    set n' := se.2 - se.1
    set z' := z i.castSucc.succ - se.1
    have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
    obtain ⟨hp_n', hη_n'⟩ :=
      eta_slice_margin hη₀ hη₀_pos hη1 hΔτ0 hn_pos hp_n_le h1_n_le
        ((sub_le_self _ zero_le_one).trans hn'_ge3)
    have hlog_an0' : Real.log (p : ℝ) ≤ α₀ * (n' : ℝ) :=
      hlog_a0p.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hp_n'.le) hα₀0.le)
    have hn8' : 8 / (1 - 2 * α) ≤ (n' : ℝ) := hp8a.trans (by exact_mod_cast hp_n'.le)
    have hn8_0' : 8 / (1 - 2 * α₀) ≤ (n' : ℝ) := hp8a0.trans (by exact_mod_cast hp_n'.le)
    have hlog_rn' : C_rate * Real.log (p : ℝ) ≤ √(n' : ℝ) :=
      hlog_rtp.trans (Real.sqrt_le_sqrt (by exact_mod_cast hp_n'.le))
    have hk_rn' : C_rate * √((k : ℝ) * Real.log (p : ℝ) / (n' : ℝ)) ≤ 1 := by
      have hdiv_le : (k : ℝ) * Real.log (p : ℝ) / (n' : ℝ) ≤
          3 / Δτ * ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
        calc (k : ℝ) * Real.log (p : ℝ) / (n' : ℝ)
            ≤ (k : ℝ) * Real.log (p : ℝ) / ((n : ℝ) * Δτ / 3) :=
              div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg k) hlog_nn)
                (by positivity) hn'_ge3
          _ = 3 / Δτ * ((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by ring
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) hC_rate).trans
        hlocknp
    have hrn'_ge : √Δτ / √3 * √(n : ℝ) ≤ √(n' : ℝ) := by
      have h1 : (n : ℝ) * Δτ / 3 = (√Δτ / √3 * √(n : ℝ)) ^ 2 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hΔτ0.le, Real.sq_sqrt (by norm_num),
          Real.sq_sqrt hn_pos.le]; ring
      calc √Δτ / √3 * √(n : ℝ)
          = √((√Δτ / √3 * √(n : ℝ)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = √((n : ℝ) * Δτ / 3) := by rw [h1]
        _ ≤ √(n' : ℝ) := Real.sqrt_le_sqrt hn'_ge3
    have hsnr' : c_sig * √(k : ℝ) * lam / √(n' : ℝ) ≤
        ‖singleChangeDiff (β i.castSucc) (β i.succ)‖ :=
      (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hc_sig.le (Real.sqrt_nonneg _))
        (hlam_ge.trans' (mul_nonneg hc_lam.le hlog_nn))) (by positivity) hrn'_ge).trans hsnr_base
    have hloc_meas := hloc hp2 hp_n' hk1 hlog_an0' hn8' hn8_0' hη_n' hz_lo' hz_hi' hlog_rn'
      hk_rn' hθk' hθ1' hlam_ge hsnr'
      (hasLaw_sliceDesign hse_le (isGaussianDesign_iff.mp hXp))
      (hasLaw_sliceResponse hse_le hεp)
      (hindp.comp (measurable_sliceDesign se.1 se.2 hse_le)
        (measurable_sliceResponse se.1 se.2 hse_le))
      (hasLaw_sliceDesign hse_le (isGaussianDesign_iff.mp hXap))
      (hasLaw_sliceResponse hse_le hεap)
      (hindap.comp (measurable_sliceDesign se.1 se.2 hse_le)
        (measurable_sliceResponse se.1 se.2 hse_le))
      (hcopyp.comp
        ((measurable_sliceDesign se.1 se.2 hse_le).prodMap
          (measurable_sliceResponse se.1 se.2 hse_le))
        ((measurable_sliceDesign se.1 se.2 hse_le).prodMap
          (measurable_sliceResponse se.1 se.2 hse_le)))
    have h_ss (X₁ X₂ : Matrix (Fin n) (Fin p) ℝ) (Y₁ Y₂ : EuclideanSpace ℝ (Fin n)) :
        sliceSampleSplit X₁ X₂ Y₁ Y₂ α lam se =
          sampleSplitEstimator (sliceDesign X₁ se.1 se.2 hse_le) (sliceDesign X₂ se.1 se.2 hse_le)
            (sliceResponse Y₁ se.1 se.2 hse_le) (sliceResponse Y₂ se.1 se.2 hse_le) lam α := by
      rw [sliceSampleSplit_def, dite_eq_left hse_le]
    have hsub : (fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
        {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
            (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
          (IsLocalizableInterval n z Δτ i se ∧ se.2 ≤ n) ∧
          (n : ℝ) * φ_i <
            |(sliceSampleSplit q.1.1 q.2.1
                (regressionResponse q.1.1 z β q.1.2)
                (regressionResponse q.2.1 z β q.2.2) α lam se : ℝ) -
              ((z i.castSucc.succ : ℝ) - (se.1 : ℝ))|} ⊆
        {ω | C_rate * (√((k : ℝ) * Real.log (p : ℝ) / (n' : ℝ)) +
            √(Real.log (p : ℝ)) / (√(n' : ℝ) *
              ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)) <
          |(sampleSplitEstimator (sliceDesign (X ω) se.1 se.2 hse_le)
              (sliceDesign (X_aux ω) se.1 se.2 hse_le)
              (singleRegressionResponse (sliceDesign (X ω) se.1 se.2 hse_le) z'
                (β i.castSucc) (β i.succ) (sliceResponse (ε ω) se.1 se.2 hse_le))
              (singleRegressionResponse (sliceDesign (X_aux ω) se.1 se.2 hse_le) z'
                (β i.castSucc) (β i.succ) (sliceResponse (ε_aux ω) se.1 se.2 hse_le))
              lam α : ℝ) - (z' : ℝ)| / (n' : ℝ)} := by
      intro ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hloc_int, hse_le, and_self, true_and] at hω
      simp only [Set.mem_ofPred_eq]
      rw [h_ss,
        sliceResponse_regressionResponse_single hhz hse_le i hs_lo hs_lt hz_lt he_hi,
        sliceResponse_regressionResponse_single hhz hse_le i hs_lo hs_lt hz_lt he_hi] at hω
      have hz'_eq : ((z i.castSucc.succ : ℝ) - (se.1 : ℝ)) = (z' : ℝ) :=
        (Nat.cast_sub hs_lt.le).symm
      rw [hz'_eq] at hω
      have hθ_pos : 0 < ‖singleChangeDiff (β i.castSucc) (β i.succ)‖ := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hlog_pos : 0 < Real.log (p : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < p))
        exact lt_of_lt_of_le (div_pos (mul_pos (mul_pos hc_sig (Real.sqrt_pos.mpr hk_pos))
          (hlam_ge.trans_lt' (mul_pos hc_lam hlog_pos)))
          (Real.sqrt_pos.mpr hn'_pos)) hsnr'
      have hrn'_le : √(n' : ℝ) ≤ √(n : ℝ) * √Δτ := by
        rw [← Real.sqrt_mul hn_pos.le]; exact Real.sqrt_le_sqrt hn'_le
      have hrate_le : (n' : ℝ) * (C_rate * (√((k : ℝ) * Real.log (p : ℝ) / (n' : ℝ)) +
          √(Real.log (p : ℝ)) / (√(n' : ℝ) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖))) ≤
          (n : ℝ) * φ_i := by
        have h1 : (n' : ℝ) * √((k : ℝ) * Real.log (p : ℝ) / (n' : ℝ)) =
            √(n' : ℝ) * √((k : ℝ) * Real.log (p : ℝ)) := by
          rw [Real.sqrt_div (by positivity)]
          field_simp [(Real.sqrt_pos.mpr hn'_pos).ne']
          rw [Real.sq_sqrt hn'_pos.le]; ring
        have h2 : (n' : ℝ) * (√(Real.log (p : ℝ)) /
            (√(n' : ℝ) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)) =
            √(n' : ℝ) * (√(Real.log (p : ℝ)) / ‖singleChangeDiff (β i.castSucc) (β i.succ)‖) := by
          field_simp [(Real.sqrt_pos.mpr hn'_pos).ne', hθ_pos.ne']
          rw [Real.sq_sqrt hn'_pos.le]; ring
        have h3 : √(n : ℝ) * √((k : ℝ) * Real.log (p : ℝ)) =
            (n : ℝ) * √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) := by
          rw [Real.sqrt_div (by positivity)]
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
          rw [Real.sq_sqrt hn_pos.le]; ring
        have h4 : √(n : ℝ) * (√(Real.log (p : ℝ)) /
            ‖singleChangeDiff (β i.castSucc) (β i.succ)‖) =
            (n : ℝ) * (√(Real.log (p : ℝ)) /
              (√(n : ℝ) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)) := by
          field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hθ_pos.ne']
          rw [Real.sq_sqrt hn_pos.le]; ring
        rw [hφ_def]
        calc (n' : ℝ) * (C_rate * (√((k : ℝ) * Real.log (p : ℝ) / (n' : ℝ)) +
              √(Real.log (p : ℝ)) / (√(n' : ℝ) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)))
            = C_rate * ((n' : ℝ) * √((k : ℝ) * Real.log (p : ℝ) / (n' : ℝ)) +
                (n' : ℝ) * (√(Real.log (p : ℝ)) /
                  (√(n' : ℝ) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖))) := by
              ring
          _ = C_rate * (√(n' : ℝ) * (√((k : ℝ) * Real.log (p : ℝ)) +
                √(Real.log (p : ℝ)) / ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)) := by
              rw [h1, h2]; ring
          _ ≤ C_rate * ((√(n : ℝ) * √Δτ) * (√((k : ℝ) * Real.log (p : ℝ)) +
                √(Real.log (p : ℝ)) / ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrn'_le (by positivity))
                hC_rate
          _ = C_rate * √Δτ * (√(n : ℝ) * √((k : ℝ) * Real.log (p : ℝ)) +
                √(n : ℝ) * (√(Real.log (p : ℝ)) /
                  ‖singleChangeDiff (β i.castSucc) (β i.succ)‖)) := by
              ring
          _ = C_rate * √Δτ * ((n : ℝ) * √((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
                (n : ℝ) * (√(Real.log (p : ℝ)) /
                  (√(n : ℝ) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖))) := by
              rw [h3, h4]
          _ = (n : ℝ) * (C_rate * √Δτ * (√((k : ℝ) * Real.log (p : ℝ) / (n : ℝ)) +
                √(Real.log (p : ℝ)) /
                  (√(n : ℝ) * ‖singleChangeDiff (β i.castSucc) (β i.succ)‖))) := by
              ring
      exact (div_lt_div_of_pos_right (hrate_le.trans_lt hω) hn'_pos).trans_eq'
        (by field_simp [hn'_pos.ne'])
    have hn'_le_np : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n' ≤ n)
    have hexp_le : Real.exp (-c_exp₂ * (p : ℝ)) ≤ Real.exp (-c_exp * (p : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hc_exp₂_ge) (Nat.cast_nonneg p))
    have hp6_nn : 0 ≤ (p : ℝ) ^ (-6 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    have hp4_nn : 0 ≤ (p : ℝ) ^ (-4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    refine ((measureReal_mono hsub (measure_ne_top μ _)).trans hloc_meas).trans
      (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_)
    · exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left hn'_le_np (by positivity)) hexp_le
        (Real.exp_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'_le_np (by positivity)) hp6_nn
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn'_le_np (by positivity)) hp4_nn
  · have hempty :
        ((fun ω ↦ ((X ω, ε ω), (X_aux ω, ε_aux ω))) ⁻¹'
          {q : (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ×
              (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
            (IsLocalizableInterval n z Δτ i se ∧ se.2 ≤ n) ∧
            (n : ℝ) * φ_i <
              |(sliceSampleSplit q.1.1 q.2.1
                  (regressionResponse q.1.1 z β q.1.2)
                  (regressionResponse q.2.1 z β q.2.2) α lam se : ℝ) -
                ((z i.castSucc.succ : ℝ) - (se.1 : ℝ))|}) = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h ↦ absurd h hcond
    rw [hempty, measureReal_empty]
    positivity

/-! ### 4. Main Multiple-Changepoint Corollary -/

/-- **Corollary 7 (`\label{Cor:Multiple}`, `cpreg.tex:531-537, 1170-1180`)**: under Conditions 1
and 3 (`IsMultipleChangepointRegime`) with `α < 1 / 6`, `Δτ > 3 * (1 - η)`, `k log p / n → 0`,
`l0Norm θ^{(i)} ≤ k`, `‖θ^{(i)}‖ ≤ 1`, and SNR `c' √k log p / √n ≤ ‖θ^{(i)}‖`,
`narrowestOverThreshold` with continuous interval coupling recovers the exact changepoint count `ν`
and localization rate `C' λ √k log p / (√n ‖θ^{(i)}‖)` for all sufficiently large `p` with
probability at least `1 - ν exp(-Δτ ^ 2 M / 36)`. -/
theorem cor_multiple {α η Δτ : ℝ}
    (hα0 : 0 < α) (hα_lt : α < 1 / 6) (hΔτ0 : 0 < Δτ) (hΔτ_eta : 3 * (1 - η) < Δτ) :
    ∃ c C c' C' : ℝ, 0 < c ∧ 0 < C ∧ 0 < c' ∧ 0 < C' ∧
      ∀ {ν M : ℕ} {n : ℕ → ℕ} {z : ℕ → Fin (ν + 2) → ℕ} {τ : Fin (ν + 2) → ℝ},
        IsMultipleChangepointRegime n z τ η Δτ →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (u : Ω → Fin M → ℝ × ℝ)
          (X X_aux : (p : ℕ) → Ω → Matrix (Fin (n p)) (Fin p) ℝ)
          (ε ε_aux : (p : ℕ) → Ω → EuclideanSpace ℝ (Fin (n p))),
          iIndepFun (fun m ω ↦ u ω m) μ →
          (∀ m : Fin M, HasLaw (fun ω ↦ u ω m) uniformUnitTriangle μ) →
          (∀ᶠ p in atTop, IsGaussianDesign (X p) μ) →
          (∀ᶠ p in atTop, HasLaw (ε p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
          (∀ᶠ p in atTop, IndepFun (X p) (ε p) μ) →
          (∀ᶠ p in atTop, IsGaussianDesign (X_aux p) μ) →
          (∀ᶠ p in atTop, HasLaw (ε_aux p) (stdGaussian (EuclideanSpace ℝ (Fin (n p)))) μ) →
          (∀ᶠ p in atTop, IndepFun (X_aux p) (ε_aux p) μ) →
          (∀ᶠ p in atTop,
            IndepFun (fun ω ↦ (X_aux p ω, ε_aux p ω)) (fun ω ↦ (X p ω, ε p ω)) μ) →
          (∀ᶠ p in atTop,
            IndepFun u (fun ω ↦ ((X p ω, ε p ω), (X_aux p ω, ε_aux p ω))) μ) →
        ∀ (k : ℕ → ℕ) (β : (p : ℕ) → Fin (ν + 1) → EuclideanSpace ℝ (Fin p)),
          (∀ᶠ p in atTop, 1 ≤ k p) →
          Tendsto (fun p : ℕ ↦ (k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)) atTop (𝓝 0) →
          (∀ᶠ p in atTop, ∀ i : Fin ν,
            c' * √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ) ≤ ‖multiChangeDiff (β p) i‖) →
          (∀ᶠ p in atTop, ∀ i : Fin ν, ‖multiChangeDiff (β p) i‖ ≤ 1) →
          (∀ᶠ p in atTop, ∀ i : Fin ν, l0Norm (multiChangeDiff (β p) i) ≤ k p) →
          let lam : ℕ → ℝ := fun p ↦ c * Real.log (p : ℝ)
          let T : ℕ → ℝ := fun p ↦ C * √(k p : ℝ) * Real.log (p : ℝ)
          1 - (ν : ℝ) * Real.exp (-Δτ ^ 2 * (M : ℝ) / 36) ≤
            μ.real {ω : Ω |
              ∀ᶠ p in atTop,
                let X_p := X p ω
                let X_aux_p := X_aux p ω
                let Y_p := regressionResponse X_p (z p) (β p) (ε p ω)
                let Y_aux_p := regressionResponse X_aux_p (z p) (β p) (ε_aux p ω)
                let intervals := fun m : Fin M ↦ coupledInterval (n p) (u ω m)
                let psiOnTrimmed := fun m : Fin M ↦
                  sliceSingleTest X_p Y_p α (lam p) (T p) (Δτ / 6) (intervals m)
                let zHatOnInterval := fun m : Fin M ↦
                  sliceSampleSplit X_p X_aux_p Y_p Y_aux_p α (lam p) (intervals m)
                let out := narrowestOverThreshold (n p) intervals psiOnTrimmed zHatOnInterval
                out.Pairwise (· < ·) ∧
                  ∃ hlen : out.length = ν,
                    ∀ i : Fin ν,
                      |(out[i.val]'(lt_of_lt_of_eq i.isLt hlen.symm) : ℝ) -
                          (z p i.castSucc.succ : ℝ)| / (n p : ℝ) ≤
                        C' * (lam p * √(k p : ℝ) * Real.log (p : ℝ) /
                          (√(n p : ℝ) * ‖multiChangeDiff (β p) i‖))} := by
  classical
  let τ₀ : ℝ := (α + 1 / 6) / 2
  let η₀ : ℝ := (Δτ - 3 * (1 - η)) / (2 * Δτ)
  have hτ₀_pos : 0 < τ₀ := by dsimp [τ₀]; linarith
  have hτ₀_le : τ₀ ≤ 1 / 6 := by dsimp [τ₀]; linarith
  have hη₀_pos : 0 < η₀ := by dsimp [η₀]; exact div_pos (by linarith) (by positivity)
  have hα_half : α < 1 / 2 := by linarith
  have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
  obtain ⟨C_sig, hC_sig, c_exp₁, hc_exp₁, halt⟩ :=
    exists_measureReal_singleChangeTestPrime_alt_ne_one_le hτ₀_pos hη₀_pos
  obtain ⟨α₀, c_lam, c_sig, C_rate, c_exp₂, hα₀0, hα₀_le, hα₀_half, hc_lam, hc_sig, hC_rate,
      hc_exp₂, hloc⟩ :=
    exists_measureReal_sampleSplitEstimator_sharp_sub_gt_le hτ₀_pos hη₀_pos hα0 hα_half
  let C : ℝ := 1
  let c₀ : ℝ := 24 * √2 / √(α * (1 - α))
  let c : ℝ := max 1 (max c₀ c_lam)
  let c' : ℝ := max (2 * (C + c + c₀) / (η₀ * τ₀ * √Δτ)) (√3 * c_sig * c / √Δτ)
  let C' : ℝ := 4 * √2 * C_rate * √Δτ / c
  have hc_pos : 0 < c := by positivity
  have hC_pos : 0 < C := one_pos
  have hc'_pos : 0 < c' := by dsimp [c']; positivity
  have hC'_pos : 0 < C' := by dsimp [C']; positivity
  refine ⟨c, C, c', C', hc_pos, hC_pos, hc'_pos, hC'_pos, ?_⟩
  intro ν M n z τ hreg Ω _ μ _ u X X_aux ε ε_aux hu_ind hu_law
    hX hε hind hX_aux hε_aux hind_aux hcopy huZ k β hk1 hk_o hsnr hθ1 hθk lam T
  obtain ⟨hτ0, hτ1, hτ_sp⟩ := isMultipleChangepointRegime_tau_props hreg
  rcases isMultipleChangepointRegime_iff.mp hreg with ⟨hη0, hη1, _, hreg_ev, hη_lim, _⟩
  let c_exp : ℝ := min c_exp₁ c_exp₂
  have hc_exp : 0 < c_exp := lt_min hc_exp₁ hc_exp₂
  let φ : ℕ → Fin ν → ℝ := fun p i ↦
    C_rate * √Δτ * (√((k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)) +
      √(Real.log (p : ℝ)) / (√(n p : ℝ) * ‖multiChangeDiff (β p) i‖))
  let δ_η : ℝ := min (Δτ / 6) (η₀ * Δτ / 6)
  have hδ_η_pos : 0 < δ_η := lt_min (by positivity) (by positivity)
  have hp_div_n_lim : Tendsto (fun p : ℕ ↦ (p : ℝ) / (n p : ℝ)) atTop (𝓝 (1 - η)) := by
    have h1 : Tendsto (fun p : ℕ ↦ 1 - ((n p : ℝ) - (p : ℝ)) / (n p : ℝ)) atTop (𝓝 (1 - η)) :=
      tendsto_const_nhds.sub hη_lim
    refine h1.congr' ?_
    filter_upwards [hreg_ev, eventually_gt_atTop 0] with p hp hp0
    have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (hp0.trans hp.1)
    field_simp [hn_pos.ne']
    ring
  have hn_atTop : Tendsto (fun p : ℕ ↦ (n p : ℝ)) atTop atTop :=
    tendsto_atTop.mpr fun B ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt B
      filter_upwards [hreg_ev, eventually_ge_atTop N] with p hp hpN
      exact hN.le.trans (by exact_mod_cast (lt_of_le_of_lt hpN hp.1).le)
  have hinv_n_lim : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (n p : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn_atTop
  have hlog_div_p : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ) / (p : ℝ)) atTop (𝓝 0) :=
    (((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).congr fun p ↦ by simp [Real.rpow_one]
  have hlog_div_sqrt_p : Tendsto (fun p : ℕ ↦ Real.log (p : ℝ) / √(p : ℝ)) atTop (𝓝 0) :=
    (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop).congr fun p ↦ by rw [Function.comp_apply, Real.sqrt_eq_rpow]
  have hsig_ev : ∀ᶠ p in atTop,
      (C_sig / √(α * (1 - α))) * √((k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)) ≤
        η₀ * τ₀ * √Δτ / 2 := by
    have ht : Tendsto (fun p : ℕ ↦
        (C_sig / √(α * (1 - α))) * √((k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (hk_o.sqrt))
    exact (tendsto_order.mp ht).2 (η₀ * τ₀ * √Δτ / 2) (by positivity) |>.mono fun _ h ↦ h.le
  have hloc_kn_ev : ∀ᶠ p in atTop,
      C_rate * √(3 / Δτ * ((k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ))) ≤ 1 := by
    have ht : Tendsto (fun p : ℕ ↦
        C_rate * √(3 / Δτ * ((k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul hk_o).sqrt)
    exact (tendsto_order.mp ht).2 1 one_pos |>.mono fun _ h ↦ h.le
  have hφ_ev : ∀ᶠ p in atTop, ∀ i : Fin ν, φ p i < Δτ / 6 := by
    rw [eventually_all]; intro i
    have hinv_sqrt_log : Tendsto (fun p : ℕ ↦ (Real.log (p : ℝ))⁻¹) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).congr fun p ↦ by simp
    have ht : Tendsto (fun p : ℕ ↦ C_rate * √Δτ *
        (√((k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)) +
          (1 / c') * √((Real.log (p : ℝ))⁻¹))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hk_o.sqrt.add (tendsto_const_nhds.mul hinv_sqrt_log.sqrt))
    filter_upwards [hreg_ev, eventually_ge_atTop 2, hk1, hsnr,
        (tendsto_order.mp ht).2 (Δτ / 6) (by linarith)]
      with p hregp hp2 hkp hsnrp hlt
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hk_ge1 : (1 : ℝ) ≤ √(k p : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hkp)
    have hθ_ge : c' * Real.log (p : ℝ) / √(n p : ℝ) ≤ ‖multiChangeDiff (β p) i‖ := by
      have h1 : c' * 1 * Real.log (p : ℝ) / √(n p : ℝ) ≤
          c' * √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ) := by gcongr
      exact (by ring : c' * Real.log (p : ℝ) / √(n p : ℝ) = _).trans_le (h1.trans (hsnrp i))
    have h2 : √(Real.log (p : ℝ)) / (√(n p : ℝ) * ‖multiChangeDiff (β p) i‖) ≤
        (1 / c') * √((Real.log (p : ℝ))⁻¹) := by
      have hn_pos : (0 : ℝ) < (n p : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le (by omega : 0 < 2) (hp2.trans hregp.1.le))
      have hθ_pos : 0 < ‖multiChangeDiff (β p) i‖ :=
        lt_of_lt_of_le (div_pos (mul_pos hc'_pos hlog_pos) (Real.sqrt_pos.mpr hn_pos)) hθ_ge
      have h1 : √(Real.log (p : ℝ)) / (√(n p : ℝ) * ‖multiChangeDiff (β p) i‖) ≤
          √(Real.log (p : ℝ)) / (c' * Real.log (p : ℝ)) := by
        refine div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) ?_
        calc c' * Real.log (p : ℝ)
            = √(n p : ℝ) * (c' * Real.log (p : ℝ) / √(n p : ℝ)) := by
              field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
          _ ≤ √(n p : ℝ) * ‖multiChangeDiff (β p) i‖ :=
              mul_le_mul_of_nonneg_left hθ_ge (Real.sqrt_nonneg _)
      refine h1.trans_eq ?_
      rw [Real.sqrt_inv]
      have hsq : Real.log (p : ℝ) = √(Real.log (p : ℝ)) * √(Real.log (p : ℝ)) :=
        (Real.mul_self_sqrt hlog_pos.le).symm
      calc √(Real.log (p : ℝ)) / (c' * Real.log (p : ℝ))
          = √(Real.log (p : ℝ)) / (c' * (√(Real.log (p : ℝ)) * √(Real.log (p : ℝ)))) := by
            nth_rw 2 [hsq]
        _ = (1 / c') * (√(Real.log (p : ℝ)))⁻¹ := by
            field_simp [(Real.sqrt_pos.mpr hlog_pos).ne']
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) (by positivity)).trans_lt hlt
  have hp_log_a : ∀ᶠ p : ℕ in atTop, Real.log (p : ℝ) ≤ α * (p : ℝ) := by
    filter_upwards [(tendsto_order.mp hlog_div_p).2 α hα0, eventually_ge_atTop 1] with p hlt hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    exact ((div_lt_iff₀ hp_pos).mp hlt).le
  have hp_log_a0 : ∀ᶠ p : ℕ in atTop, Real.log (p : ℝ) ≤ α₀ * (p : ℝ) := by
    filter_upwards [(tendsto_order.mp hlog_div_p).2 α₀ hα₀0, eventually_ge_atTop 1] with p hlt hp1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    exact ((div_lt_iff₀ hp_pos).mp hlt).le
  have hp_log_rt : ∀ᶠ p : ℕ in atTop, C_rate * Real.log (p : ℝ) ≤ √(p : ℝ) := by
    have ht : Tendsto (fun p : ℕ ↦ C_rate * (Real.log (p : ℝ) / √(p : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hlog_div_sqrt_p
    filter_upwards [(tendsto_order.mp ht).2 1 one_pos, eventually_ge_atTop 1] with p hlt hp1
    have hp_pos : (0 : ℝ) < √(p : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp1)
    calc C_rate * Real.log (p : ℝ)
        = (C_rate * (Real.log (p : ℝ) / √(p : ℝ))) * √(p : ℝ) := by
          field_simp [hp_pos.ne']
      _ ≤ 1 * √(p : ℝ) := mul_le_mul_of_nonneg_right hlt.le hp_pos.le
      _ = √(p : ℝ) := one_mul _
  have hp_8a : ∀ᶠ p : ℕ in atTop, 8 / (1 - 2 * α) ≤ (p : ℝ) :=
    (Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop) (8 / (1 - 2 * α))
  have hp_8a0 : ∀ᶠ p : ℕ in atTop, 8 / (1 - 2 * α₀) ≤ (p : ℝ) :=
    (Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop) (8 / (1 - 2 * α₀))
  have hn_24 : ∀ᶠ p : ℕ in atTop, 24 ≤ (n p : ℝ) * Δτ := by
    filter_upwards [(Filter.tendsto_atTop.mp hn_atTop) (24 / Δτ)] with p hp
    exact (by field_simp [hΔτ0.ne'] : (24 : ℝ) = (24 / Δτ) * Δτ).trans_le
      (mul_le_mul_of_nonneg_right hp hΔτ0.le)
  have hp_div_n_ev : ∀ᶠ p : ℕ in atTop, (p : ℝ) / (n p : ℝ) ≤ (1 - η) + δ_η :=
    (tendsto_order.mp hp_div_n_lim).2 ((1 - η) + δ_η) (by linarith) |>.mono fun _ h ↦ h.le
  have h1_div_n_ev : ∀ᶠ p : ℕ in atTop, (1 : ℝ) / (n p : ℝ) ≤ δ_η :=
    (tendsto_order.mp hinv_n_lim).2 δ_η hδ_η_pos |>.mono fun _ h ↦ h.le
  have hn_le_ev : ∀ᶠ p : ℕ in atTop, 2 ≤ p ∧ (n p : ℝ) ≤ (2 / (1 - η)) * (p : ℝ) := by
    have hη_sub_lt : (1 - η) / 2 < 1 - η := by linarith
    filter_upwards [eventually_ge_atTop 2, hreg_ev,
      (tendsto_order.mp hp_div_n_lim).1 ((1 - η) / 2) hη_sub_lt] with p hp2 hregp hgt
    refine ⟨hp2, ?_⟩
    have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (by omega : 0 < n p)
    have h1 : ((1 - η) / 2) * (n p : ℝ) ≤ (p : ℝ) := ((lt_div_iff₀ hn_pos).mp hgt).le
    have h2 : (0 : ℝ) < 1 - η := by linarith
    calc (n p : ℝ)
        = (2 / (1 - η)) * (((1 - η) / 2) * (n p : ℝ)) := by field_simp [h2.ne']
      _ ≤ (2 / (1 - η)) * (p : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)
  let β_sp : ℕ → Type _ := fun p ↦
    (Matrix (Fin (n p)) (Fin p) ℝ × EuclideanSpace ℝ (Fin (n p))) ×
    (Matrix (Fin (n p)) (Fin p) ℝ × EuclideanSpace ℝ (Fin (n p)))
  let Z_p : (p : ℕ) → Ω → β_sp p := fun p ω ↦ ((X p ω, ε p ω), (X_aux p ω, ε_aux p ω))
  let S_p : ℕ → Finset (ℕ × ℕ) := fun p ↦
    (Finset.range (n p + 1) ×ˢ Finset.range (n p + 1)).filter fun se ↦ se.1 < se.2 ∧ se.2 ≤ n p
  let B₁ : (p : ℕ) → ℕ × ℕ → Set (β_sp p) := fun p se ↦
    {q : β_sp p | (IsNullTrimmedInterval (n p) (z p) (Δτ / 6) se ∧ se.2 ≤ n p) ∧
      sliceSingleTest q.1.1 (regressionResponse q.1.1 (z p) (β p) q.1.2)
        α (lam p) (T p) (Δτ / 6) se ≠ 0}
  let B₂ : (p : ℕ) → Fin ν → ℕ × ℕ → Set (β_sp p) := fun p i se ↦
    {q : β_sp p | (IsSeededInterval (n p) (z p) Δτ i se ∧ se.2 ≤ n p) ∧
      sliceSingleTest q.1.1 (regressionResponse q.1.1 (z p) (β p) q.1.2)
        α (lam p) (T p) (Δτ / 6) se ≠ 1}
  let B₃ : (p : ℕ) → Fin ν → ℕ × ℕ → Set (β_sp p) := fun p i se ↦
    {q : β_sp p | (IsLocalizableInterval (n p) (z p) Δτ i se ∧ se.2 ≤ n p) ∧
      (n p : ℝ) * φ p i <
        |(sliceSampleSplit q.1.1 q.2.1
            (regressionResponse q.1.1 (z p) (β p) q.1.2)
            (regressionResponse q.2.1 (z p) (β p) q.2.2) α (lam p) se : ℝ) -
          ((z p i.castSucc.succ : ℝ) - (se.1 : ℝ))|}
  have hB₁_meas : ∀ p se, MeasurableSet (B₁ p se) := fun p se ↦ by
    by_cases h : IsNullTrimmedInterval (n p) (z p) (Δτ / 6) se ∧ se.2 ≤ n p
    · have heq : B₁ p se = {q : β_sp p |
          sliceSingleTest q.1.1 (regressionResponse q.1.1 (z p) (β p) q.1.2)
            α (lam p) (T p) (Δτ / 6) se ≠ 0} := by
        ext q; simp [B₁, h]
      rw [heq]
      exact ((MeasurableSet.singleton 0).compl).preimage
        ((measurable_sliceSingleTest (n p) p α (lam p) (T p) (Δτ / 6) se).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_regressionResponse (z p) (β p)).comp measurable_fst)))
    · have heq : B₁ p se = ∅ := by ext q; simp [B₁, h]
      rw [heq]; exact MeasurableSet.empty
  have hB₂_meas : ∀ p i se, MeasurableSet (B₂ p i se) := fun p i se ↦ by
    by_cases h : IsSeededInterval (n p) (z p) Δτ i se ∧ se.2 ≤ n p
    · have heq : B₂ p i se = {q : β_sp p |
          sliceSingleTest q.1.1 (regressionResponse q.1.1 (z p) (β p) q.1.2)
            α (lam p) (T p) (Δτ / 6) se ≠ 1} := by
        ext q; simp [B₂, h]
      rw [heq]
      exact ((MeasurableSet.singleton 1).compl).preimage
        ((measurable_sliceSingleTest (n p) p α (lam p) (T p) (Δτ / 6) se).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_regressionResponse (z p) (β p)).comp measurable_fst)))
    · have heq : B₂ p i se = ∅ := by ext q; simp [B₂, h]
      rw [heq]; exact MeasurableSet.empty
  have hB₃_meas : ∀ p i se, MeasurableSet (B₃ p i se) := fun p i se ↦ by
    by_cases h : IsLocalizableInterval (n p) (z p) Δτ i se ∧ se.2 ≤ n p
    · have heq : B₃ p i se = {q : β_sp p | (n p : ℝ) * φ p i <
          |(sliceSampleSplit q.1.1 q.2.1
              (regressionResponse q.1.1 (z p) (β p) q.1.2)
              (regressionResponse q.2.1 (z p) (β p) q.2.2) α (lam p) se : ℝ) -
            ((z p i.castSucc.succ : ℝ) - (se.1 : ℝ))|} := by
        ext q; simp [B₃, h]
      rw [heq]
      exact measurableSet_Ioi.preimage (continuous_abs.measurable.comp
        (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
          ((measurable_sliceSampleSplit (n p) p α (lam p) se).comp
            (((measurable_fst.comp measurable_fst).prodMk
                ((measurable_regressionResponse (z p) (β p)).comp measurable_fst)).prodMk
              ((measurable_fst.comp measurable_snd).prodMk
                ((measurable_regressionResponse (z p) (β p)).comp measurable_snd))))).sub
          measurable_const))
    · have heq : B₃ p i se = ∅ := by ext q; simp [B₃, h]
      rw [heq]; exact MeasurableSet.empty
  let Bad₁ : ℕ → Set Ω := fun p ↦
    ⋃ m : Fin M, ⋃ se ∈ S_p p,
      (u ⁻¹' {f | coupledInterval (n p) (f m) = se} ∩ Z_p p ⁻¹' B₁ p se)
  let Bad₂ : ℕ → Set Ω := fun p ↦
    ⋃ i : Fin ν, ⋃ m : Fin M, ⋃ se ∈ S_p p,
      (u ⁻¹' {f | coupledInterval (n p) (f m) = se} ∩ Z_p p ⁻¹' B₂ p i se)
  let Bad₃ : ℕ → Set Ω := fun p ↦
    ⋃ i : Fin ν, ⋃ m : Fin M, ⋃ se ∈ S_p p,
      (u ⁻¹' {f | coupledInterval (n p) (f m) = se} ∩ Z_p p ⁻¹' B₃ p i se)
  let Bad : ℕ → Set Ω := fun p ↦ Bad₁ p ∪ Bad₂ p ∪ Bad₃ p
  have hBad_tail : ∀ᶠ p in atTop,
      μ.real (Bad p) ≤
        (30 * ((ν : ℝ) * (M : ℝ))) * Real.exp (-c_exp * (p : ℝ)) +
          (6 * ((ν : ℝ) * (M : ℝ))) * (n p : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
          (120 * ((ν : ℝ) * (M : ℝ))) * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
          (3 * (M : ℝ) + 14 * ((ν : ℝ) * (M : ℝ))) * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, hreg_ev, hk1, hsnr, hθ1, hθk,
        hp_log_a, hp_log_a0, hp_log_rt, hp_8a, hp_8a0, hn_24,
        hp_div_n_ev, h1_div_n_ev, hsig_ev, hloc_kn_ev,
        hX, hε, hind, hX_aux, hε_aux, hind_aux, hcopy, huZ] with
      p hp2 ⟨hpn, hhz, hsp⟩ hkp hsnrp hθ1p hθkp
        hlog_ap hlog_a0p hlog_rtp hp8a hp8a0 hn24p
        hp_n_le h1_n_le hsigp hlocknp
        hXp hεp hindp hXap hεap hindap hcopyp huZp
    have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (by omega : 0 < n p)
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := hlog_pos.le
    have hB₁_tail : ∀ se ∈ S_p p,
        μ.real (Z_p p ⁻¹' B₁ p se) ≤ 3 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ) := fun se _ ↦ by
      exact cor_multiple_null_slice_tail (X_aux := X_aux p) (ε_aux := ε_aux p)
        hp2 hα0 hα_half hΔτ0 hhz hlog_ap
        (mul_pos (mul_pos hC_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hkp))) hlog_pos)
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hlog_nn)
        hXp hεp hindp se
    have hB₂_tail : ∀ i : Fin ν, ∀ se ∈ S_p p,
        μ.real (Z_p p ⁻¹' B₂ p i se) ≤
          10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
            3 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ) := fun i se _ ↦ by
      have hθk' : l0Norm (singleChangeDiff (β p i.castSucc) (β p i.succ)) ≤ k p := by
        rw [singleChangeDiff_eq_neg_multiChangeDiff, l0Norm_neg]; exact hθkp i
      have hT_sep_base : T p + √(k p : ℝ) * lam p +
          (24 / √(α * (1 - α))) * √((k p : ℝ) * Real.log (p : ℝ)) ≤
          η₀ * τ₀ * (√Δτ / 2 * √(n p : ℝ)) *
            ‖singleChangeDiff (β p i.castSucc) (β p i.succ)‖ := by
        rw [singleChangeDiff_eq_neg_multiChangeDiff, norm_neg]
        have hnoise_term : (24 / √(α * (1 - α))) * √((k p : ℝ) * Real.log (p : ℝ)) ≤
            c₀ * √(k p : ℝ) * Real.log (p : ℝ) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (sqrt_log_le_sqrt_two_mul_log hp2) (Real.sqrt_nonneg _)) (by positivity)).trans_eq
            (by dsimp [c₀]; ring)
        have hT_eq : T p = C * √(k p : ℝ) * Real.log (p : ℝ) := rfl
        have hlam_eq : √(k p : ℝ) * lam p = c * √(k p : ℝ) * Real.log (p : ℝ) := by
          dsimp [lam]; ring
        have hc'_ge : 2 * (C + c + c₀) / (η₀ * τ₀ * √Δτ) ≤ c' := le_max_left _ _
        have hrhs : (C + c + c₀) * √(k p : ℝ) * Real.log (p : ℝ) ≤
            η₀ * τ₀ * (√Δτ / 2 * √(n p : ℝ)) * ‖multiChangeDiff (β p) i‖ := by
          calc (C + c + c₀) * √(k p : ℝ) * Real.log (p : ℝ)
              = η₀ * τ₀ * (√Δτ / 2 * √(n p : ℝ)) *
                  ((2 * (C + c + c₀) / (η₀ * τ₀ * √Δτ)) *
                    √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ)) := by
                field_simp [hη₀_pos.ne', hτ₀_pos.ne', (Real.sqrt_pos.mpr hΔτ0).ne',
                  (Real.sqrt_pos.mpr hn_pos).ne']
            _ ≤ η₀ * τ₀ * (√Δτ / 2 * √(n p : ℝ)) * ‖multiChangeDiff (β p) i‖ :=
                mul_le_mul_of_nonneg_left
                  ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hc'_ge (Real.sqrt_nonneg _)) hlog_nn)
                    (by positivity)).trans (hsnrp i))
                  (by positivity)
        linarith
      exact cor_multiple_seeded_slice_tail (X_aux := X_aux p) (ε_aux := ε_aux p)
        hp2 hα0 hα_half hΔτ0 hη1 rfl hη₀_pos hτ₀_pos hτ₀_le
        hhz hsp hn24p hn_pos hp_n_le h1_n_le hlog_ap hp8a i hsigp hθk'
        (by dsimp [lam]; positivity) hT_sep_base (min_le_left _ _) (@halt Ω _ μ)
        hXp hεp hindp se
    have hB₃_tail : ∀ i : Fin ν, ∀ se ∈ S_p p,
        μ.real (Z_p p ⁻¹' B₃ p i se) ≤
          20 * Real.exp (-c_exp * (p : ℝ)) + 6 * (n p : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
            80 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) + 11 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ) :=
      fun i se _ ↦ by
        have hθk' : l0Norm (singleChangeDiff (β p i.castSucc) (β p i.succ)) ≤ k p := by
          rw [singleChangeDiff_eq_neg_multiChangeDiff, l0Norm_neg]; exact hθkp i
        have hθ1' : ‖singleChangeDiff (β p i.castSucc) (β p i.succ)‖ ≤ 1 := by
          rw [singleChangeDiff_eq_neg_multiChangeDiff, norm_neg]; exact hθ1p i
        have hlam_ge : c_lam * Real.log (p : ℝ) ≤ lam p :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hlog_nn
        have hsnr_base : c_sig * √(k p : ℝ) * lam p / (√Δτ / √3 * √(n p : ℝ)) ≤
            ‖singleChangeDiff (β p i.castSucc) (β p i.succ)‖ := by
          rw [singleChangeDiff_eq_neg_multiChangeDiff, norm_neg]
          have hc'_ge : √3 * c_sig * c / √Δτ ≤ c' := le_max_right _ _
          have h2 : c_sig * √(k p : ℝ) * (c * Real.log (p : ℝ)) / (√Δτ / √3 * √(n p : ℝ)) =
              (√3 * c_sig * c / √Δτ) * √(k p : ℝ) * Real.log (p : ℝ) / √(n p : ℝ) := by
            field_simp [(Real.sqrt_pos.mpr hΔτ0).ne', (Real.sqrt_pos.mpr hn_pos).ne']
          exact h2.trans_le ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hc'_ge (Real.sqrt_nonneg _)) hlog_nn)
            (by positivity)).trans (hsnrp i))
        have hφ_eq : φ p i = C_rate * √Δτ * (√((k p : ℝ) * Real.log (p : ℝ) / (n p : ℝ)) +
            √(Real.log (p : ℝ)) / (√(n p : ℝ) *
              ‖singleChangeDiff (β p i.castSucc) (β p i.succ)‖)) := by
          rw [singleChangeDiff_eq_neg_multiChangeDiff, norm_neg]
        exact cor_multiple_localizable_slice_tail hp2 hα₀0 hΔτ0 hη1 rfl hη₀_pos hτ₀_le
          hhz hsp hn_pos hlog_nn hp_n_le h1_n_le hlog_a0p hlog_rtp hp8a hp8a0 hlocknp
          hkp hC_rate.le hc_lam hc_sig (min_le_right _ _) i hθk' hθ1' hlam_ge hsnr_base
          (φ p i) hφ_eq (@hloc Ω _ μ) hXp hεp hindp hXap hεap hindap hcopyp se
    have hBad₁_le : μ.real (Bad₁ p) ≤ (M : ℝ) * (3 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ)) := by
      dsimp only [Bad₁]
      rw [show (⋃ m : Fin M, ⋃ se ∈ S_p p,
          (u ⁻¹' {f | coupledInterval (n p) (f m) = se} ∩ Z_p p ⁻¹' B₁ p se)) =
          ⋃ m ∈ (Finset.univ : Finset (Fin M)), ⋃ se ∈ S_p p,
            (u ⁻¹' {f | coupledInterval (n p) (f m) = se} ∩ Z_p p ⁻¹' B₁ p se) by simp]
      refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
      refine (Finset.sum_le_sum fun m _ ↦ measureReal_coupled_biUnion_inter_le (S_p p) hu_law
        huZp m (fun se _ ↦ hB₁_meas p se) (by positivity) hB₁_tail).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul]
    have hBad₂_le : μ.real (Bad₂ p) ≤
        ((ν : ℝ) * (M : ℝ)) * (10 * Real.exp (-c_exp * (p : ℝ)) +
          40 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) + 3 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ)) := by
      dsimp only [Bad₂]
      rw [show (⋃ i : Fin ν, ⋃ m : Fin M, ⋃ se ∈ S_p p,
          (u ⁻¹' {f | coupledInterval (n p) (f m) = se} ∩ Z_p p ⁻¹' B₂ p i se)) =
          ⋃ i ∈ (Finset.univ : Finset (Fin ν)), ⋃ m ∈ (Finset.univ : Finset (Fin M)),
            ⋃ se ∈ S_p p,
              (u ⁻¹' {f | coupledInterval (n p) (f m) = se} ∩ Z_p p ⁻¹' B₂ p i se) by simp]
      refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦
        (measureReal_biUnion_finset_le Finset.univ _).trans (Finset.sum_le_sum fun m _ ↦
          measureReal_coupled_biUnion_inter_le (S_p p) hu_law huZp m
            (fun se _ ↦ hB₂_meas p i se) (by positivity) (hB₂_tail i))).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]; ring
    have hBad₃_le : μ.real (Bad₃ p) ≤
        ((ν : ℝ) * (M : ℝ)) * (20 * Real.exp (-c_exp * (p : ℝ)) +
          6 * (n p : ℝ) * Real.exp (-c_exp * (p : ℝ)) +
          80 * (n p : ℝ) * (p : ℝ) ^ (-6 : ℝ) + 11 * (n p : ℝ) * (p : ℝ) ^ (-4 : ℝ)) := by
      dsimp only [Bad₃]
      rw [show (⋃ i : Fin ν, ⋃ m : Fin M, ⋃ se ∈ S_p p,
          (u ⁻¹' {f | coupledInterval (n p) (f m) = se} ∩ Z_p p ⁻¹' B₃ p i se)) =
          ⋃ i ∈ (Finset.univ : Finset (Fin ν)), ⋃ m ∈ (Finset.univ : Finset (Fin M)),
            ⋃ se ∈ S_p p,
              (u ⁻¹' {f | coupledInterval (n p) (f m) = se} ∩ Z_p p ⁻¹' B₃ p i se) by simp]
      refine (measureReal_biUnion_finset_le Finset.univ _).trans ?_
      refine (Finset.sum_le_sum fun i _ ↦
        (measureReal_biUnion_finset_le Finset.univ _).trans (Finset.sum_le_sum fun m _ ↦
          measureReal_coupled_biUnion_inter_le (S_p p) hu_law huZp m (B := B₃ p i)
            (fun se _ ↦ hB₃_meas p i se) (by positivity) (hB₃_tail i))).trans_eq ?_
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]; ring
    refine ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hBad₁_le hBad₂_le)) hBad₃_le)).trans_eq ?_
    ring
  have hBad_ae : ∀ᵐ ω ∂μ, ∀ᶠ p in atTop, ω ∉ Bad p :=
    ae_eventually_not_bad_of_tail_bound hη1 hc_exp
      (30 * ((ν : ℝ) * (M : ℝ))) (6 * ((ν : ℝ) * (M : ℝ)))
      (120 * ((ν : ℝ) * (M : ℝ))) (3 * (M : ℝ) + 14 * ((ν : ℝ) * (M : ℝ)))
      (by positivity) (by positivity) (by positivity) (by positivity)
      hn_le_ev hBad_tail
  let E₀ : Set Ω := {ω : Ω | (∀ m : Fin M, u ω m ∈ unitTriangleSet) ∧
    coupledOpenSeededEvent τ Δτ (u ω)}
  let GoodTail : Set Ω := {ω : Ω | ∀ᶠ p in atTop, ω ∉ Bad p}
  have hE₀_ge := measureReal_unitTriangle_and_coupledOpenSeededEvent_ge
    hΔτ0 hτ0 hτ1 hτ_sp hu_ind hu_law
  have hGTc_zero : μ.real GoodTailᶜ = 0 := (measureReal_eq_zero_iff).mpr (ae_iff.mp hBad_ae)
  have hdiff_zero : μ.real (E₀ \ (GoodTail ∩ E₀)) = 0 :=
    measureReal_mono_null (show E₀ \ (GoodTail ∩ E₀) ⊆ GoodTailᶜ from
      fun _ hω hGT ↦ hω.2 ⟨hGT, hω.1⟩) hGTc_zero
  have hE₀_eq : μ.real E₀ = μ.real (GoodTail ∩ E₀) :=
    (measureReal_eq_measureReal_of_null_sdiff Set.inter_subset_right hdiff_zero).symm
  refine hE₀_ge.trans (hE₀_eq ▸ measureReal_mono (fun ω ⟨hGT, hu_tri, hu_open⟩ ↦ ?_)
    (measure_ne_top μ _))
  simp only [Set.mem_ofPred_eq]
  have hnot0 := eventually_notOmega0_of_coupledOpenSeededEvent hreg hu_tri hu_open
  filter_upwards [hnot0, hGT, hreg_ev, hφ_ev, eventually_ge_atTop 2, hk1, hsnr, hθ1] with
    p ⟨hint_p, hΩ0_p⟩ hnotBad_p ⟨hpn, hhz, hsp⟩ hφ_p hp2 hkp hsnrp hθ1p
  have hn1 : 1 ≤ n p := by omega
  have hS_mem : ∀ m : Fin M, coupledInterval (n p) (u ω m) ∈ S_p p := fun m ↦ by
    obtain ⟨h1, h2⟩ := coupledInterval_valid_of_mem_unitTriangleSet hn1 (hu_tri m)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, h1, h2⟩
  have hnotBad₁ : ω ∉ Bad₁ p := fun h ↦ hnotBad_p (Or.inl (Or.inl h))
  have hnotBad₂ : ω ∉ Bad₂ p := fun h ↦ hnotBad_p (Or.inl (Or.inr h))
  have hnotBad₃ : ω ∉ Bad₃ p := fun h ↦ hnotBad_p (Or.inr h)
  have hΩ1_p : notOmega1 (n p) (z p) (Δτ / 6)
      (fun m ↦ coupledInterval (n p) (u ω m))
      (fun m ↦ sliceSingleTest (X p ω) (regressionResponse (X p ω) (z p) (β p) (ε p ω))
        α (lam p) (T p) (Δτ / 6) (coupledInterval (n p) (u ω m))) := by
    rw [notOmega1_iff]
    intro m hnull
    set se := coupledInterval (n p) (u ω m)
    have hnot_mem : Z_p p ω ∉ B₁ p se := fun hmem ↦
      hnotBad₁ (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨se, Set.mem_iUnion.mpr
        ⟨hS_mem m, rfl, hmem⟩⟩⟩)
    dsimp only [B₁] at hnot_mem
    exact not_not.mp (not_and.mp hnot_mem ⟨hnull, (hint_p m).2⟩)
  have hΩ2_p : notOmega2 (n p) (z p) Δτ
      (fun m ↦ coupledInterval (n p) (u ω m))
      (fun m ↦ sliceSingleTest (X p ω) (regressionResponse (X p ω) (z p) (β p) (ε p ω))
        α (lam p) (T p) (Δτ / 6) (coupledInterval (n p) (u ω m))) := by
    rw [notOmega2_iff]
    intro i m hseed
    set se := coupledInterval (n p) (u ω m)
    have hnot_mem : Z_p p ω ∉ B₂ p i se := fun hmem ↦
      hnotBad₂ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
        ⟨se, Set.mem_iUnion.mpr ⟨hS_mem m, rfl, hmem⟩⟩⟩⟩)
    dsimp only [B₂] at hnot_mem
    exact not_not.mp (not_and.mp hnot_mem ⟨hseed, (hint_p m).2⟩)
  have hΩ3_p : notOmega3 (n p) (z p) Δτ (φ p)
      (fun m ↦ coupledInterval (n p) (u ω m))
      (fun m ↦ sliceSampleSplit (X p ω) (X_aux p ω)
        (regressionResponse (X p ω) (z p) (β p) (ε p ω))
        (regressionResponse (X_aux p ω) (z p) (β p) (ε_aux p ω))
        α (lam p) (coupledInterval (n p) (u ω m))) := by
    rw [notOmega3_iff]
    intro i m hloc_int
    set se := coupledInterval (n p) (u ω m)
    have hnot_mem : Z_p p ω ∉ B₃ p i se := fun hmem ↦
      hnotBad₃ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr
        ⟨se, Set.mem_iUnion.mpr ⟨hS_mem m, rfl, hmem⟩⟩⟩⟩)
    dsimp only [B₃] at hnot_mem
    exact not_lt.mp (not_and.mp hnot_mem ⟨hloc_int, (hint_p m).2⟩)
  have hsp_le : ∀ r : Fin (ν + 1), (n p : ℝ) * Δτ ≤ (z p r.succ : ℝ) - (z p r.castSucc : ℝ) :=
    fun r ↦ (hsp r).le
  obtain ⟨hpair, hlen, herr⟩ := thm_multiple_deterministic hhz hsp_le hΔτ0 rfl hφ_p hint_p
    hΩ0_p hΩ1_p hΩ2_p hΩ3_p
  refine ⟨hpair, hlen, fun i ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n p : ℝ) := by exact_mod_cast (by omega : 0 < n p)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hθ_pos : 0 < ‖multiChangeDiff (β p) i‖ :=
    lt_of_lt_of_le (by positivity) (hsnrp i)
  have hrate := phi_le_rate (n := n p) (Δτ := Δτ) (C' := C') (lam := lam p)
    hc_pos hC_rate.le rfl hp2 hkp hn_pos rfl hθ_pos (hθ1p i)
  refine (div_le_iff₀ hn_pos).mpr ((herr i).1.trans ?_)
  rw [mul_comm (n p : ℝ)]
  exact mul_le_mul_of_nonneg_right hrate hn_pos.le

end Papers.arxiv_2208_06326

end
