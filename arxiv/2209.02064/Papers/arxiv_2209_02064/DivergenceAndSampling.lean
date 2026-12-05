module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Javanmard, Mohammad Mehrabi, "GRASP: A
   Goodness-of-Fit Test for Classification Learning", arXiv:2209.02064 (v1),
   https://arxiv.org/abs/2209.02064. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02064.Defs
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# $f$-Divergence Identities, GRASP Sampling, and Variational Bounds (`arXiv:2209.02064v1`)

This module formalizes the $f$-divergence, sampling-scheme, variational representation,
achievability, and GAN discriminator results of Javanmard and Mehrabi, *GRASP: A Goodness-of-Fit
Test for Classification Learning* (`arXiv:2209.02064v1`):

* **Lemma 1** (`bernFDiv_tv`, `expectedBernFDiv_tv`, `bernFDiv_kl`, `bernFDiv_kl_nonneg`,
  `expectedBernFDiv_kl`, `crossEntropyLoss_le`, `bernFDiv_hellinger`, `expectedBernFDiv_hellinger`):
  closed-form expressions of expected Bernoulli $f$-divergence for total variation, KL divergence
  (cross-entropy excess), and squared Hellinger distance.
* **Definitions 2.2 & 2.3** (`realSubdiff_eq_singleton_of_hasDerivAt`,
  `realFenchelConj_biconjugate`): single-valuedness of the subdifferential at points of
  differentiability and Fenchel–Moreau biconjugation.
* **Proposition 1** (`graspCondLaw_eq_withDensity_volume`, `graspCondLaw_eq_withDensity_uniform`,
  `graspCondLaw_eq_uniform_of_eq`, `intervalIntegral_f_graspCondDensity`,
  `fDivDensity_graspCondDensity`, `expected_fDivDensity_graspCond`,
  `fDiv_graspCondLaw_uniform_eq_bernoulli`, `fDiv_graspCondLaw_uniform`): density characterization
  and $f$-divergence equivalence for the distribution-free GRASP conditional law `W | X`.
* **Proposition 6** (`graspKernel`, `fDivDensity_joint_grasp`,
  `fDivDensity_joint_grasp_withDensity`, `fDiv_compProd_graspKernel_eq`): joint $f$-divergence
  identity for the Model-X GRASP sampling law `(X, W)` versus `P_X × Unif[0, 1]`.
* **Lemma 2** (`mul_sub_realFenchelConjReal_le`, `fDivDensity_ge_variational`,
  `sSup_variational_le_fDivDensity`, `fDivDensity_eq_variational_of_mem_realSubdiff`,
  `sSup_variational_eq_fDivDensity`): variational representation of $f$-divergence via Fenchel
  conjugate duality and attainment by subgradients.
* **Proposition 8** (`fDiv_map_subgradient_eq`, `fDivDensity_map_subgradient_eq`): preservation of
  $f$-divergence under pushforward by a subgradient score `σ ∈ ∂f(p / q)`.
* **Proposition 9** (`max_weighted_log_prob`, `max_weighted_log_prob_eq_iff`,
  `gan_optimal_discriminator`, `gan_optimal_discriminator_ratio`): optimality of the
  likelihood-ratio discriminator `D*(x) = p(x) / (p(x) + q(x))`.

All proofs use only standard Lean axioms.
-/

namespace Papers.arxiv_2209_02064

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

public section

/-! ### Lemma 1: Closed-Form Bernoulli $f$-Divergences -/

/-- Pointwise Lemma 1(1): for `ηHat ∈ (0, 1)`, the Bernoulli total-variation divergence equals
`|ηHat - η|`. -/
theorem bernFDiv_tv (η : ℝ) {ηHat : ℝ} (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    bernFDiv tvGenerator η ηHat = |ηHat - η| := by
  have h0 : 0 < ηHat := hHat.1
  have h1 : 0 < 1 - ηHat := sub_pos.mpr hHat.2
  rw [bernFDiv_def, tvGenerator_apply, tvGenerator_apply]
  have ha : ηHat * (|η / ηHat - 1| / 2) = |η - ηHat| / 2 := by
    rw [mul_div_assoc']
    congr 1
    calc ηHat * |η / ηHat - 1|
        = |ηHat| * |η / ηHat - 1| := by rw [abs_of_pos h0]
      _ = |ηHat * (η / ηHat - 1)| := (abs_mul _ _).symm
      _ = |η - ηHat| := by congr 1; field_simp [h0.ne']
  have hb : (1 - ηHat) * (|(1 - η) / (1 - ηHat) - 1| / 2) = |ηHat - η| / 2 := by
    rw [mul_div_assoc']
    congr 1
    have hne : 1 - ηHat ≠ 0 := h1.ne'
    calc (1 - ηHat) * |(1 - η) / (1 - ηHat) - 1|
        = |1 - ηHat| * |(1 - η) / (1 - ηHat) - 1| := by rw [abs_of_pos h1]
      _ = |(1 - ηHat) * ((1 - η) / (1 - ηHat) - 1)| := (abs_mul _ _).symm
      _ = |ηHat - η| := by congr 1; field_simp [hne]; ring
  rw [ha, hb, abs_sub_comm η ηHat]
  ring

/-- Lemma 1(1): for `f(t) = |t - 1| / 2`, the expected Bernoulli $f$-divergence equals
`∫ x, |ηHat x - η x| ∂P_X`. -/
theorem expectedBernFDiv_tv {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    (η ηHat : 𝒳 → ℝ) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1) :
    expectedBernFDiv tvGenerator P_X η ηHat = ∫ x, |ηHat x - η x| ∂P_X := by
  rw [expectedBernFDiv_def]
  congr 1
  ext x
  exact bernFDiv_tv (η x) (hHat x)

/-- Pointwise Lemma 1(2): for `η, ηHat ∈ (0, 1)`, the Bernoulli KL divergence expands as the
difference of negative cross-entropies. -/
theorem bernFDiv_kl {η ηHat : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    bernFDiv klGenerator η ηHat =
      (η * Real.log η + (1 - η) * Real.log (1 - η)) -
        (η * Real.log ηHat + (1 - η) * Real.log (1 - ηHat)) := by
  have hη0 : 0 < η := hη.1
  have hη1 : 0 < 1 - η := sub_pos.mpr hη.2
  have hHat0 : 0 < ηHat := hHat.1
  have hHat1 : 0 < 1 - ηHat := sub_pos.mpr hHat.2
  rw [bernFDiv_def, klGenerator_apply, klGenerator_apply]
  have hmul1 : ηHat * (η / ηHat * Real.log (η / ηHat)) = η * (Real.log η - Real.log ηHat) := by
    rw [Real.log_div hη0.ne' hHat0.ne']
    field_simp [hHat0.ne']
  have hmul2 :
      (1 - ηHat) * ((1 - η) / (1 - ηHat) * Real.log ((1 - η) / (1 - ηHat))) =
        (1 - η) * (Real.log (1 - η) - Real.log (1 - ηHat)) := by
    rw [Real.log_div hη1.ne' hHat1.ne']
    field_simp [hHat1.ne']
  rw [hmul1, hmul2]
  ring

/-- Gibbs' inequality for Bernoulli KL divergence: `bernFDiv klGenerator η ηHat ≥ 0` for
`η, ηHat ∈ (0, 1)`. -/
theorem bernFDiv_kl_nonneg {η ηHat : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    0 ≤ bernFDiv klGenerator η ηHat := by
  have hη0 : 0 < η := hη.1
  have hη1 : 0 < 1 - η := sub_pos.mpr hη.2
  have hHat0 : 0 < ηHat := hHat.1
  have hHat1 : 0 < 1 - ηHat := sub_pos.mpr hHat.2
  have hlog1 : Real.log (ηHat / η) ≤ ηHat / η - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hHat0 hη0)
  have hlog2 : Real.log ((1 - ηHat) / (1 - η)) ≤ (1 - ηHat) / (1 - η) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hHat1 hη1)
  have h1 : η * Real.log (ηHat / η) ≤ ηHat - η := by
    have := mul_le_mul_of_nonneg_left hlog1 hη0.le
    have hmul : η * (ηHat / η - 1) = ηHat - η := by field_simp [hη0.ne']
    linarith
  have h2 : (1 - η) * Real.log ((1 - ηHat) / (1 - η)) ≤ η - ηHat := by
    have := mul_le_mul_of_nonneg_left hlog2 hη1.le
    have hmul : (1 - η) * ((1 - ηHat) / (1 - η) - 1) = η - ηHat := by
      field_simp [hη1.ne']
      ring
    linarith
  rw [bernFDiv_kl hη hHat]
  rw [Real.log_div hHat0.ne' hη0.ne'] at h1
  rw [Real.log_div hHat1.ne' hη1.ne'] at h2
  linarith

/-- Strict Gibbs' inequality for Bernoulli KL divergence: for `η, ηHat ∈ (0, 1)`,
`bernFDiv klGenerator η ηHat = 0` if and only if `η = ηHat`. -/
theorem bernFDiv_kl_eq_zero_iff {η ηHat : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) 1) (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    bernFDiv klGenerator η ηHat = 0 ↔ η = ηHat := by
  constructor
  · intro heq
    by_contra hne
    have hη0 : 0 < η := hη.1
    have hη1 : 0 < 1 - η := sub_pos.mpr hη.2
    have hHat0 : 0 < ηHat := hHat.1
    have hHat1 : 0 < 1 - ηHat := sub_pos.mpr hHat.2
    have hr1 : ηHat / η ≠ 1 := by
      intro h
      exact hne ((div_eq_one_iff_eq hη0.ne').mp h).symm
    have hlog1 : Real.log (ηHat / η) < ηHat / η - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hHat0 hη0) hr1
    have hlog2 : Real.log ((1 - ηHat) / (1 - η)) ≤ (1 - ηHat) / (1 - η) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hHat1 hη1)
    have h1 : η * Real.log (ηHat / η) < ηHat - η := by
      have := mul_lt_mul_of_pos_left hlog1 hη0
      have hmul : η * (ηHat / η - 1) = ηHat - η := by field_simp [hη0.ne']
      linarith
    have h2 : (1 - η) * Real.log ((1 - ηHat) / (1 - η)) ≤ η - ηHat := by
      have := mul_le_mul_of_nonneg_left hlog2 hη1.le
      have hmul : (1 - η) * ((1 - ηHat) / (1 - η) - 1) = η - ηHat := by
        field_simp [hη1.ne']
        ring
      linarith
    rw [bernFDiv_kl hη hHat] at heq
    rw [Real.log_div hHat0.ne' hη0.ne'] at h1
    rw [Real.log_div hHat1.ne' hη1.ne'] at h2
    linarith
  · rintro rfl
    rw [bernFDiv_self_of_mem_Ioo klGenerator hη.1 hη.2, klGenerator_apply, Real.log_one, mul_zero]

/-- Lemma 1(2): for `f(t) = t * log t`, the expected Bernoulli KL divergence equals the excess
cross-entropy loss `CE(ηHat) - CE(η)`. -/
theorem expectedBernFDiv_kl {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    (η ηHat : 𝒳 → ℝ) (hη : ∀ x, η x ∈ Ioo (0 : ℝ) 1) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1)
    (hInt1 : Integrable (fun x => η x * Real.log (ηHat x) + (1 - η x) * Real.log (1 - ηHat x)) P_X)
    (hInt2 : Integrable (fun x => η x * Real.log (η x) + (1 - η x) * Real.log (1 - η x)) P_X) :
    expectedBernFDiv klGenerator P_X η ηHat =
      crossEntropyLoss P_X η ηHat - crossEntropyLoss P_X η η := by
  rw [expectedBernFDiv_def, crossEntropyLoss_def, crossEntropyLoss_def]
  have hfun : (fun x => bernFDiv klGenerator (η x) (ηHat x)) =
      fun x => (η x * Real.log (η x) + (1 - η x) * Real.log (1 - η x)) -
        (η x * Real.log (ηHat x) + (1 - η x) * Real.log (1 - ηHat x)) := by
    ext x
    exact bernFDiv_kl (hη x) (hHat x)
  rw [hfun, integral_sub hInt2 hInt1]
  ring

/-- Lemma 1(2) optimality: cross-entropy loss is minimized at `ηHat = η`. -/
theorem crossEntropyLoss_le {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    (η ηHat : 𝒳 → ℝ) (hη : ∀ x, η x ∈ Ioo (0 : ℝ) 1) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1)
    (hInt1 : Integrable (fun x => η x * Real.log (ηHat x) + (1 - η x) * Real.log (1 - ηHat x)) P_X)
    (hInt2 : Integrable (fun x => η x * Real.log (η x) + (1 - η x) * Real.log (1 - η x)) P_X) :
    crossEntropyLoss P_X η η ≤ crossEntropyLoss P_X η ηHat := by
  have hnonneg : 0 ≤ expectedBernFDiv klGenerator P_X η ηHat := by
    rw [expectedBernFDiv_def]
    exact integral_nonneg fun x => bernFDiv_kl_nonneg (hη x) (hHat x)
  rw [expectedBernFDiv_kl P_X η ηHat hη hHat hInt1 hInt2] at hnonneg
  linarith

/-- Pointwise Lemma 1(3): for `η ∈ [0, 1]` and `ηHat ∈ (0, 1)`, the Bernoulli squared Hellinger
divergence equals `(√η - √ηHat)^2 + (√(1 - η) - √(1 - ηHat))^2`. -/
theorem bernFDiv_hellinger {η ηHat : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    bernFDiv hellingerGenerator η ηHat =
      (Real.sqrt η - Real.sqrt ηHat) ^ 2 + (Real.sqrt (1 - η) - Real.sqrt (1 - ηHat)) ^ 2 := by
  have hη0 : 0 ≤ η := hη.1
  have hη1 : 0 ≤ 1 - η := sub_nonneg.mpr hη.2
  have hHat0 : 0 < ηHat := hHat.1
  have hHat1 : 0 < 1 - ηHat := sub_pos.mpr hHat.2
  rw [bernFDiv_def, hellingerGenerator_apply, hellingerGenerator_apply,
    Real.sqrt_div hη0, Real.sqrt_div hη1]
  have hs0 : Real.sqrt ηHat ≠ 0 := (Real.sqrt_pos.mpr hHat0).ne'
  have hs1 : Real.sqrt (1 - ηHat) ≠ 0 := (Real.sqrt_pos.mpr hHat1).ne'
  have hterm1 : ηHat * (Real.sqrt η / Real.sqrt ηHat - 1) ^ 2 =
      (Real.sqrt η - Real.sqrt ηHat) ^ 2 := by
    calc ηHat * (Real.sqrt η / Real.sqrt ηHat - 1) ^ 2
        = (Real.sqrt ηHat) ^ 2 * (Real.sqrt η / Real.sqrt ηHat - 1) ^ 2 := by
            rw [Real.sq_sqrt hHat0.le]
      _ = (Real.sqrt ηHat * (Real.sqrt η / Real.sqrt ηHat - 1)) ^ 2 := by ring
      _ = (Real.sqrt η - Real.sqrt ηHat) ^ 2 := by
            congr 1; field_simp [hs0]
  have hterm2 : (1 - ηHat) * (Real.sqrt (1 - η) / Real.sqrt (1 - ηHat) - 1) ^ 2 =
      (Real.sqrt (1 - η) - Real.sqrt (1 - ηHat)) ^ 2 := by
    calc (1 - ηHat) * (Real.sqrt (1 - η) / Real.sqrt (1 - ηHat) - 1) ^ 2
        = (Real.sqrt (1 - ηHat)) ^ 2 * (Real.sqrt (1 - η) / Real.sqrt (1 - ηHat) - 1) ^ 2 := by
            rw [Real.sq_sqrt hHat1.le]
      _ = (Real.sqrt (1 - ηHat) * (Real.sqrt (1 - η) / Real.sqrt (1 - ηHat) - 1)) ^ 2 := by ring
      _ = (Real.sqrt (1 - η) - Real.sqrt (1 - ηHat)) ^ 2 := by
            congr 1; field_simp [hs1]
  rw [hterm1, hterm2]

/-- Lemma 1(3): for `f(t) = (√t - 1)^2`, the expected Bernoulli $f$-divergence equals the expected
squared Hellinger distance. -/
theorem expectedBernFDiv_hellinger {𝒳 : Type*} [MeasurableSpace 𝒳] (P_X : Measure 𝒳)
    (η ηHat : 𝒳 → ℝ) (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1) :
    expectedBernFDiv hellingerGenerator P_X η ηHat =
      ∫ x, ((Real.sqrt (η x) - Real.sqrt (ηHat x)) ^ 2 +
        (Real.sqrt (1 - η x) - Real.sqrt (1 - ηHat x)) ^ 2) ∂P_X := by
  rw [expectedBernFDiv_def]
  congr 1
  ext x
  exact bernFDiv_hellinger (hη x) (hHat x)

/-! ### Definitions 2.2 & 2.3: Subdifferential and Fenchel–Moreau Biconjugation -/

/-- API bridge equating `realFenchelConj f` with `TauCeti.fenchelConjugate` without unfolding
non-exposed definitions across modules. -/
private lemma realFenchelConj_eq_fenchelConjugate (f : ℝ → ℝ) :
    realFenchelConj f = TauCeti.fenchelConjugate realMulPairing (fun s => (f s : EReal)) := by
  ext t
  rw [realFenchelConj_def, TauCeti.fenchelConjugate_apply]
  simp [realMulPairing_apply]

/-- API bridge equating `u ∈ realSubdiff f t` with `TauCeti.subdifferential` membership. -/
private lemma mem_realSubdiff_iff_tauCeti {f : ℝ → ℝ} {t u : ℝ} :
    u ∈ realSubdiff f t ↔
      u ∈ TauCeti.subdifferential realMulPairing (fun s => (f s : EReal)) t := by
  rw [mem_realSubdiff_iff, TauCeti.mem_subdifferential_coe_iff]
  simp only [realMulPairing_apply]
  constructor <;> intro h s <;> linarith [h s]

/-- Definition 2.2 remark: for a convex function `f : ℝ → ℝ` differentiable at `t` with derivative
`f'`, the subdifferential `realSubdiff f t` is the singleton `{f'}`. -/
theorem realSubdiff_eq_singleton_of_hasDerivAt {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {f' t : ℝ} (hderiv : HasDerivAt f f' t) :
    realSubdiff f t = {f'} := by
  ext u
  rw [mem_realSubdiff_iff, mem_singleton_iff]
  constructor
  · intro hu
    have hle : u ≤ f' := by
      have htend := hderiv.tendsto_slope_zero_right
      have hconst : Tendsto (fun _ : ℝ => u) (𝓝[>] 0) (𝓝 u) := tendsto_const_nhds
      refine le_of_tendsto_of_tendsto hconst htend ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : (0 : ℝ) < h := hh
      have hsub := hu (t + h)
      simp only [add_sub_cancel_left] at hsub
      rw [smul_eq_mul, ← div_eq_inv_mul]
      exact (le_div_iff₀ hh0).mpr (by linarith)
    have hge : f' ≤ u := by
      have htend := hderiv.tendsto_slope_zero_left
      have hconst : Tendsto (fun _ : ℝ => u) (𝓝[<] 0) (𝓝 u) := tendsto_const_nhds
      refine le_of_tendsto_of_tendsto htend hconst ?_
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hh0 : h < (0 : ℝ) := hh
      have hsub := hu (t + h)
      simp only [add_sub_cancel_left] at hsub
      rw [smul_eq_mul, ← div_eq_inv_mul]
      exact (div_le_iff_of_neg hh0).mpr (by linarith)
    exact le_antisymm hle hge
  · rintro rfl s
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have htend := hderiv.tendsto_slope_zero_left
      have hconst : Tendsto (fun _ : ℝ => (f s - f t) / (s - t)) (𝓝[<] 0)
          (𝓝 ((f s - f t) / (s - t))) := tendsto_const_nhds
      have hslope : (f s - f t) / (s - t) ≤ u := by
        refine le_of_tendsto_of_tendsto hconst htend ?_
        filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hlt)] with h hh
        have hsec := hf.secant_mono (mem_univ t) (mem_univ s) (mem_univ (t + h))
          (ne_of_lt hlt) (ne_of_lt (by linarith [hh.2])) (by linarith [hh.1])
        simpa [add_sub_cancel_left, smul_eq_mul, div_eq_inv_mul] using hsec
      have hneg : s - t < 0 := sub_neg.mpr hlt
      have := mul_le_mul_of_nonpos_right hslope hneg.le
      rw [div_mul_cancel₀ _ hneg.ne] at this
      linarith
    · simp
    · have htend := hderiv.tendsto_slope_zero_right
      have hconst : Tendsto (fun _ : ℝ => (f s - f t) / (s - t)) (𝓝[>] 0)
          (𝓝 ((f s - f t) / (s - t))) := tendsto_const_nhds
      have hslope : u ≤ (f s - f t) / (s - t) := by
        refine le_of_tendsto_of_tendsto htend hconst ?_
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hgt)] with h hh
        have hsec := hf.secant_mono (mem_univ t) (mem_univ (t + h)) (mem_univ s)
          (ne_of_gt (by linarith [hh.1])) (ne_of_gt hgt) (by linarith [hh.2])
        simpa [add_sub_cancel_left, smul_eq_mul, div_eq_inv_mul] using hsec
      have hpos : 0 < s - t := sub_pos.mpr hgt
      have := mul_le_mul_of_nonneg_right hslope hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith

/-- Definition 2.2 membership corollary: if `f` is convex on `univ` and `HasDerivAt f f' t`, then
`f' ∈ realSubdiff f t`. -/
theorem mem_realSubdiff_of_hasDerivAt {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {f' t : ℝ} (hderiv : HasDerivAt f f' t) :
    f' ∈ realSubdiff f t := by
  rw [realSubdiff_eq_singleton_of_hasDerivAt hf hderiv]
  exact mem_singleton f'

/-- Definition 2.3 Fenchel–Moreau biconjugation: for a convex lower semicontinuous function
`f : ℝ → ℝ`, its biconjugate recovers `f`. -/
theorem realFenchelConj_biconjugate {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hlsc : LowerSemicontinuous f) (s : ℝ) :
    TauCeti.fenchelConjugate realMulPairing.flip (realFenchelConj f) s = (f s : EReal) := by
  have hB : ∀ ℓ : ℝ →L[ℝ] ℝ, ∃ y : ℝ, ∀ x : ℝ, realMulPairing x y = ℓ x := by
    intro ℓ
    refine ⟨ℓ 1, fun x => ?_⟩
    rw [realMulPairing_apply, ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]
  have hepi : Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
    calc f (a * p.1 + b * q.1)
        ≤ a * f p.1 + b * f q.1 := hf.2 (mem_univ _) (mem_univ _) ha hb hab
      _ ≤ a * p.2 + b * q.2 := by gcongr
  have hlsc' : LowerSemicontinuous (fun x => (f x : EReal)) := by
    intro x y hy
    cases y using EReal.rec with
    | bot => exact Filter.Eventually.of_forall fun z => EReal.bot_lt_coe (f z)
    | top => exact False.elim (not_lt_of_ge le_top hy)
    | coe r =>
      have hr : r < f x := EReal.coe_lt_coe_iff.mp hy
      filter_upwards [hlsc x r hr] with z hz
      exact EReal.coe_lt_coe_iff.mpr hz
  have hbot : ∀ x : ℝ, (f x : EReal) ≠ ⊥ := fun x => EReal.coe_ne_bot (f x)
  rw [realFenchelConj_eq_fenchelConjugate f]
  exact congr_fun (TauCeti.fenchelConjugate_flip_fenchelConjugate_eq hB hepi hlsc' hbot) s

/-! ### Proposition 1: GRASP Conditional Law and $f$-Divergence Equivalence -/

/-- The Lebesgue measure restricted to `Ioc 0 1` equals `TauCeti.Probability.uniformMeasure 0 1`. -/
private lemma uniformMeasure_zero_one_eq_restrict :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioc (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul]
  simp

/-- `graspCondDensity η ηHat` agrees `volume`-a.e. with the two-piece indicator on disjoint
half-open intervals `Ioc 0 ηHat` and `Ioc ηHat 1`. -/
private lemma ofReal_graspCondDensity_ae_eq (η ηHat : ℝ) :
    (fun w => ENNReal.ofReal (graspCondDensity η ηHat w)) =ᵐ[volume]
      (fun w => (Ioc 0 ηHat).indicator (fun _ => ENNReal.ofReal (η / ηHat)) w +
        (Ioc ηHat 1).indicator (fun _ => ENNReal.ofReal ((1 - η) / (1 - ηHat))) w) := by
  have hnull : volume ({(0 : ℝ), ηHat} : Set ℝ) = 0 := by
    rw [← Set.union_singleton]
    exact measure_union_null Real.volume_singleton Real.volume_singleton
  filter_upwards [compl_mem_ae_iff.mpr hnull] with w hw
  have hw0 : w ≠ 0 := fun h => hw (by simp [h])
  have hwh : w ≠ ηHat := fun h => hw (by simp [h])
  rw [graspCondDensity_def]
  by_cases h1 : w ∈ Ioc 0 ηHat
  · have hco : w ∈ Ico 0 ηHat := ⟨h1.1.le, lt_of_le_of_ne h1.2 hwh⟩
    have h2 : w ∉ Ioc ηHat 1 := fun h => not_lt_of_ge h1.2 h.1
    simp [hco, h1, h2]
  · have hco : w ∉ Ico 0 ηHat := fun h => h1 ⟨lt_of_le_of_ne h.1 hw0.symm, h.2.le⟩
    by_cases h2 : w ∈ Ioc ηHat 1
    · have hcc : w ∈ Icc ηHat 1 := ⟨h2.1.le, h2.2⟩
      simp [hco, hcc, h1, h2]
    · have hcc : w ∉ Icc ηHat 1 := fun h => h2 ⟨lt_of_le_of_ne h.1 hwh.symm, h.2⟩
      simp [hco, hcc, h1, h2]

/-- Proposition 1 density identity (with respect to Lebesgue measure): for `ηHat ∈ (0, 1)`,
`graspCondLaw η ηHat` has Lebesgue density `graspCondDensity η ηHat`. -/
theorem graspCondLaw_eq_withDensity_volume (η : ℝ) {ηHat : ℝ}
    (hHat0 : 0 < ηHat) (hHat1 : ηHat < 1) :
    graspCondLaw η ηHat =
      volume.withDensity (fun w => ENNReal.ofReal (graspCondDensity η ηHat w)) := by
  ext s hs
  rw [withDensity_apply _ hs, graspCondLaw_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    TauCeti.Probability.uniformMeasure_apply, sub_zero]
  have hae : (fun w => ENNReal.ofReal (graspCondDensity η ηHat w)) =ᵐ[volume.restrict s]
      (fun w => (Ioc 0 ηHat).indicator (fun _ => ENNReal.ofReal (η / ηHat)) w +
        (Ioc ηHat 1).indicator (fun _ => ENNReal.ofReal ((1 - η) / (1 - ηHat))) w) :=
    ae_restrict_of_ae (ofReal_graspCondDensity_ae_eq η ηHat)
  rw [lintegral_congr_ae hae, lintegral_add_left (measurable_const.indicator measurableSet_Ioc),
    lintegral_indicator measurableSet_Ioc, lintegral_indicator measurableSet_Ioc,
    setLIntegral_const, setLIntegral_const, Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc, inter_comm (Ioc 0 ηHat) s,
    inter_comm (Ioc ηHat 1) s, ENNReal.ofReal_div_of_pos hHat0,
    ENNReal.ofReal_div_of_pos (sub_pos.mpr hHat1), div_eq_mul_inv, div_eq_mul_inv,
    mul_assoc, mul_assoc]

/-- Proposition 1 density identity (with respect to `Unif[0, 1]`): for `ηHat ∈ (0, 1)`,
`graspCondLaw η ηHat` has density `graspCondDensity η ηHat` with respect to
`TauCeti.Probability.uniformMeasure 0 1`. -/
theorem graspCondLaw_eq_withDensity_uniform (η : ℝ) {ηHat : ℝ}
    (hHat0 : 0 < ηHat) (hHat1 : ηHat < 1) :
    graspCondLaw η ηHat =
      (TauCeti.Probability.uniformMeasure 0 1).withDensity
        (fun w => ENNReal.ofReal (graspCondDensity η ηHat w)) := by
  rw [graspCondLaw_eq_withDensity_volume η hHat0 hHat1, uniformMeasure_zero_one_eq_restrict]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
    inter_comm s (Ioc (0 : ℝ) 1), ← Measure.restrict_restrict measurableSet_Ioc]
  have hsupp : ∀ᵐ w ∂volume, w ∉ Ioc (0 : ℝ) 1 →
      ENNReal.ofReal (graspCondDensity η ηHat w) = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with w hw hnot
    have hw0 : w ≠ 0 := hw
    rw [graspCondDensity_def]
    have hco : w ∉ Ico 0 ηHat := fun h =>
      hnot ⟨lt_of_le_of_ne h.1 hw0.symm, h.2.le.trans hHat1.le⟩
    have hcc : w ∉ Icc ηHat 1 := fun h => hnot ⟨hHat0.trans_le h.1, h.2⟩
    simp [hco, hcc]
  symm
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae hsupp] with w hw
  by_cases hmem : w ∈ Ioc (0 : ℝ) 1
  · simp [hmem]
  · simp [hmem, hw hmem]

/-- Proposition 1 special case: when `η = ηHat ∈ (0, 1)`, the conditional law `W | X` is
`Unif[0, 1]`. -/
theorem graspCondLaw_eq_uniform_of_eq {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1) :
    graspCondLaw η η = TauCeti.Probability.uniformMeasure 0 1 := by
  rw [graspCondLaw_eq_withDensity_uniform η hη.1 hη.2]
  have hae : (fun w => ENNReal.ofReal (graspCondDensity η η w)) =ᵐ[
      TauCeti.Probability.uniformMeasure 0 1] (1 : ℝ → ℝ≥0∞) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with w hw
    rw [graspCondDensity_def]
    split_ifs with h1 h2
    · rw [div_self hη.1.ne', ENNReal.ofReal_one]; rfl
    · rw [div_self (sub_pos.mpr hη.2).ne', ENNReal.ofReal_one]; rfl
    · exfalso
      by_cases hlt : w < η
      · exact h1 ⟨hw.1.le, hlt⟩
      · exact h2 ⟨not_lt.mp hlt, hw.2⟩
  rw [withDensity_congr_ae hae, withDensity_one]

/-- Interval integral form of Proposition 1: for any `f : ℝ → ℝ` and `ηHat ∈ (0, 1)`,
`∫ w in 0..1, f (graspCondDensity η ηHat w) = bernFDiv f η ηHat`. -/
theorem intervalIntegral_f_graspCondDensity (f : ℝ → ℝ) (η : ℝ) {ηHat : ℝ}
    (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    ∫ w in (0 : ℝ)..1, f (graspCondDensity η ηHat w) = bernFDiv f η ηHat := by
  have h1ae : ∀ᵐ w ∂volume, w ∈ uIoc 0 ηHat →
      f (graspCondDensity η ηHat w) = f (η / ηHat) := by
    filter_upwards [compl_mem_ae_iff.mpr Real.volume_singleton] with w hw hmem
    rw [uIoc_of_le hHat.1.le] at hmem
    have hco : w ∈ Ico 0 ηHat := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hw⟩
    rw [graspCondDensity_def, ite_eq_left_iff.mpr (fun h => absurd hco h)]
  have h2ae : ∀ᵐ w ∂volume, w ∈ uIoc ηHat 1 →
      f (graspCondDensity η ηHat w) = f ((1 - η) / (1 - ηHat)) := by
    refine Filter.Eventually.of_forall fun w hmem => ?_
    rw [uIoc_of_le hHat.2.le] at hmem
    have hco : w ∉ Ico 0 ηHat := fun h => lt_asymm h.2 hmem.1
    have hcc : w ∈ Icc ηHat 1 := ⟨hmem.1.le, hmem.2⟩
    rw [graspCondDensity_def]
    simp only [hco, hcc, ↓reduceIte]
  have hint1 : IntervalIntegrable (fun w => f (graspCondDensity η ηHat w)) volume 0 ηHat :=
    (intervalIntegrable_const (c := f (η / ηHat))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (h1ae.mono fun w hw h => (hw h).symm))
  have hint2 : IntervalIntegrable (fun w => f (graspCondDensity η ηHat w)) volume ηHat 1 :=
    (intervalIntegrable_const (c := f ((1 - η) / (1 - ηHat)))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (h2ae.mono fun w hw h => (hw h).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    intervalIntegral.integral_congr_ae h1ae, intervalIntegral.integral_congr_ae h2ae,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul, sub_zero, bernFDiv_def]

/-- Density $f$-divergence form of Proposition 1 (pointwise in `x`): for `ηHat ∈ (0, 1)`,
`fDivDensity f (volume.restrict (Icc 0 1)) (graspCondDensity η ηHat) (fun _ => 1) =
bernFDiv f η ηHat`. -/
theorem fDivDensity_graspCondDensity (f : ℝ → ℝ) (η : ℝ) {ηHat : ℝ}
    (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    fDivDensity f (volume.restrict (Icc (0 : ℝ) 1)) (graspCondDensity η ηHat) (fun _ => 1) =
      bernFDiv f η ηHat := by
  rw [fDivDensity_def]
  simp only [one_mul, div_one]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le zero_le_one]
  exact intervalIntegral_f_graspCondDensity f η hHat

/-- Proposition 1 (expected density form): taking the expectation over `X ~ P_X` gives
`∫ x, D_f(p_{W|X}(· | x) ‖ 1) ∂P_X = E[D_f(Bern(η(X)) ‖ Bern(ηHat(X)))]`. -/
theorem expected_fDivDensity_graspCond {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (P_X : Measure 𝒳) (η ηHat : 𝒳 → ℝ) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1) :
    ∫ x, fDivDensity f (volume.restrict (Icc (0 : ℝ) 1))
        (graspCondDensity (η x) (ηHat x)) (fun _ => 1) ∂P_X =
      expectedBernFDiv f P_X η ηHat := by
  rw [expectedBernFDiv_def]
  congr 1
  ext x
  exact fDivDensity_graspCondDensity f (η x) (hHat x)

/-- Pushforward of `Unif[0, 1]` under the threshold indicator `w ↦ if w < ηHat then true else false`
is `bernoulliMeasure true false ⟨ηHat, ...⟩`. -/
private lemma map_uniformMeasure_lt_eq_bernoulli {ηHat : ℝ} (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun w : ℝ => if w < ηHat then true else false) =
      bernoulliMeasure true false ⟨ηHat, hHat.1.le, hHat.2.le⟩ := by
  classical
  set G : ℝ → Bool := fun w => if w < ηHat then true else false
  have hmeas : Measurable G :=
    Measurable.ite (measurableSet_Iio (a := ηHat)) measurable_const measurable_const
  set q : unitInterval := ⟨ηHat, hHat.1.le, hHat.2.le⟩
  have htrue : G ⁻¹' {true} = Iio ηHat := by
    ext w; simp [G]
  have hfalse : G ⁻¹' {false} = Ici ηHat := by
    ext w; simp [G]
  have hsingle (b : Bool) :
      TauCeti.Probability.uniformMeasure 0 1 (G ⁻¹' {b}) = bernoulliMeasure true false q {b} := by
    cases b
    · rw [hfalse, TauCeti.Probability.uniformMeasure_Ici zero_lt_one hHat.1.le,
        bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
        ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      simp [q]
    · rw [htrue, TauCeti.Probability.uniformMeasure_Iio zero_lt_one hHat.2.le,
        bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
        ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
      simp [q]
  ext s hs
  rw [Measure.map_apply hmeas hs]
  by_cases ht : true ∈ s <;> by_cases hf0 : false ∈ s
  · have hs_eq : s = univ := by ext b; cases b <;> simp [ht, hf0]
    rw [hs_eq, preimage_univ, measure_univ, measure_univ]
  · have hs_eq : s = {true} := by ext b; cases b <;> simp [ht, hf0]
    rw [hs_eq, hsingle true]
  · have hs_eq : s = {false} := by ext b; cases b <;> simp [ht, hf0]
    rw [hs_eq, hsingle false]
  · have hs_eq : s = ∅ := by ext b; cases b <;> simp [ht, hf0]
    rw [hs_eq, preimage_empty, measure_empty, measure_empty]

/-- Canonical `InformationTheory.fDiv` Proposition 1 (Bernoulli equivalence): for any `f` convex
on `(0, ∞)`, `η ∈ [0, 1]`, and `ηHat ∈ (0, 1)`, the $f$-divergence between `graspCondLaw η ηHat`
and `Unif[0, 1]` equals the $f$-divergence between `Bern(η)` and `Bern(ηHat)`. -/
theorem fDiv_graspCondLaw_uniform_eq_bernoulli {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {η ηHat : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    InformationTheory.fDiv f (graspCondLaw η ηHat) (TauCeti.Probability.uniformMeasure 0 1) =
      InformationTheory.fDiv f (bernoulliMeasure true false ⟨η, hη.1, hη.2⟩)
        (bernoulliMeasure true false ⟨ηHat, hHat.1.le, hHat.2.le⟩) := by
  classical
  set p : unitInterval := ⟨η, hη.1, hη.2⟩
  set q : unitInterval := ⟨ηHat, hHat.1.le, hHat.2.le⟩
  set P : Measure Bool := bernoulliMeasure true false p
  set Q : Measure Bool := bernoulliMeasure true false q
  set P' : Measure ℝ := graspCondLaw η ηHat
  set Q' : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  set G : ℝ → Bool := fun w => if w < ηHat then true else false
  have hG : Measurable G :=
    Measurable.ite (measurableSet_Iio (a := ηHat)) measurable_const measurable_const
  have hQ_true : Q {true} = ENNReal.ofReal ηHat := by
    rw [bernoulliMeasure_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp),
      ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal]
  have hQ_false : Q {false} = ENNReal.ofReal (1 - ηHat) := by
    rw [bernoulliMeasure_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl,
      ENNReal.coe_nnreal_eq, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  have hQ_pos : ∀ b : Bool, Q {b} ≠ 0 := by
    intro b
    cases b
    · rw [hQ_false]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hHat.2)).ne'
    · rw [hQ_true]; exact (ENNReal.ofReal_pos.mpr hHat.1).ne'
  set dBool : Bool → ℝ≥0∞ := fun b =>
    if b then ENNReal.ofReal (η / ηHat) else ENNReal.ofReal ((1 - η) / (1 - ηHat))
  have hP_eq_with : P = Q.withDensity dBool := by
    ext s hs
    rw [withDensity_apply _ hs, lintegral_fintype, Fintype.sum_bool]
    have hQt : Q.restrict s {true} = if true ∈ s then ENNReal.ofReal ηHat else 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton true)]
      by_cases ht : true ∈ s
      · simp [ht, hQ_true]
      · simp [ht]
    have hQf : Q.restrict s {false} = if false ∈ s then ENNReal.ofReal (1 - ηHat) else 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton false)]
      by_cases hf0 : false ∈ s
      · simp [hf0, hQ_false]
      · simp [hf0]
    have hmul_t : dBool true * ENNReal.ofReal ηHat = ENNReal.ofReal η := by
      simp only [dBool, ↓reduceIte, ← ENNReal.ofReal_mul (div_nonneg hη.1 hHat.1.le),
        div_mul_cancel₀ _ hHat.1.ne']
    have hmul_f : dBool false * ENNReal.ofReal (1 - ηHat) = ENNReal.ofReal (1 - η) := by
      simp only [dBool, Bool.false_eq_true, ↓reduceIte,
        ← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr hη.2) (sub_pos.mpr hHat.2).le),
        div_mul_cancel₀ _ (sub_pos.mpr hHat.2).ne']
    rw [hQt, hQf]
    by_cases ht : true ∈ s <;> by_cases hf0 : false ∈ s
    · rw [bernoulliMeasure_apply_of_mem_of_mem p hs ht hf0]
      simp only [ht, hf0, ↓reduceIte, hmul_t, hmul_f,
        ← ENNReal.ofReal_add hη.1 (sub_nonneg.mpr hη.2)]
      simp
    · rw [bernoulliMeasure_apply_of_mem_of_notMem p hs ht hf0, ENNReal.coe_nnreal_eq,
        unitInterval.coe_toNNReal]
      simp only [ht, hf0, ↓reduceIte, mul_zero, add_zero, hmul_t]; rfl
    · rw [bernoulliMeasure_apply_of_notMem_of_mem p hs ht hf0, ENNReal.coe_nnreal_eq,
        unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      simp only [ht, hf0, ↓reduceIte, mul_zero, zero_add, hmul_f]; rfl
    · rw [bernoulliMeasure_apply_of_notMem_of_notMem p hs ht hf0]
      simp only [ht, hf0, ↓reduceIte, mul_zero, add_zero]
  have hPQ : P ≪ Q := by
    rw [hP_eq_with]
    exact withDensity_absolutelyContinuous Q dBool
  have hrn_PQ_ae : P.rnDeriv Q =ᵐ[Q] dBool := by
    conv_lhs => rw [hP_eq_with]
    exact Measure.rnDeriv_withDensity Q (Measurable.of_discrete)
  have hrn_PQ_all : ∀ b : Bool, P.rnDeriv Q b = dBool b := by
    intro b
    by_contra hne
    have hnull : Q {b} = 0 :=
      measure_mono_null (singleton_subset_iff.mpr hne) (ae_iff.mp hrn_PQ_ae)
    exact hQ_pos b hnull
  have hP'Q' : P' ≪ Q' := by
    rw [show P' = Q'.withDensity (fun w => ENNReal.ofReal (graspCondDensity η ηHat w)) from
      graspCondLaw_eq_withDensity_uniform η hHat.1 hHat.2]
    exact withDensity_absolutelyContinuous Q' _
  have hrn_P' : P'.rnDeriv Q' =ᵐ[Q'] fun w => ENNReal.ofReal (graspCondDensity η ηHat w) := by
    have hEq := graspCondLaw_eq_withDensity_uniform η hHat.1 hHat.2
    have hmeas : Measurable fun w => ENNReal.ofReal (graspCondDensity η ηHat w) :=
      (measurable_graspCondDensity η ηHat).ennreal_ofReal
    rw [show P' = Q'.withDensity (fun w => ENNReal.ofReal (graspCondDensity η ηHat w)) from hEq]
    exact Measure.rnDeriv_withDensity Q' hmeas
  have hrn_comp : P'.rnDeriv Q' =ᵐ[Q'] (P.rnDeriv Q) ∘ G := by
    filter_upwards [hrn_P', TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with w hw hmem
    rw [hw, Function.comp_apply, hrn_PQ_all, graspCondDensity_def]
    by_cases hlt : w < ηHat
    · have hco : w ∈ Ico 0 ηHat := ⟨hmem.1.le, hlt⟩
      simp [G, dBool, hlt, hco]
    · have hco : w ∉ Ico 0 ηHat := fun h => hlt h.2
      have hcc : w ∈ Icc ηHat 1 := ⟨not_lt.mp hlt, hmem.2⟩
      simp [G, dBool, hlt, hco, hcc]
  exact InformationTheory.fDiv_eq_of_rnDeriv_comp_ae hf hPQ hP'Q' hG
    (map_uniformMeasure_lt_eq_bernoulli hHat) hrn_comp

/-- Helper constructing a `PMF Bool` from a parameter `p : unitInterval`. -/
private noncomputable def bernoulliPMF (p : unitInterval) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)]
    simp)

/-- `bernoulliMeasure true false p` agrees with `(bernoulliPMF p).toMeasure`. -/
private lemma bernoulliMeasure_eq_pmf_toMeasure (p : unitInterval) :
    bernoulliMeasure true false p = (bernoulliPMF p).toMeasure := by
  ext s hs
  rw [PMF.toMeasure_apply_fintype, Fintype.sum_bool]
  by_cases ht : true ∈ s <;> by_cases hf0 : false ∈ s
  · rw [bernoulliMeasure_apply_of_mem_of_mem p hs ht hf0]
    simp only [ht, hf0, Set.indicator_of_mem, bernoulliPMF, PMF.ofFintype_apply,
      ↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add p.2.1 (sub_nonneg.mpr p.2.2)]
    simp
  · rw [bernoulliMeasure_apply_of_mem_of_notMem p hs ht hf0, ENNReal.coe_nnreal_eq,
      unitInterval.coe_toNNReal]
    simp [ht, hf0, bernoulliPMF]
  · rw [bernoulliMeasure_apply_of_notMem_of_mem p hs ht hf0, ENNReal.coe_nnreal_eq,
      unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    simp [ht, hf0, bernoulliPMF]
  · rw [bernoulliMeasure_apply_of_notMem_of_notMem p hs ht hf0]
    simp [ht, hf0]

/-- Canonical `InformationTheory.fDiv` Proposition 1 (explicit Bernoulli formula): for `f` convex
on `(0, ∞)` with `f 1 = 0` and right-continuous at `0`, `η ∈ [0, 1]`, and `ηHat ∈ (0, 1)`,
`fDiv f (graspCondLaw η ηHat) (Unif[0, 1]) = ENNReal.ofReal (bernFDiv f η ηHat)`. -/
theorem fDiv_graspCondLaw_uniform {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    {η ηHat : ℝ} (hη : η ∈ Icc (0 : ℝ) 1) (hHat : ηHat ∈ Ioo (0 : ℝ) 1) :
    InformationTheory.fDiv f (graspCondLaw η ηHat) (TauCeti.Probability.uniformMeasure 0 1) =
      ENNReal.ofReal (bernFDiv f η ηHat) := by
  rw [fDiv_graspCondLaw_uniform_eq_bernoulli hf hη hHat]
  set p : unitInterval := ⟨η, hη.1, hη.2⟩
  set q : unitInterval := ⟨ηHat, hHat.1.le, hHat.2.le⟩
  have hq_ne : ∀ b : Bool, bernoulliPMF q b ≠ 0 := by
    intro b
    cases b
    · simp only [bernoulliPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hHat.2)).ne'
    · simp only [bernoulliPMF, PMF.ofFintype_apply, ↓reduceIte]
      exact (ENNReal.ofReal_pos.mpr hHat.1).ne'
  have hsub : (bernoulliPMF p).support ⊆ (bernoulliPMF q).support :=
    fun b _ => (PMF.mem_support_iff _ _).mpr (hq_ne b)
  rw [bernoulliMeasure_eq_pmf_toMeasure p, bernoulliMeasure_eq_pmf_toMeasure q,
    ← InformationTheory.pmfFDiv_eq_fDiv f (bernoulliPMF p) (bernoulliPMF q),
    InformationTheory.pmfFDiv_eq_ofReal_sum hf hf1 hcont0 hsub,
    Fintype.sum_bool, ite_eq_right_iff.mpr (fun h => absurd h (hq_ne true)),
    ite_eq_right_iff.mpr (fun h => absurd h (hq_ne false)), bernFDiv_def]
  simp only [bernoulliPMF, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
    ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2),
    ENNReal.toReal_ofReal q.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr q.2.2)]
  rfl

/-! ### Proposition 6: Model-X Joint $f$-Divergence Identity -/

/-- The GRASP conditional law `x ↦ graspCondLaw (η x) (ηHat x)` as a measurable Markov kernel
`Kernel 𝒳 ℝ`. -/
noncomputable def graspKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (η ηHat : 𝒳 → ℝ) (hη : Measurable η) (hηHat : Measurable ηHat) : Kernel 𝒳 ℝ where
  toFun x := graspCondLaw (η x) (ηHat x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h1 : Measurable (fun x : 𝒳 => TauCeti.Probability.uniformMeasure 0 (ηHat x) s) :=
      (Measure.measurable_coe hs).comp
        (TauCeti.Probability.measurable_uniformMeasure.comp (measurable_const.prodMk hηHat))
    have h2 : Measurable (fun x : 𝒳 => TauCeti.Probability.uniformMeasure (ηHat x) 1 s) :=
      (Measure.measurable_coe hs).comp
        (TauCeti.Probability.measurable_uniformMeasure.comp (hηHat.prodMk measurable_const))
    have hfun : (fun x : 𝒳 => graspCondLaw (η x) (ηHat x) s) =
        fun x => ENNReal.ofReal (η x) * TauCeti.Probability.uniformMeasure 0 (ηHat x) s +
          ENNReal.ofReal (1 - η x) * TauCeti.Probability.uniformMeasure (ηHat x) 1 s := by
      ext x
      rw [graspCondLaw_def]
      simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact ((hη.ennreal_ofReal).mul h1).add (((measurable_const.sub hη).ennreal_ofReal).mul h2)

/-- Evaluation of `graspKernel`. -/
@[simp]
theorem graspKernel_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (η ηHat : 𝒳 → ℝ) (hη : Measurable η) (hηHat : Measurable ηHat) (x : 𝒳) :
    graspKernel η ηHat hη hηHat x = graspCondLaw (η x) (ηHat x) := by rfl

/-- `graspKernel` is a Markov kernel whenever `η x ∈ [0, 1]` and `ηHat x ∈ (0, 1)` for all `x`. -/
theorem isMarkovKernel_graspKernel {𝒳 : Type*} [MeasurableSpace 𝒳]
    (η ηHat : 𝒳 → ℝ) (hη_meas : Measurable η) (hηHat_meas : Measurable ηHat)
    (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1) :
    IsMarkovKernel (graspKernel η ηHat hη_meas hηHat_meas) :=
  ⟨fun x => isProbabilityMeasure_graspCondLaw (hη x).1 (hη x).2 (hHat x).1 (hHat x).2⟩

/-- Proposition 6 (density form): for a density `p_X : 𝒳 → ℝ` with respect to an `SFinite`
reference measure `μ_X`, the joint density $f$-divergence of
`p_{X,W}(x, w) = p_X(x) * p_{W|X}(w | x)` against `p_X(x) * 1` on `𝒳 × [0, 1]` equals
`∫ x, p_X x * bernFDiv f (η x) (ηHat x) ∂μ_X`. -/
theorem fDivDensity_joint_grasp {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (μ_X : Measure 𝒳) [SFinite μ_X]
    (p_X η ηHat : 𝒳 → ℝ) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1)
    (hInt : Integrable
      (fun z : 𝒳 × ℝ => p_X z.1 * f ((p_X z.1 * graspCondDensity (η z.1) (ηHat z.1) z.2) /
        p_X z.1))
      (μ_X.prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    fDivDensity f (μ_X.prod (volume.restrict (Icc (0 : ℝ) 1)))
        (fun z => p_X z.1 * graspCondDensity (η z.1) (ηHat z.1) z.2) (fun z => p_X z.1) =
      ∫ x, p_X x * bernFDiv f (η x) (ηHat x) ∂μ_X := by
  rw [fDivDensity_def, integral_prod _ hInt]
  congr 1
  ext x
  by_cases hp : p_X x = 0
  · simp [hp]
  · simp_rw [mul_div_cancel_left₀ _ hp, integral_const_mul]
    congr 1
    have h := fDivDensity_graspCondDensity f (η x) (hHat x)
    rw [fDivDensity_def] at h
    simpa only [one_mul, div_one] using h

/-- Proposition 6 (density form with `P_X = μ_X.withDensity p_X`): the joint density
$f$-divergence equals `expectedBernFDiv f P_X η ηHat`. -/
theorem fDivDensity_joint_grasp_withDensity {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (μ_X : Measure 𝒳) [SFinite μ_X]
    (p_X η ηHat : 𝒳 → ℝ) (hp_nonneg : ∀ x, 0 ≤ p_X x) (hp_meas : Measurable p_X)
    (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1)
    (hInt : Integrable
      (fun z : 𝒳 × ℝ => p_X z.1 * f ((p_X z.1 * graspCondDensity (η z.1) (ηHat z.1) z.2) /
        p_X z.1))
      (μ_X.prod (volume.restrict (Icc (0 : ℝ) 1)))) :
    fDivDensity f (μ_X.prod (volume.restrict (Icc (0 : ℝ) 1)))
        (fun z => p_X z.1 * graspCondDensity (η z.1) (ηHat z.1) z.2) (fun z => p_X z.1) =
      expectedBernFDiv f (μ_X.withDensity (fun x => ENNReal.ofReal (p_X x))) η ηHat := by
  rw [fDivDensity_joint_grasp f μ_X p_X η ηHat hHat hInt, expectedBernFDiv_def,
    integral_withDensity_eq_integral_toReal_smul (hp_meas.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  ext x
  rw [ENNReal.toReal_ofReal (hp_nonneg x), smul_eq_mul]

/-- Proposition 6 (canonical measure/kernel form): for a finite covariate measure `P_X` and
measurable `η, ηHat` with `η x ∈ [0, 1]` and `ηHat x ∈ (0, 1)`, the joint $f$-divergence between
`P_X ⊗ₘ graspKernel η ηHat` and `P_X × Unif[0, 1]` equals
`∫⁻ x, ENNReal.ofReal (bernFDiv f (η x) (ηHat x)) ∂P_X`. -/
theorem fDiv_compProd_graspKernel_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) (hcont0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (P_X : Measure 𝒳) [IsFiniteMeasure P_X]
    (η ηHat : 𝒳 → ℝ) (hη_meas : Measurable η) (hηHat_meas : Measurable ηHat)
    (hη : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hHat : ∀ x, ηHat x ∈ Ioo (0 : ℝ) 1) :
    InformationTheory.fDiv f (P_X ⊗ₘ graspKernel η ηHat hη_meas hηHat_meas)
        (P_X.prod (TauCeti.Probability.uniformMeasure 0 1)) =
      ∫⁻ x, ENNReal.ofReal (bernFDiv f (η x) (ηHat x)) ∂P_X := by
  have : IsMarkovKernel (graspKernel η ηHat hη_meas hηHat_meas) :=
    isMarkovKernel_graspKernel η ηHat hη_meas hηHat_meas hη hHat
  rw [InformationTheory.fDiv_compProd_prod hf P_X (graspKernel η ηHat hη_meas hηHat_meas)
    (TauCeti.Probability.uniformMeasure 0 1)]
  refine lintegral_congr fun x => ?_
  rw [graspKernel_apply]
  exact fDiv_graspCondLaw_uniform hf hf1 hcont0 (hη x) (hHat x)

/-! ### Lemma 2: Variational Representation of $f$-Divergence -/

/-- Pointwise Fenchel–Young inequality: whenever `realFenchelConj f t ≠ ⊤`,
`t * s - realFenchelConjReal f t ≤ f s`. -/
theorem mul_sub_realFenchelConjReal_le (f : ℝ → ℝ) (s t : ℝ)
    (ht : realFenchelConj f t ≠ ⊤) :
    t * s - realFenchelConjReal f t ≤ f s := by
  rw [realFenchelConj_eq_fenchelConjugate] at ht
  have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (B := realMulPairing)
    (f := fun u => (f u : EReal)) (x := s) (y := t) (EReal.coe_ne_top (f s)) ht
  rw [realMulPairing_apply, EReal.toReal_coe] at hle
  rw [realFenchelConjReal_def, realFenchelConj_eq_fenchelConjugate]
  linarith

/-- Pointwise Fenchel–Young equality at a subgradient: if `u ∈ realSubdiff f s`, then
`u * s - realFenchelConjReal f u = f s`. -/
theorem mul_sub_realFenchelConjReal_eq_of_mem_realSubdiff {f : ℝ → ℝ} {s u : ℝ}
    (hu : u ∈ realSubdiff f s) :
    u * s - realFenchelConjReal f u = f s := by
  have hu' := mem_realSubdiff_iff_tauCeti.mp hu
  have heq :=
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential realMulPairing hu'
  rw [realMulPairing_apply, EReal.toReal_coe] at heq
  rw [realFenchelConjReal_def, realFenchelConj_eq_fenchelConjugate]
  linarith

/-- Finiteness of the Fenchel conjugate at any subgradient `u ∈ realSubdiff f s`. -/
theorem realFenchelConj_ne_top_of_mem_realSubdiff {f : ℝ → ℝ} {s u : ℝ}
    (hu : u ∈ realSubdiff f s) :
    realFenchelConj f u ≠ ⊤ := by
  rw [realFenchelConj_eq_fenchelConjugate]
  exact TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential realMulPairing
    (mem_realSubdiff_iff_tauCeti.mp hu)

/-- Lemma 2 (pointwise variational lower bound): for densities `p, q` with `q ≥ 0` and
`q x = 0 → p x = 0`, any function `φ` with finite conjugate satisfies
`∫ (φ p - f*(φ) q) ∂μ ≤ fDivDensity f μ p q`. -/
theorem fDivDensity_ge_variational {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (μ : Measure 𝒳) (p q φ : 𝒳 → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, q x = 0 → p x = 0)
    (hφ_fin : ∀ x, realFenchelConj f (φ x) ≠ ⊤)
    (hInt1 : Integrable (fun x => φ x * p x - realFenchelConjReal f (φ x) * q x) μ)
    (hInt2 : Integrable (fun x => q x * f (p x / q x)) μ) :
    ∫ x, (φ x * p x - realFenchelConjReal f (φ x) * q x) ∂μ ≤ fDivDensity f μ p q := by
  rw [fDivDensity_def]
  refine integral_mono hInt1 hInt2 fun x => ?_
  rcases eq_or_lt_of_le (hq x) with hq0 | hq_pos
  · have hp0 : p x = 0 := hsupp x hq0.symm
    simp [← hq0, hp0]
  · have hfy := mul_sub_realFenchelConjReal_le f (p x / q x) (φ x) (hφ_fin x)
    have hmul := mul_le_mul_of_nonneg_left hfy hq_pos.le
    have hEq : q x * (φ x * (p x / q x) - realFenchelConjReal f (φ x)) =
        φ x * p x - realFenchelConjReal f (φ x) * q x := by
      field_simp [hq_pos.ne']
    linarith

/-- Lemma 2 (supremum lower bound): the supremum of the variational functional over a nonempty
family `𝒢` is bounded above by `fDivDensity f μ p q`. -/
theorem sSup_variational_le_fDivDensity {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (μ : Measure 𝒳) (p q : 𝒳 → ℝ) (𝒢 : Set (𝒳 → ℝ))
    (h𝒢 : 𝒢.Nonempty)
    (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, q x = 0 → p x = 0)
    (h𝒢_fin : ∀ φ ∈ 𝒢, ∀ x, realFenchelConj f (φ x) ≠ ⊤)
    (h𝒢_int : ∀ φ ∈ 𝒢, Integrable (fun x => φ x * p x - realFenchelConjReal f (φ x) * q x) μ)
    (hInt : Integrable (fun x => q x * f (p x / q x)) μ) :
    sSup ((fun φ => ∫ x, (φ x * p x - realFenchelConjReal f (φ x) * q x) ∂μ) '' 𝒢) ≤
      fDivDensity f μ p q := by
  refine csSup_le (h𝒢.image _) ?_
  rintro _ ⟨φ, hφ, rfl⟩
  exact fDivDensity_ge_variational f μ p q φ hq hsupp (h𝒢_fin φ hφ) (h𝒢_int φ hφ) hInt

/-- Lemma 2 (equality at a subgradient): if `σ x ∈ realSubdiff f (p x / q x)` for all `x`, then
`∫ (σ p - f*(σ) q) ∂μ = fDivDensity f μ p q`. -/
theorem fDivDensity_eq_variational_of_mem_realSubdiff {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (μ : Measure 𝒳) (p q σ : 𝒳 → ℝ)
    (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, q x = 0 → p x = 0)
    (hσ : ∀ x, σ x ∈ realSubdiff f (p x / q x)) :
    ∫ x, (σ x * p x - realFenchelConjReal f (σ x) * q x) ∂μ = fDivDensity f μ p q := by
  rw [fDivDensity_def]
  congr 1
  ext x
  rcases eq_or_lt_of_le (hq x) with hq0 | hq_pos
  · have hp0 : p x = 0 := hsupp x hq0.symm
    simp [← hq0, hp0]
  · have hfy := mul_sub_realFenchelConjReal_eq_of_mem_realSubdiff (hσ x)
    have hmul : q x * (σ x * (p x / q x) - realFenchelConjReal f (σ x)) =
        q x * f (p x / q x) := congrArg (q x * ·) hfy
    have hEq : q x * (σ x * (p x / q x) - realFenchelConjReal f (σ x)) =
        σ x * p x - realFenchelConjReal f (σ x) * q x := by
      field_simp [hq_pos.ne']
    linarith

/-- Lemma 2 (supremum attainment): if `𝒢` contains a subgradient selector `σ ∈ ∂f(p / q)`, then
the variational supremum over `𝒢` equals `fDivDensity f μ p q`. -/
theorem sSup_variational_eq_fDivDensity {𝒳 : Type*} [MeasurableSpace 𝒳]
    (f : ℝ → ℝ) (μ : Measure 𝒳) (p q σ : 𝒳 → ℝ) (𝒢 : Set (𝒳 → ℝ))
    (hσ_mem : σ ∈ 𝒢) (hσ : ∀ x, σ x ∈ realSubdiff f (p x / q x))
    (hq : ∀ x, 0 ≤ q x) (hsupp : ∀ x, q x = 0 → p x = 0)
    (h𝒢_fin : ∀ φ ∈ 𝒢, ∀ x, realFenchelConj f (φ x) ≠ ⊤)
    (h𝒢_int : ∀ φ ∈ 𝒢, Integrable (fun x => φ x * p x - realFenchelConjReal f (φ x) * q x) μ)
    (hInt : Integrable (fun x => q x * f (p x / q x)) μ) :
    sSup ((fun φ => ∫ x, (φ x * p x - realFenchelConjReal f (φ x) * q x) ∂μ) '' 𝒢) =
      fDivDensity f μ p q := by
  apply le_antisymm
  · exact sSup_variational_le_fDivDensity f μ p q 𝒢 ⟨σ, hσ_mem⟩ hq hsupp h𝒢_fin h𝒢_int hInt
  · rw [← fDivDensity_eq_variational_of_mem_realSubdiff f μ p q σ hq hsupp hσ]
    refine le_csSup ⟨fDivDensity f μ p q, ?_⟩ ⟨σ, hσ_mem, rfl⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact fDivDensity_ge_variational f μ p q φ hq hsupp (h𝒢_fin φ hφ) (h𝒢_int φ hφ) hInt

/-! ### Proposition 8: Achievability of $f$-Divergence by a Subgradient Score -/

/-- A convex function on `univ : Set ℝ` is continuous. -/
private lemma continuous_of_convexOn_univ {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) : Continuous f := by
  rw [← continuousOn_univ]
  simpa [interior_univ] using hf.continuousOn_interior

/-- A convex function on `univ : Set ℝ` with `f 1 = 0` has a global supporting line at `1`. -/
private lemma exists_subgrad_at_one {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hf1 : f 1 = 0) :
    ∃ a : ℝ, ∀ t : ℝ, a * (t - 1) ≤ f t := by
  have hIoi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset (subset_univ _) (convex_Ioi 0)
  have hcont : Continuous f := continuous_of_convexOn_univ hf
  refine ⟨InformationTheory.fDivSubgrad f, fun t => ?_⟩
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hpos_le : ∀ u > 0, InformationTheory.fDivSubgrad f * (u - 1) ≤ f u :=
      fun u hu => InformationTheory.fDivSubgrad_spec hIoi hf1 hu
    have hsec_u := hf.secant_mono (mem_univ (1 : ℝ)) (mem_univ t) (mem_univ (1 / 2 : ℝ))
      (by linarith) (by norm_num) (by linarith)
    have ha_u : InformationTheory.fDivSubgrad f * (1 / 2 - 1) ≤ f (1 / 2) :=
      hpos_le (1 / 2) (by norm_num)
    have hneg_u : (1 / 2 : ℝ) - 1 < 0 := by norm_num
    have hdiv_u : (f (1 / 2) - f 1) / (1 / 2 - 1) ≤ InformationTheory.fDivSubgrad f := by
      rw [hf1, sub_zero, div_le_iff_of_neg hneg_u]
      linarith
    have hle_a : (f t - f 1) / (t - 1) ≤ InformationTheory.fDivSubgrad f := hsec_u.trans hdiv_u
    have hneg_t : t - 1 < 0 := by linarith
    rw [hf1, sub_zero, div_le_iff_of_neg hneg_t] at hle_a
    linarith
  · have hpos : ∀ u > 0, InformationTheory.fDivSubgrad f * (u - 1) ≤ f u :=
      fun u hu => InformationTheory.fDivSubgrad_spec hIoi hf1 hu
    have ht1 : Tendsto (fun u : ℝ => InformationTheory.fDivSubgrad f * (u - 1))
        (𝓝[>] 0) (𝓝 (InformationTheory.fDivSubgrad f * (0 - 1))) :=
      ((continuous_const.mul (continuous_id.sub continuous_const)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have ht2 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto ht1 ht2 (eventually_nhdsWithin_of_forall fun u hu => hpos u hu)
  · exact InformationTheory.fDivSubgrad_spec hIoi hf1 ht_pos

/-- Measurability of `realFenchelConj f` via lower semicontinuity. -/
private lemma measurable_realFenchelConj (f : ℝ → ℝ) :
    Measurable (realFenchelConj f) := by
  rw [realFenchelConj_eq_fenchelConjugate]
  have hB : ∀ x : ℝ, Continuous (realMulPairing x) := fun x => by
    have hfun : (realMulPairing x : ℝ → ℝ) = fun y => x * y := by
      ext y; exact realMulPairing_apply x y
    rw [hfun]
    exact continuous_const.mul continuous_id
  have hlsc : LowerSemicontinuous
      (TauCeti.fenchelConjugate realMulPairing (fun s : ℝ => (f s : EReal))) :=
    TauCeti.lowerSemicontinuous_fenchelConjugate realMulPairing hB (fun s => (f s : EReal))
  exact hlsc.measurable

private lemma measurable_realFenchelConjReal (f : ℝ → ℝ) :
    Measurable (realFenchelConjReal f) := by
  have hfun : realFenchelConjReal f = fun t => (realFenchelConj f t).toReal := by
    ext t; exact realFenchelConjReal_def f t
  rw [hfun]
  exact (measurable_realFenchelConj f).ereal_toReal

/-- For `f` convex on `ℝ` with `f 1 = 0` and a subgradient `a` at `1`, `fDivShifted f a t`
equals `ENNReal.ofReal (f t - a * (t - 1))` for all `t ≥ 0`. -/
private lemma fDivShifted_eq_ofReal_of_convexOn_univ {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (hf1 : f 1 = 0) {a : ℝ} (ha : ∀ t > 0, a * (t - 1) ≤ f t) {t : ℝ} (ht : 0 ≤ t) :
    InformationTheory.fDivShifted f a t = ENNReal.ofReal (f t - a * (t - 1)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hIoi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset (subset_univ _) (convex_Ioi 0)
    have hcont : Continuous f := continuous_of_convexOn_univ hf
    have hev : InformationTheory.fDivShifted f a =ᶠ[𝓝[>] 0]
        fun s => ENNReal.ofReal (f s - a * (s - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact InformationTheory.fDivShifted_of_pos f a hs
    have htend0 : Tendsto (InformationTheory.fDivShifted f a) (𝓝[>] 0)
        (𝓝 (InformationTheory.fDivShifted f a 0)) :=
      ((InformationTheory.continuousOn_fDivShifted hIoi hf1 ha 0 self_mem_Ici).tendsto).mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    have htend1 := htend0.congr' hev
    have htend2 : Tendsto (fun s => ENNReal.ofReal (f s - a * (s - 1))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (f 0 - a * (0 - 1)))) :=
      ((ENNReal.continuous_ofReal.comp
        (hcont.sub (continuous_const.mul (continuous_id.sub continuous_const)))).tendsto
        0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique htend1 htend2
  · exact InformationTheory.fDivShifted_of_pos f a ht_pos

/-- Proposition 8 (canonical `InformationTheory.fDiv` form): pushing forward probability measures
`P ≪ Q` by a measurable subgradient selector `σ x ∈ ∂f((dP/dQ)(x))` preserves the $f$-divergence:
`D_f(P.map σ ‖ Q.map σ) = D_f(P ‖ Q)`. -/
theorem fDiv_map_subgradient_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hf1 : f 1 = 0)
    {P Q : Measure 𝒳} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q)
    {σ : 𝒳 → ℝ} (hσ_meas : Measurable σ)
    (hσ : ∀ᵐ x ∂Q, σ x ∈ realSubdiff f ((P.rnDeriv Q x).toReal))
    (hIntσP : Integrable σ P)
    (hIntConjQ : Integrable (fun x => realFenchelConjReal f (σ x)) Q) :
    InformationTheory.fDiv f (P.map σ) (Q.map σ) = InformationTheory.fDiv f P Q := by
  have hIoi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset (subset_univ _) (convex_Ioi 0)
  have hupper : InformationTheory.fDiv f (P.map σ) (Q.map σ) ≤ InformationTheory.fDiv f P Q :=
    InformationTheory.fDiv_map_le hIoi hf1 P Q hσ_meas
  refine le_antisymm hupper ?_
  by_cases htop : InformationTheory.fDiv f (P.map σ) (Q.map σ) = ⊤
  · rw [htop]; exact le_top
  obtain ⟨a, ha_all⟩ := exists_subgrad_at_one hf hf1
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t _ => ha_all t
  have : IsProbabilityMeasure (P.map σ) :=
    (Measure.isProbabilityMeasure_map_iff hσ_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map σ) :=
    (Measure.isProbabilityMeasure_map_iff hσ_meas.aemeasurable).mpr inferInstance
  have hPQ' : P.map σ ≪ Q.map σ := hPQ.map hσ_meas
  have hfDiv_PQ : InformationTheory.fDiv f P Q =
      ∫⁻ x, ENNReal.ofReal (f ((P.rnDeriv Q x).toReal) -
        a * ((P.rnDeriv Q x).toReal - 1)) ∂Q := by
    rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hIoi hf1 ha hPQ]
    refine lintegral_congr fun x =>
      fDivShifted_eq_ofReal_of_convexOn_univ hf hf1 ha ENNReal.toReal_nonneg
  have hfDiv_map : InformationTheory.fDiv f (P.map σ) (Q.map σ) =
      ∫⁻ t, ENNReal.ofReal (f (((P.map σ).rnDeriv (Q.map σ) t).toReal) -
        a * (((P.map σ).rnDeriv (Q.map σ) t).toReal - 1)) ∂(Q.map σ) := by
    rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hIoi hf1 ha hPQ']
    refine lintegral_congr fun t =>
      fDivShifted_eq_ofReal_of_convexOn_univ hf hf1 ha ENNReal.toReal_nonneg
  have hcont : Continuous f := continuous_of_convexOn_univ hf
  have hrn_int_Q : Integrable (fun x => (P.rnDeriv Q x).toReal) Q := by
    refine ⟨((P.measurable_rnDeriv Q).ennreal_toReal).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    have hae : (fun x => ENNReal.ofReal (P.rnDeriv Q x).toReal) =ᵐ[Q] P.rnDeriv Q := by
      filter_upwards [P.rnDeriv_ne_top Q] with x hx using ENNReal.ofReal_toReal hx
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hPQ, measure_univ]
    exact ENNReal.one_lt_top
  have hrn_integral_Q : ∫ x, (P.rnDeriv Q x).toReal ∂Q = 1 := by
    have hEq := integral_withDensity_eq_integral_toReal_smul (P.measurable_rnDeriv Q)
      (P.rnDeriv_lt_top Q) (fun _ => (1 : ℝ))
    rw [Measure.withDensity_rnDeriv_eq P Q hPQ] at hEq
    simpa using hEq.symm
  have hInt_σr_Q : Integrable (fun x => σ x * (P.rnDeriv Q x).toReal) Q := by
    have hEq := integrable_withDensity_iff (P.measurable_rnDeriv Q) (P.rnDeriv_lt_top Q) (g := σ)
    rw [Measure.withDensity_rnDeriv_eq P Q hPQ] at hEq
    exact hEq.mp hIntσP
  have hInt_σr_eq : ∫ x, σ x * (P.rnDeriv Q x).toReal ∂Q = ∫ x, σ x ∂P := by
    have hEq := integral_withDensity_eq_integral_toReal_smul (P.measurable_rnDeriv Q)
      (P.rnDeriv_lt_top Q) σ
    rw [Measure.withDensity_rnDeriv_eq P Q hPQ] at hEq
    simpa only [smul_eq_mul, mul_comm] using hEq.symm
  have hae_PQ :
      (fun x => f ((P.rnDeriv Q x).toReal) - a * ((P.rnDeriv Q x).toReal - 1)) =ᵐ[Q]
        (fun x => (σ x * (P.rnDeriv Q x).toReal - realFenchelConjReal f (σ x)) -
          a * ((P.rnDeriv Q x).toReal - 1)) := by
    filter_upwards [hσ] with x hx
    rw [mul_sub_realFenchelConjReal_eq_of_mem_realSubdiff hx]
  have hInt_sub1_Q :
      Integrable (fun x => σ x * (P.rnDeriv Q x).toReal - realFenchelConjReal f (σ x)) Q :=
    hInt_σr_Q.sub hIntConjQ
  have hInt_sub2_Q : Integrable (fun x => a * ((P.rnDeriv Q x).toReal - 1)) Q :=
    (hrn_int_Q.sub (integrable_const 1)).const_mul a
  have hInt_shift_PQ :
      Integrable (fun x => f ((P.rnDeriv Q x).toReal) - a * ((P.rnDeriv Q x).toReal - 1)) Q :=
    (hInt_sub1_Q.sub hInt_sub2_Q).congr hae_PQ.symm
  have hfDiv_PQ_eq : InformationTheory.fDiv f P Q =
      ENNReal.ofReal (∫ x, σ x ∂P - ∫ x, realFenchelConjReal f (σ x) ∂Q) := by
    rw [hfDiv_PQ, ← ofReal_integral_eq_lintegral_ofReal hInt_shift_PQ
      (Filter.Eventually.of_forall fun x => sub_nonneg.mpr (ha_all _)),
      integral_congr_ae hae_PQ, integral_sub hInt_sub1_Q hInt_sub2_Q,
      integral_sub hInt_σr_Q hIntConjQ, integral_const_mul,
      integral_sub hrn_int_Q (integrable_const 1), hrn_integral_Q, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, sub_self,
      mul_zero, sub_zero, hInt_σr_eq]
  set r' : ℝ → ℝ := fun t => ((P.map σ).rnDeriv (Q.map σ) t).toReal
  have hr'_meas : Measurable r' := ((P.map σ).measurable_rnDeriv (Q.map σ)).ennreal_toReal
  have hr'_int : Integrable r' (Q.map σ) := by
    refine ⟨hr'_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
    have hae : (fun t => ENNReal.ofReal (r' t)) =ᵐ[Q.map σ] (P.map σ).rnDeriv (Q.map σ) := by
      filter_upwards [(P.map σ).rnDeriv_ne_top (Q.map σ)] with t ht using ENNReal.ofReal_toReal ht
    rw [lintegral_congr_ae hae, Measure.lintegral_rnDeriv hPQ', measure_univ]
    exact ENNReal.one_lt_top
  have hr'_integral : ∫ t, r' t ∂(Q.map σ) = 1 := by
    have hEq := integral_withDensity_eq_integral_toReal_smul
      ((P.map σ).measurable_rnDeriv (Q.map σ)) ((P.map σ).rnDeriv_lt_top (Q.map σ))
      (fun _ => (1 : ℝ))
    rw [Measure.withDensity_rnDeriv_eq (P.map σ) (Q.map σ) hPQ'] at hEq
    simpa [r'] using hEq.symm
  have hInt_id_Pmap : Integrable (fun t : ℝ => t) (P.map σ) :=
    (integrable_map_measure aestronglyMeasurable_id hσ_meas.aemeasurable).mpr hIntσP
  have hInt_tr'_Qmap : Integrable (fun t => t * r' t) (Q.map σ) := by
    have hEq := integrable_withDensity_iff ((P.map σ).measurable_rnDeriv (Q.map σ))
      ((P.map σ).rnDeriv_lt_top (Q.map σ)) (g := fun t : ℝ => t)
    rw [Measure.withDensity_rnDeriv_eq (P.map σ) (Q.map σ) hPQ'] at hEq
    exact hEq.mp hInt_id_Pmap
  have hInt_tr'_eq : ∫ t, t * r' t ∂(Q.map σ) = ∫ x, σ x ∂P := by
    have hEq := integral_withDensity_eq_integral_toReal_smul
      ((P.map σ).measurable_rnDeriv (Q.map σ)) ((P.map σ).rnDeriv_lt_top (Q.map σ))
      (fun t : ℝ => t)
    rw [Measure.withDensity_rnDeriv_eq (P.map σ) (Q.map σ) hPQ'] at hEq
    have hmap : ∫ t, t ∂(P.map σ) = ∫ x, σ x ∂P :=
      integral_map hσ_meas.aemeasurable (aestronglyMeasurable_id (μ := P.map σ))
    calc ∫ t, t * r' t ∂(Q.map σ)
        = ∫ t, r' t • t ∂(Q.map σ) := by congr 1; ext t; rw [smul_eq_mul, mul_comm]
      _ = ∫ t, t ∂(P.map σ) := hEq.symm
      _ = ∫ x, σ x ∂P := hmap
  have hInt_conj_Qmap : Integrable (realFenchelConjReal f) (Q.map σ) :=
    (integrable_map_measure (measurable_realFenchelConjReal f).aestronglyMeasurable
      hσ_meas.aemeasurable).mpr hIntConjQ
  have hInt_conj_eq : ∫ t, realFenchelConjReal f t ∂(Q.map σ) =
      ∫ x, realFenchelConjReal f (σ x) ∂Q :=
    integral_map hσ_meas.aemeasurable (measurable_realFenchelConjReal f).aestronglyMeasurable
  have hInt_shift_map : Integrable (fun t => f (r' t) - a * (r' t - 1)) (Q.map σ) := by
    refine ⟨(hcont.measurable.comp hr'_meas |>.sub
      (measurable_const.mul (hr'_meas.sub measurable_const))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ => sub_nonneg.mpr (ha_all _))]
    rw [← hfDiv_map]
    exact lt_top_iff_ne_top.mpr htop
  have hfin_Qmap : ∀ᵐ t ∂(Q.map σ), realFenchelConj f t ≠ ⊤ := by
    have hmeas_set : MeasurableSet {t : ℝ | realFenchelConj f t ≠ ⊤} :=
      ((measurable_realFenchelConj f) (measurableSet_singleton ⊤)).compl
    rw [ae_map_iff hσ_meas.aemeasurable hmeas_set]
    filter_upwards [hσ] with x hx
    exact realFenchelConj_ne_top_of_mem_realSubdiff hx
  have hInt_sub1_map :
      Integrable (fun t => t * r' t - realFenchelConjReal f t) (Q.map σ) :=
    hInt_tr'_Qmap.sub hInt_conj_Qmap
  have hInt_sub2_map : Integrable (fun t => a * (r' t - 1)) (Q.map σ) :=
    (hr'_int.sub (integrable_const 1)).const_mul a
  have hle_real :
      ∫ x, σ x ∂P - ∫ x, realFenchelConjReal f (σ x) ∂Q ≤
        ∫ t, (f (r' t) - a * (r' t - 1)) ∂(Q.map σ) := by
    have hLHS : ∫ x, σ x ∂P - ∫ x, realFenchelConjReal f (σ x) ∂Q =
        ∫ t, ((t * r' t - realFenchelConjReal f t) - a * (r' t - 1)) ∂(Q.map σ) := by
      rw [integral_sub hInt_sub1_map hInt_sub2_map,
        integral_sub hInt_tr'_Qmap hInt_conj_Qmap, integral_const_mul,
        integral_sub hr'_int (integrable_const 1), hr'_integral, integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one, sub_self,
        mul_zero, sub_zero, hInt_tr'_eq, hInt_conj_eq]
    rw [hLHS]
    refine integral_mono_ae (hInt_sub1_map.sub hInt_sub2_map) hInt_shift_map ?_
    filter_upwards [hfin_Qmap] with t ht
    have hfy := mul_sub_realFenchelConjReal_le f (r' t) t ht
    linarith
  rw [hfDiv_PQ_eq, hfDiv_map, ← ofReal_integral_eq_lintegral_ofReal hInt_shift_map
    (Filter.Eventually.of_forall fun t => sub_nonneg.mpr (ha_all _))]
  exact ENNReal.ofReal_le_ofReal hle_real

/-- Universe-polymorphic bridge equating canonical `InformationTheory.fDiv` with
`ENNReal.ofReal (fDivDensity f ν u v)` for probability measures defined by densities `u, v`. -/
private lemma fDiv_eq_ofReal_fDivDensity {α : Type*} [MeasurableSpace α]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hf1 : f 1 = 0)
    {ν M₁ M₂ : Measure α} [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
    {u v : α → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (hum : Measurable u) (hvm : Measurable v) (hsup : ∀ x, v x = 0 → u x = 0)
    (hM₁ : M₁ = ν.withDensity (fun x => ENNReal.ofReal (u x)))
    (hM₂ : M₂ = ν.withDensity (fun x => ENNReal.ofReal (v x)))
    (hIntuv : Integrable (fun x => v x * f (u x / v x)) ν) :
    InformationTheory.fDiv f M₁ M₂ = ENNReal.ofReal (fDivDensity f ν u v) ∧
      0 ≤ fDivDensity f ν u v := by
  have hIoi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset (subset_univ _) (convex_Ioi 0)
  obtain ⟨a, ha_all⟩ := exists_subgrad_at_one hf hf1
  have ha : ∀ t > 0, a * (t - 1) ≤ f t := fun t _ => ha_all t
  have hcont : Continuous f := continuous_of_convexOn_univ hf
  have hdiv_meas : Measurable (fun x => ENNReal.ofReal (u x / v x)) :=
    (hum.div hvm).ennreal_ofReal
  have hAC : M₁ ≪ M₂ := by
    rw [hM₁, hM₂]
    refine Measure.AbsolutelyContinuous.mk fun s hs h2 => ?_
    rw [withDensity_apply _ hs] at h2 ⊢
    have h0 := (lintegral_eq_zero_iff (hvm.ennreal_ofReal)).mp h2
    refine (lintegral_eq_zero_iff (hum.ennreal_ofReal)).mpr ?_
    filter_upwards [h0] with x hx
    have hv0 : v x = 0 := le_antisymm ((ENNReal.ofReal_eq_zero).mp hx) (hv x)
    simp [hsup x hv0]
  have hrn : M₁.rnDeriv M₂ =ᵐ[M₂] fun x => ENNReal.ofReal (u x / v x) := by
    have hwith : M₁ = M₂.withDensity (fun x => ENNReal.ofReal (u x / v x)) := by
      rw [hM₁, hM₂, ← withDensity_mul ν (hvm.ennreal_ofReal) hdiv_meas]
      refine withDensity_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]
      rcases eq_or_lt_of_le (hv x) with hv0 | hv_pos
      · simp [← hv0, hsup x hv0.symm]
      · rw [← ENNReal.ofReal_mul (hv x), mul_div_cancel₀ _ hv_pos.ne']
    conv_lhs => rw [hwith]
    exact Measure.rnDeriv_withDensity M₂ hdiv_meas
  have hshift_meas :
      Measurable (fun x => ENNReal.ofReal (f (u x / v x) - a * (u x / v x - 1))) :=
    ((hcont.measurable.comp (hum.div hvm)).sub
      (measurable_const.mul ((hum.div hvm).sub measurable_const))).ennreal_ofReal
  have hdiv_eq : InformationTheory.fDiv f M₁ M₂ =
      ∫⁻ x, ENNReal.ofReal (v x * (f (u x / v x) - a * (u x / v x - 1))) ∂ν := by
    rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hIoi hf1 ha hAC]
    have hcongr : (fun x => InformationTheory.fDivShifted f a (M₁.rnDeriv M₂ x).toReal) =ᵐ[M₂]
        (fun x => ENNReal.ofReal (f (u x / v x) - a * (u x / v x - 1))) := by
      filter_upwards [hrn] with x hx
      rw [hx, ENNReal.toReal_ofReal (div_nonneg (hu x) (hv x)),
        fDivShifted_eq_ofReal_of_convexOn_univ hf hf1 ha (div_nonneg (hu x) (hv x))]
    rw [lintegral_congr_ae hcongr, hM₂,
      lintegral_withDensity_eq_lintegral_mul _ (hvm.ennreal_ofReal) hshift_meas]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hv x)]
  have hu_int : Integrable u ν := by
    refine ⟨hum.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hu)]
    have : ∫⁻ x, ENNReal.ofReal (u x) ∂ν = M₁ univ := by
      rw [hM₁, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [this, measure_univ]
    exact ENNReal.one_lt_top
  have hv_int : Integrable v ν := by
    refine ⟨hvm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hv)]
    have : ∫⁻ x, ENNReal.ofReal (v x) ∂ν = M₂ univ := by
      rw [hM₂, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [this, measure_univ]
    exact ENNReal.one_lt_top
  have hu_sum : ∫ x, u x ∂ν = 1 := by
    have := ofReal_integral_eq_lintegral_ofReal hu_int (Filter.Eventually.of_forall hu)
    have h1 : ∫⁻ x, ENNReal.ofReal (u x) ∂ν = 1 := by
      rw [← measure_univ (μ := M₁), hM₁, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
    rw [h1] at this
    exact (ENNReal.ofReal_eq_one).mp this
  have hv_sum : ∫ x, v x ∂ν = 1 := by
    have := ofReal_integral_eq_lintegral_ofReal hv_int (Filter.Eventually.of_forall hv)
    have h1 : ∫⁻ x, ENNReal.ofReal (v x) ∂ν = 1 := by
      rw [← measure_univ (μ := M₂), hM₂, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ]
    rw [h1] at this
    exact (ENNReal.ofReal_eq_one).mp this
  have hfun_eq : (fun x => v x * (f (u x / v x) - a * (u x / v x - 1))) =
      (fun x => v x * f (u x / v x) - a * (u x - v x)) := by
    ext x
    rcases eq_or_lt_of_le (hv x) with hv0 | hv_pos
    · simp [← hv0, hsup x hv0.symm]
    · field_simp [hv_pos.ne']
  have hInt_lin : Integrable (fun x => a * (u x - v x)) ν :=
    (hu_int.sub hv_int).const_mul a
  have hInt_shift : Integrable (fun x => v x * (f (u x / v x) - a * (u x / v x - 1))) ν := by
    rw [hfun_eq]
    exact hIntuv.sub hInt_lin
  have hshift_nonneg : ∀ x, 0 ≤ v x * (f (u x / v x) - a * (u x / v x - 1)) :=
    fun x => mul_nonneg (hv x) (sub_nonneg.mpr (ha_all _))
  have hint_eq : ∫ x, v x * (f (u x / v x) - a * (u x / v x - 1)) ∂ν = fDivDensity f ν u v := by
    rw [hfun_eq, integral_sub hIntuv hInt_lin, integral_const_mul,
      integral_sub hu_int hv_int, hu_sum, hv_sum, sub_self, mul_zero, sub_zero, fDivDensity_def]
  refine ⟨?_, ?_⟩
  · rw [hdiv_eq, ← ofReal_integral_eq_lintegral_ofReal hInt_shift
      (Filter.Eventually.of_forall hshift_nonneg), hint_eq]
  · rw [← hint_eq]
    exact integral_nonneg hshift_nonneg

/-- Proposition 8 (density form): when `P, Q` have densities `p, q` with respect to `μ` and their
pushforwards `P.map σ, Q.map σ` have Lebesgue densities `p_σ, q_σ`, we have
`fDivDensity f volume p_σ q_σ = fDivDensity f μ p q`. -/
theorem fDivDensity_map_subgradient_eq {𝒳 : Type*} [MeasurableSpace 𝒳]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hf1 : f 1 = 0)
    {μ : Measure 𝒳} {p q : 𝒳 → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hq_nonneg : ∀ x, 0 ≤ q x)
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hsupp : ∀ x, q x = 0 → p x = 0)
    {P Q : Measure 𝒳} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (p x)))
    (hQ : Q = μ.withDensity (fun x => ENNReal.ofReal (q x)))
    {σ : 𝒳 → ℝ} (hσ_meas : Measurable σ)
    (hσ : ∀ x, σ x ∈ realSubdiff f (p x / q x))
    {p_σ q_σ : ℝ → ℝ}
    (hpσ_nonneg : ∀ t, 0 ≤ p_σ t) (hqσ_nonneg : ∀ t, 0 ≤ q_σ t)
    (hpσ_meas : Measurable p_σ) (hqσ_meas : Measurable q_σ)
    (hsupp_σ : ∀ t, q_σ t = 0 → p_σ t = 0)
    (hPσ : P.map σ = volume.withDensity (fun t => ENNReal.ofReal (p_σ t)))
    (hQσ : Q.map σ = volume.withDensity (fun t => ENNReal.ofReal (q_σ t)))
    (hInt_pq : Integrable (fun x => q x * f (p x / q x)) μ)
    (hInt_σ : Integrable (fun t => q_σ t * f (p_σ t / q_σ t)) volume)
    (hIntσP : Integrable σ P)
    (hIntConjQ : Integrable (fun x => realFenchelConjReal f (σ x)) Q) :
    fDivDensity f volume p_σ q_σ = fDivDensity f μ p q := by
  have : IsProbabilityMeasure (P.map σ) :=
    (Measure.isProbabilityMeasure_map_iff hσ_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map σ) :=
    (Measure.isProbabilityMeasure_map_iff hσ_meas.aemeasurable).mpr inferInstance
  have hdiv_meas : Measurable (fun x => ENNReal.ofReal (p x / q x)) :=
    (hp_meas.div hq_meas).ennreal_ofReal
  have hPQ : P ≪ Q := by
    rw [hP, hQ]
    refine Measure.AbsolutelyContinuous.mk fun s hs h2 => ?_
    rw [withDensity_apply _ hs] at h2 ⊢
    have h0 := (lintegral_eq_zero_iff (hq_meas.ennreal_ofReal)).mp h2
    refine (lintegral_eq_zero_iff (hp_meas.ennreal_ofReal)).mpr ?_
    filter_upwards [h0] with x hx
    have hq0 : q x = 0 := le_antisymm ((ENNReal.ofReal_eq_zero).mp hx) (hq_nonneg x)
    simp [hsupp x hq0]
  have hrn_PQ : P.rnDeriv Q =ᵐ[Q] fun x => ENNReal.ofReal (p x / q x) := by
    have hwith : P = Q.withDensity (fun x => ENNReal.ofReal (p x / q x)) := by
      rw [hP, hQ, ← withDensity_mul μ (hq_meas.ennreal_ofReal) hdiv_meas]
      refine withDensity_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]
      rcases eq_or_lt_of_le (hq_nonneg x) with hq0 | hq_pos
      · simp [← hq0, hsupp x hq0.symm]
      · rw [← ENNReal.ofReal_mul (hq_nonneg x), mul_div_cancel₀ _ hq_pos.ne']
    conv_lhs => rw [hwith]
    exact Measure.rnDeriv_withDensity Q hdiv_meas
  have hσ_ae : ∀ᵐ x ∂Q, σ x ∈ realSubdiff f ((P.rnDeriv Q x).toReal) := by
    filter_upwards [hrn_PQ] with x hx
    rw [hx, ENNReal.toReal_ofReal (div_nonneg (hp_nonneg x) (hq_nonneg x))]
    exact hσ x
  have h1 := fDiv_eq_ofReal_fDivDensity hf hf1 hp_nonneg hq_nonneg hp_meas hq_meas hsupp
    hP hQ hInt_pq
  have h2 := fDiv_eq_ofReal_fDivDensity hf hf1 hpσ_nonneg hqσ_nonneg hpσ_meas hqσ_meas hsupp_σ
    hPσ hQσ hInt_σ
  have hEq := fDiv_map_subgradient_eq hf hf1 hPQ hσ_meas hσ_ae hIntσP hIntConjQ
  rw [h2.1, h1.1] at hEq
  exact (ENNReal.ofReal_eq_ofReal_iff h2.2 h1.2).mp hEq

/-! ### Proposition 9: GAN Optimal Discriminator -/

/-- Pointwise Bernoulli log-likelihood maximization (Goodfellow et al. 2014, Proposition 1):
for `a, b ≥ 0` with `a + b > 0` and any `y ∈ (0, 1)`,
`a * log y + b * log (1 - y) ≤ a * log (a / (a + b)) + b * log (b / (a + b))`. -/
theorem max_weighted_log_prob {a b y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    a * Real.log y + b * Real.log (1 - y) ≤
      a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb_pos : 0 < b := by linarith
    simp only [zero_mul, zero_div, zero_add, div_self hb_pos.ne', Real.log_one, mul_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hb_pos.le
      (Real.log_nonpos (sub_pos.mpr hy.2).le (by linarith [hy.1]))
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · simp only [zero_mul, zero_div, add_zero, div_self ha_pos.ne', Real.log_one, mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos ha_pos.le (Real.log_nonpos hy.1.le hy.2.le)
    · set p : ℝ := a / (a + b)
      have hp : p ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos ha_pos hab, (div_lt_one hab).mpr (by linarith)⟩
      have h1p : 1 - p = b / (a + b) := by
        simp only [p]
        field_simp [hab.ne']
        ring
      have hkl := bernFDiv_kl_nonneg hp hy
      rw [bernFDiv_kl hp hy, h1p] at hkl
      have hmul := mul_nonneg hab.le hkl
      have ha_eq : (a + b) * p = a := by simp only [p]; field_simp [hab.ne']
      have hb_eq : (a + b) * (b / (a + b)) = b := by field_simp [hab.ne']
      have hexpand :
          (a + b) * ((p * Real.log p + (b / (a + b)) * Real.log (b / (a + b))) -
            (p * Real.log y + (b / (a + b)) * Real.log (1 - y))) =
          (a * Real.log (a / (a + b)) + b * Real.log (b / (a + b))) -
            (a * Real.log y + b * Real.log (1 - y)) := by
        calc (a + b) * ((p * Real.log p + (b / (a + b)) * Real.log (b / (a + b))) -
              (p * Real.log y + (b / (a + b)) * Real.log (1 - y)))
            = ((a + b) * p * Real.log p + (a + b) * (b / (a + b)) * Real.log (b / (a + b))) -
                ((a + b) * p * Real.log y + (a + b) * (b / (a + b)) * Real.log (1 - y)) := by
                ring
          _ = (a * Real.log (a / (a + b)) + b * Real.log (b / (a + b))) -
                (a * Real.log y + b * Real.log (1 - y)) := by
                rw [ha_eq, hb_eq]
      linarith

/-- Uniqueness of the maximizer in `max_weighted_log_prob`: when `a > 0` and `b > 0`, equality
holds for `y ∈ (0, 1)` if and only if `y = a / (a + b)`. -/
theorem max_weighted_log_prob_eq_iff {a b y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    a * Real.log y + b * Real.log (1 - y) =
        a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) ↔
      y = a / (a + b) := by
  have hab : 0 < a + b := add_pos ha hb
  set p : ℝ := a / (a + b)
  have hp : p ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ha hab, (div_lt_one hab).mpr (by linarith)⟩
  have h1p : 1 - p = b / (a + b) := by
    simp only [p]
    field_simp [hab.ne']
    ring
  have ha_eq : (a + b) * p = a := by simp only [p]; field_simp [hab.ne']
  have hb_eq : (a + b) * (b / (a + b)) = b := by field_simp [hab.ne']
  have hdiff : (a + b) * bernFDiv klGenerator p y =
      (a * Real.log (a / (a + b)) + b * Real.log (b / (a + b))) -
        (a * Real.log y + b * Real.log (1 - y)) := by
    rw [bernFDiv_kl hp hy, h1p]
    calc (a + b) * ((p * Real.log p + (b / (a + b)) * Real.log (b / (a + b))) -
          (p * Real.log y + (b / (a + b)) * Real.log (1 - y)))
        = ((a + b) * p * Real.log p + (a + b) * (b / (a + b)) * Real.log (b / (a + b))) -
            ((a + b) * p * Real.log y + (a + b) * (b / (a + b)) * Real.log (1 - y)) := by
            ring
      _ = (a * Real.log (a / (a + b)) + b * Real.log (b / (a + b))) -
            (a * Real.log y + b * Real.log (1 - y)) := by
            rw [ha_eq, hb_eq]
  constructor
  · intro heq
    have hzero : bernFDiv klGenerator p y = 0 := by
      have hprod : (a + b) * bernFDiv klGenerator p y = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_left hab.ne'
    exact ((bernFDiv_kl_eq_zero_iff hp hy).mp hzero).symm
  · rintro rfl
    simp [p, h1p]

/-- Proposition 9 (integrated GAN objective): for densities `p, q : 𝒳 → ℝ` with `0 ≤ p x`,
`0 ≤ q x`, and `0 < p x + q x`, the GAN discriminator objective
`J(D) = ∫ (p * log D + q * log (1 - D)) ∂μ` is maximized over `D : 𝒳 → (0, 1)` by
`D*(x) = p x / (p x + q x)`. -/
theorem gan_optimal_discriminator {𝒳 : Type*} [MeasurableSpace 𝒳]
    (μ : Measure 𝒳) (p q D : 𝒳 → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hpq : ∀ x, 0 < p x + q x)
    (hD : ∀ x, D x ∈ Ioo (0 : ℝ) 1)
    (hIntD : Integrable (fun x => p x * Real.log (D x) + q x * Real.log (1 - D x)) μ)
    (hIntOpt : Integrable (fun x =>
      p x * Real.log (p x / (p x + q x)) + q x * Real.log (1 - p x / (p x + q x))) μ) :
    ∫ x, (p x * Real.log (D x) + q x * Real.log (1 - D x)) ∂μ ≤
      ∫ x, (p x * Real.log (p x / (p x + q x)) +
        q x * Real.log (1 - p x / (p x + q x))) ∂μ := by
  refine integral_mono hIntD hIntOpt fun x => ?_
  have h1 : 1 - p x / (p x + q x) = q x / (p x + q x) := by
    field_simp [(hpq x).ne']
    ring
  rw [h1]
  exact max_weighted_log_prob (hp x) (hq x) (hpq x) (hD x)

/-- Proposition 9 likelihood-ratio recovery: for `D*(x) = p(x) / (p(x) + q(x))`, the odds ratio
recovers the density ratio `D*(x) / (1 - D*(x)) = p(x) / q(x)`. -/
theorem gan_optimal_discriminator_ratio {p q : ℝ} (hq : q ≠ 0) (hpq : p + q ≠ 0) :
    (p / (p + q)) / (1 - p / (p + q)) = p / q := by
  have h1 : 1 - p / (p + q) = q / (p + q) := by
    field_simp [hpq]
    ring
  rw [h1]
  field_simp [hq, hpq]

end

end Papers.arxiv_2209_02064
