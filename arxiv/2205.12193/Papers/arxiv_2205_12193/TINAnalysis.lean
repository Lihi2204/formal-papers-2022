module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viswanathan Ramachandran, Gabriele Liga,
   Astrid Barreiro, Alex Alvarado, "Capacity Bounds for Optical WDM Channels with Peak Power
   Constraints", arXiv:2205.12193 (v1), https://arxiv.org/abs/2205.12193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12193.CapacityBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Model-Derived XPM Interference Variance and Uniform-Disk TIN Analysis

This module derives from first principles the exact variance of the inter-channel cross-phase
modulation (XPM) distortion term in `\eqref{eq:Kuserapprox}` when all `K` WDM users transmit
independent uniform complex disk inputs `diskMeasure (√(P v))`, and analyzes the resulting
model-derived treating-interference-as-noise (TIN) rate `wdmDiskTINRate` against the Theorem 1
capacity bounds under standard
Lean axioms.

## Main declarations

- **Uniform complex disk moments (`diskMeasure r`)**:
  `integral_id_diskMeasure`, `integral_norm_sq_diskMeasure`, `integral_norm_pow_four_diskMeasure`.
- **Independent uniform-disk XPM interference variance**:
  `wdmDiskInputMeasure`, `centeredXPMInterference`, `xpmInterferenceVariance`,
  `xpmInterferenceVariance_nonneg`, `integral_centeredXPMInterference`,
  `integral_norm_sq_centeredXPMInterference`.
- **Model-derived TIN rate, unimodal peak, and asymptotic comparison**:
  `wdmDiskTINRate`, `wdmDiskTINRate_nonneg`, `wdmDiskTINPeakPower`,
  `wdmDiskTINRate_strictMonoOn_Ioc`, `wdmDiskTINRate_strictAntiOn_Ici`,
  `wdmDiskTINRate_le_wdmCapacityLowerBound`, `wdmDiskTINRate_equalPower_tendsto_zero`,
  `eventually_wdmDiskTINRate_lt_wdmCapacityLowerBound`,
  `eventually_wdmDiskTINRate_lt_singleUserCapacity`, `wdmDiskTINRate_equalPower_tendsto_zero_right`,
  `tendsto_wdmCapacityLowerBound_sub_wdmDiskTINRate_zero_right`.
- **Non-degenerate physical `3`-user, memory-`5` fiber witness**:
  `exists_threeUser_ssmf_tin_comparison_witness`.

## Source correspondence

In `SPPCom_2pages.tex`:
-  (Section 2): `wdmDiskInputMeasure`, `centeredXPMInterference`,
  `xpmInterferenceVariance`, `integral_centeredXPMInterference`,
  `integral_norm_sq_centeredXPMInterference`.
- , , and  (Section 3):
  `wdmDiskTINRate`, `wdmDiskTINPeakPower`, `wdmDiskTINRate_strictMonoOn_Ioc`,
  `wdmDiskTINRate_strictAntiOn_Ici`, `wdmDiskTINRate_le_wdmCapacityLowerBound`,
  `wdmDiskTINRate_equalPower_tendsto_zero`, `eventually_wdmDiskTINRate_lt_wdmCapacityLowerBound`,
  `eventually_wdmDiskTINRate_lt_singleUserCapacity`, `wdmDiskTINRate_equalPower_tendsto_zero_right`,
  `tendsto_wdmCapacityLowerBound_sub_wdmDiskTINRate_zero_right`,
  `exists_threeUser_ssmf_tin_comparison_witness`.
-/

public section
noncomputable section

namespace Papers.arxiv_2205_12193

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Uniform Complex Disk Moments -/

section DiskMoments

private lemma diskPDF_nonneg' (r : ℝ) (z : ℂ) : 0 ≤ diskPDF r z := by
  rw [diskPDF_def]; split_ifs <;> positivity

private lemma measurable_diskPDF' (r : ℝ) : Measurable (diskPDF r) := by
  classical
  have heq : diskPDF r =
      (Metric.closedBall (0 : ℂ) r).indicator fun _ ↦ (Real.pi * r ^ 2)⁻¹ := by
    ext z; rw [diskPDF_def, Set.indicator_apply]
    simp [Metric.mem_closedBall, dist_zero_right]
  exact heq ▸ measurable_const.indicator measurableSet_closedBall

private lemma map_neg_diskMeasure (r : ℝ) :
    (diskMeasure r).map (LinearIsometryEquiv.neg ℝ) = diskMeasure r := by
  let neg : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.neg ℝ
  have hmp : MeasurePreserving neg volume volume := neg.measurePreserving
  ext s hs
  rw [Measure.map_apply neg.continuous.measurable hs, diskMeasure_def,
    withDensity_apply _ hs, withDensity_apply _ (hs.preimage neg.continuous.measurable)]
  calc ∫⁻ z : ℂ in neg ⁻¹' s, ENNReal.ofReal (diskPDF r z)
    _ = ∫⁻ z : ℂ in neg ⁻¹' s, ENNReal.ofReal (diskPDF r (neg z)) :=
        setLIntegral_congr_fun (hs.preimage neg.continuous.measurable) fun z _ ↦ by
          simp [neg]
    _ = ∫⁻ a : ℂ in s, ENNReal.ofReal (diskPDF r a) ∂(volume.map neg) :=
        (setLIntegral_map hs (measurable_diskPDF' r).ennreal_ofReal neg.continuous.measurable).symm
    _ = ∫⁻ a : ℂ in s, ENNReal.ofReal (diskPDF r a) := by
        rw [hmp.map_eq]

/-- The mean of a uniformly distributed complex disk symbol `diskMeasure r` is `0`. -/
theorem integral_id_diskMeasure (r : ℝ) :
    ∫ z : ℂ, z ∂diskMeasure r = 0 := by
  let neg : ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.neg ℝ
  have hmp : MeasurePreserving neg (diskMeasure r) (diskMeasure r) :=
    ⟨neg.continuous.measurable, map_neg_diskMeasure r⟩
  have heq : ∫ z : ℂ, neg z ∂diskMeasure r = ∫ z : ℂ, z ∂diskMeasure r :=
    hmp.integral_comp neg.toHomeomorph.isClosedEmbedding.measurableEmbedding (fun z : ℂ ↦ z)
  have hneg : ∫ z : ℂ, neg z ∂diskMeasure r = -(∫ z : ℂ, z ∂diskMeasure r) := by
    change ∫ z : ℂ, (-z) ∂diskMeasure r = -(∫ z : ℂ, z ∂diskMeasure r)
    exact integral_neg (fun z : ℂ ↦ z)
  have h2 : (2 : ℂ) * (∫ z : ℂ, z ∂diskMeasure r) = 0 := by
    calc (2 : ℂ) * (∫ z : ℂ, z ∂diskMeasure r)
      _ = (∫ z : ℂ, z ∂diskMeasure r) + (∫ z : ℂ, z ∂diskMeasure r) := two_mul _
      _ = (∫ z : ℂ, z ∂diskMeasure r) - (-(∫ z : ℂ, z ∂diskMeasure r)) := by
          rw [sub_neg_eq_add]
      _ = (∫ z : ℂ, z ∂diskMeasure r) - (∫ z : ℂ, neg z ∂diskMeasure r) := by
          rw [← hneg]
      _ = 0 := by rw [heq, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma integral_radial_diskMeasure {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ∫ z : ℂ, g ‖z‖ ∂diskMeasure r = (2 / r ^ 2) * ∫ ρ in (0 : ℝ)..r, ρ * g ρ := by
  classical
  have hind : (fun z : ℂ ↦ diskPDF r z • g ‖z‖) =
      (Metric.closedBall (0 : ℂ) r).indicator fun z ↦ (Real.pi * r ^ 2)⁻¹ * g ‖z‖ := by
    ext z; rw [diskPDF_def, Set.indicator_apply]
    simp only [Metric.mem_closedBall, dist_zero_right, smul_eq_mul]
    split_ifs <;> ring
  have hball : Metric.closedBall (0 : ℂ) r = {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r} := by
    ext z; simp [Metric.mem_closedBall, dist_zero_right, norm_nonneg]
  have hpolar_eq : Set.EqOn
      (fun p : ℝ × ℝ ↦ p.1 • g ‖(0 : ℂ) + Complex.polarCoord.symm p‖)
      (fun p : ℝ × ℝ ↦ p.1 * g p.1)
      (Icc ((0 : ℝ), -Real.pi) (r, Real.pi)) := by
    rintro ⟨ρ, θ⟩ ⟨hlo, _⟩
    have hρ : 0 ≤ ρ := hlo.1
    simp [abs_of_nonneg hρ, smul_eq_mul]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * g p.1)
      (Icc (0 : ℝ) r ×ˢ Icc (-Real.pi) Real.pi) :=
    (continuous_fst.continuousOn.mul (hg.comp continuous_fst).continuousOn).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hae_fin : ∀ᵐ z : ℂ ∂volume, ENNReal.ofReal (diskPDF r z) < ∞ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [diskMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_diskPDF' r).ennreal_ofReal hae_fin]
  simp_rw [ENNReal.toReal_ofReal (diskPDF_nonneg' r _)]
  rw [hind, integral_indicator measurableSet_closedBall, integral_const_mul,
    hball, ← Complex.integral_comp_polarCoord_symm_Icc (fun z : ℂ ↦ g ‖z‖) 0 le_rfl,
    setIntegral_congr_fun measurableSet_Icc hpolar_eq, Icc_prod_eq, Measure.volume_eq_prod,
    setIntegral_prod _ hint_prod]
  simp only [setIntegral_const, Measure.real, Real.volume_Icc, sub_neg_eq_add, ← two_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul]
  have hpull : (∫ ρ in Icc (0 : ℝ) r, (2 * Real.pi) * (ρ * g ρ)) =
      (2 * Real.pi) * ∫ ρ in Icc (0 : ℝ) r, ρ * g ρ := integral_const_mul _ _
  rw [hpull, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
  field_simp [Real.pi_ne_zero, hr.ne']

/-- The second moment `E[‖Z‖^2]` of a uniform complex disk symbol `diskMeasure r` (`0 < r`) is
`r ^ 2 / 2`. -/
theorem integral_norm_sq_diskMeasure {r : ℝ} (hr : 0 < r) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂diskMeasure r = r ^ 2 / 2 := by
  rw [integral_radial_diskMeasure hr (g := fun ρ : ℝ ↦ ρ ^ 2) (by fun_prop)]
  have hpow : (fun ρ : ℝ ↦ ρ * ρ ^ 2) = fun ρ : ℝ ↦ ρ ^ 3 := funext fun ρ ↦ by ring
  rw [hpow, integral_pow 3]
  field_simp [hr.ne']
  ring

/-- The fourth moment `E[‖Z‖^4]` of a uniform complex disk symbol `diskMeasure r` (`0 < r`) is
`r ^ 4 / 3`. -/
theorem integral_norm_pow_four_diskMeasure {r : ℝ} (hr : 0 < r) :
    ∫ z : ℂ, ‖z‖ ^ 4 ∂diskMeasure r = r ^ 4 / 3 := by
  rw [integral_radial_diskMeasure hr (g := fun ρ : ℝ ↦ ρ ^ 4) (by fun_prop)]
  have hpow : (fun ρ : ℝ ↦ ρ * ρ ^ 4) = fun ρ : ℝ ↦ ρ ^ 5 := funext fun ρ ↦ by ring
  rw [hpow, integral_pow 5]
  field_simp [hr.ne']
  ring

private lemma ae_norm_le_diskMeasure_sqrt (P : ℝ) :
    ∀ᵐ z : ℂ ∂diskMeasure (Real.sqrt P), ‖z‖ ≤ Real.sqrt P :=
  ae_norm_le_diskMeasure (Real.sqrt P)

private lemma ae_norm_sq_le_diskMeasure_sqrt {P : ℝ} (hP : 0 < P) :
    ∀ᵐ z : ℂ ∂diskMeasure (Real.sqrt P), ‖z‖ ^ 2 ≤ P :=
  (ae_norm_le_diskMeasure_sqrt P).mono fun z hz ↦ by
    calc ‖z‖ ^ 2 ≤ (Real.sqrt P) ^ 2 := by nlinarith [norm_nonneg z]
      _ = P := Real.sq_sqrt hP.le

private lemma integral_norm_sq_diskMeasure_sqrt {P : ℝ} (hP : 0 < P) :
    ∫ z : ℂ, ‖z‖ ^ 2 ∂diskMeasure (Real.sqrt P) = P / 2 := by
  rw [integral_norm_sq_diskMeasure (Real.sqrt_pos.mpr hP), Real.sq_sqrt hP.le]

private lemma integral_centered_norm_sq_diskMeasure_sqrt {P : ℝ} (hP : 0 < P) :
    ∫ z : ℂ, (‖z‖ ^ 2 - P / 2) ∂diskMeasure (Real.sqrt P) = 0 := by
  have := isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr hP)
  have hint : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (diskMeasure (Real.sqrt P)) :=
    Integrable.mono' (integrable_const P) (by fun_prop)
      ((ae_norm_sq_le_diskMeasure_sqrt hP).mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)
  rw [integral_sub hint (integrable_const (P / 2)), integral_norm_sq_diskMeasure_sqrt hP,
    integral_const, probReal_univ, one_smul, sub_self]

private lemma integral_sq_centered_norm_sq_diskMeasure_sqrt {P : ℝ} (hP : 0 < P) :
    ∫ z : ℂ, (‖z‖ ^ 2 - P / 2) ^ 2 ∂diskMeasure (Real.sqrt P) = P ^ 2 / 12 := by
  have := isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr hP)
  have hle_P := ae_norm_sq_le_diskMeasure_sqrt hP
  have hint2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (diskMeasure (Real.sqrt P)) :=
    Integrable.mono' (integrable_const P) (by fun_prop)
      (hle_P.mono fun z hz ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)
  have hint4 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) (diskMeasure (Real.sqrt P)) :=
    Integrable.mono' (integrable_const (P ^ 2)) (by fun_prop)
      (hle_P.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        calc ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
          _ ≤ P ^ 2 := by nlinarith [sq_nonneg ‖z‖])
  have hexp : (fun z : ℂ ↦ (‖z‖ ^ 2 - P / 2) ^ 2) =
      fun z : ℂ ↦ ‖z‖ ^ 4 - P * ‖z‖ ^ 2 + P ^ 2 / 4 := funext fun z ↦ by ring
  rw [hexp,
    integral_add (f := fun z : ℂ ↦ ‖z‖ ^ 4 - P * ‖z‖ ^ 2) (g := fun _ : ℂ ↦ P ^ 2 / 4)
      (hint4.sub (hint2.const_mul P)) (integrable_const (P ^ 2 / 4)),
    integral_sub hint4 (hint2.const_mul P), integral_const_mul,
    integral_norm_pow_four_diskMeasure (Real.sqrt_pos.mpr hP),
    integral_norm_sq_diskMeasure_sqrt hP, integral_const, probReal_univ, one_smul]
  have hsq4 : (Real.sqrt P) ^ 4 = P ^ 2 := by
    calc (Real.sqrt P) ^ 4 = ((Real.sqrt P) ^ 2) ^ 2 := by ring
      _ = P ^ 2 := by rw [Real.sq_sqrt hP.le]
  rw [hsq4]
  ring

end DiskMoments

/-! ### Exact XPM Interference Variance under Independent Uniform Disk Inputs -/

section XPMVariance

/-- Joint independent uniform complex disk input measure across `K` WDM users and `n` symbols. -/
def wdmDiskInputMeasure {K : ℕ} (P : Fin K → ℝ) (n : ℕ) : Measure (Fin K → Fin n → ℂ) :=
  Measure.pi fun v : Fin K ↦ Measure.pi fun _ : Fin n ↦ diskMeasure (Real.sqrt (P v))

theorem wdmDiskInputMeasure_def {K : ℕ} (P : Fin K → ℝ) (n : ℕ) :
    wdmDiskInputMeasure P n =
      Measure.pi fun v : Fin K ↦ Measure.pi fun _ : Fin n ↦ diskMeasure (Real.sqrt (P v)) := by
  rfl

theorem isProbabilityMeasure_wdmDiskInputMeasure {K : ℕ} {P : Fin K → ℝ}
    (hP : ∀ v : Fin K, 0 < P v) (n : ℕ) :
    IsProbabilityMeasure (wdmDiskInputMeasure P n) := by
  have (v : Fin K) : IsProbabilityMeasure (diskMeasure (Real.sqrt (P v))) :=
    isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr (hP v))
  rw [wdmDiskInputMeasure_def]; infer_instance

/-- Centered inter-channel XPM distortion term
`j X_k[i] ∑_m ∑_{w ≠ k} c_{k,w}^m (|X_w[i-m]|^2 - P_w/2)` from `\eqref{eq:Kuserapprox}`. -/
def centeredXPMInterference {K n : ℕ} (P : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) : ℂ :=
  Complex.I * x k i * ((∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    ∑ w ∈ Finset.univ.erase k, c k w m * (‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 - P w / 2) : ℝ) : ℂ)

theorem centeredXPMInterference_def {K n : ℕ} (P : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (x : Fin K → Fin n → ℂ) (k : Fin K) (i : Fin n) :
    centeredXPMInterference P M c x k i =
      Complex.I * x k i * ((∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ w ∈ Finset.univ.erase k,
          c k w m * (‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 - P w / 2) : ℝ) : ℂ) := by rfl

/-- Exact second moment `(1 / 24) * P k * ∑_{w ≠ k} (∑_{m = -M}^M (c_{k,w}^m)^2) * P_w^2` of
`centeredXPMInterference` under independent uniform disk inputs. -/
def xpmInterferenceVariance {K : ℕ} (P : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : ℝ :=
  (1 / 24) * P k * ∑ w ∈ Finset.univ.erase k,
    (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2) * (P w) ^ 2

theorem xpmInterferenceVariance_def {K : ℕ} (P : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    xpmInterferenceVariance P M c k = (1 / 24) * P k * ∑ w ∈ Finset.univ.erase k,
      (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2) * (P w) ^ 2 := by rfl

/-- For nonnegative peak power `0 ≤ P k`, `xpmInterferenceVariance P M c k` is nonnegative. -/
theorem xpmInterferenceVariance_nonneg {K : ℕ} {P : Fin K → ℝ} {k : Fin K} (hPk : 0 ≤ P k)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    0 ≤ xpmInterferenceVariance P M c k := by
  rw [xpmInterferenceVariance_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦ ?_)
  exact mul_nonneg (Finset.sum_nonneg fun m _ ↦ sq_nonneg _) (sq_nonneg _)

private abbrev flatDiskMeasure {K : ℕ} (P : Fin K → ℝ) (n : ℕ) :
    Measure ((Σ _ : Fin K, Fin n) → ℂ) :=
  Measure.pi fun p : Σ _ : Fin K, Fin n ↦ diskMeasure (Real.sqrt (P p.1))

private lemma integrable_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ a, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma measurePreserving_piCurry_wdmDiskInputMeasure {K : ℕ} {P : Fin K → ℝ}
    (hP : ∀ v : Fin K, 0 < P v) (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.piCurry fun (_ : Fin K) (_ : Fin n) ↦ ℂ)
      (flatDiskMeasure P n) (wdmDiskInputMeasure P n) := by
  have (v : Fin K) : IsProbabilityMeasure (diskMeasure (Real.sqrt (P v))) :=
    isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr (hP v))
  have (v : Fin K) (_ : Fin n) : SigmaFinite (diskMeasure (Real.sqrt (P v))) :=
    inferInstance
  rw [wdmDiskInputMeasure_def]
  exact TauCeti.measurePreserving_piCurry
    (fun (v : Fin K) (_ : Fin n) ↦ diskMeasure (Real.sqrt (P v)))

private lemma integral_eval_flatDiskMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K n : ℕ} {P : Fin K → ℝ}
    (hP : ∀ v : Fin K, 0 < P v) (p : Σ _ : Fin K, Fin n) {f : ℂ → E}
    (hf : AEStronglyMeasurable f (diskMeasure (Real.sqrt (P p.1)))) :
    (∫ y : (Σ _ : Fin K, Fin n) → ℂ, f (y p) ∂flatDiskMeasure P n) =
      ∫ z : ℂ, f z ∂diskMeasure (Real.sqrt (P p.1)) := by
  have (q : Σ _ : Fin K, Fin n) : IsProbabilityMeasure (diskMeasure (Real.sqrt (P q.1))) :=
    isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr (hP q.1))
  have mp := measurePreserving_eval
    (fun q : Σ _ : Fin K, Fin n ↦ diskMeasure (Real.sqrt (P q.1))) p
  have hf' : AEStronglyMeasurable f ((flatDiskMeasure P n).map (Function.eval p)) := by
    rwa [mp.map_eq]
  rw [← integral_map (measurable_pi_apply p).aemeasurable hf', mp.map_eq]

private lemma ae_eval_norm_le_flatDiskMeasure {K n : ℕ} {P : Fin K → ℝ}
    (hP : ∀ v : Fin K, 0 < P v) (p : Σ _ : Fin K, Fin n) :
    ∀ᵐ y : (Σ _ : Fin K, Fin n) → ℂ ∂flatDiskMeasure P n, ‖y p‖ ≤ Real.sqrt (P p.1) := by
  have (q : Σ _ : Fin K, Fin n) : IsProbabilityMeasure (diskMeasure (Real.sqrt (P q.1))) :=
    isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr (hP q.1))
  have mp := measurePreserving_eval
    (fun q : Σ _ : Fin K, Fin n ↦ diskMeasure (Real.sqrt (P q.1))) p
  exact mp.quasiMeasurePreserving.ae (ae_norm_le_diskMeasure_sqrt (P p.1))

private lemma ae_eval_norm_sq_le_flatDiskMeasure {K n : ℕ} {P : Fin K → ℝ}
    (hP : ∀ v : Fin K, 0 < P v) (p : Σ _ : Fin K, Fin n) :
    ∀ᵐ y : (Σ _ : Fin K, Fin n) → ℂ ∂flatDiskMeasure P n, ‖y p‖ ^ 2 ≤ P p.1 := by
  have (q : Σ _ : Fin K, Fin n) : IsProbabilityMeasure (diskMeasure (Real.sqrt (P q.1))) :=
    isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr (hP q.1))
  have mp := measurePreserving_eval
    (fun q : Σ _ : Fin K, Fin n ↦ diskMeasure (Real.sqrt (P q.1))) p
  exact mp.quasiMeasurePreserving.ae (ae_norm_sq_le_diskMeasure_sqrt (hP p.1))

private lemma measurable_zeroPadWord_eval {n : ℕ} (t : ℤ) :
    Measurable (fun u : Fin n → ℂ ↦ zeroPadWord u t) := by
  rw [funext fun u ↦ zeroPadWord_def u t]
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Under independent uniform complex disk inputs `wdmDiskInputMeasure P n` (`∀ v, 0 < P v`),
the centered XPM interference `centeredXPMInterference P M c x k i` has expectation `0`. -/
theorem integral_centeredXPMInterference {K n : ℕ} {P : Fin K → ℝ}
    (hP : ∀ v : Fin K, 0 < P v) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (k : Fin K) (i : Fin n) :
    ∫ x : Fin K → Fin n → ℂ, centeredXPMInterference P M c x k i ∂wdmDiskInputMeasure P n = 0 := by
  have (v : Fin K) : IsProbabilityMeasure (diskMeasure (Real.sqrt (P v))) :=
    isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr (hP v))
  have hindep : iIndepFun (fun (v : Fin K) (x : Fin K → Fin n → ℂ) ↦ x v)
      (wdmDiskInputMeasure P n) := by
    rw [wdmDiskInputMeasure_def]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hterm : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ w ∈ Finset.univ.erase k,
      (∫ x : Fin K → Fin n → ℂ,
        x k i * ((‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 - P w / 2 : ℝ) : ℂ)
        ∂wdmDiskInputMeasure P n) = 0 := by
    intro m _ w hw
    have hkw : k ≠ w := (Finset.ne_of_mem_erase hw).symm
    have hm1_meas : Measurable (fun x : Fin K → Fin n → ℂ ↦ x k i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply k)
    have hm2_meas : Measurable (fun x : Fin K → Fin n → ℂ ↦
        ((‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 - P w / 2 : ℝ) : ℂ)) :=
      Complex.measurable_ofReal.comp
        ((((measurable_zeroPadWord_eval ((i : ℤ) - m)).comp
          (measurable_pi_apply w)).norm.pow_const 2).sub measurable_const)
    have hind_kw : IndepFun (fun x : Fin K → Fin n → ℂ ↦ x k i)
        (fun x : Fin K → Fin n → ℂ ↦
          ((‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 - P w / 2 : ℝ) : ℂ))
        (wdmDiskInputMeasure P n) :=
      (hindep.indepFun hkw).comp (measurable_pi_apply i)
        (Complex.measurable_ofReal.comp
          (((measurable_zeroPadWord_eval ((i : ℤ) - m)).norm.pow_const 2).sub measurable_const))
    rw [hind_kw.integral_fun_mul_eq_mul_integral hm1_meas.aestronglyMeasurable
      hm2_meas.aestronglyMeasurable]
    have hmean_k : (∫ x : Fin K → Fin n → ℂ, x k i ∂wdmDiskInputMeasure P n) = 0 := by
      have mp := measurePreserving_piCurry_wdmDiskInputMeasure hP n
      rw [← mp.integral_comp' (g := fun x : Fin K → Fin n → ℂ ↦ x k i)]
      change ∫ y : (Σ _ : Fin K, Fin n) → ℂ, (fun z : ℂ ↦ z) (y ⟨k, i⟩) ∂flatDiskMeasure P n = 0
      rw [integral_eval_flatDiskMeasure hP ⟨k, i⟩ (f := fun z : ℂ ↦ z)
        measurable_id.aestronglyMeasurable]
      exact integral_id_diskMeasure (Real.sqrt (P k))
    rw [hmean_k, zero_mul]
  have hdecomp : (fun x : Fin K → Fin n → ℂ ↦ centeredXPMInterference P M c x k i) =
      fun x : Fin K → Fin n → ℂ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ w ∈ Finset.univ.erase k, Complex.I * (c k w m : ℂ) *
          (x k i * ((‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 - P w / 2 : ℝ) : ℂ)) := by
    ext x
    rw [centeredXPMInterference_def, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Complex.ofReal_mul]
    ring
  have hint_term : ∀ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∀ w ∈ Finset.univ.erase k,
      Integrable (fun x : Fin K → Fin n → ℂ ↦ Complex.I * (c k w m : ℂ) *
        (x k i * ((‖zeroPadWord (x w) ((i : ℤ) - m)‖ ^ 2 - P w / 2 : ℝ) : ℂ)))
        (wdmDiskInputMeasure P n) := by
    intro m _ w _
    have mp := measurePreserving_piCurry_wdmDiskInputMeasure hP n
    rw [← mp.integrable_comp_emb (MeasurableEquiv.piCurry _).measurableEmbedding]
    refine Integrable.const_mul ?_ _
    have hw_bd : ∀ᵐ y ∂flatDiskMeasure P n,
        ∀ j : Fin n, ‖y ⟨w, j⟩‖ ≤ Real.sqrt (P w) :=
      ae_all_iff.mpr fun j ↦ ae_eval_norm_le_flatDiskMeasure hP ⟨w, j⟩
    have hbd : ∀ᵐ y ∂flatDiskMeasure P n,
        ‖y ⟨k, i⟩ * ((‖zeroPadWord (fun j ↦ y ⟨w, j⟩) ((i : ℤ) - m)‖ ^ 2 - P w / 2 : ℝ) : ℂ)‖ ≤
          Real.sqrt (P k) * (P w + P w / 2) := by
      filter_upwards [ae_eval_norm_le_flatDiskMeasure hP ⟨k, i⟩, hw_bd] with y hyk hyw
      have hzp : ‖zeroPadWord (fun j ↦ y ⟨w, j⟩) ((i : ℤ) - m)‖ ^ 2 ≤ P w := by
        refine norm_sq_zeroPadWord_le (hP w).le (fun j ↦ ?_) _
        have hj := hyw j
        calc ‖y ⟨w, j⟩‖ ^ 2 ≤ (Real.sqrt (P w)) ^ 2 := by
              nlinarith [hj, norm_nonneg (y ⟨w, j⟩)]
          _ = P w := Real.sq_sqrt (hP w).le
      have habs : |‖zeroPadWord (fun j ↦ y ⟨w, j⟩) ((i : ℤ) - m)‖ ^ 2 - P w / 2| ≤
          P w + P w / 2 := by
        rw [abs_le]
        constructor <;> linarith [sq_nonneg ‖zeroPadWord (fun j ↦ y ⟨w, j⟩) ((i : ℤ) - m)‖, hP w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hyk habs (abs_nonneg _) (Real.sqrt_nonneg _)
    have hm_word : Measurable (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦ fun j : Fin n ↦ y ⟨w, j⟩) :=
      measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (⟨w, j⟩ : Σ _ : Fin K, Fin n)
    have hm_zp : Measurable (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦
        zeroPadWord (fun j : Fin n ↦ y ⟨w, j⟩) ((i : ℤ) - m)) :=
      (measurable_zeroPadWord_eval ((i : ℤ) - m)).comp hm_word
    have hm_integrand : Measurable (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦
        y ⟨k, i⟩ * ((‖zeroPadWord (fun j : Fin n ↦ y ⟨w, j⟩) ((i : ℤ) - m)‖ ^ 2 -
          P w / 2 : ℝ) : ℂ)) :=
      (measurable_pi_apply (⟨k, i⟩ : Σ _ : Fin K, Fin n)).mul
        (Complex.measurable_ofReal.comp ((hm_zp.norm.pow_const 2).sub measurable_const))
    refine Integrable.mono' (integrable_const _) hm_integrand.aestronglyMeasurable hbd
  rw [hdecomp, integral_finset_sum' (Finset.Icc (-(M : ℤ)) (M : ℤ))
    (fun m hm ↦ integrable_finset_sum' (Finset.univ.erase k) fun w hw ↦ hint_term m hm w hw)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [integral_finset_sum' (Finset.univ.erase k) fun w hw ↦ hint_term m hm w hw]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  rw [integral_const_mul, hterm m hm w hw, mul_zero]

private lemma integral_flat_pair_eq {K n : ℕ} {P : Fin K → ℝ}
    (hP : ∀ v : Fin K, 0 < P v) {p₁ p₂ : Σ _ : Fin K, Fin n} (hne : p₁ ≠ p₂) :
    (∫ y : (Σ _ : Fin K, Fin n) → ℂ,
      ‖y p₁‖ ^ 2 * (‖y p₂‖ ^ 2 - P p₂.1 / 2) ^ 2 ∂flatDiskMeasure P n) =
      (1 / 24) * P p₁.1 * (P p₂.1) ^ 2 := by
  have (q : Σ _ : Fin K, Fin n) : IsProbabilityMeasure (diskMeasure (Real.sqrt (P q.1))) :=
    isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr (hP q.1))
  have hindep : iIndepFun (fun (q : Σ _ : Fin K, Fin n) (y : (Σ _ : Fin K, Fin n) → ℂ) ↦ y q)
      (flatDiskMeasure P n) := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hm1 : Measurable (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦ ‖y p₁‖ ^ 2) :=
    (measurable_pi_apply p₁).norm.pow_const 2
  have hm2 : Measurable (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦ (‖y p₂‖ ^ 2 - P p₂.1 / 2) ^ 2) :=
    (((measurable_pi_apply p₂).norm.pow_const 2).sub measurable_const).pow_const 2
  have hind12 : IndepFun (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦ ‖y p₁‖ ^ 2)
      (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦ (‖y p₂‖ ^ 2 - P p₂.1 / 2) ^ 2)
      (flatDiskMeasure P n) :=
    (hindep.indepFun hne).comp (measurable_norm.pow_const 2)
      (((measurable_norm.pow_const 2).sub measurable_const).pow_const 2)
  rw [hind12.integral_fun_mul_eq_mul_integral hm1.aestronglyMeasurable hm2.aestronglyMeasurable,
    integral_eval_flatDiskMeasure hP p₁ (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop),
    integral_eval_flatDiskMeasure hP p₂ (f := fun z : ℂ ↦ (‖z‖ ^ 2 - P p₂.1 / 2) ^ 2)
      (by fun_prop),
    integral_norm_sq_diskMeasure_sqrt (hP p₁.1),
    integral_sq_centered_norm_sq_diskMeasure_sqrt (hP p₂.1)]
  ring

private lemma integral_flat_triple_zero {K n : ℕ} {P : Fin K → ℝ}
    (hP : ∀ v : Fin K, 0 < P v) {p₁ p₂ p₃ : Σ _ : Fin K, Fin n}
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (∫ y : (Σ _ : Fin K, Fin n) → ℂ,
      ‖y p₁‖ ^ 2 * (‖y p₂‖ ^ 2 - P p₂.1 / 2) * (‖y p₃‖ ^ 2 - P p₃.1 / 2)
      ∂flatDiskMeasure P n) = 0 := by
  have (q : Σ _ : Fin K, Fin n) : IsProbabilityMeasure (diskMeasure (Real.sqrt (P q.1))) :=
    isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr (hP q.1))
  let Z : (Σ _ : Fin K, Fin n) → ((Σ _ : Fin K, Fin n) → ℂ) → ℝ := fun q y ↦
    if q = p₁ then ‖y p₁‖ ^ 2 else ‖y q‖ ^ 2 - P q.1 / 2
  have hZ_meas : ∀ q, Measurable (Z q) := fun q ↦ by
    dsimp only [Z]; split_ifs
    · exact (measurable_pi_apply p₁).norm.pow_const 2
    · exact ((measurable_pi_apply q).norm.pow_const 2).sub measurable_const
  have hind_Z : iIndepFun Z (flatDiskMeasure P n) := by
    have hcomp := (iIndepFun_pi (μ := fun q : Σ _ : Fin K, Fin n ↦ diskMeasure (Real.sqrt (P q.1)))
      fun _ ↦ aemeasurable_id).comp
      (fun q z ↦ if q = p₁ then ‖z‖ ^ 2 else ‖z‖ ^ 2 - P q.1 / 2)
      (fun q ↦ by split_ifs <;> fun_prop)
    have hfun : (fun i ↦ (fun z ↦ if i = p₁ then ‖z‖ ^ 2 else ‖z‖ ^ 2 - P i.1 / 2) ∘
        fun ω : (Σ _ : Fin K, Fin n) → ℂ ↦ id (ω i)) = Z := by
      funext q y; dsimp only [Z, Function.comp_apply, id_eq]; split_ifs with hq
      · subst hq; rfl
      · rfl
    rwa [hfun] at hcomp
  have hnotmem : p₃ ∉ ({p₁, p₂} : Finset (Σ _ : Fin K, Fin n)) := by
    simp [h13.symm, h23.symm]
  have hind_prod := hind_Z.indepFun_finsetProd_of_notMem hZ_meas hnotmem
  have hprod_eq : (∏ q ∈ ({p₁, p₂} : Finset (Σ _ : Fin K, Fin n)), Z q) =
      fun y ↦ ‖y p₁‖ ^ 2 * (‖y p₂‖ ^ 2 - P p₂.1 / 2) := by
    ext y
    rw [Finset.prod_pair h12]
    simp [Z, h12.symm]
  have hp3_eq : Z p₃ = fun y ↦ ‖y p₃‖ ^ 2 - P p₃.1 / 2 := by
    ext y; simp [Z, h13.symm]
  rw [hprod_eq, hp3_eq] at hind_prod
  have hm12 : Measurable (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦
      ‖y p₁‖ ^ 2 * (‖y p₂‖ ^ 2 - P p₂.1 / 2)) :=
    ((measurable_pi_apply p₁).norm.pow_const 2).mul
      (((measurable_pi_apply p₂).norm.pow_const 2).sub measurable_const)
  have hm3 : Measurable (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦ ‖y p₃‖ ^ 2 - P p₃.1 / 2) :=
    ((measurable_pi_apply p₃).norm.pow_const 2).sub measurable_const
  rw [hind_prod.integral_fun_mul_eq_mul_integral hm12.aestronglyMeasurable hm3.aestronglyMeasurable,
    integral_eval_flatDiskMeasure hP p₃ (f := fun z : ℂ ↦ ‖z‖ ^ 2 - P p₃.1 / 2) (by fun_prop),
    integral_centered_norm_sq_diskMeasure_sqrt (hP p₃.1), mul_zero]

/-- **Exact XPM interference variance under independent uniform disk inputs**: for strictly
positive peak powers `0 < P v` and interior symbol time `M ≤ i < n - M`, the second moment
`E[‖centeredXPMInterference P M c x k i‖^2]` equals `xpmInterferenceVariance P M c k`. -/
theorem integral_norm_sq_centeredXPMInterference {K n : ℕ} {P : Fin K → ℝ}
    (hP : ∀ v : Fin K, 0 < P v) (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ)
    (k : Fin K) {i : Fin n} (hlo : M ≤ i.1) (hhi : i.1 + M < n) :
    (∫ x : Fin K → Fin n → ℂ,
      ‖centeredXPMInterference P M c x k i‖ ^ 2 ∂wdmDiskInputMeasure P n) =
      xpmInterferenceVariance P M c k := by
  have (q : Σ _ : Fin K, Fin n) : IsProbabilityMeasure (diskMeasure (Real.sqrt (P q.1))) :=
    isProbabilityMeasure_diskMeasure (Real.sqrt_pos.mpr (hP q.1))
  let idx : ℤ → Fin n := fun m ↦
    if hm : -(M : ℤ) ≤ m ∧ m ≤ (M : ℤ) then ⟨((i : ℤ) - m).toNat, by omega⟩ else i
  have hzp_interior : ∀ (u : Fin n → ℂ) (m : ℤ), m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) →
      zeroPadWord u ((i : ℤ) - m) = u (idx m) := by
    intro u m hm
    rw [Finset.mem_Icc] at hm
    have hb : 0 ≤ (i : ℤ) - m ∧ (i : ℤ) - m < (n : ℤ) := by omega
    rw [zeroPadWord_def, dite_eq_left_of_eq_true (eq_true hb)]
    simp only [idx, hm, and_self, ↓reduceDIte]
  have hidx_inj : ∀ {m₁ m₂ : ℤ}, m₁ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) →
      m₂ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) → idx m₁ = idx m₂ → m₁ = m₂ := by
    intro m₁ m₂ hm₁ hm₂ heq
    rw [Finset.mem_Icc] at hm₁ hm₂
    have hval := congrArg Fin.val heq
    simp only [idx, hm₁, hm₂, and_self, ↓reduceDIte] at hval
    omega
  let A : Finset (Fin K × ℤ) := (Finset.univ.erase k) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let term : (Fin K × ℤ) → ((Σ _ : Fin K, Fin n) → ℂ) → ℝ := fun a y ↦
    c k a.1 a.2 * (‖y ⟨a.1, idx a.2⟩‖ ^ 2 - P a.1 / 2)
  have mp := measurePreserving_piCurry_wdmDiskInputMeasure hP n
  rw [← mp.integral_comp' (g := fun x : Fin K → Fin n → ℂ ↦
    ‖centeredXPMInterference P M c x k i‖ ^ 2)]
  have hrew : (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦
      ‖centeredXPMInterference P M c (MeasurableEquiv.piCurry (fun _ _ ↦ ℂ) y) k i‖ ^ 2) =
      fun y : (Σ _ : Fin K, Fin n) → ℂ ↦
        ∑ a ∈ A, ∑ b ∈ A, ‖y ⟨k, i⟩‖ ^ 2 * (term a y * term b y) := by
    ext y
    rw [centeredXPMInterference_def, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum_eq : (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ w ∈ Finset.univ.erase k,
        c k w m * (‖zeroPadWord (fun j ↦ y ⟨w, j⟩) ((i : ℤ) - m)‖ ^ 2 - P w / 2)) =
        ∑ a ∈ A, term a y := by
      rw [Finset.sum_comm, Finset.sum_product]
      refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [term, hzp_interior _ m hm]
    change ‖y ⟨k, i⟩‖ ^ 2 *
      (∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ∑ w ∈ Finset.univ.erase k,
        c k w m * (‖zeroPadWord (fun j ↦ y ⟨w, j⟩) ((i : ℤ) - m)‖ ^ 2 - P w / 2)) ^ 2 = _
    rw [hsum_eq, pow_two (∑ a ∈ A, term a y), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have hint_ab : ∀ a ∈ A, ∀ b ∈ A,
      Integrable (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦ ‖y ⟨k, i⟩‖ ^ 2 * (term a y * term b y))
        (flatDiskMeasure P n) := by
    intro a _ b _
    have hbd : ∀ᵐ y ∂flatDiskMeasure P n,
        ‖‖y ⟨k, i⟩‖ ^ 2 * (term a y * term b y)‖ ≤
          P k * ((|c k a.1 a.2| * (P a.1 + P a.1 / 2)) * (|c k b.1 b.2| * (P b.1 +
            P b.1 / 2))) := by
      filter_upwards [ae_eval_norm_sq_le_flatDiskMeasure hP ⟨k, i⟩,
        ae_eval_norm_sq_le_flatDiskMeasure hP ⟨a.1, idx a.2⟩,
        ae_eval_norm_sq_le_flatDiskMeasure hP ⟨b.1, idx b.2⟩] with y hyk hya hyb
      have hta : |term a y| ≤ |c k a.1 a.2| * (P a.1 + P a.1 / 2) := by
        dsimp only [term]
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith [sq_nonneg ‖y ⟨a.1, idx a.2⟩‖, hP a.1]
      have htb : |term b y| ≤ |c k b.1 b.2| * (P b.1 + P b.1 / 2) := by
        dsimp only [term]
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]; constructor <;> linarith [sq_nonneg ‖y ⟨b.1, idx b.2⟩‖, hP b.1]
      have hta_nn : 0 ≤ |c k a.1 a.2| * (P a.1 + P a.1 / 2) :=
        mul_nonneg (abs_nonneg _) (by linarith [hP a.1])
      have htab_le : |term a y| * |term b y| ≤
          (|c k a.1 a.2| * (P a.1 + P a.1 / 2)) * (|c k b.1 b.2| * (P b.1 + P b.1 / 2)) :=
        mul_le_mul hta htb (abs_nonneg _) hta_nn
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hyk htab_le (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hP k).le
    have hm_ab : Measurable (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦
        ‖y ⟨k, i⟩‖ ^ 2 * (term a y * term b y)) := by
      dsimp only [term]
      exact ((measurable_pi_apply (⟨k, i⟩ : Σ _ : Fin K, Fin n)).norm.pow_const 2).mul
        ((measurable_const.mul
          (((measurable_pi_apply (⟨a.1, idx a.2⟩ : Σ _ : Fin K, Fin n)).norm.pow_const 2).sub
            measurable_const)).mul
          (measurable_const.mul
            (((measurable_pi_apply (⟨b.1, idx b.2⟩ : Σ _ : Fin K, Fin n)).norm.pow_const 2).sub
              measurable_const)))
    exact Integrable.mono' (integrable_const _) hm_ab.aestronglyMeasurable hbd
  rw [hrew, integral_finset_sum' A
    (fun a ha ↦ integrable_finset_sum' A fun b hb ↦ hint_ab a ha b hb)]
  have hdiag : ∀ a ∈ A, (∫ y : (Σ _ : Fin K, Fin n) → ℂ,
      ‖y ⟨k, i⟩‖ ^ 2 * (term a y * term a y) ∂flatDiskMeasure P n) =
      (c k a.1 a.2) ^ 2 * ((1 / 24) * P k * (P a.1) ^ 2) := by
    intro a ha
    have hwa : a.1 ≠ k := Finset.ne_of_mem_erase (Finset.mem_product.mp ha).1
    have hp_ne : (⟨k, i⟩ : Σ _ : Fin K, Fin n) ≠ ⟨a.1, idx a.2⟩ := by
      intro h; exact hwa (congrArg Sigma.fst h).symm
    have hfn : (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦ ‖y ⟨k, i⟩‖ ^ 2 * (term a y * term a y)) =
        fun y ↦ (c k a.1 a.2) ^ 2 * (‖y ⟨k, i⟩‖ ^ 2 * (‖y ⟨a.1, idx a.2⟩‖ ^ 2 - P a.1 / 2) ^ 2) :=
      funext fun y ↦ by dsimp only [term]; ring
    rw [hfn, integral_const_mul, integral_flat_pair_eq hP hp_ne]
  have hoff : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
      (∫ y : (Σ _ : Fin K, Fin n) → ℂ,
        ‖y ⟨k, i⟩‖ ^ 2 * (term a y * term b y) ∂flatDiskMeasure P n) = 0 := by
    intro a ha b hb hab
    obtain ⟨hwa_mem, hma⟩ := Finset.mem_product.mp ha
    obtain ⟨hwb_mem, hmb⟩ := Finset.mem_product.mp hb
    have hwa : a.1 ≠ k := Finset.ne_of_mem_erase hwa_mem
    have hwb : b.1 ≠ k := Finset.ne_of_mem_erase hwb_mem
    have h12 : (⟨k, i⟩ : Σ _ : Fin K, Fin n) ≠ ⟨a.1, idx a.2⟩ := fun h ↦
      hwa (congrArg Sigma.fst h).symm
    have h13 : (⟨k, i⟩ : Σ _ : Fin K, Fin n) ≠ ⟨b.1, idx b.2⟩ := fun h ↦
      hwb (congrArg Sigma.fst h).symm
    have h23 : (⟨a.1, idx a.2⟩ : Σ _ : Fin K, Fin n) ≠ ⟨b.1, idx b.2⟩ := by
      intro h
      have hw_eq : a.1 = b.1 := congrArg Sigma.fst h
      have hidx_eq : idx a.2 = idx b.2 := by
        cases a with | mk wa ma => cases b with | mk wb mb =>
        simp only at hw_eq
        subst hw_eq
        exact Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
      exact hab (Prod.ext hw_eq (hidx_inj hma hmb hidx_eq))
    have hfn : (fun y : (Σ _ : Fin K, Fin n) → ℂ ↦ ‖y ⟨k, i⟩‖ ^ 2 * (term a y * term b y)) =
        fun y ↦ (c k a.1 a.2 * c k b.1 b.2) *
          (‖y ⟨k, i⟩‖ ^ 2 * (‖y ⟨a.1, idx a.2⟩‖ ^ 2 - P a.1 / 2) *
            (‖y ⟨b.1, idx b.2⟩‖ ^ 2 - P b.1 / 2)) :=
      funext fun y ↦ by dsimp only [term]; ring
    rw [hfn, integral_const_mul, integral_flat_triple_zero hP h12 h13 h23, mul_zero]
  have hsum_collapse : (∑ a ∈ A, ∫ y : (Σ _ : Fin K, Fin n) → ℂ,
      ∑ b ∈ A, ‖y ⟨k, i⟩‖ ^ 2 * (term a y * term b y) ∂flatDiskMeasure P n) =
      ∑ a ∈ A, (c k a.1 a.2) ^ 2 * ((1 / 24) * P k * (P a.1) ^ 2) := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [integral_finset_sum' A fun b hb ↦ hint_ab a ha b hb,
      Finset.sum_eq_single a (fun b hb hba ↦ hoff a ha b hb hba.symm)
        (fun hna ↦ False.elim (hna ha)), hdiag a ha]
  rw [hsum_collapse, xpmInterferenceVariance_def, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul]
  ring

end XPMVariance

/-! ### Model-Derived Treating-Interference-as-Noise (TIN) Rate and Asymptotics -/

section ModelDerivedTIN

/-- Model-derived Gaussian-approximation treating-interference-as-noise (TIN) rate expression
obtained by treating `centeredXPMInterference` as independent complex Gaussian noise of variance
`xpmInterferenceVariance P M c k` in the 2D-EPI uniform-disk formula
`log₂(1 + P_k / ((2σ_k² + σ_XPM²) e))`. -/
def wdmDiskTINRate {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + P k / ((2 * (σ k) ^ 2 + xpmInterferenceVariance P M c k) * Real.exp 1))

theorem wdmDiskTINRate_def {K : ℕ} (P σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    wdmDiskTINRate P σ M c k =
      Real.logb 2 (1 + P k / ((2 * (σ k) ^ 2 + xpmInterferenceVariance P M c k) * Real.exp 1)) :=
  by rfl

/-- For nonnegative peak power `0 ≤ P k`, `wdmDiskTINRate P σ M c k` is nonnegative. -/
theorem wdmDiskTINRate_nonneg {K : ℕ} {P : Fin K → ℝ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hPk : 0 ≤ P k) :
    0 ≤ wdmDiskTINRate P σ M c k := by
  rw [wdmDiskTINRate_def]
  refine Real.logb_nonneg one_lt_two ?_
  have hvar : 0 ≤ xpmInterferenceVariance P M c k := xpmInterferenceVariance_nonneg hPk M c
  have hden : 0 ≤ (2 * (σ k) ^ 2 + xpmInterferenceVariance P M c k) * Real.exp 1 := by positivity
  have hfrac : 0 ≤ P k / ((2 * (σ k) ^ 2 + xpmInterferenceVariance P M c k) * Real.exp 1) :=
    div_nonneg hPk hden
  linarith

/-- **Universal dominance of Theorem 1 lower bound over model-derived TIN**: for all nonnegative
peak powers `0 ≤ P w` and positive noise `0 < σ k`, `wdmDiskTINRate P σ M c k` never exceeds
`wdmCapacityLowerBound P σ M c k`. -/
theorem wdmDiskTINRate_le_wdmCapacityLowerBound {K : ℕ} {P σ : Fin K → ℝ}
    (hP : ∀ w : Fin K, 0 ≤ P w) {k : Fin K} (hσk : 0 < σ k)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) :
    wdmDiskTINRate P σ M c k ≤ wdmCapacityLowerBound P σ M c k := by
  rw [wdmDiskTINRate_def, wdmCapacityLowerBound_def]
  have hbase : 0 < 2 * (σ k) ^ 2 * Real.exp 1 := by positivity
  have hvar : 0 ≤ xpmInterferenceVariance P M c k := xpmInterferenceVariance_nonneg (hP k) M c
  have hden_ge : 2 * (σ k) ^ 2 * Real.exp 1 ≤
      (2 * (σ k) ^ 2 + xpmInterferenceVariance P M c k) * Real.exp 1 := by
    nlinarith [Real.exp_pos 1]
  have hdiv : P k / ((2 * (σ k) ^ 2 + xpmInterferenceVariance P M c k) * Real.exp 1) ≤
      P k / (2 * (σ k) ^ 2 * Real.exp 1) :=
    div_le_div_of_nonneg_left (hP k) hbase hden_ge
  have hmul : P k / (2 * (σ k) ^ 2 * Real.exp 1) ≤
      P k / (2 * (σ k) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P M c k) ^ 2) := by
    have h1 : 1 ≤ 1 + (maxXPMPhaseSum P M c k) ^ 2 := by
      linarith [sq_nonneg (maxXPMPhaseSum P M c k)]
    calc P k / (2 * (σ k) ^ 2 * Real.exp 1)
      _ = P k / (2 * (σ k) ^ 2 * Real.exp 1) * 1 := (mul_one _).symm
      _ ≤ P k / (2 * (σ k) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P M c k) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (div_nonneg (hP k) hbase.le)
  have hpos :
      0 < 1 + P k / ((2 * (σ k) ^ 2 + xpmInterferenceVariance P M c k) * Real.exp 1) := by
    have : 0 ≤ P k / ((2 * (σ k) ^ 2 + xpmInterferenceVariance P M c k) * Real.exp 1) :=
      div_nonneg (hP k) (by linarith)
    linarith
  exact Real.logb_le_logb_of_le one_lt_two hpos (by linarith)

/-- **High-power roll-off of model-derived TIN (`P → +∞`)**: when `0 < σ k` and at least one
inter-channel XPM coupling coefficient `c k w m` (`w ≠ k`, `m ∈ [-M, M]`) is nonzero,
`wdmDiskTINRate (fun _ ↦ P) σ M c k → 0` as `P → +∞`. -/
theorem wdmDiskTINRate_equalPower_tendsto_zero {K : ℕ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hσk : 0 < σ k)
    (hc_nz : ∃ w ≠ k, ∃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≠ 0) :
    Filter.Tendsto (fun P : ℝ ↦ wdmDiskTINRate (fun _ : Fin K ↦ P) σ M c k)
      Filter.atTop (nhds 0) := by
  let κ : ℝ := (1 / 24) * ∑ w ∈ Finset.univ.erase k,
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2
  have hκ_pos : 0 < κ := by
    obtain ⟨w₀, hw₀k, m₀, hm₀, hc₀⟩ := hc_nz
    have hinner : 0 < ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w₀ m) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨m₀, hm₀, sq_pos_of_ne_zero hc₀⟩
    have houter : 0 < ∑ w ∈ Finset.univ.erase k,
        ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        ⟨w₀, Finset.mem_erase.mpr ⟨hw₀k, Finset.mem_univ w₀⟩, hinner⟩
    dsimp only [κ]
    positivity
  have hvar_eq : ∀ P : ℝ, xpmInterferenceVariance (fun _ : Fin K ↦ P) M c k = κ * P ^ 3 := by
    intro P
    rw [xpmInterferenceVariance_def, ← Finset.sum_mul]
    dsimp only [κ]
    ring
  have hsnr_tendsto : Filter.Tendsto
      (fun P : ℝ ↦
        P / ((2 * (σ k) ^ 2 + xpmInterferenceVariance (fun _ : Fin K ↦ P) M c k) * Real.exp 1))
      Filter.atTop (nhds 0) := by
    simp_rw [hvar_eq]
    have hbase : Filter.Tendsto (fun P : ℝ ↦ (1 / (κ * Real.exp 1)) * (P⁻¹) ^ 2)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 1 / (κ * Real.exp 1))).mul
        (tendsto_inv_atTop_zero.pow 2)
    refine squeeze_zero' ?_ ?_ hbase
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
      exact div_nonneg hP.le (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with P hP
      have hden_ge : κ * Real.exp 1 * P ^ 3 ≤ (2 * (σ k) ^ 2 + κ * P ^ 3) * Real.exp 1 := by
        nlinarith [Real.exp_pos 1, sq_nonneg (σ k)]
      calc P / ((2 * (σ k) ^ 2 + κ * P ^ 3) * Real.exp 1)
        _ ≤ P / (κ * Real.exp 1 * P ^ 3) := div_le_div_of_nonneg_left hP.le (by positivity) hden_ge
        _ = (1 / (κ * Real.exp 1)) * (P⁻¹) ^ 2 := by
            have hP_ne : P ≠ 0 := hP.ne'
            have hκe_ne : κ * Real.exp 1 ≠ 0 := by positivity
            field_simp [hP_ne, hκe_ne]
  have hlog : Filter.Tendsto
      (fun P : ℝ ↦ Real.logb 2
        (1 + P / ((2 * (σ k) ^ 2 + xpmInterferenceVariance (fun _ : Fin K ↦ P) M c k) *
          Real.exp 1)))
      Filter.atTop (nhds (Real.logb 2 (1 + 0))) :=
    ((continuous_const.add continuous_id).continuousAt.tendsto.comp hsnr_tendsto).logb
      (by norm_num)
  simpa only [wdmDiskTINRate_def, add_zero, Real.logb_one] using hlog

/-- **Section 3 high-power outperformance**: when `0 < σ k` and at least one
inter-channel XPM coupling coefficient `c k w m` (`w ≠ k`, `m ∈ [-M, M]`) is nonzero,
`wdmCapacityLowerBound` strictly exceeds `wdmDiskTINRate` for all sufficiently large equal peak
powers `P`. -/
theorem eventually_wdmDiskTINRate_lt_wdmCapacityLowerBound {K : ℕ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hσk : 0 < σ k)
    (hc_nz : ∃ w ≠ k, ∃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≠ 0) :
    ∀ᶠ P : ℝ in Filter.atTop,
      wdmDiskTINRate (fun _ : Fin K ↦ P) σ M c k <
        wdmCapacityLowerBound (fun _ : Fin K ↦ P) σ M c k := by
  have htin :=
    (wdmDiskTINRate_equalPower_tendsto_zero σ M c hσk hc_nz).eventually
      (eventually_lt_nhds zero_lt_one)
  have hlow := (wdmCapacityLowerBound_equalPower_tendsto_atTop σ M c hσk).eventually
    (eventually_gt_atTop (1 : ℝ))
  filter_upwards [htin, hlow] with P h1 h2
  linarith

/-- Consequently, `singleUserCapacity` strictly exceeds `wdmDiskTINRate` for all sufficiently large
equal peak power `P`. -/
theorem eventually_wdmDiskTINRate_lt_singleUserCapacity {K : ℕ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hσk : 0 < σ k)
    (hc_nz : ∃ w ≠ k, ∃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≠ 0) :
    ∀ᶠ P : ℝ in Filter.atTop,
      wdmDiskTINRate (fun _ : Fin K ↦ P) σ M c k <
        singleUserCapacity (fun _ : Fin K ↦ P) σ M c k := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_wdmDiskTINRate_lt_wdmCapacityLowerBound σ M c hσk hc_nz] with P hP hlt
  exact hlt.trans_le
    (wdmCapacityLowerBound_le_singleUserCapacity_of_pos_sigma (fun _ ↦ hP.le) hσk M c)

/-- **Low-power vanishing of model-derived TIN (`P → 0⁺`)**: as `P → 0⁺`,
`wdmDiskTINRate (fun _ ↦ P) σ M c k → 0`. -/
theorem wdmDiskTINRate_equalPower_tendsto_zero_right {K : ℕ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hσk : 0 < σ k) :
    Filter.Tendsto (fun P : ℝ ↦ wdmDiskTINRate (fun _ : Fin K ↦ P) σ M c k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hden_cont : Continuous
      (fun P : ℝ ↦
        (2 * (σ k) ^ 2 + xpmInterferenceVariance (fun _ ↦ P) M c k) * Real.exp 1) := by
    simp_rw [xpmInterferenceVariance_def]
    fun_prop
  have hden_lim : Filter.Tendsto
      (fun P : ℝ ↦ (2 * (σ k) ^ 2 + xpmInterferenceVariance (fun _ ↦ P) M c k) * Real.exp 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (σ k) ^ 2 * Real.exp 1)) := by
    have h0 : xpmInterferenceVariance (fun _ : Fin K ↦ (0 : ℝ)) M c k = 0 := by
      simp [xpmInterferenceVariance_def]
    simpa [h0] using (hden_cont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hfrac_lim : Filter.Tendsto
      (fun P : ℝ ↦
        P / ((2 * (σ k) ^ 2 + xpmInterferenceVariance (fun _ ↦ P) M c k) * Real.exp 1))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / (2 * (σ k) ^ 2 * Real.exp 1))) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div hden_lim (by positivity)
  have hlog : Filter.Tendsto
      (fun P : ℝ ↦ Real.logb 2
        (1 + P / ((2 * (σ k) ^ 2 + xpmInterferenceVariance (fun _ ↦ P) M c k) * Real.exp 1)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.logb 2 (1 + 0 / (2 * (σ k) ^ 2 * Real.exp 1)))) :=
    ((continuous_const.add continuous_id).continuousAt.tendsto.comp hfrac_lim).logb
      (by norm_num)
  simpa only [wdmDiskTINRate_def, zero_div, add_zero, Real.logb_one] using hlog

/-- **Low-power asymptotic coincidence (`P → 0⁺`)**: the gap between `wdmCapacityLowerBound` and
`wdmDiskTINRate` vanishes as `P → 0⁺`. -/
theorem tendsto_wdmCapacityLowerBound_sub_wdmDiskTINRate_zero_right {K : ℕ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hσk : 0 < σ k) :
    Filter.Tendsto
      (fun P : ℝ ↦
        wdmCapacityLowerBound (fun _ : Fin K ↦ P) σ M c k -
          wdmDiskTINRate (fun _ : Fin K ↦ P) σ M c k)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  simpa using (wdmCapacityLowerBound_equalPower_tendsto_zero_right σ M c k).sub
    (wdmDiskTINRate_equalPower_tendsto_zero_right σ M c hσk)

/-- Unique equal-power peak `P^*` maximizing the model-derived treating-interference-as-noise (TIN)
rate `wdmDiskTINRate (fun _ ↦ P) σ M c k` over `P > 0`. -/
def wdmDiskTINPeakPower {K : ℕ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) : ℝ :=
  ((σ k) ^ 2 /
    ((1 / 24) * ∑ w ∈ Finset.univ.erase k,
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2)) ^ ((1 : ℝ) / 3)

theorem wdmDiskTINPeakPower_def {K : ℕ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) :
    wdmDiskTINPeakPower σ M c k =
      ((σ k) ^ 2 /
        ((1 / 24) * ∑ w ∈ Finset.univ.erase k,
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2)) ^ ((1 : ℝ) / 3) := by rfl

private lemma xpmEqualPowerCoeff_pos {K : ℕ} (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K}
    (hc_nz : ∃ w ≠ k, ∃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≠ 0) :
    0 < (1 / 24 : ℝ) * ∑ w ∈ Finset.univ.erase k,
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2 := by
  obtain ⟨w₀, hw₀k, m₀, hm₀, hc₀⟩ := hc_nz
  have hinner : 0 < ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w₀ m) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨m₀, hm₀, sq_pos_of_ne_zero hc₀⟩
  have houter : 0 < ∑ w ∈ Finset.univ.erase k,
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      ⟨w₀, Finset.mem_erase.mpr ⟨hw₀k, Finset.mem_univ w₀⟩, hinner⟩
  positivity

private lemma wdmDiskTINPeakPower_cube {K : ℕ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K}
    (hc_nz : ∃ w ≠ k, ∃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≠ 0) :
    2 * ((1 / 24 : ℝ) * ∑ w ∈ Finset.univ.erase k,
      ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2) *
      (wdmDiskTINPeakPower σ M c k) ^ 3 = 2 * (σ k) ^ 2 := by
  set κ : ℝ := (1 / 24 : ℝ) * ∑ w ∈ Finset.univ.erase k,
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2
  have hκ : 0 < κ := xpmEqualPowerCoeff_pos M c hc_nz
  have hbase_nn : 0 ≤ (σ k) ^ 2 / κ := by positivity
  have hcube : (wdmDiskTINPeakPower σ M c k) ^ 3 = (σ k) ^ 2 / κ := by
    rw [wdmDiskTINPeakPower_def, ← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    norm_num
  rw [hcube]
  calc 2 * κ * ((σ k) ^ 2 / κ)
    _ = 2 * (σ k) ^ 2 * (κ / κ) := by ring
    _ = 2 * (σ k) ^ 2 := by rw [div_self hκ.ne', mul_one]

private lemma wdmDiskTINRate_equalPower_eq {K : ℕ} (σ : Fin K → ℝ) (M : ℕ)
    (c : Fin K → Fin K → ℤ → ℝ) (k : Fin K) (P : ℝ) :
    wdmDiskTINRate (fun _ : Fin K ↦ P) σ M c k =
      Real.logb 2 (1 + P / ((2 * (σ k) ^ 2 +
        ((1 / 24 : ℝ) * ∑ w ∈ Finset.univ.erase k,
          ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2) * P ^ 3) * Real.exp 1)) := by
  rw [wdmDiskTINRate_def, xpmInterferenceVariance_def, ← Finset.sum_mul]
  congr 4
  ring

/-- **Rising branch of model-derived TIN (`0 < P ≤ P^*`)**: when `0 < σ k` and at least one
inter-channel XPM coupling coefficient `c k w m` (`w ≠ k`, `m ∈ [-M, M]`) is nonzero,
`wdmDiskTINRate (fun _ ↦ P) σ M c k` is strictly increasing on `(0, wdmDiskTINPeakPower σ M c
k]`. -/
theorem wdmDiskTINRate_strictMonoOn_Ioc {K : ℕ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hσk : 0 < σ k)
    (hc_nz : ∃ w ≠ k, ∃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≠ 0) :
    StrictMonoOn (fun P : ℝ ↦ wdmDiskTINRate (fun _ : Fin K ↦ P) σ M c k)
      (Set.Ioc 0 (wdmDiskTINPeakPower σ M c k)) := by
  intro P₁ hP₁ P₂ hP₂ h12
  rcases hP₁ with ⟨hP₁_pos, _⟩
  rcases hP₂ with ⟨hP₂_pos, hP₂_le⟩
  set Pstar : ℝ := wdmDiskTINPeakPower σ M c k
  have hP₁_lt : P₁ < Pstar := lt_of_lt_of_le h12 hP₂_le
  set N₀ : ℝ := 2 * (σ k) ^ 2
  set κ : ℝ := (1 / 24 : ℝ) * ∑ w ∈ Finset.univ.erase k,
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2
  have hN₀ : 0 < N₀ := by positivity
  have hκ : 0 < κ := xpmEqualPowerCoeff_pos M c hc_nz
  have hpeak : 2 * κ * Pstar ^ 3 = N₀ := wdmDiskTINPeakPower_cube σ M c hc_nz
  have hPstar_pos : 0 < Pstar := by
    dsimp only [Pstar]
    rw [wdmDiskTINPeakPower_def]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hden₁ : 0 < N₀ + κ * P₁ ^ 3 := by positivity
  have hden₂ : 0 < N₀ + κ * P₂ ^ 3 := by positivity
  have hprod : P₁ * P₂ < Pstar ^ 2 := by
    rcases eq_or_lt_of_le hP₂_le with rfl | hP₂_lt
    · calc P₁ * Pstar < Pstar * Pstar := mul_lt_mul_of_pos_right hP₁_lt hPstar_pos
        _ = Pstar ^ 2 := by ring
    · calc P₁ * P₂ < Pstar * Pstar := mul_lt_mul'' hP₁_lt hP₂_lt hP₁_pos.le hP₂_pos.le
        _ = Pstar ^ 2 := by ring
  have hsum : P₁ + P₂ < 2 * Pstar := by linarith
  have hcubic : P₁ * P₂ * (P₁ + P₂) < 2 * Pstar ^ 3 := by
    calc P₁ * P₂ * (P₁ + P₂)
      _ < Pstar ^ 2 * (2 * Pstar) :=
          mul_lt_mul'' hprod hsum (by positivity) (by positivity)
      _ = 2 * Pstar ^ 3 := by ring
  have hnum_diff : 0 < (P₂ - P₁) * (N₀ - κ * (P₁ * P₂ * (P₁ + P₂))) := by
    have h1 : 0 < P₂ - P₁ := sub_pos.mpr h12
    have h2 : κ * (P₁ * P₂ * (P₁ + P₂)) < N₀ := by
      calc κ * (P₁ * P₂ * (P₁ + P₂))
        _ < κ * (2 * Pstar ^ 3) := mul_lt_mul_of_pos_left hcubic hκ
        _ = 2 * κ * Pstar ^ 3 := by ring
        _ = N₀ := hpeak
    exact mul_pos h1 (sub_pos.mpr h2)
  have hcross : P₁ * (N₀ + κ * P₂ ^ 3) < P₂ * (N₀ + κ * P₁ ^ 3) := by
    linarith [show P₂ * (N₀ + κ * P₁ ^ 3) - P₁ * (N₀ + κ * P₂ ^ 3) =
      (P₂ - P₁) * (N₀ - κ * (P₁ * P₂ * (P₁ + P₂))) by ring]
  have hsnr_lt : P₁ / (N₀ + κ * P₁ ^ 3) < P₂ / (N₀ + κ * P₂ ^ 3) :=
    (div_lt_div_iff₀ hden₁ hden₂).mpr hcross
  have hsnr_lt_e : P₁ / ((N₀ + κ * P₁ ^ 3) * Real.exp 1) <
      P₂ / ((N₀ + κ * P₂ ^ 3) * Real.exp 1) := by
    rw [← div_div, ← div_div]
    exact div_lt_div_of_pos_right hsnr_lt (Real.exp_pos 1)
  dsimp only
  rw [wdmDiskTINRate_equalPower_eq, wdmDiskTINRate_equalPower_eq]
  refine Real.logb_lt_logb one_lt_two ?_ (by linarith)
  have : 0 < P₁ / ((N₀ + κ * P₁ ^ 3) * Real.exp 1) := by positivity
  linarith

/-- **Roll-off branch of model-derived TIN (`P ≥ P^*`)**: when `0 < σ k` and at least one
inter-channel XPM coupling coefficient `c k w m` (`w ≠ k`, `m ∈ [-M, M]`) is nonzero,
`wdmDiskTINRate (fun _ ↦ P) σ M c k` is strictly decreasing on `[wdmDiskTINPeakPower σ M c k,
+∞)`. -/
theorem wdmDiskTINRate_strictAntiOn_Ici {K : ℕ} (σ : Fin K → ℝ)
    (M : ℕ) (c : Fin K → Fin K → ℤ → ℝ) {k : Fin K} (hσk : 0 < σ k)
    (hc_nz : ∃ w ≠ k, ∃ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k w m ≠ 0) :
    StrictAntiOn (fun P : ℝ ↦ wdmDiskTINRate (fun _ : Fin K ↦ P) σ M c k)
      (Set.Ici (wdmDiskTINPeakPower σ M c k)) := by
  intro P₁ hP₁ P₂ hP₂ h12
  set Pstar : ℝ := wdmDiskTINPeakPower σ M c k
  have hPstar_le₁ : Pstar ≤ P₁ := hP₁
  set N₀ : ℝ := 2 * (σ k) ^ 2
  set κ : ℝ := (1 / 24 : ℝ) * ∑ w ∈ Finset.univ.erase k,
    ∑ m ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (c k w m) ^ 2
  have hN₀ : 0 < N₀ := by positivity
  have hκ : 0 < κ := xpmEqualPowerCoeff_pos M c hc_nz
  have hpeak : 2 * κ * Pstar ^ 3 = N₀ := wdmDiskTINPeakPower_cube σ M c hc_nz
  have hPstar_pos : 0 < Pstar := by
    dsimp only [Pstar]
    rw [wdmDiskTINPeakPower_def]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hP₁_pos : 0 < P₁ := lt_of_lt_of_le hPstar_pos hPstar_le₁
  have hP₂_pos : 0 < P₂ := lt_trans hP₁_pos h12
  have hden₁ : 0 < N₀ + κ * P₁ ^ 3 := by positivity
  have hden₂ : 0 < N₀ + κ * P₂ ^ 3 := by positivity
  have hprod : Pstar ^ 2 < P₁ * P₂ := by
    rcases eq_or_lt_of_le hPstar_le₁ with rfl | hPstar_lt₁
    · calc Pstar ^ 2 = Pstar * Pstar := by ring
        _ < Pstar * P₂ := mul_lt_mul_of_pos_left h12 hPstar_pos
    · calc Pstar ^ 2 = Pstar * Pstar := by ring
        _ < P₁ * P₂ :=
            mul_lt_mul'' hPstar_lt₁ (hPstar_lt₁.trans h12) hPstar_pos.le hPstar_pos.le
  have hsum : 2 * Pstar < P₁ + P₂ := by linarith
  have hcubic : 2 * Pstar ^ 3 < P₁ * P₂ * (P₁ + P₂) := by
    calc 2 * Pstar ^ 3 = Pstar ^ 2 * (2 * Pstar) := by ring
      _ < P₁ * P₂ * (P₁ + P₂) := mul_lt_mul'' hprod hsum (by positivity) (by positivity)
  have hnum_diff : (P₂ - P₁) * (N₀ - κ * (P₁ * P₂ * (P₁ + P₂))) < 0 := by
    have h1 : 0 < P₂ - P₁ := sub_pos.mpr h12
    have h2 : N₀ < κ * (P₁ * P₂ * (P₁ + P₂)) := by
      calc N₀ = 2 * κ * Pstar ^ 3 := hpeak.symm
        _ = κ * (2 * Pstar ^ 3) := by ring
        _ < κ * (P₁ * P₂ * (P₁ + P₂)) := mul_lt_mul_of_pos_left hcubic hκ
    exact mul_neg_of_pos_of_neg h1 (sub_neg.mpr h2)
  have hcross : P₂ * (N₀ + κ * P₁ ^ 3) < P₁ * (N₀ + κ * P₂ ^ 3) := by
    linarith [show P₂ * (N₀ + κ * P₁ ^ 3) - P₁ * (N₀ + κ * P₂ ^ 3) =
      (P₂ - P₁) * (N₀ - κ * (P₁ * P₂ * (P₁ + P₂))) by ring]
  have hsnr_lt : P₂ / (N₀ + κ * P₂ ^ 3) < P₁ / (N₀ + κ * P₁ ^ 3) :=
    (div_lt_div_iff₀ hden₂ hden₁).mpr hcross
  have hsnr_lt_e : P₂ / ((N₀ + κ * P₂ ^ 3) * Real.exp 1) <
      P₁ / ((N₀ + κ * P₁ ^ 3) * Real.exp 1) := by
    rw [← div_div, ← div_div]
    exact div_lt_div_of_pos_right hsnr_lt (Real.exp_pos 1)
  dsimp only
  rw [wdmDiskTINRate_equalPower_eq, wdmDiskTINRate_equalPower_eq]
  refine Real.logb_lt_logb one_lt_two ?_ (by linarith)
  have : 0 < P₂ / ((N₀ + κ * P₂ ^ 3) * Real.exp 1) := by positivity
  linarith

end ModelDerivedTIN

/-! ### Non-Degenerate Physical 3-User, Memory-5 Fiber Witness -/

section PhysicalWitness

/-- **Non-degenerate physical `3`-user, memory-`5` SSMF witness**:
constructs a `3`-user, memory-`5` standard single-mode fiber link (`L = 250` km, `γ = 6 / 5`
`W⁻¹ km⁻¹`, `α = 1 / 20` `km⁻¹`, `T = 1`) verifying jointly that `0 < xpmInterferenceVariance`,
`0 < wdmDiskTINRate`, `wdmDiskTINRate < wdmCapacityLowerBound`, and
`wdmCapacityLowerBound ≤ singleUserCapacity ≤ wdmCapacityUpperBound`. -/
theorem exists_threeUser_ssmf_tin_comparison_witness :
    ∃ (P σ : Fin 3 → ℝ) (γ L α T : ℝ) (g : Fin 3 → ℝ → ℝ → ℂ),
      (∀ w : Fin 3, 0 < P w) ∧ (∀ v : Fin 3, 0 < σ v) ∧
      0 < γ ∧ 0 < L ∧ 0 < α ∧ 0 < T ∧
      0 < xpmInterferenceVariance P 5 (xpmCouplingFromFiber γ L α T g) 0 ∧
      0 < wdmDiskTINRate P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ∧
      wdmDiskTINRate P σ 5 (xpmCouplingFromFiber γ L α T g) 0 <
        wdmCapacityLowerBound P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ∧
      wdmCapacityLowerBound P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ≤
        singleUserCapacity P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ∧
      singleUserCapacity P σ 5 (xpmCouplingFromFiber γ L α T g) 0 ≤
        wdmCapacityUpperBound P σ 5 (xpmCouplingFromFiber γ L α T g) 0 := by
  let P : Fin 3 → ℝ := fun _ ↦ 2
  let σ : Fin 3 → ℝ := fun _ ↦ 1
  let γ : ℝ := 6 / 5
  let L : ℝ := 250
  let α : ℝ := 1 / 20
  let T : ℝ := 1
  let g : Fin 3 → ℝ → ℝ → ℂ := fun w _ τ ↦
    if τ ∈ Set.Icc (0 : ℝ) 1 then ((1 / (1 + (w.1 : ℝ)) : ℝ) : ℂ) else 0
  let c := xpmCouplingFromFiber γ L α T g
  have hP_pos : ∀ w : Fin 3, 0 < P w := fun _ ↦ by norm_num [P]
  have hP_nn : ∀ w : Fin 3, 0 ≤ P w := fun w ↦ (hP_pos w).le
  have hσ_pos : ∀ v : Fin 3, 0 < σ v := fun _ ↦ by norm_num [σ]
  have hc010 : 0 < c 0 1 0 := by
    dsimp only [c]
    rw [xpmCouplingFromFiber_def, perturbativeCoeff_diag_eq_ofReal, Complex.ofReal_re]
    have hτ : ∀ z : ℝ, (∫ τ : ℝ, ‖g 0 z τ‖ ^ 2 * ‖g 1 z (τ + ((0 : ℤ) : ℝ) * T)‖ ^ 2) = 1 / 4 := by
      intro z
      have hfn : (fun τ : ℝ ↦ ‖g 0 z τ‖ ^ 2 * ‖g 1 z (τ + ((0 : ℤ) : ℝ) * T)‖ ^ 2) =
          (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 / 4 : ℝ)) := by
        ext τ
        simp only [Int.cast_zero, zero_mul, add_zero, g, Set.indicator_apply]
        split_ifs with hτ_mem
        · simp only [Fin.val_zero, CharP.cast_eq_zero, add_zero, div_one,
            Fin.val_one, Nat.cast_one]
          norm_num [Complex.norm_real]
        · simp
      rw [hfn, integral_indicator measurableSet_Icc, setIntegral_const, Measure.real,
        Real.volume_Icc]
      norm_num
    simp_rw [hτ]
    have hz : 0 < ∫ z in Set.Icc (0 : ℝ) L, Real.exp (-α * z) * (1 / 4 : ℝ) := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsupp : Function.support (fun z : ℝ ↦ Real.exp (-α * z) * (1 / 4 : ℝ)) ∩
            Set.Icc (0 : ℝ) L = Set.Icc (0 : ℝ) L := by
          ext z; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨by positivity, h⟩⟩
        rw [hsupp, Real.volume_Icc]; norm_num [L]
      · exact ae_of_all _ fun z ↦ by positivity
      · exact Continuous.integrableOn_Icc (by fun_prop)
    have hγ_pos : 0 < γ := by norm_num [γ]
    positivity
  have hvar_pos : 0 < xpmInterferenceVariance P 5 c 0 := by
    rw [xpmInterferenceVariance_def]
    have hm0 : (0 : ℤ) ∈ Finset.Icc (-5 : ℤ) 5 := by decide
    have hw1 : (1 : Fin 3) ∈ Finset.univ.erase (0 : Fin 3) := by decide
    have hinner : 0 < ∑ m ∈ Finset.Icc (-5 : ℤ) 5, (c 0 1 m) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, hm0, sq_pos_of_ne_zero hc010.ne'⟩
    have houter : 0 < ∑ w ∈ Finset.univ.erase (0 : Fin 3),
        (∑ m ∈ Finset.Icc (-5 : ℤ) 5, (c 0 w m) ^ 2) * (P w) ^ 2 :=
      Finset.sum_pos' (fun _ _ ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _))
        ⟨1, hw1, mul_pos hinner (sq_pos_of_pos (hP_pos 1))⟩
    have hP0 : 0 < P 0 := hP_pos 0
    exact mul_pos (mul_pos (by norm_num) hP0) houter
  have hvar_nn : 0 ≤ xpmInterferenceVariance P 5 c 0 := hvar_pos.le
  have htin_pos : 0 < wdmDiskTINRate P σ 5 c 0 := by
    rw [wdmDiskTINRate_def]
    refine Real.logb_pos one_lt_two ?_
    have hP0 : 0 < P 0 := hP_pos 0
    have hσ0 : 0 < σ 0 := hσ_pos 0
    have hden_pos : 0 < (2 * (σ 0) ^ 2 + xpmInterferenceVariance P 5 c 0) * Real.exp 1 := by
      positivity
    have hfrac : 0 < P 0 / ((2 * (σ 0) ^ 2 + xpmInterferenceVariance P 5 c 0) * Real.exp 1) :=
      div_pos hP0 hden_pos
    linarith
  have htin_lt : wdmDiskTINRate P σ 5 c 0 < wdmCapacityLowerBound P σ 5 c 0 := by
    rw [wdmDiskTINRate_def, wdmCapacityLowerBound_def]
    have hP0 : 0 < P 0 := hP_pos 0
    have hσ0 : 0 < σ 0 := hσ_pos 0
    have hbase : 0 < 2 * (σ 0) ^ 2 * Real.exp 1 := by positivity
    have hden_gt : 2 * (σ 0) ^ 2 * Real.exp 1 <
        (2 * (σ 0) ^ 2 + xpmInterferenceVariance P 5 c 0) * Real.exp 1 := by
      nlinarith [Real.exp_pos 1]
    have hdiv_lt : P 0 / ((2 * (σ 0) ^ 2 + xpmInterferenceVariance P 5 c 0) * Real.exp 1) <
        P 0 / (2 * (σ 0) ^ 2 * Real.exp 1) :=
      div_lt_div_of_pos_left hP0 hbase hden_gt
    have hmul_le : P 0 / (2 * (σ 0) ^ 2 * Real.exp 1) ≤
        P 0 / (2 * (σ 0) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P 5 c 0) ^ 2) := by
      have h1 : 1 ≤ 1 + (maxXPMPhaseSum P 5 c 0) ^ 2 := by
        linarith [sq_nonneg (maxXPMPhaseSum P 5 c 0)]
      calc P 0 / (2 * (σ 0) ^ 2 * Real.exp 1)
        _ = P 0 / (2 * (σ 0) ^ 2 * Real.exp 1) * 1 := (mul_one _).symm
        _ ≤ P 0 / (2 * (σ 0) ^ 2 * Real.exp 1) * (1 + (maxXPMPhaseSum P 5 c 0) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hP0.le hbase.le)
    have hpos :
        0 < 1 + P 0 / ((2 * (σ 0) ^ 2 + xpmInterferenceVariance P 5 c 0) * Real.exp 1) := by
      have : 0 ≤ P 0 / ((2 * (σ 0) ^ 2 + xpmInterferenceVariance P 5 c 0) * Real.exp 1) :=
        div_nonneg hP0.le (by positivity)
      linarith
    exact Real.logb_lt_logb one_lt_two hpos (by linarith)
  obtain ⟨hlow_le, hle_up⟩ :=
    singleUserCapacity_xpmCouplingFromFiber_bounds 5 γ L α T g hP_nn (hσ_pos 0)
  exact ⟨P, σ, γ, L, α, T, g, hP_pos, hσ_pos, by norm_num [γ], by norm_num [L],
    by norm_num [α], by norm_num [T], hvar_pos, htin_pos, htin_lt, hlow_le, hle_up⟩

end PhysicalWitness

end Papers.arxiv_2205_12193

end
