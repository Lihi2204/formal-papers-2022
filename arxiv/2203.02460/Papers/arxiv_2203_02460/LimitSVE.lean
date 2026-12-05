module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.ErrorEquation
public import PaperLib.Probability.StochasticCalculus.StableMartingaleTransfer

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Associativity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeMeasure

/-!
# Limiting Volterra SVE and Time-Grid Discretization for `arXiv:2203.02460`

Formalizes the limiting linear Volterra stochastic integral equation (`\eqref{prop45}`,
`main.tex:171, 1621`), its general `betaGrid m` time-discretization (`main.tex:1629, 1634`),
polynomial reconstruction `discreteVolterraEval`, and existence with polynomial representation.

## Main declarations

* `Papers.«arxiv-2203.02460».limitForcing`, `Papers.«arxiv-2203.02460».IsLimitErrorSolution`:
  limiting Brownian forcing $\kappa_2 \int_0^t (t - s)^\alpha (\sigma' \sigma)(X_s)\,dB_s$
  and existence/uniqueness of solutions.
* `Papers.«arxiv-2203.02460».gridStepIntegral`,
  `Papers.«arxiv-2203.02460».discreteVolterraGridVal`,
  `Papers.«arxiv-2203.02460».discreteVolterraEval`,
  `Papers.«arxiv-2203.02460».IsDiscreteVolterraSolution`,
  `Papers.«arxiv-2203.02460».exists_isDiscreteVolterraSolution`: general `betaGrid m`
  discrete-time Volterra equation, continuous polynomial evaluation, uniqueness, and existence.

## Source correspondence

* `main.tex` (`arXiv:2203.02460v1`):
  Section 2 (`L169–191`) and Section 4.4 (`L1617–1668`).
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 0. Compact private helpers -/

private lemma measurable_deriv_ls {σ σ' : ℝ → ℝ} (hσ : Continuous σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) : Measurable σ' := by
  let f : ℕ → ℝ → ℝ := fun m x ↦ (σ (x + ((m + 1 : ℕ) : ℝ)⁻¹) - σ x) * ((m + 1 : ℕ) : ℝ)
  refine measurable_of_tendsto_metrizable (f := f) (fun m ↦
    (((hσ.comp (continuous_id.add continuous_const)).sub hσ).mul continuous_const).measurable)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hm : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h0 : Tendsto (fun m : ℕ ↦ x + ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
    · simpa only [add_zero, Function.comp_def] using
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hm)
    · simp only [mem_compl_iff, mem_singleton_iff, add_eq_left, inv_eq_zero]; positivity
  exact ((hasDerivAt_iff_tendsto_slope.mp (hσ' x)).comp h0).congr fun m ↦ by
    simp [f, slope_def_field, div_eq_mul_inv, mul_comm]

private lemma isPred_deriv_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {X : ℝ≥0 → Ω → ℝ} (hX : IsStronglyPredictable 𝒢 X) :
    IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω)) :=
  ((measurable_deriv_ls hσ.continuous hσ').comp hX.measurable).stronglyMeasurable

private lemma deriv_mul_lip_ls {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) (x a b : ℝ) :
    |σ' x * a - σ' x * b| ≤ (L : ℝ) * |a - b| := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' x)) (abs_nonneg _)

private lemma exists_k0_ls {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (k : ℕ) :
    ∃ k₀ : ℕ, max k 1 ≤ k₀ ∧ 1 < 2 * (k₀ : ℝ) * (α + 1 / 2) := by
  have hpos : 0 < 2 * (α + 1 / 2) := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * (α + 1 / 2)))
  refine ⟨max m (max k 1), le_max_right _ _, ?_⟩
  have hlt : 1 / (2 * (α + 1 / 2)) < ((max m (max k 1) : ℕ) : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m (max k 1))
  linarith [(div_lt_iff₀ hpos).mp hlt]

private lemma rpow_sq_ls {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm a 2]

private lemma eLpNorm_two_sq_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) :
    (eLpNorm g 2 P).toReal ^ 2 = ∫ ω, g ω ^ 2 ∂P := by
  have hL2 : eLpNorm g 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, g ω ^ 2 ∂P) := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
      ENNReal.ofNat_ne_top hg.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, one_div] at he
    rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    have hc : (fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (g ω ^ 2) := by
      ext ω; rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    rw [hc, ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
  rw [ENNReal.rpow_two] at hL2
  have htr := congrArg ENNReal.toReal hL2
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htr

private lemma deriv_mul_memLp_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {k : ℕ} {X U : ℝ≥0 → Ω → ℝ}
    (hpred : IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω) * U s ω))
    {s : ℝ≥0} (hU_lp : MemLp (U s) (2 * k : ℕ) P) {M : ℝ}
    (hU_le : (eLpNorm (U s) (2 * k : ℕ) P).toReal ≤ M) :
    MemLp (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P).toReal ≤ (L : ℝ) * M := by
  have hsm : AEStronglyMeasurable (fun ω ↦ σ' (X s ω) * U s ω) P :=
    ((hpred.stronglyAdapted s).mono (𝒢.le s)).aestronglyMeasurable
  have hnorm : ∀ ω, ‖σ' (X s ω) * U s ω‖ ≤ ‖((L : ℝ) • U s) ω‖ := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' _)) (abs_nonneg _)
  have hle : eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P ≤
      eLpNorm ((L : ℝ) • U s) (2 * k : ℕ) P := eLpNorm_mono hsm hnorm
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg] at hle
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    hU_lp.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal L.coe_nonneg] at htr
  exact ⟨(hU_lp.const_smul (L : ℝ)).mono hsm (ae_of_all P hnorm),
    htr.trans (mul_le_mul_of_nonneg_left hU_le L.coe_nonneg)⟩

private lemma bi_volterra_mul_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ}
    (hG_pred : IsStronglyPredictable 𝒢 G) (hG_lp : ∀ s ≤ T, MemLp (G s) (2 * 1 : ℕ) P)
    {M : ℝ} (hG_le : ∀ s ≤ T, (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable 𝒢 P (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') :=
  brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
    (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred (k := 1) le_rfl
    (fun s hs ↦ hG_lp s (hs.2.trans ht)) (fun s hs ↦ hG_le s (hs.2.trans ht))
    (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)

private lemma bi_volterra_deriv_mul_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {X U : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable 𝒢 X) (hU_pred : IsStronglyPredictable 𝒢 U)
    (hU_lp : ∀ s ≤ T, MemLp (U s) 2 P) {M : ℝ} (hU_le : ∀ s ≤ T, (eLpNorm (U s) 2 P).toReal ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable 𝒢 P (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * U s ω'))
      := by
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hG_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω) * U s ω) :=
    (isPred_deriv_ls hσ hσ' hX_pred).mul hU_pred
  have hbd : ∀ s ≤ T, MemLp (fun ω ↦ σ' (X s ω) * U s ω) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * 1 : ℕ) P).toReal ≤ (L : ℝ) * M := fun s hs ↦
    deriv_mul_memLp_ls hσ hσ' hG_pred (h2 ▸ hU_lp s hs) (h2 ▸ hU_le s hs)
  exact bi_volterra_mul_ls hα_lo hG_pred (fun s hs ↦ (hbd s hs).1) (fun s hs ↦ (hbd s hs).2) ht

private lemma integral_volterraKernel_sq_le_ls {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {t T : ℝ≥0} (ht : t ≤ T) :
    ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 ≤
      (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have heq : ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 =
      ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - s) ^ (2 * α) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_of_le t.coe_nonneg,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [volterraKernel_def, ite_eq_left hs.2, rpow_sq_ls (sub_nonneg.mpr hs.2.le), mul_comm 2 α]
  rw [heq, TauCeti.integral_sub_rpow (by linarith) 0 (t : ℝ), sub_zero]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow t.coe_nonneg (by exact_mod_cast ht) h2α1.le) h2α1.le

private lemma memLp_volterraIto_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable 𝒢 G)
    (hG_lp : ∀ s ≤ T, MemLp (G s) (2 * k : ℕ) P)
    {M : ℝ} (hM : 0 ≤ M) (hG_le : ∀ s ≤ T, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t)
      (2 * k : ℕ) P ∧
    (eLpNorm (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t)
      (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) * M * Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1)) := by
  have hf_meas := measurable_volterraKernel α (t : ℝ)
  have hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → volterraKernel α (t : ℝ) s = 0 := fun _ hs ↦ by
    simp [volterraKernel_def, not_lt.mpr hs]
  have hf_int := intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg
  refine ⟨memLp_kernel_itoIntegral_two_mul_of_le (t := t) hW hc hk hf_meas hf_zero hG_pred
    (fun s hs ↦ hG_lp s (hs.2.trans ht)) measurable_const (fun s hs ↦ hG_le s (hs.2.trans ht))
    (by simpa only [mul_pow] using hf_int.mul_const (M ^ 2)), ?_⟩
  exact (eLpNorm_kernel_itoIntegral_two_mul_le_const (t := t) hW hc hk hf_meas hf_zero hG_pred
    (fun s hs ↦ hG_lp s (hs.2.trans ht)) hM (fun s hs ↦ hG_le s (hs.2.trans ht)) hf_int).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_volterraKernel_sq_le_ls hα_lo ht))
      (by positivity))

private lemma integral_sq_volterraIto_sub_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {C_V : ℝ} (hC_V : 0 ≤ C_V)
    (hker_V : ∀ {k : ℕ}, 1 ≤ k → ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ t₂ →
      ∀ {G : ℝ≥0 → Ω → ℝ}, IsStronglyPredictable 𝒢 G →
      (∀ s ∈ Ioc 0 t₂, MemLp (G s) (2 * k : ℕ) P) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ s ∈ Ioc 0 t₂, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M) →
      (eLpNorm (fun ω ↦
          hW.itoIntegral (fun s ω ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω) t₂ ω -
          hW.itoIntegral (fun s ω ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω) t₁ ω)
        (2 * k : ℕ) P).toReal ≤
          Real.sqrt (k * (2 * k - 1)) * M * Real.sqrt C_V * ((t₂ : ℝ) - (t₁ : ℝ)) ^ (α + 1 / 2))
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable 𝒢 G)
    (hG_lp : ∀ s ≤ T, MemLp (G s) (2 * 1 : ℕ) P)
    {M : ℝ} (hM : 0 ≤ M) (hG_le : ∀ s ≤ T, (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ M)
    {t₁ t₂ : ℝ≥0} (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    ∫ ω, (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) ^ 2
        ∂P ≤ M ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hmem : ∀ r ≤ T, MemLp (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
      volterraKernel α (r : ℝ) (s : ℝ) * G s ω') r) 2 P := fun r hr ↦
    h2 ▸ (memLp_volterraIto_ls hW hc hα_lo (k := 1) le_rfl hG_pred hG_lp hM hG_le hr).1
  have hdiff : MemLp (fun ω ↦
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) 2 P :=
    (hmem t₁ ht₁).sub (hmem t₂ ht₂)
  rw [← eLpNorm_two_sq_ls hdiff]
  have hsq1 : Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) = 1 := by norm_num
  have hsq_rhs : (M * Real.sqrt C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (α + 1 / 2)) ^ 2 =
      M ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC_V, rpow_sq_ls (abs_nonneg _),
      show 2 * (α + 1 / 2) = 2 * α + 1 by ring]
  rw [← hsq_rhs]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
  rcases le_total t₁ t₂ with h12 | h21
  · have hneg : (fun ω ↦
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) =
        -(fun ω ↦
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω) := by
      ext ω; simp
    have hbd := hker_V (k := 1) le_rfl h12 hG_pred (fun s hs ↦ hG_lp s (hs.2.trans ht₂)) hM
      (fun s hs ↦ hG_le s (hs.2.trans ht₂))
    rw [hsq1, one_mul, ← h2] at hbd
    rw [hneg, eLpNorm_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h12))]
    exact hbd
  · have hbd := hker_V (k := 1) le_rfl h21 hG_pred (fun s hs ↦ hG_lp s (hs.2.trans ht₁)) hM
      (fun s hs ↦ hG_le s (hs.2.trans ht₁))
    rw [hsq1, one_mul, ← h2] at hbd
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h21))]; exact hbd

private lemma ae_prod_timeMeasure_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [SFinite P] (T' : ℝ≥0) {Q : ℝ≥0 → Ω → Prop}
    (h : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Q s ω) :
    ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasure T').prod P), Q p.1 p.2 := by
  let N : Set Ω := toMeasurable P {ω | ¬ ∀ s : ℝ≥0, Q s ω}
  have hprod0 : ((timeMeasure T').prod P) (Set.univ ×ˢ N) = 0 := by
    rw [Measure.prod_prod, measure_toMeasurable, ae_iff.mp h, mul_zero]
  refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) hprod0)
  exact ⟨trivial, subset_toMeasurable P _ fun ha ↦ hp (ha p.1)⟩

private lemma measurable_predictable_stronglyMeasurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℝ≥0 mΩ) (f : ℝ≥0 × Ω → ℝ)
    (hpre : ∀ A : Set ℝ, MeasurableSet A → MeasurableSet[𝒢.predictable] (f ⁻¹' A)) :
    IsStronglyPredictable 𝒢 (fun s ω ↦ f (s, ω)) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝒢.predictable
  exact Measurable.stronglyMeasurable (fun A hA ↦ hpre A hA)

private lemma isPred_indicator_Ioc_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (a b : ℝ≥0) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝒢 a] ξ) :
    IsStronglyPredictable 𝒢 (fun s ω ↦ if a < s ∧ s ≤ b then ξ ω else 0) := by
  classical
  refine measurable_predictable_stronglyMeasurable 𝒢
    (fun p : ℝ≥0 × Ω ↦ if a < p.1 ∧ p.1 ≤ b then ξ p.2 else 0) fun A hA ↦ ?_
  have hpre : (fun p : ℝ≥0 × Ω ↦ if a < p.1 ∧ p.1 ≤ b then ξ p.2 else 0) ⁻¹' A =
      (Ioc a b ×ˢ (ξ ⁻¹' A)) ∪ (if (0 : ℝ) ∈ A then (Ioc a b ×ˢ Set.univ)ᶜ else ∅) := by
    ext p; simp only [mem_preimage, mem_union, mem_prod, mem_Ioc]
    by_cases h1 : a < p.1 ∧ p.1 ≤ b <;> by_cases h2 : (0 : ℝ) ∈ A <;> simp [h1, h2]
  rw [hpre]
  exact @MeasurableSet.union (ℝ≥0 × Ω) 𝒢.predictable _ _
    (measurableSet_predictable_Ioc_prod a b (hξ.measurable hA))
    (by
      by_cases h0 : (0 : ℝ) ∈ A
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
        exact (measurableSet_predictable_Ioc_prod a b MeasurableSet.univ).compl
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
        exact @MeasurableSet.empty (ℝ≥0 × Ω) 𝒢.predictable)

private lemma isPred_gridIndex_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (m : ℕ) (hm : 0 < m) (g : ℕ → Ω → ℝ)
    (hg : ∀ j : ℕ, StronglyMeasurable[𝒢 ((j : ℝ≥0) / m)] (g j)) :
    IsStronglyPredictable 𝒢 (fun s ω ↦ g (idxLeft m s) ω) := by
  refine measurable_predictable_stronglyMeasurable 𝒢
    (fun p : ℝ≥0 × Ω ↦ g (idxLeft m p.1) p.2) fun A hA ↦ ?_
  have he : (fun p : ℝ≥0 × Ω ↦ g (idxLeft m p.1) p.2) ⁻¹' A =
      ({0} ×ˢ (g 0 ⁻¹' A)) ∪ ⋃ j : ℕ,
        Ioc ((j : ℝ≥0) / m) (((j + 1 : ℕ) : ℝ≥0) / m) ×ˢ (g j ⁻¹' A) := by
    ext p; simp only [mem_preimage, mem_union, mem_prod, mem_singleton_iff, mem_iUnion]
    constructor
    · intro hp
      rcases eq_or_ne p.1 0 with h0 | hp0
      · exact Or.inl ⟨h0, by simpa [h0] using hp⟩
      · have hp0_pos : 0 < p.1 := pos_iff_ne_zero.mpr hp0
        have hm_r : (0 : ℝ≥0) < m := Nat.cast_pos.mpr hm
        have hceil_pos : 1 ≤ Nat.ceil (p.1 * m) :=
          Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hp0_pos hm_r))
        have hj_eq : idxLeft m p.1 = Nat.ceil (p.1 * m) - 1 := by simp [idxLeft_def, hm.ne', hp0]
        refine Or.inr ⟨idxLeft m p.1, ?_, hp⟩
        rw [hj_eq, Nat.sub_add_cancel hceil_pos]
        refine ⟨(div_lt_iff₀ hm_r).mpr ?_, (le_div_iff₀ hm_r).mpr (Nat.le_ceil _)⟩
        rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_natCast,
          Nat.cast_sub hceil_pos, Nat.cast_one, sub_lt_iff_lt_add]
        exact_mod_cast Nat.ceil_lt_add_one (mul_nonneg hp0_pos.le hm_r.le)
    · rintro (⟨h0, hp⟩ | ⟨j, hj, hp⟩)
      · simpa [h0] using hp
      · simpa [idxLeft_eq_of_mem_Ioc hm hj] using hp
  rw [he]
  have hg0 : StronglyMeasurable[𝒢 ⊥] (g 0) := by
    rw [show (⊥ : ℝ≥0) = ((0 : ℕ) : ℝ≥0) / m by simp]; exact hg 0
  exact @MeasurableSet.union (ℝ≥0 × Ω) 𝒢.predictable _ _
    (measurableSet_predictable_singleton_bot_prod (hg0.measurable hA))
    (@MeasurableSet.iUnion (ℝ≥0 × Ω) ℕ 𝒢.predictable _ _ fun j ↦
      measurableSet_predictable_Ioc_prod _ _ ((hg j).measurable hA))

/-! ### 1. Limiting Forcing and Limiting Linear Volterra SVE (`main.tex:171, 1621`) -/

/-- Limiting Brownian forcing term
$F^\infty_t = \kappa_2 \int_0^t (t - s)^\alpha (\sigma' \sigma)(X_s)\,dB_s$
(`main.tex:171, 1621`), parameterized by an arbitrary scalar $\kappa_2 \in \mathbb{R}$. -/
@[expose]
def limitForcing {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal 𝒢 B P)
    (κ₂ α : ℝ) (σ σ' : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  κ₂ * hB.itoIntegral
    (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * σ (X s ω'))) t ω

theorem limitForcing_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal 𝒢 B P)
    (κ₂ α : ℝ) (σ σ' : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    limitForcing hB κ₂ α σ σ' X t ω =
      κ₂ * hB.itoIntegral
        (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * σ (X s ω'))) t ω := rfl

@[simp]
theorem limitForcing_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownianReal 𝒢 B P)
    (κ₂ α : ℝ) (σ σ' : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    limitForcing hB κ₂ α σ σ' X t ω =
      κ₂ * hB.itoIntegral
        (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * σ (X s ω'))) t ω := rfl

private lemma limitForcing_integrand_bd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    {k : ℕ} (hk : 1 ≤ k) :
    IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω) * σ (X s ω)) ∧
      ∃ M > 0, ∀ s ≤ T,
        MemLp (fun ω ↦ σ' (X s ω) * σ (X s ω)) (2 * k : ℕ) P ∧
        (eLpNorm (fun ω ↦ σ' (X s ω) * σ (X s ω)) (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨hX_lp, M_X, _, hX_le⟩ :=
    memLp_two_mul_of_isVolterraSolution hW hcW hα_lo hα_hi hσ hX k
  have hG_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω) * σ (X s ω)) :=
    (isPred_deriv_ls hσ hσ' hX.stronglyPredictable).mul
      (isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable)
  refine ⟨hG_pred, (L : ℝ) * (|σ 0| + (L : ℝ) * M_X) + 1, by positivity, fun s hs ↦ ?_⟩
  have hσ_mem := memLp_sigma_comp_and_le hσ hk hX.stronglyPredictable (hX_lp s hs)
  have hσ_le : (eLpNorm (fun ω ↦ σ (X s ω)) (2 * k : ℕ) P).toReal ≤ |σ 0| + (L : ℝ) * M_X :=
    hσ_mem.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hX_le s hs) L.coe_nonneg))
  obtain ⟨hmem, hle⟩ := deriv_mul_memLp_ls hσ hσ' hG_pred hσ_mem.1 hσ_le
  exact ⟨hmem, hle.trans (le_add_of_nonneg_right zero_le_one)⟩

/-- Brownian integrability of the `limitForcing` integrand on `[0, T]`. -/
theorem brownianIntegrable_limitForcing_integrand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X)
    {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable 𝒢 P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * σ (X s ω'))) := by
  obtain ⟨hG_pred, _, _, hG_bd⟩ :=
    limitForcing_integrand_bd hW hcW hα_lo hα_hi hσ hσ' hX (k := 1) le_rfl
  exact bi_volterra_mul_ls hα_lo hG_pred (fun s hs ↦ (hG_bd s hs).1) (fun s hs ↦ (hG_bd s hs).2) ht

/-- Constructs a strongly predictable, a.s.-continuous modification `F_inf` on `[0, T]` of
`limitForcing hB κ₂ α σ σ' X`, with uniform `L^{2k}(P)` bounds (`k ≥ 1`) and uniform `L^2`
Hölder continuity of exponent `2α + 1`. -/
theorem exists_stronglyPredictable_mod_limitForcing {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (κ₂ : ℝ) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X) :
    ∃ F_inf : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable 𝒢 F_inf ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ F_inf t ω)) ∧
      (∀ t ≤ T, F_inf t =ᵐ[P] limitForcing hB κ₂ α σ σ' X t) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∃ M > 0, ∀ t ≤ T,
        MemLp (F_inf t) (2 * k : ℕ) P ∧ (eLpNorm (F_inf t) (2 * k : ℕ) P).toReal ≤ M) ∧
      (∃ C > 0, ∀ t₁ ≤ T, ∀ t₂ ≤ T,
        ∫ ω, (F_inf t₁ ω - F_inf t₂ ω) ^ 2 ∂P ≤ C * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1)) := by
  obtain ⟨k₀, hk₀, hq⟩ := exists_k0_ls hα_lo 1
  obtain ⟨hG_pred, M₀, hM₀_pos, hG_bd₀⟩ :=
    limitForcing_integrand_bd hW hcW hα_lo hα_hi hσ hσ' hX hk₀
  obtain ⟨C_V, hC_V_pos, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hB hcB hα_lo hα_hi
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * σ (X s ω)
  let I_raw : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t ≤ T then limitForcing hB κ₂ α σ σ' X t ω else 0
  have hI_adapt : StronglyAdapted 𝒢 I_raw := fun t ↦ by
    by_cases ht : t ≤ T
    · have hbi := brownianIntegrable_limitForcing_integrand hW hcW hα_lo hα_hi hσ hσ' hX ht
      have heq : I_raw t = κ₂ • hB.itoIntegral (fun s ω' ↦
          volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by ext ω; simp [I_raw, ht, G]
      rw [heq]; exact ((hB.isStronglyPredictable_itoIntegral hcB hbi).stronglyAdapted t).const_mul _
    · have heq : I_raw t = 0 := by ext ω; simp [I_raw, ht]
      rw [heq]; exact stronglyMeasurable_const
  have hI_lp : ∀ t ≤ T, MemLp (I_raw t) (2 * k₀ : ℕ) P := fun t ht ↦ by
    have heq : I_raw t = κ₂ • hB.itoIntegral (fun s ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by ext ω; simp [I_raw, ht, G]
    rw [heq]
    exact (memLp_volterraIto_ls hB hcB hα_lo hk₀ hG_pred (fun s hs ↦ (hG_bd₀ s hs).1)
      hM₀_pos.le (fun s hs ↦ (hG_bd₀ s hs).2) ht).1.const_smul _
  let C_r : ℝ := |κ₂| * (Real.sqrt (k₀ * (2 * k₀ - 1)) * M₀ * Real.sqrt C_V)
  have hI_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ I_raw t ω - I_raw s ω) (2 * k₀ : ℕ) P).toReal ≤
        ((⟨C_r, by positivity⟩ : ℝ≥0) : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := by
    intro s t hst ht
    have hfn : (fun ω ↦ I_raw t ω - I_raw s ω) = κ₂ • fun ω ↦
        hB.itoIntegral (fun r ω' ↦ volterraKernel α (t : ℝ) (r : ℝ) * G r ω') t ω -
        hB.itoIntegral (fun r ω' ↦ volterraKernel α (s : ℝ) (r : ℝ) * G r ω') s ω := by
      ext ω; simp [I_raw, ht, hst.trans ht, G]; ring
    rw [hfn, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _)]
    have hinc := hker_V hk₀ hst hG_pred (fun r hr ↦ (hG_bd₀ r (hr.2.trans ht)).1) hM₀_pos.le
      (fun r hr ↦ (hG_bd₀ r (hr.2.trans ht)).2)
    refine (mul_le_mul_of_nonneg_left hinc (abs_nonneg κ₂)).trans_eq ?_
    change |κ₂| * _ = C_r * _; dsimp only [C_r]; ring
  obtain ⟨F_inf, hF_pred, hF_cont, hF_mod⟩ :=
    exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le hI_adapt hk₀ hq hI_lp hI_inc
  have hF_ae : ∀ t ≤ T, F_inf t =ᵐ[P] limitForcing hB κ₂ α σ σ' X t := fun t ht ↦ by
    filter_upwards [hF_mod t ht] with ω hω; simpa [I_raw, ht] using hω
  refine ⟨F_inf, hF_pred, hF_cont, hF_ae, ?_, ?_⟩
  · intro k hk
    obtain ⟨_, M_k, hM_k_pos, hG_bd_k⟩ := limitForcing_integrand_bd hW hcW hα_lo hα_hi hσ hσ' hX hk
    let M_tot : ℝ := |κ₂| * (Real.sqrt (k * (2 * k - 1)) * M_k *
      Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1))) + 1
    refine ⟨M_tot, by positivity, fun t ht ↦ ?_⟩
    have hbd := memLp_volterraIto_ls hB hcB hα_lo hk hG_pred (fun s hs ↦ (hG_bd_k s hs).1)
      hM_k_pos.le (fun s hs ↦ (hG_bd_k s hs).2) ht
    have hsm : limitForcing hB κ₂ α σ σ' X t = κ₂ • hB.itoIntegral (fun s ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by ext ω; rw [limitForcing_def]; rfl
    have hmem : MemLp (limitForcing hB κ₂ α σ σ' X t) (2 * k : ℕ) P := by
      rw [hsm]; exact hbd.1.const_smul _
    have hle : (eLpNorm (limitForcing hB κ₂ α σ σ' X t) (2 * k : ℕ) P).toReal ≤ M_tot := by
      rw [hsm, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg _)]
      exact (mul_le_mul_of_nonneg_left hbd.2 (abs_nonneg κ₂)).trans
        (le_add_of_nonneg_right zero_le_one)
    exact ⟨hmem.ae_eq (hF_ae t ht).symm, by rwa [eLpNorm_congr_ae (hF_ae t ht)]⟩
  · obtain ⟨_, M₁, hM₁_pos, hG_bd₁⟩ :=
      limitForcing_integrand_bd hW hcW hα_lo hα_hi hσ hσ' hX (k := 1) le_rfl
    refine ⟨κ₂ ^ 2 * (M₁ ^ 2 * C_V) + 1, by positivity, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hae_sq : (fun ω ↦ (F_inf t₁ ω - F_inf t₂ ω) ^ 2) =ᵐ[P] fun ω ↦ κ₂ ^ 2 *
        (hB.itoIntegral (fun (s : ℝ≥0) ω' ↦
          volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
        hB.itoIntegral (fun (s : ℝ≥0) ω' ↦
          volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) ^ 2 := by
      filter_upwards [hF_ae t₁ ht₁, hF_ae t₂ ht₂] with ω h1 h2
      rw [h1, h2, limitForcing_def, limitForcing_def]; dsimp only [G]; ring
    rw [integral_congr_ae hae_sq, integral_const_mul]
    have hinc := integral_sq_volterraIto_sub_ls hB hcB hα_lo hC_V_pos.le hker_V hG_pred
      (fun s hs ↦ (hG_bd₁ s hs).1) hM₁_pos.le (fun s hs ↦ (hG_bd₁ s hs).2) ht₁ ht₂
    calc κ₂ ^ 2 * ∫ ω, _ ∂P
        ≤ κ₂ ^ 2 * (M₁ ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1)) :=
          mul_le_mul_of_nonneg_left hinc (sq_nonneg κ₂)
      _ ≤ (κ₂ ^ 2 * (M₁ ^ 2 * C_V) + 1) * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (Real.rpow_nonneg (abs_nonneg _) _)

/-- Uniform $L^2(P)$ bound on `[0, T]` for `limitForcing`. -/
theorem integral_sq_limitForcing_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (κ₂ : ℝ) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X) :
    ∃ C > 0, ∀ t ≤ T, ∫ ω, limitForcing hB κ₂ α σ σ' X t ω ^ 2 ∂P ≤ C := by
  obtain ⟨F_inf, _, _, hF_ae, hF_lp, _⟩ :=
    exists_stronglyPredictable_mod_limitForcing hW hcW hB hcB κ₂ hα_lo hα_hi hσ hσ' hX
  obtain ⟨M, hM_pos, hbd⟩ := hF_lp (k := 1) le_rfl
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  refine ⟨M ^ 2, sq_pos_of_pos hM_pos, fun t ht ↦ ?_⟩
  have hae : (fun ω ↦ limitForcing hB κ₂ α σ σ' X t ω ^ 2) =ᵐ[P] fun ω ↦ F_inf t ω ^ 2 := by
    filter_upwards [hF_ae t ht] with ω hω; rw [hω]
  rw [integral_congr_ae hae, ← eLpNorm_two_sq_ls (h2 ▸ (hbd t ht).1), h2]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hbd t ht).2 2

/-- Uniform $L^2(P)$ Hölder continuity on `[0, T]` directly for `limitForcing`. -/
theorem integral_sq_limitForcing_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (κ₂ : ℝ) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X) :
    ∃ C > 0, ∀ t₁ ≤ T, ∀ t₂ ≤ T,
      ∫ ω, (limitForcing hB κ₂ α σ σ' X t₁ ω - limitForcing hB κ₂ α σ σ' X t₂ ω) ^ 2 ∂P ≤
        C * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
  obtain ⟨F_inf, _, _, hF_ae, _, C, hC_pos, hF_hol⟩ :=
    exists_stronglyPredictable_mod_limitForcing hW hcW hB hcB κ₂ hα_lo hα_hi hσ hσ' hX
  refine ⟨C, hC_pos, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hae : (fun ω ↦ (limitForcing hB κ₂ α σ σ' X t₁ ω -
      limitForcing hB κ₂ α σ σ' X t₂ ω) ^ 2) =ᵐ[P] fun ω ↦ (F_inf t₁ ω - F_inf t₂ ω) ^ 2 := by
    filter_upwards [hF_ae t₁ ht₁, hF_ae t₂ ht₂] with ω h1 h2; rw [h1, h2]
  rw [integral_congr_ae hae]; exact hF_hol t₁ ht₁ t₂ ht₂

/-- Limiting linear stochastic Volterra equation solution predicate (`main.tex:171, 1621`). -/
def IsLimitErrorSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℝ≥0 mΩ) (P : Measure Ω) {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hB : IsFilteredPreBrownianReal 𝒢 B P)
    (κ₂ α : ℝ) (T : ℝ≥0) (σ σ' : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) : Prop :=
  IsGeneralVolterraSolution 𝒢 P hW α T (limitForcing hB κ₂ α σ σ' X)
    (fun s ω y ↦ σ' (X s ω) * y) Y

theorem isLimitErrorSolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℝ≥0 mΩ) (P : Measure Ω) {W B : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hB : IsFilteredPreBrownianReal 𝒢 B P)
    (κ₂ α : ℝ) (T : ℝ≥0) (σ σ' : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) :
    IsLimitErrorSolution 𝒢 P hW hB κ₂ α T σ σ' X Y ↔
      IsGeneralVolterraSolution 𝒢 P hW α T (limitForcing hB κ₂ α σ σ' X)
        (fun s ω y ↦ σ' (X s ω) * y) Y := Iff.rfl

theorem IsLimitErrorSolution.toGeneral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W B : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal 𝒢 W P} {hB : IsFilteredPreBrownianReal 𝒢 B P}
    {κ₂ α : ℝ} {T : ℝ≥0} {σ σ' : ℝ → ℝ} {X Y : ℝ≥0 → Ω → ℝ}
    (hY : IsLimitErrorSolution 𝒢 P hW hB κ₂ α T σ σ' X Y) :
    IsGeneralVolterraSolution 𝒢 P hW α T (limitForcing hB κ₂ α σ σ' X)
      (fun s ω y ↦ σ' (X s ω) * y) Y := hY

/-- Pathwise `P`-a.e. uniqueness on `[0, T]` for `IsLimitErrorSolution`. -/
theorem isLimitErrorSolution_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hB : IsFilteredPreBrownianReal 𝒢 B P)
    {κ₂ α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X Y₁ Y₂ : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (hY₁ : IsLimitErrorSolution 𝒢 P hW hB κ₂ α T σ σ' X Y₁)
    (hY₂ : IsLimitErrorSolution 𝒢 P hW hB κ₂ α T σ σ' X Y₂) :
    ∀ t ≤ T, Y₁ t =ᵐ[P] Y₂ t :=
  isGeneralVolterraSolution_ae_eq hW hcW hα_lo (b := fun s ω y ↦ σ' (X s ω) * y)
    (fun _ hZ ↦ (isPred_deriv_ls hσ hσ' hX_pred).mul hZ)
    (fun s ω x y ↦ deriv_mul_lip_ls hσ hσ' (X s ω) x y)
    (fun _ _ ↦ by simpa only [mul_zero] using memLp_const (0 : ℝ)) (M₀ := 0)
    (fun _ _ ↦ by simp) hY₁.toGeneral hY₂.toGeneral

/-- Existence of a solution `Y` to `IsLimitErrorSolution` on `[0, T]` with uniform `L^{2k}(P)`
bounds for every `k ≥ 1`. -/
theorem exists_isLimitErrorSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W B : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hB : IsFilteredPreBrownianReal 𝒢 B P) (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (κ₂ : ℝ) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution 𝒢 P hW α T X₀ σ X) :
    ∃ Y : ℝ≥0 → Ω → ℝ,
      IsLimitErrorSolution 𝒢 P hW hB κ₂ α T σ σ' X Y ∧
      (∀ {k : ℕ}, 1 ≤ k → ∃ M > 0, ∀ t ≤ T,
        MemLp (Y t) (2 * k : ℕ) P ∧ (eLpNorm (Y t) (2 * k : ℕ) P).toReal ≤ M) := by
  obtain ⟨F_inf, hF_pred, _, hF_ae, hF_lp, _⟩ :=
    exists_stronglyPredictable_mod_limitForcing hW hcW hB hcB κ₂ hα_lo hα_hi hσ hσ' hX
  have hσ'X := isPred_deriv_ls hσ hσ' hX.stronglyPredictable
  have hb_pred : ∀ Z : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝒢 Z →
      IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω) * Z s ω) := fun _ hZ ↦ hσ'X.mul hZ
  have solve_at : ∀ m : ℕ, ∃ k₀ : ℕ, max m 1 ≤ k₀ ∧
      ∃ Y : ℝ≥0 → Ω → ℝ, IsLimitErrorSolution 𝒢 P hW hB κ₂ α T σ σ' X Y ∧
        (∀ t ≤ T, MemLp (Y t) (2 * k₀ : ℕ) P) ∧
        (∃ M : ℝ, ∀ t ≤ T, (eLpNorm (Y t) (2 * k₀ : ℕ) P).toReal ≤ M) := fun m ↦ by
    obtain ⟨k₀, hk₀_ge, hq⟩ := exists_k0_ls hα_lo m
    have hk₀1 : 1 ≤ k₀ := le_trans (le_max_right m 1) hk₀_ge
    obtain ⟨M₀, _, hF_bd⟩ := hF_lp hk₀1
    obtain ⟨Y, hY_mod, _, hY_lp, ⟨M_Y, _, hY_le⟩⟩ := exists_generalVolterraSVE_of_memLp hW hcW
      hα_lo hα_hi hk₀1 hq hF_pred (fun t ht ↦ (hF_bd t ht).1) (M_F := M₀)
      (fun t ht ↦ (hF_bd t ht).2) hb_pred
      (fun s ω x y ↦ deriv_mul_lip_ls hσ hσ' (X s ω) x y)
      (fun _ _ ↦ by simpa only [mul_zero] using memLp_const (0 : ℝ)) (M₀ := 0) (fun _ _ ↦ by simp)
    refine ⟨k₀, hk₀_ge, Y, ⟨hY_mod.stronglyPredictable, hY_mod.memLp_two, hY_mod.eLpNorm_two_bdd,
      fun t ht ↦ by filter_upwards [hY_mod.eq_ae t ht, hF_ae t ht] with ω h1 h2; rw [h1, h2]⟩,
      hY_lp, M_Y, hY_le⟩
  obtain ⟨_, _, Y, hY_sol, _, _⟩ := solve_at 1
  refine ⟨Y, hY_sol, fun {k} hk ↦ ?_⟩
  obtain ⟨k', hk'_ge, Y', hY'_sol, hY'_lp, M_Y, hY'_le⟩ := solve_at k
  have hk_le : k ≤ k' := le_trans (le_max_left k 1) hk'_ge
  have h2k_le : ((2 * k : ℕ) : ℝ≥0∞) ≤ (2 * k' : ℕ) := by exact_mod_cast (by omega : 2 * k ≤ 2 * k')
  have hae := isLimitErrorSolution_ae_eq hW hcW hB hα_lo hσ hσ'
    hX.stronglyPredictable hY_sol hY'_sol
  refine ⟨M_Y + 1, by have : 0 ≤ M_Y := (hY'_le 0 bot_le).trans' ENNReal.toReal_nonneg; linarith,
    fun t ht ↦ ⟨((hY'_lp t ht).mono_exponent h2k_le).ae_eq (hae t ht).symm, ?_⟩⟩
  rw [eLpNorm_congr_ae (hae t ht)]
  exact (ENNReal.toReal_mono (hY'_lp t ht).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le h2k_le)).trans
    ((hY'_le t ht).trans (le_add_of_nonneg_right zero_le_one))

/-! ### 2. Grid-Discretized Linear Volterra Equation (`betaGrid m`, `main.tex:1629, 1634`) -/

/-- Step-`j` Volterra Itô integral over `(j / m, min t ((j + 1) / m)]`. -/
@[expose]
def gridStepIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (m j : ℕ) (α : ℝ) (σ' : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  hW.itoIntegral (fun s ω' ↦
    Set.indicator (Set.Ioc ((j : ℝ) / m) (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / m)))
      (fun _ ↦ volterraKernel α (t : ℝ) (s : ℝ) * σ' (X s ω')) (s : ℝ)) t ω

theorem gridStepIntegral_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝒢 : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (m j : ℕ) (α : ℝ) (σ' : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    gridStepIntegral hW m j α σ' X t ω =
      hW.itoIntegral (fun s ω' ↦
        Set.indicator (Set.Ioc ((j : ℝ) / m) (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / m)))
          (fun _ ↦ volterraKernel α (t : ℝ) (s : ℝ) * σ' (X s ω')) (s : ℝ)) t ω := rfl

/-- Recursive prefix table solving the discrete Volterra grid recursion up to index `k`. -/
@[expose]
def discreteVolterraPrefix (F_grid : ℕ → ℝ) (I_grid : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ ↦ F_grid 0
  | k + 1 =>
    let prev := discreteVolterraPrefix F_grid I_grid k
    fun j ↦ if j ≤ k then prev j else
      F_grid (k + 1) + ∑ i ∈ Finset.range (k + 1), prev i * I_grid (k + 1) i

private lemma discreteVolterraPrefix_agree (F_grid : ℕ → ℝ) (I_grid : ℕ → ℕ → ℝ) :
    ∀ k d j : ℕ, j ≤ k →
      discreteVolterraPrefix F_grid I_grid (k + d) j =
        discreteVolterraPrefix F_grid I_grid k j := fun k d j hj ↦ by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hjk : j ≤ k + d := hj.trans (Nat.le_add_right k d)
    change (if j ≤ k + d then discreteVolterraPrefix F_grid I_grid (k + d) j else _) = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h, ih]

/-- Deterministic lower-triangular recursive evaluation at grid nodes $j / m$. -/
@[expose]
def discreteVolterraGridVal (F_grid : ℕ → ℝ) (I_grid : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  discreteVolterraPrefix F_grid I_grid k k

@[simp]
theorem discreteVolterraGridVal_zero (F_grid : ℕ → ℝ) (I_grid : ℕ → ℕ → ℝ) :
    discreteVolterraGridVal F_grid I_grid 0 = F_grid 0 := by rfl

@[simp]
theorem discreteVolterraGridVal_succ (F_grid : ℕ → ℝ) (I_grid : ℕ → ℕ → ℝ) (k : ℕ) :
    discreteVolterraGridVal F_grid I_grid (k + 1) =
      F_grid (k + 1) + ∑ j ∈ Finset.range (k + 1),
        discreteVolterraGridVal F_grid I_grid j * I_grid (k + 1) j := by
  have h1 : discreteVolterraGridVal F_grid I_grid (k + 1) =
      F_grid (k + 1) + ∑ j ∈ Finset.range (k + 1),
        discreteVolterraPrefix F_grid I_grid k j * I_grid (k + 1) j := by
    change (if k + 1 ≤ k then _ else _) = _; rw [ite_eq_right_iff.mpr (by omega)]
  rw [h1]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [discreteVolterraGridVal, discreteVolterraPrefix_agree F_grid I_grid j d j le_rfl]

/-- Continuous polynomial reconstruction at any time `t ≤ T`. -/
def discreteVolterraEval (K : ℕ) (F_grid : Fin (K + 1) → ℝ)
    (I_grid : Fin (K + 1) → Fin (K + 1) → ℝ) (F_t : ℝ) (I_t : Fin (K + 1) → ℝ) : ℝ :=
  F_t + ∑ j : Fin (K + 1),
    discreteVolterraGridVal
      (fun i ↦ if h : i < K + 1 then F_grid ⟨i, h⟩ else 0)
      (fun i j' ↦ if hi : i < K + 1 then
        if hj : j' < K + 1 then I_grid ⟨i, hi⟩ ⟨j', hj⟩ else 0 else 0)
      j * I_t j

private lemma continuous_finset_sum_ls {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_discreteVolterraGridVal {α : Type*} [TopologicalSpace α]
    (F_grid : α → ℕ → ℝ) (I_grid : α → ℕ → ℕ → ℝ)
    (hF : ∀ i, Continuous (fun a ↦ F_grid a i))
    (hI : ∀ i j, Continuous (fun a ↦ I_grid a i j)) (k : ℕ) :
    Continuous (fun a ↦ discreteVolterraGridVal (F_grid a) (I_grid a) k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [discreteVolterraGridVal_zero] using hF 0
    | succ k =>
      simp_rw [discreteVolterraGridVal_succ]
      exact (hF (k + 1)).add (continuous_finset_sum_ls _ fun j hj ↦
        (ih j (Finset.mem_range.mp hj)).mul (hI (k + 1) j))

/-- `discreteVolterraEval` is a continuous polynomial map in its finite-dimensional inputs. -/
theorem continuous_discreteVolterraEval (K : ℕ) :
    Continuous (fun p : (Fin (K + 1) → ℝ) × (Fin (K + 1) → Fin (K + 1) → ℝ) ×
        ℝ × (Fin (K + 1) → ℝ) ↦
      discreteVolterraEval K p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := (Fin (K + 1) → ℝ) × (Fin (K + 1) → Fin (K + 1) → ℝ) × ℝ × (Fin (K + 1) → ℝ)
  refine continuous_snd.snd.fst.add (continuous_finset_sum_ls _ fun j _ ↦ ?_)
  refine Continuous.mul ?_ ((continuous_apply j).comp continuous_snd.snd.snd)
  refine continuous_discreteVolterraGridVal
    (fun (p : P) i ↦ if h : i < K + 1 then p.1 ⟨i, h⟩ else 0)
    (fun (p : P) i j' ↦ if hi : i < K + 1 then
      if hj : j' < K + 1 then p.2.1 ⟨i, hi⟩ ⟨j', hj⟩ else 0 else 0)
    (fun i ↦ ?_) (fun i j' ↦ ?_) j.1
  · by_cases h : i < K + 1
    · have hc : Continuous (fun p : P ↦ p.1 ⟨i, h⟩) :=
        (continuous_apply (⟨i, h⟩ : Fin (K + 1))).comp continuous_fst
      exact hc.congr fun p ↦ (dite_eq_left_iff.mpr fun h' ↦ absurd h h').symm
    · exact continuous_const.congr fun p ↦ (dite_eq_right_iff.mpr fun h' ↦ absurd h' h).symm
  · by_cases hi : i < K + 1
    · by_cases hj : j' < K + 1
      · have hc : Continuous (fun p : P ↦ p.2.1 ⟨i, hi⟩ ⟨j', hj⟩) :=
          (continuous_apply (⟨j', hj⟩ : Fin (K + 1))).comp
            ((continuous_apply (⟨i, hi⟩ : Fin (K + 1))).comp continuous_snd.fst)
        exact hc.congr fun p ↦ by simp [hi, hj]
      · exact (continuous_const : Continuous (fun _ : P ↦ (0 : ℝ))).congr fun p ↦ by simp [hi, hj]
    · exact (continuous_const : Continuous (fun _ : P ↦ (0 : ℝ))).congr fun p ↦ by simp [hi]

/-- Solution predicate for the `betaGrid m`-discretized linear Volterra equation
(`\eqref{conv1}`, `\eqref{conv2}`, `main.tex:1629, 1634`) formulated with the `Ioc`-predictable
left-endpoint grid `etaLeft m` (matching `betaGrid m` `nnvolume`-almost everywhere). -/
structure IsDiscreteVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (𝒢 : Filtration ℝ≥0 mΩ) (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (m : ℕ) (α : ℝ) (T : ℝ≥0)
    (σ' : ℝ → ℝ) (X F Y_m : ℝ≥0 → Ω → ℝ) : Prop where
  stronglyPredictable : IsStronglyPredictable 𝒢 Y_m
  memLp_two : ∀ t ≤ T, MemLp (Y_m t) 2 P
  eLpNorm_two_bdd : ∃ M : ℝ, ∀ t ≤ T, (eLpNorm (Y_m t) 2 P).toReal ≤ M
  eq_ae : ∀ t ≤ T, Y_m t =ᵐ[P] fun ω ↦ F t ω +
    hW.itoIntegral (fun s ω' ↦
      volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * Y_m (etaLeft m s) ω')) t ω

private lemma bi_discrete_rhs {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X Y : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (hY_pred : IsStronglyPredictable 𝒢 Y) (hY_lp : ∀ s ≤ T, MemLp (Y s) 2 P)
    {M : ℝ} (hY_le : ∀ s ≤ T, (eLpNorm (Y s) 2 P).toReal ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable 𝒢 P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * Y (etaLeft m s) ω')) :=
  bi_volterra_deriv_mul_ls hα_lo hσ hσ' hX_pred
    (isStronglyPredictable_etaLeft_comp hY_pred.stronglyAdapted m)
    (fun s hs ↦ hY_lp _ ((etaLeft_le m s).trans hs))
    (fun s hs ↦ hY_le _ ((etaLeft_le m s).trans hs)) ht

/-- Pathwise `P`-a.e. uniqueness on `[0, T]` for `IsDiscreteVolterraSolution`. -/
theorem isDiscreteVolterraSolution_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {m : ℕ} (hm : 0 < m) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X F Y₁ Y₂ : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (hY₁ : IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X F Y₁)
    (hY₂ : IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X F Y₂) :
    ∀ t ≤ T, Y₁ t =ᵐ[P] Y₂ t := by
  obtain ⟨M₁_raw, hM₁_raw⟩ := hY₁.eLpNorm_two_bdd
  obtain ⟨M₂_raw, hM₂_raw⟩ := hY₂.eLpNorm_two_bdd
  have hM₁ : ∀ t ≤ T, (eLpNorm (Y₁ t) 2 P).toReal ≤ max M₁_raw 0 := fun t ht ↦
    (hM₁_raw t ht).trans (le_max_left _ _)
  have hM₂ : ∀ t ≤ T, (eLpNorm (Y₂ t) 2 P).toReal ≤ max M₂_raw 0 := fun t ht ↦
    (hM₂_raw t ht).trans (le_max_left _ _)
  have hzero : Y₁ 0 =ᵐ[P] Y₂ 0 := by
    have hbi₁ := bi_discrete_rhs (m := m) hα_lo hσ hσ' hX_pred hY₁.stronglyPredictable
      hY₁.memLp_two hM₁ bot_le
    have hbi₂ := bi_discrete_rhs (m := m) hα_lo hσ hσ' hX_pred hY₂.stronglyPredictable
      hY₂.memLp_two hM₂ bot_le
    filter_upwards [hY₁.eq_ae 0 bot_le, hY₂.eq_ae 0 bot_le,
      hW.itoIntegral_zero_ae_eq hcW hbi₁, hW.itoIntegral_zero_ae_eq hcW hbi₂] with ω h1 h2 hi1 hi2
    have h1' : Y₁ 0 ω = F 0 ω + hW.itoIntegral (fun s ω' ↦
        volterraKernel α ((0 : ℝ≥0) : ℝ) (s : ℝ) *
          (σ' (X s ω') * Y₁ (etaLeft m s) ω')) 0 ω := h1
    have h2' : Y₂ 0 ω = F 0 ω + hW.itoIntegral (fun s ω' ↦
        volterraKernel α ((0 : ℝ≥0) : ℝ) (s : ℝ) *
          (σ' (X s ω') * Y₂ (etaLeft m s) ω')) 0 ω := h2
    have hi1' : hW.itoIntegral (fun s ω' ↦
        volterraKernel α ((0 : ℝ≥0) : ℝ) (s : ℝ) *
          (σ' (X s ω') * Y₁ (etaLeft m s) ω')) 0 ω = 0 := hi1
    have hi2' : hW.itoIntegral (fun s ω' ↦
        volterraKernel α ((0 : ℝ≥0) : ℝ) (s : ℝ) *
          (σ' (X s ω') * Y₂ (etaLeft m s) ω')) 0 ω = 0 := hi2
    rw [h1', h2', hi1', hi2']
  have hgrid : ∀ k : ℕ, ∀ t ≤ T, t ≤ ((k : ℝ≥0) / m) → Y₁ t =ᵐ[P] Y₂ t := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t ht htk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have ht0 : t = 0 := le_antisymm (by simpa using htk) zero_le; simpa [ht0] using hzero
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
        have hall_j : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (k' + 1),
            ((j : ℝ≥0) / m) ≤ T → Y₁ ((j : ℝ≥0) / m) ω = Y₂ ((j : ℝ≥0) / m) ω := by
          rw [eventually_all_finset]; intro j hj
          by_cases hjT : ((j : ℝ≥0) / m) ≤ T
          · filter_upwards [ih j (Finset.mem_range.mp hj) ((j : ℝ≥0) / m) hjT le_rfl] with ω hω _
            exact hω
          · exact .of_forall fun _ h ↦ absurd h hjT
        have hae_s : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
            volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω) * Y₁ (etaLeft m s) ω) =
            volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω) * Y₂ (etaLeft m s) ω) := by
          filter_upwards [hall_j] with ω hω s
          by_cases hst : (s : ℝ) < (t : ℝ)
          · have hst_nn : s ≤ t := by exact_mod_cast hst.le
            have hidx := idxLeft_le_of_le hm (hst_nn.trans htk)
            have hetaT : ((idxLeft m s : ℝ≥0) / m) ≤ T := by
              rw [← etaLeft_eq_idxLeft_div]; exact (etaLeft_le m s).trans (hst_nn.trans ht)
            rw [etaLeft_eq_idxLeft_div, hω (idxLeft m s) (Finset.mem_range.mpr (by omega)) hetaT]
          · simp [volterraKernel_def, hst]
        have hbi₁ := bi_discrete_rhs (m := m) hα_lo hσ hσ' hX_pred hY₁.stronglyPredictable
          hY₁.memLp_two hM₁ ht
        have hpred₂ : IsStronglyPredictable 𝒢 (fun s ω' ↦
            volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * Y₂ (etaLeft m s) ω')) :=
          isStronglyPredictable_time_mul
            ((measurable_volterraKernel α (t : ℝ)).comp NNReal.continuous_coe.measurable)
            ((isPred_deriv_ls hσ hσ' hX_pred).mul
              (isStronglyPredictable_etaLeft_comp hY₂.stronglyPredictable.stronglyAdapted m))
        have hind := hW.itoIntegral_congr_indist hcW hbi₁ hpred₂
          (fun T' ↦ ae_prod_timeMeasure_ls T' hae_s)
        filter_upwards [hY₁.eq_ae t ht, hY₂.eq_ae t ht, hind.ae_eq_eval t] with ω h1 h2 hi
        linarith [h1, h2, hi]
  intro t ht; obtain ⟨k, hk⟩ := exists_nat_ge (t * m)
  exact hgrid k t ht ((le_div_iff₀ (Nat.cast_pos.mpr hm)).mpr hk)

private lemma indicator_Ioc_min_eq_if {Ω : Type*} {m j : ℕ} {t s : ℝ≥0} {α : ℝ}
    {σ' : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ} {ω' : Ω} :
    Set.indicator (Set.Ioc ((j : ℝ) / m) (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / m)))
      (fun _ ↦ volterraKernel α (t : ℝ) (s : ℝ) * σ' (X s ω')) (s : ℝ) =
    if ((j : ℝ≥0) / m) < s ∧ s ≤ (((j + 1 : ℕ) : ℝ≥0) / m) then
      volterraKernel α (t : ℝ) (s : ℝ) * σ' (X s ω') else 0 := by
  by_cases hst : (s : ℝ) < (t : ℝ)
  · have h1 : ((j : ℝ) / m) < (s : ℝ) ↔ ((j : ℝ≥0) / m) < s := by rw [← NNReal.coe_lt_coe]; simp
    have h2 : (s : ℝ) ≤ (((j + 1 : ℕ) : ℝ) / m) ↔ s ≤ (((j + 1 : ℕ) : ℝ≥0) / m) := by
      rw [← NNReal.coe_le_coe]; simp
    simp only [Set.indicator, Set.mem_Ioc, le_min_iff, hst.le, true_and, h1, h2]
  · simp [volterraKernel_def, hst]

private lemma bi_volterra_deriv_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X) (t : ℝ≥0) :
    BrownianIntegrable 𝒢 P (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * σ' (X s ω')) := by
  have hG_pred := isPred_deriv_ls hσ hσ' hX_pred
  have hnorm : ∀ s : ℝ≥0, ∀ ω, ‖σ' (X s ω)‖ ≤ (L : ℝ) := fun s ω ↦ by
    rw [Real.norm_eq_abs]; exact abs_deriv_le_of_lipschitz hσ (hσ' _)
  exact bi_volterra_mul_ls hα_lo hG_pred
    (fun s _ ↦ MemLp.of_bound ((hG_pred.stronglyAdapted s).mono (𝒢.le s)).aestronglyMeasurable
      (L : ℝ) (ae_of_all P (hnorm s)))
    (fun s _ ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eLpNorm_le_of_ae_bound ((hG_pred.stronglyAdapted s).mono
        (𝒢.le s)).aestronglyMeasurable (ae_of_all P (hnorm s))).trans
        (by simp))).trans_eq (ENNReal.toReal_ofReal L.coe_nonneg))
    le_rfl

private lemma bi_indicator_Ioc_volterra_deriv_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (a b t : ℝ≥0) {ξ : Ω → ℝ} (hξ_sm : StronglyMeasurable[𝒢 a] ξ) (hξ_lp : MemLp ξ 2 P) :
    BrownianIntegrable 𝒢 P (fun s ω' ↦
      if a < s ∧ s ≤ b then volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * ξ ω') else 0) := by
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hG_pred : IsStronglyPredictable 𝒢
      (fun s ω ↦ σ' (X s ω) * (if a < s ∧ s ≤ b then ξ ω else 0)) :=
    (isPred_deriv_ls hσ hσ' hX_pred).mul (isPred_indicator_Ioc_ls a b hξ_sm)
  have hG_bd : ∀ s ≤ t,
      MemLp (fun ω ↦ σ' (X s ω) * (if a < s ∧ s ≤ b then ξ ω else 0)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * (if a < s ∧ s ≤ b then ξ ω else 0)) (2 * 1 : ℕ) P).toReal ≤
        (L : ℝ) * (eLpNorm ξ (2 * 1 : ℕ) P).toReal := fun s _ ↦
    deriv_mul_memLp_ls hσ hσ' hG_pred
      (by by_cases hs : a < s ∧ s ≤ b
          · simp only [hs, and_self, ↓reduceIte]; exact h2 ▸ hξ_lp
          · simp only [hs, ↓reduceIte]; exact memLp_const (0 : ℝ))
      (by by_cases hs : a < s ∧ s ≤ b
          · simp [hs]
          · simp [hs, ENNReal.toReal_nonneg])
  have hfn : (fun s ω' ↦ if a < s ∧ s ≤ b then volterraKernel α (t : ℝ) (s : ℝ) *
      (σ' (X s ω') * ξ ω') else 0) =
      fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * (if a < s ∧ s ≤ b then ξ ω' else 0)) := by
    ext s ω'; split_ifs <;> ring
  rw [hfn]
  exact bi_volterra_mul_ls hα_lo hG_pred (fun s hs ↦ (hG_bd s hs).1)
    (fun s hs ↦ (hG_bd s hs).2) le_rfl

private lemma itoIntegral_mul_gridStep_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (m j : ℕ) (t : ℝ≥0)
    {ξ : Ω → ℝ} (hξ_sm : StronglyMeasurable[𝒢 ((j : ℝ≥0) / m)] ξ) (hξ_lp : MemLp ξ 2 P) :
    hW.itoIntegral (fun s ω' ↦
      if ((j : ℝ≥0) / m) < s ∧ s ≤ (((j + 1 : ℕ) : ℝ≥0) / m) then
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * ξ ω') else 0) t =ᵐ[P]
    fun ω ↦ ξ ω * gridStepIntegral hW m j α σ' X t ω := by
  let a : ℝ≥0 := (j : ℝ≥0) / m
  let b : ℝ≥0 := ((j + 1 : ℕ) : ℝ≥0) / m
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) zero_le
  let H_t : ℝ≥0 → Ω → ℝ := fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * σ' (X s ω')
  have hHt_bi : BrownianIntegrable 𝒢 P H_t := bi_volterra_deriv_ls hα_lo hσ hσ' hX_pred t
  have hfn_eq : (fun s ω' ↦ if a < s ∧ s ≤ b then
      volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * ξ ω') else 0) =
      fun u ω' ↦ if a < u ∧ u ≤ b then ξ ω' * H_t u ω' else 0 := by
    ext s ω'; dsimp only [H_t]; split_ifs <;> ring
  have hξH_bi : BrownianIntegrable 𝒢 P
      (fun u ω' ↦ if a < u ∧ u ≤ b then ξ ω' * H_t u ω' else 0) :=
    hfn_eq ▸ bi_indicator_Ioc_volterra_deriv_mul hα_lo hσ hσ' hX_pred a b t hξ_sm hξ_lp
  have h1_ind := (hW.itoIntegral_mul_indicator_Ioc_indist hcW hHt_bi hab
    (a := fun _ ↦ (1 : ℝ)) (C := 1) stronglyMeasurable_const (fun _ ↦ by norm_num)).ae_eq_eval t
  have hgrid_eq : gridStepIntegral hW m j α σ' X t =
      hW.itoIntegral (fun u ω ↦ if a < u ∧ u ≤ b then H_t u ω else 0) t := by
    ext ω; rw [gridStepIntegral_def]; congr 1; ext s ω'; exact indicator_Ioc_min_eq_if
  have hloc_ξ := (hW.localItoIntegral_mul_indicator_Ioc_indist hcW hHt_bi.locallyBrownianIntegrable
    hab hξ_sm).ae_eq_eval t
  have hloc_eq1 := (hW.localItoIntegral_eq_itoIntegral_indist hcW hξH_bi).ae_eq_eval t
  have hloc_eq2b := (hW.localItoIntegral_eq_itoIntegral_indist hcW hHt_bi).ae_eq_eval (min t b)
  have hloc_eq2a := (hW.localItoIntegral_eq_itoIntegral_indist hcW hHt_bi).ae_eq_eval (min t a)
  rw [hfn_eq]
  filter_upwards [hloc_ξ, hloc_eq1, hloc_eq2b, hloc_eq2a, h1_ind] with ω h1 h2 hb ha hgrid
  have hg : gridStepIntegral hW m j α σ' X t ω =
      hW.itoIntegral H_t (min t b) ω - hW.itoIntegral H_t (min t a) ω := by
    rw [hgrid_eq]; simpa only [Set.mem_Ioc, one_mul] using hgrid
  rw [← h2, h1, hb, ha, ← hg]

private lemma brownianIntegrable_finset_sum_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} (s : Finset ℕ) (H : ℕ → ℝ≥0 → Ω → ℝ)
    (hH : ∀ j ∈ s, BrownianIntegrable 𝒢 P (H j)) :
    BrownianIntegrable 𝒢 P (fun u ω ↦ ∑ j ∈ s, H j u ω) := by
  classical
  have hz : BrownianIntegrable 𝒢 P (fun _ _ ↦ (0 : ℝ)) := ⟨stronglyMeasurable_const, fun _ ↦ by
    have h0 : Function.uncurry (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) = 0 := by ext _; rfl
    rw [h0]; exact MemLp.zero⟩
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using hz
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hH a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hH j (Finset.mem_insert_of_mem hj))

private lemma itoIntegral_finset_sum_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset ℕ) (H : ℕ → ℝ≥0 → Ω → ℝ)
    (hH : ∀ j ∈ s, BrownianIntegrable 𝒢 P (H j)) (t : ℝ≥0) :
    hW.itoIntegral (fun u ω ↦ ∑ j ∈ s, H j u ω) t =ᵐ[P]
      fun ω ↦ ∑ j ∈ s, hW.itoIntegral (H j) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show (fun (u : ℝ≥0) (ω : Ω) ↦ ∑ j ∈ (∅ : Finset ℕ), H j u ω) = 0 from by
      ext u ω; simp only [Finset.sum_empty, Pi.zero_apply]]
    filter_upwards [(hW.itoIntegral_zero_indist hcW).ae_eq_eval t] with ω hω
    have hω' : hW.itoIntegral 0 t ω = (0 : ℝ) := hω
    rw [Finset.sum_empty, hω']
  | insert a s ha ih =>
    have hadd := (hW.itoIntegral_add_indist hcW (hH a (Finset.mem_insert_self a s))
      (brownianIntegrable_finset_sum_ls s H
        (fun j hj ↦ hH j (Finset.mem_insert_of_mem hj)))).ae_eq_eval t
    filter_upwards [hadd, ih (fun j hj ↦ hH j (Finset.mem_insert_of_mem hj))] with ω h1 h2
    simp only [Finset.sum_insert ha]
    rw [show (fun u ω' ↦ H a u ω' + ∑ j ∈ s, H j u ω') = H a + fun u ω' ↦ ∑ j ∈ s, H j u ω'
      from rfl]
    exact h1.trans (by dsimp only [Pi.add_apply]; rw [h2])

private lemma isPred_indicator_Ioi_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} (a : ℝ≥0) {ξ : Ω → ℝ} (hξ : StronglyMeasurable[𝒢 a] ξ) :
    IsStronglyPredictable 𝒢 (fun s ω ↦ if a < s then ξ ω else 0) := by
  classical
  refine measurable_predictable_stronglyMeasurable 𝒢
    (fun p : ℝ≥0 × Ω ↦ if a < p.1 then ξ p.2 else 0) fun A hA ↦ ?_
  rw [show (fun p : ℝ≥0 × Ω ↦ if a < p.1 then ξ p.2 else 0) ⁻¹' A =
      (Ioi a ×ˢ (ξ ⁻¹' A)) ∪ (if (0 : ℝ) ∈ A then (Ioi a ×ˢ Set.univ)ᶜ else ∅) from by
    ext p; simp only [mem_preimage, mem_union, mem_prod, mem_Ioi]
    by_cases h1 : a < p.1 <;> by_cases h2 : (0 : ℝ) ∈ A <;> simp [h1, h2]]
  refine @MeasurableSet.union (ℝ≥0 × Ω) 𝒢.predictable _ _
    (measurableSet_predictable_Ioi_prod (hξ.measurable hA)) ?_
  by_cases h0 : (0 : ℝ) ∈ A
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    exact (measurableSet_predictable_Ioi_prod (𝓕 := 𝒢) (i := a) MeasurableSet.univ).compl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    exact @MeasurableSet.empty (ℝ≥0 × Ω) 𝒢.predictable

private lemma gridStepIntegral_eq_zero_ae_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal 𝒢 W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (m j : ℕ) (α : ℝ) (σ' : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) {t : ℝ≥0}
    (ht : t ≤ ((j : ℝ≥0) / m)) :
    gridStepIntegral hW m j α σ' X t =ᵐ[P] 0 := by
  have h0 : gridStepIntegral hW m j α σ' X t = hW.itoIntegral 0 t := by
    ext ω; rw [gridStepIntegral_def]; congr 1; ext s ω'
    have htr : (t : ℝ) ≤ (j : ℝ) / m := by exact_mod_cast ht
    have hIoc : Set.Ioc ((j : ℝ) / m) (min (t : ℝ) (((j + 1 : ℕ) : ℝ) / m)) = ∅ := by
      ext x; simp only [Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hx; exact lt_of_le_of_lt (min_le_left _ _) (htr.trans_lt hx)
    rw [hIoc, Set.indicator_empty]; rfl
  rw [h0]; exact (hW.itoIntegral_zero_indist hcW).ae_eq_eval t

private lemma exists_gridStepIntegral_mod_ls {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X) (m j : ℕ) :
    ∃ I_mod : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝒢 I_mod ∧
      (∀ t ≤ T, I_mod t =ᵐ[P] gridStepIntegral hW m j α σ' X t) := by
  obtain ⟨k₀, hk₀, hq⟩ := exists_k0_ls hα_lo 1
  obtain ⟨C_V, _, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hcW hα_lo hα_hi
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦
    if ((j : ℝ≥0) / m) < s ∧ s ≤ (((j + 1 : ℕ) : ℝ≥0) / m) then σ' (X s ω) else 0
  have hG_pred : IsStronglyPredictable 𝒢 G := by
    rw [show G = fun s ω ↦
        (if ((j : ℝ≥0) / m) < s ∧ s ≤ (((j + 1 : ℕ) : ℝ≥0) / m) then (1 : ℝ) else 0) *
          σ' (X s ω) from by
      ext s ω; by_cases h : ((j : ℝ≥0) / m) < s ∧ s ≤ (((j + 1 : ℕ) : ℝ≥0) / m) <;> simp [G, h]]
    exact (isPred_indicator_Ioc_ls _ _ stronglyMeasurable_const).mul
      (isPred_deriv_ls hσ hσ' hX_pred)
  have hG_bd : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ≥0, MemLp (G s) (2 * k : ℕ) P ∧
      (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ (L : ℝ) := fun k _ s ↦ by
    have hsm : AEStronglyMeasurable (G s) P :=
      ((hG_pred.stronglyAdapted s).mono (𝒢.le s)).aestronglyMeasurable
    have hnorm : ∀ ω, ‖G s ω‖ ≤ (L : ℝ) := fun ω ↦ by
      rw [Real.norm_eq_abs]; dsimp only [G]
      split_ifs
      · exact abs_deriv_le_of_lipschitz hσ (hσ' _)
      · simpa only [abs_zero] using L.coe_nonneg
    refine ⟨MemLp.of_bound hsm (L : ℝ) (ae_of_all P hnorm), ?_⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((eLpNorm_le_of_ae_bound hsm (ae_of_all P hnorm)).trans
        (by simp))).trans_eq (ENNReal.toReal_ofReal L.coe_nonneg)
  have hgrid_eq : ∀ t : ℝ≥0, gridStepIntegral hW m j α σ' X t =
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := fun t ↦ by
    ext ω; rw [gridStepIntegral_def]; congr 1; ext s ω'
    rw [indicator_Ioc_min_eq_if]; dsimp only [G]; split_ifs <;> ring
  have hI_adapt : StronglyAdapted 𝒢 (gridStepIntegral hW m j α σ' X) := fun t ↦ by
    rw [hgrid_eq t]
    exact (hW.isStronglyPredictable_itoIntegral hcW (bi_volterra_mul_ls hα_lo hG_pred
      (fun s _ ↦ (hG_bd 1 le_rfl s).1) (fun s _ ↦ (hG_bd 1 le_rfl s).2)
      (T := t) le_rfl)).stronglyAdapted t
  have hI_lp : ∀ t ≤ T, MemLp (gridStepIntegral hW m j α σ' X t) (2 * k₀ : ℕ) P := fun t ht ↦ by
    rw [hgrid_eq t]
    exact (memLp_volterraIto_ls hW hcW hα_lo hk₀ hG_pred (fun s _ ↦ (hG_bd k₀ hk₀ s).1)
      L.coe_nonneg (fun s _ ↦ (hG_bd k₀ hk₀ s).2) ht).1
  let C_step : ℝ≥0 := ⟨Real.sqrt (k₀ * (2 * k₀ - 1)) * (L : ℝ) * Real.sqrt C_V, by positivity⟩
  have hI_inc : ∀ s t : ℝ≥0, s ≤ t → t ≤ T →
      (eLpNorm (fun ω ↦ gridStepIntegral hW m j α σ' X t ω -
          gridStepIntegral hW m j α σ' X s ω) (2 * k₀ : ℕ) P).toReal ≤
        (C_step : ℝ) * ((t : ℝ) - (s : ℝ)) ^ (α + 1 / 2) := fun s t hst _ ↦ by
    simp_rw [hgrid_eq]
    exact hker_V hk₀ hst hG_pred (fun r _ ↦ (hG_bd k₀ hk₀ r).1) L.coe_nonneg
      (fun r _ ↦ (hG_bd k₀ hk₀ r).2)
  exact (exists_stronglyPredictable_cont_mod_of_eLpNorm_sub_le hI_adapt hk₀ hq hI_lp hI_inc).imp
    fun _ h ↦ ⟨h.1, h.2.2⟩

private lemma sum_indicator_Ioc_eq_of_pos {Ω : Type*} {m K : ℕ} (hm : 0 < m)
    {t : ℝ≥0} (htK : t ≤ ((K + 1 : ℕ) : ℝ≥0) / m)
    (α : ℝ) (σ' : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (g : ℕ → Ω → ℝ) {s : ℝ≥0} (hs0 : 0 < s) (ω : Ω) :
    volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω) * g (idxLeft m s) ω) =
      ∑ j ∈ Finset.range (K + 1),
        if ((j : ℝ≥0) / m) < s ∧ s ≤ (((j + 1 : ℕ) : ℝ≥0) / m) then
          volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω) * g j ω) else 0 := by
  by_cases hst : (s : ℝ) < (t : ℝ)
  · have hidx_le : idxLeft m s ≤ K :=
    idxLeft_le_of_le hm ((by exact_mod_cast hst.le : s ≤ t).trans htK)
    have hm_r : (0 : ℝ≥0) < m := Nat.cast_pos.mpr hm
    have hceil_pos : 1 ≤ Nat.ceil (s * m) := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (mul_pos hs0 hm_r))
    have hmem_idx : ((idxLeft m s : ℝ≥0) / m) < s ∧ s ≤ (((idxLeft m s + 1 : ℕ) : ℝ≥0) / m) := by
      rw [show idxLeft m s = Nat.ceil (s * m) - 1 by simp [idxLeft_def, hm.ne', hs0.ne'],
        Nat.sub_add_cancel hceil_pos]
      refine ⟨(div_lt_iff₀ hm_r).mpr ?_, (le_div_iff₀ hm_r).mpr (Nat.le_ceil _)⟩
      rw [← NNReal.coe_lt_coe, NNReal.coe_natCast, NNReal.coe_mul, NNReal.coe_natCast,
        Nat.cast_sub hceil_pos, Nat.cast_one, sub_lt_iff_lt_add]
      exact_mod_cast Nat.ceil_lt_add_one (mul_nonneg hs0.le hm_r.le)
    rw [Finset.sum_eq_single (idxLeft m s)]
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem_idx h]
    · exact fun j _ hne ↦
        ite_eq_right_iff.mpr fun hmem ↦ absurd (idxLeft_eq_of_mem_Ioc hm hmem).symm hne
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le)) hnot
  · simp [volterraKernel_def, hst]

private lemma itoIntegral_node_sum_gridStep_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {m : ℕ} (hm : 0 < m) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (node : ℕ → Ω → ℝ) (hnode_sm : ∀ j : ℕ, StronglyMeasurable[𝒢 ((j : ℝ≥0) / m)] (node j))
    (hnode_lp : ∀ j : ℕ, MemLp (node j) 2 P)
    {K : ℕ} {t : ℝ≥0} (htK : t ≤ ((K + 1 : ℕ) : ℝ≥0) / m) :
    hW.itoIntegral (fun s ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * node (idxLeft m s) ω')) t =ᵐ[P]
      fun ω ↦ ∑ j ∈ Finset.range (K + 1),
        node j ω * gridStepIntegral hW m j α σ' X t ω := by
  let H_j : ℕ → ℝ≥0 → Ω → ℝ := fun j s ω' ↦
    if ((j : ℝ≥0) / m) < s ∧ s ≤ (((j + 1 : ℕ) : ℝ≥0) / m) then
      volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * node j ω') else 0
  have hH_bi : ∀ j ∈ Finset.range (K + 1), BrownianIntegrable 𝒢 P (H_j j) := fun j _ ↦
    bi_indicator_Ioc_volterra_deriv_mul hα_lo hσ hσ' hX_pred ((j : ℝ≥0) / m)
      (((j + 1 : ℕ) : ℝ≥0) / m) t (hnode_sm j) (hnode_lp j)
  have hsum_bi := brownianIntegrable_finset_sum_ls (Finset.range (K + 1)) H_j hH_bi
  have hbi_node : BrownianIntegrable 𝒢 P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * node (idxLeft m s) ω')) :=
    bi_volterra_deriv_mul_ls hα_lo hσ hσ' hX_pred (isPred_gridIndex_ls m hm node hnode_sm)
      (fun s _ ↦ hnode_lp _)
      (fun s hs ↦ Finset.single_le_sum (f := fun j ↦ (eLpNorm (node j) 2 P).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (idxLeft_le_nat_ceil hm hs))))
      le_rfl
  have hae_sum : hW.itoIntegral (fun s ω' ↦
      volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * node (idxLeft m s) ω')) t =ᵐ[P]
      hW.itoIntegral (fun s ω' ↦ ∑ j ∈ Finset.range (K + 1), H_j j s ω') t := by
    refine (hW.itoIntegral_congr_indist hcW hbi_node hsum_bi.isStronglyPredictable
      fun T' ↦ ?_).ae_eq_eval t
    refine ae_iff.mpr (measure_mono_null (fun p hp ↦ ?_) (by
      rw [Measure.prod_prod, timeMeasure_singleton_zero, zero_mul] :
      ((timeMeasure T').prod P) ({(0 : ℝ≥0)} ×ˢ (Set.univ : Set Ω)) = 0))
    by_cases hp0 : p.1 = 0
    · exact ⟨hp0, trivial⟩
    · exact absurd (sum_indicator_Ioc_eq_of_pos hm htK α σ' X node (pos_iff_ne_zero.mpr hp0) p.2) hp
  have hall_term : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range (K + 1),
      hW.itoIntegral (H_j j) t ω = node j ω * gridStepIntegral hW m j α σ' X t ω := by
    rw [eventually_all_finset]
    exact fun j _ ↦ itoIntegral_mul_gridStep_ae_eq hW hcW hα_lo hσ hσ' hX_pred m j t
      (hnode_sm j) (hnode_lp j)
  filter_upwards [hae_sum, itoIntegral_finset_sum_ae_eq hW hcW (Finset.range (K + 1)) H_j hH_bi t,
    hall_term] with ω h1 h2 h3
  rw [h1, h2]; exact Finset.sum_congr rfl fun j hj ↦ h3 j hj

private lemma discreteStep_node_props {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {m : ℕ} (hm : 0 < m) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X F : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (hF_pred : IsStronglyPredictable 𝒢 F) (hF_lp : ∀ t ≤ T, MemLp (F t) 2 P) :
    let F_node : ℕ → Ω → ℝ := fun k ω ↦
      if ((k : ℝ≥0) / m) ≤ T then F ((k : ℝ≥0) / m) ω else 0
    let recPrefix : ℕ → ℕ → Ω → ℝ := Nat.rec (fun _ ω ↦ F_node 0 ω) fun k prev j ω ↦
      if j ≤ k then prev j ω else
        F_node (k + 1) ω + hW.itoIntegral (fun s ω' ↦
          volterraKernel α ((((k + 1 : ℕ) : ℝ≥0) / m : ℝ≥0) : ℝ) (s : ℝ) *
            (σ' (X s ω') * prev (min (idxLeft m s) k) ω')) (((k + 1 : ℕ) : ℝ≥0) / m) ω
    ∀ k : ℕ,
      (∀ j ≤ k, StronglyMeasurable[𝒢 ((j : ℝ≥0) / m)] (recPrefix k j)) ∧
      (∀ j ≤ k, MemLp (recPrefix k j) 2 P) ∧
      (∀ d : ℕ, ∀ j ≤ k, recPrefix (k + d) j = recPrefix k j) := by
  intro F_node recPrefix k
  have hF_node_sm : ∀ j : ℕ, StronglyMeasurable[𝒢 ((j : ℝ≥0) / m)] (F_node j) := fun j ↦ by
    by_cases hj : ((j : ℝ≥0) / m) ≤ T
    · simpa [F_node, hj] using hF_pred.stronglyAdapted ((j : ℝ≥0) / m)
    · simpa [F_node, hj] using (stronglyMeasurable_const : StronglyMeasurable[𝒢 _] fun _ ↦ (0 : ℝ))
  have hF_node_lp : ∀ j : ℕ, MemLp (F_node j) 2 P := fun j ↦ by
    by_cases hj : ((j : ℝ≥0) / m) ≤ T
    · simpa [F_node, hj] using hF_lp ((j : ℝ≥0) / m) hj
    · simp [F_node, hj]
  have hagree : ∀ k d j : ℕ, j ≤ k → recPrefix (k + d) j = recPrefix k j := fun k d j hj ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      have hjk : j ≤ k + d := hj.trans (Nat.le_add_right k d)
      ext ω; change (if j ≤ k + d then recPrefix (k + d) j ω else _) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hjk h]; exact congrFun ih ω
  induction k with
  | zero =>
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun d j hj ↦ hagree 0 d j hj⟩
    · obtain rfl := Nat.eq_zero_of_le_zero hj; exact hF_node_sm 0
    · obtain rfl := Nat.eq_zero_of_le_zero hj; exact hF_node_lp 0
  | succ k ih =>
    rcases ih with ⟨ih_sm, ih_lp, _⟩
    let tk : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / m
    have hcoeff_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ recPrefix k (min (idxLeft m s) k) ω) :=
      isPred_gridIndex_ls m hm (fun j ↦ recPrefix k (min j k)) fun j ↦
        (ih_sm (min j k) (min_le_right j k)).mono
          (𝒢.mono (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left j k) zero_le))
    have hbi := bi_volterra_deriv_mul_ls hα_lo hσ hσ' hX_pred hcoeff_pred (T := tk)
      (fun s _ ↦ ih_lp (min (idxLeft m s) k) (min_le_right _ _))
      (M := ∑ j ∈ Finset.range (k + 1), (eLpNorm (recPrefix k j) 2 P).toReal)
      (fun s _ ↦ Finset.single_le_sum (f := fun j ↦ (eLpNorm (recPrefix k j) 2 P).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))) le_rfl
    have hstep_sm : StronglyMeasurable[𝒢 tk] (fun ω ↦ F_node (k + 1) ω + hW.itoIntegral
        (fun s ω' ↦ volterraKernel α (tk : ℝ) (s : ℝ) *
          (σ' (X s ω') * recPrefix k (min (idxLeft m s) k) ω')) tk ω) :=
      (hF_node_sm (k + 1)).add ((hW.isStronglyPredictable_itoIntegral hcW hbi).stronglyAdapted tk)
    have hstep_lp : MemLp (fun ω ↦ F_node (k + 1) ω + hW.itoIntegral
        (fun s ω' ↦ volterraKernel α (tk : ℝ) (s : ℝ) *
          (σ' (X s ω') * recPrefix k (min (idxLeft m s) k) ω')) tk ω) 2 P :=
      (hF_node_lp (k + 1)).add (hW.memLp_itoIntegral hcW hbi tk)
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, fun d j hj ↦ hagree (k + 1) d j hj⟩
    · change StronglyMeasurable[𝒢 ((j : ℝ≥0) / m)] (fun ω ↦ if j ≤ k then recPrefix k j ω else _)
      by_cases hjk : j ≤ k
      · simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hjk h] using ih_sm j hjk
      · obtain rfl : j = k + 1 := by omega
        simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h hjk] using hstep_sm
    · change MemLp (fun ω ↦ if j ≤ k then recPrefix k j ω else _) 2 P
      by_cases hjk : j ≤ k
      · simpa only [ite_eq_left_iff.mpr fun h ↦ absurd hjk h] using ih_lp j hjk
      · simpa only [ite_eq_right_iff.mpr fun h ↦ absurd h hjk] using hstep_lp

/-- Existence of a solution `Y_m` to `IsDiscreteVolterraSolution` on `[0, T]` with polynomial
representation `discreteVolterraEval` at every `t ≤ T` (`K = Nat.floor (m * T)`). -/
theorem exists_isDiscreteVolterraSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {𝒢 : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal 𝒢 W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {m : ℕ} (hm : 0 < m) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X F : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable 𝒢 X)
    (hF_pred : IsStronglyPredictable 𝒢 F) (hF_lp : ∀ t ≤ T, MemLp (F t) 2 P)
    {M_F : ℝ} (hF_le : ∀ t ≤ T, (eLpNorm (F t) 2 P).toReal ≤ M_F) :
    ∃ Y_m : ℝ≥0 → Ω → ℝ,
      IsDiscreteVolterraSolution 𝒢 P hW m α T σ' X F Y_m ∧
      let K : ℕ := Nat.floor ((m : ℝ) * (T : ℝ))
      ∀ t ≤ T, Y_m t =ᵐ[P] fun ω ↦
        discreteVolterraEval K
          (fun j : Fin (K + 1) ↦ F ((j.1 : ℝ≥0) / m) ω)
          (fun i j : Fin (K + 1) ↦
            gridStepIntegral hW m j.1 α σ' X ((i.1 : ℝ≥0) / m) ω)
          (F t ω)
          (fun j : Fin (K + 1) ↦ gridStepIntegral hW m j.1 α σ' X t ω) := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let K : ℕ := Nat.floor ((m : ℝ) * (T : ℝ))
  have hK_le : ∀ j : Fin (K + 1), ((j.1 : ℝ≥0) / m) ≤ T := fun j ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      div_le_iff₀ hm_r, mul_comm (T : ℝ)]
    exact (by exact_mod_cast Nat.lt_succ_iff.mp j.2 : (j.1 : ℝ) ≤ K).trans
      (Nat.floor_le (mul_nonneg hm_r.le T.coe_nonneg))
  have hT_le_K1 : T ≤ (((K + 1 : ℕ) : ℝ≥0) / m) := by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast,
      le_div_iff₀ hm_r, mul_comm (T : ℝ)]
    push_cast; exact (Nat.lt_floor_add_one ((m : ℝ) * (T : ℝ))).le
  let F_node : ℕ → Ω → ℝ := fun k ω ↦ if ((k : ℝ≥0) / m) ≤ T then F ((k : ℝ≥0) / m) ω else 0
  let recPrefix : ℕ → ℕ → Ω → ℝ := Nat.rec (fun _ ω ↦ F_node 0 ω) fun k prev j ω ↦
    if j ≤ k then prev j ω else
      F_node (k + 1) ω + hW.itoIntegral (fun s ω' ↦
        volterraKernel α ((((k + 1 : ℕ) : ℝ≥0) / m : ℝ≥0) : ℝ) (s : ℝ) *
          (σ' (X s ω') * prev (min (idxLeft m s) k) ω')) (((k + 1 : ℕ) : ℝ≥0) / m) ω
  have hprops := discreteStep_node_props hW hcW hm hα_lo hσ hσ' hX_pred hF_pred hF_lp
  let node : ℕ → Ω → ℝ := fun j ω ↦ recPrefix j j ω
  have hnode_eq : ∀ k j : ℕ, j ≤ k → recPrefix k j = node j := fun k j hjk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk; exact (hprops j).2.2 d j le_rfl
  have hnode_sm : ∀ j : ℕ, StronglyMeasurable[𝒢 ((j : ℝ≥0) / m)] (node j) :=
    fun j ↦ (hprops j).1 j le_rfl
  have hnode_lp : ∀ j : ℕ, MemLp (node j) 2 P := fun j ↦ (hprops j).2.1 j le_rfl
  have hM_node : ∀ t : ℝ≥0, ∃ M_n : ℝ, 0 ≤ M_n ∧ ∀ s ≤ t,
      MemLp (fun ω ↦ node (idxLeft m s) ω) 2 P ∧
      (eLpNorm (fun ω ↦ node (idxLeft m s) ω) 2 P).toReal ≤ M_n := fun t ↦
    ⟨∑ j ∈ Finset.range (Nat.ceil (t * m) + 1), (eLpNorm (node j) 2 P).toReal,
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, fun s hs ↦ ⟨hnode_lp _,
        Finset.single_le_sum (f := fun j ↦ (eLpNorm (node j) 2 P).toReal)
          (fun _ _ ↦ ENNReal.toReal_nonneg)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (idxLeft_le_nat_ceil hm hs)))⟩⟩
  have hbi_node : ∀ t : ℝ≥0, BrownianIntegrable 𝒢 P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * node (idxLeft m s) ω')) :=
    fun t ↦ by
      obtain ⟨M_n, _, hMn⟩ := hM_node t
      exact bi_volterra_deriv_mul_ls hα_lo hσ hσ' hX_pred (isPred_gridIndex_ls m hm node hnode_sm)
        (fun s hs ↦ (hMn s hs).1) (fun s hs ↦ (hMn s hs).2) le_rfl
  have hnode_step_ito : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ≥0) / m ≤ T →
      let tk : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / m
      node (k + 1) =ᵐ[P] fun ω ↦ F tk ω + hW.itoIntegral (fun s ω' ↦
        volterraKernel α (tk : ℝ) (s : ℝ) * (σ' (X s ω') * node (idxLeft m s) ω')) tk ω := by
    intro k hkT tk
    have hae_s : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        volterraKernel α (tk : ℝ) (s : ℝ) * (σ' (X s ω) * node (idxLeft m s) ω) =
        volterraKernel α (tk : ℝ) (s : ℝ) *
          (σ' (X s ω) * recPrefix k (min (idxLeft m s) k) ω) :=
      .of_forall fun ω s ↦ by
        by_cases hst : (s : ℝ) < (tk : ℝ)
        · have hidx : idxLeft m s ≤ k := idxLeft_le_of_le hm (by exact_mod_cast hst.le)
          rw [min_eq_left hidx, hnode_eq k (idxLeft m s) hidx]
        · simp [volterraKernel_def, hst]
    have hpred2 : IsStronglyPredictable 𝒢 (fun s ω' ↦
        volterraKernel α (tk : ℝ) (s : ℝ) *
          (σ' (X s ω') * recPrefix k (min (idxLeft m s) k) ω')) :=
      isStronglyPredictable_time_mul
        ((measurable_volterraKernel α (tk : ℝ)).comp NNReal.continuous_coe.measurable)
        ((isPred_deriv_ls hσ hσ' hX_pred).mul (isPred_gridIndex_ls m hm
          (fun j ↦ recPrefix k (min j k)) fun j ↦
            ((hprops k).1 (min j k) (min_le_right j k)).mono
              (𝒢.mono (div_le_div_of_nonneg_right (by exact_mod_cast min_le_left j k) zero_le))))
    filter_upwards [(hW.itoIntegral_congr_indist hcW (hbi_node tk) hpred2
      (fun T' ↦ ae_prod_timeMeasure_ls T' hae_s)).ae_eq_eval tk] with ω hi
    have hns : node (k + 1) ω = F tk ω + hW.itoIntegral (fun s ω' ↦
        volterraKernel α (tk : ℝ) (s : ℝ) *
          (σ' (X s ω') * recPrefix k (min (idxLeft m s) k) ω')) tk ω := by
      dsimp only [node]; change (if k + 1 ≤ k then _ else _) = _
      rw [ite_eq_right_iff.mpr (by omega),
        show F_node (k + 1) ω = F tk ω from ite_eq_left_iff.mpr fun h ↦ absurd hkT h]
    rw [hns, hi]
  choose I_mod hI_mod_pred hI_mod_ae using fun j : Fin (K + 1) ↦
    exists_gridStepIntegral_mod_ls hW hcW hα_lo hα_hi hσ hσ' hX_pred m j.1
  let J : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∑ j : Fin (K + 1), (if ((j.1 : ℝ≥0) / m) < t then node j.1 ω else 0) * I_mod j t ω
  let Y_m : ℝ≥0 → Ω → ℝ := fun t ω ↦ F t ω + J t ω
  have hJ_pred : IsStronglyPredictable 𝒢 J := by
    have hpred_fin : ∀ s : Finset (Fin (K + 1)), IsStronglyPredictable 𝒢 (fun t ω ↦
        ∑ j ∈ s, (if ((j.1 : ℝ≥0) / m) < t then node j.1 ω else 0) * I_mod j t ω) := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [show (fun (t : ℝ≥0) (ω : Ω) ↦ ∑ j ∈ (∅ : Finset (Fin (K + 1))),
            (if ((j.1 : ℝ≥0) / m) < t then node j.1 ω else 0) * I_mod j t ω) =
            fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) from by ext t ω; simp]
        exact stronglyMeasurable_const
      | insert a s ha ih =>
        rw [show (fun t ω ↦ ∑ j ∈ insert a s,
            (if ((j.1 : ℝ≥0) / m) < t then node j.1 ω else 0) * I_mod j t ω) =
            fun t ω ↦ (if ((a.1 : ℝ≥0) / m) < t then node a.1 ω else 0) * I_mod a t ω +
              ∑ j ∈ s, (if ((j.1 : ℝ≥0) / m) < t then node j.1 ω else 0) * I_mod j t ω from by
          ext t ω; exact Finset.sum_insert ha]
        exact ((isPred_indicator_Ioi_ls ((a.1 : ℝ≥0) / m) (hnode_sm a.1)).mul
          (hI_mod_pred a)).add ih
    exact hpred_fin Finset.univ
  have hY_pred : IsStronglyPredictable 𝒢 Y_m := hF_pred.add hJ_pred
  have hJ_ae_ito : ∀ t ≤ T, J t =ᵐ[P] hW.itoIntegral (fun s ω' ↦
      volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * node (idxLeft m s) ω')) t := fun t ht ↦ by
    have hall_term : ∀ᵐ ω ∂P, ∀ j : Fin (K + 1),
        (if ((j.1 : ℝ≥0) / m) < t then node j.1 ω else 0) * I_mod j t ω =
          node j.1 ω * gridStepIntegral hW m j.1 α σ' X t ω :=
      ae_all_iff.mpr fun j ↦ by
        by_cases hjt : ((j.1 : ℝ≥0) / m) < t
        · filter_upwards [hI_mod_ae j t ht] with ω hI
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hjt h, hI]
        · filter_upwards [gridStepIntegral_eq_zero_ae_ls hW hcW m j.1 α σ' X (le_of_not_gt hjt)]
            with ω h0
          have h0' : gridStepIntegral hW m j.1 α σ' X t ω = 0 := h0
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjt, h0', zero_mul, mul_zero]
    filter_upwards [itoIntegral_node_sum_gridStep_ae_eq hW hcW hm hα_lo hσ hσ' hX_pred
      node hnode_sm hnode_lp (ht.trans hT_le_K1), hall_term] with ω h1 h2
    rw [h1]; change ∑ j : Fin (K + 1), _ = ∑ j ∈ Finset.range (K + 1), _
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ node j ω * gridStepIntegral hW m j α σ' X t ω)]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hJ_lp_bd : ∃ M_J : ℝ, ∀ t ≤ T, MemLp (J t) 2 P ∧ (eLpNorm (J t) 2 P).toReal ≤ M_J := by
    obtain ⟨M_n, hM_n_nn, hMn⟩ := hM_node T
    have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
    have hG_pred : IsStronglyPredictable 𝒢 (fun s ω ↦ σ' (X s ω) * node (idxLeft m s) ω) :=
      (isPred_deriv_ls hσ hσ' hX_pred).mul (isPred_gridIndex_ls m hm node hnode_sm)
    let M_tot : ℝ := Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) * ((L : ℝ) * M_n) *
      Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1))
    refine ⟨M_tot, fun t ht ↦ ?_⟩
    have hbd_G : ∀ s ≤ T, MemLp (fun ω ↦ σ' (X s ω) * node (idxLeft m s) ω) (2 * 1 : ℕ) P ∧
        (eLpNorm (fun ω ↦ σ' (X s ω) * node (idxLeft m s) ω) (2 * 1 : ℕ) P).toReal ≤
          (L : ℝ) * M_n := fun s hs ↦
      deriv_mul_memLp_ls hσ hσ' hG_pred (h2 ▸ (hMn s hs).1) (h2 ▸ (hMn s hs).2)
    have hito_bd := memLp_volterraIto_ls hW hcW hα_lo (k := 1) le_rfl hG_pred
      (fun s hs ↦ (hbd_G s hs).1) (mul_nonneg L.coe_nonneg hM_n_nn)
      (fun s hs ↦ (hbd_G s hs).2) ht
    exact ⟨(h2 ▸ hito_bd.1).ae_eq (hJ_ae_ito t ht).symm,
      by rw [eLpNorm_congr_ae (hJ_ae_ito t ht), h2]; exact hito_bd.2⟩
  obtain ⟨M_J, hJ_bd⟩ := hJ_lp_bd
  have hY_lp : ∀ t ≤ T, MemLp (Y_m t) 2 P := fun t ht ↦ (hF_lp t ht).add (hJ_bd t ht).1
  have hY_le : ∃ M_Y : ℝ, ∀ t ≤ T, (eLpNorm (Y_m t) 2 P).toReal ≤ M_Y :=
    ⟨max M_F 0 + max M_J 0, fun t ht ↦
      (eLpNorm_add_toReal_le one_le_two (hF_lp t ht) (hJ_bd t ht).1).trans
        (add_le_add ((hF_le t ht).trans (le_max_left _ _))
          ((hJ_bd t ht).2.trans (le_max_left _ _)))⟩
  have hY_node : ∀ j : ℕ, ((j : ℝ≥0) / m) ≤ T → Y_m ((j : ℝ≥0) / m) =ᵐ[P] node j := fun j hjT ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hnode0 : node 0 = fun ω ↦ F 0 ω := by ext ω; simp [node, recPrefix, F_node]
      filter_upwards [hJ_ae_ito 0 bot_le, hW.itoIntegral_zero_ae_eq hcW (hbi_node 0)] with ω hJ0 hi0
      simp only [Y_m, show ((0 : ℕ) : ℝ≥0) / m = 0 by simp, hnode0, hJ0, hi0, Pi.zero_apply,
        add_zero]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
      let tk : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / m
      filter_upwards [hJ_ae_ito tk hjT, hnode_step_ito k hjT] with ω hJ hns
      change F tk ω + J tk ω = node (k + 1) ω; rw [hJ, ← hns]
  have hY_eq : ∀ t ≤ T, Y_m t =ᵐ[P] fun ω ↦ F t ω +
      hW.itoIntegral (fun s ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * Y_m (etaLeft m s) ω')) t ω := by
    intro t ht
    have hae_s : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω) * node (idxLeft m s) ω) =
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω) * Y_m (etaLeft m s) ω) := by
      filter_upwards [ae_all_iff.mpr fun j : Fin (K + 1) ↦ hY_node j.1 (hK_le j)] with ω hω s
      by_cases hst : (s : ℝ) < (t : ℝ)
      · have hidx_le : idxLeft m s ≤ K :=
          idxLeft_le_of_le hm ((by exact_mod_cast hst.le : s ≤ t).trans (ht.trans hT_le_K1))
        rw [etaLeft_eq_idxLeft_div, hω ⟨idxLeft m s, Nat.lt_succ_of_le hidx_le⟩]
      · simp [volterraKernel_def, hst]
    have hpred2 : IsStronglyPredictable 𝒢 (fun s ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * Y_m (etaLeft m s) ω')) :=
      isStronglyPredictable_time_mul
        ((measurable_volterraKernel α (t : ℝ)).comp NNReal.continuous_coe.measurable)
        ((isPred_deriv_ls hσ hσ' hX_pred).mul
          (isStronglyPredictable_etaLeft_comp hY_pred.stronglyAdapted m))
    filter_upwards [hJ_ae_ito t ht, (hW.itoIntegral_congr_indist hcW (hbi_node t) hpred2
      (fun T' ↦ ae_prod_timeMeasure_ls T' hae_s)).ae_eq_eval t] with ω hJ hi
    change F t ω + J t ω = F t ω + _; rw [hJ, hi]
  refine ⟨Y_m, ⟨hY_pred, hY_lp, hY_le, hY_eq⟩, fun t ht ↦ ?_⟩
  let F_grid : Ω → ℕ → ℝ := fun ω i ↦ if h : i < K + 1 then F ((i : ℝ≥0) / m) ω else 0
  let I_grid : Ω → ℕ → ℕ → ℝ := fun ω i j' ↦
    if hi : i < K + 1 then
      if hj : j' < K + 1 then gridStepIntegral hW m j' α σ' X ((i : ℝ≥0) / m) ω else 0
    else 0
  have hnode_grid : ∀ j : ℕ, j < K + 1 → node j =ᵐ[P] fun ω ↦
      discreteVolterraGridVal (F_grid ω) (I_grid ω) j := fun j hjK ↦ by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have hjT : ((j : ℝ≥0) / m) ≤ T := hK_le ⟨j, hjK⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · refine .of_forall fun ω ↦ ?_
        have hnode0 : node 0 ω = F 0 ω := by simp [node, recPrefix, F_node]
        dsimp only [F_grid]
        rw [hnode0, discreteVolterraGridVal_zero, dite_eq_left_iff.mpr fun h' ↦ absurd hjK h']
        simp
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
        let tk : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / m
        have hsum_ito := itoIntegral_node_sum_gridStep_ae_eq hW hcW hm hα_lo hσ hσ' hX_pred
          node hnode_sm hnode_lp (le_rfl : tk ≤ ((k + 1 : ℕ) : ℝ≥0) / m)
        have hall_ih : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (k + 1),
            node i ω = discreteVolterraGridVal (F_grid ω) (I_grid ω) i := by
          rw [eventually_all_finset]
          exact fun i hi ↦ ih i (Finset.mem_range.mp hi) ((Finset.mem_range.mp hi).trans hjK)
        filter_upwards [hnode_step_ito k hjT, hsum_ito, hall_ih] with ω hns h1 h2
        dsimp only [F_grid]; rw [hns, h1, discreteVolterraGridVal_succ,
          dite_eq_left_iff.mpr fun h' ↦ absurd hjK h']
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiK : i < K + 1 := (Finset.mem_range.mp hi).trans hjK
        rw [h2 i hi]; dsimp only [I_grid]; rw [dite_eq_left_iff.mpr fun h' ↦ absurd hjK h',
          dite_eq_left_iff.mpr fun h' ↦ absurd hiK h']
  have hall_grid0 : ∀ᵐ ω ∂P, ∀ j : Fin (K + 1),
      ¬ ((j.1 : ℝ≥0) / m) < t → gridStepIntegral hW m j.1 α σ' X t ω = 0 :=
    ae_all_iff.mpr fun j ↦ by
      by_cases hjt : ((j.1 : ℝ≥0) / m) < t
      · exact .of_forall fun _ h ↦ absurd hjt h
      · filter_upwards [gridStepIntegral_eq_zero_ae_ls hW hcW m j.1 α σ' X (le_of_not_gt hjt)]
          with ω h0 _; exact h0
  filter_upwards [ae_all_iff.mpr fun j : Fin (K + 1) ↦ hnode_grid j.1 j.2,
    ae_all_iff.mpr fun j : Fin (K + 1) ↦ hI_mod_ae j t ht, hall_grid0] with ω hng hIm h0
  change F t ω + ∑ j : Fin (K + 1),
      (if ((j.1 : ℝ≥0) / m) < t then node j.1 ω else 0) * I_mod j t ω =
    discreteVolterraEval K (fun j : Fin (K + 1) ↦ F ((j.1 : ℝ≥0) / m) ω)
      (fun i j : Fin (K + 1) ↦ gridStepIntegral hW m j.1 α σ' X ((i.1 : ℝ≥0) / m) ω)
      (F t ω) (fun j : Fin (K + 1) ↦ gridStepIntegral hW m j.1 α σ' X t ω)
  rw [discreteVolterraEval]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hIm j]
  by_cases hjt : ((j.1 : ℝ≥0) / m) < t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjt h, hng j]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjt, h0 j hjt, zero_mul, mul_zero]
end
end
end Papers.arxiv_2203_02460
