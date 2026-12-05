module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Canale, "Multipolar potentials and
   weighted Hardy inequalities", arXiv:2212.00835, https://arxiv.org/abs/2212.00835. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00835.Defs
public import Papers.arxiv_2212_00835.UnweightedRemainder

import PaperLib.Analysis.Sobolev.Hardy.Radial
import PaperLib.Analysis.Sobolev.WeightedSpace.GroundState
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weighted Multipolar Remainder Identities and Classical `div F` Formulations

Proves the weighted Bochner integrability estimates, exact weighted multipolar integral remainder
identities (`\label{identity 1}`, `\label{identity 2}`) for bounded compactly supported elements of
`WeightedH1 μ (⊤ : Opens E)`, and the classical `C¹` / test-function `div F` identities
(`\label{div F left}` and the sharp `-1`-coefficient repaired `\label{div F right}`) from
Section 2 of A. Canale, *Multipolar potentials and weighted Hardy inequalities*
(`arXiv:2212.00835v1`).

## Main declarations

* `Papers.arxiv_2212_00835.integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport`,
  `Papers.arxiv_2212_00835.integrable_multipolarPotential_mul_value_sq_of_bdd_compactSupport`,
  `Papers.arxiv_2212_00835.integrable_norm_gradient_sub_multipolarLogGrad_sq_of_bdd`,
  `Papers.arxiv_2212_00835.integrable_value_sq_mul_sqrt_inner_locWeakGrad_radial`,
  `Papers.arxiv_2212_00835.integrable_weightedMultipolarDrift_mul_value_sq_of_bdd_compactSupport`:
  weighted Bochner integrability on bounded compactly supported `WeightedH1 μ ⊤` functions.
* `Papers.arxiv_2212_00835.integral_norm_gradient_sq_eq_multipolar_remainder_raw`,
  `Papers.arxiv_2212_00835.integral_norm_gradient_sq_eq_multipolar_remainder`,
  `Papers.arxiv_2212_00835.integral_norm_gradient_sq_eq_optimal_multipolar_remainder`:
  exact weighted multipolar remainder identities (`\label{identity 1}`, `\label{identity 2}`).
* `Papers.arxiv_2212_00835.trace_fderiv_multipolarField_eq_div`,
  `Papers.arxiv_2212_00835.fderiv_multipolarField_inner_eq`,
  `Papers.arxiv_2212_00835.trace_fderiv_multipolarField_ae_eq_multipolarFieldDiv`,
  `Papers.arxiv_2212_00835.fderiv_multipolarField_inner_ae_eq_multipolarFieldCoordDeriv`,
  `Papers.arxiv_2212_00835.integral_multipolarFieldDiv_mul_sq_eq`,
  `Papers.arxiv_2212_00835.integral_multipolarFieldDiv_mul_sq_eq_repaired`:
  pointwise `C¹`, a.e. weak-gradient consistency, and integral test-function `div F` identities
  (`\label{div F left}` and repaired `\label{div F right}`).

## Source correspondence

* `main.tex` (`arXiv:2212.00835v1`, Section 2):
  * Eq. `\label{div F left}` (`L388–402`), partial derivative identity (`L421–424`), and
    `\label{div F right}` (`L446–462`, repaired):
    `trace_fderiv_multipolarField_eq_div`, `fderiv_multipolarField_inner_eq`,
    `trace_fderiv_multipolarField_ae_eq_multipolarFieldDiv`,
    `fderiv_multipolarField_inner_ae_eq_multipolarFieldCoordDeriv`,
    `integral_multipolarFieldDiv_mul_sq_eq`,
    `integral_multipolarFieldDiv_mul_sq_eq_repaired`.
  * Eq. `\label{identity 1}` (`L464–478`): `integral_norm_gradient_sq_eq_multipolar_remainder`.
  * Eq. `\label{identity 2}` (`L498–505`):
    `integral_norm_gradient_sq_eq_optimal_multipolar_remainder`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_00835

open Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace WeightedSobolev
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Weighted Bochner integrability for bounded compactly supported `WeightedH1` functions -/

section WeightedIntegrability

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma integrable_real_inner_of_memLp_two {ν : Measure E} {f g : E → E}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) ν := by
  have hdom : Integrable (fun x ↦ ‖f x‖ ^ 2 + ‖g x‖ ^ 2) ν :=
    (hf.integrable_norm_pow two_ne_zero).add (hg.integrable_norm_pow two_ne_zero)
  refine (hdom.const_mul (2⁻¹ : ℝ)).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs : |⟪f x, g x⟫_ℝ| ≤ ‖f x‖ * ‖g x‖ := abs_real_inner_le_norm _ _
  nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)]

variable [FiniteDimensional ℝ E] [BorelSpace E]

private lemma aestronglyMeasurable_volume_of_weightedH1_value {μ : E → ℝ}
    (hμ_meas : AEMeasurable μ volume) (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x)
    (ψ : WeightedH1 μ (⊤ : Opens E)) :
    AEStronglyMeasurable (WeightedH1.value ψ) volume := by
  have hf : AEStronglyMeasurable (WeightedH1.value ψ) (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (WeightedH1.value ψ)
  refine hf.mono_ac (Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_)
  rwa [measure_eq_zero_iff_ae_notMem, ← ae_weightedLebesgue_iff hμ_meas hμ_pos,
    ← measure_eq_zero_iff_ae_notMem]

/-- In dimension `3 ≤ Module.finrank ℝ E`, for `μ > 0` a.e. with `√μ ∈ W^{1,2}_loc(E)`, every
bounded compactly supported `ψ : WeightedH1 μ ⊤` has `ψ² / ‖· - x₀‖² ∈ L¹(E, weightedLebesgue μ)`.
-/
theorem integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    (x₀ : E) :
    Integrable (fun x ↦ WeightedH1.value ψ x ^ 2 / ‖x - x₀‖ ^ 2) (weightedLebesgue μ) := by
  set v : W1p volume (⊤ : Opens E) 2 :=
    WeightedH1.mulSqrtW1p hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp
  have hv_int : Integrable (fun x ↦ W1p.value v x ^ 2 / ‖x - x₀‖ ^ 2) volume :=
    w1pIntegrableValueSqDivNormSubSq hdim x₀ v
  have hv_val : ⇑(W1p.value v) =ᵐ[volume] fun x ↦ WeightedH1.value ψ x * √(μ x) :=
    WeightedH1.value_mulSqrtW1p_ae hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp
  rw [integrable_weightedLebesgue_iff hμ_meas.aestronglyMeasurable (hμ_pos.mono fun _ h ↦ h.le)]
  refine hv_int.congr ?_
  filter_upwards [hv_val, hμ_pos] with x hval hpos
  rw [hval, mul_pow, Real.sq_sqrt hpos.le, smul_eq_mul]; ring

/-- In dimension `3 ≤ Module.finrank ℝ E`, for `μ > 0` a.e. with `√μ ∈ W^{1,2}_loc(E)`, every
bounded compactly supported `ψ : WeightedH1 μ ⊤` satisfies
`multipolarPotential a * ψ² ∈ L¹(E, weightedLebesgue μ)`. -/
theorem integrable_multipolarPotential_mul_value_sq_of_bdd_compactSupport
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    {n : ℕ} (a : Fin n → E) :
    Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value ψ x ^ 2)
      (weightedLebesgue μ) := by
  set v : W1p volume (⊤ : Opens E) 2 :=
    WeightedH1.mulSqrtW1p hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp
  have hv_int : Integrable (fun x ↦ multipolarPotential a x * W1p.value v x ^ 2) volume :=
    w1pIntegrableMultipolarPotentialMulValueSq hdim a v
  have hv_val : ⇑(W1p.value v) =ᵐ[volume] fun x ↦ WeightedH1.value ψ x * √(μ x) :=
    WeightedH1.value_mulSqrtW1p_ae hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp
  rw [integrable_weightedLebesgue_iff hμ_meas.aestronglyMeasurable (hμ_pos.mono fun _ h ↦ h.le)]
  refine hv_int.congr ?_
  filter_upwards [hv_val, hμ_pos] with x hval hpos
  rw [hval, mul_pow, Real.sq_sqrt hpos.le, smul_eq_mul]; ring

private lemma memLp_value_smul_inv_norm_sub_sq_smul_weighted
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    (x₀ : E) :
    MemLp (fun x ↦ WeightedH1.value ψ x • ((‖x - x₀‖ ^ 2)⁻¹ • (x - x₀))) 2
      (weightedLebesgue μ) := by
  have hm_val : AEStronglyMeasurable (WeightedH1.value ψ) (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.aestronglyMeasurable (WeightedH1.value ψ)
  have hm_rad : Measurable (fun x : E ↦ (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)) :=
    (((continuous_id.sub continuous_const).norm.pow 2).measurable.inv).smul
      (continuous_id.sub continuous_const).measurable
  refine (memLp_two_iff_integrable_sq_norm (hm_val.smul hm_rad.aestronglyMeasurable)).mpr ?_
  refine (integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport
    hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp x₀).congr (Eventually.of_forall fun x ↦ ?_)
  change WeightedH1.value ψ x ^ 2 / ‖x - x₀‖ ^ 2 =
    ‖WeightedH1.value ψ x • ((‖x - x₀‖ ^ 2)⁻¹ • (x - x₀))‖ ^ 2
  rw [norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)), mul_pow, sq_abs]
  by_cases hx : x = x₀
  · subst hx; simp
  · have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
    field_simp [hp.ne']

private lemma memLp_sum_finset_weighted {μ : E → ℝ} {ι : Type*} (s : Finset ι) {f : ι → E → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 (weightedLebesgue μ)) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 (weightedLebesgue μ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
      have h1 := hf b (Finset.mem_insert_self b s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      refine (h1.add h2).ae_eq (Eventually.of_forall fun x ↦ ?_)
      simp [Finset.sum_insert hb]

/-- In dimension `3 ≤ Module.finrank ℝ E`, for `μ > 0` a.e. with `√μ ∈ W^{1,2}_loc(E)`, every
bounded compactly supported `ψ : WeightedH1 μ ⊤` has integrable weighted squared remainder
`‖∇ψ - ψ • multipolarLogGrad a β‖² ∈ L¹(E, weightedLebesgue μ)`. -/
theorem integrable_norm_gradient_sub_multipolarLogGrad_sq_of_bdd
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    {n : ℕ} (a : Fin n → E) (β : ℝ) :
    Integrable
      (fun x ↦ ‖WeightedH1.gradient ψ x - WeightedH1.value ψ x • multipolarLogGrad a β x‖ ^ 2)
      (weightedLebesgue μ) := by
  have hg : MemLp (WeightedH1.gradient ψ) 2 (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient ψ)
  have hsum : MemLp
      (fun x ↦ ∑ i : Fin n, β • (WeightedH1.value ψ x • ((‖x - a i‖ ^ 2)⁻¹ • (x - a i)))) 2
      (weightedLebesgue μ) :=
    memLp_sum_finset_weighted Finset.univ fun i _ ↦
      (memLp_value_smul_inv_norm_sub_sq_smul_weighted
        hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i)).const_smul β
  have hG : MemLp (fun x ↦ WeightedH1.value ψ x • multipolarLogGrad a β x) 2
      (weightedLebesgue μ) := by
    refine hsum.neg.ae_eq (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.neg_apply, multipolarLogGrad_def, smul_neg, neg_inj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul, div_eq_mul_inv]; congr 1; ring
  exact (hg.sub hG).integrable_norm_pow two_ne_zero

/-- In dimension `3 ≤ Module.finrank ℝ E`, for `μ > 0` a.e. with `√μ ∈ W^{1,2}_loc(E)`, every
bounded compactly supported `ψ : WeightedH1 μ ⊤` satisfies
`ψ² * √μ * ⟪∇_E(√μ), (‖· - x₀‖²)⁻¹ • (· - x₀)⟫ ∈ L¹(E, volume)`. -/
theorem integrable_value_sq_mul_sqrt_inner_locWeakGrad_radial
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    (x₀ : E) :
    Integrable
      (fun x ↦ WeightedH1.value ψ x ^ 2 * √(μ x) *
        ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ)
      volume := by
  set g_σ : E → E := locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y))
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hgK : MemLp (K.indicator g_σ) 2 volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).mpr
      (isLocallyMemLpOn_top_iff.mp hμ_sqrt.isLocallyMemLpOn_locWeakGrad K hK)
  have hm_rad : Measurable (fun x : E ↦ (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)) :=
    (((continuous_id.sub continuous_const).norm.pow 2).measurable.inv).smul
      (continuous_id.sub continuous_const).measurable
  set R_σ : E → E := fun x ↦ √(μ x) • ((‖x - x₀‖ ^ 2)⁻¹ • (x - x₀))
  have hR_meas : AEStronglyMeasurable R_σ (volume.restrict K) :=
    hμ_meas.sqrt.aestronglyMeasurable.restrict.smul hm_rad.aestronglyMeasurable
  have hR_K : MemLp R_σ 2 (volume.restrict K) := by
    refine (memLp_two_iff_integrable_sq_norm hR_meas).mpr ?_
    have hloc := (locallyIntegrable_div_norm_sub_sq_of_memW1pLoc_sqrt
      (hμ_pos.mono fun _ h ↦ h.le) hμ_sqrt hdim x₀).integrableOn_isCompact hK
    refine hloc.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae hμ_pos] with x hpos
    dsimp only [R_σ]
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (inv_nonneg.2 (sq_nonneg _)), mul_pow, Real.sq_sqrt hpos.le]
    by_cases hx : x = x₀
    · subst hx; simp
    · have hp : 0 < ‖x - x₀‖ := norm_sub_pos_iff.2 hx
      field_simp [hp.ne']
  have hRK : MemLp (K.indicator R_σ) 2 volume :=
    (memLp_indicator_iff_restrict hKm.nullMeasurableSet).mpr hR_K
  have hdom : Integrable (fun x ↦ M ^ 2 * ‖⟪K.indicator g_σ x, K.indicator R_σ x⟫_ℝ‖) volume :=
    (integrable_real_inner_of_memLp_two hgK hRK).norm.const_mul (M ^ 2)
  have hψ_meas := aestronglyMeasurable_volume_of_weightedH1_value hμ_meas hμ_pos ψ
  have hg_meas : AEStronglyMeasurable g_σ volume :=
    (hμ_sqrt.locallyIntegrableOn_locWeakGrad one_le_two).aestronglyMeasurable.mono_measure (by simp)
  have hm_target : AEStronglyMeasurable
      (fun x ↦ WeightedH1.value ψ x ^ 2 * √(μ x) *
        ⟪g_σ x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ) volume :=
    ((hψ_meas.pow 2).mul hμ_meas.sqrt.aestronglyMeasurable).mul
      (hg_meas.inner hm_rad.aestronglyMeasurable)
  refine hdom.mono' hm_target ?_
  filter_upwards [hM, hsupp] with x hxM hxsupp
  by_cases hxK : x ∈ K
  · have hsq_le : WeightedH1.value ψ x ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (WeightedH1.value ψ x)]; exact pow_le_pow_left₀ (abs_nonneg _) hxM 2
    have hpt : WeightedH1.value ψ x ^ 2 * √(μ x) * ⟪g_σ x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ =
        WeightedH1.value ψ x ^ 2 * ⟪K.indicator g_σ x, K.indicator R_σ x⟫_ℝ := by
      rw [indicator_of_mem hxK, indicator_of_mem hxK]; simp only [R_σ, real_inner_smul_right]; ring
    rw [hpt, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right hsq_le (norm_nonneg _)
  · rw [hxsupp hxK, zero_pow two_ne_zero, zero_mul, zero_mul, norm_zero]; positivity

private lemma weightedMultipolarDrift_mul_sq_mul_mu_eq_of_pos {n : ℕ} {μ : E → ℝ}
    (a : Fin n → E) (β K_μ t : ℝ) {x : E} (hx : 0 < μ x) :
    (weightedMultipolarDrift μ a β K_μ x * t ^ 2) * μ x =
      ∑ i : Fin n,
        (-(2 * β * (t ^ 2 * √(μ x) *
            ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) +
          β * K_μ * ((t ^ 2 / ‖x - a i‖ ^ 2) * μ x)) := by
  have hσ_ne : √(μ x) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  rw [weightedMultipolarDrift_def, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right]
  have h1 : 2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) * μ x =
      2 * √(μ x) * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ := by
    calc 2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) * μ x
        = 2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) *
            (√(μ x) * √(μ x)) := by rw [Real.mul_self_sqrt hx.le]
      _ = 2 * √(μ x) * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ := by
            field_simp [hσ_ne]
  calc -((β / ‖x - a i‖ ^ 2 *
          (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) - K_μ)) *
          t ^ 2 * μ x)
      = -((β * t ^ 2 * (‖x - a i‖ ^ 2)⁻¹) *
          (2 * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ / √(μ x) * μ x -
            K_μ * μ x)) := by simp only [div_eq_mul_inv]; ring
    _ = -((β * t ^ 2 * (‖x - a i‖ ^ 2)⁻¹) *
          (2 * √(μ x) * ⟪x - a i, locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x⟫_ℝ -
            K_μ * μ x)) := by rw [h1]
    _ = -(2 * β * (t ^ 2 * √(μ x) *
            ((‖x - a i‖ ^ 2)⁻¹ * ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, x - a i⟫_ℝ))) +
          β * K_μ * ((t ^ 2 / ‖x - a i‖ ^ 2) * μ x) := by
            rw [real_inner_comm]; simp only [div_eq_mul_inv]; ring

/-- In dimension `3 ≤ Module.finrank ℝ E`, for `μ > 0` a.e. with `√μ ∈ W^{1,2}_loc(E)`, every
bounded compactly supported `ψ : WeightedH1 μ ⊤` satisfies
`weightedMultipolarDrift μ a β K_μ * ψ² ∈ L¹(E, weightedLebesgue μ)`. -/
theorem integrable_weightedMultipolarDrift_mul_value_sq_of_bdd_compactSupport
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    {n : ℕ} (a : Fin n → E) (β K_μ : ℝ) :
    Integrable (fun x ↦ weightedMultipolarDrift μ a β K_μ x * WeightedH1.value ψ x ^ 2)
      (weightedLebesgue μ) := by
  have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := hμ_pos.mono fun _ h ↦ h.le
  rw [integrable_weightedLebesgue_iff hμ_meas.aestronglyMeasurable hμ_nn]
  have hsum_int : Integrable
      (fun x ↦ ∑ i : Fin n,
        (-(2 * β * (WeightedH1.value ψ x ^ 2 * √(μ x) *
            ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) +
          β * K_μ * ((WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) * μ x))) volume := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hi1 := (integrable_value_sq_mul_sqrt_inner_locWeakGrad_radial
      hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i)).const_mul (2 * β)
    have hi2_w := (integrable_weightedLebesgue_iff hμ_meas.aestronglyMeasurable hμ_nn).mp
      (integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport
        hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i))
    have hi2 : Integrable (fun x ↦ (WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) * μ x) volume :=
      hi2_w.congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
    exact hi1.neg.add (hi2.const_mul (β * K_μ))
  refine hsum_int.congr ?_
  filter_upwards [hμ_pos] with x hpos
  rw [smul_eq_mul, mul_comm (μ x),
    weightedMultipolarDrift_mul_sq_mul_mu_eq_of_pos a β K_μ (WeightedH1.value ψ x) hpos]

end WeightedIntegrability

/-! ### Exact weighted multipolar integral remainder identities -/

section WeightedRemainder

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma integrable_two_mul_value_inner_gradient_radial_weighted
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    (x₀ : E) :
    Integrable
      (fun x ↦ 2 * WeightedH1.value ψ x *
        ⟪WeightedH1.gradient ψ x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ)
      (weightedLebesgue μ) := by
  have hg : MemLp (WeightedH1.gradient ψ) 2 (weightedLebesgue μ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient ψ)
  have hZ := memLp_value_smul_inv_norm_sub_sq_smul_weighted
    hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp x₀
  refine ((integrable_real_inner_of_memLp_two hg hZ).const_mul 2).congr
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [real_inner_smul_right]; ring

private lemma integral_two_mul_value_inner_gradient_radial_weighted_eq
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    (x₀ : E) :
    (∫ x, 2 * WeightedH1.value ψ x *
        ⟪WeightedH1.gradient ψ x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ ∂weightedLebesgue μ) =
      -((Module.finrank ℝ E : ℝ) - 2) *
        (∫ x, WeightedH1.value ψ x ^ 2 / ‖x - x₀‖ ^ 2 ∂weightedLebesgue μ) -
      2 * ∫ x, WeightedH1.value ψ x ^ 2 * √(μ x) *
        ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ ∂volume := by
  have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := hμ_pos.mono fun _ h ↦ h.le
  set v : W1p volume (⊤ : Opens E) 2 :=
    WeightedH1.mulSqrtW1p hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp
  have hv_val := WeightedH1.value_mulSqrtW1p_ae hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp
  have hv_grad := WeightedH1.gradient_mulSqrtW1p_ae hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp
  have hpt :
      (fun x ↦ (2 * WeightedH1.value ψ x *
        ⟪WeightedH1.gradient ψ x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ) * μ x) =ᵐ[volume]
      fun x ↦ 2 * W1p.value v x * ⟪W1p.gradient v x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ -
        2 * (WeightedH1.value ψ x ^ 2 * √(μ x) *
          ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ) := by
    filter_upwards [hv_val, hv_grad, hμ_pos] with x hval hgrad hpos
    rw [hval, hgrad, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hsq : √(μ x) * √(μ x) = μ x := Real.mul_self_sqrt hpos.le
    calc 2 * WeightedH1.value ψ x *
            ⟪WeightedH1.gradient ψ x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ * μ x
        = 2 * WeightedH1.value ψ x *
            ⟪WeightedH1.gradient ψ x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ * (√(μ x) * √(μ x)) := by
              rw [hsq]
      _ = 2 * (WeightedH1.value ψ x * √(μ x)) *
            (√(μ x) * ⟪WeightedH1.gradient ψ x, (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ +
              WeightedH1.value ψ x *
                ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x,
                  (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ) -
            2 * (WeightedH1.value ψ x ^ 2 * √(μ x) *
              ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x,
                (‖x - x₀‖ ^ 2)⁻¹ • (x - x₀)⟫_ℝ) := by ring
  have hi_v := w1pIntegrableTwoMulValueInnerGradientRadial hdim x₀ v
  have hi_gσ := integrable_value_sq_mul_sqrt_inner_locWeakGrad_radial
    hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp x₀
  have hv_sq_eq :
      (∫ x, W1p.value v x ^ 2 / ‖x - x₀‖ ^ 2 ∂volume) =
        ∫ x, WeightedH1.value ψ x ^ 2 / ‖x - x₀‖ ^ 2 ∂weightedLebesgue μ := by
    rw [integral_weightedLebesgue_real hμ_meas hμ_nn]
    refine integral_congr_ae ?_
    filter_upwards [hv_val, hμ_pos] with x hval hpos
    rw [hval, mul_pow, Real.sq_sqrt hpos.le]; ring
  rw [integral_weightedLebesgue_real hμ_meas hμ_nn, integral_congr_ae hpt,
    integral_sub hi_v (hi_gσ.const_mul 2), integral_const_mul,
    w1pIntegralTwoMulValueInnerGradientRadialEq hdim x₀ v, hv_sq_eq]

/-- Weighted multipolar integral remainder identity in raw `∇_E(√μ)` form for bounded compactly
supported `ψ : WeightedH1 μ ⊤`. -/
theorem integral_norm_gradient_sq_eq_multipolar_remainder_raw
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    {n : ℕ} (a : Fin n → E) (β : ℝ) :
    ∫ x, ‖WeightedH1.gradient ψ x‖ ^ 2 ∂weightedLebesgue μ =
      (∫ x, ‖WeightedH1.gradient ψ x - WeightedH1.value ψ x • multipolarLogGrad a β x‖ ^ 2
        ∂weightedLebesgue μ) +
      (β * ((Module.finrank ℝ E : ℝ) - 2) - (n : ℝ) * β ^ 2) *
        (∑ i : Fin n, ∫ x, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
      β ^ 2 * (∫ x, multipolarPotential a x * WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ) +
      2 * β * ∑ i : Fin n, ∫ x, WeightedH1.value ψ x ^ 2 * √(μ x) *
        ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ
        ∂volume := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide) hdim)
  have hae_vol : ∀ᵐ x ∂(volume : Measure E), x ∉ Set.range a :=
    compl_mem_ae_iff.mpr ((Set.finite_range a).countable.measure_zero volume)
  have hae : ∀ᵐ x ∂weightedLebesgue μ, x ∉ Set.range a :=
    (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr hae_vol
  have hpt :
      (fun x ↦ ‖WeightedH1.gradient ψ x - WeightedH1.value ψ x • multipolarLogGrad a β x‖ ^ 2)
        =ᵐ[weightedLebesgue μ]
      fun x ↦ ‖WeightedH1.gradient ψ x‖ ^ 2 +
        (∑ i : Fin n, β *
          (2 * WeightedH1.value ψ x *
            ⟪WeightedH1.gradient ψ x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) +
        ((n : ℝ) * β ^ 2 * (∑ i : Fin n, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) -
          β ^ 2 * (multipolarPotential a x * WeightedH1.value ψ x ^ 2)) := by
    filter_upwards [hae] with x hx
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      norm_multipolarLogGrad_sq_eq a β hx, multipolarLogGrad_def, smul_neg, inner_neg_right,
      real_inner_smul_right, inner_sum]
    have hip : 2 * (WeightedH1.value ψ x *
          ∑ i : Fin n, ⟪WeightedH1.gradient ψ x, (β / ‖x - a i‖ ^ 2) • (x - a i)⟫_ℝ) =
        ∑ i : Fin n, β *
          (2 * WeightedH1.value ψ x *
            ⟪WeightedH1.gradient ψ x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, div_eq_mul_inv]; ring
    have h1 : WeightedH1.value ψ x ^ 2 * (∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) =
        ∑ i : Fin n, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (div_eq_mul_inv _ _).symm
    have hsq : WeightedH1.value ψ x ^ 2 *
          ((n : ℝ) * β ^ 2 * (∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) -
            β ^ 2 * multipolarPotential a x) =
        (n : ℝ) * β ^ 2 * (∑ i : Fin n, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) -
          β ^ 2 * (multipolarPotential a x * WeightedH1.value ψ x ^ 2) := by
      calc WeightedH1.value ψ x ^ 2 *
              ((n : ℝ) * β ^ 2 * (∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) -
                β ^ 2 * multipolarPotential a x)
          = (n : ℝ) * β ^ 2 * (WeightedH1.value ψ x ^ 2 * ∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹) -
              β ^ 2 * (multipolarPotential a x * WeightedH1.value ψ x ^ 2) := by ring
        _ = (n : ℝ) * β ^ 2 * (∑ i : Fin n, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) -
              β ^ 2 * (multipolarPotential a x * WeightedH1.value ψ x ^ 2) := by rw [h1]
    linarith [hip, hsq]
  have hi_g : Integrable (fun x ↦ ‖WeightedH1.gradient ψ x‖ ^ 2) (weightedLebesgue μ) := by
    have hg : MemLp (WeightedH1.gradient ψ) 2 (weightedLebesgue μ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient ψ)
    exact hg.integrable_norm_pow two_ne_zero
  have hi_ip_i : ∀ i : Fin n, Integrable
      (fun x ↦ β * (2 * WeightedH1.value ψ x *
        ⟪WeightedH1.gradient ψ x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) (weightedLebesgue μ) :=
    fun i ↦ (integrable_two_mul_value_inner_gradient_radial_weighted
      hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i)).const_mul β
  have hi_ip : Integrable
      (fun x ↦ ∑ i : Fin n, β * (2 * WeightedH1.value ψ x *
        ⟪WeightedH1.gradient ψ x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) (weightedLebesgue μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hi_ip_i i
  have hi_sq_i : ∀ i : Fin n,
      Integrable (fun x ↦ WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) (weightedLebesgue μ) :=
    fun i ↦ integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport
      hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i)
  have hi_sum_sq : Integrable
      (fun x ↦ ∑ i : Fin n, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) (weightedLebesgue μ) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hi_sq_i i
  have hi_pot : Integrable (fun x ↦ multipolarPotential a x * WeightedH1.value ψ x ^ 2)
      (weightedLebesgue μ) :=
    integrable_multipolarPotential_mul_value_sq_of_bdd_compactSupport
      hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp a
  have hrem_int := integral_congr_ae hpt
  rw [integral_add
      (f := fun x ↦ ‖WeightedH1.gradient ψ x‖ ^ 2 + ∑ i : Fin n, β *
        (2 * WeightedH1.value ψ x *
          ⟪WeightedH1.gradient ψ x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ))
      (g := fun x ↦ (n : ℝ) * β ^ 2 * (∑ i : Fin n, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) -
        β ^ 2 * (multipolarPotential a x * WeightedH1.value ψ x ^ 2))
      (hi_g.add hi_ip)
      ((hi_sum_sq.const_mul ((n : ℝ) * β ^ 2)).sub (hi_pot.const_mul (β ^ 2))),
    integral_add (f := fun x ↦ ‖WeightedH1.gradient ψ x‖ ^ 2)
      (g := fun x ↦ ∑ i : Fin n, β *
        (2 * WeightedH1.value ψ x *
          ⟪WeightedH1.gradient ψ x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ))
      hi_g hi_ip,
    integral_sub
      (f := fun x ↦ (n : ℝ) * β ^ 2 * ∑ i : Fin n, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2)
      (g := fun x ↦ β ^ 2 * (multipolarPotential a x * WeightedH1.value ψ x ^ 2))
      (hi_sum_sq.const_mul ((n : ℝ) * β ^ 2)) (hi_pot.const_mul (β ^ 2)),
    integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ ↦ hi_ip_i i),
    integral_finsetSum Finset.univ (fun i _ ↦ hi_sq_i i)] at hrem_int
  have hip_eval :
      (∑ i : Fin n, ∫ x, β * (2 * WeightedH1.value ψ x *
          ⟪WeightedH1.gradient ψ x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ) ∂weightedLebesgue μ) =
        -(β * ((Module.finrank ℝ E : ℝ) - 2)) *
          (∑ i : Fin n, ∫ x, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) -
        2 * β * ∑ i : Fin n, ∫ x, WeightedH1.value ψ x ^ 2 * √(μ x) *
          ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ
          ∂volume := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_two_mul_value_inner_gradient_radial_weighted_eq
      hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i)]; ring
  rw [hip_eval] at hrem_int; linarith

/-- Parametric weighted multipolar integral remainder identity (`\label{identity 1}`) with
parameter `K_μ` for bounded compactly supported `ψ : WeightedH1 μ ⊤`. -/
theorem integral_norm_gradient_sq_eq_multipolar_remainder
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    {n : ℕ} (a : Fin n → E) (β K_μ : ℝ) :
    ∫ x, ‖WeightedH1.gradient ψ x‖ ^ 2 ∂weightedLebesgue μ =
      (∫ x, ‖WeightedH1.gradient ψ x - WeightedH1.value ψ x • multipolarLogGrad a β x‖ ^ 2
        ∂weightedLebesgue μ) +
      (β * ((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2) *
        (∑ i : Fin n, ∫ x, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
      β ^ 2 * (∫ x, multipolarPotential a x * WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ) -
      ∫ x, weightedMultipolarDrift μ a β K_μ x * WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ := by
  have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := hμ_pos.mono fun _ h ↦ h.le
  have hraw := integral_norm_gradient_sq_eq_multipolar_remainder_raw
    hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp a β
  have hdrift_eq :
      (∫ x, weightedMultipolarDrift μ a β K_μ x * WeightedH1.value ψ x ^ 2
          ∂weightedLebesgue μ) =
        -(2 * β * ∑ i : Fin n, ∫ x, WeightedH1.value ψ x ^ 2 * √(μ x) *
            ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ
            ∂volume) +
        β * K_μ *
          (∑ i : Fin n, ∫ x, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) := by
    rw [integral_weightedLebesgue_real hμ_meas hμ_nn]
    have hpt :
        (fun x ↦ (weightedMultipolarDrift μ a β K_μ x * WeightedH1.value ψ x ^ 2) * μ x)
          =ᵐ[volume]
        fun x ↦ ∑ i : Fin n,
          (-(2 * β * (WeightedH1.value ψ x ^ 2 * √(μ x) *
              ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) +
            β * K_μ * ((WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) * μ x)) := by
      filter_upwards [hμ_pos] with x hpos
      exact weightedMultipolarDrift_mul_sq_mul_mu_eq_of_pos a β K_μ (WeightedH1.value ψ x) hpos
    have hi_term : ∀ i : Fin n, Integrable
        (fun x ↦ -(2 * β * (WeightedH1.value ψ x ^ 2 * √(μ x) *
            ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) +
          β * K_μ * ((WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) * μ x)) volume := fun i ↦ by
      have hi1 := (integrable_value_sq_mul_sqrt_inner_locWeakGrad_radial
        hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i)).const_mul (2 * β)
      have hi2_w := (integrable_weightedLebesgue_iff hμ_meas.aestronglyMeasurable hμ_nn).mp
        (integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport
          hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i))
      have hi2 : Integrable (fun x ↦ (WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) * μ x) volume :=
        hi2_w.congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
      exact hi1.neg.add (hi2.const_mul (β * K_μ))
    rw [integral_congr_ae hpt, integral_finsetSum Finset.univ (fun i _ ↦ hi_term i),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi1 := (integrable_value_sq_mul_sqrt_inner_locWeakGrad_radial
      hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i)).const_mul (2 * β)
    have hi2_w := (integrable_weightedLebesgue_iff hμ_meas.aestronglyMeasurable hμ_nn).mp
      (integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport
        hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp (a i))
    have hi2 : Integrable (fun x ↦ (WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) * μ x) volume :=
      hi2_w.congr (Eventually.of_forall fun x ↦ by simp [mul_comm])
    rw [integral_add
        (f := fun x ↦ -(2 * β * (WeightedH1.value ψ x ^ 2 * √(μ x) *
          ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)))
        (g := fun x ↦ β * K_μ * ((WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2) * μ x))
        hi1.neg (hi2.const_mul (β * K_μ)),
      integral_neg
        (f := fun x ↦ 2 * β * (WeightedH1.value ψ x ^ 2 * √(μ x) *
          ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)),
      integral_const_mul, integral_const_mul, integral_weightedLebesgue_real hμ_meas hμ_nn]
  rw [hraw, hdrift_eq]; ring

/-- Optimal-exponent weighted multipolar integral remainder identity (`\label{identity 2}`) at
`β = (finrank ℝ E + K_μ - 2) / n` for bounded compactly supported `ψ : WeightedH1 μ ⊤`. -/
theorem integral_norm_gradient_sq_eq_optimal_multipolar_remainder
    (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (ψ : WeightedH1 μ (⊤ : Opens E)) {M : ℝ} (hM : ∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M)
    {K : Set E} (hK : IsCompact K) (hsupp : ∀ᵐ x ∂volume, x ∉ K → WeightedH1.value ψ x = 0)
    {n : ℕ} (a : Fin n → E) (K_μ : ℝ) :
    ∫ x, ‖WeightedH1.gradient ψ x‖ ^ 2 ∂weightedLebesgue μ =
      (∫ x, ‖WeightedH1.gradient ψ x -
        WeightedH1.value ψ x • multipolarLogGrad a (canaleBeta (Module.finrank ℝ E) n K_μ) x‖ ^ 2
        ∂weightedLebesgue μ) +
      canaleConstant (Module.finrank ℝ E) n K_μ *
        (∫ x, multipolarPotential a x * WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ) -
      ∫ x, weightedMultipolarDrift μ a (canaleBeta (Module.finrank ℝ E) n K_μ) K_μ x *
        WeightedH1.value ψ x ^ 2 ∂weightedLebesgue μ := by
  set β : ℝ := canaleBeta (Module.finrank ℝ E) n K_μ
  have hrem := integral_norm_gradient_sq_eq_multipolar_remainder
    hdim hμ_meas hμ_pos hμ_sqrt ψ hM hK hsupp a β K_μ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [β, canaleBeta_def, canaleConstant_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hcancel : β * ((Module.finrank ℝ E : ℝ) + K_μ - 2) - (n : ℝ) * β ^ 2 = 0 := by
      dsimp [β]; rw [canaleBeta_def]; field_simp [hn0]; ring
    have hβ_sq : β ^ 2 = canaleConstant (Module.finrank ℝ E) n K_μ :=
      canaleBeta_sq (Module.finrank ℝ E) n K_μ
    rw [hcancel, zero_mul, add_zero, hβ_sq] at hrem; exact hrem

end WeightedRemainder

/-! ### Classical `div F` identities and test-function pairing
(`\label{div F left}`, `\label{div F right}`) -/

section ClassicalDivF

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise classical divergence formula for `multipolarField μ a β` away from `Set.range a` when
`μ` is `C¹` on an open set `U`. -/
theorem trace_fderiv_multipolarField_eq_div {μ : E → ℝ} {U : Opens E} (hμ_diff : ContDiffOn ℝ 1 μ U)
    {n : ℕ} (a : Fin n → E) (β : ℝ) {x : E} (hxU : x ∈ U) (hx : x ∉ Set.range a) :
    LinearMap.trace ℝ E (fderiv ℝ (multipolarField μ a β) x : E →ₗ[ℝ] E) =
      ∑ i : Fin n, (β * (((Module.finrank ℝ E : ℝ) - 2) / ‖x - a i‖ ^ 2) * μ x +
        β * ⟪(‖x - a i‖ ^ 2)⁻¹ • (x - a i), ∇ μ x⟫_ℝ) := by
  have hev : multipolarField μ a β =ᶠ[𝓝 x] fun y ↦ -(μ y • multipolarLogGrad a β y) :=
    Eventually.of_forall (multipolarField_eq_neg_smul_multipolarLogGrad μ a β)
  have hμ_at : DifferentiableAt ℝ μ x :=
    (hμ_diff.contDiffAt (U.isOpen.mem_nhds hxU)).differentiableAt one_ne_zero
  have hG_at : DifferentiableAt ℝ (multipolarLogGrad a β) x := by
    have heq : multipolarLogGrad a β = fun y ↦ -∑ i : Fin n, β • radialField (a i) 2 y := by
      ext y; rw [multipolarLogGrad_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [radialField_apply, smul_smul]
      by_cases hy : y = a i
      · subst hy; simp [Real.zero_rpow (by norm_num : (-2 : ℝ) ≠ 0)]
      · have hp : 0 < ‖y - a i‖ := norm_sub_pos_iff.2 hy
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast,
          div_eq_mul_inv]
    rw [heq]
    exact (DifferentiableAt.fun_sum fun i _ ↦ ((contDiffAt_radialField 2
      fun h ↦ hx ⟨i, h.symm⟩).differentiableAt (by simp)).const_smul β).neg
  have hf_μ := (hasGradientAt_iff_hasFDerivAt.mp hμ_at.hasGradientAt).fderiv
  have hcomm : ⟪∇ μ x, multipolarLogGrad a β x⟫_ℝ = ⟪multipolarLogGrad a β x, ∇ μ x⟫_ℝ :=
    real_inner_comm _ _
  rw [hev.fderiv_eq, fderiv_fun_neg, ContinuousLinearMap.toLinearMap_neg, map_neg,
    trace_fderiv_smul hμ_at hG_at, trace_fderiv_multipolarLogGrad_eq a β hx, hf_μ,
    InnerProductSpace.toDual_apply_apply, hcomm, multipolarLogGrad_def, inner_neg_left, sum_inner]
  simp only [real_inner_smul_left, div_eq_mul_inv, Finset.mul_sum, neg_neg, neg_add_rev]
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Pointwise classical directional derivative of `⟪multipolarField μ a β, e⟫` along `e`
away from `Set.range a` when `μ` is `C¹` on an open set `U` (`main.tex` L421–424). -/
theorem fderiv_multipolarField_inner_eq {μ : E → ℝ} {U : Opens E} (hμ_diff : ContDiffOn ℝ 1 μ U)
    {n : ℕ} (a : Fin n → E) (β : ℝ) (e : E) {x : E} (hxU : x ∈ U) (hx : x ∉ Set.range a) :
    fderiv ℝ (fun y ↦ ⟪multipolarField μ a β y, e⟫_ℝ) x e =
      ∑ i : Fin n, (β / ‖x - a i‖ ^ 2) *
        ((‖e‖ ^ 2 - 2 * ⟪x - a i, e⟫_ℝ ^ 2 / ‖x - a i‖ ^ 2) * μ x +
          ⟪x - a i, e⟫_ℝ * ⟪∇ μ x, e⟫_ℝ) := by
  have heq : (fun y ↦ ⟪multipolarField μ a β y, e⟫_ℝ) =
      fun y ↦ ∑ i : Fin n, (β * (‖y - a i‖ ^ 2)⁻¹) * (⟪y - a i, e⟫_ℝ * μ y) := by
    ext y
    rw [multipolarField_def, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, div_eq_mul_inv]
    ring
  have hμ_at : DifferentiableAt ℝ μ x :=
    (hμ_diff.contDiffAt (U.isOpen.mem_nhds hxU)).differentiableAt one_ne_zero
  have hμ_fd : HasFDerivAt μ (InnerProductSpace.toDual ℝ E (∇ μ x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hμ_at.hasGradientAt
  have h_term : ∀ i : Fin n, HasFDerivAt
      (fun y : E ↦ (β * (‖y - a i‖ ^ 2)⁻¹) * (⟪y - a i, e⟫_ℝ * μ y))
      ((β * (‖x - a i‖ ^ 2)⁻¹) •
          (⟪x - a i, e⟫_ℝ • InnerProductSpace.toDual ℝ E (∇ μ x) + μ x • innerSL ℝ e) +
        (⟪x - a i, e⟫_ℝ * μ x) •
          (β • ((-((‖x - a i‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ (x - a i))))) x := by
    intro i
    have hxi : x ≠ a i := fun h ↦ hx ⟨i, h.symm⟩
    have hq_ne : ‖x - a i‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_sub_pos_iff.2 hxi)).ne'
    have h_sub : HasFDerivAt (fun y : E ↦ y - a i) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const (a i)
    have h_norm_sq : HasFDerivAt (fun y : E ↦ ‖y - a i‖ ^ 2) (2 • innerSL ℝ (x - a i)) x :=
      h_sub.norm_sq
    have h_inv : HasFDerivAt (fun y : E ↦ (‖y - a i‖ ^ 2)⁻¹)
        ((-((‖x - a i‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ (x - a i))) x :=
      (hasDerivAt_inv hq_ne).comp_hasFDerivAt x h_norm_sq
    have h_f : HasFDerivAt (fun y : E ↦ β * (‖y - a i‖ ^ 2)⁻¹)
        (β • ((-((‖x - a i‖ ^ 2) ^ 2)⁻¹) • (2 • innerSL ℝ (x - a i)))) x :=
      h_inv.const_mul β
    have h_inner : HasFDerivAt (fun y : E ↦ ⟪y - a i, e⟫_ℝ) (innerSL ℝ e) x := by
      have h1 : HasFDerivAt (fun y : E ↦ (innerSL ℝ e) (y - a i))
          ((innerSL ℝ e).comp (ContinuousLinearMap.id ℝ E)) x :=
        (innerSL ℝ e).hasFDerivAt.comp x h_sub
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ real_inner_comm e (y - a i))
    have h_g : HasFDerivAt (fun y : E ↦ ⟪y - a i, e⟫_ℝ * μ y)
        (⟪x - a i, e⟫_ℝ • InnerProductSpace.toDual ℝ E (∇ μ x) + μ x • innerSL ℝ e) x :=
      h_inner.mul hμ_fd
    exact h_f.mul h_g
  have h_sum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ h_term i
  rw [heq, h_sum.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hxi : x ≠ a i := fun h ↦ hx ⟨i, h.symm⟩
  have hpos : 0 < ‖x - a i‖ := norm_sub_pos_iff.2 hxi
  simp only [add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq]
  field_simp [hpos.ne']
  ring

/-- Pointwise Laplacian expansion of `div F` (`\label{div F left}`, `L391–401`) for `C¹` strictly
positive `μ` away from `Set.range a`. -/
theorem trace_fderiv_multipolarField_eq_laplacian_expansion {μ : E → ℝ} {U : Opens E}
    (hμ_diff : ContDiffOn ℝ 1 μ U) {n : ℕ} (a : Fin n → E) (β : ℝ) {x : E}
    (hxU : x ∈ U) (hx : x ∉ Set.range a) :
    LinearMap.trace ℝ E (fderiv ℝ (multipolarField μ a β) x : E →ₗ[ℝ] E) =
      -(LinearMap.trace ℝ E (fderiv ℝ (∇ (multipolarProfile a β)) x : E →ₗ[ℝ] E) /
          multipolarProfile a β x) * μ x +
        ‖multipolarLogGrad a β x‖ ^ 2 * μ x - ⟪multipolarLogGrad a β x, ∇ μ x⟫_ℝ := by
  rw [trace_fderiv_multipolarField_eq_div hμ_diff a β hxU hx,
    trace_fderiv_gradient_multipolarProfile_div_eq a β hx, norm_multipolarLogGrad_sq_eq a β hx]
  have hG : ⟪multipolarLogGrad a β x, ∇ μ x⟫_ℝ =
      -∑ i : Fin n, β * ⟪(‖x - a i‖ ^ 2)⁻¹ • (x - a i), ∇ μ x⟫_ℝ := by
    rw [multipolarLogGrad_def, inner_neg_left, sum_inner]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left, div_eq_mul_inv]; ring
  have h1 : (∑ i : Fin n, β * (((Module.finrank ℝ E : ℝ) - 2) / ‖x - a i‖ ^ 2) * μ x) =
      β * ((Module.finrank ℝ E : ℝ) - 2) * μ x * ∑ i : Fin n, (‖x - a i‖ ^ 2)⁻¹ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [hG, Finset.sum_add_distrib, h1]; ring

/-- Pointwise gradient of `φ / f` away from `Set.range a`:
`f(x) • ∇(φ / f)(x) = ∇φ(x) - φ(x) • multipolarLogGrad a β x`. -/
theorem multipolarProfile_smul_gradient_div_eq {n : ℕ} (a : Fin n → E) (β : ℝ) {φ : E → ℝ}
    {x : E} (hφ : DifferentiableAt ℝ φ x) (hx : x ∉ Set.range a) :
    multipolarProfile a β x • ∇ (fun y ↦ φ y / multipolarProfile a β y) x =
      ∇ φ x - φ x • multipolarLogGrad a β x := by
  set f := multipolarProfile a β
  have hf_pos : 0 < f x := multipolarProfile_pos a β hx
  have hf_at := hasFDerivAt_multipolarProfile a β hx
  have hinv := (hasDerivAt_inv hf_pos.ne').comp_hasFDerivAt x hf_at
  have hdiv := (hφ.hasFDerivAt.mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)
  have hgrad_φ := (hasGradientAt_iff_hasFDerivAt.mp hφ.hasGradientAt).fderiv
  have hgrad_div : ∇ (fun y ↦ φ y / f y) x =
      (f x)⁻¹ • ∇ φ x - (φ x * (f x)⁻¹) • multipolarLogGrad a β x := by
    apply (hasGradientAt_iff_hasFDerivAt.mpr _).gradient
    refine hdiv.congr_fderiv ?_
    ext v
    simp only [hgrad_φ, Function.comp_apply, add_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real]
    dsimp only [f]
    field_simp [hf_pos.ne']
    ring
  rw [hgrad_div, smul_sub, smul_smul, smul_smul]
  congr 1
  · rw [mul_inv_cancel₀ hf_pos.ne', one_smul]
  · rw [show f x * (φ x * (f x)⁻¹) = φ x by field_simp [hf_pos.ne']]

/-- Pointwise identity for `\label{div F right}` away from `Set.range a`:
`2 * φ x * ⟪∇φ x, multipolarLogGrad a β x⟫ = -‖∇(φ / f) x‖² * f(x)² + ‖∇φ x‖² + ‖G x‖² * φ(x)²`
(coefficient `-1` on the remainder term). -/
theorem two_mul_value_inner_multipolarLogGrad_eq {n : ℕ} (a : Fin n → E) (β : ℝ) {φ : E → ℝ}
    {x : E} (hφ : DifferentiableAt ℝ φ x) (hx : x ∉ Set.range a) :
    2 * φ x * ⟪∇ φ x, multipolarLogGrad a β x⟫_ℝ =
      -(‖∇ (fun y ↦ φ y / multipolarProfile a β y) x‖ ^ 2 * multipolarProfile a β x ^ 2) +
        ‖∇ φ x‖ ^ 2 + ‖multipolarLogGrad a β x‖ ^ 2 * φ x ^ 2 := by
  have hnorm : ‖∇ (fun y ↦ φ y / multipolarProfile a β y) x‖ ^ 2 * multipolarProfile a β x ^ 2 =
      ‖∇ φ x - φ x • multipolarLogGrad a β x‖ ^ 2 := by
    rw [← multipolarProfile_smul_gradient_div_eq a β hφ hx, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]; ring
  rw [hnorm, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- On an open set `U` where `μ` is `C¹` and strictly positive with `√μ ∈ W^{1,2}_loc(E)`, the
classical divergence of `multipolarField μ a β` agrees a.e. on `U` with `multipolarFieldDiv μ a β`.
-/
theorem trace_fderiv_multipolarField_ae_eq_multipolarFieldDiv {p : ℝ≥0∞} {μ : E → ℝ}
    {U : Opens E} (hμ_sqrt : MemW1pLoc p (⊤ : Opens E) (fun x ↦ √(μ x)))
    (hμ_diff : ContDiffOn ℝ 1 μ U) (hμ_pos : ∀ x ∈ U, 0 < μ x) {n : ℕ} (a : Fin n → E)
    (β : ℝ) :
    (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ (multipolarField μ a β) x : E →ₗ[ℝ] E))
      =ᵐ[volume.restrict U] multipolarFieldDiv μ a β := by
  by_cases hnt : Nontrivial E
  · have hsqrt_diff : ContDiffOn ℝ 1 (fun y ↦ √(μ y)) U :=
      hμ_diff.sqrt fun x hx ↦ (hμ_pos x hx).ne'
    have hloc_mono : locWeakGrad U (fun y ↦ √(μ y)) =ᵐ[volume.restrict U]
        locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) :=
      locWeakGrad_mono_ae hμ_sqrt (le_top : U ≤ ⊤)
    have hloc_c1 : locWeakGrad U (fun y ↦ √(μ y)) =ᵐ[volume.restrict U]
        fun y ↦ ∇ (fun z ↦ √(μ z)) y :=
      locWeakGrad_ae_eq_gradient_of_contDiffOn hsqrt_diff
    have hae_vol : ∀ᵐ x ∂(volume : Measure E), x ∉ Set.range a :=
      compl_mem_ae_iff.mpr ((Set.finite_range a).countable.measure_zero volume)
    filter_upwards [hloc_mono.symm.trans hloc_c1, ae_restrict_mem U.isOpen.measurableSet,
      ae_restrict_of_ae hae_vol] with x hgrad hxU hx_range
    rw [trace_fderiv_multipolarField_eq_div hμ_diff a β hxU hx_range, multipolarFieldDiv_def, hgrad]
    have hw_nhds : ContDiffAt ℝ 1 μ x := hμ_diff.contDiffAt (U.isOpen.mem_nhds hxU)
    have hw_fderiv := hasGradientAt_iff_hasFDerivAt.mp
      (hw_nhds.differentiableAt one_ne_zero).hasGradientAt
    have hcomp : HasFDerivAt (fun y ↦ √(μ y))
        (InnerProductSpace.toDual ℝ E ((2 * √(μ x))⁻¹ • ∇ μ x)) x := by
      rw [map_smul, ← one_div]
      exact (Real.hasDerivAt_sqrt (hμ_pos x hxU).ne').comp_hasFDerivAt x hw_fderiv
    have hgrad_sqrt : ∇ (fun y ↦ √(μ y)) x = (2 * √(μ x))⁻¹ • ∇ μ x :=
      (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient
    rw [hgrad_sqrt, smul_smul]
    have hσ_ne : √(μ x) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos x hxU)).ne'
    rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero hσ_ne), one_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]; ring
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only
    have h0 : Subsingleton (E →ₗ[ℝ] E) := inferInstance
    rw [Subsingleton.elim (fderiv ℝ (multipolarField μ a β) x : E →ₗ[ℝ] E) 0, map_zero,
      multipolarFieldDiv_def]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hxa : x - a i = 0 := Subsingleton.elim _ _
    simp [hxa]

/-- On an open set `U` where `μ` is `C¹` and strictly positive with `√μ ∈ W^{1,p}_loc(E)`,
the classical directional derivative `∂_e ⟪F, e⟫` agrees a.e. on `U` with
`multipolarFieldCoordDeriv μ a β e`. -/
theorem fderiv_multipolarField_inner_ae_eq_multipolarFieldCoordDeriv {p : ℝ≥0∞} {μ : E → ℝ}
    {U : Opens E} (hμ_sqrt : MemW1pLoc p (⊤ : Opens E) (fun x ↦ √(μ x)))
    (hμ_diff : ContDiffOn ℝ 1 μ U) (hμ_pos : ∀ x ∈ U, 0 < μ x) {n : ℕ} (a : Fin n → E)
    (β : ℝ) (e : E) :
    (fun x ↦ fderiv ℝ (fun y ↦ ⟪multipolarField μ a β y, e⟫_ℝ) x e)
      =ᵐ[volume.restrict U] multipolarFieldCoordDeriv μ a β e := by
  by_cases hnt : Nontrivial E
  · have hsqrt_diff : ContDiffOn ℝ 1 (fun y ↦ √(μ y)) U :=
      hμ_diff.sqrt fun x hx ↦ (hμ_pos x hx).ne'
    have hloc_mono : locWeakGrad U (fun y ↦ √(μ y)) =ᵐ[volume.restrict U]
        locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) :=
      locWeakGrad_mono_ae hμ_sqrt (le_top : U ≤ ⊤)
    have hloc_c1 : locWeakGrad U (fun y ↦ √(μ y)) =ᵐ[volume.restrict U]
        fun y ↦ ∇ (fun z ↦ √(μ z)) y :=
      locWeakGrad_ae_eq_gradient_of_contDiffOn hsqrt_diff
    have hae_vol : ∀ᵐ x ∂(volume : Measure E), x ∉ Set.range a :=
      compl_mem_ae_iff.mpr ((Set.finite_range a).countable.measure_zero volume)
    filter_upwards [hloc_mono.symm.trans hloc_c1, ae_restrict_mem U.isOpen.measurableSet,
      ae_restrict_of_ae hae_vol] with x hgrad hxU hx_range
    rw [fderiv_multipolarField_inner_eq hμ_diff a β e hxU hx_range,
      multipolarFieldCoordDeriv_def, hgrad]
    have hw_nhds : ContDiffAt ℝ 1 μ x := hμ_diff.contDiffAt (U.isOpen.mem_nhds hxU)
    have hw_fderiv := hasGradientAt_iff_hasFDerivAt.mp
      (hw_nhds.differentiableAt one_ne_zero).hasGradientAt
    have hcomp : HasFDerivAt (fun y ↦ √(μ y))
        (InnerProductSpace.toDual ℝ E ((2 * √(μ x))⁻¹ • ∇ μ x)) x := by
      rw [map_smul, ← one_div]
      exact (Real.hasDerivAt_sqrt (hμ_pos x hxU).ne').comp_hasFDerivAt x hw_fderiv
    have hgrad_sqrt : ∇ (fun y ↦ √(μ y)) x = (2 * √(μ x))⁻¹ • ∇ μ x :=
      (hasGradientAt_iff_hasFDerivAt.mpr hcomp).gradient
    rw [hgrad_sqrt, smul_smul]
    have hσ_ne : √(μ x) ≠ 0 := (Real.sqrt_pos.mpr (hμ_pos x hxU)).ne'
    rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero hσ_ne), one_smul]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine Eventually.of_forall fun x ↦ ?_
    dsimp only
    have h0 : Subsingleton (E →L[ℝ] ℝ) := inferInstance
    rw [Subsingleton.elim (fderiv ℝ (fun y ↦ ⟪multipolarField μ a β y, e⟫_ℝ) x) 0,
      zero_apply, multipolarFieldCoordDeriv_def]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hxa : x - a i = 0 := Subsingleton.elim _ _
    have he0 : e = 0 := Subsingleton.elim _ _
    simp [hxa, he0]

private def testFunctionWeightedH1 {μ : E → ℝ} (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x)
    (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x))) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    WeightedH1 μ (⊤ : Opens E) :=
  let hμ_loc := locallyIntegrable_of_memW1pLoc_sqrt (hμ_pos.mono fun _ h ↦ h.le) hμ_sqrt
  WeightedH1.ofContDiffCompactSupport (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
    (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _) (hμ_loc.locallyIntegrableOn _)

private lemma ofContDiffCompactSupport_prop {μ : E → ℝ} (hμ_meas : AEMeasurable μ volume)
    (hμ_pos : ∀ᵐ x ∂volume, 0 < μ x) (hμ_sqrt : MemW1pLoc 2 (⊤ : Opens E) (fun x ↦ √(μ x)))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    let ψ := testFunctionWeightedH1 hμ_pos hμ_sqrt φ
    ∃ M : ℝ, (∀ x, |(φ : E → ℝ) x| ≤ M) ∧
      (⇑(WeightedH1.value ψ) =ᵐ[volume] (φ : E → ℝ)) ∧
      (⇑(WeightedH1.gradient ψ) =ᵐ[volume] ∇ (φ : E → ℝ)) ∧
      (∀ᵐ x ∂volume, |WeightedH1.value ψ x| ≤ M) ∧
      (∀ᵐ x ∂volume, x ∉ tsupport (φ : E → ℝ) → WeightedH1.value ψ x = 0) := by
  have hμ_loc := locallyIntegrable_of_memW1pLoc_sqrt (hμ_pos.mono fun _ h ↦ h.le) hμ_sqrt
  have hval0 : ⇑(WeightedH1.value (testFunctionWeightedH1 hμ_pos hμ_sqrt φ)) =ᵐ[weightedLebesgue μ]
      (φ : E → ℝ) := by
    simpa only [testFunctionWeightedH1, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.value_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  have hgrad0 : ⇑(WeightedH1.gradient (testFunctionWeightedH1 hμ_pos hμ_sqrt φ))
      =ᵐ[weightedLebesgue μ] ∇ (φ : E → ℝ) := by
    simpa only [testFunctionWeightedH1, Opens.coe_top, Measure.restrict_univ] using
      WeightedH1.gradient_ofContDiffCompactSupport_ae (w := μ) (Ω := (⊤ : Opens E)) (φ : E → ℝ)
        (φ.contDiff.of_le (by simp)) φ.hasCompactSupport (subset_univ _)
        (hμ_loc.locallyIntegrableOn _)
  have hψ_val : ⇑(WeightedH1.value (testFunctionWeightedH1 hμ_pos hμ_sqrt φ)) =ᵐ[volume]
      (φ : E → ℝ) := (ae_weightedLebesgue_iff hμ_meas hμ_pos).mp hval0
  have hψ_grad : ⇑(WeightedH1.gradient (testFunctionWeightedH1 hμ_pos hμ_sqrt φ)) =ᵐ[volume]
      ∇ (φ : E → ℝ) := (ae_weightedLebesgue_iff hμ_meas hμ_pos).mp hgrad0
  obtain ⟨M₀, hM₀⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn φ.continuous.continuousOn
  refine ⟨max M₀ 0, fun x ↦ ?_, hψ_val, hψ_grad, ?_, ?_⟩
  · by_cases hxt : x ∈ tsupport (φ : E → ℝ)
    · exact (hM₀ x hxt).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hxt, abs_zero]; exact le_max_right _ _
  · filter_upwards [hψ_val] with x hx
    rw [hx]
    by_cases hxt : x ∈ tsupport (φ : E → ℝ)
    · exact (hM₀ x hxt).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hxt, abs_zero]; exact le_max_right _ _
  · filter_upwards [hψ_val] with x hx hnt
    rw [hx, image_eq_zero_of_notMem_tsupport hnt]

/-- On smooth compactly supported test functions `φ : 𝓓((⊤ : Opens E), ℝ)` under `HypothesisH1 μ`
and `3 ≤ Module.finrank ℝ E`, `∫ div F · φ² dx = 2 ∫ φ ⟨∇φ, ∇f/f⟩ dμ` (`\label{div F left}`,
`L390–401`, `L449`). -/
theorem integral_multipolarFieldDiv_mul_sq_eq (hdim : 3 ≤ Module.finrank ℝ E) {μ : E → ℝ}
    (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) (β : ℝ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x ↦ multipolarFieldDiv μ a β x * (φ : E → ℝ) x ^ 2) volume ∧
      Integrable (fun x ↦ 2 * (φ : E → ℝ) x *
        ⟪∇ (φ : E → ℝ) x, multipolarLogGrad a β x⟫_ℝ) (weightedLebesgue μ) ∧
      (∫ x, multipolarFieldDiv μ a β x * (φ : E → ℝ) x ^ 2 ∂volume) =
        ∫ x, 2 * (φ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, multipolarLogGrad a β x⟫_ℝ
          ∂weightedLebesgue μ := by
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1
  have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := hμ_pos.mono fun _ h ↦ h.le
  let ψ := testFunctionWeightedH1 hμ_pos hμ_sqrt φ
  obtain ⟨M, _, hψ_val, hψ_grad, hψ_bdd, hψ_supp⟩ :=
    ofContDiffCompactSupport_prop hμ_meas hμ_pos hμ_sqrt φ
  have hψ_val_w := (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr hψ_val
  have hψ_grad_w := (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr hψ_grad
  have hi_sq_i : ∀ i : Fin n,
      Integrable (fun x ↦ ((φ : E → ℝ) x ^ 2 / ‖x - a i‖ ^ 2) * μ x) volume := fun i ↦ by
    have hwi := (integrable_weightedLebesgue_iff hμ_meas.aestronglyMeasurable hμ_nn).mp
      (integrable_value_sq_div_norm_sub_sq_of_bdd_compactSupport hdim hμ_meas hμ_pos hμ_sqrt ψ
        hψ_bdd φ.hasCompactSupport hψ_supp (a i))
    refine hwi.congr (hψ_val.mono fun x hx ↦ ?_)
    dsimp only; rw [hx, smul_eq_mul, mul_comm]
  have hi_gσ_i : ∀ i : Fin n,
      Integrable (fun x ↦ (φ : E → ℝ) x ^ 2 * √(μ x) *
        ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x,
          (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ) volume := fun i ↦ by
    refine (integrable_value_sq_mul_sqrt_inner_locWeakGrad_radial hdim hμ_meas hμ_pos hμ_sqrt ψ
      hψ_bdd φ.hasCompactSupport hψ_supp (a i)).congr (hψ_val.mono fun x hx ↦ ?_)
    dsimp only; rw [hx]
  have hi_div : Integrable (fun x ↦ multipolarFieldDiv μ a β x * (φ : E → ℝ) x ^ 2) volume := by
    have hpt : (fun x ↦ ∑ i : Fin n,
        (β * ((Module.finrank ℝ E : ℝ) - 2) * (((φ : E → ℝ) x ^ 2 / ‖x - a i‖ ^ 2) * μ x) +
          2 * β * ((φ : E → ℝ) x ^ 2 * √(μ x) *
            ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x,
              (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ))) =
        fun x ↦ multipolarFieldDiv μ a β x * (φ : E → ℝ) x ^ 2 := by
      ext x
      rw [multipolarFieldDiv_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (x - a i)]
      ring
    rw [← hpt]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      ((hi_sq_i i).const_mul _).add ((hi_gσ_i i).const_mul _)
  have hi_ip_i : ∀ i : Fin n, Integrable
      (fun x ↦ 2 * (φ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)
      (weightedLebesgue μ) := fun i ↦ by
    refine (integrable_two_mul_value_inner_gradient_radial_weighted hdim hμ_meas hμ_pos hμ_sqrt ψ
      hψ_bdd φ.hasCompactSupport hψ_supp (a i)).congr ?_
    filter_upwards [hψ_val_w, hψ_grad_w] with x hv hg; rw [hv, hg]
  have hi_rhs : Integrable (fun x ↦ 2 * (φ : E → ℝ) x *
      ⟪∇ (φ : E → ℝ) x, multipolarLogGrad a β x⟫_ℝ) (weightedLebesgue μ) := by
    have hpt : (fun x ↦ -∑ i : Fin n, β * (2 * (φ : E → ℝ) x *
          ⟪∇ (φ : E → ℝ) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) =
        fun x ↦ 2 * (φ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, multipolarLogGrad a β x⟫_ℝ := by
      ext x; rw [multipolarLogGrad_def, inner_neg_right, inner_sum, mul_neg, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, div_eq_mul_inv]; ring
    rw [← hpt]
    exact (integrable_finsetSum Finset.univ fun i _ ↦ (hi_ip_i i).const_mul β).neg
  refine ⟨hi_div, hi_rhs, ?_⟩
  have hlhs : ∫ x, multipolarFieldDiv μ a β x * (φ : E → ℝ) x ^ 2 ∂volume =
      ∑ i : Fin n, (β * ((Module.finrank ℝ E : ℝ) - 2) *
          (∫ x, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
        2 * β * ∫ x, WeightedH1.value ψ x ^ 2 * √(μ x) *
          ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ
          ∂volume) := by
    have hpt : (fun x ↦ multipolarFieldDiv μ a β x * (φ : E → ℝ) x ^ 2) =
        fun x ↦ ∑ i : Fin n,
          (β * ((Module.finrank ℝ E : ℝ) - 2) * (((φ : E → ℝ) x ^ 2 / ‖x - a i‖ ^ 2) * μ x) +
            2 * β * ((φ : E → ℝ) x ^ 2 * √(μ x) *
              ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x,
                (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) := by
      ext x; rw [multipolarFieldDiv_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm (x - a i)]; ring
    have hi_term : ∀ i : Fin n, Integrable
        (fun x ↦ β * ((Module.finrank ℝ E : ℝ) - 2) * (((φ : E → ℝ) x ^ 2 / ‖x - a i‖ ^ 2) * μ x) +
          2 * β * ((φ : E → ℝ) x ^ 2 * √(μ x) *
            ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x,
              (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) volume := fun i ↦
      ((hi_sq_i i).const_mul _).add ((hi_gσ_i i).const_mul _)
    rw [hpt, integral_finsetSum Finset.univ (fun i _ ↦ hi_term i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_add
        (f := fun x ↦ β * ((Module.finrank ℝ E : ℝ) - 2) *
          (((φ : E → ℝ) x ^ 2 / ‖x - a i‖ ^ 2) * μ x))
        (g := fun x ↦ 2 * β * ((φ : E → ℝ) x ^ 2 * √(μ x) *
          ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x,
            (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ))
        ((hi_sq_i i).const_mul _) ((hi_gσ_i i).const_mul _),
      integral_const_mul, integral_const_mul]
    have hsq_eq : (∫ x, ((φ : E → ℝ) x ^ 2 / ‖x - a i‖ ^ 2) * μ x ∂volume) =
        ∫ x, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ := by
      rw [integral_weightedLebesgue_real hμ_meas hμ_nn]
      refine integral_congr_ae (hψ_val.mono fun x hx ↦ ?_)
      have hx' : ⇑(WeightedH1.value ψ) x = (φ : E → ℝ) x := hx
      dsimp only; rw [hx']
    have hgσ_eq : (∫ x, (φ : E → ℝ) x ^ 2 * √(μ x) *
          ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x,
            (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ ∂volume) =
        ∫ x, WeightedH1.value ψ x ^ 2 * √(μ x) *
          ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x,
            (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ ∂volume := by
      refine integral_congr_ae (hψ_val.mono fun x hx ↦ ?_)
      have hx' : ⇑(WeightedH1.value ψ) x = (φ : E → ℝ) x := hx
      dsimp only; rw [hx']
    rw [hsq_eq, hgσ_eq]
  have hrhs : (∫ x, 2 * (φ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, multipolarLogGrad a β x⟫_ℝ
        ∂weightedLebesgue μ) =
      ∑ i : Fin n, (β * ((Module.finrank ℝ E : ℝ) - 2) *
          (∫ x, WeightedH1.value ψ x ^ 2 / ‖x - a i‖ ^ 2 ∂weightedLebesgue μ) +
        2 * β * ∫ x, WeightedH1.value ψ x ^ 2 * √(μ x) *
          ⟪locWeakGrad (⊤ : Opens E) (fun y ↦ √(μ y)) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ
          ∂volume) := by
    have hpt : (fun x ↦ 2 * (φ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, multipolarLogGrad a β x⟫_ℝ) =
        fun x ↦ ∑ i : Fin n, -(β * (2 * (φ : E → ℝ) x *
          ⟪∇ (φ : E → ℝ) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)) := by
      ext x; rw [multipolarLogGrad_def, inner_neg_right, inner_sum, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_smul_right, div_eq_mul_inv]; ring
    have hi_neg : ∀ i : Fin n, Integrable
        (fun x ↦ -(β * (2 * (φ : E → ℝ) x *
          ⟪∇ (φ : E → ℝ) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ))) (weightedLebesgue μ) :=
      fun i ↦ ((hi_ip_i i).const_mul β).neg
    rw [hpt, integral_finsetSum Finset.univ (fun i _ ↦ hi_neg i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_neg
        (f := fun x ↦ β * (2 * (φ : E → ℝ) x *
          ⟪∇ (φ : E → ℝ) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ)),
      integral_const_mul]
    have heq_w : (∫ x, 2 * (φ : E → ℝ) x *
          ⟪∇ (φ : E → ℝ) x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ ∂weightedLebesgue μ) =
        ∫ x, 2 * WeightedH1.value ψ x *
          ⟪WeightedH1.gradient ψ x, (‖x - a i‖ ^ 2)⁻¹ • (x - a i)⟫_ℝ ∂weightedLebesgue μ := by
      refine integral_congr_ae ?_
      filter_upwards [hψ_val_w, hψ_grad_w] with x hv hg
      have hv' : ⇑(WeightedH1.value ψ) x = (φ : E → ℝ) x := hv
      have hg' : ⇑(WeightedH1.gradient ψ) x = ∇ (φ : E → ℝ) x := hg
      rw [hv', hg']
    rw [heq_w, integral_two_mul_value_inner_gradient_radial_weighted_eq
      hdim hμ_meas hμ_pos hμ_sqrt ψ hψ_bdd φ.hasCompactSupport hψ_supp (a i)]
    ring
  rw [hlhs, hrhs]

/-- Repaired integral identity for `\label{div F right}` (`L446–455`, with exact coefficient `-1`
rather than `-2` on `∫ ‖∇(φ/f)‖² f² dμ`) on smooth compactly supported test functions
`φ : 𝓓((⊤ : Opens E), ℝ)`. -/
theorem integral_multipolarFieldDiv_mul_sq_eq_repaired (hdim : 3 ≤ Module.finrank ℝ E)
    {μ : E → ℝ} (h1 : HypothesisH1 μ) {n : ℕ} (a : Fin n → E) (β : ℝ)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Integrable (fun x ↦ ‖∇ (fun y ↦ (φ : E → ℝ) y / multipolarProfile a β y) x‖ ^ 2 *
        multipolarProfile a β x ^ 2) (weightedLebesgue μ) ∧
      Integrable (fun x ↦ ‖∇ (φ : E → ℝ) x‖ ^ 2) (weightedLebesgue μ) ∧
      Integrable (fun x ↦ ‖multipolarLogGrad a β x‖ ^ 2 * (φ : E → ℝ) x ^ 2)
        (weightedLebesgue μ) ∧
      (∫ x, multipolarFieldDiv μ a β x * (φ : E → ℝ) x ^ 2 ∂volume) =
        -(∫ x, ‖∇ (fun y ↦ (φ : E → ℝ) y / multipolarProfile a β y) x‖ ^ 2 *
            multipolarProfile a β x ^ 2 ∂weightedLebesgue μ) +
          (∫ x, ‖∇ (φ : E → ℝ) x‖ ^ 2 ∂weightedLebesgue μ) +
          ∫ x, ‖multipolarLogGrad a β x‖ ^ 2 * (φ : E → ℝ) x ^ 2 ∂weightedLebesgue μ := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (lt_of_lt_of_le (by decide) hdim)
  have h1' : HypothesisH1 μ := h1
  obtain ⟨hμ_meas, hμ_pos, hμ_sqrt, _⟩ := h1'
  have hμ_nn : ∀ᵐ x ∂volume, 0 ≤ μ x := hμ_pos.mono fun _ h ↦ h.le
  let ψ := testFunctionWeightedH1 hμ_pos hμ_sqrt φ
  obtain ⟨M, _, hψ_val, hψ_grad, hψ_bdd, hψ_supp⟩ :=
    ofContDiffCompactSupport_prop hμ_meas hμ_pos hμ_sqrt φ
  have hψ_val_w := (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr hψ_val
  have hψ_grad_w := (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr hψ_grad
  have hae : ∀ᵐ x ∂weightedLebesgue μ, x ∉ Set.range a :=
    (ae_weightedLebesgue_iff hμ_meas hμ_pos).mpr
      (compl_mem_ae_iff.mpr ((Set.finite_range a).countable.measure_zero volume))
  have hi_rem : Integrable (fun x ↦ ‖∇ (fun y ↦ (φ : E → ℝ) y / multipolarProfile a β y) x‖ ^ 2 *
      multipolarProfile a β x ^ 2) (weightedLebesgue μ) := by
    refine (integrable_norm_gradient_sub_multipolarLogGrad_sq_of_bdd hdim hμ_meas hμ_pos hμ_sqrt
      ψ hψ_bdd φ.hasCompactSupport hψ_supp a β).congr ?_
    filter_upwards [hψ_val_w, hψ_grad_w, hae] with x hv hg hx
    rw [hv, hg, ← multipolarProfile_smul_gradient_div_eq a β
      (φ.contDiff.differentiable (by simp) x) hx, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hi_grad : Integrable (fun x ↦ ‖∇ (φ : E → ℝ) x‖ ^ 2) (weightedLebesgue μ) := by
    have hg : MemLp (WeightedH1.gradient ψ) 2 (weightedLebesgue μ) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (WeightedH1.gradient ψ)
    exact (hg.integrable_norm_pow two_ne_zero).congr
      (hψ_grad_w.mono fun x hx ↦ by dsimp only; rw [hx])
  have hi_G : Integrable (fun x ↦ ‖multipolarLogGrad a β x‖ ^ 2 * (φ : E → ℝ) x ^ 2)
      (weightedLebesgue μ) := by
    have hsum : MemLp (fun x ↦ ∑ i : Fin n,
        β • (WeightedH1.value ψ x • ((‖x - a i‖ ^ 2)⁻¹ • (x - a i)))) 2 (weightedLebesgue μ) :=
      memLp_sum_finset_weighted Finset.univ fun i _ ↦
        (memLp_value_smul_inv_norm_sub_sq_smul_weighted hdim hμ_meas hμ_pos hμ_sqrt ψ hψ_bdd
          φ.hasCompactSupport hψ_supp (a i)).const_smul β
    have hG : MemLp (fun x ↦ (φ : E → ℝ) x • multipolarLogGrad a β x) 2 (weightedLebesgue μ) := by
      refine hsum.neg.ae_eq (hψ_val_w.mono fun x hx ↦ ?_)
      have hx' : WeightedH1.value ψ x = (φ : E → ℝ) x := hx
      simp only [Pi.neg_apply, multipolarLogGrad_def, smul_neg, neg_inj, Finset.smul_sum, hx']
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, smul_smul, smul_smul, div_eq_mul_inv]; congr 1; ring
    refine (hG.integrable_norm_pow two_ne_zero).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  refine ⟨hi_rem, hi_grad, hi_G, ?_⟩
  obtain ⟨_, _, hdiv_eq⟩ := integral_multipolarFieldDiv_mul_sq_eq hdim h1 a β φ
  rw [hdiv_eq]
  have hpt : (fun x ↦ 2 * (φ : E → ℝ) x * ⟪∇ (φ : E → ℝ) x, multipolarLogGrad a β x⟫_ℝ)
      =ᵐ[weightedLebesgue μ]
      fun x ↦ -(‖∇ (fun y ↦ (φ : E → ℝ) y / multipolarProfile a β y) x‖ ^ 2 *
          multipolarProfile a β x ^ 2) +
        ‖∇ (φ : E → ℝ) x‖ ^ 2 + ‖multipolarLogGrad a β x‖ ^ 2 * (φ : E → ℝ) x ^ 2 := by
    filter_upwards [hae] with x hx
    exact two_mul_value_inner_multipolarLogGrad_eq a β (φ.contDiff.differentiable (by simp) x) hx
  have hi_neg : Integrable (fun x ↦ -(‖∇ (fun y ↦ (φ : E → ℝ) y / multipolarProfile a β y) x‖ ^ 2 *
      multipolarProfile a β x ^ 2)) (weightedLebesgue μ) := hi_rem.neg
  have hi_lg : Integrable (fun x ↦ -(‖∇ (fun y ↦ (φ : E → ℝ) y / multipolarProfile a β y) x‖ ^ 2 *
      multipolarProfile a β x ^ 2) + ‖∇ (φ : E → ℝ) x‖ ^ 2) (weightedLebesgue μ) :=
    hi_neg.add hi_grad
  rw [integral_congr_ae hpt, integral_add hi_lg hi_G, integral_add hi_neg hi_grad, integral_neg]

end ClassicalDivF

end Papers.arxiv_2212_00835

end
