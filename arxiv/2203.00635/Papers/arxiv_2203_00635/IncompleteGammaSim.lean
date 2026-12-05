module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Piergiacomo Sabino,
   "Efficient Simulation of $p$-Tempered $\alpha$-Stable OU Processes", arXiv:2203.00635,
   https://arxiv.org/abs/2203.00635. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00635.IncompleteGammaMix
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Simulation Algorithms for Incomplete Gamma (`IGa`) and Its Mixing Laws (Part 1)

Formalization under standard Lean axioms of the first half of Section 2.1 (L195–259) of
`arXiv:2203.00635v1`:
1. Mixing scaling $Z^{1/p} \sim m_{\beta,\gamma,p,\eta}$ and Algorithm `IGa1`.
2. Algorithm `IGa2`: acceptance ratio $\varphi_1$, integral/regularized-gamma equivalence,
   envelope constant $V_1$, acceptance/rejection probabilities $1/V_1$ and $1 - 1/V_1$,
   conditional law, and limit $1/V_1 \to 1$ as $\eta \downarrow 1$.
3. Algorithm `M0` ($\gamma = 1$): identification $m_{\beta,1,1,\eta} = \ell_{\beta-1,\eta}$ and
   inverse-transform simulation.
4. Algorithm `M1` ($\gamma > 1$) with $1/V_1^* \to 1/\gamma$ and Remark 1 ($V_{1,1}^*$,
   $1/V_{1,1}^* \to 0$).

The integer-$\gamma$ expansion (6), closed-form CDF (7), Algorithm `M2`, Bignami–de Matteis
decomposition, Algorithm `BD`, and Algorithm `M3` (L261–310) are formalized in
`Papers.arxiv_2203_00635.IncompleteGammaSim2`.

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §2.1 (,
  L195–259).

## Formalization Notes

- Minor typographical slip in Algorithm `M1` Step 2 (L245 of `arXiv:2203.00635v1`): writes
  $U_2 \le \varphi_1^*(Y)$ for $U \le \varphi_1^*(Y)$ where $U \sim U(0, 1)$ is drawn in Step 1.
  See `Papers/arxiv_2203_00635/IncompleteGammaSim2.lean` for L261–310 notes.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Helper Lemmas: Rejection Sampling from `withDensity` Proposals and `rpowQuot` Limits -/

private theorem integrable_of_nonneg_of_integral_eq_one' {f : ℝ → ℝ}
    (hint : ∫ x, f x = 1) : Integrable f volume := by
  by_contra hni; rw [integral_undef hni] at hint; exact zero_ne_one hint

private theorem rejection_prod_inter_eq {f g φ : ℝ → ℝ} {V : ℝ} (hV : 0 < V)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hφ_meas : Measurable φ)
    (hφ_bound : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)), 0 ≤ φ y ∧ φ y ≤ 1)
    (hfac : ∀ y, f y = V * g y * φ y) {s : Set ℝ} (hs : MeasurableSet s) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).prod
        (TauCeti.Probability.uniformMeasure 0 1))
        ({q : ℝ × ℝ | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' s) =
      ENNReal.ofReal (1 / V) * (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) s := by
  set ν := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  set μU := TauCeti.Probability.uniformMeasure 0 1
  have hA : MeasurableSet {q : ℝ × ℝ | q.2 ≤ φ q.1} :=
    measurableSet_le measurable_snd (hφ_meas.comp measurable_fst)
  rw [Measure.prod_apply (hA.inter (hs.preimage measurable_fst))]
  have hslice_ind :
      (fun y ↦ μU (Prod.mk y ⁻¹' ({q : ℝ × ℝ | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' s))) =
        s.indicator fun y ↦ μU {u | u ≤ φ y} := by
    ext y; by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]; congr 1; ext u; simp [hy]
    · have hemp : Prod.mk y ⁻¹' ({q : ℝ × ℝ | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' s) = ∅ := by
        ext u; simp [hy]
      rw [indicator_of_notMem hy, hemp, measure_empty]
  rw [hslice_ind, lintegral_indicator hs]
  have hae_slice : ∀ᵐ y ∂ν.restrict s, μU {u | u ≤ φ y} = ENNReal.ofReal (φ y) := by
    filter_upwards [ae_restrict_of_ae hφ_bound] with y hy
    have hae_ev : ({u : ℝ | u ≤ φ y} : Set ℝ) =ᵐ[μU]
        {u : ℝ | (y, u) ∈ ProbabilityTheory.normRejectionAcceptEvent φ 1} := by
      filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u hu
      simp only [ProbabilityTheory.mem_normRejectionAcceptEvent, one_mul,
        abs_of_nonneg hy.1, hu.1.le, hu.2, true_and]
    rw [measure_congr hae_ev, ProbabilityTheory.uniformMeasure_normRejectionAcceptEvent_slice
      one_pos ((abs_of_nonneg hy.1).trans_le hy.2), div_one, abs_of_nonneg hy.1]
  rw [lintegral_congr_ae hae_slice]
  dsimp only [ν]
  have hg_ofReal : Measurable fun x ↦ ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp hg_meas
  have hφ_ofReal : Measurable fun x ↦ ENNReal.ofReal (φ x) := ENNReal.measurable_ofReal.comp hφ_meas
  have hf_ofReal : Measurable fun x ↦ ENNReal.ofReal (f x) := ENNReal.measurable_ofReal.comp hf_meas
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hg_ofReal hφ_ofReal hs,
    withDensity_apply _ hs, ← lintegral_const_mul _ hf_ofReal]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  dsimp only [Pi.mul_apply, Function.comp_def]
  rw [← ENNReal.ofReal_mul (hg_nn y), ← ENNReal.ofReal_mul (div_nonneg zero_le_one hV.le)]
  congr 1; rw [hfac y]; field_simp [hV.ne']

private theorem rejection_acceptProb_eq {f g φ : ℝ → ℝ} {V : ℝ} (hV : 0 < V)
    (hf_meas : Measurable f)
    (hμ_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) (hφ_meas : Measurable φ)
    (hφ_bound : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)), 0 ≤ φ y ∧ φ y ≤ 1)
    (hfac : ∀ y, f y = V * g y * φ y) :
    ((volume.withDensity fun x ↦ ENNReal.ofReal (g x)).prod
        (TauCeti.Probability.uniformMeasure 0 1)).real {q : ℝ × ℝ | q.2 ≤ φ q.1} = 1 / V := by
  have hprod := rejection_prod_inter_eq hV hf_meas hg_meas hg_nn hφ_meas hφ_bound hfac
    MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at hprod
  rw [Measure.real, hprod, ENNReal.toReal_ofReal (div_nonneg zero_le_one hV.le)]

private theorem rejection_hasLaw_cond {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y U : Ω → ℝ} {f g φ : ℝ → ℝ} {V : ℝ} (hV : 0 < V) (hf_meas : Measurable f)
    (hμ_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hν_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (g x)))
    (hφ_meas : Measurable φ)
    (hφ_bound : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)), 0 ≤ φ y ∧ φ y ≤ 1)
    (hfac : ∀ y, f y = V * g y * φ y) (hYU : IndepFun Y U P)
    (hY : HasLaw Y (volume.withDensity fun x ↦ ENNReal.ofReal (g x)) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw Y (volume.withDensity fun x ↦ ENNReal.ofReal (f x))
      (P[|{ω | U ω ≤ φ (Y ω)}]) := by
  have _ : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hprod := hYU.hasLaw_prod hY hU
  have hA : MeasurableSet {q : ℝ × ℝ | q.2 ≤ φ q.1} :=
    measurableSet_le measurable_snd (hφ_meas.comp measurable_fst)
  have hc0 : ENNReal.ofReal (1 / V) ≠ 0 := (ENNReal.ofReal_pos.mpr (one_div_pos.mpr hV)).ne'
  have huniv := rejection_prod_inter_eq hV hf_meas hg_meas hg_nn hφ_meas hφ_bound hfac
    MeasurableSet.univ
  rw [preimage_univ, inter_univ, measure_univ, mul_one] at huniv
  have hae : AEMeasurable Y (P[|{ω | U ω ≤ φ (Y ω)}]) :=
    hY.aemeasurable.mono_ac cond_absolutelyContinuous
  refine ⟨hae, ?_⟩
  ext s hs
  have hevA : {ω | U ω ≤ φ (Y ω)} =
      (fun ω ↦ (Y ω, U ω)) ⁻¹' {q : ℝ × ℝ | q.2 ≤ φ q.1} := rfl
  have hevInter : Y ⁻¹' s ∩ ((fun ω ↦ (Y ω, U ω)) ⁻¹' {q : ℝ × ℝ | q.2 ≤ φ q.1}) =
      (fun ω ↦ (Y ω, U ω)) ⁻¹' ({q : ℝ × ℝ | q.2 ≤ φ q.1} ∩ Prod.fst ⁻¹' s) := by
    ext ω; simp [and_comm]
  rw [Measure.map_apply_of_aemeasurable hae hs, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    hevA, Measure.restrict_apply₀' (hprod.aemeasurable.nullMeasurable hA), hevInter,
    ← Measure.map_apply_of_aemeasurable hprod.aemeasurable hA,
    ← Measure.map_apply_of_aemeasurable hprod.aemeasurable (hA.inter (hs.preimage measurable_fst)),
    hprod.map_eq, huniv, rejection_prod_inter_eq hV hf_meas hg_meas hg_nn hφ_meas hφ_bound hfac hs,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

private theorem tendsto_sub_one_div_rpowQuot (r : ℝ) :
    Tendsto (fun η : ℝ ↦ (η - 1) / rpowQuot η r) (𝓝[>] 1) (𝓝 1) := by
  have hslope : Tendsto (fun η : ℝ ↦ rpowQuot η r / (η - 1)) (𝓝[>] 1) (𝓝 1) := by
    by_cases hr : r = 0
    · subst hr
      have hlog : Tendsto (fun η : ℝ ↦ Real.log η / (η - 1)) (𝓝[≠] 1) (𝓝 1) := by
        have hd := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
        rw [inv_one] at hd
        refine hd.congr fun η ↦ by rw [slope_def_field, Real.log_one, sub_zero]
      refine (hlog.mono_left (nhdsWithin_mono (s := Ioi 1) 1 fun _ hx ↦
        mem_compl_singleton_iff.mpr (ne_of_gt hx))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η _; simp [rpowQuot_zero]
    · have hpow : Tendsto (fun η : ℝ ↦ ((η ^ r - 1) / (η - 1)) / r) (𝓝[≠] 1) (𝓝 (r / r)) := by
        have hd := ((Real.hasDerivAt_rpow_const (p := r)
          (Or.inl one_ne_zero)).tendsto_slope).div_const r
        rw [Real.one_rpow, mul_one] at hd
        refine hd.congr fun η ↦ by rw [slope_def_field, Real.one_rpow]
      rw [div_self hr] at hpow
      refine (hpow.mono_left (nhdsWithin_mono (s := Ioi 1) 1 fun _ hx ↦
        mem_compl_singleton_iff.mpr (ne_of_gt hx))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with η _
      rw [rpowQuot_of_ne_zero η hr]; ring
  have hinv := hslope.inv₀ one_ne_zero; rw [inv_one] at hinv
  refine hinv.congr' ?_; filter_upwards [self_mem_nhdsWithin] with η _; rw [inv_div]

/-! ### Section 1: Mixing Scaling and Algorithm `IGa1` -/

/-- Parameter scaling identity $K^*_{\beta/p, \gamma, 1, \eta} = K^*_{\beta, \gamma, p, \eta}$. -/
theorem igaConstKStar_div_one (β γ p η : ℝ) :
    igaConstKStar (β / p) γ 1 η = igaConstKStar β γ p η := by
  simp only [igaConstKStar_def, div_one, neg_div]

/-- Pushforward of `igaMixMeasure (β / p) γ 1 η` under $z \mapsto z^{1/p}$ equals
`igaMixMeasure β γ p η`. -/
theorem igaMixMeasure_map_rpow {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    (igaMixMeasure (β / p) γ 1 η).map (fun z : ℝ ↦ z ^ (1 / p)) = igaMixMeasure β γ p η := by
  have hβp : β / p < 1 * γ := by rw [one_mul]; exact (div_lt_iff₀ hp).mpr (by linarith)
  have hint1 := integrable_of_nonneg_of_integral_eq_one'
    (integral_igaMixPDF_eq_one hγ one_pos hη hβp)
  have hint2 := integrable_of_nonneg_of_integral_eq_one' (integral_igaMixPDF_eq_one hγ hp hη hβ)
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hmap_meas : Measurable fun z : ℝ ↦ z ^ (1 / p) := by fun_prop
  ext s hs
  rw [Measure.map_apply hmap_meas hs, igaMixMeasure_def, igaMixMeasure_def,
    withDensity_apply _ (hmap_meas hs), withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hint1.integrableOn
      (ae_of_all _ (igaMixPDF_nonneg _ _ _ _)),
    ← ofReal_integral_eq_lintegral_ofReal hint2.integrableOn
      (ae_of_all _ (igaMixPDF_nonneg _ _ _ _))]
  congr 1
  have hinv_rpow {t : ℝ} (ht : 0 ≤ t) : (t ^ p) ^ (1 / p) = t := by
    rw [← Real.rpow_mul ht, mul_one_div_cancel hp.ne', Real.rpow_one]
  have hinv_div {t : ℝ} (ht : 0 ≤ t) : (t ^ (1 / p)) ^ p = t := by
    rw [← Real.rpow_mul ht, one_div_mul_cancel hp.ne', Real.rpow_one]
  have himg : (fun θ : ℝ ↦ θ ^ p) '' (Ioo 1 (η ^ (1 / p)) ∩ s) =
      (fun z : ℝ ↦ z ^ (1 / p)) ⁻¹' s ∩ Ioo 1 η := by
    ext z; simp only [mem_image, mem_inter_iff, mem_Ioo, mem_preimage]
    constructor
    · rintro ⟨θ, ⟨⟨hθ1, hθ2⟩, hθs⟩, rfl⟩
      exact ⟨by rwa [hinv_rpow (zero_lt_one.trans hθ1).le],
        by simpa using Real.rpow_lt_rpow zero_le_one hθ1 hp,
        (Real.rpow_lt_rpow (zero_lt_one.trans hθ1).le hθ2 hp).trans_eq (hinv_div hη0.le)⟩
    · rintro ⟨hzs, hz1, hzη⟩
      refine ⟨z ^ (1 / p), ⟨⟨by simpa using Real.rpow_lt_rpow zero_le_one hz1 (one_div_pos.mpr hp),
        Real.rpow_lt_rpow (zero_lt_one.trans hz1).le hzη (one_div_pos.mpr hp)⟩, hzs⟩,
        hinv_div (zero_lt_one.trans hz1).le⟩
  have hinj : InjOn (fun θ : ℝ ↦ θ ^ p) (Ioo 1 (η ^ (1 / p)) ∩ s) := fun x hx y hy hxy ↦ by
    dsimp only at hxy
    rw [← hinv_rpow (zero_lt_one.trans hx.1.1).le, hxy, hinv_rpow (zero_lt_one.trans hy.1.1).le]
  have hderiv : ∀ θ ∈ Ioo (1 : ℝ) (η ^ (1 / p)) ∩ s,
      HasDerivWithinAt (fun y : ℝ ↦ y ^ p) (p * θ ^ (p - 1)) (Ioo 1 (η ^ (1 / p)) ∩ s) θ :=
    fun θ hθ ↦ (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans hθ.1.1).ne')).hasDerivWithinAt
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (measurableSet_Ioo.inter hs) hderiv hinj (igaMixPDF (β / p) γ 1 η)
  rw [himg] at hjac
  have hcut {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) {φ : ℝ → ℝ}
      (hφ : ∀ x ∉ B, φ x = 0) : ∫ x in A, φ x = ∫ x in A ∩ B, φ x := by
    rw [← integral_indicator hA, ← integral_indicator (hA.inter hB)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hxB : x ∈ B
    · by_cases hxA : x ∈ A <;> simp [indicator, hxA, hxB]
    · by_cases hxA : x ∈ A <;> simp [indicator, hxA, hxB, hφ x hxB]
  rw [hcut (hmap_meas hs) measurableSet_Ioo (fun z hz ↦ by
      rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, h1, h2⟩
      exact (hz ⟨h1, by simpa using h2⟩).elim),
    hcut hs measurableSet_Ioo (fun θ hθ ↦ by
      rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, h1, h2⟩
      exact (hθ ⟨h1, h2⟩).elim),
    inter_comm s (Ioo 1 (η ^ (1 / p))), hjac]
  refine setIntegral_congr_fun (measurableSet_Ioo.inter hs) fun θ hθ ↦ ?_
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1.1
  have hθpη : θ ^ p < η := (Real.rpow_lt_rpow hθ0.le hθ.1.2 hp).trans_eq (hinv_div hη0.le)
  simp only [smul_eq_mul, abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos hθ0 _))]
  rw [igaMixPDF_apply,
    ite_eq_left_iff.mpr fun hn ↦
      (hn ⟨hγ, one_pos, hη, hβp, by simpa using Real.rpow_lt_rpow zero_le_one hθ.1.1 hp,
        by simpa using hθpη⟩).elim,
    igaMixPDF_apply,
    ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hβ, hθ.1.1, hθ.1.2⟩).elim,
    igaConstKStar_div_one, Real.rpow_one, one_mul, ← Real.rpow_mul hθ0.le]
  have hexp : θ ^ (p - 1) * θ ^ (p * (1 + β / p - γ - 1)) = θ ^ (p + β - p * γ - 1) := by
    rw [← Real.rpow_add hθ0]; congr 1; field_simp [hp.ne']; ring
  rw [← hexp]; ring

/-- Mixing scaling property: if $Z \sim m_{\beta/p, \gamma, 1, \eta}$, then
$Z^{1/p} \sim m_{\beta, \gamma, p, \eta}$. -/
theorem hasLaw_igaMixMeasure_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → ℝ}
    {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (hβ : β < p * γ)
    (hZ : HasLaw Z (igaMixMeasure (β / p) γ 1 η) P) :
    HasLaw (fun ω ↦ (Z ω) ^ (1 / p)) (igaMixMeasure β γ p η) P := by
  have hm : Measurable fun z : ℝ ↦ z ^ (1 / p) := by fun_prop
  simpa only [Function.comp_def, igaMixMeasure_map_rpow hγ hp hη hβ] using
    (hasLaw_map hm.aemeasurable).fun_comp hZ

/-- Algorithm `IGa1`: if $Y \sim \mathrm{Ga}(\gamma - \beta/p, 1)$ and
$Z \sim m_{\beta/p, \gamma, 1, \eta}$ are independent, then
$(Y / Z)^{1/p} \sim \mathrm{IGa}(\beta, \gamma, p, \eta)$. -/
theorem hasLaw_iga1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y Z : Ω → ℝ}
    {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (hβ : β < p * γ)
    (hYZ : IndepFun Y Z P)
    (hY : HasLaw Y (ProbabilityTheory.gammaMeasure (γ - β / p) 1) P)
    (hZ : HasLaw Z (igaMixMeasure (β / p) γ 1 η) P) :
    HasLaw (fun ω ↦ (Y ω / Z ω) ^ (1 / p)) (igaMeasure β γ p η) P := by
  have hβp : β / p < 1 * γ := by rw [one_mul]; exact (div_lt_iff₀ hp).mpr (by linarith)
  have _ := isProbabilityMeasure_igaMixMeasure hγ one_pos hη hβp
  have hZ_rpow : HasLaw (fun ω ↦ (Z ω) ^ (1 / p))
      (volume.withDensity fun θ ↦ ENNReal.ofReal (igaMixPDF β γ p η θ)) P := by
    rw [← igaMixMeasure_def]; exact hasLaw_igaMixMeasure_rpow hγ hp hη hβ hZ
  have hY' : HasLaw Y (ProbabilityTheory.gammaMeasure ((p * γ - β) / p) 1) P := by
    rwa [show (p * γ - β) / p = γ - β / p by field_simp [hp.ne']]
  have hm_nonpos : ∀ θ ≤ 0, igaMixPDF β γ p η θ = 0 := fun θ hθ ↦ by
    rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, h1, _⟩; linarith
  have hggsm := hasLaw_ggsmMeasure (sub_pos.mpr hβ) hp (measurable_igaMixPDF β γ p η)
    (igaMixPDF_nonneg β γ p η) hm_nonpos (setIntegral_igaMixPDF_Ioi_zero_eq_one hγ hp hη hβ)
    (hYZ.comp measurable_id (by fun_prop : Measurable fun z : ℝ ↦ z ^ (1 / p))) hY' hZ_rpow
  rw [← igaMeasure_eq_ggsmMeasure hγ hp hη hβ] at hggsm
  refine hggsm.congr ?_
  have hY_pos : ∀ᵐ ω ∂P, 0 < Y ω := (ae_map_iff hY.aemeasurable measurableSet_Ioi).mp
    (hY.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure (γ - β / p) 1)
  have hZ_pos : ∀ᵐ ω ∂P, 0 < Z ω := by
    refine (ae_map_iff hZ.aemeasurable measurableSet_Ioi).mp ?_
    rw [hZ.map_eq, igaMixMeasure_def, ae_iff, show {z : ℝ | ¬ 0 < z} = (Ioi (0 : ℝ))ᶜ by rfl,
      withDensity_apply _ measurableSet_Ioi.compl]
    refine (setLIntegral_eq_zero_iff measurableSet_Ioi.compl
      (ENNReal.measurable_ofReal.comp (measurable_igaMixPDF _ _ _ _))).mpr
      (ae_of_all _ fun z hz ↦ ?_)
    rw [mem_compl_iff, mem_Ioi, not_lt] at hz; dsimp only [Function.comp_def]
    rw [igaMixPDF_apply,
      ite_eq_right_iff.mpr fun h ↦ (not_lt_of_ge hz (zero_lt_one.trans h.2.2.2.2.1)).elim,
      ENNReal.ofReal_zero]
  filter_upwards [hY_pos, hZ_pos] with ω hYω hZω; exact Real.div_rpow hYω.le hZω.le (1 / p)

/-! ### Section 2: Algorithm `IGa2` ($\varphi_1$, $V_1$, and $1/V_1 \to 1$) -/

/-- Acceptance ratio $\varphi_1(u) = \frac{\Gamma(\gamma+1)}{(\eta-1)^\gamma} G_\gamma((\eta-1)u)
u^{-\gamma}$ for Algorithm `IGa2` (guarded to $0$ outside $\gamma > 0$, $\eta > 1$, $u > 0$). -/
def igaAcceptPhi1 (γ η u : ℝ) : ℝ :=
  if 0 < γ ∧ 1 < η ∧ 0 < u then
    Real.Gamma (γ + 1) / (η - 1) ^ γ * TauCeti.regularizedGamma γ ((η - 1) * u) * u ^ (-γ)
  else 0

theorem igaAcceptPhi1_def (γ η : ℝ) :
    igaAcceptPhi1 γ η = fun u ↦
      if 0 < γ ∧ 1 < η ∧ 0 < u then
        Real.Gamma (γ + 1) / (η - 1) ^ γ * TauCeti.regularizedGamma γ ((η - 1) * u) * u ^ (-γ)
      else 0 := by rfl

@[simp, grind =]
theorem igaAcceptPhi1_apply (γ η u : ℝ) :
    igaAcceptPhi1 γ η u =
      if 0 < γ ∧ 1 < η ∧ 0 < u then
        Real.Gamma (γ + 1) / (η - 1) ^ γ * TauCeti.regularizedGamma γ ((η - 1) * u) * u ^ (-γ)
      else 0 := by rfl

/-- Evaluation of `igaAcceptPhi1` for valid positive parameters. -/
theorem igaAcceptPhi1_of_pos {γ η u : ℝ} (hγ : 0 < γ) (hη : 1 < η) (hu : 0 < u) :
    igaAcceptPhi1 γ η u =
      Real.Gamma (γ + 1) / (η - 1) ^ γ * TauCeti.regularizedGamma γ ((η - 1) * u) * u ^ (-γ) := by
  rw [igaAcceptPhi1_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hη, hu⟩).elim]

/-- Pointwise nonnegativity of `igaAcceptPhi1`. -/
theorem igaAcceptPhi1_nonneg (γ η u : ℝ) : 0 ≤ igaAcceptPhi1 γ η u := by
  rw [igaAcceptPhi1_apply]; split_ifs with h
  · exact mul_nonneg (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.rpow_nonneg (sub_pos.mpr h.2.1).le _)) (TauCeti.regularizedGamma_nonneg _ _))
      (Real.rpow_nonneg h.2.2.le _)
  · exact le_rfl

/-- Pointwise upper bound `igaAcceptPhi1 γ η u ≤ 1`. -/
theorem igaAcceptPhi1_le_one (γ η u : ℝ) : igaAcceptPhi1 γ η u ≤ 1 := by
  rw [igaAcceptPhi1_apply]; split_ifs with h
  · obtain ⟨hγ, hη, hu⟩ := h
    have hη1 : 0 < η - 1 := sub_pos.mpr hη
    have hx : 0 < (η - 1) * u := mul_pos hη1 hu
    have hpow_eq : ∫ t in Ioo (0 : ℝ) ((η - 1) * u), t ^ (γ - 1) = ((η - 1) * u) ^ γ / γ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx.le,
        integral_rpow (Or.inl (by linarith : -1 < γ - 1)), sub_add_cancel,
        Real.zero_rpow hγ.ne', sub_zero]
    have hle_int : ∫ t in Ioo (0 : ℝ) ((η - 1) * u), t ^ (γ - 1) * Real.exp (-t) ≤
        ((η - 1) * u) ^ γ / γ := by
      rw [← hpow_eq]
      refine setIntegral_mono_on (integrableOn_rpow_sub_one_mul_exp_neg hγ _)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx.le).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
        measurableSet_Ioo fun t ht ↦ mul_le_of_le_one_right (Real.rpow_nonneg ht.1.le _)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.1.le))
    have hreg : TauCeti.regularizedGamma γ ((η - 1) * u) ≤
        ((η - 1) * u) ^ γ / Real.Gamma (γ + 1) := by
      rw [regularizedGamma_eq_setIntegral_Ioo γ hx.le, Real.Gamma_add_one hγ.ne']
      calc (Real.Gamma γ)⁻¹ * ∫ t in Ioo 0 ((η - 1) * u), t ^ (γ - 1) * Real.exp (-t)
          ≤ (Real.Gamma γ)⁻¹ * (((η - 1) * u) ^ γ / γ) :=
            mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr (Real.Gamma_pos_of_pos hγ).le)
        _ = ((η - 1) * u) ^ γ / (γ * Real.Gamma γ) := by ring
    have hcoef_nn : 0 ≤ Real.Gamma (γ + 1) / (η - 1) ^ γ * u ^ (-γ) :=
      mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (add_pos hγ one_pos)).le
        (Real.rpow_nonneg hη1.le _)) (Real.rpow_nonneg hu.le _)
    calc Real.Gamma (γ + 1) / (η - 1) ^ γ * TauCeti.regularizedGamma γ ((η - 1) * u) * u ^ (-γ)
        = (Real.Gamma (γ + 1) / (η - 1) ^ γ * u ^ (-γ)) *
            TauCeti.regularizedGamma γ ((η - 1) * u) := by ring
      _ ≤ (Real.Gamma (γ + 1) / (η - 1) ^ γ * u ^ (-γ)) *
            (((η - 1) * u) ^ γ / Real.Gamma (γ + 1)) := mul_le_mul_of_nonneg_left hreg hcoef_nn
      _ = 1 := by
          rw [Real.mul_rpow hη1.le hu.le, Real.rpow_neg hu.le]
          field_simp [(Real.Gamma_pos_of_pos (add_pos hγ one_pos)).ne',
            (Real.rpow_pos_of_pos hη1 γ).ne', (Real.rpow_pos_of_pos hu γ).ne']
  · exact zero_le_one

/-- Measurability of `igaAcceptPhi1 γ η`. -/
theorem measurable_igaAcceptPhi1 (γ η : ℝ) : Measurable (igaAcceptPhi1 γ η) := by
  rw [igaAcceptPhi1_def]; by_cases h : 0 < γ ∧ 1 < η
  · have hreg : Measurable fun u : ℝ ↦ TauCeti.regularizedGamma γ ((η - 1) * u) :=
      TauCeti.measurable_regularizedGamma.comp
        (by fun_prop : Measurable fun u : ℝ ↦ (γ, (η - 1) * u))
    have heq : (fun u ↦ if 0 < γ ∧ 1 < η ∧ 0 < u then
          Real.Gamma (γ + 1) / (η - 1) ^ γ * TauCeti.regularizedGamma γ ((η - 1) * u) * u ^ (-γ)
        else 0) = (Ioi 0).indicator fun u ↦ Real.Gamma (γ + 1) / (η - 1) ^ γ *
          TauCeti.regularizedGamma γ ((η - 1) * u) * u ^ (-γ) := by
      ext u; simp [indicator, mem_Ioi, h.1, h.2]
    rw [heq]; exact ((measurable_const.mul hreg).mul (by fun_prop)).indicator measurableSet_Ioi
  · have heq : (fun u : ℝ ↦ if 0 < γ ∧ 1 < η ∧ 0 < u then
          Real.Gamma (γ + 1) / (η - 1) ^ γ * TauCeti.regularizedGamma γ ((η - 1) * u) * u ^ (-γ)
        else 0) = 0 := by ext u; exact ite_eq_right_iff.mpr fun hh ↦ (h ⟨hh.1, hh.2.1⟩).elim
    rw [heq]; exact measurable_const

private theorem image_rpow_sub_one_Ioo {p η : ℝ} (hp : 0 < p) (hη : 1 < η) :
    (fun θ : ℝ ↦ θ ^ p - 1) '' Ioo (1 : ℝ) (η ^ (1 / p)) = Ioo 0 (η - 1) := by
  ext x; simp only [mem_image, mem_Ioo]; constructor
  · rintro ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩
    have h2 : θ ^ p < η := (Real.rpow_lt_rpow (zero_lt_one.trans hθ1).le hθ2 hp).trans_eq
      (by rw [← Real.rpow_mul (zero_lt_one.trans hη).le, one_div_mul_cancel hp.ne', Real.rpow_one])
    exact ⟨sub_pos.mpr (by simpa using Real.rpow_lt_rpow zero_le_one hθ1 hp), sub_lt_sub_right h2 1⟩
  · rintro ⟨hx0, hx1⟩; have h1 : 1 < x + 1 := by linarith
    refine ⟨(x + 1) ^ (1 / p),
      ⟨by simpa using Real.rpow_lt_rpow zero_le_one h1 (one_div_pos.mpr hp),
       Real.rpow_lt_rpow (zero_lt_one.trans h1).le (by linarith) (one_div_pos.mpr hp)⟩, by
      rw [← Real.rpow_mul (zero_lt_one.trans h1).le, one_div_mul_cancel hp.ne',
        Real.rpow_one, add_sub_cancel_right]⟩

private theorem injOn_rpow_sub_one_Ioo {p b : ℝ} (hp : 0 < p) :
    InjOn (fun θ : ℝ ↦ θ ^ p - 1) (Ioo (1 : ℝ) b) := fun x hx y hy hxy ↦ by
  dsimp only at hxy; have hpow : x ^ p = y ^ p := by linarith
  have hinv (t : ℝ) (ht : 0 ≤ t) : (t ^ p) ^ (1 / p) = t := by
    rw [← Real.rpow_mul ht, mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [← hinv x (zero_lt_one.trans hx.1).le, hpow, hinv y (zero_lt_one.trans hy.1).le]

private theorem setIntegral_rpow_sub_one_mul_Ioo {γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) :
    ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)), (θ ^ p - 1) ^ (γ - 1) * θ ^ (p - 1) =
      (η - 1) ^ γ / (p * γ) := by
  have hη1 : 0 < η - 1 := sub_pos.mpr hη
  have hderiv : ∀ θ ∈ Ioo (1 : ℝ) (η ^ (1 / p)),
      HasDerivWithinAt (fun y : ℝ ↦ y ^ p - 1) (p * θ ^ (p - 1)) (Ioo 1 (η ^ (1 / p))) θ :=
    fun θ hθ ↦ ((Real.hasDerivAt_rpow_const
      (Or.inl (zero_lt_one.trans hθ.1).ne')).sub_const 1).hasDerivWithinAt
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    (injOn_rpow_sub_one_Ioo hp) (fun x : ℝ ↦ x ^ (γ - 1))
  rw [image_rpow_sub_one_Ioo hp hη, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hη1.le, integral_rpow (Or.inl (by linarith : -1 < γ - 1)),
    sub_add_cancel, Real.zero_rpow hγ.ne', sub_zero] at hjac
  have hrew : ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)), |p * θ ^ (p - 1)| • (θ ^ p - 1) ^ (γ - 1) =
      p * ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)), (θ ^ p - 1) ^ (γ - 1) * θ ^ (p - 1) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    rw [smul_eq_mul, abs_of_pos (mul_pos hp (Real.rpow_pos_of_pos (zero_lt_one.trans hθ.1) _))]
    ring
  rw [hrew] at hjac
  have hdiv := eq_div_of_mul_eq hp.ne' (by rw [mul_comm, ← hjac])
  rw [hdiv]; ring

private theorem setIntegral_exp_mul_rpow_sub_one_mul_Ioo {γ p η u : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hu : 0 < u) :
    ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
        Real.exp (-u * (θ ^ p - 1)) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p - 1) =
      Real.Gamma γ * TauCeti.regularizedGamma γ ((η - 1) * u) / (p * u ^ γ) := by
  have hη1 : 0 < η - 1 := sub_pos.mpr hη
  set f : ℝ → ℝ := fun θ ↦ u * (θ ^ p - 1)
  have himg : f '' Ioo (1 : ℝ) (η ^ (1 / p)) = Ioo 0 ((η - 1) * u) := by
    have himg1 := image_rpow_sub_one_Ioo hp hη; ext t; simp only [f, mem_image, mem_Ioo]
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have hmem : θ ^ p - 1 ∈ Ioo 0 (η - 1) := himg1 ▸ mem_image_of_mem _ hθ
      exact ⟨mul_pos hu hmem.1, by nlinarith [hmem.2]⟩
    · rintro ⟨ht0, ht1⟩
      have hmem : t / u ∈ Ioo 0 (η - 1) := ⟨div_pos ht0 hu, (div_lt_iff₀ hu).mpr ht1⟩
      rw [← himg1] at hmem; rcases hmem with ⟨θ, hθ, hθeq⟩
      exact ⟨θ, hθ, by dsimp only at hθeq; rw [hθeq]; field_simp [hu.ne']⟩
  have hinj : InjOn f (Ioo (1 : ℝ) (η ^ (1 / p))) := fun x hx y hy hxy ↦
    injOn_rpow_sub_one_Ioo hp hx hy (mul_left_cancel₀ hu.ne' hxy)
  have hderiv : ∀ θ ∈ Ioo (1 : ℝ) (η ^ (1 / p)),
      HasDerivWithinAt f (u * (p * θ ^ (p - 1))) (Ioo 1 (η ^ (1 / p))) θ :=
    fun θ hθ ↦ (((Real.hasDerivAt_rpow_const
      (Or.inl (zero_lt_one.trans hθ.1).ne')).sub_const 1).const_mul u).hasDerivWithinAt
  have hreg : ∫ t in Ioo (0 : ℝ) ((η - 1) * u), t ^ (γ - 1) * Real.exp (-t) =
      Real.Gamma γ * TauCeti.regularizedGamma γ ((η - 1) * u) := by
    rw [regularizedGamma_eq_setIntegral_Ioo γ (mul_pos hη1 hu).le,
      ← mul_assoc, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hγ).ne', one_mul]
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv
    hinj (fun t : ℝ ↦ t ^ (γ - 1) * Real.exp (-t))
  rw [himg, hreg] at hjac
  have hrew : ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
      |u * (p * θ ^ (p - 1))| • ((f θ) ^ (γ - 1) * Real.exp (-f θ)) =
      (p * u ^ γ) * ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
        Real.exp (-u * (θ ^ p - 1)) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p - 1) := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
    have hθp1 : 0 < θ ^ p - 1 := sub_pos.mpr (by simpa using Real.rpow_lt_rpow zero_le_one hθ.1 hp)
    rw [smul_eq_mul, abs_of_pos (mul_pos hu (mul_pos hp (Real.rpow_pos_of_pos hθ0 _)))]
    dsimp only [f]
    rw [Real.mul_rpow hu.le hθp1.le, show -(u * (θ ^ p - 1)) = -u * (θ ^ p - 1) by ring]
    have hu_comb : u * u ^ (γ - 1) = u ^ γ := by
      conv_lhs => lhs; rw [← Real.rpow_one u]
      rw [← Real.rpow_add hu, add_sub_cancel]
    calc u * (p * θ ^ (p - 1)) *
          (u ^ (γ - 1) * (θ ^ p - 1) ^ (γ - 1) * Real.exp (-u * (θ ^ p - 1)))
        = p * (u * u ^ (γ - 1)) *
            (Real.exp (-u * (θ ^ p - 1)) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p - 1)) := by ring
      _ = _ := by rw [hu_comb]
  rw [hrew] at hjac
  exact eq_div_of_mul_eq (mul_pos hp (Real.rpow_pos_of_pos hu γ)).ne' (by rw [mul_comm, ← hjac])

/-- Integral representation (L203–204) of `igaAcceptPhi1 γ η u` for $u > 0$. -/
theorem igaAcceptPhi1_eq_integral {γ p η u : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hu : 0 < u) :
    igaAcceptPhi1 γ η u =
      (∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)),
        Real.exp (-u * (θ ^ p - 1)) * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p - 1)) /
      (∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)), (θ ^ p - 1) ^ (γ - 1) * θ ^ (p - 1)) := by
  rw [igaAcceptPhi1_of_pos hγ hη hu, setIntegral_exp_mul_rpow_sub_one_mul_Ioo hγ hp hη hu,
    setIntegral_rpow_sub_one_mul_Ioo hγ hp hη, Real.Gamma_add_one hγ.ne', Real.rpow_neg hu.le]
  field_simp [hp.ne', hγ.ne', (Real.rpow_pos_of_pos (sub_pos.mpr hη) γ).ne',
    (Real.rpow_pos_of_pos hu γ).ne']

private theorem setIntegral_igaMixPDF_Ioi_eq_Ioo {β γ p η : ℝ} (g : ℝ → ℝ) :
    ∫ θ in Ioi (1 : ℝ), g θ * igaMixPDF β γ p η θ =
      ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)), g θ * igaMixPDF β γ p η θ := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (1 : ℝ)) fun θ hθ ↦ by
      rw [igaMixPDF_apply]; split_ifs with h
      · exact (hθ h.2.2.2.2.1).elim
      · rw [mul_zero],
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 1 (η ^ (1 / p))) fun θ hθ ↦ by
      rw [igaMixPDF_apply]; split_ifs with h
      · exact (hθ ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩).elim
      · rw [mul_zero]]

private theorem setIntegral_rpow_mul_igaMixPDF_eq {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * γ) (w : ℝ → ℝ) :
    ∫ θ in Ioi (1 : ℝ), w θ * θ ^ (p * γ - β) * igaMixPDF β γ p η θ =
      (p / igaConstKStar β γ p η) *
        ∫ θ in Ioo (1 : ℝ) (η ^ (1 / p)), w θ * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p - 1) := by
  rw [setIntegral_igaMixPDF_Ioi_eq_Ioo (fun θ ↦ w θ * θ ^ (p * γ - β)), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  rw [igaMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ, hp, hη, hβ, hθ.1, hθ.2⟩).elim]
  have hθcomb : θ ^ (p * γ - β) * θ ^ (p + β - p * γ - 1) = θ ^ (p - 1) := by
    rw [← Real.rpow_add hθ0]; congr 1; ring
  calc w θ * θ ^ (p * γ - β) *
        (p / igaConstKStar β γ p η * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p + β - p * γ - 1))
      = (p / igaConstKStar β γ p η) * (w θ * (θ ^ p - 1) ^ (γ - 1) *
          (θ ^ (p * γ - β) * θ ^ (p + β - p * γ - 1))) := by ring
    _ = (p / igaConstKStar β γ p η) * (w θ * (θ ^ p - 1) ^ (γ - 1) * θ ^ (p - 1)) := by
        rw [hθcomb]

/-- Coincidence of `igaAcceptPhi1 γ η u` with
`ggsmAcceptRatio (p * γ - β) p 1 (igaMixPDF β γ p η) u` for $u > 0$. -/
theorem igaAcceptPhi1_eq_ggsmAcceptRatio {β γ p η u : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) (hu : 0 < u) :
    igaAcceptPhi1 γ η u = ggsmAcceptRatio (p * γ - β) p 1 (igaMixPDF β γ p η) u := by
  rw [igaAcceptPhi1_eq_integral hγ hp hη hu, ggsmAcceptRatio_apply, Real.one_rpow]
  have hnum := setIntegral_rpow_mul_igaMixPDF_eq hγ hp hη hβ fun θ ↦ Real.exp (-u * (θ ^ p - 1))
  have hden := setIntegral_rpow_mul_igaMixPDF_eq hγ hp hη hβ fun _ ↦ 1
  simp only [one_mul] at hden
  rw [hnum, hden, mul_div_mul_left _ _ (div_pos hp (igaConstKStar_pos β p hγ hη)).ne']

/-- Envelope constant $V_1 = (\eta - 1)^\gamma / (\gamma K^*_{\beta,\gamma,p,\eta})$ for
Algorithm `IGa2`. -/
def igaEnvelopeV1 (β γ p η : ℝ) : ℝ :=
  (η - 1) ^ γ / (γ * igaConstKStar β γ p η)

theorem igaEnvelopeV1_def (β γ p η : ℝ) :
    igaEnvelopeV1 β γ p η = (η - 1) ^ γ / (γ * igaConstKStar β γ p η) := by rfl

/-- Equality `igaEnvelopeV1 β γ p η = ggsmEnvelopeConst (p * γ - β) 1 (igaMixPDF β γ p η)`. -/
theorem igaEnvelopeV1_eq_ggsmEnvelopeConst {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    igaEnvelopeV1 β γ p η = ggsmEnvelopeConst (p * γ - β) 1 (igaMixPDF β γ p η) := by
  rw [igaEnvelopeV1_def, ggsmEnvelopeConst_apply, Real.one_rpow, one_mul]
  have hcongr := setIntegral_rpow_mul_igaMixPDF_eq hγ hp hη hβ fun _ ↦ 1
  simp only [one_mul] at hcongr
  rw [hcongr, setIntegral_rpow_sub_one_mul_Ioo hγ hp hη]
  field_simp [hp.ne']

private theorem integrableOn_igaMixPDF_rpow_Ioi {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p)
    (hη : 1 < η) (hβ : β < p * γ) :
    IntegrableOn (fun θ ↦ θ ^ (p * γ - β) * igaMixPDF β γ p η θ) (Ioi 1) := by
  have hm_int := integrable_of_nonneg_of_integral_eq_one' (integral_igaMixPDF_eq_one hγ hp hη hβ)
  have hmeas : AEStronglyMeasurable (fun θ ↦ θ ^ (p * γ - β) * igaMixPDF β γ p η θ)
      (volume.restrict (Ioi (1 : ℝ))) :=
    ((by fun_prop : Measurable fun θ : ℝ ↦ θ ^ (p * γ - β)).mul
      (measurable_igaMixPDF β γ p η)).aestronglyMeasurable
  set C := (η ^ (1 / p)) ^ (p * γ - β)
  refine (hm_int.integrableOn.const_mul C).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
  have hθ0 : 0 < θ := zero_lt_one.trans hθ
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hθ0.le _) (igaMixPDF_nonneg _ _ _ _ _))]
  by_cases hθu : θ < η ^ (1 / p)
  · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hθ0.le hθu.le (sub_pos.mpr hβ).le)
      (igaMixPDF_nonneg _ _ _ _ _)
  · rw [igaMixPDF_apply, ite_eq_right_iff.mpr fun hn ↦ (hθu hn.2.2.2.2.2).elim, mul_zero,
      mul_zero]

private theorem igaMixPDF_supp_Ioi_one {β γ p η θ : ℝ} (hθ : θ < 1) :
    igaMixPDF β γ p η θ = 0 := by
  rw [igaMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, _, h1, _⟩; linarith

/-- Bound $1 \le V_1$ for valid `IGa2` parameters. -/
theorem one_le_igaEnvelopeV1 {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    1 ≤ igaEnvelopeV1 β γ p η := by
  rw [igaEnvelopeV1_eq_ggsmEnvelopeConst hγ hp hη hβ]
  exact one_le_ggsmEnvelopeConst (sub_pos.mpr hβ) one_pos (igaMixPDF_nonneg β γ p η)
    (integrableOn_igaMixPDF_rpow_Ioi hγ hp hη hβ) (setIntegral_igaMixPDF_Ioi_one_eq_one hγ hp hη hβ)

private theorem iga2_accept_event_ae_eq {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    {q : ℝ × ℝ | q.2 ≤ igaAcceptPhi1 γ η q.1} =ᵐ[
        (ProbabilityTheory.gammaMeasure (γ - β / p) 1).prod
          (TauCeti.Probability.uniformMeasure 0 1)]
      {q : ℝ × ℝ | q.2 ≤ ggsmAcceptRatio (p * γ - β) p 1 (igaMixPDF β γ p η) (q.1 / 1 ^ p)} := by
  have hpos : ∀ᵐ q ∂((ProbabilityTheory.gammaMeasure (γ - β / p) 1).prod
      (TauCeti.Probability.uniformMeasure 0 1)), 0 < q.1 := ae_iff.mpr (by
    have hsub : {q : ℝ × ℝ | ¬ 0 < q.1} = {y : ℝ | ¬ 0 < y} ×ˢ univ := by ext q; simp
    rw [hsub, Measure.prod_prod, ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure _ 1), zero_mul])
  filter_upwards [hpos] with q hq
  simp only [Real.one_rpow, div_one, igaAcceptPhi1_eq_ggsmAcceptRatio hγ hp hη hβ hq]

/-- Single-iteration acceptance probability $1 / V_1$ for Algorithm `IGa2`. -/
theorem iga2AcceptProb_eq {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    ((ProbabilityTheory.gammaMeasure (γ - β / p) 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).real
        {q : ℝ × ℝ | q.2 ≤ igaAcceptPhi1 γ η q.1} = 1 / igaEnvelopeV1 β γ p η := by
  rw [measureReal_congr (iga2_accept_event_ae_eq hγ hp hη hβ),
    igaEnvelopeV1_eq_ggsmEnvelopeConst hγ hp hη hβ,
    ← show (p * γ - β) / p = γ - β / p by field_simp [hp.ne']]
  exact ggsmAcceptProb_eq (sub_pos.mpr hβ) hp one_pos (measurable_igaMixPDF β γ p η)
    (igaMixPDF_nonneg β γ p η) (fun θ hθ ↦ igaMixPDF_supp_Ioi_one hθ)
    (integrableOn_igaMixPDF_rpow_Ioi hγ hp hη hβ) (setIntegral_igaMixPDF_Ioi_one_eq_one hγ hp hη hβ)

/-- Single-iteration rejection probability $1 - 1 / V_1$ for Algorithm `IGa2`. -/
theorem iga2RejectProb_eq {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η)
    (hβ : β < p * γ) :
    ((ProbabilityTheory.gammaMeasure (γ - β / p) 1).prod
        (TauCeti.Probability.uniformMeasure 0 1)).real
        {q : ℝ × ℝ | igaAcceptPhi1 γ η q.1 < q.2} = 1 - 1 / igaEnvelopeV1 β γ p η := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure (γ - β / p) 1) :=
    isProbabilityMeasure_gammaMeasure (sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))) one_pos
  have hA : MeasurableSet {q : ℝ × ℝ | q.2 ≤ igaAcceptPhi1 γ η q.1} :=
    measurableSet_le measurable_snd ((measurable_igaAcceptPhi1 γ η).comp measurable_fst)
  rw [show {q : ℝ × ℝ | igaAcceptPhi1 γ η q.1 < q.2} =
      {q : ℝ × ℝ | q.2 ≤ igaAcceptPhi1 γ η q.1}ᶜ by ext q; simp [not_le],
    measureReal_compl hA, probReal_univ, iga2AcceptProb_eq hγ hp hη hβ]

/-- Algorithm `IGa2`: if $Y \sim \mathrm{Ga}(\gamma - \beta/p, 1)$ and $U \sim U(0, 1)$ are
independent, then conditional on $U \le \varphi_1(Y)$, the variable $Y^{1/p}$ has distribution
$\mathrm{IGa}(\beta, \gamma, p, \eta)$. -/
theorem hasLaw_iga2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y U : Ω → ℝ}
    {β γ p η : ℝ} (hγ : 0 < γ) (hp : 0 < p) (hη : 1 < η) (hβ : β < p * γ)
    (hYU : IndepFun Y U P) (hY : HasLaw Y (ProbabilityTheory.gammaMeasure (γ - β / p) 1) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ (Y ω) ^ (1 / p)) (igaMeasure β γ p η)
      (P[|{ω | U ω ≤ igaAcceptPhi1 γ η (Y ω)}]) := by
  have hY' : HasLaw Y (ProbabilityTheory.gammaMeasure ((p * γ - β) / p) 1) P := by
    rwa [show (p * γ - β) / p = γ - β / p by field_simp [hp.ne']]
  have hggsm := hasLaw_cond_ggsmAccept (sub_pos.mpr hβ) hp one_pos (measurable_igaMixPDF β γ p η)
    (igaMixPDF_nonneg β γ p η) (fun θ hθ ↦ igaMixPDF_supp_Ioi_one hθ)
    (integrableOn_igaMixPDF_rpow_Ioi hγ hp hη hβ) (setIntegral_igaMixPDF_Ioi_one_eq_one hγ hp hη hβ)
    hYU hY' hU
  have hY_pos : ∀ᵐ ω ∂P, 0 < Y ω := (ae_map_iff hY.aemeasurable measurableSet_Ioi).mp
    (hY.map_eq.symm ▸ TauCeti.Probability.ae_pos_gammaMeasure (γ - β / p) 1)
  have hae : {ω | U ω ≤ ggsmAcceptRatio (p * γ - β) p 1 (igaMixPDF β γ p η) (Y ω / 1 ^ p)} =ᵐ[P]
      {ω | U ω ≤ igaAcceptPhi1 γ η (Y ω)} := by
    filter_upwards [hY_pos] with ω hYω
    simp only [Real.one_rpow, div_one, igaAcceptPhi1_eq_ggsmAcceptRatio hγ hp hη hβ hYω]
  have hcond_eq :
      P[|{ω | U ω ≤ ggsmAcceptRatio (p * γ - β) p 1 (igaMixPDF β γ p η) (Y ω / 1 ^ p)}] =
        P[|{ω | U ω ≤ igaAcceptPhi1 γ η (Y ω)}] := by
    rw [ProbabilityTheory.cond, ProbabilityTheory.cond, measure_congr hae,
      Measure.restrict_congr_set hae]
  rw [hcond_eq, ← igaMeasure_eq_ggsmMeasure hγ hp hη hβ] at hggsm; simpa only [div_one] using hggsm

/-- Small-$\eta$ limit: $1 / V_1 \to 1$ as $\eta \downarrow 1$. -/
theorem tendsto_iga2AcceptProb_one (β : ℝ) {γ : ℝ} (p : ℝ) (hγ : 0 < γ) :
    Tendsto (fun η ↦ 1 / igaEnvelopeV1 β γ p η) (𝓝[>] 1) (𝓝 1) := by
  refine (tendsto_igaConstKStar_div β p hγ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η _; rw [igaEnvelopeV1_def]; field_simp

/-! ### Section 3: Algorithm `M0` ($\gamma = 1$) -/

private theorem igaMixPDF_one_eq_zero_of_notMem {β γ η θ : ℝ} (hθ : θ ∉ Ioo 1 η) :
    igaMixPDF β γ 1 η θ = 0 := by
  rw [igaMixPDF_apply, ite_eq_right_iff]
  rintro ⟨_, _, _, _, ha, hb⟩; exact (hθ ⟨ha, by simpa using hb⟩).elim

private theorem powerMixPDF_eq_zero_of_notMem {δ η θ : ℝ} (hθ : θ ∉ Ioo 1 η) :
    powerMixPDF δ η θ = 0 := by
  rw [powerMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, ha, hb⟩; exact (hθ ⟨ha, hb⟩).elim

/-- Exact evaluation $K^*_{\beta, 1, 1, \eta} = \mathrm{rpowQuot}(\eta, \beta)$ for $\eta > 1$. -/
theorem igaConstKStar_one_one (β : ℝ) {η : ℝ} (hη : 1 < η) :
    igaConstKStar β 1 1 η = rpowQuot η β := by
  rw [igaConstKStar_eq_setIntegral_Ioo β 1 1 hη, sub_self]
  have hcongr : ∀ x ∈ Ioo (1 : ℝ) η, (x - 1) ^ (0 : ℝ) * x ^ (β / 1 - 1) = x ^ (β - 1) :=
    fun x _ ↦ by rw [Real.rpow_zero, one_mul, div_one]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_rpow_Ioo_one hη (β - 1),
    sub_add_cancel]

/-- When $\gamma = 1$ and $\beta < 1$, `igaMixPDF β 1 1 η = powerMixPDF (β - 1) η`. -/
theorem igaMixPDF_one_one_eq_powerMixPDF {β : ℝ} (hβ : β < 1) (η : ℝ) :
    igaMixPDF β 1 1 η = powerMixPDF (β - 1) η := by
  ext θ
  by_cases hθ : 1 < η ∧ 1 < θ ∧ θ < η
  · rw [igaMixPDF_apply, powerMixPDF_apply,
      ite_eq_left_iff.mpr fun hn ↦ (hn ⟨one_pos, one_pos, hθ.1, by linarith, hθ.2.1,
        by simpa using hθ.2.2⟩).elim,
      ite_eq_left_iff.mpr fun hn ↦ (hn hθ).elim,
      igaConstKStar_one_one β hθ.1, sub_self, Real.rpow_zero, mul_one, sub_add_cancel,
      show (1 : ℝ) + β - 1 * 1 - 1 = β - 1 by ring, one_div, div_eq_inv_mul]
  · rw [igaMixPDF_apply, ite_eq_right_iff.mpr fun hp ↦ (hθ ⟨hp.2.2.1, hp.2.2.2.2.1,
        by simpa using hp.2.2.2.2.2⟩).elim,
      powerMixPDF_apply, ite_eq_right_iff.mpr fun hp ↦ (hθ hp).elim]

/-- Measure-level coincidence `igaMixMeasure β 1 1 η = powerMixMeasure (β - 1) η` for $\beta < 1$.
-/
theorem igaMixMeasure_one_one_eq_powerMixMeasure {β : ℝ} (hβ : β < 1) (η : ℝ) :
    igaMixMeasure β 1 1 η = powerMixMeasure (β - 1) η := by
  rw [igaMixMeasure_def, powerMixMeasure_def]; congr 1; ext θ
  rw [igaMixPDF_one_one_eq_powerMixPDF hβ η]

/-- Explicit Step-2 formula of Algorithm `M0` for `powerMixSampler (β - 1) η u`. -/
theorem powerMixSampler_sub_one (β η u : ℝ) :
    powerMixSampler (β - 1) η u =
      if β = 0 then η ^ u else (u * (η ^ β - 1) + 1) ^ (1 / β) := by
  rw [powerMixSampler_apply]
  simp only [show β - 1 = -1 ↔ β = 0 from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    sub_add_cancel]
  split_ifs <;> [rfl; ring_nf]

/-- Algorithm `M0`: for $\gamma = 1$, $\eta > 1$, $\beta < 1$, and $U \sim U(0, 1)$,
`powerMixSampler (β - 1) η U` has law `igaMixMeasure β 1 1 η`. -/
theorem hasLaw_m0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {β η : ℝ} (hη : 1 < η) (hβ : β < 1)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ powerMixSampler (β - 1) η (U ω)) (igaMixMeasure β 1 1 η) P := by
  rw [igaMixMeasure_one_one_eq_powerMixMeasure hβ η]; exact hasLaw_powerMixSampler (β - 1) hη hU

/-! ### Section 4: Algorithm `M1` ($\gamma > 1$) and Remark 1 -/

private theorem rpow_eq_self_mul_sub_one {x γ : ℝ} (hx : 0 < x) :
    x ^ γ = x * x ^ (γ - 1) := by
  conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
  rw [Real.rpow_add hx, Real.rpow_one]

/-- Envelope constant $V_1^* = (K^*_{\beta,\gamma,1,\eta})^{-1} (\eta - 1)^{\gamma - 1}
(\eta^{\beta - \gamma + 1} - 1) / (\beta - \gamma + 1)$ (extended continuously at
$\beta = \gamma - 1$) for Algorithm `M1`. -/
def igaM1Envelope (β γ η : ℝ) : ℝ :=
  (igaConstKStar β γ 1 η)⁻¹ * (η - 1) ^ (γ - 1) * rpowQuot η (β - γ + 1)

theorem igaM1Envelope_def (β γ η : ℝ) :
    igaM1Envelope β γ η =
      (igaConstKStar β γ 1 η)⁻¹ * (η - 1) ^ (γ - 1) * rpowQuot η (β - γ + 1) := by rfl

theorem igaM1Envelope_of_ne {β γ : ℝ} (h : β - γ + 1 ≠ 0) (η : ℝ) :
    igaM1Envelope β γ η =
      (igaConstKStar β γ 1 η)⁻¹ * (η - 1) ^ (γ - 1) * ((η ^ (β - γ + 1) - 1) / (β - γ + 1)) := by
  rw [igaM1Envelope_def, rpowQuot_of_ne_zero η h]

/-- Acceptance ratio $\varphi_1^*(y) = ((y - 1) / (\eta - 1))^{\gamma - 1}$ on $(1, \eta)$ for
Algorithm `M1` (extended by $0$ outside $(1, \eta)$). -/
def igaM1AcceptRatio (γ η y : ℝ) : ℝ :=
  if 1 < η ∧ 1 < y ∧ y < η then ((y - 1) / (η - 1)) ^ (γ - 1) else 0

theorem igaM1AcceptRatio_def (γ η : ℝ) :
    igaM1AcceptRatio γ η = fun y ↦
      if 1 < η ∧ 1 < y ∧ y < η then ((y - 1) / (η - 1)) ^ (γ - 1) else 0 := by rfl

@[simp, grind =]
theorem igaM1AcceptRatio_apply (γ η y : ℝ) :
    igaM1AcceptRatio γ η y =
      if 1 < η ∧ 1 < y ∧ y < η then ((y - 1) / (η - 1)) ^ (γ - 1) else 0 := by rfl

/-- Evaluation of `igaM1AcceptRatio` on $(1, \eta)$. -/
theorem igaM1AcceptRatio_of_mem_Ioo {γ η y : ℝ} (hy : y ∈ Ioo 1 η) :
    igaM1AcceptRatio γ η y = ((y - 1) / (η - 1)) ^ (γ - 1) := by
  rw [igaM1AcceptRatio_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hy.1.trans hy.2, hy.1, hy.2⟩).elim]

/-- Nonnegativity of `igaM1AcceptRatio`. -/
theorem igaM1AcceptRatio_nonneg (γ η y : ℝ) : 0 ≤ igaM1AcceptRatio γ η y := by
  rw [igaM1AcceptRatio_apply]; split_ifs with h
  · exact Real.rpow_nonneg (div_nonneg (sub_pos.mpr h.2.1).le (sub_pos.mpr h.1).le) _
  · exact le_rfl

/-- Upper bound `igaM1AcceptRatio γ η y ≤ 1` when $\gamma > 1$. -/
theorem igaM1AcceptRatio_le_one {γ : ℝ} (hγ : 1 < γ) (η y : ℝ) :
    igaM1AcceptRatio γ η y ≤ 1 := by
  rw [igaM1AcceptRatio_apply]; split_ifs with h
  · have hη1 : 0 < η - 1 := sub_pos.mpr h.1
    simpa using Real.rpow_le_one (div_nonneg (sub_pos.mpr h.2.1).le hη1.le)
      ((div_le_one hη1).mpr (sub_le_sub_right h.2.2.le 1)) (sub_pos.mpr hγ).le
  · exact zero_le_one

/-- Measurability of `igaM1AcceptRatio γ η`. -/
theorem measurable_igaM1AcceptRatio (γ η : ℝ) : Measurable (igaM1AcceptRatio γ η) := by
  rw [igaM1AcceptRatio_def]; by_cases hη : 1 < η
  · rw [show (fun y ↦ if 1 < η ∧ 1 < y ∧ y < η then ((y - 1) / (η - 1)) ^ (γ - 1) else 0) =
      (Ioo 1 η).indicator fun y ↦ ((y - 1) / (η - 1)) ^ (γ - 1) by
        ext y; simp [indicator, mem_Ioo, hη]]
    exact (by fun_prop : Measurable fun y : ℝ ↦ ((y - 1) / (η - 1)) ^ (γ - 1)).indicator
      measurableSet_Ioo
  · rw [show (fun y : ℝ ↦ if 1 < η ∧ 1 < y ∧ y < η then ((y - 1) / (η - 1)) ^ (γ - 1) else 0) =
      0 by ext y; simp [hη]]; exact measurable_const

/-- Strict positivity of `igaM1Envelope β γ η` for $\gamma > 0$ and $\eta > 1$. -/
theorem igaM1Envelope_pos (β : ℝ) {γ η : ℝ} (hγ : 0 < γ) (hη : 1 < η) :
    0 < igaM1Envelope β γ η :=
  mul_pos (mul_pos (inv_pos.mpr (igaConstKStar_pos β 1 hγ hη))
    (Real.rpow_pos_of_pos (sub_pos.mpr hη) _)) (rpowQuot_pos hη _)

/-- Exact density factorization $m_{\beta,\gamma,1,\eta}(\theta) =
V_1^* \ell_{\beta-\gamma,\eta}(\theta) \varphi_1^*(\theta)$ for Algorithm `M1`. -/
theorem igaMixPDF_eq_m1Envelope_mul_powerMixPDF_mul_acceptRatio {β γ η : ℝ} (hγ : 1 < γ)
    (hη : 1 < η) (hβ : β < γ) (θ : ℝ) :
    igaMixPDF β γ 1 η θ =
      igaM1Envelope β γ η * powerMixPDF (β - γ) η θ * igaM1AcceptRatio γ η θ := by
  by_cases hθ : θ ∈ Ioo 1 η
  · rw [igaMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨zero_lt_one.trans hγ, one_pos, hη,
        by simpa using hβ, hθ.1, by simpa using hθ.2⟩).elim,
      igaM1Envelope_def, powerMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hη, hθ.1, hθ.2⟩).elim,
      igaM1AcceptRatio_of_mem_Ioo hθ, Real.rpow_one,
      Real.div_rpow (sub_pos.mpr hθ.1).le (sub_pos.mpr hη).le,
      show (1 : ℝ) + β - 1 * γ - 1 = β - γ by ring]
    field_simp [(rpowQuot_pos hη _).ne', (Real.rpow_pos_of_pos (sub_pos.mpr hη) _).ne']
  · rw [igaMixPDF_one_eq_zero_of_notMem hθ, powerMixPDF_eq_zero_of_notMem hθ, mul_zero, zero_mul]

/-- Rejection-envelope bound
$m_{\beta,\gamma,1,\eta}(\theta) \le V_1^* \ell_{\beta-\gamma,\eta}(\theta)$ for $\gamma > 1$. -/
theorem igaMixPDF_le_m1Envelope {β γ η : ℝ} (hγ : 1 < γ) (hη : 1 < η) (hβ : β < γ) (θ : ℝ) :
    igaMixPDF β γ 1 η θ ≤ igaM1Envelope β γ η * powerMixPDF (β - γ) η θ := by
  rw [igaMixPDF_eq_m1Envelope_mul_powerMixPDF_mul_acceptRatio hγ hη hβ θ]
  exact mul_le_of_le_one_right
    (mul_nonneg (igaM1Envelope_pos β (zero_lt_one.trans hγ) hη).le (powerMixPDF_nonneg _ _ _))
    (igaM1AcceptRatio_le_one hγ η θ)

/-- Bound $1 \le V_1^*$ for $\gamma > 1$, $\eta > 1$, and $\beta < \gamma$. -/
theorem one_le_igaM1Envelope {β γ η : ℝ} (hγ : 1 < γ) (hη : 1 < η) (hβ : β < γ) :
    1 ≤ igaM1Envelope β γ η := by
  have h1 := integral_igaMixPDF_eq_one (zero_lt_one.trans hγ) one_pos hη (by simpa using hβ)
  have h2 := integral_powerMixPDF_eq_one (β - γ) hη
  calc (1 : ℝ) = ∫ θ, igaMixPDF β γ 1 η θ := h1.symm
    _ ≤ ∫ θ, igaM1Envelope β γ η * powerMixPDF (β - γ) η θ :=
        integral_mono (integrable_of_nonneg_of_integral_eq_one' h1)
          ((integrable_of_nonneg_of_integral_eq_one' h2).const_mul _)
          (igaMixPDF_le_m1Envelope hγ hη hβ)
    _ = igaM1Envelope β γ η := by rw [integral_const_mul, h2, mul_one]

/-- Single-iteration acceptance probability $1 / V_1^*$ for Algorithm `M1`. -/
theorem m1AcceptProb_eq {β γ η : ℝ} (hγ : 1 < γ) (hη : 1 < η) (hβ : β < γ) :
    ((powerMixMeasure (β - γ) η).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {q : ℝ × ℝ | q.2 ≤ igaM1AcceptRatio γ η q.1} = 1 / igaM1Envelope β γ η := by
  rw [powerMixMeasure_def]
  exact rejection_acceptProb_eq (igaM1Envelope_pos β (zero_lt_one.trans hγ) hη)
    (measurable_igaMixPDF β γ 1 η) (igaMixMeasure_def β γ 1 η ▸
      isProbabilityMeasure_igaMixMeasure (zero_lt_one.trans hγ) one_pos hη (by simpa using hβ))
    (measurable_powerMixPDF (β - γ) η) (powerMixPDF_nonneg (β - γ) η)
    (measurable_igaM1AcceptRatio γ η)
    (ae_of_all _ fun y ↦ ⟨igaM1AcceptRatio_nonneg γ η y, igaM1AcceptRatio_le_one hγ η y⟩)
    (igaMixPDF_eq_m1Envelope_mul_powerMixPDF_mul_acceptRatio hγ hη hβ)

/-- Algorithm `M1`: if $Y \sim \ell_{\beta - \gamma, \eta}$ and $U \sim U(0, 1)$ are independent,
then conditional on $U \le \varphi_1^*(Y)$, $Y$ has law `igaMixMeasure β γ 1 η`. -/
theorem hasLaw_m1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y U : Ω → ℝ}
    {β γ η : ℝ} (hγ : 1 < γ) (hη : 1 < η) (hβ : β < γ) (hYU : IndepFun Y U P)
    (hY : HasLaw Y (powerMixMeasure (β - γ) η) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw Y (igaMixMeasure β γ 1 η) (P[|{ω | U ω ≤ igaM1AcceptRatio γ η (Y ω)}]) := by
  rw [igaMixMeasure_def]
  exact rejection_hasLaw_cond (igaM1Envelope_pos β (zero_lt_one.trans hγ) hη)
    (measurable_igaMixPDF β γ 1 η) (igaMixMeasure_def β γ 1 η ▸
      isProbabilityMeasure_igaMixMeasure (zero_lt_one.trans hγ) one_pos hη (by simpa using hβ))
    (measurable_powerMixPDF (β - γ) η) (powerMixPDF_nonneg (β - γ) η)
    (powerMixMeasure_def (β - γ) η ▸ isProbabilityMeasure_powerMixMeasure (β - γ) hη)
    (measurable_igaM1AcceptRatio γ η)
    (ae_of_all _ fun y ↦ ⟨igaM1AcceptRatio_nonneg γ η y, igaM1AcceptRatio_le_one hγ η y⟩)
    (igaMixPDF_eq_m1Envelope_mul_powerMixPDF_mul_acceptRatio hγ hη hβ)
    hYU (by rwa [← powerMixMeasure_def]) hU

/-- Small-$\eta$ acceptance-rate limit $1 / V_1^* \to 1 / \gamma$ as $\eta \downarrow 1$ for
Algorithm `M1`. -/
theorem tendsto_m1AcceptProb_inv_gamma (β : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun η ↦ 1 / igaM1Envelope β γ η) (𝓝[>] 1) (𝓝 (1 / γ)) := by
  have hprod : Tendsto (fun η ↦ (igaConstKStar β γ 1 η / ((η - 1) ^ γ / γ)) *
      ((η - 1) / rpowQuot η (β - γ + 1)) * (1 / γ)) (𝓝[>] 1) (𝓝 (1 * 1 * (1 / γ))) :=
    ((tendsto_igaConstKStar_div β 1 (zero_lt_one.trans hγ)).mul
      (tendsto_sub_one_div_rpowQuot (β - γ + 1))).mul tendsto_const_nhds
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
  have hη1 : 0 < η - 1 := sub_pos.mpr hη
  rw [igaM1Envelope_def, rpow_eq_self_mul_sub_one hη1]
  field_simp [(zero_lt_one.trans hγ).ne', (Real.rpow_pos_of_pos hη1 _).ne',
    (rpowQuot_pos hη _).ne', (igaConstKStar_pos β 1 (zero_lt_one.trans hγ) hη).ne', hη1.ne']

/-- Alternative envelope constant $V_{1,1}^* = (K^*_{\beta,\gamma,1,\eta})^{-1}
\mathrm{rpowQuot}(\eta, \beta)$ from Remark 1 (reducing to $(K^*)^{-1}(\eta^\beta - 1)/\beta$
when $\beta \ne 0$). -/
def igaM1AltEnvelope (β γ η : ℝ) : ℝ := (igaConstKStar β γ 1 η)⁻¹ * rpowQuot η β

theorem igaM1AltEnvelope_def (β γ η : ℝ) :
    igaM1AltEnvelope β γ η = (igaConstKStar β γ 1 η)⁻¹ * rpowQuot η β := by rfl

theorem igaM1AltEnvelope_of_ne_zero {β : ℝ} (hβ : β ≠ 0) (γ η : ℝ) :
    igaM1AltEnvelope β γ η = (igaConstKStar β γ 1 η)⁻¹ * ((η ^ β - 1) / β) := by
  rw [igaM1AltEnvelope_def, rpowQuot_of_ne_zero η hβ]

/-- Acceptance ratio $\varphi_{1,1}^*(y) = ((y - 1) / y)^{\gamma - 1}$ for $y > 1$ (and $0$
otherwise) associated with Remark 1. -/
def igaM1AltAcceptRatio (γ y : ℝ) : ℝ := if 1 < y then ((y - 1) / y) ^ (γ - 1) else 0

theorem igaM1AltAcceptRatio_def (γ : ℝ) :
    igaM1AltAcceptRatio γ = fun y ↦ if 1 < y then ((y - 1) / y) ^ (γ - 1) else 0 := by rfl

@[simp, grind =]
theorem igaM1AltAcceptRatio_apply (γ y : ℝ) :
    igaM1AltAcceptRatio γ y = if 1 < y then ((y - 1) / y) ^ (γ - 1) else 0 := by rfl

/-- Nonnegativity of `igaM1AltAcceptRatio`. -/
theorem igaM1AltAcceptRatio_nonneg (γ y : ℝ) : 0 ≤ igaM1AltAcceptRatio γ y := by
  rw [igaM1AltAcceptRatio_apply]; split_ifs with h
  · exact Real.rpow_nonneg (div_nonneg (sub_pos.mpr h).le (zero_lt_one.trans h).le) _
  · exact le_rfl

/-- Upper bound `igaM1AltAcceptRatio γ y ≤ 1` when $\gamma > 1$. -/
theorem igaM1AltAcceptRatio_le_one {γ : ℝ} (hγ : 1 < γ) (y : ℝ) :
    igaM1AltAcceptRatio γ y ≤ 1 := by
  rw [igaM1AltAcceptRatio_apply]; split_ifs with h
  · have hy0 : 0 < y := zero_lt_one.trans h
    simpa using Real.rpow_le_one (div_nonneg (sub_pos.mpr h).le hy0.le)
      ((div_le_one hy0).mpr (by linarith)) (sub_pos.mpr hγ).le
  · exact zero_le_one

/-- Measurability of `igaM1AltAcceptRatio γ`. -/
theorem measurable_igaM1AltAcceptRatio (γ : ℝ) : Measurable (igaM1AltAcceptRatio γ) := by
  rw [igaM1AltAcceptRatio_def]
  rw [show (fun y : ℝ ↦ if 1 < y then ((y - 1) / y) ^ (γ - 1) else 0) =
    (Ioi 1).indicator fun y : ℝ ↦ ((y - 1) / y) ^ (γ - 1) by ext y; simp [indicator, mem_Ioi]]
  exact (by fun_prop : Measurable fun y : ℝ ↦ ((y - 1) / y) ^ (γ - 1)).indicator measurableSet_Ioi

/-- Strict positivity of `igaM1AltEnvelope β γ η` for $\gamma > 0$ and $\eta > 1$. -/
theorem igaM1AltEnvelope_pos (β : ℝ) {γ η : ℝ} (hγ : 0 < γ) (hη : 1 < η) :
    0 < igaM1AltEnvelope β γ η :=
  mul_pos (inv_pos.mpr (igaConstKStar_pos β 1 hγ hη)) (rpowQuot_pos hη β)

/-- Exact density factorization $m_{\beta,\gamma,1,\eta}(\theta) =
V_{1,1}^* \ell_{\beta - 1, \eta}(\theta) \varphi_{1,1}^*(\theta)$ for Remark 1. -/
theorem igaMixPDF_eq_m1AltEnvelope_mul_powerMixPDF_mul_acceptRatio {β γ η : ℝ} (hγ : 1 < γ)
    (hη : 1 < η) (hβ : β < γ) (θ : ℝ) :
    igaMixPDF β γ 1 η θ =
      igaM1AltEnvelope β γ η * powerMixPDF (β - 1) η θ * igaM1AltAcceptRatio γ θ := by
  by_cases hθ : θ ∈ Ioo 1 η
  · have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
    rw [igaMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨zero_lt_one.trans hγ, one_pos, hη,
        by simpa using hβ, hθ.1, by simpa using hθ.2⟩).elim,
      igaM1AltEnvelope_def, powerMixPDF_apply,
      ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hη, hθ.1, hθ.2⟩).elim,
      igaM1AltAcceptRatio_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hθ.1).elim,
      Real.rpow_one, Real.div_rpow (sub_pos.mpr hθ.1).le hθ0.le, sub_add_cancel]
    have hθpow : θ ^ (β - 1) / θ ^ (γ - 1) = θ ^ (1 + β - 1 * γ - 1) := by
      rw [← Real.rpow_sub hθ0]; congr 1; ring
    rw [← hθpow]; field_simp [(rpowQuot_pos hη β).ne']
  · rw [igaMixPDF_one_eq_zero_of_notMem hθ, powerMixPDF_eq_zero_of_notMem hθ, mul_zero, zero_mul]

/-- Remark 1 envelope bound $m_{\beta,\gamma,1,\eta}(\theta) \le
V_{1,1}^* \ell_{\beta - 1, \eta}(\theta)$ for $\gamma > 1$. -/
theorem igaMixPDF_le_m1AltEnvelope {β γ η : ℝ} (hγ : 1 < γ) (hη : 1 < η) (hβ : β < γ) (θ : ℝ) :
    igaMixPDF β γ 1 η θ ≤ igaM1AltEnvelope β γ η * powerMixPDF (β - 1) η θ := by
  rw [igaMixPDF_eq_m1AltEnvelope_mul_powerMixPDF_mul_acceptRatio hγ hη hβ θ]
  exact mul_le_of_le_one_right
    (mul_nonneg (igaM1AltEnvelope_pos β (zero_lt_one.trans hγ) hη).le (powerMixPDF_nonneg _ _ _))
    (igaM1AltAcceptRatio_le_one hγ θ)

/-- Single-iteration acceptance probability $1 / V_{1,1}^*$ for Remark 1. -/
theorem m1AltAcceptProb_eq {β γ η : ℝ} (hγ : 1 < γ) (hη : 1 < η) (hβ : β < γ) :
    ((powerMixMeasure (β - 1) η).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {q : ℝ × ℝ | q.2 ≤ igaM1AltAcceptRatio γ q.1} = 1 / igaM1AltEnvelope β γ η := by
  rw [powerMixMeasure_def]
  exact rejection_acceptProb_eq (igaM1AltEnvelope_pos β (zero_lt_one.trans hγ) hη)
    (measurable_igaMixPDF β γ 1 η) (igaMixMeasure_def β γ 1 η ▸
      isProbabilityMeasure_igaMixMeasure (zero_lt_one.trans hγ) one_pos hη (by simpa using hβ))
    (measurable_powerMixPDF (β - 1) η) (powerMixPDF_nonneg (β - 1) η)
    (measurable_igaM1AltAcceptRatio γ)
    (ae_of_all _ fun y ↦ ⟨igaM1AltAcceptRatio_nonneg γ y, igaM1AltAcceptRatio_le_one hγ y⟩)
    (igaMixPDF_eq_m1AltEnvelope_mul_powerMixPDF_mul_acceptRatio hγ hη hβ)

/-- Remark 1 rejection sampling: if $Y \sim \ell_{\beta - 1, \eta}$ and $U \sim U(0, 1)$ are
independent, then conditional on $U \le \varphi_{1,1}^*(Y)$, $Y$ has law
`igaMixMeasure β γ 1 η`. -/
theorem hasLaw_m1_alt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y U : Ω → ℝ}
    {β γ η : ℝ} (hγ : 1 < γ) (hη : 1 < η) (hβ : β < γ) (hYU : IndepFun Y U P)
    (hY : HasLaw Y (powerMixMeasure (β - 1) η) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw Y (igaMixMeasure β γ 1 η) (P[|{ω | U ω ≤ igaM1AltAcceptRatio γ (Y ω)}]) := by
  rw [igaMixMeasure_def]
  exact rejection_hasLaw_cond (igaM1AltEnvelope_pos β (zero_lt_one.trans hγ) hη)
    (measurable_igaMixPDF β γ 1 η) (igaMixMeasure_def β γ 1 η ▸
      isProbabilityMeasure_igaMixMeasure (zero_lt_one.trans hγ) one_pos hη (by simpa using hβ))
    (measurable_powerMixPDF (β - 1) η) (powerMixPDF_nonneg (β - 1) η)
    (powerMixMeasure_def (β - 1) η ▸ isProbabilityMeasure_powerMixMeasure (β - 1) hη)
    (measurable_igaM1AltAcceptRatio γ)
    (ae_of_all _ fun y ↦ ⟨igaM1AltAcceptRatio_nonneg γ y, igaM1AltAcceptRatio_le_one hγ y⟩)
    (igaMixPDF_eq_m1AltEnvelope_mul_powerMixPDF_mul_acceptRatio hγ hη hβ)
    hYU (by rwa [← powerMixMeasure_def]) hU

/-- Remark 1 small-$\eta$ limit: $1 / V_{1,1}^* \to 0$ as $\eta \downarrow 1$ for $\gamma > 1$. -/
theorem tendsto_m1AltAcceptProb_zero (β : ℝ) {γ : ℝ} (hγ : 1 < γ) :
    Tendsto (fun η ↦ 1 / igaM1AltEnvelope β γ η) (𝓝[>] 1) (𝓝 0) := by
  have hsub : Tendsto (fun η : ℝ ↦ η - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (1 : ℝ)) (𝓝 1)).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).mono_left nhdsWithin_le_nhds
  have hpow3 : Tendsto (fun η : ℝ ↦ (η - 1) ^ (γ - 1)) (𝓝[>] 1) (𝓝 ((0 : ℝ) ^ (γ - 1))) :=
    (Real.continuous_rpow_const (sub_pos.mpr hγ).le).continuousAt.tendsto.comp hsub
  rw [Real.zero_rpow (sub_pos.mpr hγ).ne'] at hpow3
  have hprod : Tendsto (fun η ↦ (igaConstKStar β γ 1 η / ((η - 1) ^ γ / γ)) *
      ((η - 1) / rpowQuot η β) * ((η - 1) ^ (γ - 1) / γ)) (𝓝[>] 1) (𝓝 (1 * 1 * 0)) :=
    ((tendsto_igaConstKStar_div β 1 (zero_lt_one.trans hγ)).mul
      (tendsto_sub_one_div_rpowQuot β)).mul (by simpa using hpow3.div_const γ)
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
  have hη1 : 0 < η - 1 := sub_pos.mpr hη
  rw [igaM1AltEnvelope_def, rpow_eq_self_mul_sub_one hη1]
  field_simp [(zero_lt_one.trans hγ).ne', (Real.rpow_pos_of_pos hη1 _).ne',
    (rpowQuot_pos hη β).ne', (igaConstKStar_pos β 1 (zero_lt_one.trans hγ) hη).ne', hη1.ne']

end Papers.arxiv_2203_00635
