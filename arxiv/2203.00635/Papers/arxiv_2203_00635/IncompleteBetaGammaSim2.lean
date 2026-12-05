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

public import Papers.arxiv_2203_00635.IncompleteBetaGammaSim
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Simulation Algorithms $\mathrm{M}^\sharp 1$ and $\mathrm{M}^\sharp 2$ for $\mathrm{IBGM}$

Formalization under standard Lean axioms of the integer-$\gamma$ simulation methods for the
incomplete beta gamma mixture mixing law $m^\sharp_{\beta,\gamma,p,\eta}$ in Section 2.2
(L446–466) of `arXiv:2203.00635v1`:
1. **Case $\gamma \in \{1, 2, 3, \dots\}$ (L446–450)**: continuity and strict monotonicity of
   $M^\sharp_{\beta,\gamma,p,\eta}$ on $[1, \eta]$, quantile inverse `ibgmMixInvCDF`, and
   Algorithm $\mathrm{M}^\sharp 1$ (`hasLaw_mSharp1`).
2. **Case $\gamma \in \{2, 3, \dots\}$ (L452–466)**: envelope bound
   `ibgmMixPDF_le_mSharp2_envelope`, acceptance ratio $\varphi^\sharp_1$
   (`ibgmMSharp2AcceptRatio`), Algorithm $\mathrm{M}^\sharp 2$ (`hasLaw_mSharp2`), acceptance
   probability $C^*_{\beta,\gamma,p,\eta} / C^*_{\beta,1,p,\eta}$ (`mSharp2AcceptProb_eq`), and
   small-$\eta$ limit $C^*_{\beta,\gamma,p,\eta} / C^*_{\beta,1,p,\eta} \to 0$ as
   $\eta \downarrow 1$ (`tendsto_mSharp2AcceptProb_zero`).

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §2.2
  (, L446–466).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Private Rejection-Sampling and Continuity Helpers -/

private theorem integrable_of_integral_one {f : ℝ → ℝ} (hint : ∫ x, f x = 1) :
    Integrable f volume := by
  by_contra hni; rw [integral_undef hni] at hint; exact zero_ne_one hint

private theorem ibgmMixPDF_eq_zero_of_notMem_Ioo {β γ p η θ : ℝ} (hθ : θ ∉ Ioo 1 η) :
    ibgmMixPDF β γ p η θ = 0 := by
  rw [ibgmMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, h1, h2⟩; exact (hθ ⟨h1, h2⟩).elim

private theorem continuousOn_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {D : Set ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) D) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) D := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem rejection_prod_inter_eq {f g φ : ℝ → ℝ} {V : ℝ} (hV : 0 < V)
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (hφ_meas : Measurable φ)
    (hφ_bound : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)),
      0 ≤ φ y ∧ φ y ≤ 1)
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
  rw [setLIntegral_withDensity_eq_setLIntegral_mul volume
      (f := fun x ↦ ENNReal.ofReal (g x)) (g := fun x ↦ ENNReal.ofReal (φ x))
      (ENNReal.measurable_ofReal.comp hg_meas) (ENNReal.measurable_ofReal.comp hφ_meas) hs,
    withDensity_apply _ hs,
    ← lintegral_const_mul (μ := volume.restrict s) _ (f := fun x ↦ ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp hf_meas)]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  dsimp only [Pi.mul_apply, Function.comp_def]
  rw [← ENNReal.ofReal_mul (hg_nn y), ← ENNReal.ofReal_mul (div_nonneg zero_le_one hV.le)]
  congr 1; rw [hfac y]; field_simp [hV.ne']

private theorem rejection_acceptProb_eq {f g φ : ℝ → ℝ} {V : ℝ} (hV : 0 < V)
    (hf_meas : Measurable f)
    (hμ_prob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x)))
    (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y) (hφ_meas : Measurable φ)
    (hφ_bound : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)),
      0 ≤ φ y ∧ φ y ≤ 1)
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
    (hφ_bound : ∀ᵐ y ∂(volume.withDensity fun x ↦ ENNReal.ofReal (g x)),
      0 ≤ φ y ∧ φ y ≤ 1)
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

/-! ### Section 4: Case $\gamma \in \{1, 2, 3,
  \dots\}$ and Algorithm $\mathrm{M}^\sharp 1$ (L446–450) -/

/-- Agreement `ibgmMixCDF β γ p η y = cdf (ibgmMixMeasure β (γ : ℝ) p η) y` on $[1, \eta]$
for integer $\gamma \ge 1$, $p > 0$, $\eta > 1$, and all $\beta \in \mathbb{R}$. -/
theorem ibgmMixCDF_eq_cdf_on_Icc {β p η y : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hy : y ∈ Icc 1 η) :
    ibgmMixCDF β γ p η y = ProbabilityTheory.cdf (ibgmMixMeasure β (γ : ℝ) p η) y := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have _ : IsProbabilityMeasure (ibgmMixMeasure β (γ : ℝ) p η) :=
    isProbabilityMeasure_ibgmMixMeasure hγ_pos hp hη
  have hint := TauCeti.Probability.integrable_of_eq_withDensity
    (ibgmMixMeasure_def β (γ : ℝ) p η) (measurable_ibgmMixPDF β (γ : ℝ) p η).aemeasurable
    (ae_of_all _ (ibgmMixPDF_nonneg β (γ : ℝ) p η))
  rw [cdf_eq_real, ibgmMixMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
    (ae_of_all _ (ibgmMixPDF_nonneg β (γ : ℝ) p η)) measurableSet_Iic
    hint.integrableOn.aemeasurable]
  rcases eq_or_lt_of_le hy.1 with rfl | h1y
  · have hterm1 : ∀ k ∈ Finset.range γ, ibgmLogTerm 1 (p * (k : ℝ) - β) = 0 := fun k _ ↦ by
      rw [ibgmLogTerm_def]; split_ifs <;> simp
    rw [ibgmMixCDF_apply, Finset.sum_eq_zero fun k hk ↦ by rw [hterm1 k hk, mul_zero], mul_zero]
    symm
    exact setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦
      ibgmMixPDF_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1, mem_Iic.mp hθ]
  · have hcut : ∫ θ in Iic y, ibgmMixPDF β (γ : ℝ) p η θ =
        ∫ θ in Ioo 1 y, ibgmMixPDF β (γ : ℝ) p η θ := by
      rw [← Iic_union_Ioc_eq_Iic h1y.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn,
        setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦
          ibgmMixPDF_eq_zero_of_notMem_Ioo fun h ↦ by linarith [h.1, mem_Iic.mp hθ],
        zero_add, integral_Ioc_eq_integral_Ioo]
    rw [hcut, setIntegral_ibgmMixPDF_eq_ibgmMixCDF hγ hp hη h1y hy.2]

/-- Continuity of `ibgmMixCDF β γ p η` on $[1, \eta]$. -/
theorem continuousOn_ibgmMixCDF (β : ℝ) (γ : ℕ) (p η : ℝ) :
    ContinuousOn (ibgmMixCDF β γ p η) (Icc 1 η) := by
  rw [ibgmMixCDF_def]
  refine continuousOn_const.mul (continuousOn_finset_sum' _ fun k _ ↦ continuousOn_const.mul ?_)
  by_cases hs : p * (k : ℝ) - β = 0
  · simp only [hs, ibgmLogTerm_zero]
    exact (Real.continuousOn_log.mono fun y (hy : y ∈ Icc 1 η) ↦
      (zero_lt_one.trans_le hy.1).ne').pow 2 |>.div_const 2
  · simp only [ibgmLogTerm_of_ne_zero _ hs]
    exact (((continuousOn_const.mul (Real.continuousOn_log.mono fun y (hy : y ∈ Icc 1 η) ↦
        (zero_lt_one.trans_le hy.1).ne')).sub continuousOn_const).add
      (ContinuousOn.rpow_const continuousOn_id fun y (hy : y ∈ Icc 1 η) ↦
        Or.inl (zero_lt_one.trans_le hy.1).ne')).div_const _

private theorem ibgmMixPDF_pos_of_Ioo {β p η θ : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p)
    (hη : 1 < η) (hθ : θ ∈ Ioo 1 η) : 0 < ibgmMixPDF β (γ : ℝ) p η θ := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
  have h1θ0 : 0 < 1 / θ := one_div_pos.mpr hθ0
  have h1θ1 : 1 / θ < 1 := (div_lt_one hθ0).mpr hθ.1
  have hγ1 : (γ : ℝ) - 1 = ((γ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hγ, Nat.cast_one]
  rw [ibgmMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ_pos, hp, hη, hθ.1, hθ.2⟩).elim]
  refine mul_pos (mul_pos (inv_pos.mpr (ibgmConstCStar_pos hγ_pos hp hη)) (inv_pos.mpr hθ0)) ?_
  have hcongr : ∀ u ∈ Ioo (1 / θ) 1,
      (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β) = (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
    intro u _; rw [hγ1, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
  have hint : IntegrableOn (fun u : ℝ ↦ (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) (Ioo (1 / θ) 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h1θ1.le).mp
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h1θ1.le]
    exact ((continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id
      fun u (hu : u ∈ Icc _ _) ↦ Or.inl (h1θ0.trans_le hu.1).ne')).pow _).mul
      (ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Icc _ _) ↦
        Or.inl (h1θ0.trans_le hu.1).ne')
  have hpos_in : ∀ u ∈ Ioo (1 / θ) 1, 0 < (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β) := by
    intro u hu
    have hu0 : 0 < u := h1θ0.trans hu.1
    exact mul_pos (pow_pos (sub_pos.mpr (by simpa using Real.rpow_lt_rpow hu0.le hu.2 hp)) _)
      (Real.rpow_pos_of_pos hu0 _)
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact (hpos_in u hu).le) hint]
  have hsub : Ioo (1 / θ) 1 ⊆
      Function.support (fun u : ℝ ↦ (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β)) ∩ Ioo (1 / θ) 1 :=
    fun u hu ↦ ⟨(hpos_in u hu).ne', hu⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h1θ1))
    (measure_mono hsub)

/-- Strict monotonicity of `ibgmMixCDF β γ p η` on $[1, \eta]$ for integer $\gamma \ge 1$. -/
theorem strictMonoOn_ibgmMixCDF {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η) :
    StrictMonoOn (ibgmMixCDF β γ p η) (Icc 1 η) := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have _ : IsProbabilityMeasure (ibgmMixMeasure β (γ : ℝ) p η) :=
    isProbabilityMeasure_ibgmMixMeasure hγ_pos hp hη
  have hint := TauCeti.Probability.integrable_of_eq_withDensity
    (ibgmMixMeasure_def β (γ : ℝ) p η) (measurable_ibgmMixPDF β (γ : ℝ) p η).aemeasurable
    (ae_of_all _ (ibgmMixPDF_nonneg β (γ : ℝ) p η))
  intro y₁ hy₁ y₂ hy₂ hlt
  rw [ibgmMixCDF_eq_cdf_on_Icc hγ hp hη hy₁, ibgmMixCDF_eq_cdf_on_Icc hγ hp hη hy₂,
    ← sub_pos, ← Measure.measureReal_Ioc_eq_cdf_sub _ hlt.le,
    ibgmMixMeasure_def, TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (ibgmMixPDF_nonneg β (γ : ℝ) p η)) measurableSet_Ioc
      hint.integrableOn.aemeasurable,
    integral_Ioc_eq_integral_Ioo,
    setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_ae (ae_of_all _ (ibgmMixPDF_nonneg β (γ : ℝ) p η))) hint.integrableOn]
  have hsub : Ioo y₁ y₂ ⊆ Function.support (ibgmMixPDF β (γ : ℝ) p η) ∩ Ioo y₁ y₂ :=
    fun θ hθ ↦ ⟨Function.mem_support.mpr
      (ibgmMixPDF_pos_of_Ioo hγ hp hη ⟨hy₁.1.trans_lt hθ.1, hθ.2.trans_le hy₂.2⟩).ne', hθ⟩
  exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hlt))
    (measure_mono hsub)

/-- Quantile inverse $(M^\sharp_{\beta,\gamma,p,\eta})^{-1}(u)$ via
`MeasureTheory.Measure.quantile (ibgmMixMeasure β γ p η) u` (L446–450). -/
def ibgmMixInvCDF (β : ℝ) (γ : ℕ) (p η u : ℝ) : ℝ :=
  (ibgmMixMeasure β (γ : ℝ) p η).quantile u

theorem ibgmMixInvCDF_def (β : ℝ) (γ : ℕ) (p η : ℝ) :
    ibgmMixInvCDF β γ p η = (ibgmMixMeasure β (γ : ℝ) p η).quantile := by rfl

@[simp, grind =]
theorem ibgmMixInvCDF_apply (β : ℝ) (γ : ℕ) (p η u : ℝ) :
    ibgmMixInvCDF β γ p η u = (ibgmMixMeasure β (γ : ℝ) p η).quantile u := by rfl

/-- Characterization `ibgmMixInvCDF β γ p η u = x ↔ x ∈ Icc 1 η ∧ ibgmMixCDF β γ p η x = u`
for $u \in (0, 1)$. -/
theorem ibgmMixInvCDF_eq_iff {β p η u x : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hu : u ∈ Ioo 0 1) :
    ibgmMixInvCDF β γ p η u = x ↔ x ∈ Icc 1 η ∧ ibgmMixCDF β γ p η x = u := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have _ : IsProbabilityMeasure (ibgmMixMeasure β (γ : ℝ) p η) :=
    isProbabilityMeasure_ibgmMixMeasure hγ_pos hp hη
  have _ : NullSingletonClass (ibgmMixMeasure β (γ : ℝ) p η) :=
    ⟨fun z ↦ by
      rw [ibgmMixMeasure_def, withDensity_apply _ (measurableSet_singleton z),
        Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]⟩
  have hae_mem : ∀ᵐ y ∂ibgmMixMeasure β (γ : ℝ) p η, y ∈ Icc 1 η := by
    rw [ibgmMixMeasure_def, ae_iff, show {a : ℝ | a ∉ Icc 1 η} = (Icc 1 η)ᶜ from rfl,
      withDensity_apply _ measurableSet_Icc.compl]
    refine (setLIntegral_eq_zero_iff measurableSet_Icc.compl
      (ENNReal.measurable_ofReal.comp (measurable_ibgmMixPDF _ _ _ _))).mpr
      (ae_of_all _ fun y hy ↦ ?_)
    dsimp only [Function.comp_def]
    rw [ibgmMixPDF_eq_zero_of_notMem_Ioo fun h ↦ hy ⟨h.1.le, h.2.le⟩, ENNReal.ofReal_zero]
  have hmono : StrictMonoOn (cdf (ibgmMixMeasure β (γ : ℝ) p η)) (Icc 1 η) := by
    intro a ha b hb hab
    rw [← ibgmMixCDF_eq_cdf_on_Icc hγ hp hη ha, ← ibgmMixCDF_eq_cdf_on_Icc hγ hp hη hb]
    exact strictMonoOn_ibgmMixCDF hγ hp hη ha hb hab
  rw [ibgmMixInvCDF_apply, Measure.quantile_eq_iff_of_ae_mem_of_strictMonoOn
    (ibgmMixMeasure β (γ : ℝ) p η) ordConnected_Icc hae_mem
    (Measure.continuous_cdf_of_noAtoms _) hmono hu]
  refine ⟨fun hx ↦ ⟨hx.1, (ibgmMixCDF_eq_cdf_on_Icc hγ hp hη hx.1).trans hx.2⟩,
    fun hx ↦ ⟨hx.1, (ibgmMixCDF_eq_cdf_on_Icc hγ hp hη hx.1).symm.trans hx.2⟩⟩

/-- Right-inverse property `ibgmMixCDF β γ p η (ibgmMixInvCDF β γ p η u) = u` and range
`ibgmMixInvCDF β γ p η u ∈ Icc 1 η` for $u \in (0, 1)$. -/
theorem ibgmMixCDF_ibgmMixInvCDF {β p η u : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hu : u ∈ Ioo 0 1) :
    ibgmMixInvCDF β γ p η u ∈ Icc 1 η ∧ ibgmMixCDF β γ p η (ibgmMixInvCDF β γ p η u) = u :=
  (ibgmMixInvCDF_eq_iff hγ hp hη hu).mp rfl

/-- **Algorithm $\mathrm{M}^\sharp 1$** (L448–450): for integer $\gamma \ge 1$, $p > 0$, $\eta > 1$,
and $U \sim U(0, 1)$, `ibgmMixInvCDF β γ p η (U ω)` has law `ibgmMixMeasure β (γ : ℝ) p η`. -/
theorem hasLaw_mSharp1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ ibgmMixInvCDF β γ p η (U ω)) (ibgmMixMeasure β (γ : ℝ) p η) P := by
  have _ : IsProbabilityMeasure (ibgmMixMeasure β (γ : ℝ) p η) :=
    isProbabilityMeasure_ibgmMixMeasure (Nat.cast_pos.mpr hγ) hp hη
  have hUnif : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo 0 1) := by
    ext s hs
    rw [TauCeti.Probability.uniformMeasure_apply, sub_zero, ENNReal.ofReal_one, inv_one, one_mul,
      ← Measure.restrict_apply hs, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map (ibgmMixInvCDF β γ p η) =
      ibgmMixMeasure β (γ : ℝ) p η := by
    rw [hUnif, ibgmMixInvCDF_def]
    exact Measure.map_quantile_volume_Ioo (ibgmMixMeasure β (γ : ℝ) p η)
  rw [← hmap]
  exact (hasLaw_map (Measure.measurable_quantile _).aemeasurable).fun_comp hU

/-! ### Section 5: Case $\gamma \in \{2, 3,
  \dots\}$ and Algorithm $\mathrm{M}^\sharp 2$ (L452–466) -/

/-- Envelope upper bound (L454): for integer $\gamma \ge 1$, $p > 0$, $\eta > 1$, and all
$\theta \in \mathbb{R}$,
$m^\sharp_{\beta,\gamma,p,\eta}(\theta) \le \frac{C^*_{\beta,1,p,\eta}}{C^*_{\beta,\gamma,p,\eta}}
m^\sharp_{\beta,1,p,\eta}(\theta)$. -/
theorem ibgmMixPDF_le_mSharp2_envelope {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (θ : ℝ) :
    ibgmMixPDF β (γ : ℝ) p η θ ≤
      (ibgmConstCStar β 1 p η / ibgmConstCStar β (γ : ℝ) p η) * ibgmMixPDF β 1 p η θ := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hCγ : 0 < ibgmConstCStar β (γ : ℝ) p η := ibgmConstCStar_pos hγ_pos hp hη
  have hC1 : 0 < ibgmConstCStar β 1 p η := ibgmConstCStar_pos one_pos hp hη
  by_cases hθ : θ ∈ Ioo 1 η
  · have hθ0 : 0 < θ := zero_lt_one.trans hθ.1
    have h1θ0 : 0 < 1 / θ := one_div_pos.mpr hθ0
    have h1θ1 : 1 / θ < 1 := (div_lt_one hθ0).mpr hθ.1
    have hγ1 : (γ : ℝ) - 1 = ((γ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hγ, Nat.cast_one]
    rw [ibgmMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hγ_pos, hp, hη, hθ.1, hθ.2⟩).elim,
      ibgmMixPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨one_pos, hp, hη, hθ.1, hθ.2⟩).elim]
    have hint1 : IntegrableOn (fun u : ℝ ↦ (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β))
        (Ioo (1 / θ) 1) := by
      refine IntegrableOn.congr_fun ?_
        (fun u _ ↦ by dsimp only; rw [hγ1, Real.rpow_natCast] :
          EqOn (fun u : ℝ ↦ (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))
            (fun u : ℝ ↦ (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β)) (Ioo (1 / θ) 1))
        measurableSet_Ioo
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h1θ1.le).mp
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h1θ1.le]
      exact ((continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id
        fun u (hu : u ∈ Icc _ _) ↦ Or.inl (h1θ0.trans_le hu.1).ne')).pow _).mul
        (ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Icc _ _) ↦
          Or.inl (h1θ0.trans_le hu.1).ne')
    have hint2 : IntegrableOn (fun u : ℝ ↦ (1 - u ^ p) ^ ((1 : ℝ) - 1) * u ^ (-1 - β))
        (Ioo (1 / θ) 1) := by
      refine IntegrableOn.congr_fun ?_
        (fun u _ ↦ by simp :
          EqOn (fun u : ℝ ↦ u ^ (-1 - β))
            (fun u : ℝ ↦ (1 - u ^ p) ^ ((1 : ℝ) - 1) * u ^ (-1 - β)) (Ioo (1 / θ) 1))
        measurableSet_Ioo
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h1θ1.le).mp
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h1θ1.le]
      exact ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Icc _ _) ↦
        Or.inl (h1θ0.trans_le hu.1).ne'
    have hint_le : ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β) ≤
        ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ ((1 : ℝ) - 1) * u ^ (-1 - β) := by
      refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun u hu ↦ ?_
      have hu0 : 0 < u := h1θ0.trans hu.1
      have hup0 : 0 < 1 - u ^ p := sub_pos.mpr (by simpa using Real.rpow_lt_rpow hu0.le hu.2 hp)
      simp only [sub_self, Real.rpow_zero, one_mul]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hu0.le _)
        (Real.rpow_le_one hup0.le (by linarith [Real.rpow_nonneg hu0.le p])
          (sub_nonneg.mpr (Nat.one_le_cast.mpr hγ)))
    calc (ibgmConstCStar β (γ : ℝ) p η)⁻¹ * θ⁻¹ *
          ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β)
        ≤ (ibgmConstCStar β (γ : ℝ) p η)⁻¹ * θ⁻¹ *
            ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ ((1 : ℝ) - 1) * u ^ (-1 - β) :=
          mul_le_mul_of_nonneg_left hint_le
            (mul_nonneg (inv_nonneg.mpr hCγ.le) (inv_nonneg.mpr hθ0.le))
      _ = (ibgmConstCStar β 1 p η / ibgmConstCStar β (γ : ℝ) p η) *
            ((ibgmConstCStar β 1 p η)⁻¹ * θ⁻¹ *
              ∫ u in Ioo (1 / θ) 1, (1 - u ^ p) ^ ((1 : ℝ) - 1) * u ^ (-1 - β)) := by
          field_simp [hCγ.ne', hC1.ne']
  · rw [ibgmMixPDF_eq_zero_of_notMem_Ioo hθ, ibgmMixPDF_eq_zero_of_notMem_Ioo hθ, mul_zero]

/-- Envelope constant lower bound $1 \le C^*_{\beta,1,p,\eta} / C^*_{\beta,\gamma,p,\eta}$ for
integer $\gamma \ge 1$. -/
theorem one_le_mSharp2Envelope {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p) (hη : 1 < η) :
    1 ≤ ibgmConstCStar β 1 p η / ibgmConstCStar β (γ : ℝ) p η := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hmono := integral_mono
    (integrable_of_integral_one (integral_ibgmMixPDF_eq_one (β := β) hγ_pos hp hη))
    ((integrable_of_integral_one (integral_ibgmMixPDF_eq_one (β := β) one_pos hp hη)).const_mul
      (ibgmConstCStar β 1 p η / ibgmConstCStar β (γ : ℝ) p η))
    (ibgmMixPDF_le_mSharp2_envelope (β := β) hγ hp hη)
  rwa [integral_ibgmMixPDF_eq_one (β := β) hγ_pos hp hη, integral_const_mul,
    integral_ibgmMixPDF_eq_one (β := β) one_pos hp hη, mul_one] at hmono

/-- Acceptance ratio $\varphi^\sharp_1(u) = \frac{\beta}{u^\beta - 1} \sum_{k=0}^{\gamma - 1}
\binom{\gamma - 1}{k} (-1)^k \frac{1 - u^{\beta - pk}}{pk - \beta}$ (with continuous extensions
at $\beta = 0$ and $\beta = pk$ resolved via `rpowQuot`) for Algorithm $\mathrm{M}^\sharp 2$
(L458–460). -/
def ibgmMSharp2AcceptRatio (β : ℝ) (γ : ℕ) (p u : ℝ) : ℝ :=
  if 1 < u then
    (rpowQuot u β)⁻¹ *
      ∑ k ∈ Finset.range γ,
        (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * rpowQuot u (β - p * k)
  else 0

theorem ibgmMSharp2AcceptRatio_def (β : ℝ) (γ : ℕ) (p : ℝ) :
    ibgmMSharp2AcceptRatio β γ p = fun u ↦
      if 1 < u then
        (rpowQuot u β)⁻¹ *
          ∑ k ∈ Finset.range γ,
            (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * rpowQuot u (β - p * k)
      else 0 := by rfl

@[simp, grind =]
theorem ibgmMSharp2AcceptRatio_apply (β : ℝ) (γ : ℕ) (p u : ℝ) :
    ibgmMSharp2AcceptRatio β γ p u =
      if 1 < u then
        (rpowQuot u β)⁻¹ *
          ∑ k ∈ Finset.range γ,
            (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * rpowQuot u (β - p * k)
      else 0 := by rfl

/-- Exact density factorization $m^\sharp_{\beta,\gamma,p,\eta}(\theta) =
\frac{C^*_{\beta,1,p,\eta}}{C^*_{\beta,\gamma,p,\eta}} m^\sharp_{\beta,1,p,\eta}(\theta)
\varphi^\sharp_1(\theta)$ for integer $\gamma \ge 1$ and all $\theta \in \mathbb{R}$. -/
theorem ibgmMixPDF_eq_mSharp2_mul_acceptRatio {β p η : ℝ} {γ : ℕ} (hγ : 1 ≤ γ) (hp : 0 < p)
    (hη : 1 < η) (θ : ℝ) :
    ibgmMixPDF β (γ : ℝ) p η θ =
      (ibgmConstCStar β 1 p η / ibgmConstCStar β (γ : ℝ) p η) *
        ibgmMixPDF β 1 p η θ * ibgmMSharp2AcceptRatio β γ p θ := by
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr hγ
  have hCγ : 0 < ibgmConstCStar β (γ : ℝ) p η := ibgmConstCStar_pos hγ_pos hp hη
  have hC1 : 0 < ibgmConstCStar β 1 p η := ibgmConstCStar_pos one_pos hp hη
  by_cases hθ : θ ∈ Ioo 1 η
  · have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
    rw [ibgmMixPDF_nat_eq hγ hp hη hθ.1 hθ.2, h1,
      ibgmMixPDF_nat_eq (γ := 1) le_rfl hp hη hθ.1 hθ.2,
      ibgmMSharp2AcceptRatio_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hθ.1).elim]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.choose_self, Nat.cast_one,
      pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hCγ.ne', hC1.ne', (rpowQuot_pos hθ.1 β).ne', (zero_lt_one.trans hθ.1).ne']
  · rw [ibgmMixPDF_eq_zero_of_notMem_Ioo hθ, ibgmMixPDF_eq_zero_of_notMem_Ioo hθ, mul_zero,
    zero_mul]

/-- Pointwise nonnegativity $0 \le \varphi^\sharp_1(u)$ for integer $\gamma \ge 1$ and $p > 0$. -/
theorem ibgmMSharp2AcceptRatio_nonneg (β : ℝ) {γ : ℕ} (hγ : 1 ≤ γ) {p : ℝ} (hp : 0 < p) (u : ℝ) :
    0 ≤ ibgmMSharp2AcceptRatio β γ p u := by
  by_cases hu : 1 < u
  · have hη : 1 < u + 1 := by linarith
    have hfac := ibgmMixPDF_eq_mSharp2_mul_acceptRatio (β := β) (p := p) (η := u + 1) hγ hp hη u
    have hlhs : 0 ≤ ibgmMixPDF β (γ : ℝ) p (u + 1) u := ibgmMixPDF_nonneg _ _ _ _ _
    have hpre : 0 < (ibgmConstCStar β 1 p (u + 1) / ibgmConstCStar β (γ : ℝ) p (u + 1)) *
        ibgmMixPDF β 1 p (u + 1) u :=
      mul_pos (div_pos (ibgmConstCStar_pos one_pos hp hη)
        (ibgmConstCStar_pos (Nat.cast_pos.mpr hγ) hp hη))
        (by simpa using ibgmMixPDF_pos_of_Ioo (γ := 1) le_rfl hp hη ⟨hu, by linarith⟩)
    rw [hfac] at hlhs; exact nonneg_of_mul_nonneg_right hlhs hpre
  · rw [ibgmMSharp2AcceptRatio_apply, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]

/-- Pointwise upper bound $\varphi^\sharp_1(u) \le 1$ for integer $\gamma \ge 1$ and $p > 0$. -/
theorem ibgmMSharp2AcceptRatio_le_one (β : ℝ) {γ : ℕ} (hγ : 1 ≤ γ) {p : ℝ} (hp : 0 < p) (u : ℝ) :
    ibgmMSharp2AcceptRatio β γ p u ≤ 1 := by
  by_cases hu : 1 < u
  · have hη : 1 < u + 1 := by linarith
    have hfac := ibgmMixPDF_eq_mSharp2_mul_acceptRatio (β := β) (p := p) (η := u + 1) hγ hp hη u
    have hbd := ibgmMixPDF_le_mSharp2_envelope (β := β) (p := p) (η := u + 1) hγ hp hη u
    have hpre : 0 < (ibgmConstCStar β 1 p (u + 1) / ibgmConstCStar β (γ : ℝ) p (u + 1)) *
        ibgmMixPDF β 1 p (u + 1) u :=
      mul_pos (div_pos (ibgmConstCStar_pos one_pos hp hη)
        (ibgmConstCStar_pos (Nat.cast_pos.mpr hγ) hp hη))
        (by simpa using ibgmMixPDF_pos_of_Ioo (γ := 1) le_rfl hp hη ⟨hu, by linarith⟩)
    rw [hfac] at hbd; exact le_of_mul_le_mul_left (hbd.trans_eq (mul_one _).symm) hpre
  · rw [ibgmMSharp2AcceptRatio_apply, ite_eq_right_iff.mpr fun h ↦ (hu h).elim]; exact zero_le_one

/-- Measurability of `ibgmMSharp2AcceptRatio β γ p`. -/
theorem measurable_ibgmMSharp2AcceptRatio (β : ℝ) (γ : ℕ) (p : ℝ) :
    Measurable (ibgmMSharp2AcceptRatio β γ p) := by
  have hrq_meas : ∀ s : ℝ, Measurable fun u : ℝ ↦ rpowQuot u s := fun s ↦ by
    simp_rw [rpowQuot_def]; by_cases hs : s = 0 <;> simp only [hs, ↓reduceIte] <;> fun_prop
  have heq : ibgmMSharp2AcceptRatio β γ p = (Ioi 1).indicator fun u : ℝ ↦
      (rpowQuot u β)⁻¹ *
        ∑ k ∈ Finset.range γ, (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * rpowQuot u (β - p * k) := by
    ext u; simp [indicator, mem_Ioi, ibgmMSharp2AcceptRatio_apply]
  rw [heq]
  exact ((hrq_meas β).inv.mul
    (Finset.measurable_sum (f := fun k u ↦
      (Nat.choose (γ - 1) k : ℝ) * (-1) ^ k * rpowQuot u (β - p * k)) (Finset.range γ) fun k _ ↦
      measurable_const.mul (hrq_meas (β - p * k)))).indicator measurableSet_Ioi

/-- Single-iteration acceptance probability $C^*_{\beta,\gamma,p,\eta} / C^*_{\beta,1,p,\eta}$
for Algorithm $\mathrm{M}^\sharp 2$ (L466). -/
theorem mSharp2AcceptProb_eq {β p η : ℝ} {γ : ℕ} (hγ : 2 ≤ γ) (hp : 0 < p) (hη : 1 < η) :
    ((ibgmMixMeasure β 1 p η).prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {q : ℝ × ℝ | q.2 ≤ ibgmMSharp2AcceptRatio β γ p q.1} =
      ibgmConstCStar β (γ : ℝ) p η / ibgmConstCStar β 1 p η := by
  have h1γ : 1 ≤ γ := by omega
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr h1γ
  have hV_pos : 0 < ibgmConstCStar β 1 p η / ibgmConstCStar β (γ : ℝ) p η :=
    div_pos (ibgmConstCStar_pos one_pos hp hη) (ibgmConstCStar_pos hγ_pos hp hη)
  rw [ibgmMixMeasure_def,
    rejection_acceptProb_eq hV_pos (measurable_ibgmMixPDF β (γ : ℝ) p η)
      (ibgmMixMeasure_def β (γ : ℝ) p η ▸ isProbabilityMeasure_ibgmMixMeasure hγ_pos hp hη)
      (measurable_ibgmMixPDF β 1 p η) (ibgmMixPDF_nonneg β 1 p η)
      (measurable_ibgmMSharp2AcceptRatio β γ p)
      (ae_of_all _ fun y ↦ ⟨ibgmMSharp2AcceptRatio_nonneg β h1γ hp y,
        ibgmMSharp2AcceptRatio_le_one β h1γ hp y⟩)
      (ibgmMixPDF_eq_mSharp2_mul_acceptRatio h1γ hp hη),
    one_div_div]

/-- **Algorithm $\mathrm{M}^\sharp 2$** (L462–464): for integer $\gamma \ge 2$, $p > 0$,
$\eta > 1$, and $\beta \in \mathbb{R}$, if $Y \sim m^\sharp_{\beta,1,p,\eta}$ and
$U \sim U(0, 1)$ are independent, then conditional on $U \le \varphi^\sharp_1(Y)$, $Y$ has law
`ibgmMixMeasure β (γ : ℝ) p η`. -/
theorem hasLaw_mSharp2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y U : Ω → ℝ}
    {β p η : ℝ} {γ : ℕ} (hγ : 2 ≤ γ) (hp : 0 < p) (hη : 1 < η)
    (hYU : IndepFun Y U P) (hY : HasLaw Y (ibgmMixMeasure β 1 p η) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw Y (ibgmMixMeasure β (γ : ℝ) p η)
      (P[|{ω | U ω ≤ ibgmMSharp2AcceptRatio β γ p (Y ω)}]) := by
  have h1γ : 1 ≤ γ := by omega
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr h1γ
  have hV_pos : 0 < ibgmConstCStar β 1 p η / ibgmConstCStar β (γ : ℝ) p η :=
    div_pos (ibgmConstCStar_pos one_pos hp hη) (ibgmConstCStar_pos hγ_pos hp hη)
  rw [ibgmMixMeasure_def]
  exact rejection_hasLaw_cond hV_pos (measurable_ibgmMixPDF β (γ : ℝ) p η)
    (ibgmMixMeasure_def β (γ : ℝ) p η ▸ isProbabilityMeasure_ibgmMixMeasure hγ_pos hp hη)
    (measurable_ibgmMixPDF β 1 p η) (ibgmMixPDF_nonneg β 1 p η)
    (ibgmMixMeasure_def β 1 p η ▸ isProbabilityMeasure_ibgmMixMeasure one_pos hp hη)
    (measurable_ibgmMSharp2AcceptRatio β γ p)
    (ae_of_all _ fun y ↦ ⟨ibgmMSharp2AcceptRatio_nonneg β h1γ hp y,
      ibgmMSharp2AcceptRatio_le_one β h1γ hp y⟩)
    (ibgmMixPDF_eq_mSharp2_mul_acceptRatio h1γ hp hη)
    hYU (by rwa [← ibgmMixMeasure_def]) hU

/-- Small-$\eta$ asymptotic limit (L466): for integer $\gamma \ge 2$, $p > 0$, and
$\beta \in \mathbb{R}$, the Algorithm $\mathrm{M}^\sharp 2$ acceptance probability
$C^*_{\beta,\gamma,p,\eta} / C^*_{\beta,1,p,\eta} \to 0$ as $\eta \downarrow 1$. -/
theorem tendsto_mSharp2AcceptProb_zero (β p : ℝ) {γ : ℕ} (hγ : 2 ≤ γ) (hp : 0 < p) :
    Tendsto (fun η ↦ ibgmConstCStar β (γ : ℝ) p η / ibgmConstCStar β 1 p η) (𝓝[>] 1) (𝓝 0) := by
  have h1γ : 1 ≤ γ := by omega
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := Nat.cast_pos.mpr h1γ
  have hγ1_pos : (0 : ℝ) < (γ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (γ : ℝ) := Nat.ofNat_le_cast.mpr hγ; linarith
  have hlim : Tendsto (fun η : ℝ ↦ (1 - η ^ (-p)) ^ ((γ : ℝ) - 1)) (𝓝[>] 1) (𝓝 0) := by
    have h1 : Tendsto (fun η : ℝ ↦ η ^ (-p)) (𝓝[>] 1) (𝓝 1) := by
      simpa using (Real.continuousAt_rpow_const 1 (-p) (Or.inl one_ne_zero)).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun η : ℝ ↦ 1 - η ^ (-p)) (𝓝[>] 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    have h3 := (Real.continuousAt_rpow_const 0 ((γ : ℝ) - 1) (Or.inr hγ1_pos.le)).tendsto.comp h2
    simpa [Function.comp_def, Real.zero_rpow hγ1_pos.ne'] using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    exact div_nonneg (ibgmConstCStar_pos hγ_pos hp hη).le (ibgmConstCStar_pos one_pos hp hη).le
  · filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    have hη0 : 0 < η := zero_lt_one.trans hη
    have h1η0 : 0 < 1 / η := one_div_pos.mpr hη0
    have h1η1 : 1 / η < 1 := (div_lt_one hη0).mpr hη
    have hγ1 : (γ : ℝ) - 1 = ((γ - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub h1γ, Nat.cast_one]
    rw [div_le_iff₀ (ibgmConstCStar_pos one_pos hp hη), ibgmConstCStar_eq_integral_log hγ_pos hp hη,
      ibgmConstCStar_eq_integral_log one_pos hp hη, ← integral_const_mul]
    have hint1 : IntegrableOn (fun u : ℝ ↦
        Real.log (η * u) * (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β)) (Ioo (1 / η) 1) := by
      refine IntegrableOn.congr_fun ?_
        (fun u _ ↦ by dsimp only; rw [hγ1, Real.rpow_natCast] :
          EqOn (fun u : ℝ ↦ Real.log (η * u) * (1 - u ^ p) ^ (γ - 1) * u ^ (-1 - β))
            (fun u : ℝ ↦ Real.log (η * u) * (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β))
            (Ioo (1 / η) 1)) measurableSet_Ioo
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h1η1.le).mp
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h1η1.le]
      exact ((Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id)
        fun u (hu : u ∈ Icc _ _) ↦ (mul_pos hη0 (h1η0.trans_le hu.1)).ne').mul
        ((continuousOn_const.sub (ContinuousOn.rpow_const continuousOn_id
          fun u (hu : u ∈ Icc _ _) ↦ Or.inl (h1η0.trans_le hu.1).ne')).pow _)).mul
        (ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Icc _ _) ↦
          Or.inl (h1η0.trans_le hu.1).ne')
    have hint2 : IntegrableOn (fun u : ℝ ↦
        (1 - η ^ (-p)) ^ ((γ : ℝ) - 1) *
          (Real.log (η * u) * (1 - u ^ p) ^ ((1 : ℝ) - 1) * u ^ (-1 - β))) (Ioo (1 / η) 1) := by
      refine IntegrableOn.congr_fun ?_
        (fun u _ ↦ by simp :
          EqOn (fun u : ℝ ↦ (1 - η ^ (-p)) ^ ((γ : ℝ) - 1) * (Real.log (η * u) * u ^ (-1 - β)))
            (fun u : ℝ ↦ (1 - η ^ (-p)) ^ ((γ : ℝ) - 1) *
              (Real.log (η * u) * (1 - u ^ p) ^ ((1 : ℝ) - 1) * u ^ (-1 - β)))
            (Ioo (1 / η) 1)) measurableSet_Ioo
      apply (intervalIntegrable_iff_integrableOn_Ioo_of_le h1η1.le).mp
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h1η1.le]
      exact continuousOn_const.mul ((Real.continuousOn_log.comp
        (continuousOn_const.mul continuousOn_id)
        fun u (hu : u ∈ Icc _ _) ↦ (mul_pos hη0 (h1η0.trans_le hu.1)).ne').mul
        (ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Icc _ _) ↦
          Or.inl (h1η0.trans_le hu.1).ne'))
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioo fun u hu ↦ ?_
    have hu0 : 0 < u := h1η0.trans hu.1
    have hηu_gt : 1 < η * u := by have := (div_lt_iff₀ hη0).mp hu.1; linarith
    have hup_le : 1 - u ^ p ≤ 1 - η ^ (-p) := by
      have h1 : η ^ (-p) ≤ u ^ p := by
        calc η ^ (-p) = (1 / η) ^ p := by
              rw [one_div, Real.inv_rpow hη0.le, Real.rpow_neg hη0.le]
          _ ≤ u ^ p := Real.rpow_le_rpow h1η0.le hu.1.le hp.le
      linarith
    simp only [sub_self, Real.rpow_zero, mul_one]
    calc Real.log (η * u) * (1 - u ^ p) ^ ((γ : ℝ) - 1) * u ^ (-1 - β)
        = (1 - u ^ p) ^ ((γ : ℝ) - 1) * (Real.log (η * u) * u ^ (-1 - β)) := by ring
      _ ≤ (1 - η ^ (-p)) ^ ((γ : ℝ) - 1) * (Real.log (η * u) * u ^ (-1 - β)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow
              (sub_nonneg.mpr (by simpa using Real.rpow_le_rpow hu0.le hu.2.le hp.le))
              hup_le hγ1_pos.le)
            (mul_nonneg (Real.log_pos hηu_gt).le (Real.rpow_nonneg hu0.le _))

end Papers.arxiv_2203_00635
