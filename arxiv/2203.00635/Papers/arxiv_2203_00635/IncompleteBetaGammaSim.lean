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

public import Papers.arxiv_2203_00635.IncompleteBetaGammaAlgo

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Simulation Algorithms for $m^\sharp_{\beta,1,p,\eta}$ of $\mathrm{IBGM}$

Formalization under standard Lean axioms of the $\gamma = 1$ simulation methods for the
incomplete beta gamma mixture mixing law $m^\sharp_{\beta,\gamma,p,\eta}$ in Section 2.2
(L397–445) of `arXiv:2203.00635v1`:
1. **Case $\gamma = 1, \beta = 0$ (L397–405)**: closed-form density `ibgmMixPDF_zero_one` and
   inverse-transform Algorithm $\mathrm{M}^\sharp 0$ (`hasLaw_mSharp0`).
2. **Case $\gamma = 1, \beta \ne 0$ (L407–445)**: closed-form density `ibgmMixPDF_one`, log-scale
   density $f_W$ (`ibgmLogPDF`, `ibgmLogMeasure`), pushforward equivalence $\eta^W \sim
   m^\sharp_{\beta,1,p,\eta}$ (`hasLaw_rpow_of_ibgmLogMeasure`), monotonicity on $[0, 1]$
   (`monotoneOn_ibgmLogPDF`), convexity for $\beta > 0$ (`convexOn_ibgmLogPDF`) and concavity for
   $\beta < 0$ (`concaveOn_ibgmLogPDF`, `not_convexOn_ibgmLogPDF_of_neg`), convex-majorant
   partition decomposition (`Devroye86` §4.3, eq. (11) `ibgmLogPDF_le_envelope_mul_chordApproxPDF`),
   Algorithm $\mathrm{M}^\sharp$-CS (`hasLaw_mSharpCS` and exact rejection counterpart
   `hasLaw_mSharpCS_exact`), and uniform-grid convergence $V_L \to 1$
   (`tendsto_ibgmChordEnvelope_one`) and $L^1$ error $\to 0$ (`tendsto_ibgmChordApprox_L1`).

## Source correspondence

- `Grabchak_Sabino_PTSOUPTSArxiv.tex` (`arXiv:2203.00635v1`), §2.2
  (, , , L397–445).

## Formalization Notes

- In §2.2 (L407–420 of `arXiv:2203.00635v1`), the paper states that $f_W$ is convex on $[0, 1]$
  for all $\beta \ne 0$; in fact $f_W$ is convex on $[0, 1]$ for $\beta > 0$
  (`convexOn_ibgmLogPDF`), whereas for $\beta < 0$ it is strictly concave on $[0, 1]$
  (`concaveOn_ibgmLogPDF`, `not_convexOn_ibgmLogPDF_of_neg`). In Theorem 4.2 the active regime
  for $\gamma = 1$ with $\beta \ne 0$ is $\beta = \alpha \in (0, 2)$.
-/

public section
noncomputable section

namespace Papers.arxiv_2203_00635

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Private Rejection-Sampling and Analytic Helpers -/

private theorem integrable_of_integral_one {f : ℝ → ℝ} (hint : ∫ x, f x = 1) :
    Integrable f volume := by
  by_contra hni; rw [integral_undef hni] at hint; exact zero_ne_one hint

private theorem hasDerivAt_const_rpow {η : ℝ} (hη : 0 < η) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ η ^ t) (η ^ x * Real.log η) x := by
  have heq : (fun t : ℝ ↦ η ^ t) = fun t : ℝ ↦ Real.exp (Real.log η * t) := by
    ext t; exact Real.rpow_def_of_pos hη t
  rw [heq]
  refine (((hasDerivAt_id x).const_mul (Real.log η)).exp).congr_deriv ?_
  dsimp only [Function.comp_def, id_eq]; rw [← Real.rpow_def_of_pos hη x]; ring

private theorem ibgmMixPDF_eq_zero_of_notMem_Ioo {β γ p η θ : ℝ} (hθ : θ ∉ Ioo 1 η) :
    ibgmMixPDF β γ p η θ = 0 := by
  rw [ibgmMixPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, _, h1, h2⟩; exact (hθ ⟨h1, h2⟩).elim

private theorem lintegral_finset_sum_meas {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ≥0∞)
    (hf : ∀ i ∈ s, Measurable (f i)) (A : Set ℝ) :
    ∫⁻ x in A, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫⁻ x in A, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    rw [lintegral_add_left (hf a (Finset.mem_cons_self _ _)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private theorem map_withDensity_Ioo_eq_of_bij {f g φ φ' : ℝ → ℝ} {b : ℝ}
    (hf_supp : ∀ x ∉ Ioo 0 1, f x = 0) (hg_supp : ∀ θ ∉ Ioo 1 b, g θ = 0)
    (himg : φ '' Ioo 0 1 = Ioo 1 b) (hinj : InjOn φ (Ioo 0 1))
    (hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' x) (Ioo 0 1) x)
    (hφ'_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < φ' x)
    (hjac : ∀ x ∈ Ioo (0 : ℝ) 1, f x = φ' x * g (φ x)) {s : Set ℝ} (hs : MeasurableSet s) :
    ∫⁻ x in φ ⁻¹' s, ENNReal.ofReal (f x) = ∫⁻ θ in s, ENNReal.ofReal (g θ) := by
  have hcont : ContinuousOn φ (Ioo 0 1) := fun x hx ↦ (hderiv x hx).continuousWithinAt
  have hS : MeasurableSet (Ioo (0 : ℝ) 1 ∩ φ ⁻¹' s) := by
    have hcont_r : Continuous ((Ioo (0 : ℝ) 1).domRestrict φ) :=
      continuousOn_iff_continuous_domRestrict.mp hcont
    have hpre : MeasurableSet (((Ioo (0 : ℝ) 1).domRestrict φ) ⁻¹' s) :=
      hs.preimage hcont_r.measurable
    have himg_eq : Subtype.val '' (((Ioo (0 : ℝ) 1).domRestrict φ) ⁻¹' s) =
        Ioo (0 : ℝ) 1 ∩ φ ⁻¹' s := by
      ext x; constructor
      · rintro ⟨⟨y, hy⟩, hys, rfl⟩; exact ⟨hy, hys⟩
      · rintro ⟨hx, hxs⟩; exact ⟨⟨x, hx⟩, hxs, rfl⟩
    rw [← himg_eq]
    exact measurableSet_Ioo.subtype_image hpre
  have hlhs : ∫⁻ x in φ ⁻¹' s, ENNReal.ofReal (f x) =
      ∫⁻ x in Ioo 0 1, (φ ⁻¹' s).indicator (fun x ↦ ENNReal.ofReal (f x)) x := by
    rw [← lintegral_add_compl (fun x ↦ ENNReal.ofReal (f x)) measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo]
    · have hcompl :
          ∫⁻ x in (Ioo (0 : ℝ) 1)ᶜ, ENNReal.ofReal (f x) ∂volume.restrict (φ ⁻¹' s) = 0 :=
        le_zero_iff.mp
          ((setLIntegral_mono' measurableSet_Ioo.compl fun x hx ↦
            show ENNReal.ofReal (f x) ≤ 0 by rw [hf_supp x hx, ENNReal.ofReal_zero]).trans_eq
            lintegral_zero)
      rw [hcompl, add_zero, ← lintegral_indicator hS, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> by_cases hxs : x ∈ φ ⁻¹' s <;>
        simp [indicator, hx, hxs]
  have hrhs : ∫⁻ θ in s, ENNReal.ofReal (g θ) =
      ∫⁻ θ in Ioo 1 b, s.indicator (fun θ ↦ ENNReal.ofReal (g θ)) θ := by
    rw [← lintegral_indicator hs]
    have hrew2 : s.indicator (fun θ ↦ ENNReal.ofReal (g θ)) =
        (Ioo 1 b).indicator (s.indicator fun θ ↦ ENNReal.ofReal (g θ)) := by
      ext θ; by_cases hθ : θ ∈ Ioo 1 b
      · rw [indicator_of_mem hθ]
      · rw [indicator_of_notMem hθ]
        by_cases hθs : θ ∈ s <;> simp [indicator, hθs, hg_supp θ hθ]
    rw [hrew2, lintegral_indicator measurableSet_Ioo]
    exact setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ (indicator_of_mem hθ _).symm
  rw [hlhs, hrhs, ← himg,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
  rw [abs_of_pos (hφ'_pos x hx)]
  by_cases hxs : φ x ∈ s
  · rw [indicator_of_mem (show x ∈ φ ⁻¹' s from hxs), indicator_of_mem hxs,
      ← ENNReal.ofReal_mul (hφ'_pos x hx).le, hjac x hx]
  · rw [indicator_of_notMem (show x ∉ φ ⁻¹' s from hxs), indicator_of_notMem hxs, mul_zero]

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

/-! ### Section 1: Case $\gamma = 1, \beta = 0$ and Algorithm $\mathrm{M}^\sharp 0$ (L397–405) -/

/-- Closed-form mixing density $m^\sharp_{0,1,p,\eta}(\theta) = \frac{2 \log \theta}{\theta
(\log \eta)^2}$ on $(1, \eta)$ for $\gamma = 1$ and $\beta = 0$ (L399). -/
theorem ibgmMixPDF_zero_one {p η θ : ℝ} (hp : 0 < p) (hη : 1 < η) (h1θ : 1 < θ) (hθη : θ < η) :
    ibgmMixPDF 0 1 p η θ = 2 * Real.log θ / (θ * (Real.log η) ^ 2) := by
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
  rw [h1, ibgmMixPDF_nat_eq (β := 0) (γ := 1) le_rfl hp hη h1θ hθη,
    ibgmConstCStar_nat_eq (β := 0) (γ := 1) le_rfl hp hη]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.choose_self, Nat.cast_one,
    pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero, rpowQuot_zero, ibgmLogTerm_zero]
  field_simp [(Real.log_pos hη).ne', (zero_lt_one.trans h1θ).ne']

/-- **Algorithm $\mathrm{M}^\sharp 0$** (L403–405): if $U \sim U(0, 1)$, $p > 0$, and $\eta > 1$,
then $\eta^{\sqrt{U}}$ has law `ibgmMixMeasure 0 1 p η`. -/
theorem hasLaw_mSharp0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → ℝ}
    {p η : ℝ} (hp : 0 < p) (hη : 1 < η)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw (fun ω ↦ η ^ Real.sqrt (U ω)) (ibgmMixMeasure 0 1 p η) P := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hlog_pos : 0 < Real.log η := Real.log_pos hη
  set φ : ℝ → ℝ := fun u ↦ η ^ Real.sqrt u
  have hφ_meas : Measurable φ := measurable_const.pow Real.continuous_sqrt.measurable
  have hmap : (TauCeti.Probability.uniformMeasure 0 1).map φ = ibgmMixMeasure 0 1 p η := by
    ext s hs
    have hvol_eq : volume (φ ⁻¹' s ∩ Ioc 0 1) = volume (φ ⁻¹' s ∩ Ioo 0 1) := by
      rw [← Measure.restrict_apply (hφ_meas hs), ← Measure.restrict_apply (hφ_meas hs),
        Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
    have hvol_ind : (volume.restrict (Ioo 0 1)) (φ ⁻¹' s) =
        ∫⁻ u in Ioo (0 : ℝ) 1, (φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
      rw [lintegral_indicator (hφ_meas hs), setLIntegral_const, one_mul]
    rw [Measure.map_apply hφ_meas hs, TauCeti.Probability.uniformMeasure_apply, sub_zero,
      ENNReal.ofReal_one, inv_one, one_mul, ibgmMixMeasure_def, withDensity_apply _ hs,
      hvol_eq, ← Measure.restrict_apply (hφ_meas hs), hvol_ind]
    have himg : φ '' Ioo 0 1 = Ioo 1 η := by
      ext θ; constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        have hs1 : Real.sqrt u < 1 := by simpa using Real.sqrt_lt_sqrt hu0.le hu1
        exact ⟨by simpa using Real.rpow_lt_rpow_of_exponent_lt hη (Real.sqrt_pos.mpr hu0),
          by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hs1⟩
      · rintro ⟨h1θ, hθη⟩
        set r := Real.log θ / Real.log η
        have hr0 : 0 < r := div_pos (Real.log_pos h1θ) hlog_pos
        have hr1 : r < 1 := (div_lt_one hlog_pos).mpr (Real.log_lt_log (zero_lt_one.trans h1θ) hθη)
        refine ⟨r ^ 2, ⟨sq_pos_of_pos hr0, by nlinarith⟩, ?_⟩
        dsimp only [φ]
        rw [Real.sqrt_sq hr0.le, Real.rpow_def_of_pos hη0, mul_div_cancel₀ _ hlog_pos.ne',
          Real.exp_log (zero_lt_one.trans h1θ)]
    have hinj : InjOn φ (Ioo 0 1) := fun u₁ hu₁ u₂ hu₂ h ↦ by
      dsimp only [φ] at h
      have hsq := congrArg (fun x : ℝ ↦ x ^ 2) ((Real.rpow_right_inj hη0 hη.ne').mp h)
      rwa [Real.sq_sqrt hu₁.1.le, Real.sq_sqrt hu₂.1.le] at hsq
    have hderiv : ∀ u ∈ Ioo (0 : ℝ) 1,
        HasDerivWithinAt φ (φ u * Real.log η * (2 * Real.sqrt u)⁻¹) (Ioo 0 1) u := fun u hu ↦ by
      have hd := HasDerivAt.comp u (hasDerivAt_const_rpow hη0 (Real.sqrt u))
        (Real.hasDerivAt_sqrt hu.1.ne')
      refine hd.hasDerivWithinAt.congr_deriv ?_; dsimp only [Function.comp_def, φ]; ring
    have hrew : (∫⁻ u in Ioo (0 : ℝ) 1, (φ ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) u) =
        ∫⁻ u in φ ⁻¹' s, ENNReal.ofReal ((Ioo 0 1).indicator (fun _ ↦ (1 : ℝ)) u) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator (hφ_meas hs)]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Ioo 0 1 <;> by_cases hsu : u ∈ φ ⁻¹' s <;>
        simp [indicator, hu, hsu]
    rw [hrew]
    refine map_withDensity_Ioo_eq_of_bij (fun _ hx ↦ indicator_of_notMem hx _)
      (fun _ hθ ↦ ibgmMixPDF_eq_zero_of_notMem_Ioo hθ) himg hinj hderiv
      (fun u hu ↦ by have := Real.sqrt_pos.mpr hu.1; positivity) (fun u hu ↦ ?_) hs
    have hs0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu.1
    have hφ1 : 1 < φ u := by simpa [φ] using Real.rpow_lt_rpow_of_exponent_lt hη hs0
    have hs1 : Real.sqrt u < 1 := by simpa using Real.sqrt_lt_sqrt hu.1.le hu.2
    have hφη : φ u < η := by simpa [φ] using Real.rpow_lt_rpow_of_exponent_lt hη hs1
    rw [indicator_of_mem hu, ibgmMixPDF_zero_one hp hη hφ1 hφη,
      show Real.log (φ u) = Real.sqrt u * Real.log η from Real.log_rpow hη0 _]
    field_simp [hlog_pos.ne', (zero_lt_one.trans hφ1).ne', hs0.ne']
  rw [← hmap]
  exact (hasLaw_map hφ_meas.aemeasurable).fun_comp hU

/-! ### Section 2: Case $\gamma = 1, \beta \ne 0$ and Log-Scale Density $f_W$ (L407–415) -/

private theorem ibgmLogDenom_pos {β η : ℝ} (hβ : β ≠ 0) (hη : 1 < η) :
    0 < η ^ β - β * Real.log η - 1 := by
  have hC : 0 < ibgmConstCStar β ((1 : ℕ) : ℝ) 1 η :=
    ibgmConstCStar_pos (by norm_num) one_pos hη
  rw [ibgmConstCStar_nat_eq (β := β) (γ := 1) le_rfl one_pos hη] at hC
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.choose_self, Nat.cast_one,
    pow_zero, one_mul, Nat.cast_zero, zero_sub,
    ibgmLogTerm_of_ne_zero η (neg_ne_zero.mpr hβ), neg_neg] at hC
  have hnum := (div_pos_iff_of_pos_right (sq_pos_of_ne_zero (neg_ne_zero.mpr hβ))).mp hC
  linarith

/-- Closed-form mixing density $m^\sharp_{\beta,1,p,\eta}(\theta) = \frac{\beta}{\eta^\beta -
\beta \log \eta - 1} \frac{\theta^\beta - 1}{\theta}$ on $(1, \eta)$ for $\gamma = 1$ and
$\beta \ne 0$ (L409). -/
theorem ibgmMixPDF_one {β p η θ : ℝ} (hβ : β ≠ 0) (hp : 0 < p) (hη : 1 < η)
    (h1θ : 1 < θ) (hθη : θ < η) :
    ibgmMixPDF β 1 p η θ =
      (β / (η ^ β - β * Real.log η - 1)) * ((θ ^ β - 1) / θ) := by
  have h1 : (1 : ℝ) = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
  rw [h1, ibgmMixPDF_nat_eq (β := β) (γ := 1) le_rfl hp hη h1θ hθη,
    ibgmConstCStar_nat_eq (β := β) (γ := 1) le_rfl hp hη]
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_self, Nat.choose_self, Nat.cast_one,
    pow_zero, one_mul, Nat.cast_zero, mul_zero, sub_zero, zero_sub,
    rpowQuot_of_ne_zero θ hβ, ibgmLogTerm_of_ne_zero η (neg_ne_zero.mpr hβ), neg_neg]
  have hD : η ^ β - β * Real.log η - 1 ≠ 0 := (ibgmLogDenom_pos hβ hη).ne'
  have hnum : -β * Real.log η - 1 + η ^ β = η ^ β - β * Real.log η - 1 := by ring
  rw [hnum]; field_simp [hβ, hD, (zero_lt_one.trans h1θ).ne']

/-- Log-scale probability density $f_W(w) = \frac{\beta \log \eta}{\eta^\beta - \beta \log \eta - 1}
(\eta^{\beta w} - 1)$ on $[0, 1]$ for $\beta \ne 0$ and $\eta > 1$ (L413). -/
def ibgmLogPDF (β η w : ℝ) : ℝ :=
  if β ≠ 0 ∧ 1 < η ∧ 0 ≤ w ∧ w ≤ 1 then
    (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * w) - 1)
  else 0

theorem ibgmLogPDF_def (β η : ℝ) :
    ibgmLogPDF β η = fun w ↦
      if β ≠ 0 ∧ 1 < η ∧ 0 ≤ w ∧ w ≤ 1 then
        (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * w) - 1)
      else 0 := by rfl

@[simp, grind =]
theorem ibgmLogPDF_apply (β η w : ℝ) :
    ibgmLogPDF β η w =
      if β ≠ 0 ∧ 1 < η ∧ 0 ≤ w ∧ w ≤ 1 then
        (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * w) - 1)
      else 0 := by rfl

theorem ibgmLogPDF_of_mem_Icc {β η w : ℝ} (hβ : β ≠ 0) (hη : 1 < η) (hw : w ∈ Icc 0 1) :
    ibgmLogPDF β η w =
      (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * w) - 1) := by
  rw [ibgmLogPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn ⟨hβ, hη, hw.1, hw.2⟩).elim]

private theorem ibgmLogPDF_eq_zero_of_notMem_Ioc {β η x : ℝ} (hx : x ∉ Ioc 0 1) :
    ibgmLogPDF β η x = 0 := by
  rw [ibgmLogPDF_apply, ite_eq_right_iff]; rintro ⟨_, _, hx0, hx1⟩
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · exact (hx ⟨hpos, hx1⟩).elim

private theorem ibgmLogPDF_pos_of_mem_Ioc {β η x : ℝ} (hβ : β ≠ 0) (hη : 1 < η)
    (hx : x ∈ Ioc 0 1) : 0 < ibgmLogPDF β η x := by
  rw [ibgmLogPDF_of_mem_Icc hβ hη ⟨hx.1.le, hx.2⟩]
  have hD : 0 < η ^ β - β * Real.log η - 1 := ibgmLogDenom_pos hβ hη
  have hlog : 0 < Real.log η := Real.log_pos hη
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hlog) hD)
      (sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hη (mul_neg_of_neg_of_pos hneg hx.1)))
  · exact mul_pos (div_pos (mul_pos hpos hlog) hD)
      (sub_pos.mpr (Real.one_lt_rpow hη (mul_pos hpos hx.1)))

/-- Pointwise nonnegativity of `ibgmLogPDF β η w`. -/
theorem ibgmLogPDF_nonneg (β η w : ℝ) : 0 ≤ ibgmLogPDF β η w := by
  by_cases h : β ≠ 0 ∧ 1 < η ∧ w ∈ Ioc 0 1
  · exact (ibgmLogPDF_pos_of_mem_Ioc h.1 h.2.1 h.2.2).le
  · rw [ibgmLogPDF_apply, ite_eq_right_iff.mpr fun hh ↦ ?_]
    rcases eq_or_lt_of_le hh.2.2.1 with rfl | hpos
    · simp
    · exact (h ⟨hh.1, hh.2.1, hpos, hh.2.2.2⟩).elim

/-- Measurability of `ibgmLogPDF β η`. -/
theorem measurable_ibgmLogPDF (β η : ℝ) : Measurable (ibgmLogPDF β η) := by
  rw [ibgmLogPDF_def]
  by_cases h : β ≠ 0 ∧ 1 < η
  · have heq : (fun w ↦ if β ≠ 0 ∧ 1 < η ∧ 0 ≤ w ∧ w ≤ 1 then
          (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * w) - 1) else 0) =
        (Icc 0 1).indicator fun w ↦
          (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * w) - 1) := by
      ext w; simp [indicator, mem_Icc, h.1, h.2]
    rw [heq]
    exact (measurable_const.mul ((measurable_const.pow
      (measurable_const.mul measurable_id)).sub measurable_const)).indicator measurableSet_Icc
  · have heq : (fun w ↦ if β ≠ 0 ∧ 1 < η ∧ 0 ≤ w ∧ w ≤ 1 then
          (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * w) - 1) else 0) = 0 := by
      ext w; simp only [Pi.zero_apply]
      exact ite_eq_right_iff.mpr fun hh ↦ (h ⟨hh.1, hh.2.1⟩).elim
    rw [heq]; exact measurable_const

/-- Log-scale probability measure on $\mathbb{R}$ with Lebesgue density `ibgmLogPDF β η`. -/
def ibgmLogMeasure (β η : ℝ) : Measure ℝ :=
  volume.withDensity fun w ↦ ENNReal.ofReal (ibgmLogPDF β η w)

theorem ibgmLogMeasure_def (β η : ℝ) :
    ibgmLogMeasure β η = volume.withDensity fun w ↦ ENNReal.ofReal (ibgmLogPDF β η w) := by rfl

/-- Normalization $\int_{\mathbb{R}} f_W(w)\,dw = 1$ for $\beta \ne 0$ and $\eta > 1$. -/
theorem integral_ibgmLogPDF_eq_one {β η : ℝ} (hβ : β ≠ 0) (hη : 1 < η) :
    ∫ w, ibgmLogPDF β η w = 1 := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hlog : 0 < Real.log η := Real.log_pos hη
  have hD : 0 < η ^ β - β * Real.log η - 1 := ibgmLogDenom_pos hβ hη
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 1)
      fun _ hw ↦ ibgmLogPDF_eq_zero_of_notMem_Ioc hw, ← intervalIntegral.integral_of_le zero_le_one]
  have hcongr : ∀ w ∈ uIcc (0 : ℝ) 1,
      ibgmLogPDF β η w = (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * w) - 1) := by
    intro w hw; rw [uIcc_of_le zero_le_one] at hw; exact ibgmLogPDF_of_mem_Icc hβ hη hw
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  have hderiv : ∀ w ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ η ^ (β * x) / (β * Real.log η) - x) (η ^ (β * w) - 1) w := by
    intro w _
    have hd := ((HasDerivAt.comp w (hasDerivAt_const_rpow hη0 (β * w))
      (by simpa using (hasDerivAt_id w).const_mul β)).div_const (β * Real.log η)).sub
      (hasDerivAt_id w)
    refine hd.congr_deriv ?_; field_simp [hβ, hlog.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by fun_prop : ContinuousOn (fun w : ℝ ↦ η ^ (β * w) - 1) (uIcc 0 1)).intervalIntegrable]
  simp only [mul_zero, Real.rpow_zero, sub_zero, mul_one]; field_simp [hβ, hlog.ne', hD.ne']

/-- For $\beta \ne 0$ and $\eta > 1$, `ibgmLogMeasure β η` is a probability measure. -/
theorem isProbabilityMeasure_ibgmLogMeasure {β η : ℝ} (hβ : β ≠ 0) (hη : 1 < η) :
    IsProbabilityMeasure (ibgmLogMeasure β η) := by
  refine ⟨?_⟩
  have hint := integrable_of_integral_one (integral_ibgmLogPDF_eq_one hβ hη)
  rw [ibgmLogMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (ibgmLogPDF_nonneg β η)),
    integral_ibgmLogPDF_eq_one hβ hη, ENNReal.ofReal_one]

/-- Exponential pushforward equivalence (L411–414): if $W \sim f_W$, then
$\eta^W \sim m^\sharp_{\beta,1,p,\eta}$. -/
theorem hasLaw_rpow_of_ibgmLogMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Ω → ℝ}
    {β p η : ℝ} (hβ : β ≠ 0) (hp : 0 < p) (hη : 1 < η)
    (hW : HasLaw W (ibgmLogMeasure β η) P) :
    HasLaw (fun ω ↦ η ^ (W ω)) (ibgmMixMeasure β 1 p η) P := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hlog_pos : 0 < Real.log η := Real.log_pos hη
  have hmeas : Measurable fun w : ℝ ↦ η ^ w := measurable_const.pow measurable_id
  have hmap : (ibgmLogMeasure β η).map (fun w : ℝ ↦ η ^ w) = ibgmMixMeasure β 1 p η := by
    ext s hs
    rw [Measure.map_apply hmeas hs, ibgmLogMeasure_def, ibgmMixMeasure_def,
      withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
    have himg : (fun w : ℝ ↦ η ^ w) '' Ioo 0 1 = Ioo 1 η := by
      ext θ; constructor
      · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩
        exact ⟨by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hw0,
          by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hw1⟩
      · rintro ⟨h1θ, hθη⟩
        refine ⟨Real.log θ / Real.log η,
          ⟨div_pos (Real.log_pos h1θ) hlog_pos,
           (div_lt_one hlog_pos).mpr (Real.log_lt_log (zero_lt_one.trans h1θ) hθη)⟩, ?_⟩
        dsimp only
        rw [Real.rpow_def_of_pos hη0, mul_div_cancel₀ _ hlog_pos.ne',
          Real.exp_log (zero_lt_one.trans h1θ)]
    have hae_ind :
        ∫⁻ w in (fun w : ℝ ↦ η ^ w) ⁻¹' s, ENNReal.ofReal (ibgmLogPDF β η w) =
          ∫⁻ w in (fun w : ℝ ↦ η ^ w) ⁻¹' s,
            ENNReal.ofReal ((Ioo (0 : ℝ) 1).indicator (ibgmLogPDF β η) w) := by
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      rw [ae_iff]
      refine measure_mono_null (fun w (hw : ¬ _) ↦ show w ∈ ({1} : Set ℝ) from ?_)
        (measure_singleton 1)
      by_contra hne
      apply hw
      dsimp only
      by_cases h0 : w ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem h0]
      · have hnotIoc : w ∉ Ioc (0 : ℝ) 1 := fun h ↦
          h0 ⟨h.1, lt_of_le_of_ne h.2 (Set.mem_singleton_iff.not.mp hne)⟩
        rw [indicator_of_notMem h0, ibgmLogPDF_eq_zero_of_notMem_Ioc hnotIoc]
    rw [hae_ind]
    refine map_withDensity_Ioo_eq_of_bij
      (fun _ hw ↦ indicator_of_notMem hw _)
      (fun _ hθ ↦ ibgmMixPDF_eq_zero_of_notMem_Ioo hθ) himg
      (fun w₁ _ w₂ _ h ↦ (Real.rpow_right_inj hη0 hη.ne').mp h)
      (fun w _ ↦ (hasDerivAt_const_rpow hη0 w).hasDerivWithinAt)
      (fun w _ ↦ mul_pos (Real.rpow_pos_of_pos hη0 w) hlog_pos)
      (fun w hw ↦ ?_) hs
    have h1θ : 1 < η ^ w := by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hw.1
    have hθη : η ^ w < η := by simpa using Real.rpow_lt_rpow_of_exponent_lt hη hw.2
    rw [indicator_of_mem hw, ibgmMixPDF_one hβ hp hη h1θ hθη,
      ibgmLogPDF_of_mem_Icc hβ hη ⟨hw.1.le, hw.2.le⟩, ← Real.rpow_mul hη0.le, mul_comm w β]
    field_simp [(zero_lt_one.trans h1θ).ne', (ibgmLogDenom_pos hβ hη).ne']
  rw [← hmap]
  exact (hasLaw_map hmeas.aemeasurable).fun_comp hW

/-- Monotonicity of $f_W$ on $[0, 1]$ for all $\beta \ne 0$ and $\eta > 1$ (L415). -/
theorem monotoneOn_ibgmLogPDF {β η : ℝ} (hβ : β ≠ 0) (hη : 1 < η) :
    MonotoneOn (ibgmLogPDF β η) (Icc 0 1) := by
  intro w₁ hw₁ w₂ hw₂ hle
  rw [ibgmLogPDF_of_mem_Icc hβ hη hw₁, ibgmLogPDF_of_mem_Icc hβ hη hw₂]
  have hD : 0 < η ^ β - β * Real.log η - 1 := ibgmLogDenom_pos hβ hη
  have hlog : 0 < Real.log η := Real.log_pos hη
  rcases lt_or_gt_of_ne hβ with hneg | hpos
  · exact mul_le_mul_of_nonpos_left
      (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hη.le
        (mul_le_mul_of_nonpos_left hle hneg.le)) 1)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg.le hlog.le) hD.le)
  · exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le hη.le
        (mul_le_mul_of_nonneg_left hle hpos.le)) 1)
      (div_nonneg (mul_nonneg hpos.le hlog.le) hD.le)

/-- Convexity of $f_W$ on $[0, 1]$ for $\beta > 0$ and $\eta > 1$ (L415). -/
theorem convexOn_ibgmLogPDF {β η : ℝ} (hβ : 0 < β) (hη : 1 < η) :
    ConvexOn ℝ (Icc 0 1) (ibgmLogPDF β η) := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hc_pos : 0 < β * Real.log η / (η ^ β - β * Real.log η - 1) :=
    div_pos (mul_pos hβ (Real.log_pos hη)) (ibgmLogDenom_pos hβ.ne' hη)
  have hcongr : EqOn (ibgmLogPDF β η)
      (fun w : ℝ ↦ (β * Real.log η / (η ^ β - β * Real.log η - 1)) *
        (Real.exp ((β * Real.log η) * w) - 1)) (Icc 0 1) := by
    intro w hw; rw [ibgmLogPDF_of_mem_Icc hβ.ne' hη hw, Real.rpow_def_of_pos hη0 (β * w)]
    have hmul : Real.log η * (β * w) = β * Real.log η * w := by ring
    rw [hmul]
  refine ConvexOn.congr ?_ hcongr.symm
  have hexp_conv : ConvexOn ℝ univ (fun w : ℝ ↦ Real.exp ((β * Real.log η) * w)) :=
    convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (β * Real.log η))
  exact ((hexp_conv.subset (subset_univ _) (convex_Icc 0 1)).sub
    (concaveOn_const 1 (convex_Icc 0 1))).smul hc_pos.le

/-- Concavity of $f_W$ on $[0, 1]$ for $\beta < 0$ and $\eta > 1$ (correcting L415 when
$\beta < 0$). -/
theorem concaveOn_ibgmLogPDF {β η : ℝ} (hβ : β < 0) (hη : 1 < η) :
    ConcaveOn ℝ (Icc 0 1) (ibgmLogPDF β η) := by
  have hη0 : 0 < η := zero_lt_one.trans hη
  have hc_neg : β * Real.log η / (η ^ β - β * Real.log η - 1) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hβ (Real.log_pos hη)) (ibgmLogDenom_pos hβ.ne hη)
  have hcongr : EqOn (ibgmLogPDF β η)
      (fun w : ℝ ↦ (-(β * Real.log η / (η ^ β - β * Real.log η - 1))) *
        (-(Real.exp ((β * Real.log η) * w) - 1))) (Icc 0 1) := by
    intro w hw; rw [ibgmLogPDF_of_mem_Icc hβ.ne hη hw, Real.rpow_def_of_pos hη0 (β * w)]
    dsimp only
    have hmul : Real.log η * (β * w) = β * Real.log η * w := by ring
    rw [hmul]; ring
  refine ConcaveOn.congr ?_ hcongr.symm
  have hexp_conv : ConvexOn ℝ univ (fun w : ℝ ↦ Real.exp ((β * Real.log η) * w)) :=
    convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (β * Real.log η))
  exact ((hexp_conv.subset (subset_univ _) (convex_Icc 0 1)).sub
    (concaveOn_const 1 (convex_Icc 0 1))).neg.smul (neg_nonneg.mpr hc_neg.le)

/-- Refutation of convexity of $f_W$ on $[0, 1]$ when $\beta < 0$ (L415). -/
theorem not_convexOn_ibgmLogPDF_of_neg {β η : ℝ} (hβ : β < 0) (hη : 1 < η) :
    ¬ ConvexOn ℝ (Icc 0 1) (ibgmLogPDF β η) := by
  intro hconv
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.mpr zero_le_one
  have h1 : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  have ha : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hle := hconv.2 h0 h1 ha ha (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hge := (concaveOn_ibgmLogPDF hβ hη).2 h0 h1 ha ha (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have heq : ibgmLogPDF β η (1 / 2) = (ibgmLogPDF β η 0 + ibgmLogPDF β η 1) / 2 := by
    simp only [smul_eq_mul] at hle hge; linarith
  rw [ibgmLogPDF_of_mem_Icc hβ.ne hη ⟨ha, by norm_num⟩, ibgmLogPDF_of_mem_Icc hβ.ne hη h0,
    ibgmLogPDF_of_mem_Icc hβ.ne hη h1] at heq
  have hc_ne : β * Real.log η / (η ^ β - β * Real.log η - 1) ≠ 0 :=
    div_ne_zero (mul_ne_zero hβ.ne (Real.log_pos hη).ne') (ibgmLogDenom_pos hβ.ne hη).ne'
  have hmul := mul_left_cancel₀ hc_ne (by linarith [heq] :
    (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * (1 / 2)) - 1) =
    (β * Real.log η / (η ^ β - β * Real.log η - 1)) *
      ((η ^ (β * 0) - 1 + (η ^ (β * 1) - 1)) / 2))
  simp only [mul_zero, Real.rpow_zero, sub_self, zero_add, mul_one] at hmul
  have hx_ne : η ^ (β / 2) ≠ 1 := by
    intro h1x
    have hlog := congrArg Real.log h1x
    rw [Real.log_rpow (zero_lt_one.trans hη), Real.log_one] at hlog
    rcases mul_eq_zero.mp hlog with hb | hl <;> linarith [Real.log_pos hη]
  have hsq : η ^ β = (η ^ (β / 2)) ^ 2 := by
    rw [← Real.rpow_natCast (η ^ (β / 2)) 2,
      ← Real.rpow_mul (zero_lt_one.trans hη).le]; congr 1; ring
  rw [show η ^ (β * (1 / 2)) = η ^ (β / 2) by congr 1; ring, hsq] at hmul
  exact hx_ne (by nlinarith)

/-! ### Section 3: Convex-Majorant Decomposition and Algorithm $\mathrm{M}^\sharp$-CS (L416–445) -/

/-- Chord majorant $g_\ell(x) = \frac{f_W(w_\ell) - f_W(w_{\ell-1})}{w_\ell - w_{\ell-1}}
(x - w_{\ell-1}) + f_W(w_{\ell-1})$ on cell $\ell : \mathrm{Fin}\ L$ (L419–420). -/
def ibgmChordCell {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) (x : ℝ) : ℝ :=
  (ibgmLogPDF β η (w ℓ.succ) - ibgmLogPDF β η (w ℓ.castSucc)) /
    (w ℓ.succ - w ℓ.castSucc) * (x - w ℓ.castSucc) + ibgmLogPDF β η (w ℓ.castSucc)

theorem ibgmChordCell_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) :
    ibgmChordCell β η w ℓ = fun x ↦
      (ibgmLogPDF β η (w ℓ.succ) - ibgmLogPDF β η (w ℓ.castSucc)) /
        (w ℓ.succ - w ℓ.castSucc) * (x - w ℓ.castSucc) + ibgmLogPDF β η (w ℓ.castSucc) := by rfl

@[simp, grind =]
theorem ibgmChordCell_apply {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) (x : ℝ) :
    ibgmChordCell β η w ℓ x =
      (ibgmLogPDF β η (w ℓ.succ) - ibgmLogPDF β η (w ℓ.castSucc)) /
        (w ℓ.succ - w ℓ.castSucc) * (x - w ℓ.castSucc) + ibgmLogPDF β η (w ℓ.castSucc) := by rfl

/-- Cell integral $q_\ell = \frac{f_W(w_\ell) + f_W(w_{\ell-1})}{2}(w_\ell - w_{\ell-1})$ (L424). -/
def ibgmChordCellMass {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) : ℝ :=
  (ibgmLogPDF β η (w ℓ.succ) + ibgmLogPDF β η (w ℓ.castSucc)) / 2 * (w ℓ.succ - w ℓ.castSucc)

theorem ibgmChordCellMass_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) :
    ibgmChordCellMass β η w ℓ =
      (ibgmLogPDF β η (w ℓ.succ) + ibgmLogPDF β η (w ℓ.castSucc)) / 2 *
        (w ℓ.succ - w ℓ.castSucc) := by rfl

/-- Envelope normalizing constant $V_L = \sum_{\ell=1}^L q_\ell$ (L425). -/
def ibgmChordEnvelope {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) : ℝ :=
  ∑ ℓ : Fin L, ibgmChordCellMass β η w ℓ

theorem ibgmChordEnvelope_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) :
    ibgmChordEnvelope β η w = ∑ ℓ : Fin L, ibgmChordCellMass β η w ℓ := by rfl

/-- Cell selection PMF $p_\ell = q_\ell / V_L$ (L425, eq. (10)). -/
def ibgmChordPMF {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) : ℝ :=
  ibgmChordCellMass β η w ℓ / ibgmChordEnvelope β η w

theorem ibgmChordPMF_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) :
    ibgmChordPMF β η w = fun ℓ ↦ ibgmChordCellMass β η w ℓ / ibgmChordEnvelope β η w := by rfl

@[simp, grind =]
theorem ibgmChordPMF_apply {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) :
    ibgmChordPMF β η w ℓ = ibgmChordCellMass β η w ℓ / ibgmChordEnvelope β η w := by rfl

/-- Discrete probability measure on $\mathrm{Fin}\ L$ induced by `ibgmChordPMF β η w`. -/
def ibgmChordIndexMeasure {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) : Measure (Fin L) :=
  Measure.sum fun ℓ ↦ ENNReal.ofReal (ibgmChordPMF β η w ℓ) • Measure.dirac ℓ

theorem ibgmChordIndexMeasure_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) :
    ibgmChordIndexMeasure β η w =
      Measure.sum fun ℓ ↦ ENNReal.ofReal (ibgmChordPMF β η w ℓ) • Measure.dirac ℓ := by rfl

/-- Component linear density $\bar{g}_\ell(x) = g_\ell(x) / q_\ell$ on $(w_{\ell-1}, w_\ell]$
(L424). -/
def ibgmChordCompPDF {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) (x : ℝ) : ℝ :=
  if x ∈ Ioc (w ℓ.castSucc) (w ℓ.succ) then
    ibgmChordCell β η w ℓ x / ibgmChordCellMass β η w ℓ
  else 0

theorem ibgmChordCompPDF_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) :
    ibgmChordCompPDF β η w ℓ = fun x ↦
      if x ∈ Ioc (w ℓ.castSucc) (w ℓ.succ) then
        ibgmChordCell β η w ℓ x / ibgmChordCellMass β η w ℓ
      else 0 := by rfl

@[simp, grind =]
theorem ibgmChordCompPDF_apply {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) (x : ℝ) :
    ibgmChordCompPDF β η w ℓ x =
      if x ∈ Ioc (w ℓ.castSucc) (w ℓ.succ) then
        ibgmChordCell β η w ℓ x / ibgmChordCellMass β η w ℓ
      else 0 := by rfl

/-- Component probability measure on $\mathbb{R}$ with Lebesgue density
`ibgmChordCompPDF β η w ℓ`. -/
def ibgmChordCompMeasure {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ibgmChordCompPDF β η w ℓ x)

theorem ibgmChordCompMeasure_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) :
    ibgmChordCompMeasure β η w ℓ =
      volume.withDensity fun x ↦ ENNReal.ofReal (ibgmChordCompPDF β η w ℓ x) := by rfl

/-- Piecewise-linear mixture density $\bar{g}_L(x) = \sum_{\ell=1}^L p_\ell \bar{g}_\ell(x)$
on $(0, 1]$ (L437). -/
def ibgmChordApproxPDF {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (x : ℝ) : ℝ :=
  ∑ ℓ : Fin L, ibgmChordPMF β η w ℓ * ibgmChordCompPDF β η w ℓ x

theorem ibgmChordApproxPDF_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) :
    ibgmChordApproxPDF β η w = fun x ↦
      ∑ ℓ : Fin L, ibgmChordPMF β η w ℓ * ibgmChordCompPDF β η w ℓ x := by rfl

@[simp, grind =]
theorem ibgmChordApproxPDF_apply {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (x : ℝ) :
    ibgmChordApproxPDF β η w x =
      ∑ ℓ : Fin L, ibgmChordPMF β η w ℓ * ibgmChordCompPDF β η w ℓ x := by rfl

/-- Mixture probability measure on $\mathbb{R}$ with Lebesgue density
`ibgmChordApproxPDF β η w`. -/
def ibgmChordApproxMeasure {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ibgmChordApproxPDF β η w x)

theorem ibgmChordApproxMeasure_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) :
    ibgmChordApproxMeasure β η w =
      volume.withDensity fun x ↦ ENNReal.ofReal (ibgmChordApproxPDF β η w x) := by rfl

private theorem grid_mem_Icc {L : ℕ} {w : Fin (L + 1) → ℝ} (hw : StrictMono w)
    (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1) (i : Fin (L + 1)) : w i ∈ Icc 0 1 :=
  ⟨hw0 ▸ hw.monotone (Fin.zero_le i), hwL ▸ hw.monotone (Fin.le_last i)⟩

private theorem ibgmChordCellMass_pos {L : ℕ} {β η : ℝ} (hβ : β ≠ 0) (hη : 1 < η)
    {w : Fin (L + 1) → ℝ} (hw : StrictMono w) (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1)
    (ℓ : Fin L) : 0 < ibgmChordCellMass β η w ℓ := by
  have hab : w ℓ.castSucc < w ℓ.succ := hw Fin.castSucc_lt_succ
  have hb_pos := ibgmLogPDF_pos_of_mem_Ioc hβ hη
    ⟨(grid_mem_Icc hw hw0 hwL ℓ.castSucc).1.trans_lt hab, (grid_mem_Icc hw hw0 hwL ℓ.succ).2⟩
  rw [ibgmChordCellMass_def]
  exact mul_pos (by linarith [ibgmLogPDF_nonneg β η (w ℓ.castSucc)]) (sub_pos.mpr hab)

private theorem ibgmChordEnvelope_pos {L : ℕ} (hL : 1 ≤ L) {β η : ℝ} (hβ : β ≠ 0) (hη : 1 < η)
    {w : Fin (L + 1) → ℝ} (hw : StrictMono w) (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1) :
    0 < ibgmChordEnvelope β η w :=
  Finset.sum_pos (fun ℓ _ ↦ ibgmChordCellMass_pos hβ hη hw hw0 hwL ℓ) ⟨⟨0, hL⟩, Finset.mem_univ _⟩

private theorem ibgmChordCompPDF_nonneg {L : ℕ} {β η : ℝ} (hβ : β ≠ 0) (hη : 1 < η)
    {w : Fin (L + 1) → ℝ} (hw : StrictMono w) (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1)
    (ℓ : Fin L) (x : ℝ) : 0 ≤ ibgmChordCompPDF β η w ℓ x := by
  rw [ibgmChordCompPDF_apply]; split_ifs with hx
  · have hab : w ℓ.castSucc < w ℓ.succ := hw Fin.castSucc_lt_succ
    have hmul : (w ℓ.succ - w ℓ.castSucc) * ibgmChordCell β η w ℓ x =
        (w ℓ.succ - x) * ibgmLogPDF β η (w ℓ.castSucc) +
          (x - w ℓ.castSucc) * ibgmLogPDF β η (w ℓ.succ) := by
      rw [ibgmChordCell_apply]; field_simp [(sub_pos.mpr hab).ne']; ring
    have hnum_nn : 0 ≤ (w ℓ.succ - x) * ibgmLogPDF β η (w ℓ.castSucc) +
        (x - w ℓ.castSucc) * ibgmLogPDF β η (w ℓ.succ) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (ibgmLogPDF_nonneg β η _))
        (mul_nonneg (sub_nonneg.mpr hx.1.le) (ibgmLogPDF_nonneg β η _))
    exact div_nonneg (by nlinarith [sub_pos.mpr hab])
      (ibgmChordCellMass_pos hβ hη hw hw0 hwL ℓ).le
  · exact le_rfl

private theorem measurable_ibgmChordCompPDF {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (ℓ : Fin L) :
    Measurable (ibgmChordCompPDF β η w ℓ) := by
  have heq : ibgmChordCompPDF β η w ℓ = (Ioc (w ℓ.castSucc) (w ℓ.succ)).indicator
      fun x ↦ ibgmChordCell β η w ℓ x / ibgmChordCellMass β η w ℓ := by
    ext x; simp [indicator, mem_Ioc, ibgmChordCompPDF_apply]
  rw [heq, ibgmChordCell_def]
  exact (((measurable_const.mul (measurable_id.sub measurable_const)).add
    measurable_const).div_const _).indicator measurableSet_Ioc

private theorem ibgmChordApproxPDF_nonneg {L : ℕ} (hL : 1 ≤ L) {β η : ℝ} (hβ : β ≠ 0)
    (hη : 1 < η) {w : Fin (L + 1) → ℝ} (hw : StrictMono w)
    (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1) (x : ℝ) :
    0 ≤ ibgmChordApproxPDF β η w x :=
  Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg
    (div_nonneg (ibgmChordCellMass_pos hβ hη hw hw0 hwL ℓ).le
      (ibgmChordEnvelope_pos hL hβ hη hw hw0 hwL).le)
    (ibgmChordCompPDF_nonneg hβ hη hw hw0 hwL ℓ x)

private theorem measurable_ibgmChordApproxPDF {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) :
    Measurable (ibgmChordApproxPDF β η w) := by
  rw [ibgmChordApproxPDF_def]
  exact Finset.measurable_sum Finset.univ fun ℓ _ ↦
    measurable_const.mul (measurable_ibgmChordCompPDF β η w ℓ)

/-- Cell integral identity $\int_{w_{\ell-1}}^{w_\ell} g_\ell(x)\,dx = q_\ell$ (L424). -/
theorem setIntegral_ibgmChordCell_eq_mass {L : ℕ} (β η : ℝ) {w : Fin (L + 1) → ℝ}
    (hw : StrictMono w) (ℓ : Fin L) :
    ∫ x in Ioc (w ℓ.castSucc) (w ℓ.succ), ibgmChordCell β η w ℓ x =
      ibgmChordCellMass β η w ℓ := by
  have hab : w ℓ.castSucc < w ℓ.succ := hw Fin.castSucc_lt_succ
  rw [← intervalIntegral.integral_of_le hab.le]
  set a := w ℓ.castSucc; set b := w ℓ.succ
  set fa := ibgmLogPDF β η a; set fb := ibgmLogPDF β η b
  have hderiv : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (fb - fa) / (b - a) * (t - a) ^ 2 / 2 + fa * t)
        (ibgmChordCell β η w ℓ x) x := fun x _ ↦ by
    have hd := ((((hasDerivAt_id x).sub_const a).pow 2).const_mul ((fb - fa) / (b - a))
      |>.div_const 2).add ((hasDerivAt_id x).const_mul fa)
    refine hd.congr_deriv ?_
    simp only [Nat.cast_ofNat, id_eq, mul_one, ibgmChordCell_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by rw [ibgmChordCell_def]; fun_prop : ContinuousOn (ibgmChordCell β η w ℓ)
      (uIcc a b)).intervalIntegrable,
    ibgmChordCellMass_def]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    zero_add]
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  calc (fb - fa) / (b - a) * (b - a) ^ 2 / 2 + fa * b - fa * a
      = (fb - fa) * (b - a) / 2 + fa * (b - a) := by field_simp [hba]; ring
    _ = (fb + fa) / 2 * (b - a) := by ring

private theorem existsUnique_cell_of_mem_Ioc {L : ℕ} (hL : 1 ≤ L) {w : Fin (L + 1) → ℝ}
    (hw : StrictMono w) (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1) {x : ℝ} (hx : x ∈ Ioc 0 1) :
    ∃! ℓ : Fin L, x ∈ Ioc (w ℓ.castSucc) (w ℓ.succ) := by
  have hex : ∃ ℓ : Fin L, x ≤ w ℓ.succ := by
    refine ⟨⟨L - 1, Nat.sub_lt hL zero_lt_one⟩, ?_⟩
    have hlast : (⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ : Fin L).succ = Fin.last L := by
      ext; simp [Nat.sub_add_cancel hL]
    rw [hlast, hwL]; exact hx.2
  classical
  let S : Finset (Fin L) := Finset.univ.filter fun ℓ ↦ x ≤ w ℓ.succ
  have hS_ne : S.Nonempty := by
    obtain ⟨ℓ, hℓ⟩ := hex; exact ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ⟩⟩
  let ℓ₀ := S.min' hS_ne
  have hℓ₀_mem : x ∈ Ioc (w ℓ₀.castSucc) (w ℓ₀.succ) := by
    refine ⟨?_, (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2⟩
    rcases Nat.eq_zero_or_pos ℓ₀.1 with h0 | hpos
    · have hzero : ℓ₀.castSucc = 0 := by ext; exact h0
      rw [hzero, hw0]; exact hx.1
    · let k : Fin L := ⟨ℓ₀.1 - 1, by have := ℓ₀.2; omega⟩
      have hk_gt : w k.succ < x := not_le.mp fun hle ↦
        not_lt_of_ge (Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
          (Fin.lt_def.mpr (by dsimp [k]; omega))
      have hsucc_eq : k.succ = ℓ₀.castSucc := by ext; simp [k, Nat.sub_add_cancel hpos]
      rwa [hsucc_eq] at hk_gt
  refine ⟨ℓ₀, hℓ₀_mem, fun ℓ hℓ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ℓ.succ ≤ ℓ₀.castSucc :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
    linarith [hℓ.2, hℓ₀_mem.1, hw.monotone hle]
  · have hle : ℓ₀.succ ≤ ℓ.castSucc :=
      Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
    linarith [hℓ₀_mem.2, hℓ.1, hw.monotone hle]

/-- **Equation (11)** (, L433): for $\beta > 0$, $\eta > 1$, and any
strictly increasing partition $0 = w_0 < w_1 < \dots < w_L = 1$,
$f_W(x) \le V_L \bar{g}_L(x)$ for all $x \in \mathbb{R}$. -/
theorem ibgmLogPDF_le_envelope_mul_chordApproxPDF {L : ℕ} (hL : 1 ≤ L) {β η : ℝ}
    (hβ : 0 < β) (hη : 1 < η) {w : Fin (L + 1) → ℝ} (hw : StrictMono w)
    (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1) (x : ℝ) :
    ibgmLogPDF β η x ≤ ibgmChordEnvelope β η w * ibgmChordApproxPDF β η w x := by
  have hV_pos := ibgmChordEnvelope_pos hL hβ.ne' hη hw hw0 hwL
  by_cases hx : x ∈ Ioc 0 1
  · obtain ⟨ℓ, hℓ, huniq⟩ := existsUnique_cell_of_mem_Ioc hL hw hw0 hwL hx
    have hq_pos := ibgmChordCellMass_pos hβ.ne' hη hw hw0 hwL ℓ
    have hsum : ibgmChordApproxPDF β η w x = ibgmChordCell β η w ℓ x / ibgmChordEnvelope β η w := by
      rw [ibgmChordApproxPDF_apply, Finset.sum_eq_single ℓ]
      · rw [ibgmChordPMF_apply, ibgmChordCompPDF_apply,
          ite_eq_left_iff.mpr fun hn ↦ (hn hℓ).elim]
        field_simp [hV_pos.ne', hq_pos.ne']
      · intro j _ hj
        rw [ibgmChordCompPDF_apply,
          ite_eq_right_iff.mpr fun h ↦ (hj (huniq j h)).elim, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ ℓ)).elim
    have hab : w ℓ.castSucc < w ℓ.succ := hw Fin.castSucc_lt_succ
    rw [hsum, mul_div_cancel₀ _ hV_pos.ne', ibgmChordCell_apply]
    rcases eq_or_lt_of_le hℓ.2 with hx_eq | hxb
    · rw [hx_eq, div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
      exact le_of_eq (by ring)
    · have hsec := (convexOn_ibgmLogPDF hβ hη).secant_mono_aux1
        (grid_mem_Icc hw hw0 hwL ℓ.castSucc) (grid_mem_Icc hw hw0 hwL ℓ.succ) hℓ.1 hxb
      have hrew : (ibgmLogPDF β η (w ℓ.succ) - ibgmLogPDF β η (w ℓ.castSucc)) /
            (w ℓ.succ - w ℓ.castSucc) * (x - w ℓ.castSucc) + ibgmLogPDF β η (w ℓ.castSucc) =
          ((w ℓ.succ - x) * ibgmLogPDF β η (w ℓ.castSucc) +
            (x - w ℓ.castSucc) * ibgmLogPDF β η (w ℓ.succ)) / (w ℓ.succ - w ℓ.castSucc) := by
        field_simp [(sub_pos.mpr hab).ne']; ring
      rw [hrew, le_div_iff₀' (sub_pos.mpr hab)]
      exact hsec
  · rw [ibgmLogPDF_eq_zero_of_notMem_Ioc hx]
    exact mul_nonneg hV_pos.le (ibgmChordApproxPDF_nonneg hL hβ.ne' hη hw hw0 hwL x)

/-- Cell PMF normalization $\sum_{\ell=1}^L p_\ell = 1$ (eq. (10), L428–430). -/
theorem sum_ibgmChordPMF_eq_one {L : ℕ} (hL : 1 ≤ L) {β η : ℝ} (hβ : β ≠ 0) (hη : 1 < η)
    {w : Fin (L + 1) → ℝ} (hw : StrictMono w) (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1) :
    ∑ ℓ : Fin L, ibgmChordPMF β η w ℓ = 1 := by
  simp_rw [ibgmChordPMF_apply]
  rw [← Finset.sum_div, ← ibgmChordEnvelope_def,
    div_self (ibgmChordEnvelope_pos hL hβ hη hw hw0 hwL).ne']

/-- The mixture approximation $\bar{g}_L$ integrates to `1` over `ℝ` (L439). -/
theorem integral_ibgmChordApproxPDF_eq_one {L : ℕ} (hL : 1 ≤ L) {β η : ℝ} (hβ : β ≠ 0)
    (hη : 1 < η) {w : Fin (L + 1) → ℝ} (hw : StrictMono w)
    (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1) :
    ∫ x, ibgmChordApproxPDF β η w x = 1 := by
  have hcomp_int : ∀ ℓ : Fin L, ∫ x, ibgmChordCompPDF β η w ℓ x = 1 := fun ℓ ↦ by
    have hq_pos := ibgmChordCellMass_pos hβ hη hw hw0 hwL ℓ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (w ℓ.castSucc) (w ℓ.succ))
        fun _ hx ↦ by rw [ibgmChordCompPDF_apply, ite_eq_right_iff.mpr fun h ↦ (hx h).elim],
      setIntegral_congr_fun measurableSet_Ioc (fun _ hx ↦ by
        rw [ibgmChordCompPDF_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hx).elim]),
      integral_div, setIntegral_ibgmChordCell_eq_mass β η hw ℓ, div_self hq_pos.ne']
  rw [ibgmChordApproxPDF_def,
    integral_finsetSum Finset.univ fun ℓ _ ↦
      (integrable_of_integral_one (hcomp_int ℓ)).const_mul _]
  simp_rw [integral_const_mul, hcomp_int, mul_one]
  exact sum_ibgmChordPMF_eq_one hL hβ hη hw hw0 hwL

/-- Envelope lower bound $1 \le V_L$ for $\beta > 0$ (L439). -/
theorem one_le_ibgmChordEnvelope {L : ℕ} (hL : 1 ≤ L) {β η : ℝ} (hβ : 0 < β) (hη : 1 < η)
    {w : Fin (L + 1) → ℝ} (hw : StrictMono w) (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1) :
    1 ≤ ibgmChordEnvelope β η w := by
  have hint_g := integrable_of_integral_one
    (integral_ibgmChordApproxPDF_eq_one hL hβ.ne' hη hw hw0 hwL)
  have hmono := integral_mono (integrable_of_integral_one (integral_ibgmLogPDF_eq_one hβ.ne' hη))
    (hint_g.const_mul (ibgmChordEnvelope β η w))
    (ibgmLogPDF_le_envelope_mul_chordApproxPDF hL hβ hη hw hw0 hwL)
  rwa [integral_ibgmLogPDF_eq_one hβ.ne' hη, integral_const_mul,
    integral_ibgmChordApproxPDF_eq_one hL hβ.ne' hη hw hw0 hwL, mul_one] at hmono

/-- **Algorithm $\mathrm{M}^\sharp$-CS** (L441–444): if $\ell \sim p$ and, conditionally on
$\ell = i$, $W \mid (\ell = i) \sim \bar{g}_i$, then $W$ has density $\bar{g}_L$ and $\eta^W$
has law `(ibgmChordApproxMeasure β η w).map (fun x ↦ η ^ x)`. -/
theorem hasLaw_mSharpCS {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ} {ℓ : Ω → Fin L} {W : Ω → ℝ} {β η : ℝ} (hL : 1 ≤ L) (hβ : β ≠ 0) (hη : 1 < η)
    {w : Fin (L + 1) → ℝ} (hw : StrictMono w) (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1)
    (hℓ : HasLaw ℓ (ibgmChordIndexMeasure β η w) P) (hW : Measurable W)
    (hW_cond : ∀ i : Fin L, 0 < ibgmChordPMF β η w i →
      HasLaw W (ibgmChordCompMeasure β η w i) (P[|ℓ ⁻¹' {i}])) :
    HasLaw W (ibgmChordApproxMeasure β η w) P ∧
      HasLaw (fun ω ↦ η ^ (W ω)) ((ibgmChordApproxMeasure β η w).map (fun x ↦ η ^ x)) P := by
  have hp_nn : ∀ i : Fin L, 0 ≤ ibgmChordPMF β η w i := fun i ↦
    div_nonneg (ibgmChordCellMass_pos hβ hη hw hw0 hwL i).le
      (ibgmChordEnvelope_pos hL hβ hη hw hw0 hwL).le
  have hlawW : HasLaw W (ibgmChordApproxMeasure β η w) P := by
    refine ⟨hW.aemeasurable, ?_⟩
    ext s hs
    rw [Measure.map_apply hW hs, ibgmChordApproxMeasure_def, withDensity_apply _ hs]
    have hℓ_null : ∀ i : Fin L, NullMeasurableSet (ℓ ⁻¹' {i}) P := fun i ↦
      hℓ.aemeasurable.nullMeasurable (measurableSet_singleton i)
    have hℓ_prob : ∀ i : Fin L, P (ℓ ⁻¹' {i}) = ENNReal.ofReal (ibgmChordPMF β η w i) := fun i ↦ by
      rw [← Measure.map_apply_of_aemeasurable hℓ.aemeasurable (measurableSet_singleton i),
        hℓ.map_eq, ibgmChordIndexMeasure_def, Measure.sum_apply _ (measurableSet_singleton i),
        tsum_eq_single i (fun j hj ↦ by simp [Measure.dirac_apply' _ (measurableSet_singleton i),
          hj.symm])]
      simp [Measure.dirac_apply' _ (measurableSet_singleton i)]
    have hunion : P (W ⁻¹' s) = ∑ i : Fin L, P (ℓ ⁻¹' {i} ∩ W ⁻¹' s) := by
      have hu : (⋃ i : Fin L, ℓ ⁻¹' {i} ∩ W ⁻¹' s) = W ⁻¹' s := by ext ω; simp
      nth_rw 1 [← hu]
      rw [measure_iUnion₀ (fun i j hij ↦ (disjoint_left.mpr fun ω
            (h1 : ω ∈ ℓ ⁻¹' {i} ∩ W ⁻¹' s) (h2 : ω ∈ ℓ ⁻¹' {j} ∩ W ⁻¹' s) ↦
          hij (h1.1.symm.trans h2.1)).aedisjoint)
        fun i ↦ (hℓ_null i).inter (hW hs).nullMeasurableSet, tsum_fintype]
    have hterm : ∀ i : Fin L, P (ℓ ⁻¹' {i} ∩ W ⁻¹' s) =
        ∫⁻ x in s, ENNReal.ofReal (ibgmChordPMF β η w i * ibgmChordCompPDF β η w i x) := by
      intro i; by_cases hpos : 0 < ibgmChordPMF β η w i
      · have h1 : P (ℓ ⁻¹' {i} ∩ W ⁻¹' s) = P (ℓ ⁻¹' {i}) * (ibgmChordCompMeasure β η w i) s := by
          rw [← (hW_cond i hpos).map_eq, Measure.map_apply hW hs, ProbabilityTheory.cond,
            smul_apply, smul_eq_mul, Measure.restrict_apply₀' (hℓ_null i), inter_comm,
            ← mul_assoc, ENNReal.mul_inv_cancel (by rw [hℓ_prob i]; positivity)
              (measure_ne_top P _),
            one_mul]
        have hm_comp : Measurable fun x ↦ ENNReal.ofReal (ibgmChordCompPDF β η w i x) :=
          ENNReal.measurable_ofReal.comp (measurable_ibgmChordCompPDF β η w i)
        rw [h1, hℓ_prob i, ibgmChordCompMeasure_def, withDensity_apply _ hs,
          ← lintegral_const_mul _ hm_comp]
        refine setLIntegral_congr_fun hs fun x _ ↦ ?_
        rw [ENNReal.ofReal_mul (hp_nn i)]
      · have hzero : ibgmChordPMF β η w i = 0 := le_antisymm (not_lt.mp hpos) (hp_nn i)
        rw [measure_mono_null inter_subset_left (by rw [hℓ_prob i, hzero, ENNReal.ofReal_zero]),
          hzero]
        simp
    have hm_prod : ∀ i ∈ (Finset.univ : Finset (Fin L)),
        Measurable fun x ↦ ENNReal.ofReal (ibgmChordPMF β η w i * ibgmChordCompPDF β η w i x) :=
      fun i _ ↦ ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_ibgmChordCompPDF β η w i))
    rw [hunion]; simp_rw [hterm]
    rw [← lintegral_finset_sum_meas Finset.univ _ hm_prod s]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    rw [ibgmChordApproxPDF_apply, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (hp_nn i) (ibgmChordCompPDF_nonneg hβ hη hw hw0 hwL i x)]
  exact ⟨hlawW, (hasLaw_map (measurable_const.pow measurable_id).aemeasurable).fun_comp hlawW⟩

/-- Acceptance ratio $\varphi_{\mathrm{CS}}(x) = f_W(x) / (V_L \bar{g}_L(x))$ on $(0, 1]$ for
exact rejection sampling with the convex-majorant proposal $\bar{g}_L$ (L439). -/
def ibgmChordAcceptRatio {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (x : ℝ) : ℝ :=
  if x ∈ Ioc 0 1 then
    ibgmLogPDF β η x / (ibgmChordEnvelope β η w * ibgmChordApproxPDF β η w x)
  else 0

theorem ibgmChordAcceptRatio_def {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) :
    ibgmChordAcceptRatio β η w = fun x ↦
      if x ∈ Ioc 0 1 then
        ibgmLogPDF β η x / (ibgmChordEnvelope β η w * ibgmChordApproxPDF β η w x)
      else 0 := by rfl

@[simp, grind =]
theorem ibgmChordAcceptRatio_apply {L : ℕ} (β η : ℝ) (w : Fin (L + 1) → ℝ) (x : ℝ) :
    ibgmChordAcceptRatio β η w x =
      if x ∈ Ioc 0 1 then
        ibgmLogPDF β η x / (ibgmChordEnvelope β η w * ibgmChordApproxPDF β η w x)
      else 0 := by rfl

/-- Exactness of Algorithm $\mathrm{M}^\sharp$-CS combined with rejection sampling (L439): for
$\beta > 0$, $\eta > 1$, if $W \sim \bar{g}_L$ and $U \sim U(0, 1)$ are independent, then
conditional on $U \le \varphi_{\mathrm{CS}}(W)$, $W \sim f_W$ and $\eta^W \sim
m^\sharp_{\beta,1,p,\eta}$. -/
theorem hasLaw_mSharpCS_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W U : Ω → ℝ}
    {L : ℕ} (hL : 1 ≤ L) {β p η : ℝ} (hβ : 0 < β) (hp : 0 < p) (hη : 1 < η)
    {w : Fin (L + 1) → ℝ} (hw : StrictMono w) (hw0 : w 0 = 0) (hwL : w (Fin.last L) = 1)
    (hWU : IndepFun W U P) (hW : HasLaw W (ibgmChordApproxMeasure β η w) P)
    (hU : HasLaw U (TauCeti.Probability.uniformMeasure 0 1) P) :
    HasLaw W (ibgmLogMeasure β η) (P[|{ω | U ω ≤ ibgmChordAcceptRatio β η w (W ω)}]) ∧
      HasLaw (fun ω ↦ η ^ (W ω)) (ibgmMixMeasure β 1 p η)
        (P[|{ω | U ω ≤ ibgmChordAcceptRatio β η w (W ω)}]) := by
  have hV_pos := ibgmChordEnvelope_pos hL hβ.ne' hη hw hw0 hwL
  have happrox_prob : IsProbabilityMeasure (ibgmChordApproxMeasure β η w) := by
    refine ⟨?_⟩
    rw [ibgmChordApproxMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_of_integral_one (integral_ibgmChordApproxPDF_eq_one hL hβ.ne' hη hw hw0 hwL))
        (ae_of_all _ (ibgmChordApproxPDF_nonneg hL hβ.ne' hη hw hw0 hwL)),
      integral_ibgmChordApproxPDF_eq_one hL hβ.ne' hη hw hw0 hwL, ENNReal.ofReal_one]
  have hφ_meas : Measurable (ibgmChordAcceptRatio β η w) := by
    have heq : ibgmChordAcceptRatio β η w = (Ioc 0 1).indicator fun x ↦
        ibgmLogPDF β η x / (ibgmChordEnvelope β η w * ibgmChordApproxPDF β η w x) := by
      ext x; simp [indicator, mem_Ioc, ibgmChordAcceptRatio_apply]
    rw [heq]
    exact ((measurable_ibgmLogPDF β η).div
      (measurable_const.mul (measurable_ibgmChordApproxPDF β η w))).indicator measurableSet_Ioc
  have hfac : ∀ x, ibgmLogPDF β η x =
      ibgmChordEnvelope β η w * ibgmChordApproxPDF β η w x * ibgmChordAcceptRatio β η w x := by
    intro x; by_cases hx : x ∈ Ioc 0 1
    · have hden := (ibgmLogPDF_pos_of_mem_Ioc hβ.ne' hη hx).trans_le
        (ibgmLogPDF_le_envelope_mul_chordApproxPDF hL hβ hη hw hw0 hwL x)
      rw [ibgmChordAcceptRatio_apply, ite_eq_left_iff.mpr fun hn ↦ (hn hx).elim,
        mul_div_cancel₀ _ hden.ne']
    · rw [ibgmLogPDF_eq_zero_of_notMem_Ioc hx, ibgmChordAcceptRatio_apply,
        ite_eq_right_iff.mpr fun h ↦ (hx h).elim, mul_zero]
  have hφ_bd : ∀ x, 0 ≤ ibgmChordAcceptRatio β η w x ∧ ibgmChordAcceptRatio β η w x ≤ 1 := by
    intro x; rw [ibgmChordAcceptRatio_apply]; split_ifs with hx
    · have hf := ibgmLogPDF_pos_of_mem_Ioc hβ.ne' hη hx
      have hbd := ibgmLogPDF_le_envelope_mul_chordApproxPDF hL hβ hη hw hw0 hwL x
      exact ⟨div_nonneg hf.le (hf.trans_le hbd).le, (div_le_one (hf.trans_le hbd)).mpr hbd⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hcondW := rejection_hasLaw_cond hV_pos (measurable_ibgmLogPDF β η)
    (ibgmLogMeasure_def β η ▸ isProbabilityMeasure_ibgmLogMeasure hβ.ne' hη)
    (measurable_ibgmChordApproxPDF β η w) (ibgmChordApproxPDF_nonneg hL hβ.ne' hη hw hw0 hwL)
    (ibgmChordApproxMeasure_def β η w ▸ happrox_prob) hφ_meas (ae_of_all _ hφ_bd) hfac
    hWU (by rwa [← ibgmChordApproxMeasure_def]) hU
  rw [← ibgmLogMeasure_def] at hcondW
  exact ⟨hcondW, hasLaw_rpow_of_ibgmLogMeasure hβ.ne' hp hη hcondW⟩

/-- Uniform partition grid $w_\ell = \ell / L$ on $[0, 1]$ for $L \ge 1$ (L439). -/
def ibgmUniformGrid (L : ℕ) (i : Fin (L + 1)) : ℝ :=
  (i : ℝ) / (L : ℝ)

theorem ibgmUniformGrid_def (L : ℕ) :
    ibgmUniformGrid L = fun i : Fin (L + 1) ↦ (i : ℝ) / (L : ℝ) := by rfl

private theorem strictMono_ibgmUniformGrid {L : ℕ} (hL : 1 ≤ L) :
    StrictMono (ibgmUniformGrid L) := fun _ _ hij ↦
  div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hL)

private theorem ibgmUniformGrid_zero (L : ℕ) : ibgmUniformGrid L 0 = 0 := by simp [ibgmUniformGrid]

private theorem ibgmUniformGrid_last {L : ℕ} (hL : 1 ≤ L) :
    ibgmUniformGrid L (Fin.last L) = 1 := by
  have hL_ne : (L : ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  simp only [ibgmUniformGrid, Fin.val_last, div_self hL_ne]

private theorem ibgmLogPDF_eqOn_uniform_cell {L k : ℕ} (hk : k < L) {β η : ℝ}
    (hβ : β ≠ 0) (hη : 1 < η) :
    EqOn (ibgmLogPDF β η)
      (fun x ↦ (β * Real.log η / (η ^ β - β * Real.log η - 1)) * (η ^ (β * x) - 1))
      (uIcc ((k : ℝ) / (L : ℝ)) (((k + 1 : ℕ) : ℝ) / (L : ℝ))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle_ab : (k : ℝ) / (L : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (L : ℝ) := by gcongr; norm_num
  intro x hx; rw [uIcc_of_le hle_ab] at hx
  exact ibgmLogPDF_of_mem_Icc hβ hη
    ⟨(div_nonneg (Nat.cast_nonneg k) hL_pos.le).trans hx.1,
     hx.2.trans ((div_le_one hL_pos).mpr (Nat.cast_le.mpr (by omega)))⟩

private theorem ibgmChordEnvelope_uniform_le {L : ℕ} (hL : 1 ≤ L) {β η : ℝ}
    (hβ : β ≠ 0) (hη : 1 < η) :
    ibgmChordEnvelope β η (ibgmUniformGrid L) ≤
      1 + (ibgmLogPDF β η 1 - ibgmLogPDF β η 0) / (2 * (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmono := monotoneOn_ibgmLogPDF hβ hη
  have hstep : ∀ ℓ : Fin L,
      ibgmUniformGrid L ℓ.succ - ibgmUniformGrid L ℓ.castSucc = 1 / (L : ℝ) := fun ℓ ↦ by
    simp only [ibgmUniformGrid, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
  have hV_eq : ibgmChordEnvelope β η (ibgmUniformGrid L) =
      (∑ k ∈ Finset.range L, ibgmLogPDF β η ((k : ℝ) / (L : ℝ))) / (L : ℝ) +
        (ibgmLogPDF β η 1 - ibgmLogPDF β η 0) / (2 * (L : ℝ)) := by
    rw [ibgmChordEnvelope_def]; simp_rw [ibgmChordCellMass_def, hstep]
    rw [← Finset.sum_mul]
    simp only [ibgmUniformGrid, Fin.val_succ, Fin.val_castSucc]
    rw [Fin.sum_univ_eq_sum_range fun k : ℕ ↦
      (ibgmLogPDF β η (((k + 1 : ℕ) : ℝ) / (L : ℝ)) + ibgmLogPDF β η ((k : ℝ) / (L : ℝ))) / 2]
    have hdiff : ∑ k ∈ Finset.range L,
        (ibgmLogPDF β η (((k + 1 : ℕ) : ℝ) / (L : ℝ)) - ibgmLogPDF β η ((k : ℝ) / (L : ℝ))) =
        ibgmLogPDF β η 1 - ibgmLogPDF β η 0 := by
      rw [Finset.sum_range_sub (fun k : ℕ ↦ ibgmLogPDF β η ((k : ℝ) / (L : ℝ)))]
      simp [div_self hL_pos.ne']
    have htele : ∑ k ∈ Finset.range L,
        (ibgmLogPDF β η (((k + 1 : ℕ) : ℝ) / (L : ℝ)) + ibgmLogPDF β η ((k : ℝ) / (L : ℝ))) / 2 =
        (∑ k ∈ Finset.range L, ibgmLogPDF β η ((k : ℝ) / (L : ℝ))) +
          (ibgmLogPDF β η 1 - ibgmLogPDF β η 0) / 2 := by
      calc ∑ k ∈ Finset.range L,
            (ibgmLogPDF β η (((k + 1 : ℕ) : ℝ) / (L : ℝ)) +
              ibgmLogPDF β η ((k : ℝ) / (L : ℝ))) / 2
          = ∑ k ∈ Finset.range L,
              (ibgmLogPDF β η ((k : ℝ) / (L : ℝ)) +
                (ibgmLogPDF β η (((k + 1 : ℕ) : ℝ) / (L : ℝ)) -
                  ibgmLogPDF β η ((k : ℝ) / (L : ℝ))) / 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ k ∈ Finset.range L, ibgmLogPDF β η ((k : ℝ) / (L : ℝ))) +
              (∑ k ∈ Finset.range L,
                (ibgmLogPDF β η (((k + 1 : ℕ) : ℝ) / (L : ℝ)) -
                  ibgmLogPDF β η ((k : ℝ) / (L : ℝ)))) / 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_div]
        _ = _ := by rw [hdiff]
    rw [htele]; ring
  have hriemann : (∑ k ∈ Finset.range L, ibgmLogPDF β η ((k : ℝ) / (L : ℝ))) / (L : ℝ) ≤ 1 := by
    rw [← integral_ibgmLogPDF_eq_one hβ hη,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc 0 1)
        fun _ hx ↦ ibgmLogPDF_eq_zero_of_notMem_Ioc hx,
      ← intervalIntegral.integral_of_le zero_le_one]
    have h0 : ((0 : ℕ) : ℝ) / (L : ℝ) = 0 := by simp
    have hL1 : ((L : ℕ) : ℝ) / (L : ℝ) = 1 := div_self hL_pos.ne'
    have hsplit : ∫ x in ((0 : ℕ) : ℝ) / (L : ℝ)..((L : ℕ) : ℝ) / (L : ℝ), ibgmLogPDF β η x =
        ∑ k ∈ Finset.range L,
          ∫ x in ((k : ℝ) / (L : ℝ))..(((k + 1 : ℕ) : ℝ) / (L : ℝ)), ibgmLogPDF β η x :=
      (intervalIntegral.sum_integral_adjacent_intervals
        (f := ibgmLogPDF β η) (a := fun k : ℕ ↦ (k : ℝ) / (L : ℝ)) fun k hk ↦
        (ContinuousOn.intervalIntegrable (by fun_prop)).congr
          ((ibgmLogPDF_eqOn_uniform_cell hk hβ hη).symm.mono
            uIoc_subset_uIcc)).symm
    rw [← h0, ← hL1, hsplit, div_eq_inv_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hle_ab : (k : ℝ) / (L : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (L : ℝ) := by gcongr; norm_num
    have hlen : ((k + 1 : ℕ) : ℝ) / (L : ℝ) - (k : ℝ) / (L : ℝ) = 1 / (L : ℝ) := by push_cast; ring
    have hlower : (L : ℝ)⁻¹ * ibgmLogPDF β η ((k : ℝ) / (L : ℝ)) =
        ∫ _ in ((k : ℝ) / (L : ℝ))..(((k + 1 : ℕ) : ℝ) / (L : ℝ)),
          ibgmLogPDF β η ((k : ℝ) / (L : ℝ)) := by
      rw [intervalIntegral.integral_const, hlen, smul_eq_mul]; ring
    rw [hlower]
    refine intervalIntegral.integral_mono_on hle_ab intervalIntegrable_const
      ((ContinuousOn.intervalIntegrable (by fun_prop)).congr
        ((ibgmLogPDF_eqOn_uniform_cell hk hβ hη).symm.mono uIoc_subset_uIcc))
      fun x hx ↦ hmono ⟨div_nonneg (Nat.cast_nonneg k) hL_pos.le,
        (div_le_one hL_pos).mpr (Nat.cast_le.mpr (by omega))⟩
        ⟨(div_nonneg (Nat.cast_nonneg k) hL_pos.le).trans hx.1,
          hx.2.trans ((div_le_one hL_pos).mpr (Nat.cast_le.mpr (by omega)))⟩ hx.1
  linarith

/-- Uniform-grid convergence $V_L \to 1$ as $L \to \infty$ for $\beta > 0$ (L439). -/
theorem tendsto_ibgmChordEnvelope_one {β η : ℝ} (hβ : 0 < β) (hη : 1 < η) :
    Tendsto (fun L : ℕ ↦ ibgmChordEnvelope β η (ibgmUniformGrid L)) atTop (𝓝 1) := by
  have hlim : Tendsto (fun L : ℕ ↦ 1 + (ibgmLogPDF β η 1 - ibgmLogPDF β η 0) / (2 * (L : ℝ)))
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (by filter_upwards [eventually_ge_atTop 1] with L hL
        exact one_le_ibgmChordEnvelope hL hβ hη (strictMono_ibgmUniformGrid hL)
          (ibgmUniformGrid_zero L) (ibgmUniformGrid_last hL))
    (by filter_upwards [eventually_ge_atTop 1] with L hL
        exact ibgmChordEnvelope_uniform_le hL hβ.ne' hη)

/-- Uniform-grid $L^1$ approximation error convergence
$\int_0^1 |\bar{g}_L(w) - f_W(w)|\,dw \to 0$ as $L \to \infty$ for $\beta > 0$ (L439). -/
theorem tendsto_ibgmChordApprox_L1 {β η : ℝ} (hβ : 0 < β) (hη : 1 < η) :
    Tendsto (fun L : ℕ ↦
        ∫ x in Ioc (0 : ℝ) 1, |ibgmChordApproxPDF β η (ibgmUniformGrid L) x - ibgmLogPDF β η x|)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun L : ℕ ↦ 2 * (ibgmChordEnvelope β η (ibgmUniformGrid L) - 1))
      atTop (𝓝 0) := by
    simpa using ((tendsto_ibgmChordEnvelope_one hβ hη).sub_const 1).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (by filter_upwards with _; exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  set w := ibgmUniformGrid L
  have hw := strictMono_ibgmUniformGrid hL
  have hw0 := ibgmUniformGrid_zero L
  have hwL := ibgmUniformGrid_last hL
  have hV_ge := one_le_ibgmChordEnvelope hL hβ hη hw hw0 hwL
  have hg_nn := ibgmChordApproxPDF_nonneg hL hβ.ne' hη hw hw0 hwL
  have hg_int :=
    integrable_of_integral_one (integral_ibgmChordApproxPDF_eq_one hL hβ.ne' hη hw hw0 hwL)
  have hf_int := integrable_of_integral_one (integral_ibgmLogPDF_eq_one hβ.ne' hη)
  have hpt : ∀ x, |ibgmChordApproxPDF β η w x - ibgmLogPDF β η x| ≤
      (2 * ibgmChordEnvelope β η w - 1) * ibgmChordApproxPDF β η w x - ibgmLogPDF β η x :=
        fun x ↦ by
    have hbd := ibgmLogPDF_le_envelope_mul_chordApproxPDF hL hβ hη hw hw0 hwL x
    exact abs_le.mpr ⟨by linarith, by nlinarith [hg_nn x]⟩
  calc ∫ x in Ioc (0 : ℝ) 1, |ibgmChordApproxPDF β η w x - ibgmLogPDF β η x|
      ≤ ∫ x in Ioc (0 : ℝ) 1,
          ((2 * ibgmChordEnvelope β η w - 1) * ibgmChordApproxPDF β η w x - ibgmLogPDF β η x) :=
        setIntegral_mono_on (hg_int.sub hf_int).norm.integrableOn
          ((hg_int.const_mul _).sub hf_int).integrableOn measurableSet_Ioc fun x _ ↦ hpt x
    _ ≤ ∫ x, ((2 * ibgmChordEnvelope β η w - 1) * ibgmChordApproxPDF β η w x - ibgmLogPDF β η x) :=
        setIntegral_le_integral ((hg_int.const_mul _).sub hf_int)
          (ae_of_all _ fun x ↦ (abs_nonneg _).trans (hpt x))
    _ = 2 * (ibgmChordEnvelope β η w - 1) := by
        rw [integral_sub (hg_int.const_mul _) hf_int, integral_const_mul,
          integral_ibgmChordApproxPDF_eq_one hL hβ.ne' hη hw hw0 hwL,
          integral_ibgmLogPDF_eq_one hβ.ne' hη]; ring

end Papers.arxiv_2203_00635
