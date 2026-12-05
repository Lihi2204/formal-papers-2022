module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.LevyCiesielski
public import Papers.arxiv_2209_02628.Counterexample
public import Papers.arxiv_2209_02628.FokkerPlanck
public import Papers.arxiv_2209_02628.GaussianKernel

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Joint Non-Vacuity Witnesses for the Fokker-Planck SDE Theorems

Unconditional joint non-vacuity witnesses for `lemma_fp_ito_integral_eq`,
`lemma_fp_ito_weak_form`, `lemma_fp_density_weak_form`, `lemma_fp_strong_pde`, and
`lemma_fp_strong_pde_fokkerPlanckOperator` on the canonical 1D shifted Brownian diffusion
$dX_t = \sqrt{2}\,dW_t$ starting at $X_0 \sim \mathcal{N}(0, 1)$ over
`(ℕ → C(unitInterval, ℝ), levyCiesielskiStdMeasure)`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_02628.lemma_fp_ito_integral_eq_nonvacuity`: unconditional joint witness for
  `lemma_fp_ito_integral_eq` and `lemma_fp_ito_weak_form` at $t = 1$ with
  $\psi = \mathrm{gaussianSchwartz}\,0\,1$ and $\sigma = \mathrm{ceSigma} \neq 0$.
- `Papers.arxiv_2209_02628.lemma_fp_strong_pde_nonvacuity`: unconditional joint witness for
  `lemma_fp_density_weak_form`, `lemma_fp_strong_pde`, and
  `lemma_fp_strong_pde_fokkerPlanckOperator` on the same shifted Brownian SDE for all
  $\mathbf{x}_0 \in \mathbb{R}^1$ at $t = 1$.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Filter Set
open scoped BigOperators NNReal ENNReal Matrix Topology

/-! ### 1. Canonical Shifted 1D Brownian SDE Witness Setup -/

private abbrev witnessOmega : Type := ℕ → C(unitInterval, ℝ)

private noncomputable def witnessBaseFilt :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace witnessOmega) :=
  Filtration.natural gluedWienerProcess
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)

private noncomputable def witnessFilt :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace witnessOmega) :=
  witnessBaseFilt.comp (monotone_id.const_add (1 / 2 : ℝ≥0))

private noncomputable def witnessW : Fin 1 → ℝ≥0 → witnessOmega → ℝ :=
  fun _ t ω ↦ gluedWienerProcess (1 / 2 + t) ω - gluedWienerProcess (1 / 2) ω

private noncomputable def witnessX : Fin 1 → ℝ≥0 → witnessOmega → ℝ :=
  fun _ t ω ↦ Real.sqrt 2 * gluedWienerProcess (1 / 2 + t) ω

private noncomputable def witnessPsi : SchwartzMap (Fin 1 → ℝ) ℝ :=
  gaussianSchwartz (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)

private lemma witnessBase_isFilteredPreBrownianReal :
    IsFilteredPreBrownianReal witnessBaseFilt gluedWienerProcess levyCiesielskiStdMeasure :=
  isPreBrownianReal_gluedWienerProcess_levyCiesielski.isFilteredPreBrownianReal_natural
    (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)

private lemma witnessW_isFilteredPreBrownianReal :
    ∀ k : Fin 1, IsFilteredPreBrownianReal witnessFilt (witnessW k) levyCiesielskiStdMeasure :=
  fun _ ↦ witnessBase_isFilteredPreBrownianReal.shift (1 / 2)

private lemma witnessW_indep :
    ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      iIndepFun (fun k ω ↦ witnessW k t ω - witnessW k s ω) levyCiesielskiStdMeasure ∧
      Indep (MeasurableSpace.comap (fun ω k ↦ witnessW k t ω - witnessW k s ω) inferInstance)
        (witnessFilt s) levyCiesielskiStdMeasure := by
  intro s t hst
  have : IsProbabilityMeasure levyCiesielskiStdMeasure :=
    isProbabilityMeasure_levyCiesielskiStdMeasure
  refine ⟨(iIndepFun_iff _ _ _).mpr fun S f _ ↦ ?_, ?_⟩
  · by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨h0, fun i _ ↦ Subsingleton.elim i 0⟩
      simp [hS]
    · have hS : S = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ h0 (Subsingleton.elim i 0 ▸ hi)
      simp [hS]
  · refine indep_of_indep_of_le_left ((witnessW_isFilteredPreBrownianReal 0).indep_sub hst) ?_
    let m₀ : MeasurableSpace witnessOmega :=
      MeasurableSpace.comap (witnessW 0 t - witnessW 0 s) inferInstance
    change MeasurableSpace.comap (fun ω k ↦ witnessW k t ω - witnessW k s ω) inferInstance ≤ m₀
    refine (@measurable_pi_iff witnessOmega (Fin 1) (fun _ ↦ ℝ) m₀ _ _ |>.mpr
      fun k ↦ ?_).comap_le
    rw [Subsingleton.elim k 0]; exact comap_measurable (witnessW 0 t - witnessW 0 s)

private lemma witnessX_adapted : ∀ i : Fin 1, Adapted witnessFilt (witnessX i) := fun _ t ↦ by
  rw [witnessFilt, Filtration.comp_apply]
  exact (witnessBase_isFilteredPreBrownianReal.adapted (1 / 2 + t)).const_mul (Real.sqrt 2)

private lemma witnessX_continuous :
    ∀ i : Fin 1, ∀ᵐ ω ∂levyCiesielskiStdMeasure, Continuous (fun t : ℝ≥0 ↦ witnessX i t ω) :=
  fun _ ↦ Filter.Eventually.of_forall fun ω ↦
    continuous_const.mul
      ((continuous_gluedWienerProcess ω).comp (continuous_const.add continuous_id))

private lemma witnessMu_memLp :
    ∀ u : ℝ≥0, ∀ i : Fin 1,
      MemLp (Function.uncurry fun (s : ℝ) (ω : witnessOmega) ↦
        ceMu (fun r ↦ witnessX r s.toNNReal ω) s i) 2
        ((volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ))).prod levyCiesielskiStdMeasure) := by
  intro u i
  have hzero : (Function.uncurry fun (s : ℝ) (ω : witnessOmega) ↦
      ceMu (fun r ↦ witnessX r s.toNNReal ω) s i) = 0 := by ext ⟨s, ω⟩; exact ceMu_apply _ _ _
  rw [hzero]; exact MemLp.zero

private lemma witnessSigma_brownianIntegrable :
    ∀ i k : Fin 1, BrownianIntegrable witnessFilt levyCiesielskiStdMeasure
      (fun s ω ↦ ceSigma (fun r ↦ witnessX r s ω) (s : ℝ) i k) := fun i k ↦ by
  have : IsProbabilityMeasure levyCiesielskiStdMeasure :=
    isProbabilityMeasure_levyCiesielskiStdMeasure
  have hEq : (fun (s : ℝ≥0) (ω : witnessOmega) ↦ ceSigma (fun r ↦ witnessX r s ω) (s : ℝ) i k) =
      fun _ _ ↦ Real.sqrt 2 := by ext s ω; exact ceSigma_apply _ _ _ _
  rw [hEq]; exact brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩

private lemma witnessX_sde :
    ∀ u : ℝ≥0, ∀ i : Fin 1, ∀ᵐ ω ∂levyCiesielskiStdMeasure,
      witnessX i u ω - witnessX i 0 ω =
        (∫ s in (0 : ℝ)..(u : ℝ), ceMu (fun r ↦ witnessX r s.toNNReal ω) s i) +
        ∑ k : Fin 1,
          ((witnessW_isFilteredPreBrownianReal k).l2Integral u
            (itoIntegrandLp (witnessSigma_brownianIntegrable i k) u)) ω := by
  intro u i
  have : IsProbabilityMeasure levyCiesielskiStdMeasure :=
    isProbabilityMeasure_levyCiesielskiStdMeasure
  have hito : itoIntegrandLp (witnessSigma_brownianIntegrable i 0) u =
      Lp.const 2 (witnessFilt.predictableMeasure levyCiesielskiStdMeasure u) (Real.sqrt 2) := by
    apply Lp.ext
    filter_upwards [coeFn_itoIntegrandLp (witnessSigma_brownianIntegrable i 0) u,
      Lp.coeFn_const 2 (witnessFilt.predictableMeasure levyCiesielskiStdMeasure u)
        (Real.sqrt 2)] with p h1 h2
    rw [h1, h2]; exact ceSigma_apply _ _ _ _
  filter_upwards [(witnessW_isFilteredPreBrownianReal 0).coeFn_l2Integral_const u (Real.sqrt 2)]
    with ω hω
  simp_rw [ceMu_apply]
  rw [intervalIntegral.integral_zero, zero_add, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hito, hω]
  simp [witnessX, witnessW, mul_sub]

private lemma witnessX_law :
    ∀ s : ℝ≥0,
      Measure.map (fun ω i ↦ witnessX i s ω) levyCiesielskiStdMeasure =
        volume.withDensity fun x ↦ ENNReal.ofReal (ceDensity x (s : ℝ)) := by
  intro s
  have h0 : HasLaw (gluedWienerProcess (1 / 2 + s)) (gaussianReal 0 (1 / 2 + s))
      levyCiesielskiStdMeasure :=
    isPreBrownianReal_gluedWienerProcess_levyCiesielski.hasLaw_eval (1 / 2 + s)
  let c : ℝ≥0 := ⟨(Real.sqrt 2) ^ 2, sq_nonneg (Real.sqrt 2)⟩
  let v : ℝ≥0 := Real.toNNReal (1 + 2 * (s : ℝ))
  have hv_eq : c * ((1 / 2 : ℝ≥0) + s) = v := by
    ext
    have hc : (c : ℝ) = 2 := by change (Real.sqrt 2) ^ 2 = 2; exact Real.sq_sqrt (by norm_num)
    rw [NNReal.coe_mul, hc, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    dsimp [v]; rw [max_eq_left (by positivity)]; ring
  have hmul : HasLaw (fun ω ↦ Real.sqrt 2 * gluedWienerProcess (1 / 2 + s) ω)
      (gaussianReal (Real.sqrt 2 * 0) (c * ((1 / 2 : ℝ≥0) + s))) levyCiesielskiStdMeasure :=
    gaussianReal_const_mul h0 (Real.sqrt 2)
  rw [hv_eq] at hmul
  have hv_ne : v ≠ 0 := by
    intro h; have hc : (v : ℝ) = 0 := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ (by positivity)] at hc; linarith [s.coe_nonneg]
  have hlaw_real :
      levyCiesielskiStdMeasure.map (fun ω ↦ witnessX 0 s ω) =
        volume.withDensity (gaussianPDF 0 v) := by
    have hmap : levyCiesielskiStdMeasure.map (fun ω ↦ witnessX 0 s ω) = gaussianReal 0 v := by
      simpa only [witnessX, mul_zero] using hmul.map_eq
    rwa [gaussianReal_of_var_ne_zero 0 hv_ne] at hmap
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have hcomp : (fun ω (i : Fin 1) ↦ witnessX i s ω) = e.symm ∘ fun ω ↦ witnessX 0 s ω := rfl
  have hmeas_real : Measurable (fun ω ↦ witnessX 0 s ω) :=
    (witnessX_adapted 0 s).mono (witnessFilt.le s) le_rfl
  rw [hcomp, ← Measure.map_map e.symm.measurable hmeas_real, hlaw_real,
    MeasurableEquiv.map_withDensity, ((volume_preserving_funUnique (Fin 1) ℝ).symm).map_eq]
  congr 1; ext x; rw [gaussianPDF_def, ceDensity_apply]; rfl

private lemma witness_generatorAction_eq (x : Fin 1 → ℝ) (s : ℝ) :
    generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi x s =
      coordPartial 0 (coordPartial 0 (witnessPsi : (Fin 1 → ℝ) → ℝ)) x := by
  simp [generatorAction_apply, Finset.univ_unique, ceMu_apply, diffusionOfSigma_apply,
    ceSigma_apply]

private lemma witness_measurable_X (s : ℝ≥0) :
    Measurable (fun ω (i : Fin 1) ↦ witnessX i s ω) :=
  measurable_pi_iff.mpr fun i ↦ (witnessX_adapted i s).mono (witnessFilt.le s) le_rfl

private lemma witness_ito_continuousOn :
    ContinuousOn
      (fun s : ℝ ↦ ∫ ω, generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi
        (fun r ↦ witnessX r s.toNNReal ω) s ∂levyCiesielskiStdMeasure)
      (Set.Ici 0) := by
  have : IsProbabilityMeasure levyCiesielskiStdMeasure :=
    isProbabilityMeasure_levyCiesielskiStdMeasure
  obtain ⟨hψ, _, _, hψ2_bdd, _⟩ := c2_bounded_uc_of_schwartz witnessPsi
  obtain ⟨C₂, hC₂⟩ := hψ2_bdd 0 0
  let g : (Fin 1 → ℝ) → ℝ := coordPartial 0 (coordPartial 0 (witnessPsi : (Fin 1 → ℝ) → ℝ))
  have hg_cont : Continuous g :=
    (contDiff_coordPartial_of_le (m := 0) 0
      (contDiff_coordPartial_of_le (m := 1) 0 hψ (by norm_num)) (by simp)).continuous
  have hEq : (fun s : ℝ ↦ ∫ ω, generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi
      (fun r ↦ witnessX r s.toNNReal ω) s ∂levyCiesielskiStdMeasure) =
      fun s : ℝ ↦ ∫ ω, g (fun r ↦ witnessX r s.toNNReal ω) ∂levyCiesielskiStdMeasure := by
    ext s; exact integral_congr_ae (ae_of_all _ fun ω ↦ witness_generatorAction_eq _ s)
  rw [hEq]
  refine continuousOn_of_dominated (μ := levyCiesielskiStdMeasure) (bound := fun _ ↦ C₂) ?_ ?_
    (integrable_const C₂) ?_
  · intro s _
    exact (hg_cont.measurable.comp (witness_measurable_X s.toNNReal)).aestronglyMeasurable
  · intro s _
    refine ae_of_all _ fun ω ↦ ?_
    simpa only [Real.norm_eq_abs] using hC₂ (fun r ↦ witnessX r s.toNNReal ω)
  · refine ae_of_all _ fun ω ↦ (hg_cont.continuousOn.comp ?_ (fun _ _ ↦ Set.mem_univ _))
    refine continuousOn_pi.mpr fun _ ↦ ?_
    exact (continuous_const.mul
      (((continuous_gluedWienerProcess ω).comp (continuous_const.add continuous_id)).comp
        continuous_real_toNNReal)).continuousOn

private lemma witness_density_continuousOn :
    ContinuousOn
      (fun s : ℝ ↦ ∫ x : Fin 1 → ℝ,
        ceDensity x s * generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi x s)
      (Set.Ici 0) := by
  refine witness_ito_continuousOn.congr fun s (hs : 0 ≤ s) ↦ ?_
  let s' : ℝ≥0 := s.toNNReal
  have hs'_coe : (s' : ℝ) = s := Real.coe_toNNReal s hs
  have hψ := (c2_bounded_uc_of_schwartz witnessPsi).1
  have hg_cont : Continuous (fun x : Fin 1 → ℝ ↦
      generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi x s) := by
    have hEq : (fun x : Fin 1 → ℝ ↦
        generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi x s) =
        coordPartial 0 (coordPartial 0 (witnessPsi : (Fin 1 → ℝ) → ℝ)) :=
      funext fun x ↦ witness_generatorAction_eq x s
    rw [hEq]
    exact (contDiff_coordPartial_of_le (m := 0) 0
      (contDiff_coordPartial_of_le (m := 1) 0 hψ (by norm_num)) (by simp)).continuous
  have hmeas_X : AEMeasurable (fun ω i ↦ witnessX i s' ω) levyCiesielskiStdMeasure :=
    (witness_measurable_X s').aemeasurable
  have hp_meas : Measurable (fun x : Fin 1 → ℝ ↦ ceDensity x s) := by
    simp_rw [ceDensity_apply]
    exact (measurable_gaussianPDFReal 0 (Real.toNNReal (1 + 2 * s))).comp (measurable_pi_apply 0)
  symm
  calc
    (∫ ω, generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi
        (fun r ↦ witnessX r s' ω) s ∂levyCiesielskiStdMeasure)
      = ∫ x : Fin 1 → ℝ,
          generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi x s
          ∂(Measure.map (fun ω i ↦ witnessX i s' ω) levyCiesielskiStdMeasure) :=
          (integral_map hmeas_X hg_cont.aestronglyMeasurable).symm
    _ = ∫ x : Fin 1 → ℝ,
          generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi x s
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ceDensity x s)) := by
          rw [witnessX_law s', hs'_coe]
    _ = ∫ x : Fin 1 → ℝ,
          ceDensity x s * generatorAction ceMu (diffusionOfSigma ceSigma) witnessPsi x s := by
          rw [← densityExpectation_apply,
            weak_form_expectation_eq ceDensity _ s hp_meas
              (fun x ↦ (ceDensity_integral_eq_one hs).1 x)]

/-! ### 2. Smoothness of `ceDensity` for the Strong PDE Hypotheses -/

private noncomputable def ceRaw (z s : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (1 + 2 * s)))⁻¹ * Real.exp (-z ^ 2 / (2 * (1 + 2 * s)))

private noncomputable def ceDt1 (z s : ℝ) : ℝ :=
  (z ^ 2 / (1 + 2 * s) ^ 2 - (1 + 2 * s)⁻¹) * ceRaw z s

private lemma ceDensity_eq_ceRaw {x : Fin 1 → ℝ} {s : ℝ} (hs : -1 / 2 < s) :
    ceDensity x s = ceRaw (x 0) s := by
  rw [ceDensity_apply, gaussianPDFReal_def, ceRaw, Real.coe_toNNReal _ (by linarith)]
  simp only [sub_zero]

private lemma hasDerivAt_ceRaw (z : ℝ) {s : ℝ} (hs : -1 / 2 < s) :
    HasDerivAt (ceRaw z) (ceDt1 z s) s := by
  have hv : 0 < 1 + 2 * s := by linarith
  have hh : 0 < 2 * Real.pi * (1 + 2 * s) := by positivity
  have hsq_pos : 0 < Real.sqrt (2 * Real.pi * (1 + 2 * s)) := Real.sqrt_pos.mpr hh
  have hv_d : HasDerivAt (fun u : ℝ ↦ 1 + 2 * u) 2 s :=
    (((hasDerivAt_id s).const_mul 2).const_add 1).congr_deriv (by ring)
  have hsq_d : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * Real.pi * (1 + 2 * u)))
      (1 / (2 * Real.sqrt (2 * Real.pi * (1 + 2 * s))) * (4 * Real.pi)) s :=
    ((Real.hasDerivAt_sqrt hh.ne').comp s (hv_d.const_mul (2 * Real.pi))).congr_deriv (by ring)
  have hinv : HasDerivAt (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi * (1 + 2 * u)))⁻¹)
      (-(1 + 2 * s)⁻¹ * (Real.sqrt (2 * Real.pi * (1 + 2 * s)))⁻¹) s := by
    refine (hsq_d.inv hsq_pos.ne').congr_deriv ?_
    have hsq : Real.sqrt (2 * Real.pi * (1 + 2 * s)) ^ 2 = 2 * Real.pi * (1 + 2 * s) :=
      Real.sq_sqrt hh.le
    field_simp [hsq_pos.ne', hv.ne', Real.pi_ne_zero]; rw [hsq]; ring
  have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 + 2 * u)) 4 s :=
    (hv_d.const_mul 2).congr_deriv (by ring)
  have harg : HasDerivAt (fun u : ℝ ↦ -z ^ 2 / (2 * (1 + 2 * u))) (z ^ 2 / (1 + 2 * s) ^ 2) s :=
    ((hasDerivAt_const s (-z ^ 2)).div hden (by positivity)).congr_deriv
      (by field_simp [hv.ne']; ring)
  exact (hinv.mul harg.exp).congr_deriv (by simp only [ceDt1, ceRaw]; ring)

private lemma ceDensity_contDiffOn_and_deriv :
    ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ ceDensity q.1 q.2) (Set.univ ×ˢ Set.Ici 0) ∧
    (∀ x : Fin 1 → ℝ, ∀ u ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun v ↦ ceDensity x v) u) ∧
    ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ deriv (fun v ↦ ceDensity q.1 v) q.2)
      (Set.univ ×ˢ Set.Ioi 0) := by
  have hv_cont : Continuous (fun q : (Fin 1 → ℝ) × ℝ ↦ 1 + 2 * q.2) := by fun_prop
  have hz_cont : Continuous (fun q : (Fin 1 → ℝ) × ℝ ↦ q.1 0) := by fun_prop
  have hraw_cont : ∀ (S : Set ℝ), (∀ s ∈ S, (0 : ℝ) < 1 + 2 * s) →
      ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ ceRaw (q.1 0) q.2) (Set.univ ×ˢ S) := fun S hS ↦ by
    unfold ceRaw
    have hsqrt : ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦
        (Real.sqrt (2 * Real.pi * (1 + 2 * q.2)))⁻¹) (Set.univ ×ˢ S) :=
      ((continuous_const.mul hv_cont).sqrt.continuousOn).inv₀ fun q hq ↦
        (Real.sqrt_pos.mpr (mul_pos (by positivity) (hS q.2 hq.2))).ne'
    have hexp : ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦
        Real.exp (-(q.1 0) ^ 2 / (2 * (1 + 2 * q.2)))) (Set.univ ×ˢ S) := by
      refine Real.continuous_exp.comp_continuousOn (((hz_cont.pow 2).neg.continuousOn).div
        (continuous_const.mul hv_cont).continuousOn fun q hq ↦ ?_)
      exact (mul_pos two_pos (hS q.2 hq.2)).ne'
    exact hsqrt.mul hexp
  have hdiff : ∀ x : Fin 1 → ℝ, ∀ u ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun v ↦ ceDensity x v) (ceDt1 (x 0) u) u := fun x u hu ↦
    (hasDerivAt_ceRaw (x 0) (by linarith [Set.mem_Ioi.mp hu])).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hu] with s hs
          exact ceDensity_eq_ceRaw (by linarith [Set.mem_Ioi.mp hs]))
  have hcont_joint :
      ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ ceDensity q.1 q.2) (Set.univ ×ˢ Set.Ici 0) := by
    refine (hraw_cont (Set.Ici 0) fun s hs ↦ by linarith [Set.mem_Ici.mp hs]).congr fun q hq ↦ ?_
    exact ceDensity_eq_ceRaw (by linarith [Set.mem_Ici.mp hq.2])
  have hdt1_cont : ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ ceDt1 (q.1 0) q.2)
      (Set.univ ×ˢ Set.Ioi 0) := by
    unfold ceDt1
    have h1 : ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ (q.1 0) ^ 2 / (1 + 2 * q.2) ^ 2)
        (Set.univ ×ˢ Set.Ioi 0) :=
      (hz_cont.pow 2).continuousOn.div (hv_cont.pow 2).continuousOn
        fun q hq ↦ pow_ne_zero 2 (by linarith [Set.mem_Ioi.mp hq.2])
    have h2 : ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ (1 + 2 * q.2)⁻¹)
        (Set.univ ×ˢ Set.Ioi 0) :=
      hv_cont.continuousOn.inv₀ fun q hq ↦ by linarith [Set.mem_Ioi.mp hq.2]
    exact (h1.sub h2).mul (hraw_cont (Set.Ioi 0) fun s hs ↦ by linarith [Set.mem_Ioi.mp hs])
  have hderiv_cont : ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ deriv (fun v ↦ ceDensity q.1 v) q.2)
      (Set.univ ×ˢ Set.Ioi 0) := by
    refine hdt1_cont.congr fun q hq ↦ ?_; exact (hdiff q.1 q.2 hq.2).deriv
  exact ⟨hcont_joint, fun x u hu ↦ (hdiff x u hu).differentiableAt, hderiv_cont⟩

/-! ### 3. Unconditional Joint Non-Vacuity Witnesses -/

/-- Unconditional joint non-vacuity witness for `lemma_fp_ito_integral_eq` and
`lemma_fp_ito_weak_form` on the canonical 1D shifted Brownian SDE $dX_t = \sqrt{2}\,dW_t$
with $X_0 \sim \mathcal{N}(0, 1)$, evaluated at $t = 1$ with Gaussian Schwartz test function
$\psi = \mathrm{gaussianSchwartz}\,0\,1$ and nonzero diffusion coefficient $\sigma = \sqrt{2}$. -/
theorem lemma_fp_ito_integral_eq_nonvacuity :
    let Ω : Type := ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := levyCiesielskiStdMeasure
    let ℱ : Filtration ℝ≥0 inferInstance :=
      (Filtration.natural gluedWienerProcess
        (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)).comp
        (monotone_id.const_add (1 / 2 : ℝ≥0))
    let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ t ω ↦
      gluedWienerProcess (1 / 2 + t) ω - gluedWienerProcess (1 / 2) ω
    let X : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ t ω ↦ Real.sqrt 2 * gluedWienerProcess (1 / 2 + t) ω
    let ψ : SchwartzMap (Fin 1 → ℝ) ℝ :=
      gaussianSchwartz (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    ceSigma 0 1 0 0 = Real.sqrt 2 ∧ ceSigma 0 1 0 0 ≠ 0 ∧
    (∃ (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
      (hσ_int : ∀ i : Fin 1, ∀ k : Fin 1,
        BrownianIntegrable ℱ P (fun s ω ↦ ceSigma (fun r ↦ X r s ω) (s : ℝ) i k)),
      ∀ u : ℝ≥0, ∀ i : Fin 1, ∀ᵐ ω ∂P,
        X i u ω - X i 0 ω =
          (∫ s in (0 : ℝ)..(u : ℝ), ceMu (fun r ↦ X r s.toNNReal ω) s i) +
          ∑ k : Fin 1, ((hW k).l2Integral u (itoIntegrandLp (hσ_int i k) u)) ω) ∧
    ((∫ ω, ψ (fun i ↦ X i 1 ω) ∂P) - (∫ ω, ψ (fun i ↦ X i 0 ω) ∂P) =
      ∫ s in (0 : ℝ)..(1 : ℝ),
        ∫ ω, generatorAction ceMu (diffusionOfSigma ceSigma) ψ
          (fun r ↦ X r s.toNNReal ω) s ∂P) ∧
    HasDerivAt (fun s : ℝ ↦ ∫ ω, ψ (fun i ↦ X i s.toNNReal ω) ∂P)
      (∫ ω, generatorAction ceMu (diffusionOfSigma ceSigma) ψ
        (fun i ↦ X i (1 : ℝ).toNNReal ω) 1 ∂P) 1 := by
  intro Ω P ℱ W X ψ
  have : IsProbabilityMeasure levyCiesielskiStdMeasure :=
    isProbabilityMeasure_levyCiesielskiStdMeasure
  obtain ⟨hψ, hψ_bdd, hψ1_bdd, hψ2_bdd, hψ2_uc⟩ := c2_bounded_uc_of_schwartz witnessPsi
  refine ⟨ceSigma_apply _ _ _ _, by rw [ceSigma_apply]; positivity,
    ⟨witnessW_isFilteredPreBrownianReal, witnessSigma_brownianIntegrable, witnessX_sde⟩, ?_, ?_⟩
  · have h := lemma_fp_ito_integral_eq witnessW_isFilteredPreBrownianReal witnessW_indep
      witnessX_adapted witnessX_continuous witnessMu_memLp witnessSigma_brownianIntegrable
      witnessX_sde hψ hψ_bdd hψ1_bdd hψ2_bdd hψ2_uc 1
    rw [NNReal.coe_one] at h; exact h
  · exact lemma_fp_ito_weak_form witnessW_isFilteredPreBrownianReal witnessW_indep
      witnessX_adapted witnessX_continuous witnessMu_memLp witnessSigma_brownianIntegrable
      witnessX_sde hψ hψ_bdd hψ1_bdd hψ2_bdd hψ2_uc witness_ito_continuousOn one_pos

/-- Unconditional joint non-vacuity witness for `lemma_fp_density_weak_form`,
`lemma_fp_strong_pde`, and `lemma_fp_strong_pde_fokkerPlanckOperator` on the canonical 1D shifted
Brownian SDE $dX_t = \sqrt{2}\,dW_t$ starting at $X_0 \sim \mathcal{N}(0, 1)$, proving that the
exact Gaussian marginal density `ceDensity` satisfies both the weak residual equation and the
pointwise strong Fokker-Planck PDE at $t = 1$ for every $\mathbf{x}_0 \in \mathbb{R}^1$. -/
theorem lemma_fp_strong_pde_nonvacuity :
    let Ω : Type := ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := levyCiesielskiStdMeasure
    let ℱ : Filtration ℝ≥0 inferInstance :=
      (Filtration.natural gluedWienerProcess
        (fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable)).comp
        (monotone_id.const_add (1 / 2 : ℝ≥0))
    let W : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ t ω ↦
      gluedWienerProcess (1 / 2 + t) ω - gluedWienerProcess (1 / 2) ω
    let X : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ t ω ↦ Real.sqrt 2 * gluedWienerProcess (1 / 2 + t) ω
    let ψ : SchwartzMap (Fin 1 → ℝ) ℝ :=
      gaussianSchwartz (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    ceSigma 0 1 0 0 = Real.sqrt 2 ∧ ceSigma 0 1 0 0 ≠ 0 ∧
    ceDensity 0 1 ≠ 0 ∧ (∫ x : Fin 1 → ℝ, ceDensity x 1 = 1) ∧
    (∃ (hW : ∀ k : Fin 1, IsFilteredPreBrownianReal ℱ (W k) P)
      (hσ_int : ∀ i : Fin 1, ∀ k : Fin 1,
        BrownianIntegrable ℱ P (fun s ω ↦ ceSigma (fun r ↦ X r s ω) (s : ℝ) i k)),
      ∀ u : ℝ≥0, ∀ i : Fin 1, ∀ᵐ ω ∂P,
        X i u ω - X i 0 ω =
          (∫ s in (0 : ℝ)..(u : ℝ), ceMu (fun r ↦ X r s.toNNReal ω) s i) +
          ∑ k : Fin 1, ((hW k).l2Integral u (itoIntegrandLp (hσ_int i k) u)) ω) ∧
    (∀ s : ℝ≥0, Measure.map (fun ω i ↦ X i s ω) P =
      volume.withDensity fun x ↦ ENNReal.ofReal (ceDensity x (s : ℝ))) ∧
    weakResidual ceMu ceD ceDensity ψ 1 = 0 ∧
    (∀ x₀ : Fin 1 → ℝ, deriv (fun v ↦ ceDensity x₀ v) 1 =
      fokkerPlanckRHS ceMu ceD ceDensity x₀ 1) ∧
    (∀ x₀ : Fin 1 → ℝ, deriv (fun v ↦ ceDensity x₀ v) 1 =
      fokkerPlanckOperator (fun y ↦ ceMu y 1)
        (fun y ↦ (2 : ℝ) • (diffusionOfSigma ceSigma y 1)ᵀ) (fun y ↦ ceDensity y 1) x₀) := by
  intro Ω P ℱ W X ψ
  have : IsProbabilityMeasure levyCiesielskiStdMeasure :=
    isProbabilityMeasure_levyCiesielskiStdMeasure
  obtain ⟨hψ, hψ_bdd, hψ1_bdd, hψ2_bdd, hψ2_uc⟩ := c2_bounded_uc_of_schwartz witnessPsi
  obtain ⟨hp_cont, hp_diff, hp_deriv_cont⟩ := ceDensity_contDiffOn_and_deriv
  have hp_nonneg : ∀ x : Fin 1 → ℝ, ∀ s : ℝ, 0 ≤ s → 0 ≤ ceDensity x s :=
    fun x _ hs ↦ (ceDensity_integral_eq_one hs).1 x
  have hp_meas : ∀ s : ℝ, 0 ≤ s → Measurable (fun x : Fin 1 → ℝ ↦ ceDensity x s) := fun s _ ↦ by
    simp_rw [ceDensity_apply]
    exact (measurable_gaussianPDFReal 0 (Real.toNNReal (1 + 2 * s))).comp (measurable_pi_apply 0)
  have hμ_meas : ∀ s : ℝ, 0 ≤ s → Measurable (fun x : Fin 1 → ℝ ↦ ceMu x s) := fun _ _ ↦ by
    simp_rw [ceMu_def]; exact measurable_const
  have hσ_meas : ∀ s : ℝ, 0 ≤ s → Measurable (fun x : Fin 1 → ℝ ↦ ceSigma x s) := fun _ _ ↦ by
    simp_rw [ceSigma_def]; exact measurable_const
  have hμ_cont : ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ ceMu q.1 q.2) (Set.univ ×ˢ Set.Ici 0) :=
    by simp_rw [ceMu_def]; exact continuousOn_const
  have hσ_cont : ContinuousOn (fun q : (Fin 1 → ℝ) × ℝ ↦ ceSigma q.1 q.2)
      (Set.univ ×ˢ Set.Ici 0) := by simp_rw [ceSigma_def]; exact continuousOn_const
  have hμp : ∀ i : Fin 1, ContDiff ℝ 1 (fun y : Fin 1 → ℝ ↦ ceMu y 1 i * ceDensity y 1) :=
    fun _ ↦ by simp only [ceMu_apply, zero_mul]; exact contDiff_const
  have hDp : ∀ i j : Fin 1, ContDiff ℝ 2
      (fun y : Fin 1 → ℝ ↦ diffusionOfSigma ceSigma y 1 i j * ceDensity y 1) := fun i j ↦ by
    have hEq : (fun y : Fin 1 → ℝ ↦ diffusionOfSigma ceSigma y 1 i j * ceDensity y 1) =
        fun y ↦ (Real.sqrt (2 * Real.pi * 3))⁻¹ * Real.exp (-(y 0) ^ 2 / 6) := by
      ext y
      have h1 : diffusionOfSigma ceSigma y 1 i j = 1 := by rw [← ceD_def, ceD_apply]
      rw [h1, one_mul, ceDensity_apply, gaussianPDFReal_def, Real.coe_toNNReal _ (by norm_num)]
      simp only [sub_zero]; ring
    rw [hEq]
    exact contDiff_const.mul ((((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1) :
      ContDiff ℝ 2 (fun y : Fin 1 → ℝ ↦ y 0)).pow 2).neg.div_const 6).exp)
  have hden_ne : ceDensity 0 1 ≠ 0 := by
    rw [ceDensity_apply]
    have hv_ne : Real.toNNReal (1 + 2 * (1 : ℝ)) ≠ 0 := by
      intro h; have hc : (Real.toNNReal (1 + 2 * (1 : ℝ)) : ℝ) = 0 := congrArg NNReal.toReal h
      rw [Real.coe_toNNReal _ (by norm_num)] at hc; norm_num at hc
    exact (gaussianPDFReal_pos 0 _ 0 hv_ne).ne'
  refine ⟨ceSigma_apply _ _ _ _, by rw [ceSigma_apply]; positivity, hden_ne,
    (ceDensity_integral_eq_one zero_le_one).2,
    ⟨witnessW_isFilteredPreBrownianReal, witnessSigma_brownianIntegrable, witnessX_sde⟩,
    witnessX_law, ?_, ?_, ?_⟩
  · rw [ceD_def]
    exact lemma_fp_density_weak_form witnessW_isFilteredPreBrownianReal witnessW_indep
      witnessX_adapted witnessX_continuous witnessMu_memLp witnessSigma_brownianIntegrable
      witnessX_sde hψ hψ_bdd hψ1_bdd hψ2_bdd hψ2_uc hp_nonneg hp_meas witnessX_law hμ_meas
      hσ_meas witness_density_continuousOn one_pos
  · intro x₀; rw [ceD_def]
    exact lemma_fp_strong_pde witnessW_isFilteredPreBrownianReal witnessW_indep
      witnessX_adapted witnessX_continuous witnessMu_memLp witnessSigma_brownianIntegrable
      witnessX_sde hp_nonneg hp_cont hμ_cont hσ_cont witnessX_law one_pos
      (Ioi_mem_nhds one_pos) hp_diff hp_deriv_cont hμp hDp x₀
  · exact lemma_fp_strong_pde_fokkerPlanckOperator witnessW_isFilteredPreBrownianReal
      witnessW_indep witnessX_adapted witnessX_continuous witnessMu_memLp
      witnessSigma_brownianIntegrable witnessX_sde hp_nonneg hp_cont hμ_cont hσ_cont witnessX_law
      one_pos (Ioi_mem_nhds one_pos) hp_diff hp_deriv_cont hμp hDp

end Papers.arxiv_2209_02628
