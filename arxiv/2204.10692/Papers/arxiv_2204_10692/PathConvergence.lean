module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Nohrouzian, Anatoliy Malyarenko,
   Ying Ni, "Constructing Trinomial Models Based on Cubature Method on Wiener Space:
   Applications to Pricing Financial Derivatives", arXiv:2204.10692 (v1),
   https://arxiv.org/abs/2204.10692. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.FunctionalLimit.Donsker
public import Papers.arxiv_2204_10692.PathEmbeddings

import PaperLib.Probability.FunctionalLimit.PathSlutsky
import TauCeti.MeasureTheory.Measure.Prokhorov

/-!
# Functional Weak Convergence to Geometric Brownian Motion and Tightness

This module formalizes functional Donsker weak convergence of the continuous trinomial price
paths on `C([0, T], ℝ)` to geometric Brownian motion (`c ≥ 1`), the degree-5 cubature (`c = 3`),
Jarrow–Rudd binomial (`c = 1`), and Black forward-rate (`r = 0`) specializations,
finite-dimensional convergence `(C₁)`, and Billingsley modulus-of-continuity tightness `(C₂)` from
Sections 4 and 6 of Nohrouzian, Malyarenko, and Ni (`arXiv:2204.10692v1`).

## Main declarations

* `Papers.arxiv_2204_10692.logPriceTransform`,
  `Papers.arxiv_2204_10692.map_brownianLogPricePath_eq`,
  `Papers.arxiv_2204_10692.tendsto_trinomialLogPriceMeasure`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_trinomialLogPricePath`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_trinomialPricePath`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_trinomialLinearPricePath`.
* `Papers.arxiv_2204_10692.cubatureInfMeasure`,
  `Papers.arxiv_2204_10692.cubatureTrinomialPricePath`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_cubatureTrinomialPricePath`,
  `Papers.arxiv_2204_10692.jarrowRuddInfMeasure`,
  `Papers.arxiv_2204_10692.jarrowRuddPricePath`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_jarrowRuddPricePath`.
* `Papers.arxiv_2204_10692.norm_trinomialLinearPricePath_sub_trinomialPricePath_le`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_naturalProjection_trinomialPricePath`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_naturalProjection_trinomialLinearPricePath`,
  `Papers.arxiv_2204_10692.trinomialPricePath_modulus_tight`,
  `Papers.arxiv_2204_10692.trinomialLinearPricePath_modulus_tight`,
  `Papers.arxiv_2204_10692.tendsto_limsup_modulusOfContinuity_trinomialPricePath`,
  `Papers.arxiv_2204_10692.tendsto_limsup_modulusOfContinuity_trinomialLinearPricePath`,
  `Papers.arxiv_2204_10692.isRelativelyCompactProbFamily_trinomialPriceMeasure`,
  `Papers.arxiv_2204_10692.isRelativelyCompactProbFamily_trinomialLinearPriceMeasure`.
* `Papers.arxiv_2204_10692.tendstoInDistribution_blackTrinomialPricePath`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_blackTrinomialLinearPricePath`,
  `Papers.arxiv_2204_10692.tendstoInDistribution_cubatureBlackTrinomialPricePath`.

## Source correspondence

* Section 4.1 (`Nohrouzianetal.tex:459-464, 579`): `logPriceTransform`,
  `map_brownianLogPricePath_eq`, `tendsto_trinomialLogPriceMeasure`,
  `tendstoInDistribution_trinomialLogPricePath`, `tendstoInDistribution_trinomialPricePath`,
  `tendstoInDistribution_trinomialLinearPricePath`.
* Section 4.2 (, `(\mathcal{C}_1)`, `(\mathcal{C}_2)`,
  `Nohrouzianetal.tex:593-617`): `tendstoInDistribution_naturalProjection_trinomialPricePath`,
  `tendstoInDistribution_naturalProjection_trinomialLinearPricePath`,
  `trinomialPricePath_modulus_tight`, `trinomialLinearPricePath_modulus_tight`,
  `tendsto_limsup_modulusOfContinuity_trinomialPricePath`,
  `tendsto_limsup_modulusOfContinuity_trinomialLinearPricePath`,
  `isRelativelyCompactProbFamily_trinomialPriceMeasure`,
  `isRelativelyCompactProbFamily_trinomialLinearPriceMeasure`.
* Section 6 (`Nohrouzianetal.tex:673-806`, Remark 2 at lines 763--765): general `c ≥ 1`, cubature
  `c = 3` (`tendstoInDistribution_cubatureTrinomialPricePath`), Jarrow–Rudd `c = 1`
  (`tendstoInDistribution_jarrowRuddPricePath`), and Black `r = 0`
  (`tendstoInDistribution_blackTrinomialPricePath`,
  `tendstoInDistribution_blackTrinomialLinearPricePath`,
  `tendstoInDistribution_cubatureBlackTrinomialPricePath`).

## Formalization Notes

* Section 4.2 (`Nohrouzianetal.tex`, lines 607--617): the heuristic piecewise-linear modulus
  identity `g(S^n, δ) = max {e^{u_n}, e^{m_n}, e^{d_n}} δ` and substitution `P{g(S^n, δ) ≥ ε} =
  P{δ ≥ ε}` are mathematically false (counterexamples in `ConvergenceErrata.lean`), whereas `(C₂)`
  and functional weak convergence hold rigorously and are proved here via Donsker's invariance
  principle, path-space Slutsky estimates, and Prokhorov tightness.
-/

public section

namespace Papers.arxiv_2204_10692

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Functional weak convergence to GBM, tightness, Jarrow–Rudd, and Black's model -/

section FunctionalConvergenceAndTightness

/-- Continuous affine drift-and-time-rescaling map `C(unitInterval, ℝ) → C(Set.Icc 0 T, ℝ)`. -/
noncomputable def logPriceTransform (S₀ r σ T : ℝ) (hT : 0 < T) :
    C(unitInterval, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ) :=
  fun γ ↦ ⟨fun t ↦ Real.log S₀ + (r - σ ^ 2 / 2) * (t : ℝ), by fun_prop⟩ +
    ((σ * Real.sqrt T) • γ).comp (horizonToUnit T hT : C(Set.Icc (0 : ℝ) T, unitInterval))

/-- Definitional formula for `logPriceTransform`. -/
theorem logPriceTransform_def (S₀ r σ T : ℝ) (hT : 0 < T) (γ : C(unitInterval, ℝ)) :
    logPriceTransform S₀ r σ T hT γ =
      ⟨fun t ↦ Real.log S₀ + (r - σ ^ 2 / 2) * (t : ℝ), by fun_prop⟩ +
        ((σ * Real.sqrt T) • γ).comp
          (horizonToUnit T hT : C(Set.Icc (0 : ℝ) T, unitInterval)) := by rfl

/-- Pointwise evaluation of `logPriceTransform`. -/
@[simp, grind =] theorem logPriceTransform_apply (S₀ r σ T : ℝ) (hT : 0 < T)
    (γ : C(unitInterval, ℝ)) (t : Set.Icc (0 : ℝ) T) :
    logPriceTransform S₀ r σ T hT γ t =
      Real.log S₀ + (r - σ ^ 2 / 2) * (t : ℝ) + σ * Real.sqrt T * γ (horizonToUnit T hT t) := by
  simp only [logPriceTransform_def, ContinuousMap.add_apply, ContinuousMap.coe_mk,
    ContinuousMap.comp_apply, ContinuousMap.smul_apply, smul_eq_mul]

/-- Continuity of `logPriceTransform S₀ r σ T hT`. -/
@[continuity, fun_prop] theorem continuous_logPriceTransform (S₀ r σ T : ℝ) (hT : 0 < T) :
    Continuous (logPriceTransform S₀ r σ T hT) :=
  continuous_const.add
    ((horizonToUnit T hT : C(Set.Icc (0 : ℝ) T, unitInterval)).continuous_precomp.comp
      (continuous_const_smul (σ * Real.sqrt T)))

private lemma map_evalFinset_brownianLogPricePath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S₀ r σ T : ℝ) {B : ℝ≥0 → Ω → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B P)
    (hcont : ∀ ω, Continuous (fun t ↦ B t ω)) (I : Finset (Set.Icc (0 : ℝ) T)) :
    (P.map (brownianLogPricePath S₀ r σ T B hcont)).map (ContinuousMap.evalFinset I) =
      (BrownianReal.projectiveFamily
        (I.image (fun t : Set.Icc (0 : ℝ) T ↦ ⟨t.1, (Set.mem_Icc.mp t.2).1⟩))).map
        (fun x t ↦ Real.log S₀ + (r - σ ^ 2 / 2) * (t.1 : ℝ) +
          σ * x ⟨⟨t.1.1, (Set.mem_Icc.mp t.1.2).1⟩, Finset.mem_image_of_mem _ t.2⟩) := by
  let J : Finset ℝ≥0 := I.image (fun t : Set.Icc (0 : ℝ) T ↦ ⟨t.1, (Set.mem_Icc.mp t.2).1⟩)
  let ψ : (J → ℝ) → (I → ℝ) := fun x t ↦
    Real.log S₀ + (r - σ ^ 2 / 2) * (t.1 : ℝ) +
      σ * x ⟨⟨t.1.1, (Set.mem_Icc.mp t.1.2).1⟩, Finset.mem_image_of_mem _ t.2⟩
  have hψ : Measurable ψ := by fun_prop
  rw [AEMeasurable.map_map_of_aemeasurable
      (ContinuousMap.measurable_evalFinset I).aemeasurable
      (aemeasurable_brownianLogPricePath S₀ r σ T hB hcont),
    ← (hB.hasLaw J).map_eq,
    AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable (hB.hasLaw J).aemeasurable]
  refine congrArg (Measure.map · _) (funext fun ω ↦ funext fun ⟨t, ht⟩ ↦ ?_)
  simp only [ψ, Function.comp_apply, ContinuousMap.evalFinset_apply, brownianLogPricePath_apply]
  rfl

/-- Law uniqueness on `C(Set.Icc (0 : ℝ) T, ℝ)` for `brownianLogPricePath`. -/
theorem map_brownianLogPricePath_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] {P₂ : Measure Ω₂}
    (S₀ r σ T : ℝ) {B₁ : ℝ≥0 → Ω₁ → ℝ} (hB₁ : ProbabilityTheory.IsPreBrownianReal B₁ P₁)
    (hcont₁ : ∀ ω₁, Continuous (fun t ↦ B₁ t ω₁)) {B₂ : ℝ≥0 → Ω₂ → ℝ}
    (hB₂ : ProbabilityTheory.IsPreBrownianReal B₂ P₂)
    (hcont₂ : ∀ ω₂, Continuous (fun t ↦ B₂ t ω₂)) :
    P₁.map (brownianLogPricePath S₀ r σ T B₁ hcont₁) =
      P₂.map (brownianLogPricePath S₀ r σ T B₂ hcont₂) := by
  rw [Measure.eq_iff_forall_finset_map_evalFinset_eq]
  intro I
  exact (map_evalFinset_brownianLogPricePath S₀ r σ T hB₁ hcont₁ I).trans
    (map_evalFinset_brownianLogPricePath S₀ r σ T hB₂ hcont₂ I).symm

private lemma map_logPriceTransform_stdWienerMeasure
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    (S₀ r σ T : ℝ) (hT : 0 < T) {B : ℝ≥0 → Ω' → ℝ}
    (hB : ProbabilityTheory.IsPreBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    (ProbabilityTheory.stdWienerMeasure : Measure C(unitInterval, ℝ)).map
        (logPriceTransform S₀ r σ T hT) =
      P'.map (brownianLogPricePath S₀ r σ T B hcont) := by
  let T_nn : ℝ≥0 := ⟨T, hT.le⟩
  have hT_nn_ne : T_nn ≠ 0 := fun h ↦ hT.ne' (congrArg Subtype.val h)
  let B_sc : ℝ≥0 → Ω' → ℝ := fun u ω' ↦ (Real.sqrt T)⁻¹ * B (T_nn * u) ω'
  have hlaw := ProbabilityTheory.hasLaw_unitIntervalRestrict_stdWienerMeasure (B := B_sc)
    (hB.smul hT_nn_ne)
    (fun ω' ↦ continuous_const.mul ((hcont ω').comp (continuous_const.mul continuous_id)))
  rw [← hlaw.map_eq, AEMeasurable.map_map_of_aemeasurable
    (continuous_logPriceTransform S₀ r σ T hT).measurable.aemeasurable hlaw.aemeasurable]
  refine congrArg (Measure.map · P') (funext fun ω' ↦ ContinuousMap.ext fun t ↦ ?_)
  simp only [Function.comp_apply, logPriceTransform_apply,
    ProbabilityTheory.unitIntervalRestrict_apply, brownianLogPricePath_apply, B_sc]
  have harg : T_nn * ⟨(horizonToUnit T hT t : ℝ),
      (Set.mem_Icc.mp (horizonToUnit T hT t).2).1⟩ = NNReal.mk t.1 t.2.1 := by
    ext; change T * (horizonToUnit T hT t : ℝ) = (t : ℝ)
    rw [horizonToUnit_apply, mul_div_cancel₀ t.1 hT.ne']
  have hterm : σ * Real.sqrt T * ((Real.sqrt T)⁻¹ * B (T_nn * ⟨(horizonToUnit T hT t : ℝ),
      (Set.mem_Icc.mp (horizonToUnit T hT t).2).1⟩) ω') = σ * B (NNReal.mk t.1 t.2.1) ω' := by
    rw [mul_assoc σ, ← mul_assoc (Real.sqrt T), mul_inv_cancel₀ (Real.sqrt_pos.mpr hT).ne',
      one_mul, harg]
  exact congrArg (Real.log S₀ + (r - σ ^ 2 / 2) * (t : ℝ) + ·) hterm

private lemma tendsto_donskerWalk_trinomial {c : ℝ} (hc : 1 ≤ c) :
    Tendsto
      (fun n : ℕ ↦
        (((P_inf c hc).map (ProbabilityTheory.donskerWalk n
          (fun j w ↦ Real.sqrt c * trinomialSignRV j w))).toProbabilityMeasure :
          ProbabilityMeasure C(unitInterval, ℝ)))
      atTop (𝓝 ProbabilityTheory.stdWienerMeasure) := by
  have hc_pos : (0 : ℝ) < c := zero_lt_one.trans_le hc
  let X : ℕ → (ℕ → Fin 3) → ℝ := fun j w ↦ Real.sqrt c * trinomialSignRV j w
  have hindep : iIndepFun X (P_inf c hc) :=
    (iIndepFun_trinomialSignRV_P_inf hc).comp (fun _ x ↦ Real.sqrt c * x) (fun _ ↦ by fun_prop)
  have hident : ∀ k, IdentDistrib (X k) (X 0) (P_inf c hc) (P_inf c hc) :=
    fun k ↦ (identDistrib_trinomialSignRV_P_inf hc k).comp (by fun_prop)
  have hL2 : MemLp (X 0) 2 (P_inf c hc) :=
    MemLp.of_bound ((measurable_trinomialSignRV 0).const_mul _).aestronglyMeasurable (Real.sqrt c)
      (ae_of_all _ fun w ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg c)]
        exact mul_le_of_le_one_right (Real.sqrt_nonneg c) (abs_trinomialSignRV_le_one 0 w))
  have hmean : (P_inf c hc)[X 0] = 0 := by
    change ∫ w, Real.sqrt c * trinomialSignRV 0 w ∂P_inf c hc = 0
    rw [integral_const_mul, integral_trinomialSignRV_P_inf hc 0, mul_zero]
  have hv : Var[X 0; P_inf c hc] = ((1 : ℝ≥0) : ℝ) := by
    change Var[fun w ↦ Real.sqrt c * trinomialSignRV 0 w; P_inf c hc] = 1
    rw [variance_const_mul (Real.sqrt c) (trinomialSignRV 0) (P_inf c hc),
      variance_trinomialSignRV_P_inf hc 0, Real.sq_sqrt hc_pos.le, mul_one_div_cancel hc_pos.ne']
  exact ProbabilityTheory.tendsto_donskerWalk_wienerMeasure hindep hident hL2 hmean hv

/-- Weak convergence of `trinomialLogPriceMeasure S₀ r σ T c hT hc` on `C(Set.Icc 0 T, ℝ)`. -/
theorem tendsto_trinomialLogPriceMeasure {S₀ r σ T c : ℝ} (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    Tendsto (trinomialLogPriceMeasure S₀ r σ T c hT hc) atTop
      (𝓝 (processDistribution P' (aemeasurable_brownianLogPricePath S₀ r σ T hB hcont))) := by
  let Φ := logPriceTransform S₀ r σ T hT
  have hΦ : Continuous Φ := continuous_logPriceTransform S₀ r σ T hT
  have hcomp := ((ProbabilityMeasure.continuous_map hΦ).tendsto
    ProbabilityTheory.stdWienerMeasure).comp (tendsto_donskerWalk_trinomial hc)
  have hlim_eq : ProbabilityTheory.stdWienerMeasure.map Φ =
      processDistribution P' (aemeasurable_brownianLogPricePath S₀ r σ T hB hcont) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, coe_processDistribution]
    exact map_logPriceTransform_stdWienerMeasure S₀ r σ T hT hB hcont
  rw [hlim_eq] at hcomp
  refine hcomp.congr' (eventually_atTop.mpr
    ⟨1, fun n hn ↦ ProbabilityMeasure.toMeasure_injective ?_⟩)
  dsimp only [Function.comp_apply]
  rw [ProbabilityMeasure.toMeasure_map, Measure.coe_toProbabilityMeasure,
    coe_trinomialLogPriceMeasure, AEMeasurable.map_map_of_aemeasurable hΦ.measurable.aemeasurable
      (ProbabilityTheory.aemeasurable_donskerWalk fun j ↦
        ((measurable_trinomialSignRV j).const_mul _).aemeasurable)]
  refine congrArg (Measure.map · (P_inf c hc)) (funext fun w ↦ ?_)
  exact (trinomialLogPricePath_eq_donskerWalk S₀ r σ T c hT (zero_le_one.trans hc) hn w).symm

/-- **Functional Donsker convergence of trinomial log-price paths** to `brownianLogPricePath`. -/
theorem tendstoInDistribution_trinomialLogPricePath {S₀ r σ T c : ℝ} (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    TendstoInDistribution (trinomialLogPricePath S₀ r σ T c hT) atTop
      (brownianLogPricePath S₀ r σ T B hcont) (fun _ ↦ P_inf c hc) P' := by
  refine ⟨fun n ↦ (measurable_trinomialLogPricePath S₀ r σ T c hT n).aemeasurable,
    aemeasurable_brownianLogPricePath S₀ r σ T hB.toIsPreBrownianReal hcont, ?_⟩
  have ht := tendsto_trinomialLogPriceMeasure (S₀ := S₀) (r := r) (σ := σ)
    hT hc hB.toIsPreBrownianReal hcont
  have hlim : processDistribution P'
      (aemeasurable_brownianLogPricePath S₀ r σ T hB.toIsPreBrownianReal hcont) =
      ⟨P'.map (brownianLogPricePath S₀ r σ T B hcont), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (coe_processDistribution _ _)
  rw [hlim] at ht
  exact ht.congr fun n ↦ ProbabilityMeasure.toMeasure_injective
    (coe_trinomialLogPriceMeasure S₀ r σ T c hT hc n)

/-- **Functional weak convergence of log-linear trinomial stock price paths to GBM**. -/
theorem tendstoInDistribution_trinomialPricePath {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    TendstoInDistribution (trinomialPricePath S₀ r σ T c hT) atTop
      (gbmHorizonPath S₀ r σ T B hcont) (fun _ ↦ P_inf c hc) P' := by
  let expMap : C(Set.Icc (0 : ℝ) T, ℝ) → C(Set.Icc (0 : ℝ) T, ℝ) :=
    (⟨Real.exp, Real.continuous_exp⟩ : C(ℝ, ℝ)).comp
  have hcomp := (tendstoInDistribution_trinomialLogPricePath
    (S₀ := S₀) (r := r) (σ := σ) hT hc hB hcont).continuous_comp
    (ContinuousMap.continuous_postcomp ⟨Real.exp, Real.continuous_exp⟩)
  have h1 : (fun n ↦ expMap ∘ trinomialLogPricePath S₀ r σ T c hT n) =
      trinomialPricePath S₀ r σ T c hT := by
    ext n w t; exact (trinomialPricePath_apply S₀ r σ T c hT n w t).symm
  have h2 : expMap ∘ brownianLogPricePath S₀ r σ T B hcont =
      gbmHorizonPath S₀ r σ T B hcont := by
    ext ω' t; exact (gbmHorizonPath_eq_exp_brownianLogPricePath hS₀ r σ T B hcont ω' t).symm
  rwa [h1, h2] at hcomp

/-- Degree-5 cubature infinite product measure `P_inf` at `c = 3`. -/
noncomputable def cubatureInfMeasure : Measure (ℕ → Fin 3) := P_inf 3 (by norm_num)

/-- Definitional formula for `cubatureInfMeasure`. -/
theorem cubatureInfMeasure_def : cubatureInfMeasure = P_inf 3 (by norm_num) := by rfl

/-- Probability measure instance for `cubatureInfMeasure`. -/
instance isProbabilityMeasure_cubatureInfMeasure : IsProbabilityMeasure cubatureInfMeasure := by
  rw [cubatureInfMeasure_def]; infer_instance

/-- Degree-5 cubature trinomial stock price path (`c = 3`). -/
noncomputable def cubatureTrinomialPricePath (S₀ r σ T : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  trinomialPricePath S₀ r σ T 3 hT n w

/-- Definitional formula for `cubatureTrinomialPricePath`. -/
theorem cubatureTrinomialPricePath_def (S₀ r σ T : ℝ) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    cubatureTrinomialPricePath S₀ r σ T hT n w = trinomialPricePath S₀ r σ T 3 hT n w := by rfl

/-- Pointwise evaluation of `cubatureTrinomialPricePath`. -/
@[simp] theorem cubatureTrinomialPricePath_apply (S₀ r σ T : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) (t : Set.Icc (0 : ℝ) T) :
    cubatureTrinomialPricePath S₀ r σ T hT n w t = trinomialPricePath S₀ r σ T 3 hT n w t := by rfl

/-- **Degree-5 cubature functional convergence (`c = 3`)** to `gbmHorizonPath`. -/
theorem tendstoInDistribution_cubatureTrinomialPricePath {S₀ r σ T : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    TendstoInDistribution (cubatureTrinomialPricePath S₀ r σ T hT) atTop
      (gbmHorizonPath S₀ r σ T B hcont) (fun _ ↦ cubatureInfMeasure) P' :=
  tendstoInDistribution_trinomialPricePath (S₀ := S₀) (r := r) (σ := σ)
    hS₀ hT (by norm_num : (1 : ℝ) ≤ 3) hB hcont

/-- **Remark 2 (`Nohrouzianetal.tex:763-765`)**: Jarrow–Rudd binomial infinite product measure
`P_inf` at `c = 1` (`p_u = p_d = 1 / 2`, `p_m = 0`). -/
noncomputable def jarrowRuddInfMeasure : Measure (ℕ → Fin 3) := P_inf 1 le_rfl

/-- Definitional formula for `jarrowRuddInfMeasure`. -/
theorem jarrowRuddInfMeasure_def : jarrowRuddInfMeasure = P_inf 1 le_rfl := by rfl

/-- Probability measure instance for `jarrowRuddInfMeasure`. -/
instance isProbabilityMeasure_jarrowRuddInfMeasure : IsProbabilityMeasure jarrowRuddInfMeasure := by
  rw [jarrowRuddInfMeasure_def]; infer_instance

/-- **Remark 2 (`Nohrouzianetal.tex:763-765`)**: reduced binomial (Jarrow–Rudd) continuous stock
price path (`c = 1`). -/
noncomputable def jarrowRuddPricePath (S₀ r σ T : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) : C(Set.Icc (0 : ℝ) T, ℝ) :=
  trinomialPricePath S₀ r σ T 1 hT n w

/-- Definitional formula for `jarrowRuddPricePath`. -/
theorem jarrowRuddPricePath_def (S₀ r σ T : ℝ) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    jarrowRuddPricePath S₀ r σ T hT n w = trinomialPricePath S₀ r σ T 1 hT n w := by rfl

/-- Pointwise evaluation of `jarrowRuddPricePath`. -/
@[simp] theorem jarrowRuddPricePath_apply (S₀ r σ T : ℝ) (hT : 0 < T) (n : ℕ)
    (w : ℕ → Fin 3) (t : Set.Icc (0 : ℝ) T) :
    jarrowRuddPricePath S₀ r σ T hT n w t = trinomialPricePath S₀ r σ T 1 hT n w t := by rfl

/-- **Remark 2 (`Nohrouzianetal.tex:763-765`)**: functional weak convergence of the `c = 1`
reduced Jarrow–Rudd binomial model to geometric Brownian motion as `h = T / n → 0`. -/
theorem tendstoInDistribution_jarrowRuddPricePath {S₀ r σ T : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    TendstoInDistribution (jarrowRuddPricePath S₀ r σ T hT) atTop
      (gbmHorizonPath S₀ r σ T B hcont) (fun _ ↦ jarrowRuddInfMeasure) P' :=
  tendstoInDistribution_trinomialPricePath (S₀ := S₀) (r := r) (σ := σ) hS₀ hT le_rfl hB hcont

private lemma abs_exp_sub_one_le_two_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have habs_nn : 0 ≤ |x| := abs_nonneg x
  have hle_abs : x ≤ |x| := le_abs_self x
  have hneg_abs : -|x| ≤ x := neg_abs_le x
  rw [abs_le] at hx ⊢
  refine ⟨by linarith [Real.add_one_le_exp x], ?_⟩
  have hexp_inv : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-x)])
  have hne : 1 - x ≠ 0 := by linarith
  have hcalc : (1 - x)⁻¹ - 1 = x * (1 - x)⁻¹ := by field_simp; ring
  have hinv_le : (1 - x)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have hmul := mul_le_mul hle_abs hinv_le (inv_nonneg.mpr (by linarith)) habs_nn
  linarith

/-- Uniform norm closeness between piecewise-linear and log-linear trinomial stock price paths. -/
theorem norm_trinomialLinearPricePath_sub_trinomialPricePath_le {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    (hδ : |(r - σ ^ 2 / 2) * (T / (n : ℝ))| + |σ * Real.sqrt (c * (T / (n : ℝ)))| ≤ 1 / 2)
    (w : ℕ → Fin 3) :
    ‖trinomialLinearPricePath S₀ r σ T c hT n w - trinomialPricePath S₀ r σ T c hT n w‖ ≤
      2 * (|(r - σ ^ 2 / 2) * (T / (n : ℝ))| + |σ * Real.sqrt (c * (T / (n : ℝ)))|) *
        ‖trinomialPricePath S₀ r σ T c hT n w‖ := by
  set δ : ℝ := |(r - σ ^ 2 / 2) * (T / (n : ℝ))| + |σ * Real.sqrt (c * (T / (n : ℝ)))|
  have hδ_nn : 0 ≤ δ := add_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg zero_le_two hδ_nn) (norm_nonneg _))]
  intro t; rw [ContinuousMap.sub_apply, Real.norm_eq_abs]
  let u : unitInterval := horizonToUnit T hT t
  have hu0 : 0 ≤ (u : ℝ) := (Set.mem_Icc.mp u.2).1
  rcases eq_or_lt_of_le (Set.mem_Icc.mp u.2).2 with hu1 | hu_lt
  · have hu_eq : u = 1 := Subtype.ext hu1
    have hL : trinomialLinearPricePath S₀ r σ T c hT n w t =
        trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c n w := by
      rw [trinomialLinearPricePath_apply]
      change S₀ + ProbabilityTheory.brokenLine n _ u = _
      rw [hu_eq, ProbabilityTheory.brokenLine_apply_one,
        Finset.sum_range_sub (fun j ↦ trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c j w),
        trinomialDiscretePrice_zero, add_sub_cancel]
    have hP : trinomialPricePath S₀ r σ T c hT n w t =
        trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c n w := by
      rw [trinomialPricePath_eq_mul_exp hS₀]
      change S₀ * Real.exp (ProbabilityTheory.brokenLine n _ u) = _
      rw [hu_eq, ProbabilityTheory.brokenLine_apply_one, trinomialDiscretePrice_def, Real.exp_sum]
    rw [hL, hP, sub_self, abs_zero]; positivity
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hu_eq : (u : ℝ) = (t : ℝ) / T := horizonToUnit_apply T hT t
    let k : ℕ := ⌊(n : ℝ) * (u : ℝ)⌋₊
    have hk_lt : k < n := (Nat.floor_lt (mul_nonneg hn_pos.le hu0)).mpr
      (mul_lt_of_lt_one_right hn_pos hu_lt)
    let θ : ℝ := (n : ℝ) * (u : ℝ) - k
    have hθ_nn : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hn_pos.le hu0))
    have hθ_le : θ ≤ 1 := (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le
    have hk_eq : k = ⌊(n : ℝ) * ((t : ℝ) / T)⌋₊ := by dsimp [k]; rw [hu_eq]
    have hθ_eq : θ = (n : ℝ) * ((t : ℝ) / T) - k := by dsimp [θ]; rw [hu_eq]
    have ht_ge : (k : ℝ) * T / n ≤ (t : ℝ) := by
      have hfl : (k : ℝ) ≤ (n : ℝ) * ((t : ℝ) / T) := by
        rw [← hu_eq]; exact Nat.floor_le (mul_nonneg hn_pos.le hu0)
      rw [div_le_iff₀ hn_pos]
      calc (k : ℝ) * T ≤ (n : ℝ) * ((t : ℝ) / T) * T := mul_le_mul_of_nonneg_right hfl hT.le
        _ = (t : ℝ) * n := by rw [mul_assoc, div_mul_cancel₀ _ hT.ne', mul_comm]
    have ht_le : (t : ℝ) ≤ ((k : ℝ) + 1) * T / n := by
      have hfl : (n : ℝ) * ((t : ℝ) / T) ≤ (k : ℝ) + 1 := by
        rw [← hu_eq]; exact (Nat.lt_floor_add_one ((n : ℝ) * (u : ℝ))).le
      rw [le_div_iff₀ hn_pos]
      calc (t : ℝ) * n
          = (n : ℝ) * ((t : ℝ) / T) * T := by rw [mul_assoc, div_mul_cancel₀ _ hT.ne', mul_comm]
        _ ≤ ((k : ℝ) + 1) * T := mul_le_mul_of_nonneg_right hfl hT.le
    have hlin := trinomialLinearPricePath_eq_convex_on_subinterval S₀ r σ T c hT hk_lt w ht_ge ht_le
    have hlin' : trinomialLinearPricePath S₀ r σ T c hT n w t =
        (1 - θ) * trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c k w +
          θ * trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c (k + 1) w := by
      simpa only [hθ_eq] using hlin
    let L_k : ℝ := Real.log S₀ +
      ∑ j ∈ Finset.range k, trinomialLogIncrement r σ (T / (n : ℝ)) c j w
    let ξ : ℝ := trinomialLogIncrement r σ (T / (n : ℝ)) c k w
    have hSk : trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c k w = Real.exp L_k := by
      rw [trinomialDiscretePrice_def, Real.exp_add, Real.exp_log hS₀, Real.exp_sum]
    have hSk1 : trinomialDiscretePrice S₀ r σ (T / (n : ℝ)) c (k + 1) w = Real.exp (L_k + ξ) := by
      rw [trinomialDiscretePrice_succ, hSk, ← trinomialLogIncrement_def, ← Real.exp_add]
    have hPt : trinomialPricePath S₀ r σ T c hT n w t = Real.exp (L_k + θ * ξ) := by
      rw [trinomialPricePath_apply, trinomialLogPricePath_apply,
        ProbabilityTheory.brokenLine_apply, smul_eq_mul]
      congr 1; dsimp [L_k, ξ, θ, k, u]; rw [horizonToUnit_apply, div_eq_mul_inv]; ring
    have hdiff : trinomialLinearPricePath S₀ r σ T c hT n w t -
        trinomialPricePath S₀ r σ T c hT n w t =
        trinomialPricePath S₀ r σ T c hT n w t *
          ((1 - θ) * (Real.exp (-θ * ξ) - 1) + θ * (Real.exp ((1 - θ) * ξ) - 1)) := by
      rw [hlin', hSk, hSk1, hPt,
        show Real.exp L_k = Real.exp (L_k + θ * ξ) * Real.exp (-θ * ξ) by
          rw [← Real.exp_add]; congr 1; ring,
        show Real.exp (L_k + ξ) = Real.exp (L_k + θ * ξ) * Real.exp ((1 - θ) * ξ) by
          rw [← Real.exp_add]; congr 1; ring]; ring
    have hξ : |ξ| ≤ δ := abs_trinomialLogIncrement_le r σ (T / (n : ℝ)) c k w
    have hexp_b : ∀ s : ℝ, |s| ≤ 1 → |Real.exp (s * ξ) - 1| ≤ 2 * δ := fun s hs ↦ by
      refine (abs_exp_sub_one_le_two_mul (by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hξ.trans hδ))).trans ?_
      rw [abs_mul]; linarith [mul_le_of_le_one_left (abs_nonneg ξ) hs]
    have hcomb : |(1 - θ) * (Real.exp (-θ * ξ) - 1) + θ * (Real.exp ((1 - θ) * ξ) - 1)| ≤
        2 * δ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ_le), abs_of_nonneg hθ_nn]
      have hb1 := hexp_b (-θ) (by rw [abs_neg, abs_of_nonneg hθ_nn]; exact hθ_le)
      have hb2 := hexp_b (1 - θ) (by rw [abs_of_nonneg (sub_nonneg.mpr hθ_le)]; linarith)
      nlinarith
    rw [hdiff, abs_mul, abs_of_pos (trinomialPricePath_pos S₀ r σ T c hT n w t)]
    have hnorm : trinomialPricePath S₀ r σ T c hT n w t ≤
        ‖trinomialPricePath S₀ r σ T c hT n w‖ := by
      have hle := ContinuousMap.norm_coe_le_norm (trinomialPricePath S₀ r σ T c hT n w) t
      rw [Real.norm_eq_abs] at hle; exact (le_abs_self _).trans hle
    exact (mul_le_mul_of_nonneg_left hcomb (trinomialPricePath_pos S₀ r σ T c hT n w t).le).trans
      ((mul_le_mul_of_nonneg_right hnorm (mul_nonneg zero_le_two hδ_nn)).trans_eq (by ring))

/-- **Functional weak convergence of piecewise-linear trinomial stock price paths to GBM**. -/
theorem tendstoInDistribution_trinomialLinearPricePath {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    TendstoInDistribution (trinomialLinearPricePath S₀ r σ T c hT) atTop
      (gbmHorizonPath S₀ r σ T B hcont) (fun _ ↦ P_inf c hc) P' := by
  let X := trinomialPricePath S₀ r σ T c hT
  let Y := trinomialLinearPricePath S₀ r σ T c hT
  have hX := tendstoInDistribution_trinomialPricePath
    (S₀ := S₀) (r := r) (σ := σ) hS₀ hT hc hB hcont
  let δ : ℕ → ℝ := fun n ↦
    |(r - σ ^ 2 / 2) * (T / (n : ℝ))| + |σ * Real.sqrt (c * (T / (n : ℝ)))|
  have hδ_tend : Tendsto δ atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ ↦ T / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [δ] using ((ht.const_mul (r - σ ^ 2 / 2)).abs).add
      ((((ht.const_mul c).sqrt).const_mul σ).abs)
  have hsmul_tend : TendstoInDistribution (fun n w ↦ (2 * δ n) • ‖X n w‖) atTop
      (fun ω' ↦ (0 : ℝ) • ‖gbmHorizonPath S₀ r σ T B hcont ω'‖) (fun _ ↦ P_inf c hc) P' := by
    refine (hX.continuous_comp continuous_norm).smul_of_tendsto_measure_abs_sub_ge
      (fun _ ↦ aemeasurable_const) fun ε hε ↦ ?_
    refine tendsto_const_nhds.congr' (((tendsto_order.1
      ((hδ_tend.const_mul 2).sub_const 0).abs).2 ε (by simpa using hε)).mono fun n hn ↦ ?_)
    have hempty : {w : ℕ → Fin 3 | ε ≤ |2 * δ n - 0|} = ∅ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hn
    dsimp only; rw [hempty, measure_empty]
  have hR_tend : ∀ ε > 0, Tendsto (fun n ↦ (P_inf c hc) {w | ε ≤ ‖Y n w - X n w‖})
      atTop (𝓝 0) := by
    intro ε hε
    have h_closed : IsClosed {x : ℝ | ε ≤ |x|} := isClosed_le continuous_const continuous_abs
    have h_limsup : Filter.limsup (fun n ↦
        (((P_inf c hc).map (fun w ↦ (2 * δ n) • ‖X n w‖) : Measure ℝ) {x : ℝ | ε ≤ |x|}))
        atTop ≤
        (P'.map (fun ω' ↦ (0 : ℝ) • ‖gbmHorizonPath S₀ r σ T B hcont ω'‖)) {x : ℝ | ε ≤ |x|} :=
      ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hsmul_tend.tendsto h_closed
    have h_dirac : (P'.map (fun ω' ↦ (0 : ℝ) • ‖gbmHorizonPath S₀ r σ T B hcont ω'‖))
        {x : ℝ | ε ≤ |x|} = 0 := by
      rw [show (fun ω' ↦ (0 : ℝ) • ‖gbmHorizonPath S₀ r σ T B hcont ω'‖) = fun _ ↦ (0 : ℝ) by
          ext; simp, Measure.map_const, measure_univ, one_smul,
        Measure.dirac_apply' _ h_closed.measurableSet]
      exact Set.indicator_of_notMem
        (by simp only [Set.mem_ofPred_eq, abs_zero, not_le]; exact hε) 1
    rw [h_dirac] at h_limsup
    have h_le : (fun n ↦ (P_inf c hc) {w | ε ≤ ‖Y n w - X n w‖}) ≤ᶠ[atTop]
        (fun n ↦ ((P_inf c hc).map (fun w ↦ (2 * δ n) • ‖X n w‖)) {x : ℝ | ε ≤ |x|}) := by
      refine ((eventually_ge_atTop 1).and
        ((tendsto_order.1 hδ_tend).2 (1 / 2) (by norm_num))).mono fun n ⟨hn1, hn2⟩ ↦ ?_
      dsimp only
      have hfn_meas : Measurable (fun w : ℕ → Fin 3 ↦ (2 * δ n) • ‖X n w‖) :=
        ((measurable_trinomialPricePath S₀ r σ T c hT n).norm).const_smul (2 * δ n)
      rw [Measure.map_apply hfn_meas h_closed.measurableSet]
      refine measure_mono fun w hw ↦ ?_
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, smul_eq_mul] at hw ⊢
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (add_nonneg (abs_nonneg _) (abs_nonneg _))) (norm_nonneg _))]
      exact hw.trans (norm_trinomialLinearPricePath_sub_trinomialPricePath_le hS₀ hT hn1 hn2.le w)
    exact tendsto_of_le_liminf_of_limsup_le bot_le ((Filter.limsup_le_limsup h_le).trans h_limsup)
  have hadd := hX.add_of_tendsto_measure_norm_ge
    (fun n ↦ ((measurable_trinomialLinearPricePath S₀ r σ T c hT n).sub
      (measurable_trinomialPricePath S₀ r σ T c hT n)).aemeasurable) hR_tend
  rwa [show (fun i ω ↦ X i ω + (Y i - X i) ω) = Y from by ext; simp [X, Y]] at hadd

/-- **Finite-dimensional `evalFinset` convergence `(\mathcal{C}_1)`** for `trinomialPricePath`. -/
theorem tendstoInDistribution_evalFinset_trinomialPricePath {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (I : Finset (Set.Icc (0 : ℝ) T)) :
    TendstoInDistribution (fun n ↦ ContinuousMap.evalFinset I ∘ trinomialPricePath S₀ r σ T c hT n)
      atTop (ContinuousMap.evalFinset I ∘ gbmHorizonPath S₀ r σ T B hcont)
      (fun _ ↦ P_inf c hc) P' :=
  (tendstoInDistribution_trinomialPricePath (S₀ := S₀) (r := r) (σ := σ)
    hS₀ hT hc hB hcont).continuous_comp (ContinuousMap.continuous_evalFinset I)

/-- **Finite-dimensional `evalFinset` convergence `(\mathcal{C}_1)`** for
`trinomialLinearPricePath`. -/
theorem tendstoInDistribution_evalFinset_trinomialLinearPricePath {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) (I : Finset (Set.Icc (0 : ℝ) T)) :
    TendstoInDistribution
      (fun n ↦ ContinuousMap.evalFinset I ∘ trinomialLinearPricePath S₀ r σ T c hT n)
      atTop (ContinuousMap.evalFinset I ∘ gbmHorizonPath S₀ r σ T B hcont)
      (fun _ ↦ P_inf c hc) P' :=
  (tendstoInDistribution_trinomialLinearPricePath (S₀ := S₀) (r := r) (σ := σ)
    hS₀ hT hc hB hcont).continuous_comp (ContinuousMap.continuous_evalFinset I)

/-- **Finite-dimensional `naturalProjection` convergence `(\mathcal{C}_1)`**
(`Nohrouzianetal.tex:595-598`) for `trinomialPricePath`. -/
theorem tendstoInDistribution_naturalProjection_trinomialPricePath {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω'))
    {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T) :
    TendstoInDistribution
      (fun n w ↦ naturalProjection t (trinomialPricePath S₀ r σ T c hT n w))
      atTop (fun ω' ↦ naturalProjection t (gbmHorizonPath S₀ r σ T B hcont ω'))
      (fun _ ↦ P_inf c hc) P' :=
  (tendstoInDistribution_trinomialPricePath (S₀ := S₀) (r := r) (σ := σ)
    hS₀ hT hc hB hcont).continuous_comp (continuous_naturalProjection t)

/-- **Finite-dimensional `naturalProjection` convergence `(\mathcal{C}_1)`**
(`Nohrouzianetal.tex:595-598`) for `trinomialLinearPricePath`. -/
theorem tendstoInDistribution_naturalProjection_trinomialLinearPricePath {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω'))
    {k : ℕ} (t : Fin k → Set.Icc (0 : ℝ) T) :
    TendstoInDistribution
      (fun n w ↦ naturalProjection t (trinomialLinearPricePath S₀ r σ T c hT n w))
      atTop (fun ω' ↦ naturalProjection t (gbmHorizonPath S₀ r σ T B hcont ω'))
      (fun _ ↦ P_inf c hc) P' :=
  (tendstoInDistribution_trinomialLinearPricePath (S₀ := S₀) (r := r) (σ := σ)
    hS₀ hT hc hB hcont).continuous_comp (continuous_naturalProjection t)

private lemma modulus_tight_of_tendsto {c : ℝ} (hc : 1 ≤ c) {T : ℝ} (hT : 0 < T)
    {F : ℕ → (ℕ → Fin 3) → C(Set.Icc (0 : ℝ) T, ℝ)} (hF_meas : ∀ n, Measurable (F n))
    {L : (ℕ → C(unitInterval, ℝ)) → C(Set.Icc (0 : ℝ) T, ℝ)}
    (hconv : TendstoInDistribution F atTop L (fun _ ↦ P_inf c hc)
      ProbabilityTheory.stdWienerInfinitePi) :
    ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ,
      (P_inf c hc) {w | η ≤ (F n w).modulusOfContinuity δ} ≤ ε := by
  have hmod := (MeasureTheory.isTightMeasureSet_continuousMap_Icc_iff_eval_left_and_modulus
    hT.le).mp (TauCeti.isTightMeasureSet_range_of_tendsto hconv.tendsto) |>.2
  intro η hη ε hε; obtain ⟨δ, hδ, hbound⟩ := hmod η hη ε hε
  refine ⟨δ, hδ, fun n ↦ ?_⟩
  have hP := hbound ((P_inf c hc).map (F n)) ⟨n, rfl⟩
  rwa [Measure.map_apply (hF_meas n)
    (isClosed_le continuous_const (ContinuousMap.continuous_modulusOfContinuity δ)).measurableSet]
    at hP

private lemma tendsto_limsup_modulusOfContinuity_of_tight {c : ℝ} (hc : 1 ≤ c) {T : ℝ}
    {F : ℕ → (ℕ → Fin 3) → C(Set.Icc (0 : ℝ) T, ℝ)}
    (htight : ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ,
      (P_inf c hc) {w | η ≤ (F n w).modulusOfContinuity δ} ≤ ε) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun δ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦ (P_inf c hc) {w | ε ≤ (F n w).modulusOfContinuity δ}) atTop)
        (𝓝[>] 0) (𝓝 0) := by
  intro ε hε; rw [tendsto_order]
  refine ⟨fun b hb ↦ (not_lt_zero hb).elim, fun η hη ↦ ?_⟩
  let η' : ℝ≥0∞ := min (η / 2) (1 / 2)
  have hη'_pos : 0 < η' := lt_min (ENNReal.div_pos hη.ne' (by norm_num)) (by norm_num)
  have hη'_lt : η' < η := by
    rcases eq_or_ne η ⊤ with rfl | htop
    · simp [η']
    · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hη.ne' htop)
  obtain ⟨δ₀, hδ₀, hbound⟩ := htight ε hε η' hη'_pos
  refine mem_nhdsWithin.mpr ⟨Set.Iio δ₀, isOpen_Iio, hδ₀, fun δ ⟨hδ_lt, _⟩ ↦ ?_⟩
  have hle : Filter.limsup (fun n : ℕ ↦ (P_inf c hc) {w | ε ≤ (F n w).modulusOfContinuity δ})
      atTop ≤ η' := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) (.of_forall fun n ↦ ?_)
    refine (measure_mono fun w hw ↦ ?_).trans (hbound n)
    exact le_trans hw ((F n w).modulusOfContinuity_mono hδ_lt.le)
  exact hle.trans_lt hη'_lt

/-- **Uniform Billingsley modulus-of-continuity tightness** for `trinomialPricePath`. -/
theorem trinomialPricePath_modulus_tight {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c) :
    ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ,
      (P_inf c hc) {w | η ≤ (trinomialPricePath S₀ r σ T c hT n w).modulusOfContinuity δ} ≤ ε :=
  modulus_tight_of_tendsto hc hT (measurable_trinomialPricePath S₀ r σ T c hT)
    (tendstoInDistribution_trinomialPricePath (S₀ := S₀) (r := r) (σ := σ) hS₀ hT hc
      ProbabilityTheory.isBrownianReal_gluedWienerProcess
      ProbabilityTheory.continuous_gluedWienerProcess)

/-- **Uniform Billingsley modulus-of-continuity tightness** for `trinomialLinearPricePath`. -/
theorem trinomialLinearPricePath_modulus_tight {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c) :
    ∀ η > 0, ∀ ε > 0, ∃ δ > 0, ∀ n : ℕ,
      (P_inf c hc)
        {w | η ≤ (trinomialLinearPricePath S₀ r σ T c hT n w).modulusOfContinuity δ} ≤ ε :=
  modulus_tight_of_tendsto hc hT (measurable_trinomialLinearPricePath S₀ r σ T c hT)
    (tendstoInDistribution_trinomialLinearPricePath (S₀ := S₀) (r := r) (σ := σ) hS₀ hT hc
      ProbabilityTheory.isBrownianReal_gluedWienerProcess
      ProbabilityTheory.continuous_gluedWienerProcess)

/-- **Condition `(\mathcal{C}_2)` (`Nohrouzianetal.tex:599-602`)** for `trinomialPricePath`:
`lim_{δ ↓ 0} limsup_{n → ∞} P_inf {g(S^n, δ) ≥ ε} = 0` for every `ε > 0`. -/
theorem tendsto_limsup_modulusOfContinuity_trinomialPricePath {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun δ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦
          (P_inf c hc)
            {w | ε ≤ (trinomialPricePath S₀ r σ T c hT n w).modulusOfContinuity δ}) atTop)
        (𝓝[>] 0) (𝓝 0) :=
  tendsto_limsup_modulusOfContinuity_of_tight hc
    (trinomialPricePath_modulus_tight (S₀ := S₀) (r := r) (σ := σ) hS₀ hT hc)

/-- **Condition `(\mathcal{C}_2)` (`Nohrouzianetal.tex:599-602`)** for `trinomialLinearPricePath`:
`lim_{δ ↓ 0} limsup_{n → ∞} P_inf {g(S^n, δ) ≥ ε} = 0` for every `ε > 0`. -/
theorem tendsto_limsup_modulusOfContinuity_trinomialLinearPricePath {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun δ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦
          (P_inf c hc)
            {w | ε ≤ (trinomialLinearPricePath S₀ r σ T c hT n w).modulusOfContinuity δ}) atTop)
        (𝓝[>] 0) (𝓝 0) :=
  tendsto_limsup_modulusOfContinuity_of_tight hc
    (trinomialLinearPricePath_modulus_tight (S₀ := S₀) (r := r) (σ := σ) hS₀ hT hc)

/-- **Relative compactness (`Nohrouzianetal.tex:582-583`)** of `trinomialPriceMeasure`. -/
theorem isRelativelyCompactProbFamily_trinomialPriceMeasure {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c) :
    IsRelativelyCompactProbFamily (Set.range (trinomialPriceMeasure S₀ r σ T c hT hc)) := by
  rw [isRelativelyCompactProbFamily_iff_isTightMeasureSet]
  have himg : (((↑) : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ) →
      Measure C(Set.Icc (0 : ℝ) T, ℝ)) ''
      Set.range (trinomialPriceMeasure S₀ r σ T c hT hc)) =
      Set.range fun n ↦ (P_inf c hc).map (trinomialPricePath S₀ r σ T c hT n) := by
    ext μ; simp only [Set.mem_image, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨n, rfl⟩, rfl⟩
              exact ⟨n, (coe_trinomialPriceMeasure _ _ _ _ _ _ _ _).symm⟩,
      by rintro ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, coe_trinomialPriceMeasure _ _ _ _ _ _ _ _⟩⟩
  have htight := TauCeti.isTightMeasureSet_range_of_tendsto
    (tendstoInDistribution_trinomialPricePath (S₀ := S₀) (r := r) (σ := σ) hS₀ hT hc
      ProbabilityTheory.isBrownianReal_gluedWienerProcess
      ProbabilityTheory.continuous_gluedWienerProcess).tendsto
  simp only [ProbabilityMeasure.coe_mk] at htight
  rwa [himg]

/-- **Relative compactness (`Nohrouzianetal.tex:582-583`)** of `trinomialLinearPriceMeasure`. -/
theorem isRelativelyCompactProbFamily_trinomialLinearPriceMeasure {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c) :
    IsRelativelyCompactProbFamily (Set.range (trinomialLinearPriceMeasure S₀ r σ T c hT hc)) := by
  rw [isRelativelyCompactProbFamily_iff_isTightMeasureSet]
  have himg : (((↑) : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ) →
      Measure C(Set.Icc (0 : ℝ) T, ℝ)) ''
      Set.range (trinomialLinearPriceMeasure S₀ r σ T c hT hc)) =
      Set.range fun n ↦ (P_inf c hc).map (trinomialLinearPricePath S₀ r σ T c hT n) := by
    ext μ; simp only [Set.mem_image, Set.mem_range]
    exact ⟨by rintro ⟨_, ⟨n, rfl⟩, rfl⟩
              exact ⟨n, (coe_trinomialLinearPriceMeasure _ _ _ _ _ _ _ _).symm⟩,
      by rintro ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, coe_trinomialLinearPriceMeasure _ _ _ _ _ _ _ _⟩⟩
  have htight := TauCeti.isTightMeasureSet_range_of_tendsto
    (tendstoInDistribution_trinomialLinearPricePath (S₀ := S₀) (r := r) (σ := σ) hS₀ hT hc
      ProbabilityTheory.isBrownianReal_gluedWienerProcess
      ProbabilityTheory.continuous_gluedWienerProcess).tendsto
  simp only [ProbabilityMeasure.coe_mk] at htight
  rwa [himg]

/-- **Black's forward-rate trinomial convergence (`r = 0`, `Nohrouzianetal.tex:790-800`)**. -/
theorem tendstoInDistribution_blackTrinomialPricePath {F₀ σ T c : ℝ}
    (hF₀ : 0 < F₀) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    TendstoInDistribution (blackTrinomialPricePath F₀ σ T c hT) atTop
      (forwardGbmHorizonPath F₀ σ T B hcont) (fun _ ↦ P_inf c hc) P' := by
  have h1 : blackTrinomialPricePath F₀ σ T c hT = trinomialPricePath F₀ 0 σ T c hT :=
    funext fun n ↦ funext fun w ↦ blackTrinomialPricePath_def F₀ σ T c hT n w
  have h2 : forwardGbmHorizonPath F₀ σ T B hcont = gbmHorizonPath F₀ 0 σ T B hcont :=
    funext fun ω' ↦ forwardGbmHorizonPath_def F₀ σ T B hcont ω'
  rw [h1, h2]
  exact tendstoInDistribution_trinomialPricePath (S₀ := F₀) (r := 0) (σ := σ) hF₀ hT hc hB hcont

/-- **Black's forward-rate piecewise-linear trinomial convergence (`r = 0`)**. -/
theorem tendstoInDistribution_blackTrinomialLinearPricePath {F₀ σ T c : ℝ}
    (hF₀ : 0 < F₀) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    TendstoInDistribution (blackTrinomialLinearPricePath F₀ σ T c hT) atTop
      (forwardGbmHorizonPath F₀ σ T B hcont) (fun _ ↦ P_inf c hc) P' := by
  have h1 : blackTrinomialLinearPricePath F₀ σ T c hT = trinomialLinearPricePath F₀ 0 σ T c hT :=
    funext fun n ↦ funext fun w ↦ blackTrinomialLinearPricePath_def F₀ σ T c hT n w
  have h2 : forwardGbmHorizonPath F₀ σ T B hcont = gbmHorizonPath F₀ 0 σ T B hcont :=
    funext fun ω' ↦ forwardGbmHorizonPath_def F₀ σ T B hcont ω'
  rw [h1, h2]
  exact tendstoInDistribution_trinomialLinearPricePath
    (S₀ := F₀) (r := 0) (σ := σ) hF₀ hT hc hB hcont

/-- **Degree-5 cubature Black forward-rate convergence (`c = 3`, `r = 0`)**. -/
theorem tendstoInDistribution_cubatureBlackTrinomialPricePath {F₀ σ T : ℝ}
    (hF₀ : 0 < F₀) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    TendstoInDistribution (blackTrinomialPricePath F₀ σ T 3 hT) atTop
      (forwardGbmHorizonPath F₀ σ T B hcont) (fun _ ↦ cubatureInfMeasure) P' := by
  have hconv := tendstoInDistribution_blackTrinomialPricePath (F₀ := F₀) (σ := σ)
    hF₀ hT (by norm_num : (1 : ℝ) ≤ 3) hB hcont
  refine ⟨hconv.1, hconv.2, ?_⟩
  exact hconv.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective (by
    simp only [ProbabilityMeasure.coe_mk, cubatureInfMeasure_def])

end FunctionalConvergenceAndTightness

end Papers.arxiv_2204_10692
