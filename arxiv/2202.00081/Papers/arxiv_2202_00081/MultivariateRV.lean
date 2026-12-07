module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v3),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.RegularVariation
public import PaperLib.Probability.AffineRecurrence.Basic
public import Papers.arxiv_2202_00081.BellmanSeriesMRV
public import Papers.arxiv_2202_00081.ContinuityCounterexample
public import Papers.arxiv_2202_00081.CouplingAndMultivariate

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Multivariate Regular Variation for Fixed Points of Coupled Bellman Operators

This module formalizes the logarithmic moment consequence of regular variation with negative tail
index and Theorem 5 (`\label{thm:regulary_varying_tails_multivariate_general}`) from Section 3.3
of Julian Gerstenberg, Ralph Neininger, and Denis Spiegel, *On solutions of the distributional
Bellman equation* (`arXiv:2202.00081v3`), using standard Lean axioms:

1. **Integrability of `logPlus` from regular variation of index $-\alpha < 0$**:
   `integrable_logPlus_norm_of_isRegularlyVarying_neg` and
   `integrable_logPlus_coord_of_isMultivariateRegularlyVarying`.
2. **Multivariate regular variation of fixed points
   (`\label{thm:regulary_varying_tails_multivariate_general}`)**:
   `unique_fixedPoint_of_isMultivariateRegularlyVarying`,
   `isMultivariateRegularlyVarying_fixedPoint`, `tendsto_fixedPoint_continuity_set_div`
   (repaired `\eqref{eq:formula}`), `tendsto_fixedPoint_norm_div`,
   `isEquivalent_fixedPoint_norm_tail` (`\eqref{eq:asymptotic}`), and the bundled Theorem 5
   statement `exists_unique_fixedPoint_isMultivariateRegularlyVarying`.
3. **Counterexample on $\mu_{\mathbf{R}}$-continuity sets for fixed points**:
   `counterexample_fixedPoint_mrv_continuity_set`, connecting
   `counterexample_formula_for_mrv_continuity_set` to fixed points of `multivariateBellmanOp` and
   showing why `\eqref{eq:formula}` requires $\mu_{\mathbf{G}}(\partial C) = 0$ rather than
   $\mu_{\mathbf{R}}(\partial C) = 0$.

## Source correspondence

- `on_solutions_to_distributional_bellmann_equations_arxiv.tex`
  (Section 3.3, `\label{sec:regularly_varying_tails}`,
  `\label{thm:regulary_varying_tails_multivariate_general}`, `\label{eq:formula}`,
  `\label{eq:asymptotic}`, `arXiv:2202.00081v3`).

## Formalization notes

- As documented in `Papers.«arxiv-2202.00081».BellmanSeriesMRV` and
  `Papers.«arxiv-2202.00081».ContinuityCounterexample`, `\eqref{eq:formula}` in Theorem 5
  requires $C$ to be a continuity set of the return limit measure $\mu_{\mathbf{G}}$ (i.e.,
  $\mu_{\mathbf{G}}(\partial C) = 0$, equivalently
  $\mathbb{E}[\mu_{\mathbf{R}}((\prod_{s=0}^{t-1} \mathbf{J}^{(s)})^{-1}(\partial C))] = 0$ for all
  $t \in \mathbb{N}$), rather than merely $\mu_{\mathbf{R}}(\partial C) = 0$.
-/

public section

open Filter Function MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped Asymptotics BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_00081

/-! ### 1. Integrability of `logPlus` from Regular Variation of Index `-α < 0` -/

section LogPlusIntegrability

private lemma logPlus_mono : Monotone logPlus := by
  intro x y hxy
  rw [logPlus_eq_log_max, logPlus_eq_log_max]
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right x 1))
    (max_le_max_right 1 hxy)

private lemma lt_logPlus_iff_exp_lt {t x : ℝ} (ht : 0 < t) :
    t < logPlus x ↔ Real.exp t < x := by
  constructor
  · intro h
    have hx1 : ¬ (x ≤ 1) := by
      intro hle
      rw [logPlus_eq_zero_of_le_one hle] at h
      exact lt_asymm ht h
    have hgt1 : 1 < x := lt_of_not_ge hx1
    rw [logPlus_eq_of_one_le hgt1.le] at h
    exact (Real.lt_log_iff_exp_lt (zero_lt_one.trans hgt1)).mp h
  · intro h
    have hgt1 : 1 < x := (Real.one_lt_exp_iff.mpr ht).trans h
    rw [logPlus_eq_of_one_le hgt1.le]
    exact (Real.lt_log_iff_exp_lt (zero_lt_one.trans hgt1)).mpr h

/-- If $V$ is a random element in a normed group whose upper radial tail
$x \mapsto P.\mathrm{real}\{\omega \mid x < \|V(\omega)\|\}$ is regularly varying of negative index
$-\alpha < 0$ under a finite measure $P$, then $\omega \mapsto \log^+ \|V(\omega)\|$ is
$P$-integrable. -/
theorem integrable_logPlus_norm_of_isRegularlyVarying_neg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {V : Ω → E} (hV : AEMeasurable V P)
    {α : ℝ} (hα : 0 < α)
    (hRV : Asymptotics.IsRegularlyVarying (fun x ↦ P.real {ω | x < ‖V ω‖}) (-α)) :
    Integrable (fun ω ↦ logPlus ‖V ω‖) P := by
  have hlogV_aem : AEMeasurable (fun ω ↦ logPlus ‖V ω‖) P :=
    continuous_logPlus.measurable.comp_aemeasurable hV.norm
  refine ⟨hlogV_aem.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω ↦ logPlus_nonneg ‖V ω‖),
    lintegral_eq_lintegral_meas_lt P (Eventually.of_forall fun ω ↦ logPlus_nonneg ‖V ω‖) hlogV_aem]
  let f : ℝ → ℝ := fun x ↦ P.real {ω | x < ‖V ω‖}
  have hf_anti : Antitone f := fun x y hxy ↦
    measureReal_mono (fun _ hω ↦ lt_of_le_of_lt hxy hω) (measure_ne_top P _)
  obtain ⟨A, hA_pos, T, hT_pos, hf_pos, hpot⟩ :=
    hRV.hasPotterBound hf_anti.measurable (α / 2) (half_pos hα)
  let t₀ : ℝ := max 0 (Real.log T)
  let C : ℝ := max (P.real Set.univ * Real.exp ((α / 2) * t₀))
    (A * f T * T ^ (α / 2))
  have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
      P {ω | t < logPlus ‖V ω‖} ≤ ENNReal.ofReal (C * Real.exp (-(α / 2) * t)) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hset_eq : {ω | t < logPlus ‖V ω‖} = {ω | Real.exp t < ‖V ω‖} := by
      ext ω; exact lt_logPlus_iff_exp_lt ht_pos
    rw [hset_eq, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases ht_le : t ≤ t₀
    · have hexp_le : 1 ≤ Real.exp ((α / 2) * (t₀ - t)) :=
        Real.one_le_exp (mul_nonneg (half_pos hα).le (sub_nonneg.mpr ht_le))
      calc f (Real.exp t)
          ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top P _)
        _ ≤ P.real Set.univ * Real.exp ((α / 2) * (t₀ - t)) :=
            le_mul_of_one_le_right measureReal_nonneg hexp_le
        _ = (P.real Set.univ * Real.exp ((α / 2) * t₀)) * Real.exp (-(α / 2) * t) := by
            rw [show (α / 2) * (t₀ - t) = (α / 2) * t₀ + -(α / 2) * t by ring,
              Real.exp_add, mul_assoc]
        _ ≤ C * Real.exp (-(α / 2) * t) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · have ht_gt : t₀ < t := lt_of_not_ge ht_le
      have hlogT_lt : Real.log T < t := lt_of_le_of_lt (le_max_right 0 (Real.log T)) ht_gt
      have hT_le_exp : T ≤ Real.exp t := ((Real.log_lt_iff_lt_exp hT_pos).mp hlogT_lt).le
      have hratio_ge1 : 1 ≤ Real.exp t / T := (one_le_div hT_pos).mpr hT_le_exp
      have hpot_t := hpot T le_rfl (Real.exp t) hT_le_exp
      rw [div_le_iff₀ (hf_pos T le_rfl)] at hpot_t
      have hmax_eq : max ((Real.exp t / T) ^ (α / 2)) ((Real.exp t / T) ^ (-(α / 2))) =
          (Real.exp t / T) ^ (α / 2) :=
        max_eq_left (Real.rpow_le_rpow_of_exponent_le hratio_ge1 (by linarith))
      rw [hmax_eq] at hpot_t
      have hexp_simpl : A * (Real.exp t / T) ^ (-α) * (Real.exp t / T) ^ (α / 2) * f T =
          (A * f T * T ^ (α / 2)) * Real.exp (-(α / 2) * t) := by
        have hpos_div : 0 < Real.exp t / T := div_pos (Real.exp_pos t) hT_pos
        calc A * (Real.exp t / T) ^ (-α) * (Real.exp t / T) ^ (α / 2) * f T
            = A * f T * ((Real.exp t / T) ^ (-α) * (Real.exp t / T) ^ (α / 2)) := by ring
          _ = A * f T * (Real.exp t / T) ^ (-α + α / 2) := by
              rw [← Real.rpow_add hpos_div]
          _ = A * f T * (Real.exp t / T) ^ (-(α / 2)) := by
              congr 2; ring
          _ = A * f T * ((Real.exp t) ^ (-(α / 2)) / T ^ (-(α / 2))) := by
              rw [Real.div_rpow (Real.exp_pos t).le hT_pos.le]
          _ = (A * f T * T ^ (α / 2)) * Real.exp (-(α / 2) * t) := by
              rw [Real.rpow_neg hT_pos.le, div_inv_eq_mul, ← Real.exp_mul,
                mul_comm t (-(α / 2))]
              ring
      rw [hexp_simpl] at hpot_t
      exact hpot_t.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  have hint_exp : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(α / 2) * t)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(α / 2) < 0) 0).const_mul C
  exact lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioi hbound) hint_exp.setLIntegral_lt_top

/-- If the reward vector $\mathbf{R} = (R_1, \dots, R_d)^T$ under `jointLaw` is multivariate
regularly varying with index $\alpha > 0$, then every coordinate $R_i$ satisfies
$\mathbb{E}[\log^+ |R_i|] < \infty$ under `couplingMarginals jointLaw i`. -/
theorem integrable_logPlus_coord_of_isMultivariateRegularlyVarying {d : ℕ}
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α) (i : Fin d) :
    Integrable (fun p : ℝ × Fin d ↦ logPlus |p.1|)
      (couplingMarginals jointLaw i : Measure (ℝ × Fin d)) := by
  let R_vec : (Fin d → ℝ × Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun rj ↦ WithLp.toLp 2 (fun k ↦ (rj k).1)
  have hR_meas : Measurable R_vec :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k))
  have hint_norm : Integrable (fun rj ↦ logPlus ‖R_vec rj‖) (jointLaw : Measure _) :=
    integrable_logPlus_norm_of_isRegularlyVarying_neg (jointLaw : Measure _)
      hR_meas.aemeasurable hMRV.α_pos hMRV.isRegularlyVarying_norm
  have hcoord_meas : Measurable (fun rj : Fin d → ℝ × Fin d ↦ logPlus |(rj i).1|) :=
    continuous_logPlus.measurable.comp
      (continuous_abs.measurable.comp (measurable_fst.comp (measurable_pi_apply i)))
  have hint_coord : Integrable (fun rj : Fin d → ℝ × Fin d ↦ logPlus |(rj i).1|)
      (jointLaw : Measure _) := by
    refine hint_norm.mono' hcoord_meas.aestronglyMeasurable (Eventually.of_forall fun rj ↦ ?_)
    rw [Real.norm_of_nonneg (logPlus_nonneg _)]
    exact logPlus_mono (by simpa [R_vec, Real.norm_eq_abs] using PiLp.norm_apply_le (R_vec rj) i)
  rw [couplingMarginals_apply, ProbabilityMeasure.toMeasure_map jointLaw]
  exact (integrable_map_measure
    ((continuous_logPlus.measurable.comp
      (continuous_abs.measurable.comp measurable_fst)).aestronglyMeasurable)
    (measurable_pi_apply i).aemeasurable).mpr hint_coord

end LogPlusIntegrability

/-! ### 2. Multivariate Regular Variation of Fixed Points (Theorem 5) -/

section TheoremFive

private lemma measurable_evalOnUnitDirection {d : ℕ}
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ) :
    Measurable (evalOnUnitDirection f) := by
  have h_eq : evalOnUnitDirection f = fun v : EuclideanSpace ℝ (Fin d) ↦
      if hv : v ≠ 0 then
        f ⟨‖v‖⁻¹ • v, by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
      else 0 := funext fun v ↦ evalOnUnitDirection_def f v
  rw [h_eq]
  have hcont : Continuous (fun v : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0} ↦
      f ⟨‖(v : EuclideanSpace ℝ (Fin d))‖⁻¹ • (v : EuclideanSpace ℝ (Fin d)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr v.2)]⟩) :=
    f.continuous.comp (Continuous.codRestrict
      ((continuous_subtype_val.norm.inv₀ fun v ↦ norm_ne_zero_iff.mpr v.2).smul
        continuous_subtype_val) _)
  exact Measurable.dite hcont.measurable measurable_const isOpen_ne.measurableSet

private lemma couplingProcessMeasure_tail_eq {d : ℕ}
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) (x : ℝ) :
    (couplingProcessMeasure jointLaw).real {ω | x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖} =
      (jointLaw : Measure (Fin d → ℝ × Fin d)).real
        {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖} := by
  let φ : (Fin d → ℝ × Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)
  have hφ : Measurable φ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hpre : {ω : CouplingProcessSpace d | x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖} =
      (fun ω : CouplingProcessSpace d ↦ ω 0) ⁻¹' {rj | x < ‖φ rj‖} := by
    ext ω; simp [φ, couplingRJ_apply]
  have hmap := (hasLaw_couplingCoord jointLaw 0).map_eq
  rw [hpre, measureReal_def, ← Measure.map_apply (measurable_pi_apply 0)
    (measurableSet_lt measurable_const hφ.norm), hmap, measureReal_def]

private lemma couplingProcessMeasure_setIntegral_eq {d : ℕ}
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d))
    (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ)
    (y : ℝ) :
    (∫ ω in {ω : CouplingProcessSpace d | y < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖},
      evalOnUnitDirection f (WithLp.toLp 2 (couplingRJ 0 ω).1)
        ∂couplingProcessMeasure jointLaw) =
    ∫ rj in {rj : Fin d → ℝ × Fin d | y < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖},
      evalOnUnitDirection f (WithLp.toLp 2 (fun i ↦ (rj i).1))
        ∂(jointLaw : Measure (Fin d → ℝ × Fin d)) := by
  let φ : (Fin d → ℝ × Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)
  have hφ : Measurable φ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hS : MeasurableSet {rj : Fin d → ℝ × Fin d | y < ‖φ rj‖} :=
    measurableSet_lt measurable_const hφ.norm
  have hset_eq : {ω : CouplingProcessSpace d | y < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖} =
      {ω : CouplingProcessSpace d | y < ‖φ (ω 0)‖} := by
    ext ω; simp [φ, couplingRJ_apply]
  have hmap := (hasLaw_couplingCoord jointLaw 0).map_eq
  rw [hset_eq]
  simp_rw [couplingRJ_apply]
  change ∫ ω in (fun ω : CouplingProcessSpace d ↦ ω 0) ⁻¹' {rj | y < ‖φ rj‖},
      (evalOnUnitDirection f ∘ φ) (ω 0) ∂couplingProcessMeasure jointLaw =
    ∫ rj in {rj | y < ‖φ rj‖}, (evalOnUnitDirection f ∘ φ) rj
      ∂(jointLaw : Measure (Fin d → ℝ × Fin d))
  conv_rhs => rw [← hmap]
  exact (setIntegral_map hS
    ((measurable_evalOnUnitDirection f).comp hφ).aestronglyMeasurable
    (measurable_pi_apply 0).aemeasurable).symm

private lemma couplingRJ_fst_isMultivariateRegularlyVarying {d : ℕ}
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α) :
    IsMultivariateRegularlyVarying (couplingProcessMeasure jointLaw)
      (fun ω ↦ WithLp.toLp 2 (couplingRJ 0 ω).1) α := by
  rcases hMRV with ⟨hα, hRV, P_Θ, hP_Θ, hSpec⟩
  refine ⟨hα, hRV.congr (Eventually.of_forall fun x ↦
    (couplingProcessMeasure_tail_eq jointLaw x).symm), P_Θ, hP_Θ, fun s hs f ↦ ?_⟩
  exact (hSpec s hs f).congr fun x ↦ by
    dsimp only
    rw [couplingProcessMeasure_setIntegral_eq, couplingProcessMeasure_tail_eq]

private lemma couplingRJ_fst_spectral_limit {d : ℕ}
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦
          (∫ rj in {rj | s * x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖},
            evalOnUnitDirection f (WithLp.toLp 2 (fun i ↦ (rj i).1))
              ∂(jointLaw : Measure (Fin d → ℝ × Fin d))) /
          (jointLaw : Measure (Fin d → ℝ × Fin d)).real
            {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖})
          atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ))) :
    ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦
          (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖},
            evalOnUnitDirection f (WithLp.toLp 2 (couplingRJ 0 ω).1)
              ∂couplingProcessMeasure jointLaw) /
          (couplingProcessMeasure jointLaw).real
            {ω | x < ‖WithLp.toLp 2 (couplingRJ 0 ω).1‖})
          atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)) := fun s hs f ↦
  (hSpec s hs f).congr fun x ↦ by
    dsimp only
    rw [couplingProcessMeasure_setIntegral_eq, couplingProcessMeasure_tail_eq]

private lemma fixedPoint_measureReal_toLp_eq {d : ℕ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α)
    {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) :
    (ζ : Measure (Fin d → ℝ)).real {g | WithLp.toLp 2 g ∈ S} =
      (couplingProcessMeasure jointLaw).real
        {ω | WithLp.toLp 2 (bellmanSeries γ couplingRJ ω) ∈ S} := by
  have hMRV_c := couplingRJ_fst_isMultivariateRegularlyVarying jointLaw hMRV
  have hser_ae : AEMeasurable (bellmanSeries γ couplingRJ) (couplingProcessMeasure jointLaw) :=
    aemeasurable_bellmanSeries hγ0 hγ1 (identDistrib_couplingRJ jointLaw)
      hMRV_c.α_pos hMRV_c.isRegularlyVarying_norm
  have htoLp_meas : Measurable (fun g : Fin d → ℝ ↦ WithLp.toLp 2 g) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hlaw := fixedPoint_multivariateBellmanOp_eq_law_bellmanSeries hγ0 hγ1 jointLaw hfix
  rw [measureReal_def, hlaw]
  change ((Measure.map (bellmanSeries γ couplingRJ) (couplingProcessMeasure jointLaw))
    ((fun g ↦ WithLp.toLp 2 g) ⁻¹' S)).toReal = _
  rw [Measure.map_apply_of_aemeasurable hser_ae (htoLp_meas hS), measureReal_def]
  rfl

private lemma fixedPoint_spectral_ratio_eq {d : ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α)
    {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ)
    (s : ℝ) (f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ)
    (x : ℝ) :
    (∫ ω in {ω : CouplingProcessSpace d | s * x < ‖WithLp.toLp 2 (bellmanSeries γ couplingRJ ω)‖},
      evalOnUnitDirection f (WithLp.toLp 2 (bellmanSeries γ couplingRJ ω))
        ∂couplingProcessMeasure jointLaw) /
    (couplingProcessMeasure jointLaw).real
      {ω | x < ‖WithLp.toLp 2 (bellmanSeries γ couplingRJ ω)‖} =
    (∫ g in {g : Fin d → ℝ | s * x < ‖WithLp.toLp 2 g‖},
      evalOnUnitDirection f (WithLp.toLp 2 g) ∂(ζ : Measure (Fin d → ℝ))) /
    (ζ : Measure (Fin d → ℝ)).real {g | x < ‖WithLp.toLp 2 g‖} := by
  have hMRV_c := couplingRJ_fst_isMultivariateRegularlyVarying jointLaw hMRV
  have hser_ae : AEMeasurable (bellmanSeries γ couplingRJ) (couplingProcessMeasure jointLaw) :=
    aemeasurable_bellmanSeries hγ0 hγ1 (identDistrib_couplingRJ jointLaw)
      hMRV_c.α_pos hMRV_c.isRegularlyVarying_norm
  have htoLp_meas : Measurable (fun g : Fin d → ℝ ↦ WithLp.toLp 2 g) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hlaw := fixedPoint_multivariateBellmanOp_eq_law_bellmanSeries hγ0 hγ1 jointLaw hfix
  have hint_eq :
      (∫ g in {g : Fin d → ℝ | s * x < ‖WithLp.toLp 2 g‖},
        evalOnUnitDirection f (WithLp.toLp 2 g) ∂(ζ : Measure (Fin d → ℝ))) =
      ∫ ω in {ω : CouplingProcessSpace d | s * x < ‖WithLp.toLp 2 (bellmanSeries γ couplingRJ ω)‖},
        evalOnUnitDirection f (WithLp.toLp 2 (bellmanSeries γ couplingRJ ω))
          ∂couplingProcessMeasure jointLaw := by
    change ∫ g in {g | s * x < ‖WithLp.toLp 2 g‖},
      (evalOnUnitDirection f ∘ fun g ↦ WithLp.toLp 2 g) g ∂(ζ : Measure (Fin d → ℝ)) = _
    rw [hlaw, setIntegral_map (measurableSet_lt measurable_const htoLp_meas.norm)
      ((measurable_evalOnUnitDirection f).comp htoLp_meas).aestronglyMeasurable hser_ae]
    rfl
  have hden_eq : (ζ : Measure (Fin d → ℝ)).real {g | x < ‖WithLp.toLp 2 g‖} =
      (couplingProcessMeasure jointLaw).real
        {ω | x < ‖WithLp.toLp 2 (bellmanSeries γ couplingRJ ω)‖} :=
    fixedPoint_measureReal_toLp_eq hγ0 hγ1 jointLaw hMRV hfix
      (S := {z : EuclideanSpace ℝ (Fin d) | x < ‖z‖})
      (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [hint_eq, hden_eq]

/-- Existence and uniqueness of the fixed point $\zeta$ of `multivariateBellmanOp γ jointLaw`
when the reward vector $\mathbf{R}$ under `jointLaw` is multivariate regularly varying with index
$\alpha > 0$. -/
theorem unique_fixedPoint_of_isMultivariateRegularlyVarying {d : ℕ} [NeZero d]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α) :
    ∃! ζ : ProbabilityMeasure (Fin d → ℝ), multivariateBellmanOp γ jointLaw ζ = ζ := by
  obtain ⟨ζ, hζ⟩ := ((tfae_multivariateBellmanOp_existence hγ0 hγ1 jointLaw).out 6 1).mp
    fun i _ ↦ integrable_logPlus_coord_of_isMultivariateRegularlyVarying jointLaw hMRV i
  exact ⟨ζ, hζ, fun ζ' hζ' ↦ unique_fixedPoint_multivariateBellmanOp hγ0 hγ1 jointLaw hζ' hζ⟩

/-- Any fixed point $\zeta$ of `multivariateBellmanOp γ jointLaw` is multivariate regularly
varying with the same tail index $\alpha > 0$ as the reward vector $\mathbf{R}$. -/
theorem isMultivariateRegularlyVarying_fixedPoint {d : ℕ} [NeZero d]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α)
    {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ) :
    IsMultivariateRegularlyVarying (ζ : Measure (Fin d → ℝ)) (fun g ↦ WithLp.toLp 2 g) α := by
  have hMRV_c := couplingRJ_fst_isMultivariateRegularlyVarying jointLaw hMRV
  have hMRV_ser := isMultivariateRegularlyVarying_bellmanSeries hγ0 hγ1
    (iIndepFun_couplingRJ jointLaw) (identDistrib_couplingRJ jointLaw) hMRV_c
  rcases hMRV_ser with ⟨hα, hRV_ser, P_Θ_G, hP_Θ_G, hSpec_ser⟩
  refine ⟨hα, hRV_ser.congr (Eventually.of_forall fun x ↦ ?_), P_Θ_G, hP_Θ_G, fun s hs f ↦ ?_⟩
  · exact (fixedPoint_measureReal_toLp_eq hγ0 hγ1 jointLaw hMRV hfix
      (S := {z : EuclideanSpace ℝ (Fin d) | x < ‖z‖})
      (isOpen_lt continuous_const continuous_norm).measurableSet).symm
  · exact (hSpec_ser s hs f).congr fun x ↦
      fixedPoint_spectral_ratio_eq hγ0 hγ1 jointLaw hMRV hfix s f x

/-- Repaired multivariate tail transfer formula (`\eqref{eq:formula}` in Theorem 5) for the fixed
point $\zeta$ of `multivariateBellmanOp γ jointLaw`: for every measurable set
$C \subset \mathbb{R}^d$ bounded away from the origin that is a continuity set of the return
limit measure $\mu_{\mathbf{G}}$ (i.e.,
$\mathbb{E}[\mu_{\mathbf{R}}((\prod_{s=0}^{t-1} \mathbf{J}^{(s)})^{-1}(\partial C))] = 0$ for
every $t \in \mathbb{N}$),
$$\lim_{x \to \infty} \frac{\mathbb{P}[x^{-1}\mathbf{G} \in C]}{\mathbb{P}[\|\mathbf{R}\| > x]}
  = \sum_{t=0}^\infty \mathbb{E}\Big[\mu_{\mathbf{R}}\Big\{x \in \mathbb{R}^d \,\Big|\,
    \Big(\prod_{s=0}^{t-1} \mathbf{J}^{(s)}\Big) x \in C\Big\}\Big].$$ -/
theorem tendsto_fixedPoint_continuity_set_div {d : ℕ} [NeZero d]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α)
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦
          (∫ rj in {rj | s * x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖},
            evalOnUnitDirection f (WithLp.toLp 2 (fun i ↦ (rj i).1))
              ∂(jointLaw : Measure (Fin d → ℝ × Fin d))) /
          (jointLaw : Measure (Fin d → ℝ × Fin d)).real
            {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖})
          atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)))
    {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ)
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_meas : MeasurableSet C)
    (hC_bdd : ∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖)
    (hC_cont : ∀ t : ℕ, (∫ ω, ((mrvLimitMeasure α P_Θ) {x |
      WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈
        frontier C}).toReal ∂couplingProcessMeasure jointLaw) = 0) :
    Tendsto (fun x ↦
      (ζ : Measure (Fin d → ℝ)).real {g | x⁻¹ • WithLp.toLp 2 g ∈ C} /
        (jointLaw : Measure (Fin d → ℝ × Fin d)).real
          {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖})
      atTop (𝓝 (∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
        WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈ C}
          ∂couplingProcessMeasure jointLaw)) := by
  have ht := tendsto_bellmanSeries_div_of_continuity hγ0 hγ1
    (iIndepFun_couplingRJ jointLaw) (identDistrib_couplingRJ jointLaw)
    (couplingRJ_fst_isMultivariateRegularlyVarying jointLaw hMRV)
    (couplingRJ_fst_spectral_limit jointLaw hSpec) hC_meas hC_bdd hC_cont
  refine ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
  dsimp only
  have hC_scal : MeasurableSet {z : EuclideanSpace ℝ (Fin d) | x⁻¹ • z ∈ C} :=
    hC_meas.preimage (continuous_const_smul x⁻¹).measurable
  have hnum := fixedPoint_measureReal_toLp_eq hγ0 hγ1 jointLaw hMRV hfix hC_scal
  change _ = (ζ : Measure (Fin d → ℝ)).real {g | WithLp.toLp 2 g ∈ {z | x⁻¹ • z ∈ C}} / _
  rw [hnum, couplingProcessMeasure_tail_eq]
  rfl

/-- Radial tail ratio limit (`\eqref{eq:asymptotic}` in Theorem 5) for the fixed point $\zeta$
of `multivariateBellmanOp γ jointLaw`:
$\mathbb{P}[\|\mathbf{G}\| > x] / \mathbb{P}[\|\mathbf{R}\| > x] \to c$ as $x \to \infty$, where
$c = \sum_{t=0}^\infty \mathbb{E}[\mu_{\mathbf{R}}\{x \in \mathbb{R}^d \mid
\|(\prod_{s=0}^{t-1} \mathbf{J}^{(s)}) x\| > 1\}] \ge 1 > 0$. -/
theorem tendsto_fixedPoint_norm_div {d : ℕ} [NeZero d]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α)
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦
          (∫ rj in {rj | s * x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖},
            evalOnUnitDirection f (WithLp.toLp 2 (fun i ↦ (rj i).1))
              ∂(jointLaw : Measure (Fin d → ℝ × Fin d))) /
          (jointLaw : Measure (Fin d → ℝ × Fin d)).real
            {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖})
          atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)))
    {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ) :
    Tendsto (fun x ↦
      (ζ : Measure (Fin d → ℝ)).real {g | x < ‖WithLp.toLp 2 g‖} /
        (jointLaw : Measure (Fin d → ℝ × Fin d)).real
          {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖})
      atTop (𝓝 (∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
        1 < ‖WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp)‖}
          ∂couplingProcessMeasure jointLaw)) := by
  have ht := tendsto_norm_bellmanSeries_div hγ0 hγ1
    (iIndepFun_couplingRJ jointLaw) (identDistrib_couplingRJ jointLaw)
    (couplingRJ_fst_isMultivariateRegularlyVarying jointLaw hMRV)
    (couplingRJ_fst_spectral_limit jointLaw hSpec)
  refine ht.congr fun x ↦ ?_
  have hnum := fixedPoint_measureReal_toLp_eq hγ0 hγ1 jointLaw hMRV hfix
    (S := {z : EuclideanSpace ℝ (Fin d) | x < ‖z‖})
    (isOpen_lt continuous_const continuous_norm).measurableSet
  change _ = (ζ : Measure (Fin d → ℝ)).real {g | WithLp.toLp 2 g ∈ {z | x < ‖z‖}} / _
  rw [hnum, couplingProcessMeasure_tail_eq]
  rfl

/-- Asymptotic equivalence (`\eqref{eq:asymptotic}` in Theorem 5)
$\mathbb{P}[\|\mathbf{G}\| > x] \sim c \cdot \mathbb{P}[\|\mathbf{R}\| > x]$ as $x \to \infty$
for the unique fixed point $\zeta$ of `multivariateBellmanOp γ jointLaw`. -/
theorem isEquivalent_fixedPoint_norm_tail {d : ℕ} [NeZero d]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α)
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦
          (∫ rj in {rj | s * x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖},
            evalOnUnitDirection f (WithLp.toLp 2 (fun i ↦ (rj i).1))
              ∂(jointLaw : Measure (Fin d → ℝ × Fin d))) /
          (jointLaw : Measure (Fin d → ℝ × Fin d)).real
            {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖})
          atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)))
    {ζ : ProbabilityMeasure (Fin d → ℝ)}
    (hfix : multivariateBellmanOp γ jointLaw ζ = ζ) :
    let c : ℝ := ∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
      1 < ‖WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp)‖}
        ∂couplingProcessMeasure jointLaw
    (fun x ↦ (ζ : Measure (Fin d → ℝ)).real {g | x < ‖WithLp.toLp 2 g‖}) ~[atTop]
      (fun x ↦ c * (jointLaw : Measure (Fin d → ℝ × Fin d)).real
        {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖}) := by
  intro c
  obtain ⟨_, _, _, _, hc_ge1, _⟩ := exists_spectralMeasure_bellmanSeries hγ0 hγ1
    (iIndepFun_couplingRJ jointLaw) (identDistrib_couplingRJ jointLaw)
    (couplingRJ_fst_isMultivariateRegularlyVarying jointLaw hMRV)
    (couplingRJ_fst_spectral_limit jointLaw hSpec)
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge1
  have hdiv := (tendsto_fixedPoint_norm_div hγ0 hγ1 jointLaw hMRV hSpec hfix).div_const c
  rw [div_self hc_pos.ne'] at hdiv
  refine Asymptotics.isEquivalent_of_tendsto_one (hdiv.congr fun x ↦ ?_)
  dsimp only [Pi.div_apply]
  rw [div_div, mul_comm]

/-- **Theorem 5 (`\label{thm:regulary_varying_tails_multivariate_general}`)**:
Let $0 < \gamma < 1$, $d \ge 1$, and let $(R_1, J_1), \dots, (R_d, J_d)$ be a coupling with
law `jointLaw` such that $\mathbf{R} = (R_1, \dots, R_d)^T$ is multivariate regularly varying
with index $\alpha > 0$ and spectral probability measure $P_\Theta$ (limit measure
$\mu_{\mathbf{R}} = \mathrm{mrvLimitMeasure}\,\alpha\,P_\Theta$). Then:
1. `multivariateBellmanOp γ jointLaw` has a unique fixed point
   $\zeta \in \mathcal{P}(\mathbb{R}^d)$;
2. $\zeta$ is the law of the infinite discounted Bellman return series
   $\mathbf{G} = \sum_{t=0}^\infty (\prod_{s=0}^{t-1} \mathbf{J}^{(s)}) \mathbf{R}^{(t)}$;
3. $\zeta$ is multivariate regularly varying with index $\alpha$;
4. There exists a spherical spectral probability measure $P_{\Theta, \mathbf{G}}$ for $\zeta$
   with limit measure $\mu_{\mathbf{G}} = \mathrm{mrvLimitMeasure}\,\alpha\,P_{\Theta, \mathbf{G}}$
   and radial scale constant
   $c = \sum_{t=0}^\infty \mathbb{E}[\mu_{\mathbf{R}}\{x \mid
   \|(\prod_{s=0}^{t-1} \mathbf{J}^{(s)}) x\| > 1\}] \ge 1$ such that:
   - For every measurable set $C \subset \mathbb{R}^d$ bounded away from the origin,
     $C$ is a $\mu_{\mathbf{G}}$-continuity set ($\mu_{\mathbf{G}}(\partial C) = 0$) if and only if
     $\mathbb{E}[\mu_{\mathbf{R}}\{x \mid (\prod_{s=0}^{t-1} \mathbf{J}^{(s)}) x \in
     \partial C\}] = 0$ for all $t \in \mathbb{N}$, and whenever this holds,
     $$\lim_{x \to \infty}
       \frac{\mathbb{P}[x^{-1} \mathbf{G} \in C]}{\mathbb{P}[\|\mathbf{R}\| > x]}
       = \sum_{t=0}^\infty \mathbb{E}\Big[\mu_{\mathbf{R}}\Big\{x \,\Big|\,
         \Big(\prod_{s=0}^{t-1} \mathbf{J}^{(s)}\Big) x \in C\Big\}\Big]
       = c \cdot \mu_{\mathbf{G}}(C);$$
   - $\mathbb{P}[\|\mathbf{G}\| > x] / \mathbb{P}[\|\mathbf{R}\| > x] \to c$ and
     $\mathbb{P}[\|\mathbf{G}\| > x] \sim c \cdot \mathbb{P}[\|\mathbf{R}\| > x]$ as
     $x \to \infty$. -/
theorem exists_unique_fixedPoint_isMultivariateRegularlyVarying {d : ℕ} [NeZero d]
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (jointLaw : ProbabilityMeasure (Fin d → ℝ × Fin d)) {α : ℝ}
    (hMRV : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin d → ℝ × Fin d))
      (fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)) α)
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦
          (∫ rj in {rj | s * x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖},
            evalOnUnitDirection f (WithLp.toLp 2 (fun i ↦ (rj i).1))
              ∂(jointLaw : Measure (Fin d → ℝ × Fin d))) /
          (jointLaw : Measure (Fin d → ℝ × Fin d)).real
            {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖})
          atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ))) :
    (∃! ζ : ProbabilityMeasure (Fin d → ℝ), multivariateBellmanOp γ jointLaw ζ = ζ) ∧
    ∀ ζ : ProbabilityMeasure (Fin d → ℝ), multivariateBellmanOp γ jointLaw ζ = ζ →
      (ζ : Measure (Fin d → ℝ)) =
        (couplingProcessMeasure jointLaw).map (bellmanSeries γ couplingRJ) ∧
      IsMultivariateRegularlyVarying (ζ : Measure (Fin d → ℝ)) (fun g ↦ WithLp.toLp 2 g) α ∧
      ∃ P_Θ_G : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        IsProbabilityMeasure P_Θ_G ∧
        (∀ s : ℝ, 0 < s →
          ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
            Tendsto (fun x ↦
              (∫ g in {g | s * x < ‖WithLp.toLp 2 g‖},
                evalOnUnitDirection f (WithLp.toLp 2 g) ∂(ζ : Measure (Fin d → ℝ))) /
              (ζ : Measure (Fin d → ℝ)).real {g | x < ‖WithLp.toLp 2 g‖})
              atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ_G))) ∧
        let c : ℝ := ∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
          1 < ‖WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp)‖}
            ∂couplingProcessMeasure jointLaw
        1 ≤ c ∧
        (∀ C : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet C →
          (∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖) →
          ((mrvLimitMeasure α P_Θ_G (frontier C) = 0 ↔
            ∀ t : ℕ, (∫ ω, ((mrvLimitMeasure α P_Θ) {x |
              WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈
                frontier C}).toReal ∂couplingProcessMeasure jointLaw) = 0) ∧
          (mrvLimitMeasure α P_Θ_G (frontier C) = 0 →
            Tendsto (fun x ↦
              (ζ : Measure (Fin d → ℝ)).real {g | x⁻¹ • WithLp.toLp 2 g ∈ C} /
                (jointLaw : Measure (Fin d → ℝ × Fin d)).real
                  {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖})
              atTop (𝓝 (∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
                WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈ C}
                  ∂couplingProcessMeasure jointLaw)) ∧
            (∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
              WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈ C}
                ∂couplingProcessMeasure jointLaw) = c * (mrvLimitMeasure α P_Θ_G).real C))) ∧
        Tendsto (fun x ↦
          (ζ : Measure (Fin d → ℝ)).real {g | x < ‖WithLp.toLp 2 g‖} /
            (jointLaw : Measure (Fin d → ℝ × Fin d)).real
              {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖})
          atTop (𝓝 c) ∧
        (fun x ↦ (ζ : Measure (Fin d → ℝ)).real {g | x < ‖WithLp.toLp 2 g‖}) ~[atTop]
          (fun x ↦ c * (jointLaw : Measure (Fin d → ℝ × Fin d)).real
            {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖}) := by
  refine ⟨unique_fixedPoint_of_isMultivariateRegularlyVarying hγ0 hγ1 jointLaw hMRV,
    fun ζ hfix ↦ ?_⟩
  have hMRV_c := couplingRJ_fst_isMultivariateRegularlyVarying jointLaw hMRV
  have hSpec_c := couplingRJ_fst_spectral_limit jointLaw hSpec
  obtain ⟨P_Θ_G, hP_Θ_G, _, hSpec_ser, hc_ge1, hB_props⟩ :=
    exists_spectralMeasure_bellmanSeries hγ0 hγ1
      (iIndepFun_couplingRJ jointLaw) (identDistrib_couplingRJ jointLaw) hMRV_c hSpec_c
  have hlaw := fixedPoint_multivariateBellmanOp_eq_law_bellmanSeries hγ0 hγ1 jointLaw hfix
  refine ⟨hlaw, isMultivariateRegularlyVarying_fixedPoint hγ0 hγ1 jointLaw hMRV hfix,
    P_Θ_G, hP_Θ_G, fun s hs f ↦ ?_, hc_ge1, fun C hC_meas ⟨r, hr_pos, hr_le⟩ ↦ ?_,
    tendsto_fixedPoint_norm_div hγ0 hγ1 jointLaw hMRV hSpec hfix,
    isEquivalent_fixedPoint_norm_tail hγ0 hγ1 jointLaw hMRV hSpec hfix⟩
  · exact (hSpec_ser s hs f).congr fun x ↦
      fixedPoint_spectral_ratio_eq hγ0 hγ1 jointLaw hMRV hfix s f x
  · have hfr_bdd : ∃ r' > 0, ∀ z ∈ frontier C, r' ≤ ‖z‖ :=
      ⟨r, hr_pos, fun z hz ↦
        (isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr hr_le hz.1⟩
    obtain ⟨_, h_front_iff⟩ := hB_props (frontier C) isClosed_frontier.measurableSet hfr_bdd
    obtain ⟨h_series_eq, _⟩ := hB_props C hC_meas ⟨r, hr_pos, hr_le⟩
    refine ⟨h_front_iff, fun h_front_zero ↦ ⟨?_, h_series_eq.symm⟩⟩
    exact tendsto_fixedPoint_continuity_set_div hγ0 hγ1 jointLaw hMRV hSpec hfix
      hC_meas ⟨r, hr_pos, hr_le⟩ (h_front_iff.mp h_front_zero)

end TheoremFive

/-! ### 3. Counterexample on `μ_R`-Continuity Sets for Fixed Points -/

section FixedPointCounterexample

/-- Fixed-point form of `counterexample_formula_for_mrv_continuity_set`: for the two-dimensional
singular-transition Bellman system with $\gamma = 1/2$, $\mathbf{R} = (\xi, 0)^T$ where
$\xi \sim \mathrm{Pareto}(1, 2)$, and constant transition $J(i) = 0$, the unique fixed point
$\zeta$ of `multivariateBellmanOp (1 / 2) jointLaw` is multivariate regularly varying of index
$2$, and the compact trapezoid $K = \{(z_0, z_1) \mid 1 \le z_0 \le 2,\; z_0 \le z_1 \le 3\}$ is
bounded away from $0$ and satisfies $\mu_{\mathbf{R}}(\partial K) = 0$, yet the left-hand tail
ratio for $\zeta$ converges to $0$ while the right-hand series equals $1 / 4$, and consequently
$\mu_{\mathbf{G}}(\partial K) \ne 0$ for every spectral measure $P_{\Theta, \mathbf{G}}$ of
$\zeta$. -/
theorem counterexample_fixedPoint_mrv_continuity_set :
    let step : ℝ → Fin 2 → ℝ × Fin 2 :=
      fun r i ↦ (if i = 0 then r else 0, (0 : Fin 2))
    let jointLaw : ProbabilityMeasure (Fin 2 → ℝ × Fin 2) :=
      ⟨(paretoMeasure 1 2).map step,
        (Measure.isProbabilityMeasure_map_iff
          ((by
            refine measurable_pi_iff.mpr fun i ↦ ?_
            fin_cases i
            · simp only [Fin.zero_eta, Fin.isValue]; fun_prop
            · simp only [Fin.mk_one, Fin.isValue]; fun_prop) : Measurable step).aemeasurable).mpr
          (isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two)⟩
    let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp⟩
    let μ_R : Measure (EuclideanSpace ℝ (Fin 2)) := mrvLimitMeasure 2 (Measure.dirac θ₀)
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | 1 ≤ z 0 ∧ z 0 ≤ 2 ∧ z 0 ≤ z 1 ∧ z 1 ≤ 3}
    ∃ ζ : ProbabilityMeasure (Fin 2 → ℝ),
      multivariateBellmanOp (1 / 2) jointLaw ζ = ζ ∧
      IsCompact K ∧ (∀ z ∈ K, 1 ≤ ‖z‖) ∧ μ_R (frontier K) = 0 ∧
      Tendsto (fun x ↦
        (ζ : Measure (Fin 2 → ℝ)).real {g | x⁻¹ • WithLp.toLp 2 g ∈ K} /
          (jointLaw : Measure (Fin 2 → ℝ × Fin 2)).real
            {rj | x < ‖WithLp.toLp 2 (fun i ↦ (rj i).1)‖}) atTop (𝓝 0) ∧
      (∑' t : ℕ, ∫ ω, μ_R.real {x |
        WithLp.toLp 2 (bellmanMatrixProd (1 / 2) (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈ K}
          ∂couplingProcessMeasure jointLaw) = 1 / 4 ∧
      ∀ P_Θ_G : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        IsProbabilityMeasure P_Θ_G →
        (∀ s : ℝ, 0 < s →
          ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℝ,
            Tendsto (fun x ↦
              (∫ g in {g | s * x < ‖WithLp.toLp 2 g‖},
                evalOnUnitDirection f (WithLp.toLp 2 g) ∂(ζ : Measure (Fin 2 → ℝ))) /
              (ζ : Measure (Fin 2 → ℝ)).real {g | x < ‖WithLp.toLp 2 g‖})
              atTop (𝓝 (s ^ (-2 : ℝ) * ∫ θ, f θ ∂P_Θ_G))) →
        mrvLimitMeasure 2 P_Θ_G (frontier K) ≠ 0 := by
  intro step jointLaw θ₀ μ_R K
  have hpareto_prob : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hstep_meas : Measurable step := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; fun_prop
    · simp only [Fin.mk_one, Fin.isValue]; fun_prop
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 2)
  let RJ : ℕ → (ℕ → ℝ) → (Fin 2 → ℝ) × (Fin 2 → Fin 2) :=
    fun t ω ↦ (fun i : Fin 2 ↦ if i = 0 then ω t else 0, fun _ : Fin 2 ↦ (0 : Fin 2))
  let φ : (ℕ → ℝ) → CouplingProcessSpace 2 := fun ω t ↦ step (ω t)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun t ↦ hstep_meas.comp (measurable_pi_apply t)
  have hφ_law : P.map φ = couplingProcessMeasure jointLaw := by
    have hind : iIndepFun (fun t (ω : ℕ → ℝ) ↦ step (ω t)) P :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ paretoMeasure 1 2)
        (X := fun _ r ↦ r) (fun _ ↦ measurable_id)).comp (fun _ ↦ step) (fun _ ↦ hstep_meas)
    have hlaw_t : ∀ t : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ step (ω t))
        (jointLaw : Measure (Fin 2 → ℝ × Fin 2)) P := fun t ↦
      ⟨(hstep_meas.comp (measurable_pi_apply t)).aemeasurable, by
        change P.map (step ∘ Function.eval t) = _
        rw [← Measure.map_map hstep_meas (measurable_pi_apply t), Measure.infinitePi_map_eval]
        rfl⟩
    rw [couplingProcessMeasure_def]
    exact (hind.hasLaw_infinitePi hlaw_t hφ_meas.aemeasurable).map_eq
  have hRJ_eq : ∀ t ω, couplingRJ t (φ ω) = RJ t ω := fun t ω ↦ by
    ext i <;> simp [couplingRJ_apply, φ, step, RJ]
  have hser_eq : bellmanSeries (1 / 2) couplingRJ ∘ φ = bellmanSeries (1 / 2) RJ := by
    ext ω i
    simp only [Function.comp_apply, bellmanSeries_def, prod_bellmanMatrix_mulVec, hRJ_eq]
  obtain ⟨hK_compact, hK_norm, hK_front, _, _, hMRV_P, hSpec_P, h_lhs_lim, h_rhs_series⟩ :=
    counterexample_formula_for_mrv_continuity_set
  let ψ : (Fin 2 → ℝ × Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun rj ↦ WithLp.toLp 2 (fun i ↦ (rj i).1)
  have hψ_meas : Measurable ψ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  let step0 : (ℕ → ℝ) → Fin 2 → ℝ × Fin 2 := fun ω ↦ step (ω 0)
  have hstep0_meas : Measurable step0 := hstep_meas.comp (measurable_pi_apply 0)
  have h0_law : P.map step0 = (jointLaw : Measure (Fin 2 → ℝ × Fin 2)) := by
    change P.map (step ∘ Function.eval 0) = _
    rw [← Measure.map_map hstep_meas (measurable_pi_apply 0), Measure.infinitePi_map_eval]
    rfl
  have htail_joint_eq : ∀ y : ℝ,
      (jointLaw : Measure (Fin 2 → ℝ × Fin 2)).real {rj | y < ‖ψ rj‖} =
        P.real {ω | y < ‖WithLp.toLp 2 (RJ 0 ω).1‖} := fun y ↦ by
    rw [← h0_law, measureReal_def,
      Measure.map_apply hstep0_meas (measurableSet_lt measurable_const hψ_meas.norm),
      measureReal_def]
    rfl
  have hint_eq : ∀ (f : BoundedContinuousFunction
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℝ)
      (s x : ℝ),
      (∫ rj in {rj : Fin 2 → ℝ × Fin 2 | s * x < ‖ψ rj‖},
        evalOnUnitDirection f (ψ rj) ∂(jointLaw : Measure (Fin 2 → ℝ × Fin 2))) =
      ∫ ω in {ω : ℕ → ℝ | s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖},
        evalOnUnitDirection f (WithLp.toLp 2 (RJ 0 ω).1) ∂P := fun f s x ↦ by
    change ∫ rj in {rj | s * x < ‖ψ rj‖}, (evalOnUnitDirection f ∘ ψ) rj
      ∂(jointLaw : Measure (Fin 2 → ℝ × Fin 2)) = _
    rw [← h0_law, setIntegral_map (g := step0)
      (measurableSet_lt measurable_const hψ_meas.norm)
      ((measurable_evalOnUnitDirection f).comp hψ_meas).aestronglyMeasurable
      hstep0_meas.aemeasurable]
    rfl
  have hMRV_j : IsMultivariateRegularlyVarying (jointLaw : Measure (Fin 2 → ℝ × Fin 2)) ψ 2 := by
    rcases hMRV_P with ⟨h2, hRV_P, P_Θ, hP_Θ, hSpec_P'⟩
    refine ⟨h2, hRV_P.congr (Eventually.of_forall fun x ↦ (htail_joint_eq x).symm),
      P_Θ, hP_Θ, fun s hs f ↦ ?_⟩
    refine (hSpec_P' s hs f).congr fun x ↦ ?_
    dsimp only
    rw [hint_eq f s x, htail_joint_eq]
  have hSpec_j : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℝ,
        Tendsto (fun x ↦
          (∫ rj in {rj | s * x < ‖ψ rj‖},
            evalOnUnitDirection f (ψ rj) ∂(jointLaw : Measure (Fin 2 → ℝ × Fin 2))) /
          (jointLaw : Measure (Fin 2 → ℝ × Fin 2)).real {rj | x < ‖ψ rj‖})
          atTop (𝓝 (s ^ (-2 : ℝ) * ∫ θ, f θ ∂(Measure.dirac θ₀))) := fun s hs f ↦
    (hSpec_P s hs f).congr fun x ↦ by
      dsimp only
      rw [hint_eq f s x, htail_joint_eq]
  obtain ⟨⟨ζ, hfix, _⟩, hprops⟩ :=
    exists_unique_fixedPoint_isMultivariateRegularlyVarying
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) jointLaw hMRV_j hSpec_j
  obtain ⟨hlaw_ζ, hMRV_ζ, P_Θ_G₀, _, hSpec_G₀, _, hC_props, _, _⟩ := hprops ζ hfix
  have hser_c_ae : AEMeasurable (bellmanSeries (1 / 2) couplingRJ) (P.map φ) := by
    rw [hφ_law]
    exact aemeasurable_bellmanSeries (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (identDistrib_couplingRJ jointLaw) zero_lt_two
      (couplingRJ_fst_isMultivariateRegularlyVarying jointLaw hMRV_j).isRegularlyVarying_norm
  have htoLp_meas : Measurable (fun g : Fin 2 → ℝ ↦ WithLp.toLp 2 g) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hζ_map_P : (ζ : Measure (Fin 2 → ℝ)) = P.map (bellmanSeries (1 / 2) RJ) := by
    rw [hlaw_ζ, ← hφ_law, AEMeasurable.map_map_of_aemeasurable hser_c_ae hφ_meas.aemeasurable,
      hser_eq]
  have h_lhs_ζ : Tendsto (fun x ↦
      (ζ : Measure (Fin 2 → ℝ)).real {g | x⁻¹ • WithLp.toLp 2 g ∈ K} /
        (jointLaw : Measure (Fin 2 → ℝ × Fin 2)).real {rj | x < ‖ψ rj‖}) atTop (𝓝 0) := by
    refine h_lhs_lim.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x _ ↦ ?_)
    dsimp only
    have hK_scal : MeasurableSet {z : EuclideanSpace ℝ (Fin 2) | x⁻¹ • z ∈ K} :=
      hK_compact.measurableSet.preimage (continuous_const_smul x⁻¹).measurable
    have hser_P_ae : AEMeasurable (bellmanSeries (1 / 2) RJ) P := by
      rw [← hser_eq]
      exact hser_c_ae.comp_aemeasurable hφ_meas.aemeasurable
    rw [measureReal_def, hζ_map_P]
    change _ = ((Measure.map (bellmanSeries (1 / 2) RJ) P)
      ((fun g ↦ WithLp.toLp 2 g) ⁻¹' {z | x⁻¹ • z ∈ K})).toReal / _
    rw [Measure.map_apply_of_aemeasurable hser_P_ae (htoLp_meas hK_scal),
      htail_joint_eq, measureReal_def]
    rfl
  have h_rhs_ζ : (∑' t : ℕ, ∫ ω, μ_R.real {x |
      WithLp.toLp 2 (bellmanMatrixProd (1 / 2) (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈ K}
        ∂couplingProcessMeasure jointLaw) = 1 / 4 := by
    have : SigmaFinite μ_R := sigmaFinite_mrvLimitMeasure zero_lt_two _
    have hEm : MeasurableSet {p : Matrix (Fin 2) (Fin 2) ℝ × EuclideanSpace ℝ (Fin 2) |
        WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) ∈ K} :=
      hK_compact.measurableSet.preimage
        ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
          (measurable_mulVec measurable_fst
            ((PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp measurable_snd)))
    let fn : Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
      fun A ↦ μ_R.real {x | WithLp.toLp 2 (A *ᵥ x.ofLp) ∈ K}
    have h_fn_meas : Measurable fn :=
      (measurable_measure_prodMk_left (ν := μ_R) hEm).ennreal_toReal
    have h_mat_eq : ∀ t : ℕ,
        (fun ω : ℕ → ℝ ↦ bellmanMatrixProd (1 / 2) (fun s ↦ (couplingRJ s (φ ω)).2) t) =
          fun ω ↦ bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) t := fun t ↦ by
      ext ω i j
      have hJ : (fun s ↦ (couplingRJ s (φ ω)).2) = (fun s ↦ (RJ s ω).2) :=
        funext fun s ↦ congr_arg Prod.snd (hRJ_eq s ω)
      rw [hJ]
    have hterm_eq : ∀ t : ℕ,
        (∫ ω, μ_R.real {x |
          WithLp.toLp 2 (bellmanMatrixProd (1 / 2) (fun s ↦ (couplingRJ s ω).2) t *ᵥ x.ofLp) ∈ K}
            ∂couplingProcessMeasure jointLaw) =
        ∫ ω, μ_R.real {x |
          WithLp.toLp 2 (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ K} ∂P := by
      intro t
      let prodC : CouplingProcessSpace 2 → Matrix (Fin 2) (Fin 2) ℝ :=
        fun ω ↦ bellmanMatrixProd (1 / 2) (fun s ↦ (couplingRJ s ω).2) t
      have hprod_meas : Measurable prodC := by
        induction t with
        | zero => simp only [prodC, bellmanMatrixProd_zero]; exact measurable_const
        | succ k ih =>
          simp only [prodC, bellmanMatrixProd_succ]
          exact measurable_matrix_mul ih
            ((measurable_bellmanMatrix (1 / 2)).comp
              (measurable_snd.comp (measurable_couplingRJ k)))
      rw [← hφ_law]
      change ∫ ω, (fn ∘ prodC) ω ∂P.map φ = _
      rw [integral_map hφ_meas.aemeasurable (h_fn_meas.comp hprod_meas).aestronglyMeasurable]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Function.comp_apply, prodC]
      rw [congr_fun (h_mat_eq t) ω]
    simp_rw [hterm_eq]
    exact h_rhs_series
  refine ⟨ζ, hfix, hK_compact, hK_norm, hK_front, h_lhs_ζ, h_rhs_ζ,
    fun P_Θ_G hP_Θ_G hSpec_G h_front_G ↦ ?_⟩
  have htoLp_aem : AEMeasurable (fun g : Fin 2 → ℝ ↦ WithLp.toLp 2 g)
      (ζ : Measure (Fin 2 → ℝ)) :=
    htoLp_meas.aemeasurable
  have hP_eq : P_Θ_G = P_Θ_G₀ :=
    spectralMeasure_unique htoLp_aem hMRV_ζ.isRegularlyVarying_norm hSpec_G hSpec_G₀
  have h_front_0 : mrvLimitMeasure 2 P_Θ_G₀ (frontier K) = 0 := hP_eq ▸ h_front_G
  obtain ⟨h_lim_14, _⟩ := (hC_props K hK_compact.measurableSet ⟨1, one_pos, hK_norm⟩).2 h_front_0
  rw [h_rhs_ζ] at h_lim_14
  have h0_eq : (0 : ℝ) = 1 / 4 := tendsto_nhds_unique h_lhs_ζ h_lim_14
  norm_num at h0_eq

end FixedPointCounterexample

end Papers.arxiv_2202_00081
