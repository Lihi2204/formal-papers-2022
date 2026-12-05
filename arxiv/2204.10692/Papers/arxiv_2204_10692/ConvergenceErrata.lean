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

public import Papers.arxiv_2204_10692.PathConvergence

import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Formalization Notes Counterexamples and Sharp Repairs for Weak Convergence Arguments

This module formalizes genuine-carrier counterexamples and sharp mathematical repairs for the four
errata in Section 4 of Hossein Nohrouzian, Anatoliy Malyarenko, and Ying Ni, "Constructing
Trinomial Models Based on Cubature Method on Wiener Space: Applications to Pricing Financial
Derivatives" (`arXiv:2204.10692v1`):

1. **Erratum 1 (Section 4, Definition 2, `Nohrouzianetal.tex:368-371`)**:
   Definition 2 characterizes weak convergence on `C[0, T]` using *every* continuous functional
   `v : C[0, T] → ℝ`, omitting boundedness. On the cubature trinomial model (`c = 3`, `S₀ = 1`,
   `r = 0`, `σ = 1`, `T = 1`) as well as for general parameters (`0 < S₀`, `0 < σ`, `0 < T`,
   `1 ≤ c`), the unbounded continuous functional `expTerminalFunctional` (`f ↦ exp (f(T))`) is
   integrable under every `n`-step path distribution `P_n`, yet is not integrable under the
   limiting geometric Brownian motion law `P` and satisfies `∫ v dP_n → +∞`
   (`erratum_unbounded_continuous_counterexample`). The sharp repair restricts test functions to
   bounded continuous functionals `v : C(Set.Icc 0 T, ℝ) →ᵇ ℝ`
   (`erratum_definition2_repaired_iff`).

2. **Erratum 2 (Section 4.2, `Nohrouzianetal.tex:607-617`)**:
   The piecewise-linear modulus identity `g(S^n, δ) = max {e^{u_n}, e^{m_n}, e^{d_n}} * δ` fails
   for both `trinomialPricePath` and `trinomialLinearPricePath`
   (`erratum_modulus_formula_counterexample_pricePath`,
   `erratum_modulus_formula_counterexample_linearPricePath`). Moreover, the derived probability
   substitution `lim_{n → ∞} P{g(S^n, δ) ≥ ε} = P{δ ≥ ε} = 0` for fixed `0 < δ < ε` is false:
   by Portmanteau on the GBM limit, `0 < liminf_{n → ∞} P_inf {g(S^n, δ) ≥ ε}` for both path
   constructions (`erratum_modulus_probability_substitution_false`). Condition `(C₂)` holds
   rigorously via the outer limit `δ ↓ 0` (`erratum_condition_C2_repaired`).

3. **Erratum 3 (Section 4.1, Step 3, `Nohrouzianetal.tex:544`)**:
   Expanding the standardized log-return sum `Z_n` prints `+ n * (p_u - p_d) * (u - d) / 2`
   instead of `- n * (p_u - p_d) * (u - d) / 2`, contradicting lines 543 and 548 whenever
   `p_u ≠ p_d` (`erratum_standardizedSum_sign_counterexample`,
   `erratum_standardizedSum_algebra_repaired`).

4. **Erratum 4 (Section 4.1, Step 2, `Nohrouzianetal.tex:432-463, 479`)**:
   The measure `P_n` is placed on the piecewise-linear *log-price* trajectories `f_w` starting at
   `f_w(0) = log S₀ < S₀`, which converge to log-GBM rather than to the GBM stock price process
   `S(t)` starting at `S₀` (`erratum_logPrice_vs_price_initial`,
   `erratum_pricePath_initial_repaired`).

## Main declarations

* `expTerminalFunctional`, `erratum_unbounded_continuous_counterexample_general`,
  `erratum_unbounded_continuous_counterexample`, `erratum_definition2_repaired_iff`.
* `erratum_modulus_formula_counterexample_pricePath`,
  `erratum_modulus_formula_counterexample_linearPricePath`,
  `erratum_modulus_probability_substitution_false_general`,
  `erratum_modulus_probability_substitution_false`, `erratum_condition_C2_repaired`.
* `erratum_standardizedSum_sign_counterexample`, `erratum_standardizedSum_algebra_repaired`.
* `erratum_logPrice_vs_price_initial`, `erratum_pricePath_initial_repaired`.

## Source correspondence

* Section 4, Definition 2 (`Nohrouzianetal.tex:368-371`):
  `expTerminalFunctional`, `erratum_unbounded_continuous_counterexample`,
  `erratum_definition2_repaired_iff`.
* Section 4.2 (`Nohrouzianetal.tex:607-617`):
  `erratum_modulus_formula_counterexample_pricePath`,
  `erratum_modulus_formula_counterexample_linearPricePath`,
  `erratum_modulus_probability_substitution_false`, `erratum_condition_C2_repaired`.
* Section 4.1, Step 3 (`Nohrouzianetal.tex:543-548`):
  `erratum_standardizedSum_sign_counterexample`, `erratum_standardizedSum_algebra_repaired`.
* Section 4.1, Step 2 (`Nohrouzianetal.tex:432-463, 479`):
  `erratum_logPrice_vs_price_initial`, `erratum_pricePath_initial_repaired`.

## Formalization Notes

None (this module formalizes counterexamples and sharp repairs for the Section 4 source
discrepancies).
-/

public section

namespace Papers.arxiv_2204_10692

open BoundedContinuousFunction Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

/-! ### Erratum 1: Unbounded continuous test functionals in Definition 2 -/

section Erratum1UnboundedFunctional

/-- Continuous unbounded functional `f ↦ Real.exp (f T)` on `C(Set.Icc (0 : ℝ) T, ℝ)`. -/
noncomputable def expTerminalFunctional (T : ℝ) (hT : 0 ≤ T) :
    C(Set.Icc (0 : ℝ) T, ℝ) → ℝ :=
  fun f ↦ Real.exp (f ⟨T, Set.right_mem_Icc.mpr hT⟩)

/-- Definitional formula for `expTerminalFunctional`. -/
theorem expTerminalFunctional_def (T : ℝ) (hT : 0 ≤ T) :
    expTerminalFunctional T hT = fun f ↦ Real.exp (f ⟨T, Set.right_mem_Icc.mpr hT⟩) := by
  rfl

/-- Pointwise evaluation of `expTerminalFunctional`. -/
@[simp, grind =] theorem expTerminalFunctional_apply (T : ℝ) (hT : 0 ≤ T)
    (f : C(Set.Icc (0 : ℝ) T, ℝ)) :
    expTerminalFunctional T hT f = Real.exp (f ⟨T, Set.right_mem_Icc.mpr hT⟩) := by
  rfl

/-- Continuity of `expTerminalFunctional T hT` on `C(Set.Icc (0 : ℝ) T, ℝ)`. -/
@[continuity, fun_prop] theorem continuous_expTerminalFunctional (T : ℝ) (hT : 0 ≤ T) :
    Continuous (expTerminalFunctional T hT) :=
  Real.continuous_exp.comp
    (continuous_eval_const (⟨T, Set.right_mem_Icc.mpr hT⟩ : Set.Icc (0 : ℝ) T))

private lemma lintegral_exp_exp_gaussianReal_eq_top (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (Real.exp x)) ∂(gaussianReal m v) = ⊤ := by
  set L : ℝ≥0∞ := ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (Real.exp x)) ∂(gaussianReal m v)
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let c_v : ℝ := Real.sqrt (2 * Real.pi * (v : ℝ))
  have hcv_pos : 0 < c_v := Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hv_pos)
  have h_all : ∀ R : ℝ, ENNReal.ofReal R ≤ L := fun R ↦ by
    obtain ⟨K, hK_ge⟩ :=
      exists_nat_ge (max 1 (6 * ((2 + |m|) ^ 2 / (2 * (v : ℝ)) + c_v * max R 0 + 1)))
    have hK1 : (1 : ℝ) ≤ K := (le_max_left _ _).trans hK_ge
    have hK_dom : 6 * ((2 + |m|) ^ 2 / (2 * (v : ℝ)) + c_v * max R 0 + 1) ≤ K :=
      (le_max_right _ _).trans hK_ge
    have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hmarkov :
        ENNReal.ofReal (Real.exp (Real.exp K)) *
          (gaussianReal m v) (Set.Icc (K : ℝ) ((K : ℝ) + 1)) ≤ L := by
      have h1 : (gaussianReal m v) (Set.Icc (K : ℝ) ((K : ℝ) + 1)) ≤
          (gaussianReal m v) {x | ENNReal.ofReal (Real.exp (Real.exp K)) ≤
            ENNReal.ofReal (Real.exp (Real.exp x))} :=
        measure_mono fun x hx ↦
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr hx.1))
      exact (mul_le_mul_right h1 _).trans
        (MeasureTheory.mul_meas_ge_le_lintegral₀
          (Real.continuous_exp.comp Real.continuous_exp).measurable.ennreal_ofReal.aemeasurable
          (ENNReal.ofReal (Real.exp (Real.exp K))))
    have hgauss_lb :
        ENNReal.ofReal (c_v⁻¹ * Real.exp (-(((K : ℝ) + 1 + |m|) ^ 2) / (2 * (v : ℝ)))) ≤
          (gaussianReal m v) (Set.Icc (K : ℝ) ((K : ℝ) + 1)) := by
      rw [ProbabilityTheory.gaussianReal_apply m hv (Set.Icc (K : ℝ) ((K : ℝ) + 1))]
      have h_mono :
          ENNReal.ofReal (c_v⁻¹ * Real.exp (-(((K : ℝ) + 1 + |m|) ^ 2) / (2 * (v : ℝ)))) *
            volume (Set.Icc (K : ℝ) ((K : ℝ) + 1)) ≤
          ∫⁻ x in Set.Icc (K : ℝ) ((K : ℝ) + 1), gaussianPDF m v x ∂volume := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' measurableSet_Icc fun x hx ↦ ?_
        rw [gaussianPDF_def, ENNReal.ofReal_le_ofReal_iff (gaussianPDFReal_nonneg m v x),
          gaussianPDFReal_def]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr hcv_pos.le)
        have hxm_abs : |x - m| ≤ (K : ℝ) + 1 + |m| :=
          abs_le.mpr ⟨by linarith [hx.1, le_abs_self m], by linarith [hx.2, neg_abs_le m]⟩
        have hsq : (x - m) ^ 2 ≤ ((K : ℝ) + 1 + |m|) ^ 2 := by
          rw [← sq_abs (x - m)]; exact pow_le_pow_left₀ (abs_nonneg _) hxm_abs 2
        exact div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)
      have hvol : volume (Set.Icc (K : ℝ) ((K : ℝ) + 1)) = 1 := by
        rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one]
      simpa [hvol] using h_mono
    have hprod_lb :
        ENNReal.ofReal (Real.exp (Real.exp K) *
          (c_v⁻¹ * Real.exp (-(((K : ℝ) + 1 + |m|) ^ 2) / (2 * (v : ℝ))))) ≤ L := by
      have hmul := mul_le_mul_right hgauss_lb (ENNReal.ofReal (Real.exp (Real.exp K)))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)] at hmul
      exact hmul.trans hmarkov
    have hexp_cube : (K : ℝ) ^ 3 / 6 ≤ Real.exp K := by
      have hle : (K : ℝ) ^ 3 / (Nat.factorial 3 : ℝ) ≤
          ∑ i ∈ Finset.range 4, (K : ℝ) ^ i / (Nat.factorial i : ℝ) :=
        Finset.single_le_sum (fun i _ ↦ div_nonneg (pow_nonneg hK_nn i) (Nat.cast_nonneg _))
          (by decide : (3 : ℕ) ∈ Finset.range 4)
      have hsum := Real.sum_le_exp_of_nonneg hK_nn 4
      norm_num at hle; linarith
    have hgap : c_v * max R 0 + 1 ≤
        Real.exp K - ((K : ℝ) + 1 + |m|) ^ 2 / (2 * (v : ℝ)) := by
      have hK_lin : (K : ℝ) + 1 + |m| ≤ (K : ℝ) * (2 + |m|) := by nlinarith [abs_nonneg m]
      have hsq_b : ((K : ℝ) + 1 + |m|) ^ 2 ≤ (K : ℝ) ^ 2 * (2 + |m|) ^ 2 := by
        linarith [pow_le_pow_left₀ (by linarith [abs_nonneg m]) hK_lin 2]
      have hdiv : ((K : ℝ) + 1 + |m|) ^ 2 / (2 * (v : ℝ)) ≤
          (K : ℝ) ^ 2 * ((2 + |m|) ^ 2 / (2 * (v : ℝ))) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsq_b (by positivity)
      have h1 : c_v * max R 0 + 1 ≤ (K : ℝ) ^ 2 * (c_v * max R 0 + 1) := by
        nlinarith [show 1 ≤ (K : ℝ) ^ 2 by nlinarith, show 0 ≤ c_v * max R 0 + 1 by positivity]
      have hmul : (K : ℝ) ^ 2 * (c_v * max R 0 + 1) ≤
          (K : ℝ) ^ 2 * ((K : ℝ) / 6 - (2 + |m|) ^ 2 / (2 * (v : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      nlinarith
    have hR_le : R ≤ Real.exp (Real.exp K) *
        (c_v⁻¹ * Real.exp (-(((K : ℝ) + 1 + |m|) ^ 2) / (2 * (v : ℝ)))) := by
      rw [show Real.exp (Real.exp K) *
          (c_v⁻¹ * Real.exp (-(((K : ℝ) + 1 + |m|) ^ 2) / (2 * (v : ℝ)))) =
          c_v⁻¹ * Real.exp (Real.exp K - ((K : ℝ) + 1 + |m|) ^ 2 / (2 * (v : ℝ))) by
        rw [← mul_left_comm, ← Real.exp_add, sub_eq_add_neg, neg_div]]
      have hexp1 := Real.add_one_le_exp (Real.exp K - ((K : ℝ) + 1 + |m|) ^ 2 / (2 * (v : ℝ)))
      refine (le_max_left R 0).trans ?_
      rw [← inv_mul_cancel_left₀ hcv_pos.ne' (max R 0)]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hcv_pos.le)
    exact (ENNReal.ofReal_le_ofReal hR_le).trans hprod_lb
  by_contra hne
  have hlt' : ENNReal.ofReal (L.toReal + 1) ≤ ENNReal.ofReal L.toReal := by
    have h := h_all (L.toReal + 1); rwa [ENNReal.ofReal_toReal hne]
  linarith [(ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hlt']

private lemma integrable_expTerminalFunctional_trinomialPricePath
    (S₀ r σ : ℝ) {T c : ℝ} (hT : 0 < T) (hc : 1 ≤ c) (n : ℕ) :
    Integrable (expTerminalFunctional T hT.le)
      ((P_inf c hc).map (trinomialPricePath S₀ r σ T c hT n)) := by
  rw [integrable_map_measure
    (continuous_expTerminalFunctional T hT.le).aestronglyMeasurable
    (measurable_trinomialPricePath S₀ r σ T c hT n).aemeasurable]
  let C_n : ℝ := |(r - σ ^ 2 / 2) * (T / (n : ℝ))| + |σ * Real.sqrt (c * (T / (n : ℝ)))|
  refine Integrable.of_bound
    (((continuous_expTerminalFunctional T hT.le).measurable.comp
      (measurable_trinomialPricePath S₀ r σ T c hT n)).aestronglyMeasurable)
    (Real.exp (Real.exp (Real.log S₀ + (n : ℝ) * C_n))) (.of_forall fun w ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, expTerminalFunctional_apply, abs_of_pos (Real.exp_pos _),
    trinomialPricePath_apply, trinomialLogPricePath_apply_self]
  refine Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (add_le_add le_rfl ?_))
  have hsum : ∑ j ∈ Finset.range n, trinomialLogIncrement r σ (T / (n : ℝ)) c j w ≤
      ∑ _j ∈ Finset.range n, C_n :=
    Finset.sum_le_sum fun j _ ↦
      (le_abs_self _).trans (abs_trinomialLogIncrement_le r σ (T / (n : ℝ)) c j w)
  simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hsum

private lemma lintegral_expTerminalFunctional_gbm_eq_top
    {S₀ r σ T : ℝ} (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsPreBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    ∫⁻ f, ENNReal.ofReal (expTerminalFunctional T hT.le f)
      ∂(P'.map (gbmHorizonPath S₀ r σ T B hcont)) = ⊤ := by
  let T_nn : ℝ≥0 := ⟨T, hT.le⟩
  let m : ℝ := Real.log S₀ + (r - σ ^ 2 / 2) * T
  let Y : Ω' → ℝ := fun ω' ↦ m + σ * B T_nn ω'
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ) * T_nn
  have hv : v ≠ 0 := fun h ↦
    (mul_pos (sq_pos_of_pos hσ) hT).ne' (congrArg Subtype.val h)
  have hY : HasLaw Y (gaussianReal m v) P' := by
    have hmul := ProbabilityTheory.gaussianReal_const_mul (hB.hasLaw_eval T_nn) σ
    simpa only [Y, v, mul_zero, zero_add] using ProbabilityTheory.gaussianReal_const_add hmul m
  rw [lintegral_map'
    (continuous_expTerminalFunctional T hT.le).measurable.ennreal_ofReal.aemeasurable
    (aemeasurable_gbmHorizonPath S₀ r σ T hB hcont)]
  have hcomp : (fun ω' ↦ ENNReal.ofReal (expTerminalFunctional T hT.le
      (gbmHorizonPath S₀ r σ T B hcont ω'))) =
      fun ω' ↦ ENNReal.ofReal (Real.exp (Real.exp (Y ω'))) := by
    ext ω'
    simp only [expTerminalFunctional_apply, gbmHorizonPath_eq_exp_brownianLogPricePath hS₀,
      brownianLogPricePath_apply, Y, m, T_nn]
    rfl
  rw [hcomp, ← lintegral_map' (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (Real.exp x)))
    (Real.continuous_exp.comp Real.continuous_exp).measurable.ennreal_ofReal.aemeasurable
    hY.aemeasurable, hY.map_eq]
  exact lintegral_exp_exp_gaussianReal_eq_top m hv

/-- General counterexample to omitting boundedness in Definition 2 for any positive model
parameters `0 < S₀`, `0 < σ`, `0 < T`, and `1 ≤ c`. -/
theorem erratum_unbounded_continuous_counterexample_general
    {S₀ r σ T c : ℝ} (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    Continuous (expTerminalFunctional T hT.le) ∧
      (∀ M : ℝ, ∃ f : C(Set.Icc (0 : ℝ) T, ℝ), M < expTerminalFunctional T hT.le f) ∧
      (∀ n : ℕ, Integrable (expTerminalFunctional T hT.le)
        ((P_inf c hc).map (trinomialPricePath S₀ r σ T c hT n))) ∧
      (¬ Integrable (expTerminalFunctional T hT.le)
        (P'.map (gbmHorizonPath S₀ r σ T B hcont))) ∧
      Tendsto (fun n : ℕ ↦
        ∫ f, expTerminalFunctional T hT.le f ∂
          ((P_inf c hc).map (trinomialPricePath S₀ r σ T c hT n))) atTop atTop := by
  refine ⟨continuous_expTerminalFunctional T hT.le, ?_, ?_, ?_, ?_⟩
  · intro M
    refine ⟨ContinuousMap.const (Set.Icc (0 : ℝ) T) (Real.log (max M 1 + 1)), ?_⟩
    rw [expTerminalFunctional_apply, ContinuousMap.const_apply, Real.exp_log (by positivity)]
    exact lt_of_le_of_lt (le_max_left M 1) (lt_add_one _)
  · exact integrable_expTerminalFunctional_trinomialPricePath S₀ r σ hT hc
  · intro hint
    have hlt : (∫⁻ f, ‖expTerminalFunctional T hT.le f‖ₑ
        ∂(P'.map (gbmHorizonPath S₀ r σ T B hcont))) < ⊤ := hint.2
    have htop := lintegral_expTerminalFunctional_gbm_eq_top
      (S₀ := S₀) (r := r) (σ := σ) (T := T) hS₀ hσ hT hB.toIsPreBrownianReal hcont
    have heq : (∫⁻ f, ‖expTerminalFunctional T hT.le f‖ₑ
        ∂(P'.map (gbmHorizonPath S₀ r σ T B hcont))) =
        ∫⁻ f, ENNReal.ofReal (expTerminalFunctional T hT.le f)
          ∂(P'.map (gbmHorizonPath S₀ r σ T B hcont)) :=
      lintegral_congr fun f ↦ by
        rw [Real.eNorm_eq_ofReal_abs, expTerminalFunctional_apply, abs_of_pos (Real.exp_pos _)]
    rw [heq, htop] at hlt
    exact (lt_irrefl (⊤ : ℝ≥0∞)) hlt
  · rw [Filter.tendsto_atTop_atTop]
    intro R
    let νProb : ProbabilityMeasure C(Set.Icc (0 : ℝ) T, ℝ) :=
      processDistribution P' (aemeasurable_gbmHorizonPath S₀ r σ T hB.toIsPreBrownianReal hcont)
    let ν : Measure C(Set.Icc (0 : ℝ) T, ℝ) := (νProb : Measure C(Set.Icc (0 : ℝ) T, ℝ))
    have hν_eq : ν = P'.map (gbmHorizonPath S₀ r σ T B hcont) := coe_processDistribution _ _
    let v : ℕ → C(Set.Icc (0 : ℝ) T, ℝ) →ᵇ ℝ := fun M ↦
      BoundedContinuousFunction.mkOfBound
        ⟨fun f ↦ min (expTerminalFunctional T hT.le f) (M : ℝ),
          (continuous_expTerminalFunctional T hT.le).min continuous_const⟩
        (M : ℝ) fun f₁ f₂ ↦ by
          rw [ContinuousMap.coe_mk, Real.dist_eq, abs_sub_le_iff]
          have hf1 : 0 ≤ min (expTerminalFunctional T hT.le f₁) (M : ℝ) :=
            le_min (Real.exp_pos _).le (Nat.cast_nonneg M)
          have hf2 : 0 ≤ min (expTerminalFunctional T hT.le f₂) (M : ℝ) :=
            le_min (Real.exp_pos _).le (Nat.cast_nonneg M)
          exact ⟨by linarith [min_le_right (expTerminalFunctional T hT.le f₁) (M : ℝ)],
            by linarith [min_le_right (expTerminalFunctional T hT.le f₂) (M : ℝ)]⟩
    have hv_mono : ∀ᵐ f ∂ν, Monotone fun M : ℕ ↦ ENNReal.ofReal (v M f) :=
      .of_forall fun f M₁ M₂ hM ↦
        ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hM))
    have hv_tend : ∀ᵐ f ∂ν,
        Tendsto (fun M : ℕ ↦ ENNReal.ofReal (v M f)) atTop
          (𝓝 (ENNReal.ofReal (expTerminalFunctional T hT.le f))) := by
      refine .of_forall fun f ↦ tendsto_const_nhds.congr' ?_
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (expTerminalFunctional T hT.le f)
      refine (eventually_ge_atTop M₀).mono fun M hM ↦ ?_
      change ENNReal.ofReal (expTerminalFunctional T hT.le f) =
        ENNReal.ofReal (min (expTerminalFunctional T hT.le f) (M : ℝ))
      rw [min_eq_left (hM₀.trans (Nat.cast_le.mpr hM))]
    have hmct := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
      (fun M ↦ (v M).continuous.measurable.ennreal_ofReal.aemeasurable) hv_mono hv_tend
    have htop := lintegral_expTerminalFunctional_gbm_eq_top
      (S₀ := S₀) (r := r) (σ := σ) (T := T) hS₀ hσ hT hB.toIsPreBrownianReal hcont
    rw [← hν_eq] at htop; rw [htop] at hmct
    obtain ⟨M, hM_gt⟩ := (hmct.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top)).exists
    have hM_lt_top : ∫⁻ f, ENNReal.ofReal (v M f) ∂ν < ⊤ := by
      have hle : ∫⁻ f, ENNReal.ofReal (v M f) ∂ν ≤ ∫⁻ _f, ENNReal.ofReal (M : ℝ) ∂ν :=
        lintegral_mono fun f ↦
          ENNReal.ofReal_le_ofReal (min_le_right (expTerminalFunctional T hT.le f) (M : ℝ))
      rw [lintegral_const, measure_univ, mul_one] at hle
      exact hle.trans_lt ENNReal.ofReal_lt_top
    have hI_M : R + 1 < ∫ f, v M f ∂ν := by
      have hv_nn : ∀ f, 0 ≤ v M f := fun f ↦ le_min (Real.exp_pos _).le (Nat.cast_nonneg M)
      rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hv_nn)
        (v M).continuous.measurable.aestronglyMeasurable]
      by_contra hle
      rw [not_lt] at hle
      have h1 : ENNReal.ofReal (∫⁻ f, ENNReal.ofReal (v M f) ∂ν).toReal ≤
          ENNReal.ofReal (R + 1) := ENNReal.ofReal_le_ofReal hle
      rw [ENNReal.ofReal_toReal hM_lt_top.ne] at h1
      exact (not_le_of_gt hM_gt) h1
    have hconv :=
      (tendstoInDistribution_iff_forall_boundedContinuous_integral_tendsto.mp
        (tendstoInDistribution_trinomialPricePath (S₀ := S₀) (r := r) (σ := σ)
          hS₀ hT hc hB hcont)).2 (v M)
    rw [← hν_eq] at hconv
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (hconv.eventually (Ioi_mem_nhds (lt_trans (lt_add_one R) hI_M)))
    refine ⟨N, fun n hn ↦ (hN n hn).le.trans ?_⟩
    exact integral_mono ((v M).integrable _)
      (integrable_expTerminalFunctional_trinomialPricePath S₀ r σ hT hc n)
      fun f ↦ min_le_left (expTerminalFunctional T hT.le f) (M : ℝ)

/-- **Erratum 1**: on the paper's cubature trinomial model (`c = 3`, `S₀ = 1`, `r = 0`, `σ = 1`,
`T = 1`), `expTerminalFunctional 1 zero_le_one` is continuous and unbounded, integrable under
every `n`-step cubature path law, non-integrable under the limiting geometric Brownian motion law,
and has diverging expectations `∫ v dP_n → +∞`. -/
theorem erratum_unbounded_continuous_counterexample
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {B : ℝ≥0 → Ω' → ℝ} (hB : ProbabilityTheory.IsBrownianReal B P')
    (hcont : ∀ ω', Continuous (fun t ↦ B t ω')) :
    Continuous (expTerminalFunctional 1 zero_le_one) ∧
      (∀ M : ℝ, ∃ f : C(Set.Icc (0 : ℝ) 1, ℝ), M < expTerminalFunctional 1 zero_le_one f) ∧
      (∀ n : ℕ, Integrable (expTerminalFunctional 1 zero_le_one)
        (cubatureInfMeasure.map (cubatureTrinomialPricePath 1 0 1 1 zero_lt_one n))) ∧
      (¬ Integrable (expTerminalFunctional 1 zero_le_one)
        (P'.map (gbmHorizonPath 1 0 1 1 B hcont))) ∧
      Tendsto (fun n : ℕ ↦
        ∫ f, expTerminalFunctional 1 zero_le_one f ∂
          (cubatureInfMeasure.map (cubatureTrinomialPricePath 1 0 1 1 zero_lt_one n)))
        atTop atTop := by
  have hpath : cubatureTrinomialPricePath 1 0 1 1 zero_lt_one =
      trinomialPricePath 1 0 1 1 3 zero_lt_one :=
    funext fun n ↦ funext fun w ↦ cubatureTrinomialPricePath_def 1 0 1 1 zero_lt_one n w
  rw [cubatureInfMeasure_def, hpath]
  exact erratum_unbounded_continuous_counterexample_general
    zero_lt_one zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) ≤ 3) hB hcont

/-- **Sharp repair of Definition 2**: weak convergence in distribution on `C(Set.Icc 0 T, ℝ)` is
characterized by integral convergence against all *bounded* continuous test functions
`v : C(Set.Icc (0 : ℝ) T, ℝ) →ᵇ ℝ`. -/
theorem erratum_definition2_repaired_iff
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T : ℝ} {X : (n : ℕ) → Ω n → C(Set.Icc (0 : ℝ) T, ℝ)}
    {Z : Ω' → C(Set.Icc (0 : ℝ) T, ℝ)} :
    TendstoInDistribution X atTop Z P P' ↔
      ((∀ n, AEMeasurable (X n) (P n)) ∧ AEMeasurable Z P') ∧
        ∀ v : C(Set.Icc (0 : ℝ) T, ℝ) →ᵇ ℝ,
          Tendsto (fun n ↦ ∫ f, v f ∂((P n).map (X n))) atTop
            (𝓝 (∫ f, v f ∂(P'.map Z))) :=
  tendstoInDistribution_iff_forall_boundedContinuous_integral_tendsto

end Erratum1UnboundedFunctional

/-! ### Erratum 2: Modulus of continuity formula and fixed-`δ` probability substitution -/

section Erratum2ModulusAndTightness

private lemma exp_upLog_witness_ineq :
    let u₁ := trinomialUpLog 0 1 1 3
    let m₁ := trinomialMidLog 0 1 1
    let d₁ := trinomialDownLog 0 1 1 3
    max (Real.exp u₁) (max (Real.exp m₁) (Real.exp d₁)) * 1 <
      100 * (Real.exp u₁ - 1) := by
  intro u₁ m₁ d₁
  have hdm : Real.exp d₁ < Real.exp m₁ := by
    simpa only [trinomialDownFactor_def, trinomialMidFactor_def] using
      trinomialDownFactor_lt_trinomialMidFactor 0 zero_lt_one zero_lt_one (by norm_num)
  have hmu : Real.exp m₁ < Real.exp u₁ := by
    simpa only [trinomialMidFactor_def, trinomialUpFactor_def] using
      trinomialMidFactor_lt_trinomialUpFactor 0 zero_lt_one zero_lt_one (by norm_num)
  have hmax : max (Real.exp u₁) (max (Real.exp m₁) (Real.exp d₁)) = Real.exp u₁ := by
    rw [max_eq_left hdm.le, max_eq_left hmu.le]
  have hsqrt : 1 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hu_gt : (1 / 2 : ℝ) < u₁ := by
    have hu_eq : u₁ = -(1 / 2 : ℝ) + Real.sqrt 3 := by
      dsimp [u₁]; simp only [trinomialUpLog_def, mul_one, one_mul]; ring
    linarith
  have hexp_gt : (3 / 2 : ℝ) < Real.exp u₁ :=
    (by linarith [Real.add_one_lt_exp (by norm_num : (1 / 2 : ℝ) ≠ 0)] :
      (3 / 2 : ℝ) < Real.exp (1 / 2 : ℝ)).trans (Real.exp_strictMono hu_gt)
  rw [hmax, mul_one]; linarith

private lemma modulus_counterexample_of_endpoints (S₁ : C(Set.Icc (0 : ℝ) 1, ℝ))
    (hS0 : S₁ ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ = 100)
    (hS1 : S₁ ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ = 100 * Real.exp (trinomialUpLog 0 1 1 3)) :
    let u₁ := trinomialUpLog 0 1 1 3
    let m₁ := trinomialMidLog 0 1 1
    let d₁ := trinomialDownLog 0 1 1 3
    max (Real.exp u₁) (max (Real.exp m₁) (Real.exp d₁)) * 1 < S₁.modulusOfContinuity 1 ∧
      S₁.modulusOfContinuity 1 ≠ max (Real.exp u₁) (max (Real.exp m₁) (Real.exp d₁)) * 1 := by
  intro u₁ m₁ d₁
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
  have hdist : dist t₁ t₀ ≤ (1 : ℝ) := by rw [Subtype.dist_eq, Real.dist_eq]; norm_num [t₁, t₀]
  have hmod_ge : |S₁ t₁ - S₁ t₀| ≤ S₁.modulusOfContinuity 1 := by
    simpa [Real.dist_eq] using
      ContinuousMap.dist_le_modulusOfContinuity (γ := S₁) zero_le_one hdist
  have hval : 100 * (Real.exp u₁ - 1) ≤ S₁.modulusOfContinuity 1 := by
    refine le_trans ?_ hmod_ge
    rw [hS0, hS1]
    have hexp_pos : 1 ≤ Real.exp u₁ := by
      have h := exp_upLog_witness_ineq
      have hle : Real.exp u₁ ≤ max (Real.exp u₁) (max (Real.exp m₁) (Real.exp d₁)) * 1 := by simp
      linarith
    rw [show 100 * Real.exp u₁ - 100 = 100 * (Real.exp u₁ - 1) by ring,
      abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hexp_pos))]
  have hlt := exp_upLog_witness_ineq.trans_le hval
  exact ⟨hlt, hlt.ne'⟩

/-- Counterexample to the heuristic modulus identity
`g(S^n, δ) = max {e^{u_n}, e^{m_n}, e^{d_n}} δ` for `trinomialPricePath`. -/
theorem erratum_modulus_formula_counterexample_pricePath :
    let w : ℕ → Fin 3 := fun _ ↦ stepUp
    let S₁ := trinomialPricePath 100 0 1 1 3 zero_lt_one 1 w
    let u₁ := trinomialUpLog 0 1 1 3
    let m₁ := trinomialMidLog 0 1 1
    let d₁ := trinomialDownLog 0 1 1 3
    max (Real.exp u₁) (max (Real.exp m₁) (Real.exp d₁)) * 1 < S₁.modulusOfContinuity 1 ∧
      S₁.modulusOfContinuity 1 ≠ max (Real.exp u₁) (max (Real.exp m₁) (Real.exp d₁)) * 1 := by
  refine modulus_counterexample_of_endpoints _
    (trinomialPricePath_apply_zero (by norm_num : (0 : ℝ) < 100) 0 1 1 3 zero_lt_one 1 _) ?_
  rw [trinomialPricePath_apply_self (by norm_num : (0 : ℝ) < 100) 0 1 1 3 zero_lt_one 1 _,
    trinomialDiscretePrice_def, Finset.range_one, Finset.prod_singleton, Nat.cast_one, div_one,
    trinomialLogIncrement_stepUp _ _ _ _ rfl]

/-- Counterexample to the heuristic modulus identity
`g(S^n, δ) = max {e^{u_n}, e^{m_n}, e^{d_n}} δ` for `trinomialLinearPricePath`. -/
theorem erratum_modulus_formula_counterexample_linearPricePath :
    let w : ℕ → Fin 3 := fun _ ↦ stepUp
    let S₁ := trinomialLinearPricePath 100 0 1 1 3 zero_lt_one 1 w
    let u₁ := trinomialUpLog 0 1 1 3
    let m₁ := trinomialMidLog 0 1 1
    let d₁ := trinomialDownLog 0 1 1 3
    max (Real.exp u₁) (max (Real.exp m₁) (Real.exp d₁)) * 1 < S₁.modulusOfContinuity 1 ∧
      S₁.modulusOfContinuity 1 ≠ max (Real.exp u₁) (max (Real.exp m₁) (Real.exp d₁)) * 1 := by
  refine modulus_counterexample_of_endpoints _
    (trinomialLinearPricePath_apply_zero 100 0 1 1 3 zero_lt_one 1 _) ?_
  rw [trinomialLinearPricePath_apply_self 100 0 1 1 3 zero_lt_one 1 _,
    trinomialDiscretePrice_def, Finset.range_one, Finset.prod_singleton, Nat.cast_one, div_one,
    trinomialLogIncrement_stepUp _ _ _ _ rfl]

private lemma liminf_modulus_pos_of_tendstoInDistribution
    {S₀ r σ T c δ ε : ℝ} (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c)
    (hδ₀ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε)
    {F : ℕ → (ℕ → Fin 3) → C(Set.Icc (0 : ℝ) T, ℝ)} (hF_meas : ∀ n, Measurable (F n))
    (hconv : TendstoInDistribution F atTop
      (gbmHorizonPath S₀ r σ T ProbabilityTheory.gluedWienerProcess
        ProbabilityTheory.continuous_gluedWienerProcess)
      (fun _ ↦ P_inf c hc) ProbabilityTheory.stdWienerInfinitePi) :
    0 < Filter.liminf (fun n : ℕ ↦ (P_inf c hc) {w | ε ≤ (F n w).modulusOfContinuity δ}) atTop ∧
      0 < Filter.limsup
        (fun n : ℕ ↦ (P_inf c hc) {w | ε ≤ (F n w).modulusOfContinuity δ}) atTop := by
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
  let t₁ : Set.Icc (0 : ℝ) T := ⟨δ, ⟨hδ₀.le, hδT⟩⟩
  let G : Set C(Set.Icc (0 : ℝ) T, ℝ) := {f | ε < |f t₁ - f t₀|}
  have hG_open : IsOpen G :=
    isOpen_lt continuous_const ((continuous_eval_const t₁).sub (continuous_eval_const t₀)).abs
  have hG_sub : G ⊆ {f : C(Set.Icc (0 : ℝ) T, ℝ) | ε ≤ f.modulusOfContinuity δ} := fun f hf ↦ by
    have hdist : dist t₁ t₀ ≤ δ := by
      rw [Subtype.dist_eq, Real.dist_eq]; simp [t₁, t₀, abs_of_pos hδ₀]
    have hmod := ContinuousMap.dist_le_modulusOfContinuity hδ₀.le hdist (γ := f)
    rw [Real.dist_eq] at hmod
    exact le_trans (le_of_lt hf) hmod
  have hport := MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    hconv.tendsto hG_open
  let δ_nn : ℝ≥0 := ⟨δ, hδ₀.le⟩
  have hδ_ne : δ_nn ≠ 0 := fun h ↦ hδ₀.ne' (congrArg Subtype.val h)
  let Z : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω' ↦ ProbabilityTheory.gluedWienerProcess δ_nn ω'
  have hZ_eq : (ProbabilityTheory.gluedWienerProcess δ_nn -
      ProbabilityTheory.gluedWienerProcess 0) = Z := by
    ext ω'; simp [Z, ProbabilityTheory.gluedWienerProcess_zero]
  have hZ_law : HasLaw Z (gaussianReal 0 δ_nn) ProbabilityTheory.stdWienerInfinitePi := by
    rw [← hZ_eq]
    simpa only [tsub_zero] using
      ProbabilityTheory.hasLaw_sub_gluedWienerProcess (s := (0 : ℝ≥0)) (t := δ_nn) hδ₀.le
  let L : ℝ := (Real.log ((S₀ + ε) / S₀) - (r - σ ^ 2 / 2) * δ) / σ
  let s : Set ℝ := {x : ℝ | ε < |S₀ * Real.exp ((r - σ ^ 2 / 2) * δ + σ * x) - S₀|}
  have hs_real_pos : 0 < (gaussianReal 0 δ_nn).real s := by
    refine TauCeti.Probability.measureReal_gaussianReal_pos 0 hδ_ne (EReal.coe_lt_top L) ?_
    intro x hx
    rw [Set.mem_preimage, Set.mem_Ioo, EReal.coe_lt_coe_iff] at hx
    have hmul : Real.log ((S₀ + ε) / S₀) - (r - σ ^ 2 / 2) * δ < σ * x := by
      have hx_gt : L < x := hx.1
      dsimp [L] at hx_gt
      rwa [div_lt_iff₀' hσ] at hx_gt
    have hexp : (S₀ + ε) / S₀ < Real.exp ((r - σ ^ 2 / 2) * δ + σ * x) := by
      rw [← Real.exp_log (div_pos (add_pos hS₀ hε) hS₀)]
      exact Real.exp_strictMono (by linarith)
    have hmul_S0 : S₀ + ε < S₀ * Real.exp ((r - σ ^ 2 / 2) * δ + σ * x) :=
      (div_lt_iff₀' hS₀).mp hexp
    change ε < |S₀ * Real.exp ((r - σ ^ 2 / 2) * δ + σ * x) - S₀|
    exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hs_pos : 0 < (gaussianReal 0 δ_nn) s := by
    by_contra h0; rw [not_lt, le_zero_iff] at h0; simp [Measure.real, h0] at hs_real_pos
  have hs_meas : MeasurableSet s :=
    (isOpen_lt continuous_const (((Real.continuous_exp.comp
      (continuous_const.add (continuous_const.mul continuous_id))).const_mul S₀).sub
        continuous_const).abs).measurableSet
  have hgbm_pos :
      0 < (ProbabilityTheory.stdWienerInfinitePi.map
        (gbmHorizonPath S₀ r σ T ProbabilityTheory.gluedWienerProcess
          ProbabilityTheory.continuous_gluedWienerProcess)) G := by
    rw [Measure.map_apply_of_aemeasurable
      (aemeasurable_gbmHorizonPath S₀ r σ T
        ProbabilityTheory.isPreBrownianReal_gluedWienerProcess
        ProbabilityTheory.continuous_gluedWienerProcess) hG_open.measurableSet]
    have hsub_pre : Z ⁻¹' s ⊆
        gbmHorizonPath S₀ r σ T ProbabilityTheory.gluedWienerProcess
          ProbabilityTheory.continuous_gluedWienerProcess ⁻¹' G := by
      intro ω' hω'
      simp only [Set.mem_preimage, s, G, Set.mem_ofPred_eq] at hω' ⊢
      have h0 : gbmHorizonPath S₀ r σ T ProbabilityTheory.gluedWienerProcess
          ProbabilityTheory.continuous_gluedWienerProcess ω' t₀ = S₀ := by
        rw [gbmHorizonPath_apply, TauCeti.Probability.geometricBrownianMotion_def]; simp [t₀]
      have h1 : gbmHorizonPath S₀ r σ T ProbabilityTheory.gluedWienerProcess
          ProbabilityTheory.continuous_gluedWienerProcess ω' t₁ =
          S₀ * Real.exp ((r - σ ^ 2 / 2) * δ + σ * Z ω') := by
        rw [gbmHorizonPath_apply, TauCeti.Probability.geometricBrownianMotion_def]; rfl
      rwa [h0, h1]
    refine lt_of_lt_of_le hs_pos ?_
    rw [← hZ_law.map_eq, Measure.map_apply_of_aemeasurable hZ_law.aemeasurable hs_meas]
    exact measure_mono hsub_pre
  have hlim_le : Filter.liminf (fun n : ℕ ↦ ((P_inf c hc).map (F n)) G) atTop ≤
      Filter.liminf (fun n : ℕ ↦ (P_inf c hc) {w | ε ≤ (F n w).modulusOfContinuity δ}) atTop := by
    refine Filter.liminf_le_liminf (.of_forall fun n ↦ ?_)
    rw [Measure.map_apply (hF_meas n) hG_open.measurableSet]
    exact measure_mono fun w hw ↦ hG_sub hw
  have hliminf_pos : 0 < Filter.liminf (fun n : ℕ ↦
      (P_inf c hc) {w | ε ≤ (F n w).modulusOfContinuity δ}) atTop :=
    lt_of_lt_of_le (lt_of_lt_of_le hgbm_pos hport) hlim_le
  exact ⟨hliminf_pos, lt_of_lt_of_le hliminf_pos Filter.liminf_le_limsup⟩

/-- General counterexample to the probability substitution
`lim_{n → ∞} P{g(S^n, δ) ≥ ε} = P{δ ≥ ε} = 0` at fixed `0 < δ ≤ T` and `0 < ε` for both
`trinomialPricePath` and `trinomialLinearPricePath`. -/
theorem erratum_modulus_probability_substitution_false_general
    {S₀ r σ T c δ ε : ℝ} (hS₀ : 0 < S₀) (hσ : 0 < σ) (hT : 0 < T) (hc : 1 ≤ c)
    (hδ₀ : 0 < δ) (hδT : δ ≤ T) (hε : 0 < ε) :
    (0 < Filter.liminf (fun n : ℕ ↦
        (P_inf c hc) {w | ε ≤ (trinomialPricePath S₀ r σ T c hT n w).modulusOfContinuity δ})
        atTop ∧
      0 < Filter.limsup (fun n : ℕ ↦
        (P_inf c hc) {w | ε ≤ (trinomialPricePath S₀ r σ T c hT n w).modulusOfContinuity δ})
        atTop) ∧
    (0 < Filter.liminf (fun n : ℕ ↦
        (P_inf c hc)
          {w | ε ≤ (trinomialLinearPricePath S₀ r σ T c hT n w).modulusOfContinuity δ})
        atTop ∧
      0 < Filter.limsup (fun n : ℕ ↦
        (P_inf c hc)
          {w | ε ≤ (trinomialLinearPricePath S₀ r σ T c hT n w).modulusOfContinuity δ})
        atTop) :=
  ⟨liminf_modulus_pos_of_tendstoInDistribution hS₀ hσ hT hc hδ₀ hδT hε
    (measurable_trinomialPricePath S₀ r σ T c hT)
    (tendstoInDistribution_trinomialPricePath hS₀ hT hc
      ProbabilityTheory.isBrownianReal_gluedWienerProcess
      ProbabilityTheory.continuous_gluedWienerProcess),
   liminf_modulus_pos_of_tendstoInDistribution hS₀ hσ hT hc hδ₀ hδT hε
    (measurable_trinomialLinearPricePath S₀ r σ T c hT)
    (tendstoInDistribution_trinomialLinearPricePath hS₀ hT hc
      ProbabilityTheory.isBrownianReal_gluedWienerProcess
      ProbabilityTheory.continuous_gluedWienerProcess)⟩

/-- **Erratum 2**: at fixed `δ = 1 / 2 < 1 = ε` on the cubature trinomial model (`c = 3`,
`S₀ = 1`, `r = 0`, `σ = 1`, `T = 1`), both `liminf` and `limsup` of
`cubatureInfMeasure {w | 1 ≤ g(S^n, 1 / 2)}` are strictly positive for
`cubatureTrinomialPricePath` and `trinomialLinearPricePath`, refuting
`lim_{n → ∞} P{g(S^n, δ) ≥ ε} = P{δ ≥ ε} = 0`. -/
theorem erratum_modulus_probability_substitution_false :
    (0 < Filter.liminf (fun n : ℕ ↦
        cubatureInfMeasure
          {w | 1 ≤
            (cubatureTrinomialPricePath 1 0 1 1 zero_lt_one n w).modulusOfContinuity (1 / 2)})
        atTop ∧
      0 < Filter.limsup (fun n : ℕ ↦
        cubatureInfMeasure
          {w | 1 ≤
            (cubatureTrinomialPricePath 1 0 1 1 zero_lt_one n w).modulusOfContinuity (1 / 2)})
        atTop) ∧
    (0 < Filter.liminf (fun n : ℕ ↦
        cubatureInfMeasure
          {w | 1 ≤
            (trinomialLinearPricePath 1 0 1 1 3 zero_lt_one n w).modulusOfContinuity (1 / 2)})
        atTop ∧
      0 < Filter.limsup (fun n : ℕ ↦
        cubatureInfMeasure
          {w | 1 ≤
            (trinomialLinearPricePath 1 0 1 1 3 zero_lt_one n w).modulusOfContinuity (1 / 2)})
        atTop) := by
  have hpath : cubatureTrinomialPricePath 1 0 1 1 zero_lt_one =
      trinomialPricePath 1 0 1 1 3 zero_lt_one :=
    funext fun n ↦ funext fun w ↦ cubatureTrinomialPricePath_def 1 0 1 1 zero_lt_one n w
  rw [cubatureInfMeasure_def, hpath]
  exact erratum_modulus_probability_substitution_false_general
    zero_lt_one zero_lt_one zero_lt_one (by norm_num : (1 : ℝ) ≤ 3)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) zero_lt_one

/-- **Sharp repair of condition `(C₂)`**: after taking `limsup_{n → ∞}` first, the outer limit as
`δ ↓ 0` vanishes for every `ε > 0`, for both `trinomialPricePath` and
`trinomialLinearPricePath`. -/
theorem erratum_condition_C2_repaired {S₀ r σ T c : ℝ}
    (hS₀ : 0 < S₀) (hT : 0 < T) (hc : 1 ≤ c) :
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun δ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦
          (P_inf c hc)
            {w | ε ≤ (trinomialPricePath S₀ r σ T c hT n w).modulusOfContinuity δ}) atTop)
        (𝓝[>] 0) (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun δ : ℝ ↦
        Filter.limsup (fun n : ℕ ↦
          (P_inf c hc)
            {w | ε ≤ (trinomialLinearPricePath S₀ r σ T c hT n w).modulusOfContinuity δ})
          atTop)
        (𝓝[>] 0) (𝓝 0)) :=
  ⟨tendsto_limsup_modulusOfContinuity_trinomialPricePath hS₀ hT hc,
   tendsto_limsup_modulusOfContinuity_trinomialLinearPricePath hS₀ hT hc⟩

end Erratum2ModulusAndTightness

/-! ### Erratum 3: Sign error in standardized sum numerator -/

section Erratum3StandardizedSumSign

/-- Counterexample to the sign error in the standardized sum numerator of Step 3: at
`n = 1, u = 1, d = -1, p_u = 3 / 4, p_d = 1 / 4, w = fun _ ↦ stepUp`, the exact numerator from
the preceding line evaluates to `1 / 2`, whereas the printed `+ n(p_u - p_d)(u - d)/2` numerator
evaluates to `3 / 2`. -/
theorem erratum_standardizedSum_sign_counterexample :
    let n : ℕ := 1
    let u : ℝ := 1
    let d : ℝ := -1
    let p_u : ℝ := 3 / 4
    let p_d : ℝ := 1 / 4
    let w : ℕ → Fin 3 := fun _ ↦ stepUp
    let S_X : ℝ := ∑ i ∈ Finset.range n, trinomialSignRV i w
    let num_line543 : ℝ :=
      (u - d) / 2 * S_X + (n : ℝ) * (u + d) / 2 -
        (n : ℝ) / 2 * (u + d + (p_u - p_d) * (u - d))
    let num_line544_printed : ℝ :=
      (u - d) / 2 * S_X + (n : ℝ) * (u + d) / 2 - (n : ℝ) * (u + d) / 2 +
        (n : ℝ) * (p_u - p_d) * (u - d) / 2
    let denom : ℝ := Real.sqrt ((n : ℝ) / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2)
    let Z_line548 : ℝ :=
      (S_X - (n : ℝ) * (p_u - p_d)) /
        (Real.sqrt (n : ℝ) * Real.sqrt (p_u + p_d - (p_u - p_d) ^ 2))
    num_line543 = 1 / 2 ∧ num_line544_printed = 3 / 2 ∧ num_line543 ≠ num_line544_printed ∧
      num_line544_printed / denom ≠ Z_line548 := by
  intro n u d p_u p_d w S_X num_line543 num_line544_printed denom Z_line548
  have hSX : S_X = 1 := by simp [S_X, n, w, trinomialSignRV_stepUp]
  have h543 : num_line543 = 1 / 2 := by
    dsimp [num_line543, n, u, d, p_u, p_d]; rw [hSX]; norm_num
  have h544 : num_line544_printed = 3 / 2 := by
    dsimp [num_line544_printed, n, u, d, p_u, p_d]; rw [hSX]; norm_num
  have hdenom : denom = Real.sqrt (3 / 4) := by dsimp [denom, n, u, d, p_u, p_d]; norm_num
  have h548 : Z_line548 = (1 / 2) / Real.sqrt (3 / 4) := by
    dsimp [Z_line548, n, p_u, p_d]; rw [hSX]; norm_num
  have hsqrt_pos : 0 < Real.sqrt (3 / 4) := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨h543, h544, by linarith, ?_⟩
  rw [h544, hdenom, h548]
  intro h
  have hmul := congrArg (· * Real.sqrt (3 / 4)) h
  rw [div_mul_cancel₀ _ hsqrt_pos.ne', div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
  norm_num at hmul

/-- **Sharp repair of the Step 3 standardization identity**: replacing the erroneous `+` sign with
`- n * (p_u - p_d) * (u - d) / 2` makes the three algebraic forms of `Z_n` identically equal
whenever `0 < u - d` and `0 < p_u + p_d - (p_u - p_d) ^ 2`. -/
theorem erratum_standardizedSum_algebra_repaired
    (n : ℕ) {u d p_u p_d : ℝ} (hud : 0 < u - d) (hvar : 0 < p_u + p_d - (p_u - p_d) ^ 2)
    (s : ℝ) :
    (((u - d) / 2 * s + (n : ℝ) * (u + d) / 2) -
        (n : ℝ) / 2 * (u + d + (p_u - p_d) * (u - d))) /
        Real.sqrt ((n : ℝ) / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2) =
      ((u - d) / 2 * s + (n : ℝ) * (u + d) / 2 - (n : ℝ) * (u + d) / 2 -
          (n : ℝ) * (p_u - p_d) * (u - d) / 2) /
        (Real.sqrt (n : ℝ) * Real.sqrt (1 / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2)) ∧
      ((u - d) / 2 * s + (n : ℝ) * (u + d) / 2 - (n : ℝ) * (u + d) / 2 -
          (n : ℝ) * (p_u - p_d) * (u - d) / 2) /
        (Real.sqrt (n : ℝ) * Real.sqrt (1 / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2)) =
      (s - (n : ℝ) * (p_u - p_d)) /
        (Real.sqrt (n : ℝ) * Real.sqrt (p_u + p_d - (p_u - p_d) ^ 2)) := by
  have hnum_eq :
      ((u - d) / 2 * s + (n : ℝ) * (u + d) / 2) -
          (n : ℝ) / 2 * (u + d + (p_u - p_d) * (u - d)) =
        (u - d) / 2 * s + (n : ℝ) * (u + d) / 2 - (n : ℝ) * (u + d) / 2 -
          (n : ℝ) * (p_u - p_d) * (u - d) / 2 := by ring
  have hdenom1 :
      Real.sqrt ((n : ℝ) / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2) =
        Real.sqrt (n : ℝ) * Real.sqrt (1 / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2) := by
    rw [show (n : ℝ) / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2 =
        (n : ℝ) * (1 / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2) by ring,
      Real.sqrt_mul (Nat.cast_nonneg n)]
  have hdenom2 :
      Real.sqrt (1 / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2) =
        ((u - d) / 2) * Real.sqrt (p_u + p_d - (p_u - p_d) ^ 2) := by
    rw [show 1 / 4 * (p_u + p_d - (p_u - p_d) ^ 2) * (u - d) ^ 2 =
        (p_u + p_d - (p_u - p_d) ^ 2) * ((u - d) / 2) ^ 2 by ring,
      Real.sqrt_mul hvar.le, Real.sqrt_sq (by linarith), mul_comm]
  have hnum2 :
      (u - d) / 2 * s + (n : ℝ) * (u + d) / 2 - (n : ℝ) * (u + d) / 2 -
          (n : ℝ) * (p_u - p_d) * (u - d) / 2 =
        ((u - d) / 2) * (s - (n : ℝ) * (p_u - p_d)) := by ring
  refine ⟨by rw [hnum_eq, hdenom1], ?_⟩
  rw [hnum2, hdenom2]
  have hhalf : (u - d) / 2 ≠ 0 := by linarith
  field_simp [hhalf]

end Erratum3StandardizedSumSign

/-! ### Erratum 4: Log-price trajectory `f_w` vs. stock-price process `S^n` -/

section Erratum4LogPriceVsPrice

/-- **Erratum 4**: the continuous trajectory `trinomialLogPricePath` (`f_w`) starts at
`Real.log S₀ < S₀` for every `0 < S₀`, so the `3 ^ n`-atom law `P_n` on `{f_w}` models the
log-price process rather than the stock price process starting at `S₀`. -/
theorem erratum_logPrice_vs_price_initial
    {S₀ r σ T c : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    trinomialLogPricePath S₀ r σ T c hT n w ⟨0, Set.left_mem_Icc.mpr hT.le⟩ < S₀ := by
  rw [trinomialLogPricePath_apply_zero]
  exact (Real.log_le_sub_one_of_pos hS₀).trans_lt (sub_one_lt S₀)

/-- **Sharp repair of the Step 2 trajectory embedding**: for `0 < S₀`, both `trinomialPricePath`
and `trinomialLinearPricePath` satisfy `S^n(0) = S₀` and converge in distribution to
`gbmHorizonPath`. -/
theorem erratum_pricePath_initial_repaired
    {S₀ r σ T c : ℝ} (hS₀ : 0 < S₀) (hT : 0 < T) (n : ℕ) (w : ℕ → Fin 3) :
    trinomialPricePath S₀ r σ T c hT n w ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = S₀ ∧
      trinomialLinearPricePath S₀ r σ T c hT n w ⟨0, Set.left_mem_Icc.mpr hT.le⟩ = S₀ :=
  ⟨trinomialPricePath_apply_zero hS₀ r σ T c hT n w,
   trinomialLinearPricePath_apply_zero S₀ r σ T c hT n w⟩

end Erratum4LogPriceVsPrice

end Papers.arxiv_2204_10692
