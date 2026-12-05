module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bobrowski, "Concatenation of dishonest
   Feller processes, exit laws, and limit theorems on graphs", arXiv:2204.09354,
   https://arxiv.org/abs/2204.09354. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw
public import TauCeti.Analysis.CompletelyMonotone.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Analysis.CompletelyMonotone.Stieltjes.CompleteBernstein

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Reciprocal
import TauCeti.Analysis.CompletelyMonotone.Stieltjes.Pick
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.RunningMaximum
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Appendix: Exit Times, Complete Monotonicity of `k_λ`, and Boundary Algebra

This module formalizes the supporting appendix calculations from Adam Bobrowski,
*Concatenation of dishonest Feller processes, exit laws, and limit theorems on graphs*,
`arXiv:2204.09354`, Section 10:

1. **Two-barrier exit and reflected Brownian hitting Laplace transform (`\ref{ajeden}`)**:
   almost-sure finiteness, boundary characterization, and optional-stopping Laplace transform
   $\lambda \mapsto \cosh(\sqrt{2\lambda}(x - a/2)) / \cosh(\sqrt{2\lambda}(a/2))$ for the
   first exit of $x + W_t$ from $(0, a)$, pathwise identification with the hitting time of $0$
   for Brownian motion started at $x \in (0, r)$ and reflected at $r$, and concrete
   instantiation on `gluedWienerProcess` over `stdWienerInfinitePi`.
2. **Complete monotonicity of the reflected elastic exit kernel (`\ref{adwa}`)**:
   Pick-function proof that $\lambda \mapsto \sqrt{2\lambda} \tanh(\sqrt{2\lambda} r)$ is a
   complete Bernstein function, real-analytic smoothness at $\lambda = 0$ via even power series,
   complete monotonicity of `reflectedElasticKernel c r` on $[0, \infty)$, and existence of a
   representing Borel probability measure on $\mathbb{R}_{\ge 0}$.
3. **Example determinants, asymptotic limits, and star-graph derivative identity (`\ref{aff}`,
   `\ref{puff}`)**:
   positivity/magnitude bounds, exact hyperbolic determinant identities, small-parameter limits,
   and boundary derivative cancellation for the star-graph exit laws.

## Main declarations (in `Papers.arxiv_2204_09354`)

* Two-barrier & reflected exit: `twoBarrierExitTime`, `integral_exp_neg_mul_twoBarrierExitTime`,
  `reflectedAt`, `hittingAfter_reflectedAt_eq_twoBarrierExitTime`,
  `integral_exp_neg_mul_hittingAfter_reflectedAt`,
  `exists_gluedWiener_twoBarrier_and_reflected_witness`.
* Reflected elastic kernel: `reflectedElasticKernel`, `isCompletelyMonotone_reflectedElasticKernel`,
  `exists_probMeasure_laplaceTransform_reflectedElasticKernel`.
* Boundary algebra & star-graph identity: `exaCoefA11`–`exaMLam`, `half_exaDet_eq`,
  `half_exaDet1_eq`, `half_exaDet2_eq`, `half_exaCoefA21_add_exaCoefA22_eq`,
  `tendsto_neg_exaDet_div_sqrt`, `tendsto_exaDet_scaling_div_rpow`,
  `tendsto_exaCoefA21_add_exaCoefA22_div_four_mul`,
  `tendsto_exaCoefA21_add_exaCoefA22_scaling_div_two_mul`, `exaMLam_pos`,
  `exaStarExit_boundary_identity`, `exaStarExit_hasDerivAt_zero`.

## Source correspondence

* Section 10, `\ref{ajeden}` (ll. 1603–1606): `twoBarrierExitTime`,
  `integral_exp_neg_mul_twoBarrierExitTime`, `reflectedAt`,
  `hittingAfter_reflectedAt_eq_twoBarrierExitTime`,
  `integral_exp_neg_mul_hittingAfter_reflectedAt`,
  `exists_gluedWiener_twoBarrier_and_reflected_witness`.
* Section 10, `\ref{adwa}` (ll. 1610–1622): `reflectedElasticKernel`,
  `isCompletelyMonotone_reflectedElasticKernel`,
  `exists_probMeasure_laplaceTransform_reflectedElasticKernel`.
* Section 10, `\ref{aff}` (ll. 1625–1648): `exaCoefA11`–`exaMLam`, `half_exaDet_eq`,
  `half_exaDet1_eq`, `half_exaDet2_eq`, `half_exaCoefA21_add_exaCoefA22_eq`,
  `\eqref{aff:1}` (`tendsto_neg_exaDet_div_sqrt`, `tendsto_neg_exaDet1_div_sqrt`,
  `tendsto_neg_exaDet2_div_sqrt`), `\eqref{aff:2}` (`tendsto_exaDet_scaling_div_rpow`,
  `tendsto_exaDet1_scaling_div_rpow`, `tendsto_exaDet2_scaling_div_rpow`), `\eqref{aff:3}`
  (`tendsto_exaCoefA21_add_exaCoefA22_div_four_mul`), `\eqref{aff:4}`
  (`tendsto_exaCoefA21_add_exaCoefA22_scaling_div_two_mul`).
* Section 10, `\ref{puff}` (ll. 1649–1658): `exaMLam_pos`, `exaStarExit_boundary_identity`.

## Formalization Notes

* In `\ref{aff}` (l. 1628), the second term of $\frac{1}{2}\Delta$ is written with a `+` sign;
  the exact identity has a `-` sign (`half_exaDet_eq`), matching `\eqref{aff:1}` (l. 1633).
* In `\ref{aff}` (l. 1644), $\frac{1}{2}(a_{2,1}+a_{2,2})$ drops the factor $q$ in
  $(2\lambda q + d)$ and has a spurious factor $2$ on $\sqrt{2\lambda}(1 - q)$; the exact identity
  is `half_exaCoefA21_add_exaCoefA22_eq`.
* In `\eqref{aff:4}` (ll. 1647–1648), the scaling replaces $q$ instead of $d$ by $\varepsilon d$,
  writes $\lim_{\lambda \to 0^+}$ instead of $\lim_{\varepsilon \to 0^+}$, and omits a factor $2$
  in the denominator (`tendsto_exaCoefA21_add_exaCoefA22_scaling_div_two_mul`, matching Example 7).
* In `\ref{puff}` (ll. 1654–1657), $\alpha$ on the left-hand side of l. 1654 lacks its summation
  subscript $k$, and $\alpha_j$ is omitted from the right-hand sides of ll. 1655 and 1657
  (`exaStarExit_boundary_identity`).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal Nat NNReal Topology

namespace Papers.arxiv_2204_09354

/-! ### 1. Two-Barrier Exit and Reflected Brownian Hitting Laplace Transform -/

section TwoBarrierAndReflected

open TauCeti.Probability

/-- First exit time of `t ↦ x + W t ω` from the open interval `(0, a)`, expressed as the minimum
of the upward first-passage time of `W` to `a - x` and of `-W` to `x`. -/
def twoBarrierExitTime {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x a : ℝ) (ω : Ω) : WithTop ℝ≥0 :=
  min (levelPassageTime (fun t ω' ↦ W t ω') (a - x) ω)
    (levelPassageTime (fun t ω' ↦ -W t ω') x ω)

/-- Definitional unfolding of `twoBarrierExitTime`. -/
theorem twoBarrierExitTime_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x a : ℝ) (ω : Ω) :
    twoBarrierExitTime W x a ω =
      min (levelPassageTime (fun t ω' ↦ W t ω') (a - x) ω)
        (levelPassageTime (fun t ω' ↦ -W t ω') x ω) := rfl

/-- Brownian motion started at `x` and reflected at `r`: `t ↦ r - |r - (x + W t ω)|`. -/
def reflectedAt {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x r : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  r - |r - (x + W t ω)|

/-- Definitional unfolding of `reflectedAt`. -/
theorem reflectedAt_def {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (x r : ℝ) (t : ℝ≥0) (ω : Ω) :
    reflectedAt W x r t ω = r - |r - (x + W t ω)| := rfl

/-- Sample-path continuity of `reflectedAt W x r` from continuity of `W`. -/
theorem continuous_reflectedAt {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω} (hcont : Continuous (W · ω))
    (x r : ℝ) : Continuous (reflectedAt W x r · ω) :=
  continuous_const.sub (continuous_const.sub (continuous_const.add hcont)).abs

/-- For any continuous adapted process `W`, `twoBarrierExitTime W x a` is a stopping time. -/
theorem isStoppingTime_twoBarrierExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} (hW : Adapted ℱ W)
    (hcont : ∀ ω, Continuous (W · ω)) (x a : ℝ) :
    IsStoppingTime ℱ (twoBarrierExitTime W x a) :=
  (isStoppingTime_levelPassageTime hW hcont (a - x)).min
    (isStoppingTime_levelPassageTime (fun t ↦ (hW t).neg) (fun ω ↦ (hcont ω).neg) x)

/-- Borel measurability of `twoBarrierExitTime W x a` for continuous measurable processes. -/
@[fun_prop]
theorem measurable_twoBarrierExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {W : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω)) (x a : ℝ) :
    Measurable (twoBarrierExitTime W x a) :=
  (measurable_levelPassageTime hmeas hcont (a - x)).min
    (measurable_levelPassageTime (fun t ↦ (hmeas t).neg) (fun ω ↦ (hcont ω).neg) x)

private lemma le_of_le_levelPassageTime {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {a : ℝ} {ω : Ω}
    (hc : Continuous (X · ω)) (h0 : X 0 ω ≤ a) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ levelPassageTime X a ω) : X t ω ≤ a := by
  cases h : levelPassageTime X a ω with
  | top =>
    rw [levelPassageTime_def, ← NNReal.bot_eq_zero] at h
    exact (not_le.mp (hittingAfter_eq_top_iff.mp h t bot_le)).le
  | coe u =>
    exact (levelPassageTime_spec_of_lt_top hc h0 (h ▸ WithTop.coe_lt_top u)).2 t (h ▸ ht)

/-- Up to `twoBarrierExitTime W x a ω`, the trajectory `t ↦ x + W t ω` remains in `[0, a]`. -/
theorem mem_Icc_of_le_twoBarrierExitTime {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) {x a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ twoBarrierExitTime W x a ω) :
    x + W t ω ∈ Icc 0 a := by
  have h1 := le_of_le_levelPassageTime hcont (by linarith [h0, hxa]) (ht.trans (min_le_left _ _))
  have h2 := le_of_le_levelPassageTime hcont.neg (by linarith [h0, hx])
    (ht.trans (min_le_right _ _))
  exact ⟨by linarith, by linarith⟩

/-- When `twoBarrierExitTime W x a ω` is finite, `x + W` hits either `0` or `a` at that time. -/
theorem twoBarrierExitTime_terminal_eq_zero_or_eq {Ω : Type*} {W : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) {x a : ℝ} (hx : 0 ≤ x) (hxa : x ≤ a)
    (hfin : twoBarrierExitTime W x a ω < ⊤) :
    x + W ((twoBarrierExitTime W x a ω).untopD 0) ω = 0 ∨
      x + W ((twoBarrierExitTime W x a ω).untopD 0) ω = a := by
  let τ₁ := levelPassageTime (fun t ω' ↦ W t ω') (a - x) ω
  let τ₂ := levelPassageTime (fun t ω' ↦ -W t ω') x ω
  rcases le_total τ₁ τ₂ with h12 | h21
  · have hEq : twoBarrierExitTime W x a ω = τ₁ := min_eq_left h12
    have hspec := (levelPassageTime_spec_of_lt_top hcont (by linarith [h0, hxa]) (hEq ▸ hfin)).1
    exact Or.inr (by rw [hEq]; change W (τ₁.untopD 0) ω = a - x at hspec; linarith)
  · have hEq : twoBarrierExitTime W x a ω = τ₂ := min_eq_right h21
    have hspec :=
      (levelPassageTime_spec_of_lt_top hcont.neg (by linarith [h0, hx]) (hEq ▸ hfin)).1
    exact Or.inl (by rw [hEq]; change -W (τ₂.untopD 0) ω = x at hspec; linarith)

/-- Almost-sure finiteness of `twoBarrierExitTime W x a` whenever `x < a`. -/
theorem prob_twoBarrierExitTime_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x a : ℝ} (hxa : x < a) :
    P {ω | twoBarrierExitTime W x a ω < ⊤} = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp1 := hW.prob_levelPassageTime_driftedBrownian_lt_top hcont h0 (le_rfl : (0 : ℝ) ≤ 0)
    (sub_pos.mpr hxa)
  rw [driftedBrownian_zero_one] at hp1
  exact le_antisymm prob_le_one
    (hp1 ▸ measure_mono fun ω (hω : levelPassageTime W (a - x) ω < ⊤) ↦
      lt_of_le_of_lt (min_le_left _ _) hω)

/-- Almost-everywhere finiteness of `twoBarrierExitTime W x a` whenever `x < a`. -/
theorem ae_twoBarrierExitTime_lt_top {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x a : ℝ} (hxa : x < a) :
    ∀ᵐ ω ∂P, twoBarrierExitTime W x a ω < ⊤ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmeas := measurable_twoBarrierExitTime
    (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont x a
  exact (mem_ae_iff_prob_eq_one (measurableSet_lt hmeas measurable_const)).mpr
    (prob_twoBarrierExitTime_lt_top hW hcont h0 hxa)

/-- Almost everywhere, `x + W` takes value `0` or `a` at `twoBarrierExitTime W x a`. -/
theorem ae_twoBarrierExitTime_terminal_eq_zero_or_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x a : ℝ} (hx : 0 < x) (hxa : x < a) :
    ∀ᵐ ω ∂P, x + W ((twoBarrierExitTime W x a ω).untopD 0) ω = 0 ∨
      x + W ((twoBarrierExitTime W x a ω).untopD 0) ω = a :=
  (ae_twoBarrierExitTime_lt_top hW hcont h0 hxa).mono fun ω hfin ↦
    twoBarrierExitTime_terminal_eq_zero_or_eq (hcont ω) (h0 ω) hx.le hxa.le hfin

private lemma stoppedValue_exponentialMartingale_min_const {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (θ : ℝ) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) (T : ℝ≥0) :
    Integrable
      (stoppedValue (exponentialMartingale θ W) (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P ∧
    ∫ ω, stoppedValue (exponentialMartingale θ W)
      (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω ∂P = 1 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let σn : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (TauCeti.dyadicCeilTime n (τ ω)) (T : WithTop ℝ≥0)
  have hσn_st : ∀ n, IsStoppingTime ℱ (σn n) := fun n ↦
    (hτ.dyadicCeilTime n).min (isStoppingTime_const ℱ T)
  have hσn_cnt : ∀ n, (range (σn n)).Countable := fun n ↦
    (TauCeti.countable_range_dyadicCeilTime τ n).range_min
      ((countable_singleton _).mono range_const_subset)
  have hσn_le : ∀ n ω, σn n ω ≤ T := fun n ω ↦ min_le_right _ _
  have hM := hW.martingale_exponentialMartingale θ
  have hint_n : ∀ n, Integrable (stoppedValue (exponentialMartingale θ W) (σn n)) P := fun n ↦
    hM.integrable_stoppedValue_of_countable_range (hσn_st n) (hσn_cnt n) (hσn_le n)
  have hexp_n : ∀ n, ∫ ω, stoppedValue (exponentialMartingale θ W) (σn n) ω ∂P = 1 := fun n ↦ by
    have hce := hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range
      (hσn_st n) (hσn_le n) (hσn_cnt n)
    rw [integral_congr_ae hce, integral_condExp, hW.integral_exponentialMartingale θ T]
  let bound : Ω → ℝ := fun ω ↦ (⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)).toReal
  have hrc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ W u ω) (Ioi t) t :=
    Eventually.of_forall fun ω t _ ↦ (hcont ω).continuousAt.continuousWithinAt
  have hlt_top := hW.lintegral_iSup_exponentialMartingale_lt_top hrc θ
  have hmeas_sup :
      AEMeasurable (fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)) P :=
    aemeasurable_iSup_le_ofReal (fun t ↦ (hW.integrable_exponentialMartingale θ t).aemeasurable)
      (Eventually.of_forall fun ω t _ ↦ by
        simp_rw [exponentialMartingale_def]
        exact ((((hcont ω).continuousAt.continuousWithinAt).const_mul θ).sub
          (((NNReal.continuous_coe.const_mul (θ ^ 2)).div_const 2).continuousWithinAt)).rexp)
  have hae_ne_top : ∀ᵐ ω ∂P, (⨆ t ≤ T, ENNReal.ofReal (exponentialMartingale θ W t ω)) ≠ ∞ :=
    (ae_lt_top' hmeas_sup hlt_top.ne).mono fun _ h ↦ h.ne
  have hint_bound : Integrable bound P :=
    integrable_toReal_of_lintegral_ne_top hmeas_sup hlt_top.ne
  have hbd_of : ∀ (σ : Ω → WithTop ℝ≥0) (_ : ∀ ω, σ ω ≤ T),
      ∀ᵐ ω ∂P, ‖stoppedValue (exponentialMartingale θ W) σ ω‖ ≤ bound ω := fun σ hσ ↦ by
    filter_upwards [hae_ne_top] with ω hfin
    rw [stoppedValue, Real.norm_eq_abs, abs_of_pos (exponentialMartingale_pos θ W _ ω)]
    have hle_T : (σ ω).untopA ≤ T := by
      cases hval : σ ω with
      | top => exact False.elim (WithTop.not_top_le_coe T (hval ▸ hσ ω))
      | coe u => simpa using WithTop.coe_le_coe.mp (hval ▸ hσ ω)
    have hmono := ENNReal.toReal_mono hfin (le_iSup₂
      (f := fun t _ ↦ ENNReal.ofReal (exponentialMartingale θ W t ω)) (σ ω).untopA hle_T)
    rwa [ENNReal.toReal_ofReal (exponentialMartingale_pos θ W _ ω).le] at hmono
  have hlim_pt : ∀ ω, Tendsto (fun n ↦ stoppedValue (exponentialMartingale θ W) (σn n) ω)
      atTop (𝓝 (stoppedValue (exponentialMartingale θ W)
        (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0)) ω)) := fun ω ↦ by
    have hZ_cont : Continuous (fun u ↦ exponentialMartingale θ W u ω) := by
      simp_rw [exponentialMartingale_def]
      exact Real.continuous_exp.comp ((continuous_const.mul (hcont ω)).sub
        ((continuous_const.mul NNReal.continuous_coe).div_const 2))
    simpa only [stoppedProcess_eq_stoppedValue_apply, min_comm (T : WithTop ℝ≥0), σn] using
      TauCeti.tendsto_stoppedProcess_dyadicCeilTime (exponentialMartingale θ W) τ T ω
        hZ_cont.continuousAt.continuousWithinAt
  have haesm : AEStronglyMeasurable
      (stoppedValue (exponentialMartingale θ W) (fun ω' ↦ min (τ ω') (T : WithTop ℝ≥0))) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hint_n n).aestronglyMeasurable)
      (Eventually.of_forall hlim_pt)
  have hlim_int := tendsto_integral_of_dominated_convergence bound
    (fun n ↦ (hint_n n).aestronglyMeasurable) hint_bound (fun n ↦ hbd_of (σn n) (hσn_le n))
    (Eventually.of_forall hlim_pt)
  simp_rw [hexp_n] at hlim_int
  exact ⟨hint_bound.mono' haesm (hbd_of _ fun _ ↦ min_le_right _ _),
    tendsto_nhds_unique hlim_int tendsto_const_nhds⟩

private lemma cosh_le_cosh_of_abs_le {u b : ℝ} (h : |u| ≤ b) : Real.cosh u ≤ Real.cosh b := by
  rw [← Real.cosh_abs u, Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp |u| ≤ Real.exp b := Real.exp_le_exp.mpr h
  have hmul : Real.exp (-|u|) - Real.exp (-b) =
      Real.exp (-(b + |u|)) * (Real.exp b - Real.exp |u|) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add]; congr 2 <;> ring
  have hdiff : Real.exp (-|u|) - Real.exp (-b) ≤ Real.exp b - Real.exp |u| := by
    rw [hmul]
    exact mul_le_of_le_one_left (sub_nonneg.mpr h1)
      (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg u]))
  linarith

/-- **Two-barrier exit Laplace transform** (for `0 ≤ lam`): for `0 < x < a`,
`E[exp (-lam * twoBarrierExitTime W x a)]` equals
`cosh (√(2 * lam) * (x - a / 2)) / cosh (√(2 * lam) * (a / 2))`. -/
theorem integral_exp_neg_mul_twoBarrierExitTime_of_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x a lam : ℝ} (hx : 0 < x) (hxa : x < a) (hlam : 0 ≤ lam) :
    ∫ ω, Real.exp (-lam * (((twoBarrierExitTime W x a ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.cosh (√(2 * lam) * (x - a / 2)) / Real.cosh (√(2 * lam) * (a / 2)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := twoBarrierExitTime W x a
  let θ := √(2 * lam)
  have hθ_nonneg : 0 ≤ θ := Real.sqrt_nonneg _
  have hθ_sq : θ ^ 2 / 2 = lam := by rw [Real.sq_sqrt (by positivity)]; ring
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_twoBarrierExitTime hW.adapted hcont x a
  let F : ℕ → Ω → ℝ := fun N ω ↦
    1 / 2 * (Real.exp (θ * (x - a / 2)) *
        stoppedValue (exponentialMartingale θ W)
          (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω +
      Real.exp (-θ * (x - a / 2)) *
        stoppedValue (exponentialMartingale (-θ) W)
          (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω)
  have hF_eq : ∀ (N : ℕ) (ω : Ω),
      let u := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA
      F N ω = Real.cosh (θ * (x + W u ω - a / 2)) * Real.exp (-lam * (u : ℝ)) := by
    intro N ω u
    dsimp only [F, stoppedValue, u]
    rw [exponentialMartingale_def, exponentialMartingale_def, Real.cosh_eq]
    have h1 : Real.exp (θ * (x - a / 2)) *
        Real.exp (θ * W (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA ω -
          θ ^ 2 * ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) / 2) =
        Real.exp (θ * (x + W (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA ω - a / 2)) *
          Real.exp (-lam * ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      linear_combination -((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) * hθ_sq
    have h2 : Real.exp (-θ * (x - a / 2)) *
        Real.exp ((-θ) * W (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA ω -
          (-θ) ^ 2 * ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) / 2) =
        Real.exp (-(θ * (x + W (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA ω - a / 2))) *
          Real.exp (-lam * ((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add, neg_sq]; congr 1
      linear_combination -((min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA : ℝ) * hθ_sq
    rw [h1, h2]; ring
  have hstep_pos :=
    fun N : ℕ ↦ stoppedValue_exponentialMartingale_min_const hW hcont θ hτ_st (N : ℝ≥0)
  have hstep_neg :=
    fun N : ℕ ↦ stoppedValue_exponentialMartingale_min_const hW hcont (-θ) hτ_st (N : ℝ≥0)
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) P := fun N ↦
    ((((hstep_pos N).1.aestronglyMeasurable.const_mul _).add
      (((hstep_neg N).1.aestronglyMeasurable).const_mul _)).const_mul _)
  have hF_bound : ∀ N, ∀ᵐ ω ∂P, ‖F N ω‖ ≤ Real.cosh (θ * (a / 2)) := fun N ↦
    Eventually.of_forall fun ω ↦ by
      rw [hF_eq N ω, Real.norm_eq_abs, abs_of_pos (mul_pos (Real.cosh_pos _) (Real.exp_pos _))]
      let u := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA
      have hu_le : (u : WithTop ℝ≥0) ≤ τ ω := by
        cases hval : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) with
        | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (hval ▸ min_le_right _ _))
        | coe v =>
          have hv : u = v := by
            rw [show u = (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA from rfl, hval]; rfl
          exact hv ▸ hval ▸ min_le_left _ _
      have hmem := mem_Icc_of_le_twoBarrierExitTime (hcont ω) (h0 ω) hx.le hxa.le hu_le
      have habs : |θ * (x + W u ω - a / 2)| ≤ θ * (a / 2) := by
        rw [abs_mul, abs_of_nonneg hθ_nonneg]
        exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
          hθ_nonneg
      exact (mul_le_mul (cosh_le_cosh_of_abs_le habs)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) u.2))
        (Real.exp_pos _).le (Real.cosh_pos _).le).trans_eq (mul_one _)
  have hF_int : ∀ N, ∫ ω, F N ω ∂P = Real.cosh (θ * (x - a / 2)) := fun N ↦ by
    dsimp only [F]
    rw [integral_const_mul,
      integral_add ((hstep_pos N).1.const_mul _) ((hstep_neg N).1.const_mul _),
      integral_const_mul, integral_const_mul, (hstep_pos N).2, (hstep_neg N).2, Real.cosh_eq,
      neg_mul]
    ring
  let g : Ω → ℝ := fun ω ↦
    Real.cosh (θ * (a / 2)) * Real.exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ))
  have hg_lim : ∀ᵐ ω ∂P, Tendsto (fun N ↦ F N ω) atTop (𝓝 (g ω)) := by
    filter_upwards [ae_twoBarrierExitTime_lt_top hW hcont h0 hxa] with ω hfin
    cases hτ_val : τ ω with
    | top => exact False.elim (hfin.ne hτ_val)
    | coe u =>
      have huntop : (τ ω).untopD 0 = u := by rw [hτ_val]; rfl
      have hterm := twoBarrierExitTime_terminal_eq_zero_or_eq (hcont ω) (h0 ω) hx.le hxa.le hfin
      change x + W ((τ ω).untopD 0) ω = 0 ∨ x + W ((τ ω).untopD 0) ω = a at hterm
      rw [huntop] at hterm
      have hcosh_u : Real.cosh (θ * (x + W u ω - a / 2)) = Real.cosh (θ * (a / 2)) := by
        rcases hterm with hzero | ha
        · rw [hzero, zero_sub, mul_neg, Real.cosh_neg]
        · rw [ha, show a - a / 2 = a / 2 by ring]
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
      have huN : u ≤ (N : ℝ≥0) :=
        NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
      have huntopA : (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA = u := by
        rw [hτ_val, min_eq_left (WithTop.coe_le_coe.mpr huN)]; rfl
      have hF_u := hF_eq N ω
      dsimp only at hF_u
      rw [huntopA] at hF_u
      rw [hF_u, hcosh_u]; simp [g, huntop]
  have hlim_int := tendsto_integral_of_dominated_convergence (fun _ ↦ Real.cosh (θ * (a / 2)))
    hF_meas (integrable_const _) hF_bound hg_lim
  simp_rw [hF_int] at hlim_int
  have hint_g : ∫ ω, g ω ∂P = Real.cosh (θ * (x - a / 2)) :=
    tendsto_nhds_unique hlim_int tendsto_const_nhds
  rw [show g = fun ω ↦ Real.cosh (θ * (a / 2)) *
      Real.exp (-lam * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) from rfl, integral_const_mul] at hint_g
  exact eq_div_of_mul_eq (Real.cosh_pos _).ne' (by linarith)

/-- **Two-barrier exit Laplace transform**: for `0 < x < a` and `0 < lam`,
`E[exp (-lam * twoBarrierExitTime W x a)]` equals
`cosh (√(2 * lam) * (x - a / 2)) / cosh (√(2 * lam) * (a / 2))`. -/
theorem integral_exp_neg_mul_twoBarrierExitTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x a lam : ℝ} (hx : 0 < x) (hxa : x < a) (hlam : 0 < lam) :
    ∫ ω, Real.exp (-lam * (((twoBarrierExitTime W x a ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.cosh (√(2 * lam) * (x - a / 2)) / Real.cosh (√(2 * lam) * (a / 2)) :=
  integral_exp_neg_mul_twoBarrierExitTime_of_nonneg hW hcont h0 hx hxa hlam.le

/-- Pathwise equivalence between the first time the reflected process `r - |r - (x + W_t)|`
reaches `(-∞, 0]` and the two-barrier exit time of `W` from `(-x, 2r - x)`. -/
theorem hittingAfter_reflectedAt_eq_twoBarrierExitTime {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (x r : ℝ) (ω : Ω) :
    hittingAfter (reflectedAt W x r) (Iic 0) 0 ω = twoBarrierExitTime W x (2 * r) ω := by
  classical
  have hmem_iff : ∀ t : ℝ≥0, reflectedAt W x r t ω ∈ Iic 0 ↔
      W t ω ∈ Ici (2 * r - x) ∨ (-W) t ω ∈ Ici x := fun t ↦ by
    simp only [mem_Iic, mem_Ici, reflectedAt_def, Pi.neg_apply, sub_nonpos]
    exact ⟨fun h ↦ (le_abs.mp h).elim (fun h1 ↦ Or.inr (by linarith))
      (fun h2 ↦ Or.inl (by linarith)),
      fun h ↦ h.elim (fun h1 ↦ le_abs.mpr (Or.inr (by linarith)))
        (fun h2 ↦ le_abs.mpr (Or.inl (by linarith)))⟩
  let S₁ : Set ℝ≥0 := {t | 0 ≤ t ∧ W t ω ∈ Ici (2 * r - x)}
  let S₂ : Set ℝ≥0 := {t | 0 ≤ t ∧ (-W) t ω ∈ Ici x}
  have hS_union : {t : ℝ≥0 | 0 ≤ t ∧ reflectedAt W x r t ω ∈ Iic 0} = S₁ ∪ S₂ := by
    ext t; simp only [mem_ofPred_eq, mem_union, S₁, S₂, hmem_iff, and_or_left]
  rw [twoBarrierExitTime_def, levelPassageTime_def, levelPassageTime_def]
  have hhit_eq : ∀ (X : ℝ≥0 → Ω → ℝ) (s : Set ℝ),
      hittingAfter X s 0 ω =
        if (∃ t ≥ (0 : ℝ≥0), X t ω ∈ s) then
          ((sInf {t : ℝ≥0 | 0 ≤ t ∧ X t ω ∈ s} : ℝ≥0) : WithTop ℝ≥0)
        else ⊤ := fun X s ↦ congrFun (hittingAfter_def X s 0) ω
  rw [hhit_eq (reflectedAt W x r) (Iic 0), hhit_eq (fun t ω' ↦ W t ω') (Ici (2 * r - x)),
    hhit_eq (fun t ω' ↦ -W t ω') (Ici x)]
  have hS1 : {t : ℝ≥0 | 0 ≤ t ∧ W t ω ∈ Ici (2 * r - x)} = S₁ := rfl
  have hS2 : {t : ℝ≥0 | 0 ≤ t ∧ -W t ω ∈ Ici x} = S₂ := rfl
  have h1_iff : (∃ t ≥ (0 : ℝ≥0), W t ω ∈ Ici (2 * r - x)) ↔ S₁.Nonempty := Iff.rfl
  have h2_iff : (∃ t ≥ (0 : ℝ≥0), -W t ω ∈ Ici x) ↔ S₂.Nonempty := Iff.rfl
  have hU_iff : (∃ t ≥ (0 : ℝ≥0), reflectedAt W x r t ω ∈ Iic 0) ↔ (S₁ ∪ S₂).Nonempty := by
    constructor
    · rintro ⟨t, ht0, ht⟩
      exact (hmem_iff t).mp ht |>.elim (fun h ↦ ⟨t, Or.inl ⟨ht0, h⟩⟩)
        (fun h ↦ ⟨t, Or.inr ⟨ht0, h⟩⟩)
    · rintro ⟨t, ht | ht⟩
      · exact ⟨t, ht.1, (hmem_iff t).mpr (Or.inl ht.2)⟩
      · exact ⟨t, ht.1, (hmem_iff t).mpr (Or.inr ht.2)⟩
  rw [hU_iff, h1_iff, h2_iff, hS_union, hS1, hS2]
  by_cases h1 : S₁.Nonempty <;> by_cases h2 : S₂.Nonempty
  · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd (h1.mono subset_union_left) nh),
      ite_eq_left_iff.mpr (fun nh ↦ absurd h1 nh), ite_eq_left_iff.mpr (fun nh ↦ absurd h2 nh),
      csInf_union ⟨0, fun _ _ ↦ bot_le⟩ h1 ⟨0, fun _ _ ↦ bot_le⟩ h2, WithTop.coe_min]
  · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd (h1.mono subset_union_left) nh),
      ite_eq_left_iff.mpr (fun nh ↦ absurd h1 nh), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      Set.not_nonempty_iff_eq_empty.mp h2, union_empty, min_top_right]
  · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd (h2.mono subset_union_right) nh),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun nh ↦ absurd h2 nh),
      Set.not_nonempty_iff_eq_empty.mp h1, empty_union, min_top_left]
  · simp [h1, h2]

/-- **Reflected Brownian hitting Laplace transform**: for `0 < x < r` and `0 < lam`,
`E[exp (-lam * hittingAfter (reflectedAt W x r) (Iic 0) 0)]` equals
`cosh (√(2 * lam) * (r - x)) / cosh (√(2 * lam) * r)`. -/
theorem integral_exp_neg_mul_hittingAfter_reflectedAt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {x r lam : ℝ} (hx : 0 < x) (hxr : x < r) (hlam : 0 < lam) :
    ∫ ω, Real.exp
        (-lam * (((hittingAfter (reflectedAt W x r) (Iic 0) 0 ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      Real.cosh (√(2 * lam) * (r - x)) / Real.cosh (√(2 * lam) * r) := by
  have hEq : (fun ω ↦ Real.exp (-lam *
        (((hittingAfter (reflectedAt W x r) (Iic 0) 0 ω).untopD 0 : ℝ≥0) : ℝ))) =
      fun ω ↦ Real.exp (-lam * (((twoBarrierExitTime W x (2 * r) ω).untopD 0 : ℝ≥0) : ℝ)) := by
    ext ω; rw [hittingAfter_reflectedAt_eq_twoBarrierExitTime]
  rw [hEq, integral_exp_neg_mul_twoBarrierExitTime hW hcont h0 hx (by linarith) hlam]
  rw [show x - 2 * r / 2 = -(r - x) by ring, show 2 * r / 2 = r by ring, mul_neg, Real.cosh_neg]

/-- **Non-vacuity witness on standard Wiener space**: `gluedWienerProcess` over
`stdWienerInfinitePi` satisfies all hypotheses of the two-barrier exit and reflected Brownian
hitting Laplace transform theorems. -/
theorem exists_gluedWiener_twoBarrier_and_reflected_witness {x r lam : ℝ}
    (hx : 0 < x) (hxr : x < r) (hlam : 0 < lam) :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      stdWienerInfinitePi {ω | twoBarrierExitTime gluedWienerProcess x (2 * r) ω < ⊤} = 1 ∧
      (∫ ω, Real.exp (-lam *
          (((twoBarrierExitTime gluedWienerProcess x (2 * r) ω).untopD 0 : ℝ≥0) : ℝ))
          ∂stdWienerInfinitePi =
        Real.cosh (√(2 * lam) * (r - x)) / Real.cosh (√(2 * lam) * r)) ∧
      (∫ ω, Real.exp (-lam *
          (((hittingAfter (reflectedAt gluedWienerProcess x r) (Iic 0) 0 ω).untopD 0 :
            ℝ≥0) : ℝ)) ∂stdWienerInfinitePi =
        Real.cosh (√(2 * lam) * (r - x)) / Real.cosh (√(2 * lam) * r)) := by
  have hmeas : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hfilt := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hmeas
  have hcont := continuous_gluedWienerProcess
  have h0 := gluedWienerProcess_zero
  refine ⟨inferInstance,
    prob_twoBarrierExitTime_lt_top hfilt hcont h0 (by linarith), ?_,
    integral_exp_neg_mul_hittingAfter_reflectedAt hfilt hcont h0 hx hxr hlam⟩
  have h := integral_exp_neg_mul_twoBarrierExitTime hfilt hcont h0 hx (by linarith : x < 2 * r) hlam
  rwa [show x - 2 * r / 2 = -(r - x) by ring, show 2 * r / 2 = r by ring,
    mul_neg, Real.cosh_neg] at h

end TwoBarrierAndReflected

/-! ### 2. Complete Monotonicity of the Reflected Elastic Exit Kernel `k_λ` -/

section ReflectedElasticKernel

/-- Reflected elastic exit kernel
`k_λ = c cosh(√(2λ) r) / (c cosh(√(2λ) r) + √(2λ) sinh(√(2λ) r))`. -/
def reflectedElasticKernel (c r lam : ℝ) : ℝ :=
  c * Real.cosh (√(2 * lam) * r) /
    (c * Real.cosh (√(2 * lam) * r) + √(2 * lam) * Real.sinh (√(2 * lam) * r))

/-- Definitional unfolding of `reflectedElasticKernel`. -/
theorem reflectedElasticKernel_def (c r lam : ℝ) :
    reflectedElasticKernel c r lam =
      c * Real.cosh (√(2 * lam) * r) /
        (c * Real.cosh (√(2 * lam) * r) + √(2 * lam) * Real.sinh (√(2 * lam) * r)) := rfl

/-- Normalization at zero: `reflectedElasticKernel c r 0 = 1` whenever `c ≠ 0`. -/
@[simp]
theorem reflectedElasticKernel_zero {c r : ℝ} (hc : c ≠ 0) :
    reflectedElasticKernel c r 0 = 1 := by
  simp [reflectedElasticKernel_def, hc]

/-- Reciprocal representation of `reflectedElasticKernel` via `√(2λ) * tanh(√(2λ) r)`. -/
theorem reflectedElasticKernel_eq_mul_inv (c r lam : ℝ) :
    reflectedElasticKernel c r lam =
      c * (c + √(2 * lam) * Real.tanh (√(2 * lam) * r))⁻¹ := by
  have hc_pos : 0 < Real.cosh (√(2 * lam) * r) := Real.cosh_pos _
  rw [reflectedElasticKernel_def, Real.tanh_eq_sinh_div_cosh]
  field_simp [hc_pos.ne']

private noncomputable def sqrtTwoC (z : ℂ) : ℂ :=
  Complex.exp (Complex.log (2 * z) / 2)

private lemma log_two_mul_div_two_im {z : ℂ} :
    (Complex.log (2 * z) / 2).im = Complex.arg (2 * z) / 2 := by
  rw [show (Complex.log (2 * z) / 2 : ℂ) = Complex.log (2 * z) / ((2 : ℝ) : ℂ) by norm_num,
    Complex.div_ofReal_im, Complex.log_im]

private lemma sqrtTwoC_re_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < (sqrtTwoC z).re := by
  have h2z : 2 * z ∈ slitPlane := by
    simpa using TauCeti.ofReal_mul_mem_slitPlane (c := (2 : ℝ)) two_pos hz
  have harg_lt : Complex.arg (2 * z) < π := by
    rw [Complex.arg_lt_pi_iff]
    exact (Complex.mem_slitPlane_iff.mp h2z).elim (fun h ↦ Or.inl h.le) Or.inr
  have him_mem : (Complex.log (2 * z) / 2).im ∈ Ioo (-(π / 2)) (π / 2) := by
    rw [log_two_mul_div_two_im]
    exact ⟨by linarith [Complex.neg_pi_lt_arg (2 * z)], by linarith⟩
  rw [sqrtTwoC, Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo him_mem)

private lemma sqrtTwoC_im_pos {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    0 < (sqrtTwoC z).im := by
  have him : 0 < (2 * z).im := by
    change 0 < z.im at hz
    simpa using mul_pos two_pos hz
  have harg_pos : 0 < Complex.arg (2 * z) := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) ?_
    intro h0
    linarith [(Complex.arg_eq_zero_iff.mp h0.symm).2]
  have harg_lt : Complex.arg (2 * z) < π := Complex.arg_lt_pi_iff.mpr (Or.inr him.ne')
  have him_mem : (Complex.log (2 * z) / 2).im ∈ Ioo 0 π := by
    rw [log_two_mul_div_two_im]
    exact ⟨by linarith, by linarith [Real.pi_pos]⟩
  rw [sqrtTwoC, Complex.exp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi him_mem.1 him_mem.2)

private lemma cosh_ne_zero_of_re_pos {ζ : ℂ} (hre : 0 < ζ.re) : Complex.cosh ζ ≠ 0 := by
  intro h0
  change (Complex.exp ζ + Complex.exp (-ζ)) / 2 = 0 at h0
  rw [div_eq_zero_iff] at h0
  rcases h0 with hsum | h2
  · have hnorm : ‖Complex.exp ζ‖ = ‖Complex.exp (-ζ)‖ := by
      rw [eq_neg_of_add_eq_zero_left hsum, norm_neg]
    simp only [Complex.norm_exp, Complex.neg_re, Real.exp_eq_exp] at hnorm
    linarith
  · norm_num at h2

private lemma sqrtTwoC_ofReal {t : ℝ} (ht : 0 < t) :
    sqrtTwoC (t : ℂ) = ((√(2 * t) : ℝ) : ℂ) := by
  have h2t : 0 < 2 * t := by positivity
  rw [sqrtTwoC, show (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_log h2t.le,
    show ((Real.log (2 * t) : ℝ) : ℂ) / 2 = ((Real.log (2 * t) / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, Complex.ofReal_inj, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2t]
  congr 1; ring

private lemma complex_sinh_mul_conj_cosh {u v : ℝ} :
    Complex.sinh ((u : ℂ) + (v : ℂ) * Complex.I) *
        conj (Complex.cosh ((u : ℂ) + (v : ℂ) * Complex.I)) =
      ((Real.sinh (2 * u) : ℂ) + Complex.I * (Real.sin (2 * v) : ℂ)) / 2 := by
  let ζ : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
  have hconj_cosh : conj (Complex.cosh ζ) = Complex.cosh (conj ζ) := by
    change conj ((Complex.exp ζ + Complex.exp (-ζ)) / 2) =
      (Complex.exp (conj ζ) + Complex.exp (-conj ζ)) / 2
    rw [map_div₀, map_add, Complex.exp_conj, ← map_neg, Complex.exp_conj, map_ofNat]
  have hadd : ζ + conj ζ = ((2 * u : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [ζ]; ring
    · simp [ζ]
  have hsub : ζ - conj ζ = ((2 * v : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [ζ]
    · simp [ζ]; ring
  have hprod : 4 * (Complex.sinh ζ * conj (Complex.cosh ζ)) =
      (Complex.exp (ζ + conj ζ) - Complex.exp (-(ζ + conj ζ))) +
        (Complex.exp (ζ - conj ζ) - Complex.exp (-(ζ - conj ζ))) := by
    rw [hconj_cosh]
    change 4 * (((Complex.exp ζ - Complex.exp (-ζ)) / 2) *
      ((Complex.exp (conj ζ) + Complex.exp (-conj ζ)) / 2)) = _
    have hexp1 : Complex.exp ζ * Complex.exp (conj ζ) = Complex.exp (ζ + conj ζ) :=
      (Complex.exp_add _ _).symm
    have hexp2 : Complex.exp ζ * Complex.exp (-conj ζ) = Complex.exp (ζ - conj ζ) := by
      rw [← Complex.exp_add, sub_eq_add_neg]
    have hexp3 : Complex.exp (-ζ) * Complex.exp (conj ζ) = Complex.exp (-(ζ - conj ζ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hexp4 : Complex.exp (-ζ) * Complex.exp (-conj ζ) = Complex.exp (-(ζ + conj ζ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination hexp1 + hexp2 - hexp3 - hexp4
  have hsinh2u : Complex.exp ((2 * u : ℝ) : ℂ) - Complex.exp (-((2 * u : ℝ) : ℂ)) =
      2 * (Real.sinh (2 * u) : ℂ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub,
      Real.sinh_eq]
    push_cast; ring
  have hsin2v : Complex.exp (((2 * v : ℝ) : ℂ) * Complex.I) -
      Complex.exp (-(((2 * v : ℝ) : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin (2 * v) : ℂ) := by
    have hneg : -(((2 * v : ℝ) : ℂ) * Complex.I) = ((-2 * v : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I,
      show ((-2 * v : ℝ) : ℂ) = -((2 * v : ℝ) : ℂ) by push_cast; ring,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    ring
  rw [show Complex.sinh ζ * conj (Complex.cosh ζ) =
      (4 * (Complex.sinh ζ * conj (Complex.cosh ζ))) / 4 by ring, hprod, hadd, hsub,
    hsinh2u, hsin2v]
  ring

/-- `lam ↦ √(2 * lam) * tanh (√(2 * lam) * r)` is a complete Bernstein function for `0 < r`. -/
theorem isCompleteBernsteinFunction_sqrt_two_mul_tanh {r : ℝ} (hr : 0 < r) :
    TauCeti.IsCompleteBernsteinFunction
      (fun lam : ℝ ↦ √(2 * lam) * Real.tanh (√(2 * lam) * r)) := by
  let f : ℝ → ℝ := fun lam ↦ √(2 * lam) * Real.tanh (√(2 * lam) * r)
  let F : ℂ → ℂ := fun z ↦
    sqrtTwoC z * Complex.sinh ((r : ℂ) * sqrtTwoC z) / Complex.cosh ((r : ℂ) * sqrtTwoC z)
  rw [TauCeti.isCompleteBernsteinFunction_iff_continuousWithinAt_nonneg_exists_analyticOnNhd]
  have hf_cont : Continuous f := by
    simp only [f, Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).mul
      ((Real.continuous_sinh.comp
        ((Real.continuous_sqrt.comp (by fun_prop)).mul continuous_const)).div
        (Real.continuous_cosh.comp ((Real.continuous_sqrt.comp (by fun_prop)).mul continuous_const))
        fun x ↦ (Real.cosh_pos _).ne')
  refine ⟨hf_cont.continuousWithinAt, fun t ht ↦ ?_, F, ?_, fun t ht ↦ ?_, fun z hz ↦ ?_⟩
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos _).le)
  · intro z hz
    have h2z : 2 * z ∈ slitPlane := by
      simpa using TauCeti.ofReal_mul_mem_slitPlane (c := (2 : ℝ)) two_pos hz
    have hw_ana : AnalyticAt ℂ sqrtTwoC z :=
      (((analyticAt_clog h2z).comp
        (analyticAt_const.mul analyticAt_id)).div analyticAt_const (by norm_num)).cexp
    have hnum : AnalyticAt ℂ (fun w ↦ sqrtTwoC w * Complex.sinh ((r : ℂ) * sqrtTwoC w)) z :=
      hw_ana.mul ((Complex.differentiable_sinh.analyticAt _).comp (analyticAt_const.mul hw_ana))
    have hden : AnalyticAt ℂ (fun w ↦ Complex.cosh ((r : ℂ) * sqrtTwoC w)) z :=
      (Complex.differentiable_cosh.analyticAt _).comp (analyticAt_const.mul hw_ana)
    have hne : Complex.cosh ((r : ℂ) * sqrtTwoC z) ≠ 0 := cosh_ne_zero_of_re_pos
      (by simpa [Complex.re_ofReal_mul] using mul_pos hr (sqrtTwoC_re_pos hz))
    exact hnum.div hden hne
  · dsimp only [F, f]
    rw [sqrtTwoC_ofReal ht, Real.tanh_eq_sinh_div_cosh]
    have harg : (r : ℂ) * ((√(2 * t) : ℝ) : ℂ) = ((√(2 * t) * r : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]; push_cast; ring
  · have hz_slit : z ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hz.ne')
    let u := r * (sqrtTwoC z).re
    let v := r * (sqrtTwoC z).im
    have hu : 0 < u := mul_pos hr (sqrtTwoC_re_pos hz_slit)
    have hv : 0 < v := mul_pos hr (sqrtTwoC_im_pos hz)
    let ζ : ℂ := (r : ℂ) * sqrtTwoC z
    have hζ_eq : ζ = (u : ℂ) + (v : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [ζ, u, v]
    have hcosh_ne : Complex.cosh ζ ≠ 0 :=
      cosh_ne_zero_of_re_pos (by simpa [ζ, Complex.re_ofReal_mul] using hu)
    have hns : 0 < Complex.normSq (Complex.cosh ζ) := Complex.normSq_pos.mpr hcosh_ne
    have hFz : F z = ((r⁻¹ : ℝ) : ℂ) * (ζ * (Complex.sinh ζ * conj (Complex.cosh ζ))) /
        ((Complex.normSq (Complex.cosh ζ) : ℝ) : ℂ) := by
      dsimp only [F]
      have h1 : (Complex.cosh ζ) * conj (Complex.cosh ζ) =
          ((Complex.normSq (Complex.cosh ζ) : ℝ) : ℂ) := Complex.mul_conj _
      rw [div_eq_div_iff hcosh_ne (Complex.ofReal_ne_zero.mpr hns.ne'), ← h1, Complex.ofReal_inv]
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      dsimp only [ζ]; field_simp [hr0]
    have him_num : (ζ * (Complex.sinh ζ * conj (Complex.cosh ζ))).im =
        (v * Real.sinh (2 * u) + u * Real.sin (2 * v)) / 2 := by
      rw [hζ_eq, complex_sinh_mul_conj_cosh,
        show ((Real.sinh (2 * u) : ℂ) + Complex.I * (Real.sin (2 * v) : ℂ)) / 2 =
          ((Real.sinh (2 * u) / 2 : ℝ) : ℂ) + ((Real.sin (2 * v) / 2 : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
      simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hsinh_ge : 2 * u ≤ Real.sinh (2 * u) := Real.self_le_sinh_iff.mpr (by positivity)
    have hsin_ge : -(2 * v) ≤ Real.sin (2 * v) := by
      have habs := (Real.abs_sin_le_abs (x := 2 * v)).trans_eq (abs_of_pos (by positivity))
      linarith [(abs_le.mp habs).1]
    have him_nonneg : 0 ≤ (ζ * (Complex.sinh ζ * conj (Complex.cosh ζ))).im := by
      rw [him_num]; nlinarith
    rw [hFz, Complex.div_ofReal_im, Complex.im_ofReal_mul]
    exact div_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) him_nonneg) hns.le

private lemma differentiable_evenSeries (r : ℝ) (k : ℕ) :
    Differentiable ℂ (fun z : ℂ ↦ ∑' n : ℕ, ((2 : ℂ) * (r : ℂ) ^ 2 * z) ^ n / ↑(2 * n + k)!) :=
  fun z₀ ↦ by
    let R : ℝ := ‖z₀‖ + 1
    have hR : 0 < R := by positivity
    let a : ℝ := √(2 * r ^ 2 * R)
    have hu : Summable (fun n : ℕ ↦ a ^ (2 * n) / ↑(2 * n)!) := (Real.hasSum_cosh a).summable
    have hdiff : DifferentiableOn ℂ
        (fun w : ℂ ↦ ∑' n : ℕ, ((2 : ℂ) * (r : ℂ) ^ 2 * w) ^ n / ↑(2 * n + k)!)
        (Metric.ball 0 R) := by
      refine Complex.differentiableOn_tsum_of_summable_norm hu
        (fun n ↦ (by fun_prop : Differentiable ℂ _).differentiableOn) Metric.isOpen_ball
        fun n w hw ↦ ?_
      have hwR : ‖w‖ ≤ R := (mem_ball_zero_iff.mp hw).le
      rw [norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_natCast,
        Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hnum : (2 * r ^ 2 * ‖w‖) ^ n ≤ a ^ (2 * n) := by
        rw [pow_mul, show a ^ 2 = 2 * r ^ 2 * R from Real.sq_sqrt (by positivity)]
        exact pow_le_pow_left₀ (by positivity) (by gcongr) n
      have hden : ((2 * n)! : ℝ) ≤ ((2 * n + k)! : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right (2 * n) k)
      exact (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans
        (div_le_div_of_nonneg_left (pow_nonneg (Real.sqrt_nonneg _) _)
          (by exact_mod_cast Nat.factorial_pos _) hden)
    exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr (by linarith)))

private noncomputable def coshHalf (r : ℝ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((2 : ℂ) * (r : ℂ) ^ 2 * z) ^ n / ↑(2 * n)!

private noncomputable def sinhHalf (r : ℝ) (z : ℂ) : ℂ :=
  (r : ℂ) * ∑' n : ℕ, ((2 : ℂ) * (r : ℂ) ^ 2 * z) ^ n / ↑(2 * n + 1)!

private lemma coshHalf_re_of_nonneg {r t : ℝ} (ht : 0 ≤ t) :
    (coshHalf r (t : ℂ)).re = Real.cosh (√(2 * t) * r) := by
  have hterm : ∀ n : ℕ, ((2 : ℂ) * (r : ℂ) ^ 2 * (t : ℂ)) ^ n / ↑(2 * n)! =
      (((√(2 * t) * r) ^ (2 * n) / ↑(2 * n)! : ℝ) : ℂ) := fun n ↦ by
    have hsq : (√(2 * t) * r) ^ (2 * n) = (2 * r ^ 2 * t) ^ n := by
      rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq]; push_cast; rfl
  rw [coshHalf]; simp_rw [hterm]
  have hsumℂ : ∑' n : ℕ, (((√(2 * t) * r) ^ (2 * n) / ↑(2 * n)! : ℝ) : ℂ) =
      ((Real.cosh (√(2 * t) * r) : ℝ) : ℂ) := by
    simpa only [Complex.ofRealCLM_apply] using
      (Complex.ofRealCLM.hasSum (Real.hasSum_cosh (√(2 * t) * r))).tsum_eq
  rw [hsumℂ, Complex.ofReal_re]

private lemma two_mul_sinhHalf_re_of_nonneg {r t : ℝ} (ht : 0 ≤ t) :
    2 * t * (sinhHalf r (t : ℂ)).re = √(2 * t) * Real.sinh (√(2 * t) * r) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  have hs_pos : 0 < √(2 * t) := Real.sqrt_pos.mpr (by positivity)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp [sinhHalf]
  have hsr : √(2 * t) * r ≠ 0 := mul_ne_zero hs_pos.ne' hr0
  have hterm : ∀ n : ℕ, ((2 : ℂ) * (r : ℂ) ^ 2 * (t : ℂ)) ^ n / ↑(2 * n + 1)! =
      (((2 * r ^ 2 * t) ^ n / ↑(2 * n + 1)! : ℝ) : ℂ) := fun n ↦ by push_cast; rfl
  have hsumℝ : HasSum (fun n : ℕ ↦ (2 * r ^ 2 * t) ^ n / ↑(2 * n + 1)!)
      (Real.sinh (√(2 * t) * r) / (√(2 * t) * r)) := by
    have hs_eq : (fun n : ℕ ↦ (2 * r ^ 2 * t) ^ n / ↑(2 * n + 1)!) =
        fun n ↦ (√(2 * t) * r)⁻¹ * ((√(2 * t) * r) ^ (2 * n + 1) / ↑(2 * n + 1)!) := by
      ext n
      have hsq : (√(2 * t) * r) ^ (2 * n) = (2 * r ^ 2 * t) ^ n := by
        rw [pow_mul, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [pow_succ _ (2 * n), hsq]; field_simp [hsr]
    rw [hs_eq, div_eq_inv_mul]
    exact (Real.hasSum_sinh (√(2 * t) * r)).mul_left _
  have hsumℂ : (sinhHalf r (t : ℂ)).re = r * (Real.sinh (√(2 * t) * r) / (√(2 * t) * r)) := by
    rw [sinhHalf]; simp_rw [hterm]
    have h1 := (Complex.ofRealCLM.hasSum hsumℝ).tsum_eq
    change ((r : ℂ) * ∑' n : ℕ, (Complex.ofRealCLM ((2 * r ^ 2 * t) ^ n / ↑(2 * n + 1)!))).re = _
    rw [h1, Complex.ofRealCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsumℂ]
  have hsq : √(2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have h2t : 2 * t / √(2 * t) = √(2 * t) := by rw [div_eq_iff hs_pos.ne', ← sq, hsq]
  calc 2 * t * (r * (Real.sinh (√(2 * t) * r) / (√(2 * t) * r)))
      = (2 * t / √(2 * t)) * Real.sinh (√(2 * t) * r) := by field_simp [hr0, hs_pos.ne']
    _ = √(2 * t) * Real.sinh (√(2 * t) * r) := by rw [h2t]

private lemma contDiffOn_Ici_reflectedElasticKernel {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (reflectedElasticKernel c r) (Ici 0) := by
  let num : ℝ → ℝ := fun t ↦ c * (coshHalf r (t : ℂ)).re
  let den : ℝ → ℝ := fun t ↦ c * (coshHalf r (t : ℂ)).re + 2 * t * (sinhHalf r (t : ℂ)).re
  have hcd : Differentiable ℂ (coshHalf r) := by
    change Differentiable ℂ (fun z ↦ coshHalf r z)
    simpa [coshHalf] using differentiable_evenSeries r 0
  have hsd : Differentiable ℂ (sinhHalf r) := (differentiable_evenSeries r 1).const_mul (r : ℂ)
  have hc_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (coshHalf r (t : ℂ)).re) :=
    Complex.reCLM.contDiff.comp ((hcd.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  have hs_cd : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (sinhHalf r (t : ℂ)).re) :=
    Complex.reCLM.contDiff.comp ((hsd.contDiff.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  have hnum_cd : ContDiff ℝ (⊤ : ℕ∞) num := contDiff_const.mul hc_cd
  have hden_cd : ContDiff ℝ (⊤ : ℕ∞) den := hnum_cd.add ((contDiff_const.mul contDiff_id).mul hs_cd)
  have hden_ne : ∀ t ∈ Ici (0 : ℝ), den t ≠ 0 := fun t (ht : 0 ≤ t) ↦ by
    dsimp only [den]
    rw [coshHalf_re_of_nonneg ht, two_mul_sinhHalf_re_of_nonneg ht]
    linarith [mul_pos hc (Real.cosh_pos (√(2 * t) * r)),
      mul_nonneg (Real.sqrt_nonneg (2 * t))
        (Real.sinh_nonneg_iff.mpr (by positivity : 0 ≤ √(2 * t) * r))]
  have heq : EqOn (reflectedElasticKernel c r) (fun t ↦ num t / den t) (Ici 0) := fun t ht ↦ by
    dsimp only [num, den, reflectedElasticKernel]
    rw [coshHalf_re_of_nonneg ht, two_mul_sinhHalf_re_of_nonneg ht]
  exact ((hnum_cd.contDiffOn).div (hden_cd.contDiffOn) hden_ne).congr heq

private lemma contDiffOn_iteratedDerivWithin_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (Ici 0))
    (n : ℕ) : ContDiffOn ℝ (⊤ : ℕ∞) (iteratedDerivWithin n f (Ici 0)) (Ici 0) := by
  have hu : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
  induction n with
  | zero => simpa [iteratedDerivWithin_zero] using hf
  | succ k ih => simpa [iteratedDerivWithin_succ] using ih.derivWithin (m := (⊤ : ℕ∞)) hu (by simp)

/-- Closed-half-line complete monotonicity of `reflectedElasticKernel c r` (`ContinuousOn` on
`[0, ∞)` and completely monotone on `(0, ∞)`). -/
theorem isContinuousCompletelyMonotoneOnIoi_reflectedElasticKernel {c r : ℝ} (hc : 0 < c)
    (hr : 0 < r) : TauCeti.IsContinuousCompletelyMonotoneOnIoi (reflectedElasticKernel c r) := by
  have hg : TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun u : ℝ ↦ c * (c + u)⁻¹) :=
    (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
      (TauCeti.isCompletelyMonotone_inv_const_add hc)).smul hc.le
  have hf : TauCeti.IsBernsteinFunction
      (fun lam : ℝ ↦ √(2 * lam) * Real.tanh (√(2 * lam) * r)) :=
    (isCompleteBernsteinFunction_sqrt_two_mul_tanh hr).isBernsteinFunction
  exact (hg.comp_isBernsteinFunction hf).congr fun lam _ ↦ reflectedElasticKernel_eq_mul_inv c r lam

/-- **Complete monotonicity of `reflectedElasticKernel c r`** on `[0, ∞)` for `c > 0` and
`r > 0`. -/
theorem isCompletelyMonotone_reflectedElasticKernel {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    TauCeti.IsCompletelyMonotone (reflectedElasticKernel c r) := by
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (reflectedElasticKernel c r) (Ici 0) :=
    contDiffOn_Ici_reflectedElasticKernel hc hr.le
  have hcm : TauCeti.IsContinuousCompletelyMonotoneOnIoi (reflectedElasticKernel c r) :=
    isContinuousCompletelyMonotoneOnIoi_reflectedElasticKernel hc hr
  refine ⟨hsmooth, fun n t ht ↦ ?_⟩
  have hpos_sign : ∀ s : ℝ, 0 < s →
      0 ≤ (-1 : ℝ) ^ n * iteratedDerivWithin n (reflectedElasticKernel c r) (Ici 0) s := by
    intro s hs
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 s :=
      mem_of_superset (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hs)) Ioi_subset_Ici_self
    have hca : ContDiffAt ℝ (n : WithTop ℕ∞) (reflectedElasticKernel c r) s :=
      (hsmooth.contDiffAt hnhds).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hca (mem_Ici.mpr hs.le)]
    exact hcm.isCompletelyMonotoneOnIoi.neg_one_pow_mul_iteratedDeriv_nonneg n hs
  rcases ht.lt_or_eq with ht_pos | rfl
  · exact hpos_sign t ht_pos
  · have hc_n : ContinuousOn (fun s : ℝ ↦
        (-1 : ℝ) ^ n * iteratedDerivWithin n (reflectedElasticKernel c r) (Ici 0) s) (Ici 0) :=
      continuousOn_const.mul (contDiffOn_iteratedDerivWithin_Ici hsmooth n).continuousOn
    have htend := (hc_n.continuousWithinAt (mem_Ici.mpr le_rfl)).tendsto.mono_left
      (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ hpos_sign s hs)

/-- **Probability-measure Laplace representation of `reflectedElasticKernel c r`**: for `c > 0`
and `r > 0`, there exists a Borel probability measure `μ` on `ℝ≥0` whose Laplace transform equals
`reflectedElasticKernel c r` on `[0, ∞)`. -/
theorem exists_probMeasure_laplaceTransform_reflectedElasticKernel {c r : ℝ} (hc : 0 < c)
    (hr : 0 < r) :
    ∃ μ : Measure ℝ≥0, IsProbabilityMeasure μ ∧
      ∀ lam : ℝ, 0 ≤ lam → TauCeti.laplaceTransform μ lam = reflectedElasticKernel c r lam := by
  have hcm := isContinuousCompletelyMonotoneOnIoi_reflectedElasticKernel hc hr
  refine ⟨TauCeti.bernsteinMeasure (reflectedElasticKernel c r),
    TauCeti.isProbabilityMeasure_bernsteinMeasure hcm (reflectedElasticKernel_zero hc.ne'),
    fun lam hlam ↦ TauCeti.laplaceTransform_bernsteinMeasure hcm hlam⟩

end ReflectedElasticKernel

/-! ### 3. Example Determinants, Limits, and Boundary Derivative Cancellation -/

section ExampleBoundaryAlgebra

/-- Matrix entry `a_{1,1}(p, c, λ) = 2λp - √(2λ)(1 - p) + c`. -/
def exaCoefA11 (p c lam : ℝ) : ℝ := 2 * lam * p - √(2 * lam) * (1 - p) + c

/-- Definitional unfolding of `exaCoefA11`. -/
theorem exaCoefA11_def (p c lam : ℝ) :
    exaCoefA11 p c lam = 2 * lam * p - √(2 * lam) * (1 - p) + c := rfl

/-- Matrix entry `a_{1,2}(p, c, λ) = 2λp + √(2λ)(1 - p) + c`. -/
def exaCoefA12 (p c lam : ℝ) : ℝ := 2 * lam * p + √(2 * lam) * (1 - p) + c

/-- Definitional unfolding of `exaCoefA12`. -/
theorem exaCoefA12_def (p c lam : ℝ) :
    exaCoefA12 p c lam = 2 * lam * p + √(2 * lam) * (1 - p) + c := rfl

/-- Matrix entry `a_{2,1}(q, d, r, λ) = exp(√(2λ) r) (2λq + √(2λ)(1 - q) + d)`. -/
def exaCoefA21 (q d r lam : ℝ) : ℝ :=
  Real.exp (√(2 * lam) * r) * (2 * lam * q + √(2 * lam) * (1 - q) + d)

/-- Definitional unfolding of `exaCoefA21`. -/
theorem exaCoefA21_def (q d r lam : ℝ) :
    exaCoefA21 q d r lam =
      Real.exp (√(2 * lam) * r) * (2 * lam * q + √(2 * lam) * (1 - q) + d) := rfl

/-- Matrix entry `a_{2,2}(q, d, r, λ) = exp(-√(2λ) r) (2λq - √(2λ)(1 - q) + d)`. -/
def exaCoefA22 (q d r lam : ℝ) : ℝ :=
  Real.exp (-√(2 * lam) * r) * (2 * lam * q - √(2 * lam) * (1 - q) + d)

/-- Definitional unfolding of `exaCoefA22`. -/
theorem exaCoefA22_def (q d r lam : ℝ) :
    exaCoefA22 q d r lam =
      Real.exp (-√(2 * lam) * r) * (2 * lam * q - √(2 * lam) * (1 - q) + d) := rfl

/-- Main determinant `Δ = a_{1,1} a_{2,2} - a_{1,2} a_{2,1}`. -/
def exaDet (p c q d r lam : ℝ) : ℝ :=
  exaCoefA11 p c lam * exaCoefA22 q d r lam - exaCoefA12 p c lam * exaCoefA21 q d r lam

/-- Definitional unfolding of `exaDet`. -/
theorem exaDet_def (p c q d r lam : ℝ) :
    exaDet p c q d r lam =
      exaCoefA11 p c lam * exaCoefA22 q d r lam - exaCoefA12 p c lam * exaCoefA21 q d r lam := rfl

/-- First auxiliary determinant `Δ_1(x) = exp(√(2λ) x) a_{2,2} - exp(-√(2λ) x) a_{2,1}`. -/
def exaDet1 (q d r lam x : ℝ) : ℝ :=
  Real.exp (√(2 * lam) * x) * exaCoefA22 q d r lam -
    Real.exp (-√(2 * lam) * x) * exaCoefA21 q d r lam

/-- Definitional unfolding of `exaDet1`. -/
theorem exaDet1_def (q d r lam x : ℝ) :
    exaDet1 q d r lam x =
      Real.exp (√(2 * lam) * x) * exaCoefA22 q d r lam -
        Real.exp (-√(2 * lam) * x) * exaCoefA21 q d r lam := rfl

/-- Second auxiliary determinant `Δ_2(x) = a_{1,1} exp(-√(2λ) x) - a_{1,2} exp(√(2λ) x)`. -/
def exaDet2 (p c lam x : ℝ) : ℝ :=
  exaCoefA11 p c lam * Real.exp (-√(2 * lam) * x) -
    exaCoefA12 p c lam * Real.exp (√(2 * lam) * x)

/-- Definitional unfolding of `exaDet2`. -/
theorem exaDet2_def (p c lam x : ℝ) :
    exaDet2 p c lam x =
      exaCoefA11 p c lam * Real.exp (-√(2 * lam) * x) -
        exaCoefA12 p c lam * Real.exp (√(2 * lam) * x) := rfl

/-- Total invariant mass normalization `M = p(1 - q) + q(1 - p) + (1 - p)(1 - q) r` for the
two-exit interval process. -/
def exaMassB (p q r : ℝ) : ℝ := p * (1 - q) + q * (1 - p) + (1 - p) * (1 - q) * r

/-- Definitional unfolding of `exaMassB`. -/
theorem exaMassB_def (p q r : ℝ) :
    exaMassB p q r = p * (1 - q) + q * (1 - p) + (1 - p) * (1 - q) * r := rfl

/-- Total invariant mass normalization `M = β(1 - q) + (1 - β) q + (1 - β)(1 - q) r` for the
star-graph process. -/
def exaMassC (β q r : ℝ) : ℝ := β * (1 - q) + (1 - β) * q + (1 - β) * (1 - q) * r

/-- Definitional unfolding of `exaMassC`. -/
theorem exaMassC_def (β q r : ℝ) :
    exaMassC β q r = β * (1 - q) + (1 - β) * q + (1 - β) * (1 - q) * r := rfl

/-- Characteristic multiplier `m_λ = 2 β λ + √(2λ)(1 - β) (a_{2,1} + a_{2,2}) / (a_{2,1} - a_{2,2})`
for the star-graph exit laws. -/
def exaMLam (β q d r lam : ℝ) : ℝ :=
  2 * β * lam + √(2 * lam) * (1 - β) *
    ((exaCoefA21 q d r lam + exaCoefA22 q d r lam) /
      (exaCoefA21 q d r lam - exaCoefA22 q d r lam))

/-- Definitional unfolding of `exaMLam`. -/
theorem exaMLam_def (β q d r lam : ℝ) :
    exaMLam β q d r lam =
      2 * β * lam + √(2 * lam) * (1 - β) *
        ((exaCoefA21 q d r lam + exaCoefA22 q d r lam) /
          (exaCoefA21 q d r lam - exaCoefA22 q d r lam)) := rfl

private lemma convex_comb_pos {p A B : ℝ} (hp : p ∈ Icc 0 1) (hA : 0 < A) (hB : 0 < B) :
    0 < A * p + B * (1 - p) := by
  rcases le_or_gt p (1 / 2) with hp1 | hp2
  · linarith [mul_nonneg hA.le hp.1, mul_pos hB (by linarith : 0 < 1 - p)]
  · linarith [mul_pos hA (by linarith : 0 < p), mul_nonneg hB.le (by linarith [hp.2] : 0 ≤ 1 - p)]

/-- Strict positivity `0 < exaCoefA12 p c lam` for `p ∈ [0, 1]`, `0 ≤ c`, and `0 < lam`. -/
theorem exaCoefA12_pos {p c lam : ℝ} (hp : p ∈ Icc 0 1) (hc : 0 ≤ c) (hlam : 0 < lam) :
    0 < exaCoefA12 p c lam := by
  rw [exaCoefA12_def]
  linarith [convex_comb_pos hp (mul_pos two_pos hlam) (Real.sqrt_pos.mpr (mul_pos two_pos hlam))]

/-- Magnitude bound `|exaCoefA11 p c lam| ≤ exaCoefA12 p c lam` for `p ∈ [0, 1]`, `0 ≤ c`, and
`0 ≤ lam`. -/
theorem abs_exaCoefA11_le_exaCoefA12 {p c lam : ℝ} (hp : p ∈ Icc 0 1) (hc : 0 ≤ c)
    (hlam : 0 ≤ lam) : |exaCoefA11 p c lam| ≤ exaCoefA12 p c lam := by
  rw [exaCoefA11_def, exaCoefA12_def]
  have hA : 0 ≤ 2 * lam * p + c := by nlinarith [hp.1]
  have hB : 0 ≤ √(2 * lam) * (1 - p) := mul_nonneg (Real.sqrt_nonneg _) (by linarith [hp.2])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Strict magnitude bound `|exaCoefA11 p c lam| < exaCoefA12 p c lam` when `p < 1` and
`0 < p ∨ 0 < c`. -/
theorem abs_exaCoefA11_lt_exaCoefA12 {p c lam : ℝ} (hp : p ∈ Icc 0 1) (hc : 0 ≤ c)
    (hlam : 0 < lam) (hstrict : p < 1 ∧ (0 < p ∨ 0 < c)) :
    |exaCoefA11 p c lam| < exaCoefA12 p c lam := by
  rw [exaCoefA11_def, exaCoefA12_def]
  have hA : 0 < 2 * lam * p + c :=
    hstrict.2.elim (fun hp0 ↦ by nlinarith) (fun hc0 ↦ by nlinarith [hp.1])
  have hB : 0 < √(2 * lam) * (1 - p) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith [hstrict.1])
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Strict positivity `0 < exaCoefA21 q d r lam` for `q ∈ [0, 1]`, `0 ≤ d`, and `0 < lam`. -/
theorem exaCoefA21_pos {q d r lam : ℝ} (hq : q ∈ Icc 0 1) (hd : 0 ≤ d) (hlam : 0 < lam) :
    0 < exaCoefA21 q d r lam := by
  rw [exaCoefA21_def]
  have h1 := convex_comb_pos hq (mul_pos two_pos hlam) (Real.sqrt_pos.mpr (mul_pos two_pos hlam))
  exact mul_pos (Real.exp_pos _) (by linarith)

/-- Strict dominance `|exaCoefA22 q d r lam| < exaCoefA21 q d r lam` for `q ∈ [0, 1]`, `0 ≤ d`,
`0 < r`, and `0 < lam`. -/
theorem abs_exaCoefA22_lt_exaCoefA21 {q d r lam : ℝ} (hq : q ∈ Icc 0 1) (hd : 0 ≤ d)
    (hr : 0 < r) (hlam : 0 < lam) : |exaCoefA22 q d r lam| < exaCoefA21 q d r lam := by
  rw [exaCoefA22_def, exaCoefA21_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hA : 0 ≤ 2 * lam * q + d := by nlinarith [hq.1]
  have hB : 0 ≤ √(2 * lam) * (1 - q) := mul_nonneg (Real.sqrt_nonneg _) (by linarith [hq.2])
  have h1 := convex_comb_pos hq (mul_pos two_pos hlam) (Real.sqrt_pos.mpr (mul_pos two_pos hlam))
  have habs : |2 * lam * q - √(2 * lam) * (1 - q) + d| ≤
      2 * lam * q + √(2 * lam) * (1 - q) + d := abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_lt : Real.exp (-√(2 * lam) * r) < Real.exp (√(2 * lam) * r) :=
    Real.exp_lt_exp.mpr (by nlinarith [Real.sqrt_pos.mpr (mul_pos two_pos hlam)])
  calc Real.exp (-√(2 * lam) * r) * |2 * lam * q - √(2 * lam) * (1 - q) + d|
      ≤ Real.exp (-√(2 * lam) * r) * (2 * lam * q + √(2 * lam) * (1 - q) + d) :=
        mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    _ < Real.exp (√(2 * lam) * r) * (2 * lam * q + √(2 * lam) * (1 - q) + d) :=
        mul_lt_mul_of_pos_right hexp_lt (by linarith)

/-- Strict positivity `0 < exaCoefA21 q d r lam - exaCoefA22 q d r lam` for `q ∈ [0, 1]`,
`0 ≤ d`, `0 < r`, and `0 < lam`. -/
theorem exaCoefA21_sub_exaCoefA22_pos {q d r lam : ℝ} (hq : q ∈ Icc 0 1) (hd : 0 ≤ d)
    (hr : 0 < r) (hlam : 0 < lam) : 0 < exaCoefA21 q d r lam - exaCoefA22 q d r lam := by
  linarith [(abs_lt.mp (abs_exaCoefA22_lt_exaCoefA21 hq hd hr hlam)).2]

/-- Strict negativity `exaDet p c q d r lam < 0` for `p, q ∈ [0, 1]`, `0 ≤ c, d`, `0 < r`, and
`0 < lam`. -/
theorem exaDet_lt_zero {p c q d r lam : ℝ} (hp : p ∈ Icc 0 1) (hq : q ∈ Icc 0 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 < r) (hlam : 0 < lam) :
    exaDet p c q d r lam < 0 := by
  rw [exaDet_def]
  have h12 := exaCoefA12_pos hp hc hlam
  have h11 := abs_exaCoefA11_le_exaCoefA12 hp hc hlam.le
  have h22 := abs_exaCoefA22_lt_exaCoefA21 hq hd hr hlam
  have hprod : exaCoefA11 p c lam * exaCoefA22 q d r lam <
      exaCoefA12 p c lam * exaCoefA21 q d r lam :=
    (le_abs_self _).trans_lt <| by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right h11 (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left h22 h12)
  linarith

/-- Exact hyperbolic identity for `1 / 2 * exaDet p c q d r lam` (for `0 ≤ lam`), correcting the
sign of the second term in the source formula. -/
theorem half_exaDet_eq {p c q d r lam : ℝ} (hlam : 0 ≤ lam) :
    1 / 2 * exaDet p c q d r lam =
      -((2 * lam * q + d) * (2 * lam * p + c) + 2 * lam * (1 - p) * (1 - q)) *
          Real.sinh (√(2 * lam) * r) -
        √(2 * lam) * ((1 - p) * (2 * lam * q + d) + (1 - q) * (2 * lam * p + c)) *
          Real.cosh (√(2 * lam) * r) := by
  rw [exaDet_def, exaCoefA11_def, exaCoefA12_def, exaCoefA21_def, exaCoefA22_def,
    Real.sinh_eq, Real.cosh_eq, neg_mul (√(2 * lam)) r, Real.exp_neg]
  field_simp [(Real.exp_pos (√(2 * lam) * r)).ne']
  set s := √(2 * lam)
  have hsq : s ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  ring_nf; rw [hsq]; ring

/-- Exact hyperbolic identity for `1 / 2 * exaDet1 q d r lam x`. -/
theorem half_exaDet1_eq (q d r lam x : ℝ) :
    1 / 2 * exaDet1 q d r lam x =
      -(2 * lam * q + d) * Real.sinh (√(2 * lam) * (r - x)) -
        √(2 * lam) * (1 - q) * Real.cosh (√(2 * lam) * (r - x)) := by
  rw [exaDet1_def, exaCoefA21_def, exaCoefA22_def, Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (√(2 * lam) * x) * Real.exp (-√(2 * lam) * r) =
      Real.exp (-(√(2 * lam) * (r - x))) := by rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-√(2 * lam) * x) * Real.exp (√(2 * lam) * r) =
      Real.exp (√(2 * lam) * (r - x)) := by rw [← Real.exp_add]; congr 1; ring
  linear_combination (2 * lam * q - √(2 * lam) * (1 - q) + d) / 2 * h1 -
    (2 * lam * q + √(2 * lam) * (1 - q) + d) / 2 * h2

/-- Exact hyperbolic identity for `1 / 2 * exaDet2 p c lam x`. -/
theorem half_exaDet2_eq (p c lam x : ℝ) :
    1 / 2 * exaDet2 p c lam x =
      -(2 * lam * p + c) * Real.sinh (√(2 * lam) * x) -
        √(2 * lam) * (1 - p) * Real.cosh (√(2 * lam) * x) := by
  rw [exaDet2_def, exaCoefA11_def, exaCoefA12_def, Real.sinh_eq, Real.cosh_eq,
    neg_mul (√(2 * lam)) x, Real.exp_neg]
  field_simp [(Real.exp_pos (√(2 * lam) * x)).ne']; ring

/-- Exact hyperbolic identity for `1 / 2 * (exaCoefA21 q d r lam + exaCoefA22 q d r lam)`. -/
theorem half_exaCoefA21_add_exaCoefA22_eq (q d r lam : ℝ) :
    1 / 2 * (exaCoefA21 q d r lam + exaCoefA22 q d r lam) =
      (2 * lam * q + d) * Real.cosh (√(2 * lam) * r) +
        √(2 * lam) * (1 - q) * Real.sinh (√(2 * lam) * r) := by
  rw [exaCoefA21_def, exaCoefA22_def, Real.cosh_eq, Real.sinh_eq,
    neg_mul (√(2 * lam)) r, Real.exp_neg]
  field_simp [(Real.exp_pos (√(2 * lam) * r)).ne']; ring

/-- Exact hyperbolic identity for `1 / 2 * (exaCoefA21 q d r lam - exaCoefA22 q d r lam)`. -/
theorem half_exaCoefA21_sub_exaCoefA22_eq (q d r lam : ℝ) :
    1 / 2 * (exaCoefA21 q d r lam - exaCoefA22 q d r lam) =
      (2 * lam * q + d) * Real.sinh (√(2 * lam) * r) +
        √(2 * lam) * (1 - q) * Real.cosh (√(2 * lam) * r) := by
  rw [exaCoefA21_def, exaCoefA22_def, Real.sinh_eq, Real.cosh_eq,
    neg_mul (√(2 * lam)) r, Real.exp_neg]
  field_simp [(Real.exp_pos (√(2 * lam) * r)).ne']; ring

/-- Strict positivity `0 < exaCoefA21 q d r lam + exaCoefA22 q d r lam` for `q ∈ [0, 1]`,
`0 ≤ d`, `0 < r`, and `0 < lam`. -/
theorem exaCoefA21_add_exaCoefA22_pos {q d r lam : ℝ} (hq : q ∈ Icc 0 1) (hd : 0 ≤ d)
    (hr : 0 < r) (hlam : 0 < lam) : 0 < exaCoefA21 q d r lam + exaCoefA22 q d r lam := by
  have h := half_exaCoefA21_add_exaCoefA22_eq q d r lam
  have hs : 0 < √(2 * lam) * r := mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos hlam)) hr
  have hcomb := convex_comb_pos hq
    (mul_pos (mul_pos two_pos hlam) (Real.cosh_pos (√(2 * lam) * r)))
    (mul_pos (Real.sqrt_pos.mpr (mul_pos two_pos hlam)) (Real.sinh_pos_iff.mpr hs))
  linarith [mul_nonneg hd (Real.cosh_pos (√(2 * lam) * r)).le]

private lemma tendsto_sinh_mul_div_nhdsGT (c : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sinh (√t * c) / √t) (𝓝[>] 0) (𝓝 c) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · have hslope : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
      have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
      simpa [slope_def_field, div_eq_inv_mul] using h
    have harg : Tendsto (fun t : ℝ ↦ √t * c) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        simpa using ((Real.continuous_sqrt.tendsto 0).mul tendsto_const_nhds).mono_left
          nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ (ht : 0 < _) ↦
          mul_ne_zero (Real.sqrt_pos.mpr ht).ne' hc0⟩
    have hcomp := (hslope.comp harg).const_mul c
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply]; field_simp [hc0]

private lemma tendsto_sinh_sqrt_two_mul_div (r : ℝ) :
    Tendsto (fun lam : ℝ ↦ Real.sinh (√(2 * lam) * r) / √(2 * lam)) (𝓝[>] 0) (𝓝 r) :=
  (tendsto_sinh_mul_div_nhdsGT r).comp <| tendsto_nhdsWithin_iff.mpr ⟨by
    have hc : Continuous (fun lam : ℝ ↦ 2 * lam) := continuous_const.mul continuous_id
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ (hlam : 0 < _) ↦ mul_pos two_pos hlam⟩

private lemma tendsto_cosh_sqrt_two_mul (r : ℝ) :
    Tendsto (fun lam : ℝ ↦ Real.cosh (√(2 * lam) * r)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun lam : ℝ ↦ Real.cosh (√(2 * lam) * r)) :=
    Real.continuous_cosh.comp ((Real.continuous_sqrt.comp (by fun_prop)).mul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma tendsto_cosh_sqrt_mul (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ Real.cosh (√ε * c)) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (fun ε : ℝ ↦ Real.cosh (√ε * c)) :=
    Real.continuous_cosh.comp (Real.continuous_sqrt.mul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- First small-`λ` limit: `-exaDet p c q d r λ / √(2λ) → 2 c d r + 2(1 - q)c + 2(1 - p)d`
as `λ → 0⁺`. -/
theorem tendsto_neg_exaDet_div_sqrt (p c q d r : ℝ) :
    Tendsto (fun lam : ℝ ↦ -exaDet p c q d r lam / √(2 * lam)) (𝓝[>] 0)
      (𝓝 (2 * c * d * r + 2 * (1 - q) * c + 2 * (1 - p) * d)) := by
  have heq : (fun lam : ℝ ↦ -exaDet p c q d r lam / √(2 * lam)) =ᶠ[𝓝[>] 0]
      fun lam : ℝ ↦
        2 * ((2 * lam * q + d) * (2 * lam * p + c) + 2 * lam * (1 - p) * (1 - q)) *
            (Real.sinh (√(2 * lam) * r) / √(2 * lam)) +
          2 * ((1 - p) * (2 * lam * q + d) + (1 - q) * (2 * lam * p + c)) *
            Real.cosh (√(2 * lam) * r) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hs : √(2 * lam) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hhalf := half_exaDet_eq (p := p) (c := c) (q := q) (d := d) (r := r) hlam.le
    rw [show exaDet p c q d r lam = 2 * (1 / 2 * exaDet p c q d r lam) by ring, hhalf]
    field_simp [hs]; ring
  refine Tendsto.congr' heq.symm ?_
  have ht1 : Tendsto (fun lam : ℝ ↦
      2 * ((2 * lam * q + d) * (2 * lam * p + c) + 2 * lam * (1 - p) * (1 - q)))
      (𝓝[>] 0) (𝓝 (2 * (d * c))) := by
    have hc : Continuous (fun lam : ℝ ↦
        2 * ((2 * lam * q + d) * (2 * lam * p + c) + 2 * lam * (1 - p) * (1 - q))) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht2 : Tendsto (fun lam : ℝ ↦
      2 * ((1 - p) * (2 * lam * q + d) + (1 - q) * (2 * lam * p + c)))
      (𝓝[>] 0) (𝓝 (2 * ((1 - p) * d + (1 - q) * c))) := by
    have hc : Continuous (fun lam : ℝ ↦
        2 * ((1 - p) * (2 * lam * q + d) + (1 - q) * (2 * lam * p + c))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  convert ((ht1.mul (tendsto_sinh_sqrt_two_mul_div r)).add
    (ht2.mul (tendsto_cosh_sqrt_two_mul r))) using 2
  ring

private lemma tendsto_neg_linear_sinh_cosh (a b c : ℝ) :
    Tendsto (fun lam : ℝ ↦
        2 * (2 * lam * a + b) * (Real.sinh (√(2 * lam) * c) / √(2 * lam)) +
          2 * (1 - a) * Real.cosh (√(2 * lam) * c))
      (𝓝[>] 0) (𝓝 (2 * b * c + 2 * (1 - a))) := by
  have ht1 : Tendsto (fun lam : ℝ ↦ 2 * (2 * lam * a + b)) (𝓝[>] 0) (𝓝 (2 * b)) := by
    have hc : Continuous (fun lam : ℝ ↦ 2 * (2 * lam * a + b)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  convert ((ht1.mul (tendsto_sinh_sqrt_two_mul_div c)).add
    (tendsto_const_nhds.mul (tendsto_cosh_sqrt_two_mul c))) using 2
  ring

private lemma tendsto_neg_sqrt_sinh_cosh_sub (c₁ c₂ k : ℝ) :
    Tendsto (fun ε : ℝ ↦
        -2 * √ε * c₁ * Real.sinh (√ε * k) - 2 * c₂ * Real.cosh (√ε * k))
      (𝓝[>] 0) (𝓝 (-2 * c₂)) := by
  have hc : Continuous (fun ε : ℝ ↦
      -2 * √ε * c₁ * Real.sinh (√ε * k) - 2 * c₂ * Real.cosh (√ε * k)) :=
    ((continuous_const.mul Real.continuous_sqrt).mul continuous_const |>.mul
      (Real.continuous_sinh.comp (Real.continuous_sqrt.mul continuous_const))).sub
      (continuous_const.mul (Real.continuous_cosh.comp (Real.continuous_sqrt.mul continuous_const)))
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-- First small-`λ` auxiliary limit: `-exaDet1 q d r λ x / √(2λ) → 2 d (r - x) + 2(1 - q)` as
`λ → 0⁺`. -/
theorem tendsto_neg_exaDet1_div_sqrt (q d r x : ℝ) :
    Tendsto (fun lam : ℝ ↦ -exaDet1 q d r lam x / √(2 * lam)) (𝓝[>] 0)
      (𝓝 (2 * d * (r - x) + 2 * (1 - q))) := by
  refine (tendsto_neg_linear_sinh_cosh q d (r - x)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [show exaDet1 q d r lam x = 2 * (1 / 2 * exaDet1 q d r lam x) by ring, half_exaDet1_eq]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam)).ne']; ring

/-- Second small-`λ` auxiliary limit: `-exaDet2 p c λ x / √(2λ) → 2 c x + 2(1 - p)` as `λ → 0⁺`. -/
theorem tendsto_neg_exaDet2_div_sqrt (p c x : ℝ) :
    Tendsto (fun lam : ℝ ↦ -exaDet2 p c lam x / √(2 * lam)) (𝓝[>] 0)
      (𝓝 (2 * c * x + 2 * (1 - p))) := by
  refine (tendsto_neg_linear_sinh_cosh p c x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  rw [show exaDet2 p c lam x = 2 * (1 / 2 * exaDet2 p c lam x) by ring, half_exaDet2_eq]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam)).ne']; ring

/-- Rescaled main determinant limit as `ε → 0⁺`:
`exaDet p (ε c) q (ε d) r (ε λ) / ε^(3/2) → -2 √(2λ) (2 λ M + c(1 - q) + d(1 - p))`. -/
theorem tendsto_exaDet_scaling_div_rpow (p c q d r : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun ε : ℝ ↦ exaDet p (ε * c) q (ε * d) r (ε * lam) / ε ^ (3 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (-2 * √(2 * lam) * (2 * lam * exaMassB p q r + c * (1 - q) + d * (1 - p)))) := by
  have heq : (fun ε : ℝ ↦ exaDet p (ε * c) q (ε * d) r (ε * lam) / ε ^ (3 / 2 : ℝ)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦
        -2 * (ε * (2 * lam * q + d) * (2 * lam * p + c) + 2 * lam * (1 - p) * (1 - q)) *
            (Real.sinh (√ε * (√(2 * lam) * r)) / √ε) -
          2 * √(2 * lam) * ((1 - p) * (2 * lam * q + d) + (1 - q) * (2 * lam * p + c)) *
            Real.cosh (√ε * (√(2 * lam) * r)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hrpow : ε ^ (3 / 2 : ℝ) = ε * √ε := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have hsqrt : √(2 * (ε * lam)) = √ε * √(2 * lam) := by
      rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le]
    have hhalf := half_exaDet_eq (p := p) (c := ε * c) (q := q) (d := ε * d) (r := r)
      (lam := ε * lam) (mul_nonneg hε.le hlam)
    rw [hrpow, show exaDet p (ε * c) q (ε * d) r (ε * lam) =
        2 * (1 / 2 * exaDet p (ε * c) q (ε * d) r (ε * lam)) by ring, hhalf, hsqrt]
    field_simp [hε.ne', (Real.sqrt_pos.mpr hε).ne']
  refine Tendsto.congr' heq.symm ?_
  have ht1 : Tendsto (fun ε : ℝ ↦
      -2 * (ε * (2 * lam * q + d) * (2 * lam * p + c) + 2 * lam * (1 - p) * (1 - q)))
      (𝓝[>] 0) (𝓝 (-2 * (2 * lam * (1 - p) * (1 - q)))) := by
    have hc : Continuous (fun ε : ℝ ↦
        -2 * (ε * (2 * lam * q + d) * (2 * lam * p + c) + 2 * lam * (1 - p) * (1 - q))) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  convert ((ht1.mul (tendsto_sinh_mul_div_nhdsGT (√(2 * lam) * r))).sub
    (tendsto_const_nhds.mul (tendsto_cosh_sqrt_mul (√(2 * lam) * r)))) using 2
  rw [exaMassB_def]; ring

/-- Rescaled first auxiliary determinant limit as `ε → 0⁺`:
`exaDet1 q (ε d) r (ε λ) x / ε^(1/2) → -2 √(2λ) (1 - q)`. -/
theorem tendsto_exaDet1_scaling_div_rpow (q d r lam x : ℝ) :
    Tendsto (fun ε : ℝ ↦ exaDet1 q (ε * d) r (ε * lam) x / ε ^ (1 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (-2 * √(2 * lam) * (1 - q))) := by
  convert (tendsto_neg_sqrt_sinh_cosh_sub (2 * lam * q + d) (√(2 * lam) * (1 - q))
    (√(2 * lam) * (r - x))).congr' ?_ using 2
  · ring
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsqrt : √(2 * (ε * lam)) = √ε * √(2 * lam) := by
      rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le]
    rw [← Real.sqrt_eq_rpow,
      show exaDet1 q (ε * d) r (ε * lam) x = 2 * (1 / 2 * exaDet1 q (ε * d) r (ε * lam) x) by ring,
      half_exaDet1_eq, hsqrt]
    field_simp [(Real.sqrt_pos.mpr hε).ne']
    set sε := √ε
    have hsq : sε ^ 2 = ε := Real.sq_sqrt hε.le
    ring_nf; rw [hsq]; ring

/-- Rescaled second auxiliary determinant limit as `ε → 0⁺`:
`exaDet2 p (ε c) (ε λ) x / ε^(1/2) → -2 √(2λ) (1 - p)`. -/
theorem tendsto_exaDet2_scaling_div_rpow (p c lam x : ℝ) :
    Tendsto (fun ε : ℝ ↦ exaDet2 p (ε * c) (ε * lam) x / ε ^ (1 / 2 : ℝ)) (𝓝[>] 0)
      (𝓝 (-2 * √(2 * lam) * (1 - p))) := by
  convert (tendsto_neg_sqrt_sinh_cosh_sub (2 * lam * p + c) (√(2 * lam) * (1 - p))
    (√(2 * lam) * x)).congr' ?_ using 2
  · ring
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsqrt : √(2 * (ε * lam)) = √ε * √(2 * lam) := by
      rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le]
    rw [← Real.sqrt_eq_rpow,
      show exaDet2 p (ε * c) (ε * lam) x = 2 * (1 / 2 * exaDet2 p (ε * c) (ε * lam) x) by ring,
      half_exaDet2_eq, hsqrt]
    field_simp [(Real.sqrt_pos.mpr hε).ne']
    set sε := √ε
    have hsq : sε ^ 2 = ε := Real.sq_sqrt hε.le
    ring_nf; rw [hsq]; ring

/-- Small-`λ` limit at `d = 0`: `(a_{2,1} + a_{2,2}) / (4 λ) → q + (1 - q) r` as `λ → 0⁺`. -/
theorem tendsto_exaCoefA21_add_exaCoefA22_div_four_mul (q r : ℝ) :
    Tendsto (fun lam : ℝ ↦ (exaCoefA21 q 0 r lam + exaCoefA22 q 0 r lam) / (4 * lam)) (𝓝[>] 0)
      (𝓝 (q + (1 - q) * r)) := by
  have heq : (fun lam : ℝ ↦ (exaCoefA21 q 0 r lam + exaCoefA22 q 0 r lam) / (4 * lam)) =ᶠ[𝓝[>] 0]
      fun lam : ℝ ↦
        q * Real.cosh (√(2 * lam) * r) +
          (1 - q) * (Real.sinh (√(2 * lam) * r) / √(2 * lam)) := by
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    rw [show exaCoefA21 q 0 r lam + exaCoefA22 q 0 r lam =
        2 * (1 / 2 * (exaCoefA21 q 0 r lam + exaCoefA22 q 0 r lam)) by ring,
      half_exaCoefA21_add_exaCoefA22_eq, add_zero]
    field_simp [hlam.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * lam)).ne']
    set s := √(2 * lam)
    have hsq : s ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
    ring_nf; rw [hsq]; ring
  refine Tendsto.congr' heq.symm ?_
  convert ((tendsto_const_nhds.mul (tendsto_cosh_sqrt_two_mul r)).add
    (tendsto_const_nhds.mul (tendsto_sinh_sqrt_two_mul_div r))) using 2
  ring

/-- Repaired small-parameter limit with `d ↦ ε d` and `λ ↦ ε λ`:
`(a_{2,1}(q, ε d, r, ε λ) + a_{2,2}(q, ε d, r, ε λ)) / (2 ε) → 2 λ q + d + 2 λ (1 - q) r` as
`ε → 0⁺`. -/
theorem tendsto_exaCoefA21_add_exaCoefA22_scaling_div_two_mul (q d r : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    Tendsto (fun ε : ℝ ↦
        (exaCoefA21 q (ε * d) r (ε * lam) + exaCoefA22 q (ε * d) r (ε * lam)) / (2 * ε))
      (𝓝[>] 0) (𝓝 (2 * lam * q + d + 2 * lam * (1 - q) * r)) := by
  have heq : (fun ε : ℝ ↦
      (exaCoefA21 q (ε * d) r (ε * lam) + exaCoefA22 q (ε * d) r (ε * lam)) / (2 * ε)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦
        (2 * lam * q + d) * Real.cosh (√ε * (√(2 * lam) * r)) +
          √(2 * lam) * (1 - q) * (Real.sinh (√ε * (√(2 * lam) * r)) / √ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hsqrt : √(2 * (ε * lam)) = √ε * √(2 * lam) := by
      rw [show 2 * (ε * lam) = ε * (2 * lam) by ring, Real.sqrt_mul hε.le]
    rw [show exaCoefA21 q (ε * d) r (ε * lam) + exaCoefA22 q (ε * d) r (ε * lam) =
        2 * (1 / 2 * (exaCoefA21 q (ε * d) r (ε * lam) + exaCoefA22 q (ε * d) r (ε * lam))) by ring,
      half_exaCoefA21_add_exaCoefA22_eq, hsqrt]
    field_simp [hε.ne', (Real.sqrt_pos.mpr hε).ne']
    set sε := √ε
    have hsq : sε ^ 2 = ε := Real.sq_sqrt hε.le
    ring_nf; rw [hsq]
  refine Tendsto.congr' heq.symm ?_
  convert ((tendsto_const_nhds.mul (tendsto_cosh_sqrt_mul (√(2 * lam) * r))).add
    (tendsto_const_nhds.mul (tendsto_sinh_mul_div_nhdsGT (√(2 * lam) * r)))) using 2
  have hsq : √(2 * lam) * √(2 * lam) = 2 * lam := Real.mul_self_sqrt (by positivity)
  linear_combination -(1 - q) * r * hsq

/-- Strict positivity of the star-graph multiplier `exaMLam β q d r lam` for `β ∈ [0, 1)`,
`q ∈ [0, 1]`, `0 ≤ d`, `0 < r`, and `0 < lam`. -/
theorem exaMLam_pos {β q d r lam : ℝ} (hβ : β ∈ Ico 0 1) (hq : q ∈ Icc 0 1) (hd : 0 ≤ d)
    (hr : 0 < r) (hlam : 0 < lam) : 0 < exaMLam β q d r lam := by
  rw [exaMLam_def]
  have h1 : 0 ≤ 2 * β * lam := mul_nonneg (mul_nonneg zero_le_two hβ.1) hlam.le
  have h2 : 0 < √(2 * lam) * (1 - β) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith [hβ.2])
  have h3 := exaCoefA21_add_exaCoefA22_pos hq hd hr hlam
  have h4 := exaCoefA21_sub_exaCoefA22_pos hq hd hr hlam
  linarith [mul_pos h2 (div_pos h3 h4)]

/-- **Star-graph exit-law center transmission identity**: for `β ∈ [0, 1)`, `q ∈ [0, 1]`, `0 ≤ d`,
`0 < r`, `0 < lam`, and weights `α : Fin κ → ℝ` summing to `1 - β`, the exit-law center value `u₀`
and edge derivatives `u' k` satisfy `β * (2 * lam * u₀) = ∑ k, α k * u' k`. -/
theorem exaStarExit_boundary_identity {κ : ℕ} (j : Fin κ) {β q d r lam : ℝ} (α : Fin κ → ℝ)
    (hβ : β ∈ Ico 0 1) (hq : q ∈ Icc 0 1) (hd : 0 ≤ d) (hr : 0 < r) (hlam : 0 < lam)
    (hsum : ∑ k : Fin κ, α k = 1 - β) :
    let a₂₁ := exaCoefA21 q d r lam
    let a₂₂ := exaCoefA22 q d r lam
    let m := exaMLam β q d r lam
    let u₀ := 2 * d * √(2 * lam) * α j / (m * (a₂₁ - a₂₂))
    let u' : Fin κ → ℝ := fun k ↦
      (2 * d * √(2 * lam) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) -
        (4 * d * lam * (a₂₁ + a₂₂) / (m * (a₂₁ - a₂₂) ^ 2)) * α j
    β * (2 * lam * u₀) = ∑ k : Fin κ, α k * u' k := by
  intro a₂₁ a₂₂ m u₀ u'
  have hm_ne : m ≠ 0 := (exaMLam_pos hβ hq hd hr hlam).ne'
  have hdiff_ne : a₂₁ - a₂₂ ≠ 0 := (exaCoefA21_sub_exaCoefA22_pos hq hd hr hlam).ne'
  have hm_eq : m = 2 * β * lam + √(2 * lam) * (1 - β) * ((a₂₁ + a₂₂) / (a₂₁ - a₂₂)) := rfl
  have hsum_split : ∑ k : Fin κ, α k * u' k =
      (2 * d * √(2 * lam) / (a₂₁ - a₂₂)) * α j -
        (1 - β) * (4 * d * lam * (a₂₁ + a₂₂) / (m * (a₂₁ - a₂₂) ^ 2)) * α j := by
    dsimp only [u']
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h),
      ← Finset.sum_mul, hsum]
    ring
  rw [hsum_split]
  set s := √(2 * lam)
  have hsq : s ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have hm_mul : 2 * β * lam * (a₂₁ - a₂₂) = m * (a₂₁ - a₂₂) - s * (1 - β) * (a₂₁ + a₂₂) := by
    rw [hm_eq]; field_simp [hdiff_ne]; ring
  have hlhs : β * (2 * lam * u₀) =
      2 * d * s * α j * (2 * β * lam * (a₂₁ - a₂₂)) / (m * (a₂₁ - a₂₂) ^ 2) := by
    dsimp only [u₀]; field_simp [hm_ne, hdiff_ne]; ring
  rw [hlhs, hm_mul]
  field_simp [hm_ne, hdiff_ne]
  ring_nf; rw [hsq]; ring

/-- Derivative verification at `x = 0` for the star-graph exit-law component profile. -/
theorem exaStarExit_hasDerivAt_zero {κ : ℕ} (j k : Fin κ) {β q d r lam : ℝ} (α : Fin κ → ℝ)
    (hβ : β ∈ Ico 0 1) (hq : q ∈ Icc 0 1) (hd : 0 ≤ d) (hr : 0 < r) (hlam : 0 < lam) :
    let a₂₁ := exaCoefA21 q d r lam
    let a₂₂ := exaCoefA22 q d r lam
    let m := exaMLam β q d r lam
    let f : ℝ → ℝ := fun x ↦
      (2 * d * Real.sinh (√(2 * lam) * x) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) +
        (2 * d * √(2 * lam) * (a₂₁ * Real.exp (-√(2 * lam) * x) -
          a₂₂ * Real.exp (√(2 * lam) * x)) / (m * (a₂₁ - a₂₂) ^ 2)) * α j
    f 0 = 2 * d * √(2 * lam) * α j / (m * (a₂₁ - a₂₂)) ∧
      HasDerivAt f
        ((2 * d * √(2 * lam) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0) -
          (4 * d * lam * (a₂₁ + a₂₂) / (m * (a₂₁ - a₂₂) ^ 2)) * α j) 0 := by
  intro a₂₁ a₂₂ m f
  have hdiff_ne : a₂₁ - a₂₂ ≠ 0 := (exaCoefA21_sub_exaCoefA22_pos hq hd hr hlam).ne'
  have hm_ne : m ≠ 0 := (exaMLam_pos hβ hq hd hr hlam).ne'
  refine ⟨?_, ?_⟩
  · dsimp only [f]
    simp only [mul_zero, Real.sinh_zero, zero_mul, zero_div, Real.exp_zero, mul_one, zero_add]
    field_simp [hm_ne, hdiff_ne]
  · have hd_sinh : HasDerivAt (fun x : ℝ ↦ Real.sinh (√(2 * lam) * x)) (√(2 * lam)) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sinh (√(2 * lam) * 0)).comp 0 ((hasDerivAt_id 0).const_mul (√(2 * lam)))
    have hd_exp1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-√(2 * lam) * x)) (-√(2 * lam)) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-√(2 * lam) * 0)).comp 0 ((hasDerivAt_id 0).const_mul (-√(2 * lam)))
    have hd_exp2 : HasDerivAt (fun x : ℝ ↦ Real.exp (√(2 * lam) * x)) (√(2 * lam)) 0 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (√(2 * lam) * 0)).comp 0 ((hasDerivAt_id 0).const_mul (√(2 * lam)))
    have hd1 : HasDerivAt (fun x : ℝ ↦
        (2 * d * Real.sinh (√(2 * lam) * x) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0))
        ((2 * d * √(2 * lam) / (a₂₁ - a₂₂)) * (if k = j then 1 else 0)) 0 :=
      (((hd_sinh.const_mul (2 * d)).div_const (a₂₁ - a₂₂)).mul_const
        (if k = j then (1 : ℝ) else 0)).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦
        (2 * d * √(2 * lam) * (a₂₁ * Real.exp (-√(2 * lam) * x) -
          a₂₂ * Real.exp (√(2 * lam) * x)) / (m * (a₂₁ - a₂₂) ^ 2)) * α j)
        (-(4 * d * lam * (a₂₁ + a₂₂) / (m * (a₂₁ - a₂₂) ^ 2)) * α j) 0 := by
      refine (((((hd_exp1.const_mul a₂₁).sub (hd_exp2.const_mul a₂₂)).const_mul
        (2 * d * √(2 * lam))).div_const (m * (a₂₁ - a₂₂) ^ 2)).mul_const (α j)).congr_deriv ?_
      set s := √(2 * lam)
      have hsq : s ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
      ring_nf; rw [hsq]; ring
    exact (hd1.add hd2).congr_deriv (by ring)

end ExampleBoundaryAlgebra

end Papers.arxiv_2204_09354

end
