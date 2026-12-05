module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose I. Caiza, Ian Walter, Jitesh H.
   Panchal, Junjie Qin, Philip E. Pare, "Optimal Ordering Policies for Multi-Echelon Supply
   Networks", arXiv:2209.04789 (v1), https://arxiv.org/abs/2209.04789. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2209_04789.ConvexMinimization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Backward Mapping Recursion and Closed-Form Threshold Regularity

This module formalizes the backward derivative and continuation mapping recursion (`\eqref{eq:F}`,
`\eqref{eq:threshold_definition}`, `\eqref{eq:G}`) and Lemma 2 of Caiza,
Walter, Panchal, Qin, and Paré (`arXiv:2209.04789v1`) under standard Lean axioms:

1. **Backward mapping operators**: feasible-interval extrema `mappingMin` and `mappingMax`,
   generalized quantile inverse `pseudoInv`, threshold selector `thresholdOfMapping`, stage-`k`
   derivative and continuation mappings `mappingF`, `mappingG`, and `stageThreshold`, and the
   terminal cumulative distribution identity `mappingF_last_eq_cdf`.
2. **Threshold well-definedness and differentiability**: well-definedness and
   interior root identity `stageThreshold_wellDefined`, differentiability and convexity
   `convexOn_and_differentiable_mappingG`, derivative identity `hasDerivAt_mappingG`, monotonicity
   and feasible-interval extrema `monotoneOn_and_extrema_mappingF`, and first-order optimality of
   `c * y + G y` at `thresholdOfMapping` (`linear_add_minimizer_of_hasDerivAt`).

## Main declarations

* `Papers.arxiv_2209_04789.mappingMin`, `Papers.arxiv_2209_04789.mappingMax`,
  `Papers.arxiv_2209_04789.pseudoInv`, `Papers.arxiv_2209_04789.thresholdOfMapping`,
  `Papers.arxiv_2209_04789.mappingF`, `Papers.arxiv_2209_04789.mappingG`,
  `Papers.arxiv_2209_04789.stageThreshold`, `Papers.arxiv_2209_04789.mappingF_last_eq_cdf`.
* `Papers.arxiv_2209_04789.stageThreshold_wellDefined`,
  `Papers.arxiv_2209_04789.convexOn_and_differentiable_mappingG`,
  `Papers.arxiv_2209_04789.hasDerivAt_mappingG`,
  `Papers.arxiv_2209_04789.monotoneOn_and_extrema_mappingF`,
  `Papers.arxiv_2209_04789.linear_add_minimizer_of_hasDerivAt`.

## Source correspondence

* `\eqref{eq:F}`, `\eqref{eq:threshold_definition}`, `\eqref{eq:G}` (`main.tex` lines 701–730 and
  Appendix lines 1187–1227): `mappingMin`, `mappingMax`, `pseudoInv`, `thresholdOfMapping`,
  `mappingF`, `mappingG`, `stageThreshold`, `mappingF_last_eq_cdf`.
* `\label{lem:T_G}` (`main.tex` lines 731–739 and Appendix lines 1187–1227):
  `stageThreshold_wellDefined`, `convexOn_and_differentiable_mappingG`, `hasDerivAt_mappingG`,
  `monotoneOn_and_extrema_mappingF`, `linear_add_minimizer_of_hasDerivAt`.

## Formalization Notes

1. **Feasible-interval vs. global extrema in `\eqref{eq:threshold_definition}` and Lemma 2(d)**
   (`arXiv:2209.04789v1`, `main.tex` lines 710–717 and 737 vs. Appendix line 1202): `mappingMin`
   and `mappingMax` take extrema over the feasible interval `[xL + Dk, xU]`; see
   `README.md#formalization-notes` and `ClosedFormThreshold.lean` for the counterexample on `ℝ`.
2. **State-threshold vs. sublevel indicator in `\eqref{eq:F}`b and `\eqref{eq:G}`b**
   (`arXiv:2209.04789v1`, `main.tex` lines 705–706, 724–726, and Appendix lines 1211–1217):
   `mappingF` and `mappingG` branch on `y - ω ≤ M_{k+1}`; see `README.md#formalization-notes`
   and `ClosedFormThreshold.lean` for interior equivalence and the boundary counterexample.
3. **Atomless continuous demand vs. discrete PMF in Lemma 2(b)–(c)** (`arXiv:2209.04789v1`,
   `main.tex` line 358 vs. lines 735–736 and 743): differentiability of `mappingG` holds under
   atomless demand laws (`NullSingletonClass`); see `README.md#formalization-notes` and
   `ClosedFormThreshold.lean` for the non-differentiability counterexample under a discrete PMF.
-/

public section

namespace Papers.arxiv_2209_04789

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### 1. Backward Mapping Definitions -/

section MappingDefinitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Feasible-interval lower extremum $\inf_{y \in [x_L + D_k, x_U]} F(y)$. -/
noncomputable def mappingMin (xL xU Dk : ℝ) (F : ℝ → ℝ) : ℝ := sInf (F '' Set.Icc (xL + Dk) xU)

/-- Definitional unfolding of `mappingMin`. -/
lemma mappingMin_def (xL xU Dk : ℝ) (F : ℝ → ℝ) :
    mappingMin xL xU Dk F = sInf (F '' Set.Icc (xL + Dk) xU) := by rfl

/-- Feasible-interval upper extremum $\sup_{y \in [x_L + D_k, x_U]} F(y)$. -/
noncomputable def mappingMax (xL xU Dk : ℝ) (F : ℝ → ℝ) : ℝ := sSup (F '' Set.Icc (xL + Dk) xU)

/-- Definitional unfolding of `mappingMax`. -/
lemma mappingMax_def (xL xU Dk : ℝ) (F : ℝ → ℝ) :
    mappingMax xL xU Dk F = sSup (F '' Set.Icc (xL + Dk) xU) := by rfl

/-- Generalized lower quantile inverse $F^{-1}(v) = \inf \{y \in \mathbb{R} : F(y) \ge v\}$. -/
noncomputable def pseudoInv (F : ℝ → ℝ) (v : ℝ) : ℝ := sInf {y : ℝ | v ≤ F y}

/-- Definitional unfolding of `pseudoInv`. -/
lemma pseudoInv_def (F : ℝ → ℝ) (v : ℝ) : pseudoInv F v = sInf {y : ℝ | v ≤ F y} := by rfl

/-- Closed-form threshold selector choosing `pseudoInv F (-c)` in the interior regime
`mappingMin xL xU Dk F < -c < mappingMax xL xU Dk F`, `xL + Dk` when `-c ≤ mappingMin`, and `xU`
otherwise. -/
noncomputable def thresholdOfMapping (xL xU Dk c : ℝ) (F : ℝ → ℝ) : ℝ :=
  if mappingMin xL xU Dk F < -c ∧ -c < mappingMax xL xU Dk F then pseudoInv F (-c)
  else if -c ≤ mappingMin xL xU Dk F then xL + Dk else xU

/-- Definitional unfolding of `thresholdOfMapping`. -/
lemma thresholdOfMapping_def (xL xU Dk c : ℝ) (F : ℝ → ℝ) :
    thresholdOfMapping xL xU Dk c F =
      if mappingMin xL xU Dk F < -c ∧ -c < mappingMax xL xU Dk F then pseudoInv F (-c)
      else if -c ≤ mappingMin xL xU Dk F then xL + Dk else xU := by rfl

/-- Tupled backward recursion `(F_i^k, G_i^k, \tilde{M}_i^k)` indexed by `m = T - k`. -/
noncomputable def closedFormAux (T : ℕ) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) : ℕ → (ℝ → ℝ) × (ℝ → ℝ) × ℝ
  | 0 => (0, 0, xL)
  | 1 =>
    let k := T - 1
    let F : ℝ → ℝ := fun y ↦ ∫ z, newsvendorDeriv s h (y - ω k z) ∂(μ k)
    let G : ℝ → ℝ := fun y ↦ ∫ z, newsvendorPenalty s h (y - ω k z) ∂(μ k)
    (F, G, thresholdOfMapping xL xU (D k) c F)
  | m + 2 =>
    let k := T - (m + 2)
    let p := closedFormAux T μ c s h ω xL xU D (m + 1)
    let F : ℝ → ℝ := fun y ↦ ∫ z, (newsvendorDeriv s h (y - ω k z) +
      if y - ω k z ≤ p.2.2 then -c else p.1 (y - ω k z)) ∂(μ k)
    let G : ℝ → ℝ := fun y ↦ ∫ z, (newsvendorPenalty s h (y - ω k z) +
      if y - ω k z ≤ p.2.2 then c * (p.2.2 - (y - ω k z)) + p.2.1 p.2.2
      else p.2.1 (y - ω k z)) ∂(μ k)
    (F, G, thresholdOfMapping xL xU (D k) c F)

/-- Stage-`k` expected derivative mapping function $F_i^k$, vanishing for `T ≤ k`. -/
noncomputable def mappingF (T : ℕ) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) (k : ℕ) : ℝ → ℝ :=
  if k < T then (closedFormAux T μ c s h ω xL xU D (T - k)).1 else 0

/-- Stage-`k` expected penalty-and-continuation mapping function $G_i^k$, vanishing for `T ≤ k`. -/
noncomputable def mappingG (T : ℕ) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) (k : ℕ) : ℝ → ℝ :=
  if k < T then (closedFormAux T μ c s h ω xL xU D (T - k)).2.1 else 0

/-- Stage-`k` closed-form base-stock threshold $\tilde{M}_i^k$, defaulting to `xL` for `T ≤ k`. -/
noncomputable def stageThreshold (T : ℕ) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < T then (closedFormAux T μ c s h ω xL xU D (T - k)).2.2 else xL

/-- Boundary value of `mappingF` for `T ≤ k`. -/
@[simp, grind =]
theorem mappingF_of_ge (T : ℕ) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ) (xL xU : ℝ)
    (D : ℕ → ℝ) {k : ℕ} (hk : T ≤ k) : mappingF T μ c s h ω xL xU D k = 0 := by
  simp [mappingF, Nat.not_lt.2 hk]

/-- Boundary value of `mappingG` for `T ≤ k`. -/
@[simp, grind =]
theorem mappingG_of_ge (T : ℕ) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ) (xL xU : ℝ)
    (D : ℕ → ℝ) {k : ℕ} (hk : T ≤ k) : mappingG T μ c s h ω xL xU D k = 0 := by
  simp [mappingG, Nat.not_lt.2 hk]

/-- Boundary value of `stageThreshold` for `T ≤ k`. -/
@[simp, grind =]
theorem stageThreshold_of_ge (T : ℕ) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ) (xL xU : ℝ)
    (D : ℕ → ℝ) {k : ℕ} (hk : T ≤ k) : stageThreshold T μ c s h ω xL xU D k = xL := by
  simp [stageThreshold, Nat.not_lt.2 hk]

/-- Terminal-stage formula for `mappingF` at `k = T - 1`. -/
theorem mappingF_last {T : ℕ} (hT : 0 < T) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) (y : ℝ) :
    mappingF T μ c s h ω xL xU D (T - 1) y =
      ∫ z, newsvendorDeriv s h (y - ω (T - 1) z) ∂(μ (T - 1)) := by
  simp [mappingF, show T - 1 < T by omega, show T - (T - 1) = 1 by omega, closedFormAux]

/-- Terminal-stage formula for `mappingG` at `k = T - 1`. -/
theorem mappingG_last {T : ℕ} (hT : 0 < T) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) (y : ℝ) :
    mappingG T μ c s h ω xL xU D (T - 1) y =
      ∫ z, newsvendorPenalty s h (y - ω (T - 1) z) ∂(μ (T - 1)) := by
  simp [mappingG, show T - 1 < T by omega, show T - (T - 1) = 1 by omega, closedFormAux]

/-- Backward recursion step for `mappingF` when `k + 1 < T`. -/
theorem mappingF_step {T k : ℕ} (hk : k + 1 < T) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) (y : ℝ) :
    mappingF T μ c s h ω xL xU D k y =
      ∫ z, (newsvendorDeriv s h (y - ω k z) +
        if y - ω k z ≤ stageThreshold T μ c s h ω xL xU D (k + 1) then -c
        else mappingF T μ c s h ω xL xU D (k + 1) (y - ω k z)) ∂(μ k) := by
  simp only [mappingF, stageThreshold, show k < T by omega, hk, ↓reduceIte]
  rw [show T - k = (T - (k + 2)) + 2 by omega, show T - (k + 1) = (T - (k + 2)) + 1 by omega,
    closedFormAux]
  simp only [show T - ((T - (k + 2)) + 2) = k by omega]

/-- Backward recursion step for `mappingG` when `k + 1 < T`. -/
theorem mappingG_step {T k : ℕ} (hk : k + 1 < T) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) (y : ℝ) :
    mappingG T μ c s h ω xL xU D k y =
      ∫ z, (newsvendorPenalty s h (y - ω k z) +
        if y - ω k z ≤ stageThreshold T μ c s h ω xL xU D (k + 1) then
          c * (stageThreshold T μ c s h ω xL xU D (k + 1) - (y - ω k z)) +
            mappingG T μ c s h ω xL xU D (k + 1) (stageThreshold T μ c s h ω xL xU D (k + 1))
        else mappingG T μ c s h ω xL xU D (k + 1) (y - ω k z)) ∂(μ k) := by
  simp only [mappingG, stageThreshold, show k < T by omega, hk, ↓reduceIte]
  rw [show T - k = (T - (k + 2)) + 2 by omega, show T - (k + 1) = (T - (k + 2)) + 1 by omega,
    closedFormAux]
  simp only [show T - ((T - (k + 2)) + 2) = k by omega]

/-- Expresses `stageThreshold` at any stage `k < T` as `thresholdOfMapping` of `mappingF`. -/
theorem stageThreshold_eq {T k : ℕ} (hk : k < T) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) :
    stageThreshold T μ c s h ω xL xU D k =
      thresholdOfMapping xL xU (D k) c (mappingF T μ c s h ω xL xU D k) := by
  by_cases hk1 : k + 1 < T
  · simp only [stageThreshold, mappingF, hk, ↓reduceIte]
    rw [show T - k = (T - (k + 2)) + 2 by omega, closedFormAux]
    simp only [show T - ((T - (k + 2)) + 2) = k by omega]
  · obtain rfl : k = T - 1 := by omega
    simp [stageThreshold, mappingF, hk, show T - (T - 1) = 1 by omega, closedFormAux]

/-- Cumulative distribution identity at terminal stage `T - 1`:
`mappingF ... (T - 1) y = -s + (s + h) * P(ω_{T - 1} ≤ y)`. -/
theorem mappingF_last_eq_cdf {T : ℕ} (hT : 0 < T) (μ : ℕ → Measure Ω) (c s h : ℝ) (ω : ℕ → Ω → ℝ)
    (xL xU : ℝ) (D : ℕ → ℝ) [IsProbabilityMeasure (μ (T - 1))] (hωm : Measurable (ω (T - 1)))
    (y : ℝ) :
    mappingF T μ c s h ω xL xU D (T - 1) y =
      -s + (s + h) * (μ (T - 1)).real {z | ω (T - 1) z ≤ y} := by
  rw [mappingF_last hT]
  set A : Set Ω := {z | ω (T - 1) z ≤ y}
  have hAm : MeasurableSet A := hωm measurableSet_Iic
  have hpt : (fun z ↦ newsvendorDeriv s h (y - ω (T - 1) z)) =
      fun z ↦ (-s : ℝ) + A.indicator (fun _ ↦ s + h) z := funext fun z ↦ by
    by_cases hz : ω (T - 1) z ≤ y
    · rw [newsvendorDeriv_of_nonneg (sub_nonneg.2 hz), Set.indicator_of_mem hz]; ring
    · rw [newsvendorDeriv_of_neg (sub_neg.2 (lt_of_not_ge hz)), Set.indicator_of_notMem hz]; ring
  rw [hpt, integral_add (integrable_const (-s)) ((integrable_const (s + h)).indicator hAm),
    integral_const, integral_indicator hAm, setIntegral_const]
  simp only [probReal_univ, smul_eq_mul]; ring

end MappingDefinitions

/-! ### 2. Parametric-Integral Differentiability Helper -/

section ParametricIntegralHelper

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ae_sub_notMem_finset {ν : Measure Ω} {ω : Ω → ℝ} (hωm : Measurable ω)
    [NullSingletonClass (ν.map ω)] (K : Finset ℝ) (y : ℝ) : ∀ᵐ z ∂ν, y - ω z ∉ K := by
  rw [ae_iff]
  have hsub : {z : Ω | ¬ y - ω z ∉ K} ⊆ ⋃ a ∈ (K : Set ℝ), ω ⁻¹' {y - a} := fun z hz ↦ by
    simp only [Set.mem_ofPred_eq, not_not] at hz
    exact Set.mem_biUnion (Finset.mem_coe.2 hz) (by change ω z = y - (y - ω z); ring)
  refine measure_mono_null hsub ((measure_biUnion_null_iff K.finite_toSet.countable).2 fun a _ ↦ ?_)
  rw [← Measure.map_apply hωm (measurableSet_singleton (y - a))]
  exact measure_singleton (y - a)

private lemma integrable_shift_of_lip {ν : Measure Ω} [IsProbabilityMeasure ν] {ω : Ω → ℝ}
    (hωm : Measurable ω) {d Dk : ℝ} (hsupp : ∀ᵐ z ∂ν, ω z ∈ Set.Icc d Dk) {g : ℝ → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hLip : LipschitzWith (Real.toNNReal L) g) (y : ℝ) :
    Integrable (fun z ↦ g (y - ω z)) ν := by
  refine Integrable.of_bound
    (hLip.continuous.measurable.comp (measurable_const.sub hωm)).aestronglyMeasurable
    (|g y| + L * max |d| |Dk|) ?_
  filter_upwards [hsupp] with z hz
  have hdist := hLip.dist_le_mul (y - ω z) y
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL,
    show y - ω z - y = -ω z by ring, abs_neg] at hdist
  have hωabs : |ω z| ≤ max |d| |Dk| := abs_le.2
    ⟨by linarith [le_abs_self (-d), abs_neg d, hz.1, le_max_left |d| |Dk|],
     by linarith [le_abs_self Dk, hz.2, le_max_right |d| |Dk|]⟩
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (g (y - ω z)) (g y), mul_le_mul_of_nonneg_left hωabs hL]

private lemma integrable_shift_of_bdd {ν : Measure Ω} [IsProbabilityMeasure ν] {ω : Ω → ℝ}
    (hωm : Measurable ω) {g' : ℝ → ℝ} (hg'm : Measurable g') {L : ℝ} (hg'b : ∀ u, |g' u| ≤ L)
    (y : ℝ) : Integrable (fun z ↦ g' (y - ω z)) ν :=
  Integrable.of_bound (hg'm.comp (measurable_const.sub hωm)).aestronglyMeasurable L
    (Filter.Eventually.of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact hg'b _)

private lemma parametric_integral_hasDerivAt_and_continuous {ν : Measure Ω} [IsProbabilityMeasure ν]
    {ω : Ω → ℝ} (hωm : Measurable ω) [NullSingletonClass (ν.map ω)] {d Dk : ℝ}
    (hsupp : ∀ᵐ z ∂ν, ω z ∈ Set.Icc d Dk) {g g' : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : LipschitzWith (Real.toNNReal L) g) (hg'm : Measurable g') (hg'b : ∀ u, |g' u| ≤ L)
    (K : Finset ℝ) (hderiv : ∀ u ∉ K, HasDerivAt g (g' u) u)
    (hcont : ∀ u ∉ K, ContinuousAt g' u) :
    (∀ y : ℝ, HasDerivAt (fun t ↦ ∫ z, g (t - ω z) ∂ν) (∫ z, g' (y - ω z) ∂ν) y) ∧
    Continuous (fun y ↦ ∫ z, g' (y - ω z) ∂ν) ∧ (∀ y : ℝ, |∫ z, g' (y - ω z) ∂ν| ≤ L) ∧
    LipschitzWith (Real.toNNReal L) (fun y ↦ ∫ z, g (y - ω z) ∂ν) := by
  have hnn : Real.nnabs L = Real.toNNReal L := by
    ext; simp [Real.coe_nnabs, abs_of_nonneg hL, Real.coe_toNNReal L hL]
  refine ⟨fun y ↦ ?_, continuous_iff_continuousAt.2 fun y ↦ ?_, fun y ↦ ?_,
    lipschitzWith_iff_dist_le_mul.2 fun y₁ y₂ ↦ ?_⟩
  · refine (hasDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (F := fun t z ↦ g (t - ω z))
      (F' := fun z ↦ g' (y - ω z)) (x₀ := y) (s := Set.univ) (bound := fun _ ↦ L) Filter.univ_mem
      (Filter.Eventually.of_forall fun _ ↦
        (hLip.continuous.measurable.comp (measurable_const.sub hωm)).aestronglyMeasurable)
      (integrable_shift_of_lip hωm hsupp hL hLip y)
      (hg'm.comp (measurable_const.sub hωm)).aestronglyMeasurable ?_ (integrable_const L) ?_).2
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      rw [hnn, lipschitzOnWith_iff_dist_le_mul]; intro x _ t _
      have hd := hLip.dist_le_mul (x - ω z) (t - ω z)
      rw [Real.coe_toNNReal L hL, dist_sub_right] at hd; rwa [Real.coe_toNNReal L hL]
    · filter_upwards [ae_sub_notMem_finset hωm K y] with z hz
      have h1 : HasDerivAt (fun x ↦ g (x - ω z)) (g' (y - ω z) * 1) y :=
        HasDerivAt.comp y (hderiv (y - ω z) hz) ((hasDerivAt_id y).sub_const (ω z))
      rwa [mul_one] at h1
  · refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ L)
      (Filter.Eventually.of_forall fun _ ↦
        (hg'm.comp (measurable_const.sub hωm)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs]; exact hg'b _) (integrable_const L) ?_
    filter_upwards [ae_sub_notMem_finset hωm K y] with z hz
    exact ContinuousAt.comp (g := g') (f := fun x : ℝ ↦ x - ω z) (hcont (y - ω z) hz)
      (continuous_id.sub continuous_const).continuousAt
  · calc |∫ z, g' (y - ω z) ∂ν| ≤ ∫ z, ‖g' (y - ω z)‖ ∂ν :=
          (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
      _ ≤ ∫ _, L ∂ν := integral_mono (integrable_shift_of_bdd hωm hg'm hg'b y).norm
          (integrable_const L) fun _ ↦ by rw [Real.norm_eq_abs]; exact hg'b _
      _ = L := by simp
  · have hI₁ := integrable_shift_of_lip hωm hsupp hL hLip y₁
    have hI₂ := integrable_shift_of_lip hωm hsupp hL hLip y₂
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL, ← integral_sub hI₁ hI₂]
    calc |∫ z, (g (y₁ - ω z) - g (y₂ - ω z)) ∂ν|
        ≤ ∫ z, |g (y₁ - ω z) - g (y₂ - ω z)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ _, L * |y₁ - y₂| ∂ν := integral_mono (hI₁.sub hI₂).norm (integrable_const _) fun z ↦ by
          have hd := hLip.dist_le_mul (y₁ - ω z) (y₂ - ω z)
          rwa [dist_sub_right, Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL] at hd
      _ = L * |y₁ - y₂| := by simp

end ParametricIntegralHelper

/-! ### 3. Closed-Form Threshold Well-Definedness and Regularity -/

section ThresholdRegularity

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma continuousAt_newsvendorDeriv {s h u : ℝ} (hu : u ≠ 0) :
    ContinuousAt (newsvendorDeriv s h) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ -s) u).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlt] with v hv; exact newsvendorDeriv_of_neg hv
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ h) u).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hgt] with v hv; exact newsvendorDeriv_of_nonneg hv.le

private lemma extrema_of_monotoneOn {xL xU Dk : ℝ} {F : ℝ → ℝ} (hfeas : xL + Dk ≤ xU)
    (hmono : MonotoneOn F (Set.Iic xU)) :
    mappingMin xL xU Dk F = F (xL + Dk) ∧ mappingMax xL xU Dk F = F xU := by
  rw [mappingMin_def, mappingMax_def]
  exact ⟨IsLeast.csInf_eq ⟨⟨xL + Dk, left_mem_Icc.2 hfeas, rfl⟩,
      fun _ ⟨y, hy, he⟩ ↦ he ▸ hmono hfeas hy.2 hy.1⟩,
    IsGreatest.csSup_eq ⟨⟨xU, right_mem_Icc.2 hfeas, rfl⟩,
      fun _ ⟨y, hy, he⟩ ↦ he ▸ hmono hy.2 le_rfl hy.2⟩⟩

private lemma thresholdOfMapping_props {xL xU Dk c : ℝ} {F : ℝ → ℝ} (hfeas : xL + Dk ≤ xU)
    (hcont : Continuous F) (hmono : MonotoneOn F (Set.Iic xU)) :
    thresholdOfMapping xL xU Dk c F ∈ Set.Icc (xL + Dk) xU ∧
    (mappingMin xL xU Dk F < -c ∧ -c < mappingMax xL xU Dk F →
      {y : ℝ | -c ≤ F y}.Nonempty ∧ BddBelow {y : ℝ | -c ≤ F y} ∧
        F (thresholdOfMapping xL xU Dk c F) = -c) := by
  obtain ⟨hmin, hmax⟩ := extrema_of_monotoneOn hfeas hmono
  have hint_aux : mappingMin xL xU Dk F < -c ∧ -c < mappingMax xL xU Dk F →
      {y : ℝ | -c ≤ F y}.Nonempty ∧ BddBelow {y : ℝ | -c ≤ F y} ∧
        pseudoInv F (-c) ∈ Set.Icc (xL + Dk) xU ∧ F (pseudoInv F (-c)) = -c := by
    rintro ⟨h1, h2⟩; rw [hmin] at h1; rw [hmax] at h2
    have hne : {y : ℝ | -c ≤ F y}.Nonempty := ⟨xU, h2.le⟩
    have hlow : ∀ y ∈ {y : ℝ | -c ≤ F y}, xL + Dk ≤ y := fun y hy ↦ by
      by_contra hlt; push Not at hlt
      linarith [hmono (hlt.le.trans hfeas) hfeas hlt.le, show -c ≤ F y from hy]
    have hbdd : BddBelow {y : ℝ | -c ≤ F y} := ⟨xL + Dk, hlow⟩
    have hmem : -c ≤ F (pseudoInv F (-c)) := by
      rw [pseudoInv_def]; exact (isClosed_Ici.preimage hcont).csInf_mem hne hbdd
    refine ⟨hne, hbdd, ⟨by rw [pseudoInv_def]; exact le_csInf hne hlow,
      by rw [pseudoInv_def]; exact csInf_le hbdd h2.le⟩, le_antisymm ?_ hmem⟩
    by_contra hgt; push Not at hgt
    obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.1 ((isOpen_Ioi.preimage hcont).mem_nhds hgt)
    let y' := pseudoInv F (-c) - δ / 2
    have hy' : y' ∈ Metric.ball (pseudoInv F (-c)) δ := by
      rw [Metric.mem_ball, Real.dist_eq, show y' - pseudoInv F (-c) = -(δ / 2) by dsimp [y']; ring,
        abs_neg, abs_of_pos (half_pos hδpos)]; linarith
    have hle_inf : pseudoInv F (-c) ≤ y' := by
      rw [pseudoInv_def]; exact csInf_le hbdd (hball hy').le
    dsimp [y'] at hle_inf; linarith
  refine ⟨?_, fun hint ↦ ?_⟩
  · rw [thresholdOfMapping_def]; split_ifs with h1
    · exact (hint_aux h1).2.2.1
    · exact left_mem_Icc.2 hfeas
    · exact right_mem_Icc.2 hfeas
  · obtain ⟨hne, hbdd, _, heq⟩ := hint_aux hint
    rw [thresholdOfMapping_def, ite_eq_left_iff.2 fun hn ↦ (hn hint).elim]
    exact ⟨hne, hbdd, heq⟩

private lemma stage_piecewise_props {c L M : ℝ} {F G : ℝ → ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hLipG : LipschitzWith (Real.toNNReal L) G) (hderG : ∀ u, HasDerivAt G (F u) u)
    (hcontF : Continuous F) (hbndF : ∀ u, |F u| ≤ L) :
    let H : ℝ → ℝ := fun u ↦ if u ≤ M then c * (M - u) + G M else G u
    let H' : ℝ → ℝ := fun u ↦ if u ≤ M then -c else F u
    LipschitzWith (Real.toNNReal (max c L)) H ∧ Measurable H' ∧ (∀ u, |H' u| ≤ max c L) ∧
    (∀ u ∉ ({M} : Finset ℝ), HasDerivAt H (H' u) u) ∧
    (∀ u ∉ ({M} : Finset ℝ), ContinuousAt H' u) := by
  intro H H'
  have hLipH : LipschitzWith (Real.toNNReal (max c L)) H := by
    rw [lipschitzWith_iff_dist_le_mul]; intro u v
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_of_le_left hc.le)]
    have hleft : ∀ a ≤ M, ∀ b ≤ M, |H a - H b| ≤ max c L * |a - b| := fun a ha b hb ↦ by
      dsimp [H]
      rw [ite_eq_left_iff.2 fun hn ↦ (hn ha).elim, ite_eq_left_iff.2 fun hn ↦ (hn hb).elim,
        show c * (M - a) + G M - (c * (M - b) + G M) = -c * (a - b) by ring, abs_mul, abs_neg,
        abs_of_pos hc]
      exact mul_le_mul_of_nonneg_right (le_max_left c L) (abs_nonneg _)
    have hH_ge : ∀ a, M ≤ a → H a = G a := fun a ha ↦ by
      dsimp [H]; split_ifs with hle; · cases le_antisymm hle ha; ring
      · rfl
    have hright : ∀ a, M ≤ a → ∀ b, M ≤ b → |H a - H b| ≤ max c L * |a - b| := fun a ha b hb ↦ by
      rw [hH_ge a ha, hH_ge b hb]
      have hd := hLipG.dist_le_mul a b
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right c L) (abs_nonneg _))
    rcases le_total u M with huM | hMu <;> rcases le_total v M with hvM | hMv
    · exact hleft u huM v hvM
    · calc |H u - H v| ≤ |H u - H M| + |H M - H v| := by
            simpa [sub_add_sub_cancel] using abs_add_le (H u - H M) (H M - H v)
        _ ≤ max c L * |u - M| + max c L * |M - v| :=
            add_le_add (hleft u huM M le_rfl) (hright M le_rfl v hMv)
        _ = max c L * |u - v| := by
            rw [abs_of_nonpos (sub_nonpos.2 huM), abs_of_nonpos (sub_nonpos.2 hMv),
              abs_of_nonpos (sub_nonpos.2 (huM.trans hMv))]; ring
    · calc |H u - H v| ≤ |H u - H M| + |H M - H v| := by
            simpa [sub_add_sub_cancel] using abs_add_le (H u - H M) (H M - H v)
        _ ≤ max c L * |u - M| + max c L * |M - v| :=
            add_le_add (hright u hMu M le_rfl) (hleft M le_rfl v hvM)
        _ = max c L * |u - v| := by
            rw [abs_of_nonneg (sub_nonneg.2 hMu), abs_of_nonneg (sub_nonneg.2 hvM),
              abs_of_nonneg (sub_nonneg.2 (hvM.trans hMu))]; ring
    · exact hright u hMu v hMv
  refine ⟨hLipH, Measurable.ite measurableSet_Iic measurable_const hcontF.measurable,
    fun u ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp [H']; split_ifs
    · rw [abs_neg, abs_of_pos hc]; exact le_max_left c L
    · exact (hbndF u).trans (le_max_right c L)
  · rcases lt_or_gt_of_ne (by simpa using hu : u ≠ M) with hlt | hgt
    · dsimp [H']; rw [ite_eq_left_iff.2 fun hn ↦ (hn hlt.le).elim]
      have hd : HasDerivAt (fun v ↦ c * (M - v) + G M) (c * (0 - 1) + 0) u :=
        (((hasDerivAt_const u M).sub (hasDerivAt_id u)).const_mul c).add (hasDerivAt_const u (G M))
      rw [show c * (0 - 1) + 0 = -c by ring] at hd
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with v hv
      dsimp [H]; exact ite_eq_left_iff.2 fun hn ↦ (hn hv.le).elim
    · dsimp [H']; rw [ite_eq_right_iff.2 fun hle ↦ (not_le.2 hgt hle).elim]
      refine (hderG u).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with v hv
      dsimp [H]; exact ite_eq_right_iff.2 fun hle ↦ (not_le.2 hv hle).elim
  · rcases lt_or_gt_of_ne (by simpa using hu : u ≠ M) with hlt | hgt
    · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ -c) u).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hlt] with v hv
      dsimp [H']; exact ite_eq_left_iff.2 fun hn ↦ (hn hv.le).elim
    · refine hcontF.continuousAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hgt] with v hv
      dsimp [H']; exact ite_eq_right_iff.2 fun hle ↦ (not_le.2 hv hle).elim

private lemma monotoneOn_piecewise_deriv {xL xU Dk c : ℝ} {F : ℝ → ℝ} (hfeas : xL + Dk ≤ xU)
    (hcont : Continuous F) (hmono : MonotoneOn F (Set.Iic xU)) :
    MonotoneOn (fun u ↦ if u ≤ thresholdOfMapping xL xU Dk c F then -c else F u) (Set.Iic xU) := by
  set M := thresholdOfMapping xL xU Dk c F
  obtain ⟨hmin, _⟩ := extrema_of_monotoneOn hfeas hmono
  obtain ⟨hMmem, hMint⟩ := thresholdOfMapping_props (c := c) hfeas hcont hmono
  intro u₁ hu₁ u₂ hu₂ hu₁₂
  by_cases h1 : u₁ ≤ M <;> by_cases h2 : u₂ ≤ M
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte]
    have hFM_or : thresholdOfMapping xL xU Dk c F < u₂ := not_le.1 h2
    rw [thresholdOfMapping_def] at hFM_or; split_ifs at hFM_or with hint hlow
    · rw [← (hMint hint).2.2]; exact hmono hMmem.2 hu₂ (not_le.1 h2).le
    · rw [hmin] at hlow; exact hlow.trans (hmono hfeas hu₂ hFM_or.le)
    · exfalso; linarith [show u₂ ≤ xU from hu₂]
  · exfalso; linarith
  · simp only [h1, h2, ↓reduceIte]; exact hmono hu₁ hu₂ hu₁₂

private lemma core_lemma2_induction {T : ℕ} {μ : ℕ → Measure Ω} {c s h : ℝ} {ω : ℕ → Ω → ℝ}
    {xL xU : ℝ} {d D : ℕ → ℝ} (hc : 0 < c) (hs : 0 < s) (hh : 0 < h)
    (hProb : ∀ k < T, IsProbabilityMeasure (μ k))
    (hAtomless : ∀ k < T, NullSingletonClass ((μ k).map (ω k))) (hωm : ∀ k < T, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂(μ k), ω k z ∈ Set.Icc (d k) (D k)) {k : ℕ} (hk : k < T) :
    (∃ L ≥ 0, LipschitzWith (Real.toNNReal L) (mappingG T μ c s h ω xL xU D k) ∧
      ∀ y, |mappingF T μ c s h ω xL xU D k y| ≤ L) ∧
    (∀ y : ℝ, HasDerivAt (mappingG T μ c s h ω xL xU D k)
      (mappingF T μ c s h ω xL xU D k y) y) ∧
    Continuous (mappingF T μ c s h ω xL xU D k) ∧
    MonotoneOn (mappingF T μ c s h ω xL xU D k) (Set.Iic xU) ∧
    ((∀ j < T, D j ≤ xU) →
      Monotone (mappingF T μ c s h ω xL xU D k) ∧ -c < mappingF T μ c s h ω xL xU D k xU) := by
  have hmono_nd : Monotone (newsvendorDeriv s h) := fun u₁ u₂ hu₁₂ ↦ by
    by_cases h1 : u₁ < 0 <;> by_cases h2 : u₂ < 0
    · rw [newsvendorDeriv_of_neg h1, newsvendorDeriv_of_neg h2]
    · rw [newsvendorDeriv_of_neg h1, newsvendorDeriv_of_nonneg (not_lt.1 h2)]; linarith
    · exfalso; linarith
    · rw [newsvendorDeriv_of_nonneg (not_lt.1 h1), newsvendorDeriv_of_nonneg (not_lt.1 h2)]
  induction hm : T - k generalizing k with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · obtain rfl : k = T - 1 := by omega
      have hT : 0 < T := by omega
      let _ := hProb (T - 1) hk; let _ := hAtomless (T - 1) hk
      have hL0 : 0 ≤ max s h := le_max_of_le_left hs.le
      have hparam := parametric_integral_hasDerivAt_and_continuous (hωm (T - 1) hk)
        (hsupp (T - 1) hk) hL0 (lipschitzWith_newsvendorPenalty hs.le hh.le)
        (measurable_newsvendorDeriv s h) (fun _ ↦ abs_newsvendorDeriv_le hs.le hh.le) ({0})
        (fun _ hu ↦ hasDerivAt_newsvendorPenalty (by simpa using hu))
        (fun _ hu ↦ continuousAt_newsvendorDeriv (by simpa using hu))
      have hFeq := funext (mappingF_last hT μ c s h ω xL xU D)
      have hGeq := funext (mappingG_last hT μ c s h ω xL xU D)
      have hmono_all : Monotone (mappingF T μ c s h ω xL xU D (T - 1)) := fun y₁ y₂ hy₁₂ ↦ by
        rw [mappingF_last_eq_cdf hT μ c s h ω xL xU D (hωm (T - 1) hk) y₁,
          mappingF_last_eq_cdf hT μ c s h ω xL xU D (hωm (T - 1) hk) y₂]
        have hmle : (μ (T - 1)).real {z | ω (T - 1) z ≤ y₁} ≤
            (μ (T - 1)).real {z | ω (T - 1) z ≤ y₂} :=
          measureReal_mono fun _ (hz : ω (T - 1) _ ≤ y₁) ↦ hz.trans hy₁₂
        nlinarith [hs, hh]
      refine ⟨⟨max s h, hL0, hGeq ▸ hparam.2.2.2, fun y ↦ hFeq ▸ hparam.2.2.1 y⟩,
        fun y ↦ hGeq ▸ hFeq ▸ hparam.1 y, hFeq ▸ hparam.2.1, hmono_all.monotoneOn _,
        fun hDU ↦ ⟨hmono_all, ?_⟩⟩
      rw [mappingF_last_eq_cdf hT μ c s h ω xL xU D (hωm (T - 1) hk) xU]
      set A : Set Ω := {z | ω (T - 1) z ≤ xU}
      have hm1_eq : (μ (T - 1)) A = 1 := (prob_compl_eq_zero_iff
        (hωm (T - 1) hk measurableSet_Iic)).1 (ae_iff.1 (by
          filter_upwards [hsupp (T - 1) hk] with z hz; exact hz.2.trans (hDU (T - 1) hk)))
      rw [Measure.real_def, hm1_eq, ENNReal.toReal_one]; linarith
    · have hk1 : k + 1 < T := by omega
      obtain ⟨⟨Lnext, hLnext0, hLipGnext, hbndFnext⟩, hderGnext, hcontFnext, hmonoFnext,
        hglobNext⟩ := ih hk1 (by omega)
      let _ := hProb k hk; let _ := hAtomless k hk
      set Fnext := mappingF T μ c s h ω xL xU D (k + 1)
      set Gnext := mappingG T μ c s h ω xL xU D (k + 1)
      set Mnext := stageThreshold T μ c s h ω xL xU D (k + 1)
      have hMnext_eq : Mnext = thresholdOfMapping xL xU (D (k + 1)) c Fnext :=
        stageThreshold_eq hk1 μ c s h ω xL xU D
      obtain ⟨hLipH, hmH', hbH', hdH, hcH'⟩ :=
        stage_piecewise_props (M := Mnext) hc hLnext0 hLipGnext hderGnext hcontFnext hbndFnext
      set g : ℝ → ℝ := fun u ↦ newsvendorPenalty s h u +
        (if u ≤ Mnext then c * (Mnext - u) + Gnext Mnext else Gnext u)
      set g' : ℝ → ℝ := fun u ↦ newsvendorDeriv s h u + (if u ≤ Mnext then -c else Fnext u)
      set L : ℝ := max s h + max c Lnext
      have hL0 : 0 ≤ L := add_nonneg (le_max_of_le_left hs.le) (le_max_of_le_left hc.le)
      have hLip_g : LipschitzWith (Real.toNNReal L) g := by
        rw [lipschitzWith_iff_dist_le_mul]; intro u v
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL0]
        have hd1 := (lipschitzWith_newsvendorPenalty hs.le hh.le).dist_le_mul u v
        have hd2 := hLipH.dist_le_mul u v
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_of_le_left hs.le)] at hd1
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_of_le_left hc.le)] at hd2
        calc |g u - g v| ≤ |newsvendorPenalty s h u - newsvendorPenalty s h v| + |_ - _| := by
              dsimp [g]; simpa [add_sub_add_comm] using abs_add_le
                (newsvendorPenalty s h u - newsvendorPenalty s h v) (_ - _)
          _ ≤ max s h * |u - v| + max c Lnext * |u - v| := add_le_add hd1 hd2
          _ = L * |u - v| := by dsimp [L]; ring
      have hm_g' : Measurable g' := (measurable_newsvendorDeriv s h).add hmH'
      have hb_g' : ∀ u, |g' u| ≤ L := fun u ↦
        (abs_add_le _ _).trans (add_le_add (abs_newsvendorDeriv_le hs.le hh.le) (hbH' u))
      have hparam := parametric_integral_hasDerivAt_and_continuous (hωm k hk) (hsupp k hk)
        hL0 hLip_g hm_g' hb_g' ({0, Mnext})
        (fun u hu ↦ (hasDerivAt_newsvendorPenalty fun h0 ↦ hu (by simp [h0])).add
          (hdH u fun hM ↦ hu (by simpa using Or.inr (by simpa using hM))))
        (fun u hu ↦ (continuousAt_newsvendorDeriv fun h0 ↦ hu (by simp [h0])).add
          (hcH' u fun hM ↦ hu (by simpa using Or.inr (by simpa using hM))))
      have hFeq := funext (mappingF_step hk1 μ c s h ω xL xU D)
      have hGeq := funext (mappingG_step hk1 μ c s h ω xL xU D)
      have hmono_Iic : MonotoneOn (mappingF T μ c s h ω xL xU D k) (Set.Iic xU) := by
        intro y₁ hy₁ y₂ hy₂ hy₁₂; rw [hFeq]
        have hy₁U : y₁ ≤ xU := hy₁; have hy₂U : y₂ ≤ xU := hy₂
        have hmonoH' := monotoneOn_piecewise_deriv (c := c) (hbounds (k + 1) hk1).2.2
          hcontFnext hmonoFnext
        rw [← hMnext_eq] at hmonoH'
        refine integral_mono_ae (integrable_shift_of_bdd (hωm k hk) hm_g' hb_g' y₁)
          (integrable_shift_of_bdd (hωm k hk) hm_g' hb_g' y₂) ?_
        filter_upwards [hsupp k hk] with z hz
        have hω0 : 0 ≤ ω k z := (hbounds k hk).1.trans hz.1
        exact add_le_add (hmono_nd (sub_le_sub_right hy₁₂ _))
          (hmonoH' (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 (by linarith))
            (sub_le_sub_right hy₁₂ _))
      refine ⟨⟨L, hL0, hGeq ▸ hparam.2.2.2, fun y ↦ hFeq ▸ hparam.2.2.1 y⟩,
        fun y ↦ hGeq ▸ hFeq ▸ hparam.1 y, hFeq ▸ hparam.2.1, hmono_Iic, fun hDU ↦ ?_⟩
      obtain ⟨hmonoNextAll, hgtNextU⟩ := hglobNext hDU
      obtain ⟨hminNext, hmaxNext⟩ := extrema_of_monotoneOn (hbounds (k + 1) hk1).2.2 hmonoFnext
      obtain ⟨_, hMintNext⟩ :=
        thresholdOfMapping_props (c := c) (hbounds (k + 1) hk1).2.2 hcontFnext hmonoFnext
      have hgt_branch : ∀ u, Mnext < u → -c ≤ Fnext u := fun u hu ↦ by
        have hu' : thresholdOfMapping xL xU (D (k + 1)) c Fnext < u := hMnext_eq ▸ hu
        rw [thresholdOfMapping_def] at hu'; split_ifs at hu' with hint hlow
        · have hFM := (hMintNext hint).2.2
          rw [← hFM, thresholdOfMapping_def, ite_eq_left_iff.2 fun hn ↦ (hn hint).elim]
          exact hmonoNextAll hu'.le
        · rw [hminNext] at hlow; exact hlow.trans (hmonoNextAll hu'.le)
        · exact (hint ⟨not_le.1 hlow, hmaxNext.symm ▸ hgtNextU⟩).elim
      have hH'_ge : ∀ u, -c ≤ (if u ≤ Mnext then -c else Fnext u) := fun u ↦ by
        split_ifs with hle; · exact le_rfl
        · exact hgt_branch u (not_le.1 hle)
      have hH'_mono : Monotone (fun u ↦ if u ≤ Mnext then -c else Fnext u) := fun u₁ u₂ hu₁₂ ↦ by
        by_cases h1 : u₁ ≤ Mnext <;> by_cases h2 : u₂ ≤ Mnext
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte]; exact hgt_branch u₂ (not_le.1 h2)
        · exfalso; linarith
        · simp only [h1, h2, ↓reduceIte]; exact hmonoNextAll hu₁₂
      refine ⟨fun y₁ y₂ hy₁₂ ↦ ?_, ?_⟩
      · rw [hFeq]; exact integral_mono (integrable_shift_of_bdd (hωm k hk) hm_g' hb_g' y₁)
          (integrable_shift_of_bdd (hωm k hk) hm_g' hb_g' y₂) fun _ ↦
            add_le_add (hmono_nd (sub_le_sub_right hy₁₂ _)) (hH'_mono (sub_le_sub_right hy₁₂ _))
      · rw [hFeq]
        have hge : h - c ≤ ∫ z, g' (xU - ω k z) ∂(μ k) := by
          calc h - c = ∫ _, (h - c) ∂(μ k) := by simp
            _ ≤ ∫ z, g' (xU - ω k z) ∂(μ k) := by
                refine integral_mono_ae (integrable_const _)
                  (integrable_shift_of_bdd (hωm k hk) hm_g' hb_g' xU) ?_
                filter_upwards [hsupp k hk] with z hz; dsimp [g']
                rw [newsvendorDeriv_of_nonneg (sub_nonneg.2 (hz.2.trans (hDU k hk)))]
                linarith [hH'_ge (xU - ω k z)]
        linarith

/-- **Well-definedness of `stageThreshold`.**
Under positive cost parameters and atomless bounded-support stage demands, `stageThreshold` lies in
`Set.Icc (xL + D k) xU`, and whenever `-c` lies strictly between `mappingMin` and `mappingMax`, the
superlevel set `{y | -c ≤ mappingF ... y}` is nonempty and bounded below and `stageThreshold`
solves `mappingF ... M = -c`. -/
theorem stageThreshold_wellDefined {T : ℕ} {μ : ℕ → Measure Ω} {c s h : ℝ} {ω : ℕ → Ω → ℝ}
    {xL xU : ℝ} {d D : ℕ → ℝ} (hc : 0 < c) (hs : 0 < s) (hh : 0 < h)
    (hProb : ∀ k < T, IsProbabilityMeasure (μ k))
    (hAtomless : ∀ k < T, NullSingletonClass ((μ k).map (ω k))) (hωm : ∀ k < T, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂(μ k), ω k z ∈ Set.Icc (d k) (D k)) {k : ℕ} (hk : k < T) :
    stageThreshold T μ c s h ω xL xU D k ∈ Set.Icc (xL + D k) xU ∧
    (mappingMin xL xU (D k) (mappingF T μ c s h ω xL xU D k) < -c ∧
      -c < mappingMax xL xU (D k) (mappingF T μ c s h ω xL xU D k) →
      {y : ℝ | -c ≤ mappingF T μ c s h ω xL xU D k y}.Nonempty ∧
      BddBelow {y : ℝ | -c ≤ mappingF T μ c s h ω xL xU D k y} ∧
      mappingF T μ c s h ω xL xU D k (stageThreshold T μ c s h ω xL xU D k) = -c) := by
  obtain ⟨_, _, hcont, hmono, _⟩ :=
    core_lemma2_induction hc hs hh hProb hAtomless hωm hbounds hsupp hk
  rw [stageThreshold_eq hk]; exact thresholdOfMapping_props (hbounds k hk).2.2 hcont hmono

/-- **Derivative identity and continuity of `mappingF`.**
Under positive cost parameters and atomless bounded-support stage demands, `mappingG` has
derivative `mappingF` everywhere on `ℝ`, `deriv (mappingG ...) = mappingF ...`, and `mappingF` is
continuous. -/
theorem hasDerivAt_mappingG {T : ℕ} {μ : ℕ → Measure Ω} {c s h : ℝ} {ω : ℕ → Ω → ℝ}
    {xL xU : ℝ} {d D : ℕ → ℝ} (hc : 0 < c) (hs : 0 < s) (hh : 0 < h)
    (hProb : ∀ k < T, IsProbabilityMeasure (μ k))
    (hAtomless : ∀ k < T, NullSingletonClass ((μ k).map (ω k))) (hωm : ∀ k < T, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂(μ k), ω k z ∈ Set.Icc (d k) (D k)) {k : ℕ} (hk : k < T) :
    (∀ y : ℝ, HasDerivAt (mappingG T μ c s h ω xL xU D k)
      (mappingF T μ c s h ω xL xU D k y) y) ∧
    deriv (mappingG T μ c s h ω xL xU D k) = mappingF T μ c s h ω xL xU D k ∧
    Continuous (mappingF T μ c s h ω xL xU D k) := by
  obtain ⟨_, hder, hcont, _, _⟩ :=
    core_lemma2_induction hc hs hh hProb hAtomless hωm hbounds hsupp hk
  exact ⟨hder, funext fun y ↦ (hder y).deriv, hcont⟩

/-- **Monotonicity and feasible-interval extrema of `mappingF`.**
Under positive cost parameters and atomless bounded-support stage demands, `mappingF` is
nondecreasing on `Set.Iic xU`, attaining `mappingMin` at `xL + D k` and `mappingMax` at `xU`. -/
theorem monotoneOn_and_extrema_mappingF {T : ℕ} {μ : ℕ → Measure Ω} {c s h : ℝ} {ω : ℕ → Ω → ℝ}
    {xL xU : ℝ} {d D : ℕ → ℝ} (hc : 0 < c) (hs : 0 < s) (hh : 0 < h)
    (hProb : ∀ k < T, IsProbabilityMeasure (μ k))
    (hAtomless : ∀ k < T, NullSingletonClass ((μ k).map (ω k))) (hωm : ∀ k < T, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂(μ k), ω k z ∈ Set.Icc (d k) (D k)) {k : ℕ} (hk : k < T) :
    MonotoneOn (mappingF T μ c s h ω xL xU D k) (Set.Iic xU) ∧
    mappingMin xL xU (D k) (mappingF T μ c s h ω xL xU D k) =
      mappingF T μ c s h ω xL xU D k (xL + D k) ∧
    mappingMax xL xU (D k) (mappingF T μ c s h ω xL xU D k) =
      mappingF T μ c s h ω xL xU D k xU := by
  obtain ⟨_, _, _, hmono, _⟩ :=
    core_lemma2_induction hc hs hh hProb hAtomless hωm hbounds hsupp hk
  obtain ⟨hmin, hmax⟩ := extrema_of_monotoneOn (hbounds k hk).2.2 hmono
  exact ⟨hmono, hmin, hmax⟩

/-- **Convexity and differentiability of `mappingG`.**
Under positive cost parameters and atomless bounded-support stage demands, `mappingG` is convex on
`Set.Iic xU` and differentiable on `ℝ`; moreover, when `D j ≤ xU` for all `j < T` (e.g., whenever
`0 ≤ xL`), `mappingG` is convex on all of `ℝ` and `mappingF` is globally nondecreasing on `ℝ`. -/
theorem convexOn_and_differentiable_mappingG {T : ℕ} {μ : ℕ → Measure Ω} {c s h : ℝ}
    {ω : ℕ → Ω → ℝ} {xL xU : ℝ} {d D : ℕ → ℝ} (hc : 0 < c) (hs : 0 < s) (hh : 0 < h)
    (hProb : ∀ k < T, IsProbabilityMeasure (μ k))
    (hAtomless : ∀ k < T, NullSingletonClass ((μ k).map (ω k))) (hωm : ∀ k < T, Measurable (ω k))
    (hbounds : ∀ k < T, 0 ≤ d k ∧ d k ≤ D k ∧ xL + D k ≤ xU)
    (hsupp : ∀ k < T, ∀ᵐ z ∂(μ k), ω k z ∈ Set.Icc (d k) (D k)) {k : ℕ} (hk : k < T) :
    ConvexOn ℝ (Set.Iic xU) (mappingG T μ c s h ω xL xU D k) ∧
    Differentiable ℝ (mappingG T μ c s h ω xL xU D k) ∧
    ((∀ j < T, D j ≤ xU) →
      ConvexOn ℝ Set.univ (mappingG T μ c s h ω xL xU D k) ∧
      Monotone (mappingF T μ c s h ω xL xU D k)) := by
  obtain ⟨_, hder, _, hmono, hglob⟩ :=
    core_lemma2_induction hc hs hh hProb hAtomless hωm hbounds hsupp hk
  have hdiff : Differentiable ℝ (mappingG T μ c s h ω xL xU D k) :=
    fun y ↦ (hder y).differentiableAt
  have hder_eq : deriv (mappingG T μ c s h ω xL xU D k) = mappingF T μ c s h ω xL xU D k :=
    funext fun y ↦ (hder y).deriv
  refine ⟨MonotoneOn.convexOn_of_deriv (convex_Iic xU) hdiff.continuous.continuousOn
    hdiff.differentiableOn (by rw [hder_eq]; exact hmono.mono interior_subset), hdiff, fun hDU ↦ ?_⟩
  obtain ⟨hmono_all, _⟩ := hglob hDU
  exact ⟨Monotone.convexOn_univ_of_deriv hdiff (by rwa [hder_eq]), hmono_all⟩

/-- First-order minimization and right-monotonicity of `y ↦ c * y + G y` around
`M = thresholdOfMapping xL xU Dk c F` when `G` has continuous derivative `F` nondecreasing on
`Set.Iic xU`. -/
theorem linear_add_minimizer_of_hasDerivAt {xL xU Dk c : ℝ} {F G : ℝ → ℝ} (hfeas : xL + Dk ≤ xU)
    (hder : ∀ y, HasDerivAt G (F y) y) (hcont : Continuous F) (hmono : MonotoneOn F (Set.Iic xU)) :
    let M := thresholdOfMapping xL xU Dk c F
    let q : ℝ → ℝ := fun y ↦ c * y + G y
    (∀ y ∈ Set.Icc (xL + Dk) M, q M ≤ q y) ∧ (∀ u v, M ≤ u → u ≤ v → v ≤ xU → q u ≤ q v) := by
  intro M q
  obtain ⟨hmin, hmax⟩ := extrema_of_monotoneOn hfeas hmono
  obtain ⟨hMmem, hMint⟩ := thresholdOfMapping_props (c := c) hfeas hcont hmono
  have hq_der : ∀ y, HasDerivAt q (c + F y) y := fun y ↦
    (((hasDerivAt_id y).const_mul c).congr_deriv (mul_one c)).add (hder y)
  have hq_diff : Differentiable ℝ q := fun y ↦ (hq_der y).differentiableAt
  refine ⟨fun y hy ↦ ?_, fun u v hMu huv hvU ↦ ?_⟩
  · rcases eq_or_lt_of_le hy.2 with rfl | hlt
    · exact le_rfl
    · obtain ⟨ξ, hξ, hslope⟩ :=
        exists_deriv_eq_slope q hlt hq_diff.continuous.continuousOn hq_diff.differentiableOn
      rw [(hq_der ξ).deriv] at hslope
      have hFξ_le : F ξ ≤ -c := by
        have hξM : ξ < thresholdOfMapping xL xU Dk c F := hξ.2
        rw [thresholdOfMapping_def] at hξM; split_ifs at hξM with hint hlow
        · by_contra hgt; push Not at hgt
          rw [pseudoInv_def] at hξM
          linarith [csInf_le (hMint hint).2.1 hgt.le]
        · exfalso; linarith [hy.1, hξ.1, hξM]
        · have hleU : F xU ≤ -c := by
            by_contra hgt; push Not at hgt; exact hint ⟨not_le.1 hlow, hmax.symm ▸ hgt⟩
          exact (hmono hξM.le le_rfl hξM.le).trans hleU
      have hpos : 0 < M - y := sub_pos.2 hlt
      have hmul := mul_nonpos_of_nonpos_of_nonneg (by linarith : (q M - q y) / (M - y) ≤ 0) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith
  · rcases eq_or_lt_of_le huv with rfl | hlt
    · exact le_rfl
    · obtain ⟨ξ, hξ, hslope⟩ :=
        exists_deriv_eq_slope q hlt hq_diff.continuous.continuousOn hq_diff.differentiableOn
      rw [(hq_der ξ).deriv] at hslope
      have hFξ_ge : -c ≤ F ξ := by
        have hMξ : thresholdOfMapping xL xU Dk c F < ξ := lt_of_le_of_lt hMu hξ.1
        have hξU : ξ ≤ xU := hξ.2.le.trans hvU
        rw [thresholdOfMapping_def] at hMξ; split_ifs at hMξ with hint hlow
        · rw [← (hMint hint).2.2]; exact hmono hMmem.2 hξU (lt_of_le_of_lt hMu hξ.1).le
        · rw [hmin] at hlow; exact hlow.trans (hmono hfeas hξU hMξ.le)
        · exfalso; linarith
      have hpos : 0 < v - u := sub_pos.2 hlt
      have hmul := mul_nonneg (by linarith : 0 ≤ (q v - q u) / (v - u)) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul; linarith

end ThresholdRegularity

end Papers.arxiv_2209_04789
