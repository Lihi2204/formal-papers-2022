module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Zhang, Marcos M. Vasconcelos, "Robust
   remote estimation over the collision channel in the presence of an intelligent jammer",
   arXiv:2204.00148 (v1), https://arxiv.org/abs/2204.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ZeroSum
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2204_00148.ThresholdAndRearrangement

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Order.IntermediateValue

/-!
# Saddle-Point Equilibria for the Agnostic Jammer (`arXiv:2204.00148v1`)

Formalization of the second half of Section III (Theorems 2 and 3, Example 1, and boundary
errata analysis) of Xu Zhang and Marcos M. Vasconcelos, *"Robust remote estimation over the
collision channel in the presence of an intelligent jammer"* (`arXiv:2204.00148v1`).

## Main declarations

- `Papers.arxiv_2204_00148.agnosticJammerObj`: reduced jammer objective `eq:jammer_obj`, proved
  concave on `[0, 1]` (`concaveOn_agnosticJammerObj`), with derivative `jammerSlope`
  (`eq: J_d_beta`) via parametric differentiation (`jammerSlope_hasDerivAt`).
- `Papers.arxiv_2204_00148.optimalAgnosticJamProb`,
  `Papers.arxiv_2204_00148.optimal_jam_prob`: Theorem 2 (`thm: optimal_jam_prob`) under `0 < c`
  and `0 < d`.
- `Papers.arxiv_2204_00148.agnostic_saddle_point_equilibrium`,
  `Papers.arxiv_2204_00148.agnostic_saddle_point_isSaddlePointOn`: Theorem 3 (`thm:saddle-point`)
  connected to `IsSaddlePointOn` and
  `GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn`.
- `Papers.arxiv_2204_00148.erratum1_d_zero_no_tildePhi`,
  `Papers.arxiv_2204_00148.erratum1_c_zero_d_one_nonunique`,
  `Papers.arxiv_2204_00148.boundary_d_zero_saddle_point`,
  `Papers.arxiv_2204_00148.boundary_c_zero_saddle_point`: counterexamples on `N(0, 1)` where
  `thm: optimal_jam_prob` and `thm:saddle-point` fail at `c = 0` or `d = 0`, together with the
  sharp boundary equilibria.
- `Papers.arxiv_2204_00148.example1_gaussian_std_optimal_jam_prob`,
  `Papers.arxiv_2204_00148.example1_gaussian_var2_optimal_jam_prob`: Example 1 (`N(0, 1)` and
  `N(0, 2)` with `c = d = 1`).

## Source correspondence

- `main.tex:522-571` (`eq:jammer_obj`, `thm: optimal_jam_prob`).
- `main.tex:640-717` (`thm:saddle-point`, `eq:saddle_pt_11`–`eq:saddle_pt_22`).
- `main.tex:740-752`: Example 1.

## Formalization Notes

- **Erratum 1 (`thm: optimal_jam_prob`, `thm:saddle-point`)**: `main.tex:644` states
  "communication and jamming costs $c, d \ge 0$" and invokes `thm: optimal_jam_prob` (`φ̃ ∈ [0, 1)`
  solving `2 ∫_{√(c/(1-φ̃))}^∞ x² f(x) dx = d`). When `d = 0` (`c = 1`, `X ~ N(0, 1)`) no such
  `φ̃ ∈ [0, 1)` exists (optimal `φ⋆ = 1`), and when `c = 0` (`X ~ N(0, 1)`, `d = 1` or `d = 1/2`),
  `φ̃` is either non-unique or non-existent. The sharp hypotheses are `0 < c` and `0 < d`.
-/

public section

namespace Papers.arxiv_2204_00148

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Reduced Jammer Objective, Concavity, and Derivative (`eq:jammer_obj`, `eq: J_d_beta`) -/

/-- Reduced jammer objective `J((γ⋆, η⋆), φ₀)` for zero-mean `f` (`eq:jammer_obj`). -/
noncomputable def agnosticJammerObj (f : ℝ → ℝ) (c d φ₀ : ℝ) : ℝ :=
  ∫ x : ℝ, min ((1 - φ₀) * x ^ 2) c ∂(sourceMeasure f) +
    φ₀ * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) - d)

theorem agnosticJammerObj_def (f : ℝ → ℝ) (c d φ₀ : ℝ) :
    agnosticJammerObj f c d φ₀ =
      ∫ x : ℝ, min ((1 - φ₀) * x ^ 2) c ∂(sourceMeasure f) +
        φ₀ * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) - d) := by
  unfold agnosticJammerObj
  rfl

/-- Twice the upper tail second moment `2 ∫_{r}^{∞} x² f(x) dx`. -/
noncomputable def tailSqIntegral (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * ∫ x in Ioi r, x ^ 2 * f x

theorem tailSqIntegral_def (f : ℝ → ℝ) (r : ℝ) :
    tailSqIntegral f r = 2 * ∫ x in Ioi r, x ^ 2 * f x := by
  unfold tailSqIntegral
  rfl

/-- Derivative / supergradient `G(φ₀) = 2 ∫_{√(c/(1-φ₀))}^{∞} x² f(x) dx - d` (`eq: J_d_beta`). -/
noncomputable def jammerSlope (f : ℝ → ℝ) (c d φ₀ : ℝ) : ℝ :=
  tailSqIntegral f √(c / (1 - φ₀)) - d

theorem jammerSlope_def (f : ℝ → ℝ) (c d φ₀ : ℝ) :
    jammerSlope f c d φ₀ = tailSqIntegral f √(c / (1 - φ₀)) - d := by
  unfold jammerSlope
  rfl

private lemma integrable_min_mul_sq {μX : Measure ℝ} [IsProbabilityMeasure μX]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μX) (a c : ℝ) :
    Integrable (fun x : ℝ ↦ min (a * x ^ 2) c) μX := by
  have hmeas : Measurable (fun x : ℝ ↦ min (a * x ^ 2) c) :=
    (measurable_const.mul (measurable_id.pow_const 2)).min measurable_const
  have hdom : Integrable (fun x : ℝ ↦ |a| * x ^ 2 + |c|) μX :=
    (hX2.const_mul |a|).add (integrable_const |c|)
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases min_cases (a * x ^ 2) c with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin, abs_mul, abs_of_nonneg (sq_nonneg x)]
    linarith [abs_nonneg c]
  · rw [hmin]
    linarith [mul_nonneg (abs_nonneg a) (sq_nonneg x)]

lemma agnosticJammerObj_eq_objective {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (c d : ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1) :
    agnosticJammerObj f c d φ₀ =
      objective (sourceMeasure f) c d (agnosticThresholdPolicy c φ₀ 0) (EstimatorPolicy (0, 0))
        (agnosticJammer φ₀ hφ) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  rw [objective_agnosticThreshold_eq c d (0, 0) hφ hX2, agnosticJammerObj_def]
  simp

lemma agnosticJammerObj_eq_objective_strict {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (c d : ℝ) {φ₀ : ℝ} (hφ : φ₀ ∈ Set.Icc (0 : ℝ) 1) :
    agnosticJammerObj f c d φ₀ =
      objective (sourceMeasure f) c d (agnosticThresholdPolicyStrict c φ₀ 0)
        (EstimatorPolicy (0, 0)) (agnosticJammer φ₀ hφ) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  rw [objective_agnosticThresholdStrict_eq c d (0, 0) hφ hX2, agnosticJammerObj_def]
  simp

/-- Concavity of `agnosticJammerObj f c d` on `ℝ` (and hence on `[0, 1]`). -/
theorem concaveOn_agnosticJammerObj {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) (c d : ℝ) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (agnosticJammerObj f c d) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  refine ⟨convex_Icc 0 1, fun φ₁ _ φ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [agnosticJammerObj_def, smul_eq_mul]
  have hint₁ := integrable_min_mul_sq hX2 (1 - φ₁) c
  have hint₂ := integrable_min_mul_sq hX2 (1 - φ₂) c
  have hintc := integrable_min_mul_sq hX2 (1 - (a * φ₁ + b * φ₂)) c
  have hpt : ∀ x : ℝ,
      a * min ((1 - φ₁) * x ^ 2) c + b * min ((1 - φ₂) * x ^ 2) c ≤
        min ((1 - (a * φ₁ + b * φ₂)) * x ^ 2) c := fun x ↦ by
    have h1 : a * min ((1 - φ₁) * x ^ 2) c + b * min ((1 - φ₂) * x ^ 2) c ≤
        (1 - (a * φ₁ + b * φ₂)) * x ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_left (min_le_left ((1 - φ₁) * x ^ 2) c) ha
      have hm2 := mul_le_mul_of_nonneg_left (min_le_left ((1 - φ₂) * x ^ 2) c) hb
      have hid : a * ((1 - φ₁) * x ^ 2) + b * ((1 - φ₂) * x ^ 2) =
          (1 - (a * φ₁ + b * φ₂)) * x ^ 2 := by
        calc
          a * ((1 - φ₁) * x ^ 2) + b * ((1 - φ₂) * x ^ 2)
              = (a + b - (a * φ₁ + b * φ₂)) * x ^ 2 := by ring
          _ = (1 - (a * φ₁ + b * φ₂)) * x ^ 2 := by rw [hab]
      linarith
    have h2 : a * min ((1 - φ₁) * x ^ 2) c + b * min ((1 - φ₂) * x ^ 2) c ≤ c := by
      have hm1 := mul_le_mul_of_nonneg_left (min_le_right ((1 - φ₁) * x ^ 2) c) ha
      have hm2 := mul_le_mul_of_nonneg_left (min_le_right ((1 - φ₂) * x ^ 2) c) hb
      calc
        a * min ((1 - φ₁) * x ^ 2) c + b * min ((1 - φ₂) * x ^ 2) c
            ≤ a * c + b * c := add_le_add hm1 hm2
        _ = (a + b) * c := by ring
        _ = c := by rw [hab, one_mul]
    exact le_min h1 h2
  have hmono : a * ∫ x : ℝ, min ((1 - φ₁) * x ^ 2) c ∂(sourceMeasure f) +
      b * ∫ x : ℝ, min ((1 - φ₂) * x ^ 2) c ∂(sourceMeasure f) ≤
      ∫ x : ℝ, min ((1 - (a * φ₁ + b * φ₂)) * x ^ 2) c ∂(sourceMeasure f) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint₁.const_mul a) (hint₂.const_mul b)]
    exact integral_mono ((hint₁.const_mul a).add (hint₂.const_mul b)) hintc hpt
  have hlin : a * (φ₁ * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) - d)) +
      b * (φ₂ * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) - d)) =
      (a * φ₁ + b * φ₂) * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) - d) := by
    ring
  linarith

private lemma tailSqIntegral_eq_integral_abs_gt {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {r : ℝ} (hr : 0 ≤ r) :
    tailSqIntegral f r =
      ∫ x : ℝ, (if r < |x| then x ^ 2 else 0) ∂(sourceMeasure f) := by
  rw [tailSqIntegral_def, integral_sourceMeasure_real hf]
  have hint_full : Integrable (fun x : ℝ ↦ x ^ 2 * f x) volume := hf.integrable_sq
  have hsplit_set : {x : ℝ | r < |x|} = Iio (-r) ∪ Ioi r := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Iio (-r)) (Ioi r) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    rw [mem_Iio] at h1
    rw [mem_Ioi] at h2
    linarith
  have hind : (fun x : ℝ ↦ (if r < |x| then x ^ 2 else 0) * f x) =
      ({x : ℝ | r < |x|}).indicator (fun x : ℝ ↦ x ^ 2 * f x) := by
    ext x
    by_cases h : r < |x| <;> simp [h]
  have hset_int : ∫ x : ℝ, (if r < |x| then x ^ 2 else 0) * f x =
      ∫ x in {x : ℝ | r < |x|}, x ^ 2 * f x := by
    rw [hind, integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
  rw [hset_int, hsplit_set, setIntegral_union hdisj measurableSet_Ioi
      hint_full.integrableOn hint_full.integrableOn]
  have hneg : ∫ x in Iio (-r), x ^ 2 * f x = ∫ x in Ioi r, x ^ 2 * f x := by
    rw [setIntegral_congr_set Iio_ae_eq_Iic,
      ← integral_comp_neg_Ioi r (fun x : ℝ ↦ x ^ 2 * f x)]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [neg_sq, hsu.symm_zero x]
  rw [hneg]
  ring

private lemma tailSqIntegral_eq_integral_sq_gt {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {c φ₀ : ℝ} (hc : 0 < c) (hφ₀ : φ₀ < 1) :
    tailSqIntegral f √(c / (1 - φ₀)) =
      ∫ x : ℝ, (if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) ∂(sourceMeasure f) := by
  have h1φ : 0 < 1 - φ₀ := sub_pos.mpr hφ₀
  rw [tailSqIntegral_eq_integral_abs_gt hf hsu (Real.sqrt_nonneg _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hiff : √(c / (1 - φ₀)) < |x| ↔ c < (1 - φ₀) * x ^ 2 := by
    constructor
    · intro h
      have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) h
      rw [← sq, Real.sq_sqrt (div_pos hc h1φ).le, ← sq, sq_abs] at hsq
      rwa [div_lt_iff₀' h1φ] at hsq
    · intro h
      have hsq : c / (1 - φ₀) < x ^ 2 := (div_lt_iff₀' h1φ).mpr h
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (div_pos hc h1φ).le hsq
  simp only [hiff]

private lemma integral_agnostic_integrand_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hX2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (c d φ : ℝ) :
    ∫ x : ℝ, (min ((1 - φ) * x ^ 2) c + φ * (x ^ 2 - d)) ∂μ =
      ∫ x : ℝ, min ((1 - φ) * x ^ 2) c ∂μ + φ * (∫ x : ℝ, x ^ 2 ∂μ - d) := by
  have hsub : Integrable (fun x : ℝ ↦ x ^ 2 - d) μ := hX2.sub (integrable_const d)
  have h1 := integral_add (integrable_min_mul_sq hX2 (1 - φ) c) (hsub.const_mul φ)
  have h2 := integral_sub hX2 (integrable_const d)
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at h1 h2
  rw [h1, h2]

/-- Supergradient / tangent upper bound for `agnosticJammerObj`:
for all `φ₀ ∈ [0, 1)` and `φ ∈ [0, 1]`,
`agnosticJammerObj f c d φ ≤ agnosticJammerObj f c d φ₀ + (φ - φ₀) * jammerSlope f c d φ₀`. -/
theorem agnosticJammerObj_le_tangent {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {c : ℝ} (hc : 0 < c) (d : ℝ)
    {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Set.Ico (0 : ℝ) 1) (φ : ℝ) :
    agnosticJammerObj f c d φ ≤
      agnosticJammerObj f c d φ₀ + (φ - φ₀) * jammerSlope f c d φ₀ := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  rw [jammerSlope_def, tailSqIntegral_eq_integral_sq_gt hf hsu hc hφ₀.2,
    agnosticJammerObj_def, agnosticJammerObj_def]
  have hslope_meas : Measurable (fun x : ℝ ↦ if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) :=
    Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.mul (measurable_id.pow_const 2))) (measurable_id.pow_const 2)
      measurable_const
  have hslope_int : Integrable (fun x : ℝ ↦ if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0)
      (sourceMeasure f) := by
    refine hX2.mono' hslope_meas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    split_ifs <;> simp [Real.norm_eq_abs, sq_nonneg]
  have hpt : ∀ x : ℝ,
      min ((1 - φ) * x ^ 2) c + φ * (x ^ 2 - d) ≤
        (min ((1 - φ₀) * x ^ 2) c + φ₀ * (x ^ 2 - d)) +
          (φ - φ₀) * ((if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) - d) := fun x ↦ by
    split_ifs with hgt
    · have hmin0 : min ((1 - φ₀) * x ^ 2) c = c := min_eq_right hgt.le
      have hminφ : min ((1 - φ) * x ^ 2) c ≤ c := min_le_right _ _
      rw [hmin0]
      linarith
    · have hle : (1 - φ₀) * x ^ 2 ≤ c := not_lt.mp hgt
      have hmin0 : min ((1 - φ₀) * x ^ 2) c = (1 - φ₀) * x ^ 2 := min_eq_left hle
      have hminφ : min ((1 - φ) * x ^ 2) c ≤ (1 - φ) * x ^ 2 := min_le_left _ _
      rw [hmin0]
      linarith
  have hL : Integrable (fun x : ℝ ↦ min ((1 - φ) * x ^ 2) c + φ * (x ^ 2 - d))
      (sourceMeasure f) :=
    (integrable_min_mul_sq hX2 (1 - φ) c).add ((hX2.sub (integrable_const d)).const_mul φ)
  have hR : Integrable (fun x : ℝ ↦
      (min ((1 - φ₀) * x ^ 2) c + φ₀ * (x ^ 2 - d)) +
        (φ - φ₀) * ((if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) - d))
      (sourceMeasure f) :=
    ((integrable_min_mul_sq hX2 (1 - φ₀) c).add
      ((hX2.sub (integrable_const d)).const_mul φ₀)).add
      ((hslope_int.sub (integrable_const d)).const_mul (φ - φ₀))
  have hint_mono := integral_mono hL hR hpt
  have hL_eq := integral_agnostic_integrand_eq hX2 c d φ
  have hR_eq : ∫ x : ℝ,
      ((min ((1 - φ₀) * x ^ 2) c + φ₀ * (x ^ 2 - d)) +
        (φ - φ₀) * ((if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) - d)) ∂(sourceMeasure f) =
      (∫ x : ℝ, min ((1 - φ₀) * x ^ 2) c ∂(sourceMeasure f) +
        φ₀ * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) - d)) +
        (φ - φ₀) * ((∫ x : ℝ, (if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) ∂(sourceMeasure f)) -
          d) := by
    have hbase := integral_agnostic_integrand_eq hX2 c d φ₀
    have hsub1 : Integrable (fun x : ℝ ↦ min ((1 - φ₀) * x ^ 2) c + φ₀ * (x ^ 2 - d))
        (sourceMeasure f) :=
      (integrable_min_mul_sq hX2 (1 - φ₀) c).add ((hX2.sub (integrable_const d)).const_mul φ₀)
    have hsub2 : Integrable (fun x : ℝ ↦ (if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) - d)
        (sourceMeasure f) :=
      hslope_int.sub (integrable_const d)
    have hadd := integral_add hsub1 (hsub2.const_mul (φ - φ₀))
    have htail_sub := integral_sub hslope_int (integrable_const d)
    simp only [integral_const_mul, integral_const, probReal_univ, one_smul] at hadd htail_sub
    rw [hadd, hbase, htail_sub]
  rw [← hL_eq, ← hR_eq]
  exact hint_mono

/-- Derivative formula `eq: J_d_beta` (`main.tex:555-561`): for `0 < c` and `φ₀ ∈ (0, 1)`,
`(d / dφ) agnosticJammerObj f c d φ₀ = jammerSlope f c d φ₀`. -/
theorem jammerSlope_hasDerivAt {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {c : ℝ} (hc : 0 < c) (d : ℝ)
    {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (agnosticJammerObj f c d) (jammerSlope f c d φ₀) φ₀ := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  let F : ℝ → ℝ → ℝ := fun φ x ↦ min ((1 - φ) * x ^ 2) c + φ * (x ^ 2 - d)
  let F' : ℝ → ℝ := fun x ↦ (if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) - d
  let bound : ℝ → ℝ := fun x ↦ x ^ 2 + |x ^ 2 - d|
  have hF_meas : ∀ᶠ φ in 𝓝 φ₀, AEStronglyMeasurable (F φ) (sourceMeasure f) :=
    .of_forall fun φ ↦
      ((integrable_min_mul_sq hX2 (1 - φ) c).add
        ((hX2.sub (integrable_const d)).const_mul φ)).aestronglyMeasurable
  have hF_int : Integrable (F φ₀) (sourceMeasure f) :=
    (integrable_min_mul_sq hX2 (1 - φ₀) c).add ((hX2.sub (integrable_const d)).const_mul φ₀)
  have hF'_meas : AEStronglyMeasurable F' (sourceMeasure f) := by
    have hm : Measurable (fun x : ℝ ↦ if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) :=
      Measurable.ite (measurableSet_lt measurable_const
        (measurable_const.mul (measurable_id.pow_const 2))) (measurable_id.pow_const 2)
        measurable_const
    exact (hm.sub measurable_const).aestronglyMeasurable
  have h_lip : ∀ᵐ x ∂(sourceMeasure f),
      LipschitzOnWith (Real.nnabs (bound x)) (fun φ ↦ F φ x) univ := by
    refine .of_forall fun x ↦ LipschitzWith.lipschitzOnWith ?_
    refine LipschitzWith.of_le_add_mul _ fun φ₁ φ₂ ↦ ?_
    have hnn_b : 0 ≤ bound x := by positivity
    rw [Real.coe_nnabs, abs_of_nonneg hnn_b]
    have hmin_lip : |min ((1 - φ₁) * x ^ 2) c - min ((1 - φ₂) * x ^ 2) c| ≤
        |φ₁ - φ₂| * x ^ 2 := by
      have hab : |(1 - φ₁) * x ^ 2 - (1 - φ₂) * x ^ 2| = |φ₁ - φ₂| * x ^ 2 := by
        rw [show (1 - φ₁) * x ^ 2 - (1 - φ₂) * x ^ 2 = -(φ₁ - φ₂) * x ^ 2 by ring,
          abs_mul, abs_neg, abs_of_nonneg (sq_nonneg x)]
      rw [← hab]
      rcases le_total ((1 - φ₁) * x ^ 2) c with h1 | h1 <;>
        rcases le_total ((1 - φ₂) * x ^ 2) c with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2]
        rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
        linarith
      · rw [min_eq_right h1, min_eq_left h2]
        rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr (h2.trans h1))]
        linarith
      · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]
        exact abs_nonneg _
    have habs_diff : |F φ₁ x - F φ₂ x| ≤ bound x * dist φ₁ φ₂ := by
      rw [Real.dist_eq]
      dsimp only [F]
      calc
        |(min ((1 - φ₁) * x ^ 2) c + φ₁ * (x ^ 2 - d)) -
            (min ((1 - φ₂) * x ^ 2) c + φ₂ * (x ^ 2 - d))|
            = |(min ((1 - φ₁) * x ^ 2) c - min ((1 - φ₂) * x ^ 2) c) +
                (φ₁ - φ₂) * (x ^ 2 - d)| := by ring_nf
        _ ≤ |min ((1 - φ₁) * x ^ 2) c - min ((1 - φ₂) * x ^ 2) c| +
              |(φ₁ - φ₂) * (x ^ 2 - d)| := abs_add_le _ _
        _ ≤ |φ₁ - φ₂| * x ^ 2 + |φ₁ - φ₂| * |x ^ 2 - d| := by
              rw [abs_mul]; exact add_le_add hmin_lip le_rfl
        _ = bound x * |φ₁ - φ₂| := by dsimp only [bound]; ring
    linarith [(abs_le.mp habs_diff).2]
  have hbound_int : Integrable bound (sourceMeasure f) :=
    hX2.add (hX2.sub (integrable_const d)).norm
  have h_ae_ne : ∀ᵐ x : ℝ ∂(sourceMeasure f), (1 - φ₀) * x ^ 2 ≠ c := by
    have hns : NullSingletonClass (sourceMeasure f) := nullSingletonClass_sourceMeasure f
    have h1φ : 0 < 1 - φ₀ := sub_pos.mpr hφ₀.2
    let r : ℝ := √(c / (1 - φ₀))
    have hsub : {x : ℝ | ¬ (1 - φ₀) * x ^ 2 ≠ c} ⊆ ({r, -r} : Set ℝ) := by
      intro x hx
      have hxeq : (1 - φ₀) * x ^ 2 = c := not_not.mp hx
      have hsq : x ^ 2 = r ^ 2 := by
        rw [Real.sq_sqrt (div_pos hc h1φ).le, eq_div_iff h1φ.ne']
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact Or.inl h
      · exact Or.inr h
    rw [ae_iff]
    exact measure_mono_null hsub (measure_union_null (measure_singleton r) (measure_singleton (-r)))
  have h_diff : ∀ᵐ x ∂(sourceMeasure f), HasDerivAt (fun φ ↦ F φ x) (F' x) φ₀ := by
    filter_upwards [h_ae_ne] with x hxne
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · have hnot : ¬ c < (1 - φ₀) * x ^ 2 := not_lt.mpr hlt.le
      have hev : (fun φ ↦ F φ x) =ᶠ[𝓝 φ₀] fun φ ↦ (1 - φ) * x ^ 2 + φ * (x ^ 2 - d) := by
        have hopen : IsOpen {φ : ℝ | (1 - φ) * x ^ 2 < c} :=
          isOpen_lt ((continuous_const.sub continuous_id).mul continuous_const) continuous_const
        filter_upwards [hopen.mem_nhds hlt] with φ hφ
        dsimp only [F]
        rw [min_eq_left (le_of_lt hφ)]
      have hd : HasDerivAt (fun φ : ℝ ↦ (1 - φ) * x ^ 2 + φ * (x ^ 2 - d)) (-d) φ₀ := by
        have h0 : HasDerivAt ((fun _ : ℝ ↦ x ^ 2) - fun y : ℝ ↦ d * id y) (-d) φ₀ :=
          ((hasDerivAt_const φ₀ (x ^ 2)).sub ((hasDerivAt_id φ₀).const_mul d)).congr_deriv (by ring)
        exact h0.congr_of_eventuallyEq (.of_forall fun φ ↦ by
          dsimp only [Pi.sub_apply, id]
          ring)
      rw [show F' x = -d by simp [F', hnot]]
      exact hd.congr_of_eventuallyEq hev
    · have hev : (fun φ ↦ F φ x) =ᶠ[𝓝 φ₀] fun φ ↦ c + φ * (x ^ 2 - d) := by
        have hopen : IsOpen {φ : ℝ | c < (1 - φ) * x ^ 2} :=
          isOpen_lt continuous_const ((continuous_const.sub continuous_id).mul continuous_const)
        filter_upwards [hopen.mem_nhds hgt] with φ hφ
        dsimp only [F]
        rw [min_eq_right (le_of_lt hφ)]
      have hd : HasDerivAt (fun φ : ℝ ↦ c + φ * (x ^ 2 - d)) (x ^ 2 - d) φ₀ := by
        have h0 : HasDerivAt ((fun _ : ℝ ↦ c) + fun y : ℝ ↦ id y * (x ^ 2 - d)) (x ^ 2 - d) φ₀ :=
          ((hasDerivAt_const φ₀ c).add ((hasDerivAt_id φ₀).mul_const (x ^ 2 - d))).congr_deriv
            (by ring)
        exact h0.congr_of_eventuallyEq (.of_forall fun φ ↦ by
          dsimp only [Pi.add_apply, id])
      rw [show F' x = x ^ 2 - d by simp [F', hgt]]
      exact hd.congr_of_eventuallyEq hev
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (univ_mem : univ ∈ 𝓝 φ₀) hF_meas hF_int hF'_meas h_lip hbound_int h_diff
  have hfun_eq : (fun φ ↦ ∫ x : ℝ, F φ x ∂(sourceMeasure f)) = agnosticJammerObj f c d := by
    ext φ
    rw [agnosticJammerObj_def]
    exact integral_agnostic_integrand_eq hX2 c d φ
  have hslope_eq : ∫ x : ℝ, F' x ∂(sourceMeasure f) = jammerSlope f c d φ₀ := by
    have hslope_int : Integrable (fun x : ℝ ↦ if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0)
        (sourceMeasure f) := by
      have hm : Measurable (fun x : ℝ ↦ if c < (1 - φ₀) * x ^ 2 then x ^ 2 else 0) :=
        Measurable.ite (measurableSet_lt measurable_const
          (measurable_const.mul (measurable_id.pow_const 2))) (measurable_id.pow_const 2)
          measurable_const
      refine hX2.mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      split_ifs <;> simp [Real.norm_eq_abs, sq_nonneg]
    have hsub := integral_sub hslope_int (integrable_const d)
    simp only [integral_const, probReal_univ, one_smul] at hsub
    dsimp only [F']
    rw [hsub, ← tailSqIntegral_eq_integral_sq_gt hf hsu hc hφ₀.2, jammerSlope_def]
  rw [hfun_eq, hslope_eq] at hderiv_int
  exact hderiv_int

/-! ### Monotonicity, Continuity, and Limit Properties of `tailSqIntegral` and `jammerSlope` -/

lemma continuous_tailSqIntegral {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) :
    Continuous (tailSqIntegral f) := by
  have hrepr : tailSqIntegral f =
      fun r : ℝ ↦ 2 * ((∫ x in Ioi (0 : ℝ), x ^ 2 * f x) - ∫ x in (0 : ℝ)..r, x ^ 2 * f x) := by
    ext r
    rw [tailSqIntegral_def]
    congr 1
    rcases le_total 0 r with hr | hr
    · rw [intervalIntegral.integral_of_le hr]
      have hunion : Ioi (0 : ℝ) = Ioc 0 r ∪ Ioi r := (Ioc_union_Ioi_eq_Ioi hr).symm
      have hdisj : Disjoint (Ioc (0 : ℝ) r) (Ioi r) := by
        rw [Set.disjoint_left]
        intro x h1 h2
        rw [mem_Ioc] at h1
        rw [mem_Ioi] at h2
        linarith
      have hsplit : ∫ x in Ioi (0 : ℝ), x ^ 2 * f x =
          (∫ x in Ioc 0 r, x ^ 2 * f x) + ∫ x in Ioi r, x ^ 2 * f x := by
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          hf.integrable_sq.integrableOn hf.integrable_sq.integrableOn]
      linarith
    · rw [intervalIntegral.integral_of_ge hr]
      have hunion : Ioi r = Ioc r 0 ∪ Ioi 0 := (Ioc_union_Ioi_eq_Ioi hr).symm
      have hdisj : Disjoint (Ioc r (0 : ℝ)) (Ioi 0) := by
        rw [Set.disjoint_left]
        intro x h1 h2
        rw [mem_Ioc] at h1
        rw [mem_Ioi] at h2
        linarith
      have hsplit : ∫ x in Ioi r, x ^ 2 * f x =
          (∫ x in Ioc r 0, x ^ 2 * f x) + ∫ x in Ioi (0 : ℝ), x ^ 2 * f x := by
        rw [hunion, setIntegral_union hdisj measurableSet_Ioi
          hf.integrable_sq.integrableOn hf.integrable_sq.integrableOn]
      linarith
  rw [hrepr]
  exact continuous_const.mul (continuous_const.sub (hf.integrable_sq.continuous_primitive 0))

lemma strictAnti_tailSqIntegral {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) :
    StrictAntiOn (tailSqIntegral f) (Ici (0 : ℝ)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [tailSqIntegral_def, tailSqIntegral_def]
  have hdiff : (∫ x in Ioi r₁, x ^ 2 * f x) - ∫ x in Ioi r₂, x ^ 2 * f x =
      ∫ x in Ioc r₁ r₂, x ^ 2 * f x := by
    have hunion : Ioi r₁ = Ioc r₁ r₂ ∪ Ioi r₂ := (Ioc_union_Ioi_eq_Ioi hlt.le).symm
    have hdisj : Disjoint (Ioc r₁ r₂) (Ioi r₂) := by
      rw [Set.disjoint_left]
      intro x h1 h2
      rw [mem_Ioc] at h1
      rw [mem_Ioi] at h2
      linarith
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      hf.integrable_sq.integrableOn hf.integrable_sq.integrableOn]
    ring
  have hpos : 0 < ∫ x in Ioc r₁ r₂, x ^ 2 * f x := by
    let m : ℝ := (r₁ + r₂) / 2
    have hm1 : r₁ < m := by dsimp only [m]; linarith
    have hm2 : m < r₂ := by dsimp only [m]; linarith
    have hm0 : 0 < m := by linarith [mem_Ici.mp hr₁]
    have hsub : Icc m r₂ ⊆ Ioc r₁ r₂ := fun x ⟨h1, h2⟩ ↦ ⟨lt_of_lt_of_le hm1 h1, h2⟩
    have hnonempty : (Icc m r₂).Nonempty := ⟨m, left_mem_Icc.mpr hm2.le⟩
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn hnonempty hf.continuous.continuousOn
    have hf_min : 0 < f x₀ := hf.pos x₀
    have hlow : (r₂ - m) * (m ^ 2 * f x₀) ≤ ∫ x in Icc m r₂, x ^ 2 * f x := by
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ m ^ 2 * f x₀) (Icc m r₂) volume :=
        integrableOn_const (by simp)
      have hconst_val : ∫ _ in Icc m r₂, m ^ 2 * f x₀ = (r₂ - m) * (m ^ 2 * f x₀) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le hm2.le, smul_eq_mul]
      rw [← hconst_val]
      refine setIntegral_mono_on hconst_int hf.integrable_sq.integrableOn measurableSet_Icc
        fun x hx ↦ ?_
      have hx_sq : m ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
      exact mul_le_mul hx_sq (hx₀ hx) hf_min.le (sq_nonneg x)
    have hmono : ∫ x in Icc m r₂, x ^ 2 * f x ≤ ∫ x in Ioc r₁ r₂, x ^ 2 * f x :=
      setIntegral_mono_set hf.integrable_sq.integrableOn
        (.of_forall fun x ↦ mul_nonneg (sq_nonneg x) (hf.nonneg x)) (Eventually.of_forall hsub)
    have hprod_pos : 0 < (r₂ - m) * (m ^ 2 * f x₀) :=
      mul_pos (sub_pos.mpr hm2) (mul_pos (sq_pos_of_pos hm0) hf_min)
    linarith
  have hlt_int : ∫ x in Ioi r₂, x ^ 2 * f x < ∫ x in Ioi r₁, x ^ 2 * f x :=
    sub_pos.mp (hdiff ▸ hpos)
  exact mul_lt_mul_of_pos_left hlt_int zero_lt_two

lemma tendsto_tailSqIntegral_atTop {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) :
    Tendsto (tailSqIntegral f) atTop (𝓝 0) := by
  have htend : Tendsto (fun r : ℝ ↦ ∫ x in Ioi r, x ^ 2 * f x) atTop (𝓝 0) := by
    have heq : (fun r : ℝ ↦ ∫ x in Ioi r, x ^ 2 * f x) =
        fun r : ℝ ↦ ∫ x : ℝ, (Ioi r).indicator (fun z ↦ z ^ 2 * f z) x := by
      ext r
      rw [← integral_indicator measurableSet_Ioi]
    rw [heq, ← show (∫ _ : ℝ, (0 : ℝ)) = 0 by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ x ^ 2 * f x)
      (.of_forall fun r ↦ ((measurable_id.pow_const 2).mul hf.measurable).indicator
        measurableSet_Ioi |>.aestronglyMeasurable)
      (.of_forall fun r ↦ ?_) hf.integrable_sq ?_
    · filter_upwards with x
      rw [Real.norm_eq_abs]
      by_cases hx : x ∈ Ioi r
      · simp [hx, abs_of_nonneg (mul_nonneg (sq_nonneg x) (hf.nonneg x))]
      · simp [hx, mul_nonneg (sq_nonneg x) (hf.nonneg x)]
    · filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop x] with r hr
      have hnot : x ∉ Ioi r := not_lt.mpr hr
      simp [hnot]
  have hfn : tailSqIntegral f = fun r : ℝ ↦ 2 * ∫ x in Ioi r, x ^ 2 * f x :=
    funext fun r ↦ tailSqIntegral_def f r
  rw [hfn, ← show (2 : ℝ) * 0 = 0 by ring]
  exact htend.const_mul 2

lemma continuousOn_jammerSlope {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) (c d : ℝ) :
    ContinuousOn (jammerSlope f c d) (Ico 0 1) := by
  have hinner : ContinuousOn (fun φ : ℝ ↦ √(c / (1 - φ))) (Ico 0 1) := by
    refine ContinuousOn.sqrt ?_
    refine continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun φ hφ ↦ ?_
    linarith [hφ.2]
  have hfn : jammerSlope f c d = fun φ : ℝ ↦ tailSqIntegral f √(c / (1 - φ)) - d :=
    funext fun φ ↦ jammerSlope_def f c d φ
  rw [hfn]
  exact ((continuous_tailSqIntegral hf).comp_continuousOn hinner).sub continuousOn_const

lemma strictAntiOn_jammerSlope {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    StrictAntiOn (jammerSlope f c d) (Ico 0 1) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hlt
  have h1 : 0 < 1 - φ₁ := sub_pos.mpr hφ₁.2
  have h2 : 0 < 1 - φ₂ := sub_pos.mpr hφ₂.2
  have hdiv : c / (1 - φ₁) < c / (1 - φ₂) := div_lt_div_of_pos_left hc h2 (by linarith)
  have hsqrt : √(c / (1 - φ₁)) < √(c / (1 - φ₂)) :=
    Real.sqrt_lt_sqrt (div_pos hc h1).le hdiv
  have htail := strictAnti_tailSqIntegral hf (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hsqrt
  rw [jammerSlope_def, jammerSlope_def]
  linarith

lemma tendsto_jammerSlope_nhdsWithin_one {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    {c : ℝ} (hc : 0 < c) (d : ℝ) :
    Tendsto (jammerSlope f c d) (𝓝[<] 1) (𝓝 (-d)) := by
  have hsub : Tendsto (fun φ : ℝ ↦ 1 - φ) (𝓝[<] (1 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
        Tendsto (fun φ : ℝ ↦ 1 - φ) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)))
    · filter_upwards [self_mem_nhdsWithin] with φ hφ
      exact sub_pos.mpr hφ
  have hinv : Tendsto (fun φ : ℝ ↦ c / (1 - φ)) (𝓝[<] (1 : ℝ)) atTop := by
    have hdiv := (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop hc
    simpa [Function.comp_def, div_eq_mul_inv] using hdiv
  have hsqrt : Tendsto (fun φ : ℝ ↦ √(c / (1 - φ))) (𝓝[<] (1 : ℝ)) atTop :=
    Real.tendsto_sqrt_atTop.comp hinv
  have htail : Tendsto (fun φ : ℝ ↦ tailSqIntegral f √(c / (1 - φ))) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
    (tendsto_tailSqIntegral_atTop hf).comp hsqrt
  have hfn : jammerSlope f c d = fun φ : ℝ ↦ tailSqIntegral f √(c / (1 - φ)) - d :=
    funext fun φ ↦ jammerSlope_def f c d φ
  rw [hfn, ← show (0 : ℝ) - d = -d by ring]
  exact htail.sub_const d

/-! ### Optimal Agnostic Jamming Probability (`thm: optimal_jam_prob`) and Equilibrium -/

/-- Existence and uniqueness of `φTilde ∈ [0, 1)` solving
`2 ∫_{√(c/(1-φTilde))}^{∞} x² f(x) dx = d` (`eq: J_d_beta_tilde`) under `0 < c`, `0 < d`, and
`d ≤ 2 ∫_{√c}^{∞} x² f(x) dx`. -/
theorem existsUnique_tildePhi {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hle : d ≤ tailSqIntegral f √c) :
    ∃! φTilde ∈ Ico (0 : ℝ) 1, tailSqIntegral f √(c / (1 - φTilde)) = d := by
  have hG0 : 0 ≤ jammerSlope f c d 0 := by
    rw [jammerSlope_def, sub_zero, div_one]
    linarith
  have htend := tendsto_jammerSlope_nhdsWithin_one hf hc d
  have hev : ∀ᶠ φ : ℝ in 𝓝[<] 1, jammerSlope f c d φ < 0 :=
    htend.eventually (Iio_mem_nhds (by linarith))
  have hmem_half : ∀ᶠ φ : ℝ in 𝓝[<] 1, φ ∈ Ioo (0 : ℝ) 1 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with φ hφ1 hφ2
    exact ⟨hφ1, hφ2⟩
  obtain ⟨φ₁, hφ₁_mem, hφ₁_neg⟩ := (hmem_half.and hev).exists
  have hcont_sub : ContinuousOn (jammerSlope f c d) (Icc 0 φ₁) :=
    (continuousOn_jammerSlope hf c d).mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt hφ₁_mem.2⟩)
  have hivt := intermediate_value_Icc' hφ₁_mem.1.le hcont_sub
  obtain ⟨φTilde, hφTilde_mem, hφTilde_eq⟩ := hivt ⟨hφ₁_neg.le, hG0⟩
  have hφTilde_ico : φTilde ∈ Ico (0 : ℝ) 1 := ⟨hφTilde_mem.1, hφTilde_mem.2.trans_lt hφ₁_mem.2⟩
  refine ⟨φTilde, ⟨hφTilde_ico, ?_⟩, ?_⟩
  · rw [jammerSlope_def] at hφTilde_eq
    linarith
  · rintro ψ ⟨hψ_ico, hψ_eq⟩
    by_contra hne
    have hanti := strictAntiOn_jammerSlope hf hc d
    rw [jammerSlope_def] at hφTilde_eq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_val := hanti hψ_ico hφTilde_ico hlt
      rw [jammerSlope_def, jammerSlope_def, hψ_eq] at hlt_val
      linarith [hφTilde_eq, hlt_val]
    · have hlt_val := hanti hφTilde_ico hψ_ico hgt
      rw [jammerSlope_def, jammerSlope_def, hψ_eq] at hlt_val
      linarith [hφTilde_eq, hlt_val]

/-- Optimal agnostic jamming probability `φ⋆` from Theorem 2 (`thm: optimal_jam_prob`):
returns `0` if `2 ∫_{√c}^{∞} x² f(x) dx < d`, and otherwise the unique solution `φTilde ∈ [0, 1)`
of `2 ∫_{√(c/(1-φTilde))}^{∞} x² f(x) dx = d`. -/
noncomputable def optimalAgnosticJamProb (f : ℝ → ℝ) (c d : ℝ) : ℝ := by
  classical
  exact if tailSqIntegral f √c < d then 0
    else if h : ∃ φTilde ∈ Ico (0 : ℝ) 1, tailSqIntegral f √(c / (1 - φTilde)) = d then
      Classical.choose h
    else 0

lemma optimalAgnosticJamProb_eq_zero_of_lt {f : ℝ → ℝ} {c d : ℝ}
    (hlt : tailSqIntegral f √c < d) :
    optimalAgnosticJamProb f c d = 0 := by
  unfold optimalAgnosticJamProb
  simp [hlt]

lemma optimalAgnosticJamProb_mem_Ico (f : ℝ → ℝ) (c d : ℝ) :
    optimalAgnosticJamProb f c d ∈ Ico (0 : ℝ) 1 := by
  unfold optimalAgnosticJamProb
  split_ifs with h1 h2
  · exact ⟨le_rfl, zero_lt_one⟩
  · exact (Classical.choose_spec h2).1
  · exact ⟨le_rfl, zero_lt_one⟩

lemma optimalAgnosticJamProb_mem_Icc (f : ℝ → ℝ) (c d : ℝ) :
    optimalAgnosticJamProb f c d ∈ Icc (0 : ℝ) 1 :=
  Ico_subset_Icc_self (optimalAgnosticJamProb_mem_Ico f c d)

lemma optimalAgnosticJamProb_tailSq_eq {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hle : d ≤ tailSqIntegral f √c) :
    tailSqIntegral f √(c / (1 - optimalAgnosticJamProb f c d)) = d := by
  obtain ⟨φTilde, hφTilde_spec, _⟩ := existsUnique_tildePhi hf hc hd hle
  have hex : ∃ φ ∈ Ico (0 : ℝ) 1, tailSqIntegral f √(c / (1 - φ)) = d := ⟨φTilde, hφTilde_spec⟩
  unfold optimalAgnosticJamProb
  simp only [not_lt.mpr hle, ↓reduceDIte, hex]
  exact (Classical.choose_spec hex).2

lemma optimalAgnosticJamProb_unique {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (hle : d ≤ tailSqIntegral f √c)
    {ψ : ℝ} (hψ : ψ ∈ Ico (0 : ℝ) 1) (hψ_eq : tailSqIntegral f √(c / (1 - ψ)) = d) :
    ψ = optimalAgnosticJamProb f c d := by
  obtain ⟨φTilde, hφTilde_spec, huniq⟩ := existsUnique_tildePhi hf hc hd hle
  have h1 := huniq ψ ⟨hψ, hψ_eq⟩
  have h2 := huniq (optimalAgnosticJamProb f c d)
    ⟨optimalAgnosticJamProb_mem_Ico f c d, optimalAgnosticJamProb_tailSq_eq hf hc hd hle⟩
  exact h1.trans h2.symm

lemma jammerSlope_optimalAgnosticJamProb_nonpos {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    jammerSlope f c d (optimalAgnosticJamProb f c d) ≤ 0 := by
  by_cases hlt : tailSqIntegral f √c < d
  · rw [optimalAgnosticJamProb_eq_zero_of_lt hlt, jammerSlope_def, sub_zero, div_one]
    linarith
  · have hle : d ≤ tailSqIntegral f √c := not_lt.mp hlt
    rw [jammerSlope_def, optimalAgnosticJamProb_tailSq_eq hf hc hd hle, sub_self]

/-- **Theorem 2 (`thm: optimal_jam_prob`)**: for a symmetric zero-mean unimodal PDF `f` and
`0 < c`, `0 < d`, `φ⋆ = optimalAgnosticJamProb f c d` maximizes `agnosticJammerObj f c d` over
`[0, 1]`. -/
theorem optimal_jam_prob {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Icc (0 : ℝ) 1) :
    agnosticJammerObj f c d φ₀ ≤ agnosticJammerObj f c d (optimalAgnosticJamProb f c d) := by
  have htang := agnosticJammerObj_le_tangent hf hsu hc d (optimalAgnosticJamProb_mem_Ico f c d) φ₀
  by_cases hlt : tailSqIntegral f √c < d
  · rw [optimalAgnosticJamProb_eq_zero_of_lt hlt] at htang ⊢
    have hslope : jammerSlope f c d 0 < 0 := by
      rw [jammerSlope_def, sub_zero, div_one]
      linarith
    have hnonpos : (φ₀ - 0) * jammerSlope f c d 0 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith [hφ₀.1]) hslope.le
    linarith
  · have hle : d ≤ tailSqIntegral f √c := not_lt.mp hlt
    have hzero : jammerSlope f c d (optimalAgnosticJamProb f c d) = 0 := by
      rw [jammerSlope_def, optimalAgnosticJamProb_tailSq_eq hf hc hd hle, sub_self]
    rw [hzero, mul_zero, add_zero] at htang
    exact htang

/-- Equilibrium sensor policy `γ⋆` in Theorem 3 (`eq:saddle_pt_11`, `eq:saddle_pt_21`). -/
noncomputable def agnosticEquilibriumSensor (f : ℝ → ℝ) (c d : ℝ) : SensorPolicy :=
  agnosticThresholdPolicyStrict c (optimalAgnosticJamProb f c d) 0

/-- Equilibrium estimator policy `η⋆` in Theorem 3 (`eq:saddle_pt_12`, `eq:saddle_pt_22`). -/
def agnosticEquilibriumEstimator : GeneralEstimator :=
  EstimatorPolicy (0, 0)

/-- Equilibrium agnostic jammer policy `φ⋆` in Theorem 3. -/
noncomputable def agnosticEquilibriumJammer (f : ℝ → ℝ) (c d : ℝ) : JammerPolicy :=
  agnosticJammer (optimalAgnosticJamProb f c d) (optimalAgnosticJamProb_mem_Icc f c d)

/-- Fixed-`γ⋆` affine dependence on `φ₀` for `(agnosticEquilibriumSensor f c d,
EstimatorPolicy (0, 0))`. -/
lemma objective_agnosticEquilibrium_affine {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {c : ℝ} (hc : 0 < c) (d : ℝ)
    {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Icc (0 : ℝ) 1) :
    objective (sourceMeasure f) c d (agnosticEquilibriumSensor f c d) agnosticEquilibriumEstimator
        (agnosticJammer φ₀ hφ₀) =
      objective (sourceMeasure f) c d (agnosticEquilibriumSensor f c d) agnosticEquilibriumEstimator
        (agnosticEquilibriumJammer f c d) +
        (φ₀ - optimalAgnosticJamProb f c d) * jammerSlope f c d (optimalAgnosticJamProb f c d) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  set φOpt : ℝ := optimalAgnosticJamProb f c d
  have hφOpt_ico : φOpt ∈ Ico (0 : ℝ) 1 := optimalAgnosticJamProb_mem_Ico f c d
  have hφOpt_icc : φOpt ∈ Icc (0 : ℝ) 1 := optimalAgnosticJamProb_mem_Icc f c d
  rw [show agnosticEquilibriumEstimator = EstimatorPolicy (0, 0) from rfl,
    show agnosticEquilibriumJammer f c d = agnosticJammer φOpt hφOpt_icc from rfl,
    objective_eq_integral_agnostic _ (0, 0) hφ₀ hX2,
    objective_eq_integral_agnostic _ (0, 0) hφOpt_icc hX2]
  have hγ_meas : Measurable (fun x : ℝ ↦ agnosticEquilibriumSensor f c d x) :=
    (agnosticEquilibriumSensor f c d).measurable
  have hγ_mem : ∀ x : ℝ, agnosticEquilibriumSensor f c d x ∈ Icc (0 : ℝ) 1 :=
    (agnosticEquilibriumSensor f c d).mem_Icc
  have hγx2_int : Integrable (fun x : ℝ ↦ agnosticEquilibriumSensor f c d x * x ^ 2)
      (sourceMeasure f) := by
    refine hX2.mono' (hγ_meas.mul (measurable_id.pow_const 2)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hγ_mem x).1, abs_of_nonneg (sq_nonneg x)]
    exact mul_le_of_le_one_left (sq_nonneg x) (hγ_mem x).2
  have h_one_minus : ∀ ψ : ℝ,
      Integrable (fun x : ℝ ↦ (1 - ψ) * (x - 0) ^ 2 * (1 - agnosticEquilibriumSensor f c d x) +
        c * agnosticEquilibriumSensor f c d x) (sourceMeasure f) := fun ψ ↦ by
    have hdom : Integrable (fun x : ℝ ↦ |1 - ψ| * x ^ 2 + |c|) (sourceMeasure f) :=
      (hX2.const_mul |1 - ψ|).add (integrable_const |c|)
    have hm : Measurable (fun x : ℝ ↦ (1 - ψ) * (x - 0) ^ 2 *
        (1 - agnosticEquilibriumSensor f c d x) + c * agnosticEquilibriumSensor f c d x) :=
      ((measurable_const.mul ((measurable_id.sub measurable_const).pow_const 2)).mul
        (measurable_const.sub hγ_meas)).add (measurable_const.mul hγ_meas)
    refine hdom.mono' hm.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, sub_zero]
    have h1 : |(1 - ψ) * x ^ 2 * (1 - agnosticEquilibriumSensor f c d x)| ≤ |1 - ψ| * x ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg x),
        abs_of_nonneg (sub_nonneg.mpr (hγ_mem x).2)]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self 1 (hγ_mem x).1)
    have h2 : |c * agnosticEquilibriumSensor f c d x| ≤ |c| := by
      rw [abs_mul, abs_of_nonneg (hγ_mem x).1]
      exact mul_le_of_le_one_right (abs_nonneg c) (hγ_mem x).2
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hdiff_pt : ∀ x : ℝ,
      ((1 - φ₀) * (x - 0) ^ 2 * (1 - agnosticEquilibriumSensor f c d x) +
          c * agnosticEquilibriumSensor f c d x) -
        ((1 - φOpt) * (x - 0) ^ 2 * (1 - agnosticEquilibriumSensor f c d x) +
          c * agnosticEquilibriumSensor f c d x) =
        -(φ₀ - φOpt) * x ^ 2 + (φ₀ - φOpt) * (agnosticEquilibriumSensor f c d x * x ^ 2) :=
    fun x ↦ by ring
  have hdiff_int :
      ∫ x : ℝ, ((1 - φ₀) * (x - 0) ^ 2 * (1 - agnosticEquilibriumSensor f c d x) +
          c * agnosticEquilibriumSensor f c d x) ∂(sourceMeasure f) -
        ∫ x : ℝ, ((1 - φOpt) * (x - 0) ^ 2 * (1 - agnosticEquilibriumSensor f c d x) +
          c * agnosticEquilibriumSensor f c d x) ∂(sourceMeasure f) =
        -(φ₀ - φOpt) * ∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) +
          (φ₀ - φOpt) * ∫ x : ℝ, agnosticEquilibriumSensor f c d x * x ^ 2 ∂(sourceMeasure f) := by
    have hsub := integral_sub (h_one_minus φ₀) (h_one_minus φOpt)
    rw [← hsub]
    have heq : (fun x : ℝ ↦
        ((1 - φ₀) * (x - 0) ^ 2 * (1 - agnosticEquilibriumSensor f c d x) +
            c * agnosticEquilibriumSensor f c d x) -
          ((1 - φOpt) * (x - 0) ^ 2 * (1 - agnosticEquilibriumSensor f c d x) +
            c * agnosticEquilibriumSensor f c d x)) =
        fun x ↦ -(φ₀ - φOpt) * x ^ 2 +
          (φ₀ - φOpt) * (agnosticEquilibriumSensor f c d x * x ^ 2) := funext hdiff_pt
    have hadd := integral_add (hX2.const_mul (-(φ₀ - φOpt))) (hγx2_int.const_mul (φ₀ - φOpt))
    simp only [integral_const_mul] at hadd
    rw [heq, hadd]
  have htail : ∫ x : ℝ, agnosticEquilibriumSensor f c d x * x ^ 2 ∂(sourceMeasure f) =
      tailSqIntegral f √(c / (1 - φOpt)) := by
    rw [tailSqIntegral_eq_integral_sq_gt hf hsu hc hφOpt_ico.2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [agnosticEquilibriumSensor]
    rw [agnosticThresholdPolicyStrict_apply, sub_zero]
    split_ifs <;> ring
  rw [htail] at hdiff_int
  rw [jammerSlope_def]
  simp only [sub_zero] at hdiff_int ⊢
  linarith

/-- **Theorem 3 (`thm:saddle-point`)**, explicit inequalities: for symmetric unimodal zero-mean
`f` and `0 < c`, `0 < d`, `(agnosticEquilibriumSensor f c d, agnosticEquilibriumEstimator,
agnosticEquilibriumJammer f c d)` satisfies both saddle-point inequalities `eq:SPE` across all
admissible coordinator policies `(γ, η)` and agnostic jammers `φ₀ ∈ [0, 1]`. -/
theorem agnostic_saddle_point_equilibrium {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (∀ φ₀ : ℝ, ∀ hφ₀ : φ₀ ∈ Icc (0 : ℝ) 1,
      objective (sourceMeasure f) c d (agnosticEquilibriumSensor f c d)
          agnosticEquilibriumEstimator (agnosticJammer φ₀ hφ₀) ≤
        objective (sourceMeasure f) c d (agnosticEquilibriumSensor f c d)
          agnosticEquilibriumEstimator (agnosticEquilibriumJammer f c d)) ∧
    (∀ (γ : SensorPolicy) (η : GeneralEstimator),
      Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) (sourceMeasure f) →
      objective (sourceMeasure f) c d (agnosticEquilibriumSensor f c d)
          agnosticEquilibriumEstimator (agnosticEquilibriumJammer f c d) ≤
        objective (sourceMeasure f) c d γ η (agnosticEquilibriumJammer f c d)) := by
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hmean : ∫ x : ℝ, x ∂(sourceMeasure f) = 0 := by
    rw [integral_sourceMeasure_real hf]
    exact integral_mul_eq_zero_of_symm_zero hsu
  have hsu_mean : IsSymmetricUnimodal f (∫ x : ℝ, x ∂(sourceMeasure f)) := by
    simpa [hmean] using hsu
  constructor
  · intro φ₀ hφ₀
    rw [objective_agnosticEquilibrium_affine hf hsu hc d hφ₀]
    by_cases hlt : tailSqIntegral f √c < d
    · have h0 : optimalAgnosticJamProb f c d = 0 := optimalAgnosticJamProb_eq_zero_of_lt hlt
      have hslope : jammerSlope f c d 0 < 0 := by
        rw [jammerSlope_def, sub_zero, div_one]
        linarith
      have hnonpos : (φ₀ - optimalAgnosticJamProb f c d) *
          jammerSlope f c d (optimalAgnosticJamProb f c d) ≤ 0 := by
        rw [h0]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hφ₀.1]) hslope.le
      linarith
    · have hle : d ≤ tailSqIntegral f √c := not_lt.mp hlt
      have hslope : jammerSlope f c d (optimalAgnosticJamProb f c d) = 0 := by
        rw [jammerSlope_def, optimalAgnosticJamProb_tailSq_eq hf hc hd hle, sub_self]
      rw [hslope, mul_zero, add_zero]
  · intro γ η hη2
    have hopt := optimal_estimator_joint_strict hf hsu_mean c d
      (optimalAgnosticJamProb_mem_Icc f c d) γ η hη2
    simpa [hmean, agnosticEquilibriumSensor, agnosticEquilibriumEstimator,
      agnosticEquilibriumJammer] using hopt

/-- Canonical `IsSaddlePointOn` and Nash-equilibrium formulation of Theorem 3
(`thm:saddle-point`), using `Mathlib.Order.SaddlePoint` and
`GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn`. -/
theorem agnostic_saddle_point_isSaddlePointOn {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    let X : Set (SensorPolicy × GeneralEstimator) :=
      {p | Integrable (fun x : ℝ ↦ (x - p.2.onVal x) ^ 2) (sourceMeasure f)}
    let Y : Set JammerPolicy := {φ | φ.α = φ.β}
    let J : (SensorPolicy × GeneralEstimator) → JammerPolicy → ℝ :=
      fun p φ ↦ objective (sourceMeasure f) c d p.1 p.2 φ
    IsSaddlePointOn X Y J
        (agnosticEquilibriumSensor f c d, agnosticEquilibriumEstimator)
        (agnosticEquilibriumJammer f c d) ∧
      GameTheory.IsNashEquilibriumOn (GameTheory.twoPlayerSet X Y)
        (GameTheory.zeroSumPayoff J)
        (GameTheory.twoPlayerProfile
          (agnosticEquilibriumSensor f c d, agnosticEquilibriumEstimator)
          (agnosticEquilibriumJammer f c d)) := by
  intro X Y J
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  obtain ⟨hleft, hright⟩ := agnostic_saddle_point_equilibrium hf hsu hc hd
  have hmemX : (agnosticEquilibriumSensor f c d, agnosticEquilibriumEstimator) ∈ X := by
    dsimp only [X, agnosticEquilibriumEstimator, mem_ofPred_eq]
    simp
  have hmemY : agnosticEquilibriumJammer f c d ∈ Y := by
    dsimp only [Y, agnosticEquilibriumJammer, mem_ofPred_eq]
    simp
  have hsaddle : IsSaddlePointOn X Y J
      (agnosticEquilibriumSensor f c d, agnosticEquilibriumEstimator)
      (agnosticEquilibriumJammer f c d) := by
    rintro ⟨γ, η⟩ hη φ hφ
    have hφ_eq : φ = agnosticJammer φ.α φ.α_mem := by
      have hαβ : φ.α = φ.β := hφ
      ext <;> simp [agnosticJammer_α, agnosticJammer_β, hαβ.symm]
    have hL : J (agnosticEquilibriumSensor f c d, agnosticEquilibriumEstimator) φ ≤
        J (agnosticEquilibriumSensor f c d, agnosticEquilibriumEstimator)
          (agnosticEquilibriumJammer f c d) := by
      dsimp only [J]
      rw [hφ_eq]
      exact hleft φ.α φ.α_mem
    have hR : J (agnosticEquilibriumSensor f c d, agnosticEquilibriumEstimator)
          (agnosticEquilibriumJammer f c d) ≤
        J (γ, η) (agnosticEquilibriumJammer f c d) :=
      hright γ η hη
    exact hL.trans hR
  exact ⟨hsaddle,
    (GameTheory.isNashEquilibriumOn_zeroSumPayoff_iff_isSaddlePointOn).mpr ⟨hmemX, hmemY, hsaddle⟩⟩

/-! ### Gaussian Integral Computations, Errata 1 Counterexamples, and Example 1 -/

/-- Strict positivity of `tailSqIntegral f r` for any supported continuous PDF `f` and `r : ℝ`. -/
lemma tailSqIntegral_pos {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f) (r : ℝ) :
    0 < tailSqIntegral f r := by
  rw [tailSqIntegral_def]
  let a : ℝ := max r 0 + 1
  have ha_mem : a ∈ Ioi r := by
    dsimp only [a]
    exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have ha_pos : 0 < a := by
    dsimp only [a]
    linarith [le_max_right r 0]
  have hsub : Icc a (a + 1) ⊆ Ioi r := fun x ⟨h1, _⟩ ↦ lt_of_lt_of_le ha_mem h1
  have hab : a ≤ a + 1 := by linarith
  have hnonempty : (Icc a (a + 1)).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn hnonempty hf.continuous.continuousOn
  have hf_min : 0 < f x₀ := hf.pos x₀
  have hlow : a ^ 2 * f x₀ ≤ ∫ x in Icc a (a + 1), x ^ 2 * f x := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ a ^ 2 * f x₀) (Icc a (a + 1)) volume :=
      integrableOn_const (by simp)
    have hconst_val : ∫ _ in Icc a (a + 1), a ^ 2 * f x₀ = a ^ 2 * f x₀ := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
      ring
    rw [← hconst_val]
    refine setIntegral_mono_on hconst_int hf.integrable_sq.integrableOn measurableSet_Icc
      fun x hx ↦ ?_
    have hx_sq : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.1]
    exact mul_le_mul hx_sq (hx₀ hx) hf_min.le (sq_nonneg x)
  have hmono : ∫ x in Icc a (a + 1), x ^ 2 * f x ≤ ∫ x in Ioi r, x ^ 2 * f x :=
    setIntegral_mono_set hf.integrable_sq.integrableOn
      (.of_forall fun x ↦ mul_nonneg (sq_nonneg x) (hf.nonneg x)) (Eventually.of_forall hsub)
  have hprod : 0 < a ^ 2 * f x₀ := mul_pos (sq_pos_of_pos ha_pos) hf_min
  linarith

/-- At `r = 0`, `tailSqIntegral f 0 = E[X²]` for any symmetric unimodal PDF around `0`. -/
lemma tailSqIntegral_zero_eq_second_moment {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) :
    tailSqIntegral f 0 = ∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) := by
  have hns : NullSingletonClass (sourceMeasure f) := nullSingletonClass_sourceMeasure f
  rw [tailSqIntegral_eq_integral_abs_gt hf hsu le_rfl]
  refine integral_congr_ae ?_
  have hzero : sourceMeasure f ({0} : Set ℝ) = 0 := measure_singleton 0
  rw [Filter.EventuallyEq, ae_iff]
  have hsub : {x : ℝ | ¬((if (0 : ℝ) < |x| then x ^ 2 else 0) = x ^ 2)} ⊆ ({0} : Set ℝ) := by
    intro x hx
    dsimp only [mem_ofPred_eq] at hx
    by_contra hne
    have hpos : 0 < |x| := abs_pos.mpr hne
    simp [hpos] at hx
  exact measure_mono_null hsub hzero

/-- Second moment of `gaussianPDFReal 0 v` under `sourceMeasure` equals `(v : ℝ)`. -/
lemma second_moment_gaussianPDFReal_zero {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x : ℝ, x ^ 2 ∂(sourceMeasure (gaussianPDFReal 0 v)) = (v : ℝ) := by
  rw [sourceMeasure_gaussianReal 0 hv]
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 v] = (v : ℝ) := variance_fun_id_gaussianReal
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
  simpa using hvar

/-- Explicit integration-by-parts formula for `tailSqIntegral (gaussianPDFReal 0 v) r` when
`v ≠ 0`:
`tailSqIntegral (gaussianPDFReal 0 v) r =
  2 * v * r * gaussianPDFReal 0 v r +
    2 * v * (√(2 * π * v))⁻¹ * ∫ x in Ioi r, exp (-x ^ 2 / (2 * v))`. -/
lemma tailSqIntegral_gaussianPDFReal_eq {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    tailSqIntegral (gaussianPDFReal 0 v) r =
      2 * (v : ℝ) * r * gaussianPDFReal 0 v r +
        2 * (v : ℝ) * (√(2 * Real.pi * (v : ℝ)))⁻¹ *
          ∫ x in Ioi r, Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hb_pos : 0 < (2 * (v : ℝ))⁻¹ := inv_pos.mpr (by positivity)
  set C : ℝ := (√(2 * Real.pi * (v : ℝ)))⁻¹
  let g : ℝ → ℝ := fun x ↦ -(v : ℝ) * C * x * Real.exp (-x ^ 2 / (2 * (v : ℝ)))
  let g' : ℝ → ℝ := fun x ↦
    x ^ 2 * gaussianPDFReal 0 v x - (v : ℝ) * C * Real.exp (-x ^ 2 / (2 * (v : ℝ)))
  have hderiv : ∀ x ∈ Ici r, HasDerivAt g (g' x) x := by
    intro x _
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / (2 * (v : ℝ))))
        (Real.exp (-x ^ 2 / (2 * (v : ℝ))) * (-x / (v : ℝ))) x := by
      have hquad : HasDerivAt (fun y : ℝ ↦ -y ^ 2 / (2 * (v : ℝ))) (-x / (v : ℝ)) x := by
        have h1 := ((hasDerivAt_pow 2 x).neg).div_const (2 * (v : ℝ))
        have h2 := h1.congr_of_eventuallyEq (.of_forall fun y : ℝ ↦ by
          dsimp only [Pi.neg_apply])
        refine h2.congr_deriv ?_
        field_simp [hv_pos.ne']
        ring
      exact hquad.exp
    have hlin : HasDerivAt (fun y : ℝ ↦ -(v : ℝ) * C * y) (-(v : ℝ) * C) x := by
      simpa using (hasDerivAt_id x).const_mul (-(v : ℝ) * C)
    have hprod := (hlin.mul hexp).congr_of_eventuallyEq (.of_forall fun y : ℝ ↦ by
      dsimp only [Pi.mul_apply, g])
    refine hprod.congr_deriv ?_
    dsimp only [g', C]
    rw [gaussianPDFReal_def]
    simp only [sub_zero]
    field_simp [hv_pos.ne']
    ring
  have hgauss_int : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * (v : ℝ)))) volume := by
    have h := integrable_exp_neg_mul_sq hb_pos
    refine h.congr (.of_forall fun x ↦ ?_)
    dsimp only
    congr 1
    ring
  have hf_pdf := gaussian_isSupportedContinuousPdf 0 hv
  have hg'_int : IntegrableOn g' (Ioi r) volume :=
    hf_pdf.integrable_sq.integrableOn.sub ((hgauss_int.const_mul ((v : ℝ) * C)).integrableOn)
  have htend : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hscale : Tendsto (fun x : ℝ ↦ (x / (2 * (v : ℝ))) * Real.exp (-(x / (2 * (v : ℝ)))))
        atTop (𝓝 0) :=
      h1.comp (tendsto_id.atTop_div_const (by positivity))
    have hsq_dom : ∀ᶠ x : ℝ in atTop,
        ‖g x‖ ≤ (2 * (v : ℝ)) * |(v : ℝ) * C| *
          ((x / (2 * (v : ℝ))) * Real.exp (-(x / (2 * (v : ℝ))))) := by
      filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
      have hexp_le : Real.exp (-x ^ 2 / (2 * (v : ℝ))) ≤ Real.exp (-(x / (2 * (v : ℝ)))) := by
        apply Real.exp_le_exp.mpr
        have hx_sq : x ≤ x ^ 2 := by nlinarith [mem_Ici.mp hx]
        have hdiv := div_le_div_of_nonneg_right hx_sq (by positivity : (0 : ℝ) ≤ 2 * (v : ℝ))
        rw [neg_div]
        exact neg_le_neg hdiv
      rw [Real.norm_eq_abs]
      dsimp only [g]
      have habs : |-(v : ℝ) * C * x * Real.exp (-x ^ 2 / (2 * (v : ℝ)))| =
          |(v : ℝ) * C| * x * Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
        rw [show -(v : ℝ) * C * x * Real.exp (-x ^ 2 / (2 * (v : ℝ))) =
            -((v : ℝ) * C) * x * Real.exp (-x ^ 2 / (2 * (v : ℝ))) by ring,
          abs_mul, abs_mul, abs_neg, abs_of_pos hx_pos, abs_of_pos (Real.exp_pos _)]
      rw [habs]
      have hrewrite : (2 * (v : ℝ)) * |(v : ℝ) * C| *
          ((x / (2 * (v : ℝ))) * Real.exp (-(x / (2 * (v : ℝ))))) =
          |(v : ℝ) * C| * x * Real.exp (-(x / (2 * (v : ℝ)))) := by
        field_simp [hv_pos.ne']
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (abs_nonneg _) hx_pos.le)
    refine squeeze_zero_norm' hsq_dom ?_
    simpa using hscale.const_mul ((2 * (v : ℝ)) * |(v : ℝ) * C|)
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hg'_int htend
  have hsub_int : ∫ x in Ioi r, g' x =
      (∫ x in Ioi r, x ^ 2 * gaussianPDFReal 0 v x) -
        (v : ℝ) * C * ∫ x in Ioi r, Real.exp (-x ^ 2 / (2 * (v : ℝ))) := by
    have hs := integral_sub (hf_pdf.integrable_sq.integrableOn (s := Ioi r))
      (((hgauss_int.const_mul ((v : ℝ) * C)).integrableOn (s := Ioi r)))
    simp only [integral_const_mul] at hs
    exact hs
  have hgr : -g r = (v : ℝ) * r * gaussianPDFReal 0 v r := by
    dsimp only [g, C]
    rw [gaussianPDFReal_def]
    simp only [sub_zero]
    ring
  rw [tailSqIntegral_def]
  linarith

/-- **Erratum 1a (`d = 0`, `c = 1`, `X ~ N(0, 1)`)**: under `0 ≤ c` and `0 ≤ d` as written in
Theorem 3 (`main.tex:644`), Case 2 (`2 ∫_{√c}^∞ x² f(x) dx ≥ d`) holds at `c = 1, d = 0`, yet no
solution `φTilde ∈ [0, 1)` of `eq: J_d_beta_tilde` exists because `tailSqIntegral > 0` everywhere,
and `φ₀ = 1` strictly outperforms every `φ₀ ∈ [0, 1)`. -/
theorem erratum1_d_zero_no_tildePhi :
    let f := gaussianPDFReal 0 1
    (0 : ℝ) ≤ tailSqIntegral f √(1 : ℝ) ∧
      (¬ ∃ φTilde ∈ Ico (0 : ℝ) 1, tailSqIntegral f √((1 : ℝ) / (1 - φTilde)) = 0) ∧
      (∀ φ₀ ∈ Ico (0 : ℝ) 1, agnosticJammerObj f 1 0 φ₀ < agnosticJammerObj f 1 0 1) := by
  dsimp only
  have hf := gaussian_isSupportedContinuousPdf 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hsu := gaussianPDFReal_isSymmetricUnimodal 0 1
  refine ⟨(tailSqIntegral_pos hf √1).le, ?_, ?_⟩
  · rintro ⟨φTilde, _, hφTilde⟩
    exact (tailSqIntegral_pos hf √((1 : ℝ) / (1 - φTilde))).ne' hφTilde
  · intro φ₀ hφ₀
    have : IsProbabilityMeasure (sourceMeasure (gaussianPDFReal 0 1)) :=
      isProbabilityMeasure_sourceMeasure hf
    have hX2 := integrable_sq_sourceMeasure hf
    rw [agnosticJammerObj_def, agnosticJammerObj_def]
    simp only [sub_self, zero_mul, min_eq_left (le_of_lt zero_lt_one), integral_zero, zero_add,
      sub_zero, one_mul]
    have h1φ : 0 < 1 - φ₀ := sub_pos.mpr hφ₀.2
    have hpt_le : ∀ x : ℝ, min ((1 - φ₀) * x ^ 2) 1 + φ₀ * x ^ 2 ≤ x ^ 2 := fun x ↦ by
      have hm := min_le_left ((1 - φ₀) * x ^ 2) 1
      linarith
    let a : ℝ := √(2 / (1 - φ₀))
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos zero_lt_two h1φ)
    have hstrict_on : ∀ x ∈ Icc a (a + 1),
        min ((1 - φ₀) * x ^ 2) 1 + φ₀ * x ^ 2 ≤ x ^ 2 - (1 - φ₀) := by
      intro x hx
      have hx_sq : 2 / (1 - φ₀) ≤ x ^ 2 := by
        have h1 : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, ha_pos]
        rwa [Real.sq_sqrt (div_pos zero_lt_two h1φ).le] at h1
      have hmul : 2 ≤ (1 - φ₀) * x ^ 2 := (div_le_iff₀' h1φ).mp hx_sq
      have hmin : min ((1 - φ₀) * x ^ 2) 1 = 1 := min_eq_right (by linarith)
      rw [hmin]
      have hexp : 2 ≤ x ^ 2 - φ₀ * x ^ 2 := by linarith
      linarith [hφ₀.1, hexp]
    have hL_int : Integrable (fun x : ℝ ↦ min ((1 - φ₀) * x ^ 2) 1 + φ₀ * x ^ 2)
        (sourceMeasure (gaussianPDFReal 0 1)) :=
      (integrable_min_mul_sq hX2 (1 - φ₀) 1).add (hX2.const_mul φ₀)
    have hsum_int : ∫ x : ℝ, min ((1 - φ₀) * x ^ 2) 1 ∂(sourceMeasure (gaussianPDFReal 0 1)) +
        φ₀ * ∫ x : ℝ, x ^ 2 ∂(sourceMeasure (gaussianPDFReal 0 1)) =
        ∫ x : ℝ, (min ((1 - φ₀) * x ^ 2) 1 + φ₀ * x ^ 2)
          ∂(sourceMeasure (gaussianPDFReal 0 1)) := by
      have hadd := integral_add (integrable_min_mul_sq hX2 (1 - φ₀) 1) (hX2.const_mul φ₀)
      simp only [integral_const_mul] at hadd
      exact hadd.symm
    rw [hsum_int]
    let diff : ℝ → ℝ := fun x ↦ x ^ 2 - (min ((1 - φ₀) * x ^ 2) 1 + φ₀ * x ^ 2)
    have hdiff_int : Integrable diff (sourceMeasure (gaussianPDFReal 0 1)) := hX2.sub hL_int
    have hdiff_nn : ∀ x : ℝ, 0 ≤ diff x := fun x ↦ sub_nonneg.mpr (hpt_le x)
    have hdiff_pos : 0 < ∫ x : ℝ, diff x ∂(sourceMeasure (gaussianPDFReal 0 1)) := by
      rw [integral_sourceMeasure_real hf]
      have hreal_int : Integrable (fun x : ℝ ↦ diff x * gaussianPDFReal 0 1 x) volume := by
        exact ((integrable_sourceMeasure_iff hf).mp hdiff_int).congr
          (.of_forall fun x ↦ by dsimp only; rw [mul_comm])
      have hab1 : a ≤ a + 1 := by linarith
      have hnonempty : (Icc a (a + 1)).Nonempty := ⟨a, left_mem_Icc.mpr hab1⟩
      obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMinOn hnonempty hf.continuous.continuousOn
      have hf0 : 0 < gaussianPDFReal 0 1 x₀ := hf.pos x₀
      have hlow : (1 - φ₀) * gaussianPDFReal 0 1 x₀ ≤
          ∫ x in Icc a (a + 1), diff x * gaussianPDFReal 0 1 x := by
        have hconst_int : IntegrableOn (fun _ : ℝ ↦ (1 - φ₀) * gaussianPDFReal 0 1 x₀)
            (Icc a (a + 1)) volume := integrableOn_const (by simp)
        have hconst_val : ∫ _ in Icc a (a + 1), (1 - φ₀) * gaussianPDFReal 0 1 x₀ =
            (1 - φ₀) * gaussianPDFReal 0 1 x₀ := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le hab1, smul_eq_mul]
          ring
        rw [← hconst_val]
        refine setIntegral_mono_on hconst_int hreal_int.integrableOn measurableSet_Icc fun x hx ↦ ?_
        have hd_ge : 1 - φ₀ ≤ diff x := by
          dsimp only [diff]
          linarith [hstrict_on x hx]
        exact mul_le_mul hd_ge (hx₀ hx) hf0.le (hdiff_nn x)
      have hset_le : ∫ x in Icc a (a + 1), diff x * gaussianPDFReal 0 1 x ≤
          ∫ x : ℝ, diff x * gaussianPDFReal 0 1 x :=
        setIntegral_le_integral hreal_int (.of_forall fun x ↦ mul_nonneg (hdiff_nn x) (hf.nonneg x))
      have hpos_prod : 0 < (1 - φ₀) * gaussianPDFReal 0 1 x₀ := mul_pos h1φ hf0
      linarith
    have hsub_eq := integral_sub hX2 hL_int
    linarith

/-- **Erratum 1b (`c = 0`, `X ~ N(0, 1)`)**: when `c = 0`, `√(0 / (1 - φTilde)) = 0` is independent
of `φTilde`, so for `d = 1` every `φTilde ∈ [0, 1)` solves `eq: J_d_beta_tilde` (violating
uniqueness), whereas for `d = 1 / 2` (`< 1 = tailSqIntegral f 0`) no `φTilde ∈ [0, 1)` solves
`eq: J_d_beta_tilde` (violating existence). -/
theorem erratum1_c_zero_d_one_nonunique :
    let f := gaussianPDFReal 0 1
    (∀ φTilde ∈ Ico (0 : ℝ) 1, tailSqIntegral f √((0 : ℝ) / (1 - φTilde)) = 1) ∧
      ((1 / 2 : ℝ) ≤ tailSqIntegral f √(0 : ℝ) ∧
        ¬ ∃ φTilde ∈ Ico (0 : ℝ) 1, tailSqIntegral f √((0 : ℝ) / (1 - φTilde)) = 1 / 2) := by
  dsimp only
  have hf := gaussian_isSupportedContinuousPdf 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)
  have hsu := gaussianPDFReal_isSymmetricUnimodal 0 1
  have htail0 : tailSqIntegral (gaussianPDFReal 0 1) 0 = 1 := by
    rw [tailSqIntegral_zero_eq_second_moment hf hsu,
      second_moment_gaussianPDFReal_zero (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    norm_num
  refine ⟨fun φTilde _ ↦ ?_, ?_, ?_⟩
  · simp [htail0]
  · simp [htail0]
    norm_num
  · rintro ⟨φTilde, _, hφTilde⟩
    simp [htail0] at hφTilde

/-- Sharp boundary saddle-point equilibrium at `d = 0` (`0 ≤ c`): when jamming is free, `φ⋆ = 1`,
`γ⋆ = 0` (never transmit), and `η⋆ = EstimatorPolicy (0, 0)` form a saddle-point equilibrium. -/
theorem boundary_d_zero_saddle_point {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {c : ℝ} (hc : 0 ≤ c) :
    let γOpt : SensorPolicy := agnosticThresholdPolicyStrict c 1 0
    let ηOpt : GeneralEstimator := EstimatorPolicy (0, 0)
    let φOpt : JammerPolicy := agnosticJammer 1 ⟨zero_le_one, le_rfl⟩
    (∀ φ₀ : ℝ, ∀ hφ₀ : φ₀ ∈ Icc (0 : ℝ) 1,
      objective (sourceMeasure f) c 0 γOpt ηOpt (agnosticJammer φ₀ hφ₀) ≤
        objective (sourceMeasure f) c 0 γOpt ηOpt φOpt) ∧
    (∀ (γ : SensorPolicy) (η : GeneralEstimator),
      Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) (sourceMeasure f) →
      objective (sourceMeasure f) c 0 γOpt ηOpt φOpt ≤
        objective (sourceMeasure f) c 0 γ η φOpt) := by
  intro γOpt ηOpt φOpt
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  have hmean : ∫ x : ℝ, x ∂(sourceMeasure f) = 0 := by
    rw [integral_sourceMeasure_real hf]
    exact integral_mul_eq_zero_of_symm_zero hsu
  have hsu_mean : IsSymmetricUnimodal f (∫ x : ℝ, x ∂(sourceMeasure f)) := by
    simpa [hmean] using hsu
  have hγ0 : ∀ x : ℝ, γOpt x = 0 := agnosticThresholdPolicyStrict_eq_zero_of_φ_eq_one hc
  constructor
  · intro φ₀ hφ₀
    rw [objective_eq_integral_agnostic γOpt (0, 0) hφ₀ hX2,
      objective_eq_integral_agnostic γOpt (0, 0) ⟨zero_le_one, le_rfl⟩ hX2]
    simp only [hγ0, sub_zero, mul_one, mul_zero, add_zero, one_mul, integral_const_mul]
    linarith
  · intro γ η hη2
    have hopt := optimal_estimator_joint_strict hf hsu_mean c 0 ⟨zero_le_one, le_rfl⟩ γ η hη2
    simpa [hmean, γOpt, ηOpt, φOpt] using hopt

/-- Sharp boundary saddle-point equilibrium at `c = 0` (`0 ≤ d`): when transmission is free, the
always-transmit policy `γ⋆ ≡ 1`, `η⋆ = EstimatorPolicy (0, 0)`, and `φ⋆ = 0` if `E[X²] < d` (else
`φ⋆ = 1`) form a saddle-point equilibrium. -/
theorem boundary_c_zero_saddle_point {f : ℝ → ℝ} (hf : IsSupportedContinuousPdf f)
    (hsu : IsSymmetricUnimodal f 0) {d : ℝ} :
    let γOpt : SensorPolicy := ⟨fun _ ↦ 1, measurable_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩
    let ηOpt : GeneralEstimator := EstimatorPolicy (0, 0)
    let pOpt : ℝ := if ∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) < d then 0 else 1
    let hpOpt : pOpt ∈ Icc (0 : ℝ) 1 := by dsimp only [pOpt]; split_ifs <;> simp
    let φOpt : JammerPolicy := agnosticJammer pOpt hpOpt
    (∀ φ₀ : ℝ, ∀ hφ₀ : φ₀ ∈ Icc (0 : ℝ) 1,
      objective (sourceMeasure f) 0 d γOpt ηOpt (agnosticJammer φ₀ hφ₀) ≤
        objective (sourceMeasure f) 0 d γOpt ηOpt φOpt) ∧
    (∀ (γ : SensorPolicy) (η : GeneralEstimator),
      Integrable (fun x : ℝ ↦ (x - η.onVal x) ^ 2) (sourceMeasure f) →
      objective (sourceMeasure f) 0 d γOpt ηOpt φOpt ≤
        objective (sourceMeasure f) 0 d γ η φOpt) := by
  intro γOpt ηOpt pOpt hpOpt φOpt
  have : IsProbabilityMeasure (sourceMeasure f) := isProbabilityMeasure_sourceMeasure hf
  have hX2 := integrable_sq_sourceMeasure hf
  have hmean : ∫ x : ℝ, x ∂(sourceMeasure f) = 0 := by
    rw [integral_sourceMeasure_real hf]
    exact integral_mul_eq_zero_of_symm_zero hsu
  constructor
  · intro φ₀ hφ₀
    rw [objective_eq_integral_agnostic γOpt (0, 0) hφ₀ hX2,
      objective_eq_integral_agnostic γOpt (0, 0) hpOpt hX2]
    have hγ1 : ∀ x : ℝ, γOpt x = 1 := fun _ ↦ rfl
    simp only [hγ1, sub_self, mul_zero, zero_mul, add_zero, integral_zero, zero_add, sub_zero]
    dsimp only [pOpt]
    split_ifs with hlt
    · simp only [zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos hφ₀.1 (by linarith)
    · simp only [one_mul]
      have hge : 0 ≤ (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f)) - d := by linarith
      nlinarith [hφ₀.2]
  · intro γ η hη2
    have hle_est := objective_estimatorPolicy_le_general (c := 0) (d := d) γ η φOpt hX2 hη2
    refine le_trans ?_ hle_est
    rw [objective_eq_integral_agnostic γOpt (0, 0) hpOpt hX2,
      objective_eq_integral_agnostic γ (η.xHat₀, η.xHat₁) hpOpt hX2]
    have hγ1 : ∀ x : ℝ, γOpt x = 1 := fun _ ↦ rfl
    simp only [hγ1, sub_self, mul_zero, zero_mul, add_zero, integral_zero, zero_add, sub_zero]
    have hnn_int : 0 ≤ ∫ x : ℝ,
        ((1 - pOpt) * (x - η.xHat₀) ^ 2 * (1 - γ x) + 0 * γ x) ∂(sourceMeasure f) :=
      integral_nonneg fun x ↦ by
        simp only [zero_mul, add_zero]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hpOpt.2) (sq_nonneg _))
          (sub_nonneg.mpr (γ.le_one x))
    simp only [zero_mul, add_zero] at hnn_int
    have hvar_le : ∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) ≤
        ∫ x : ℝ, (x - η.xHat₁) ^ 2 ∂(sourceMeasure f) := by
      have hsq_eq := integral_sub_sq_eq_add_sq hX2 η.xHat₁
      simp only [hmean, sub_zero] at hsq_eq
      linarith [sq_nonneg η.xHat₁]
    have hmul_le : pOpt * (∫ x : ℝ, x ^ 2 ∂(sourceMeasure f) - d) ≤
        pOpt * (∫ x : ℝ, (x - η.xHat₁) ^ 2 ∂(sourceMeasure f) - d) :=
      mul_le_mul_of_nonneg_left (by linarith) hpOpt.1
    linarith

/-- **Example 1, Part 1 (`main.tex:740-746`)**: for `X ~ N(0, 1)` and `c = d = 1`,
`2 ∫_1^∞ x² f(x) dx < 1`, so `optimalAgnosticJamProb (gaussianPDFReal 0 1) 1 1 = 0`. -/
theorem example1_gaussian_std_optimal_jam_prob :
    tailSqIntegral (gaussianPDFReal 0 1) 1 < 1 ∧
      optimalAgnosticJamProb (gaussianPDFReal 0 1) 1 1 = 0 := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have htail := tailSqIntegral_gaussianPDFReal_eq h1 1
  simp only [NNReal.coe_one, mul_one] at htail
  let C : ℝ := (√(2 * Real.pi))⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos))
  have hderiv_dom : ∀ x ∈ Ici (1 : ℝ),
      HasDerivAt (fun y : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (2 - 2 * y))
        (Real.exp (2 - 2 * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun y : ℝ ↦ 2 - 2 * y) (-2) x := by
      have h0 : HasDerivAt ((fun _ : ℝ ↦ (2 : ℝ)) - fun y : ℝ ↦ 2 * id y) (-2) x :=
        ((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
      exact h0.congr_of_eventuallyEq (.of_forall fun y : ℝ ↦ by
        dsimp only [Pi.sub_apply, id])
    have hexp := (hlin.exp).const_mul (-(1 / 2 : ℝ))
    refine hexp.congr_deriv ?_
    linarith
  have htend_dom : Tendsto (fun y : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (2 - 2 * y)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun y : ℝ ↦ 2 * y - 2) atTop atTop :=
      (tendsto_id.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
    have hexp := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    have hrew : (fun y : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (2 - 2 * y)) =
        fun y : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-(2 * y - 2)) := by
      ext y; congr 1; ring
    rw [hrew, ← show -(1 / 2 : ℝ) * 0 = 0 by ring]
    exact hexp.const_mul (-(1 / 2 : ℝ))
  have hexp_dom : IntegrableOn (fun x : ℝ ↦ Real.exp (2 - 2 * x)) (Ioi (1 : ℝ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg
      ((hderiv_dom 1 self_mem_Ici).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv_dom x (le_of_lt hx)) (fun x _ ↦ (Real.exp_pos _).le) htend_dom
  have hexp_val : ∫ x in Ioi (1 : ℝ), Real.exp (2 - 2 * x) = 1 / 2 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_dom hexp_dom htend_dom]
    have harg : (2 : ℝ) - 2 * 1 = 0 := by ring
    rw [harg, Real.exp_zero]
    ring
  have hgauss_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) (Ioi (1 : ℝ)) volume := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine (h.congr (.of_forall fun x ↦ ?_)).integrableOn
    dsimp only; congr 1; ring
  have hgauss_le : ∫ x in Ioi (1 : ℝ), Real.exp (-x ^ 2 / 2) ≤ 1 / 2 := by
    rw [← hexp_val]
    refine setIntegral_mono_on hgauss_int hexp_dom measurableSet_Ioi fun x _ ↦ ?_
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (x - 2)]
  have hpdf1 : gaussianPDFReal 0 1 1 = C * Real.exp (-1 / 2) := by
    dsimp only [C]
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    congr 2
    ring
  have hexp_half_le : Real.exp (-1 / 2) ≤ 2 / 3 := by
    have hge : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
      have h := Real.add_one_le_exp (1 / 2 : ℝ)
      linarith
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp (1 / 2) := Real.exp_pos _
    rw [inv_le_iff_one_le_mul₀' hpos]
    linarith
  have hsqrt_gt : (2.5 : ℝ) < √(2 * Real.pi) := by
    have hsq : (2.5 : ℝ) ^ 2 < 2 * Real.pi := by
      linarith [Real.pi_gt_d2]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5)]
    exact Real.sqrt_lt_sqrt (by norm_num) hsq
  have hC_lt : C < 1 / 2.5 := by
    dsimp only [C]
    rw [inv_lt_iff_one_lt_mul₀' (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos))]
    linarith
  have hlt_one : tailSqIntegral (gaussianPDFReal 0 1) 1 < 1 := by
    have hle_bound : tailSqIntegral (gaussianPDFReal 0 1) 1 ≤
        2 * (C * (2 / 3)) + 2 * C * (1 / 2) := by
      rw [htail, hpdf1]
      have h1_le : 2 * (C * Real.exp (-1 / 2)) ≤ 2 * (C * (2 / 3)) := by
        nlinarith [hC_pos, hexp_half_le]
      have h2_le : 2 * C * ∫ x in Ioi (1 : ℝ), Real.exp (-x ^ 2 / 2) ≤ 2 * C * (1 / 2) := by
        nlinarith [hC_pos, hgauss_le]
      linarith
    nlinarith [hC_lt, hC_pos]
  refine ⟨hlt_one, ?_⟩
  apply optimalAgnosticJamProb_eq_zero_of_lt
  simpa using hlt_one

/-- **Example 1, Part 2 (`main.tex:747-752`)**: for `X ~ N(0, 2)` and `c = d = 1`,
`1 < 2 ∫_1^∞ x² f(x) dx`, so `optimalAgnosticJamProb (gaussianPDFReal 0 2) 1 1 > 0` is the unique
root `φTilde ∈ (0, 1)` of `tailSqIntegral (gaussianPDFReal 0 2) √(1 / (1 - φTilde)) = 1`. -/
theorem example1_gaussian_var2_optimal_jam_prob :
    1 < tailSqIntegral (gaussianPDFReal 0 2) 1 ∧
      0 < optimalAgnosticJamProb (gaussianPDFReal 0 2) 1 1 ∧
      optimalAgnosticJamProb (gaussianPDFReal 0 2) 1 1 < 1 ∧
      tailSqIntegral (gaussianPDFReal 0 2)
        √(1 / (1 - optimalAgnosticJamProb (gaussianPDFReal 0 2) 1 1)) = 1 := by
  have h2 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  have hf := gaussian_isSupportedContinuousPdf 0 h2
  have hsu := gaussianPDFReal_isSymmetricUnimodal 0 2
  have htail0 : tailSqIntegral (gaussianPDFReal 0 2) 0 = 2 := by
    rw [tailSqIntegral_zero_eq_second_moment hf hsu, second_moment_gaussianPDFReal_zero h2]
    norm_num
  have hdiff : tailSqIntegral (gaussianPDFReal 0 2) 0 - tailSqIntegral (gaussianPDFReal 0 2) 1 =
      2 * ∫ x in Ioc (0 : ℝ) 1, x ^ 2 * gaussianPDFReal 0 2 x := by
    rw [tailSqIntegral_def, tailSqIntegral_def]
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [mem_Ioc] at hx1
      rw [mem_Ioi] at hx2
      linarith
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      hf.integrable_sq.integrableOn hf.integrable_sq.integrableOn]
    ring
  let C : ℝ := (√(4 * Real.pi))⁻¹
  have hC_pos : 0 < C := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 2 x ≤ C := fun x ↦ by
    dsimp only [C]
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_ofNat, sub_zero]
    rw [show (2 : ℝ) * Real.pi * 2 = 4 * Real.pi by ring]
    have hexp : Real.exp (-x ^ 2 / (2 * 2)) ≤ 1 := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      have hnn : 0 ≤ x ^ 2 / 4 := by positivity
      linarith
    exact mul_le_of_le_one_right hC_pos.le hexp
  have hioc_le : ∫ x in Ioc (0 : ℝ) 1, x ^ 2 * gaussianPDFReal 0 2 x ≤ C / 3 := by
    have hdom_int : IntegrableOn (fun x : ℝ ↦ C * x ^ 2) (Ioc (0 : ℝ) 1) volume :=
      ((continuous_const.mul (continuous_pow 2)).continuousOn).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hval : ∫ x in Ioc (0 : ℝ) 1, C * x ^ 2 = C / 3 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_const_mul, integral_pow]
      ring
    rw [← hval]
    refine setIntegral_mono_on hf.integrable_sq.integrableOn hdom_int measurableSet_Ioc
      fun x _ ↦ ?_
    rw [mul_comm C (x ^ 2)]
    exact mul_le_mul_of_nonneg_left (hpdf_le x) (sq_nonneg x)
  have hsqrt_gt : (3 : ℝ) < √(4 * Real.pi) := by
    have hsq : (3 : ℝ) ^ 2 < 4 * Real.pi := by linarith [Real.pi_gt_three]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) hsq
  have hC_lt : C < 1 / 3 := by
    dsimp only [C]
    rw [inv_lt_iff_one_lt_mul₀' (Real.sqrt_pos.mpr (by positivity))]
    linarith
  have hgt_one : 1 < tailSqIntegral (gaussianPDFReal 0 2) 1 := by
    linarith [htail0, hdiff, hioc_le, hC_lt]
  have hle_sqrt : (1 : ℝ) ≤ tailSqIntegral (gaussianPDFReal 0 2) √(1 : ℝ) := by
    simpa using hgt_one.le
  have hmem := optimalAgnosticJamProb_mem_Ico (gaussianPDFReal 0 2) 1 1
  have heq := optimalAgnosticJamProb_tailSq_eq hf zero_lt_one zero_lt_one hle_sqrt
  have hne_zero : optimalAgnosticJamProb (gaussianPDFReal 0 2) 1 1 ≠ 0 := by
    intro h0
    rw [h0, sub_zero, div_one, Real.sqrt_one] at heq
    linarith
  exact ⟨hgt_one, lt_of_le_of_ne hmem.1 hne_zero.symm, hmem.2, heq⟩

end Papers.arxiv_2204_00148
